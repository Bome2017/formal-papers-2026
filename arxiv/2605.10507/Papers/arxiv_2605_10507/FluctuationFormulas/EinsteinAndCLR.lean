module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noe Blassel, Louis Carillo, Shiva Darshan,
   Raphael Gastaldello, Alessandra Iacobucci, Elisa Marini, Regis Santet, Xiaocheng Shang,
   Gabriel Stoltz, Urbain Vaes, "Mathematical analysis and numerical methods for the computation
   of transport coefficients in molecular dynamics", arXiv:2605.10507v1,
   https://arxiv.org/abs/2605.10507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10507.FluctuationFormulas.GreenKuboAndGirsanov
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FourthMoment
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.BrownianMotion.Integral.Elementary

/-!
# Einstein Fluctuation Formulas and Lag-Window Weights (§5.4)

This module formalizes the Einstein fluctuation formulas and lag-window weights of Section 5.4
(`\label{sec:alternative_fluctuation}`, lines 1486–1575) of `arXiv:2605.10507` (`noneq_review.tex`)
under standard Lean axioms (with the asymptotic variance limit proved in
`FluctuationFormulas.EinsteinVariance` and the martingale-product / CLR method in
`FluctuationFormulas.CLR`):

1. **Einstein fluctuation formulas (`\label{eq:ein_diff}`–`\label{eq:einstein_est}`, L1491–1540)**:
   * Symmetric double-integral and squared-trajectory-integral identities
     `einstein_double_integral_symm` and `einstein_expectation_sq_integral_eq` (L1503–1507).
   * Weighted Einstein limit `einsteinFormula_corr_limit` and semigroup specialization
     `einsteinFormula_limit` (`\label{eq:einstein}`, L1510–1512) for any bounded measurable lag
     weight $w$ continuous within $[0, 1]$ at $0$ with $w(0) = 1$.
   * Empirical Einstein estimator `einsteinEstimator` (`\label{eq:einstein_est}`, L1519–1520),
     finite-horizon expectation `einsteinEstimator_expectation_eq`, and asymptotic unbiasedness
     `einsteinEstimator_tendsto_alpha`.
   * Control-variate Einstein estimator `einsteinCvEstimator`, asymptotic unbiasedness
     `einsteinCvEstimator_tendsto_alpha`, and exact-Poisson zero-variance optimality
     `einsteinCvEstimator_exact_zero_variance` (L1535–1539).
2. **Lag-window weight functions (`\label{table:weights}`, Table 3, L1565–1571)**:
   * `einsteinWeightConstant`, `einsteinWeightBartlett`, `einsteinWeightParzen`,
     `einsteinWeightTukeyHanning`, `einsteinWeightParzenRiesz`,
     `einsteinWeightParzenGeometric`, and `einsteinWeightParzenCauchy`, together with support,
     continuity on $[0, 1]$, range $[0, 1]$, evaluation $w(0) = 1$, and exact variance factors
     `einsteinWeightConstant_var_integral` ($1/2$) and `einsteinWeightBartlett_var_integral`
     ($1/4$).

## Main declarations

* `Papers.«arxiv-2605.10507».einstein_double_integral_symm`,
  `Papers.«arxiv-2605.10507».einstein_expectation_sq_integral_eq`,
  `Papers.«arxiv-2605.10507».einsteinFormula_corr_limit`,
  `Papers.«arxiv-2605.10507».einsteinFormula_limit`,
  `Papers.«arxiv-2605.10507».einsteinEstimator`,
  `Papers.«arxiv-2605.10507».einsteinEstimator_expectation_eq`,
  `Papers.«arxiv-2605.10507».einsteinEstimator_tendsto_alpha`,
  `Papers.«arxiv-2605.10507».einsteinCvEstimator`,
  `Papers.«arxiv-2605.10507».einsteinCvEstimator_tendsto_alpha`,
  `Papers.«arxiv-2605.10507».einsteinCvEstimator_exact_zero_variance`.
* `Papers.«arxiv-2605.10507».einsteinWeightConstant`,
  `Papers.«arxiv-2605.10507».einsteinWeightBartlett`,
  `Papers.«arxiv-2605.10507».einsteinWeightParzen`,
  `Papers.«arxiv-2605.10507».einsteinWeightTukeyHanning`,
  `Papers.«arxiv-2605.10507».einsteinWeightParzenRiesz`,
  `Papers.«arxiv-2605.10507».einsteinWeightParzenGeometric`,
  `Papers.«arxiv-2605.10507».einsteinWeightParzenCauchy`,
  `Papers.«arxiv-2605.10507».einsteinWeightConstant_var_integral`,
  `Papers.«arxiv-2605.10507».einsteinWeightBartlett_var_integral`.

## Source correspondence

* `noneq_review.tex` §5.4 Einstein formulas (`\label{sec:alternative_fluctuation}`, L1491–1575,
  Table 3 `\label{table:weights}`, L1553–1575): `einstein_double_integral_symm`,
  `einstein_expectation_sq_integral_eq`, `einsteinFormula_corr_limit`, `einsteinFormula_limit`,
  `einsteinEstimator`, `einsteinEstimator_expectation_eq`, `einsteinEstimator_tendsto_alpha`,
  `einsteinCvEstimator`, `einsteinCvEstimator_tendsto_alpha`,
  `einsteinCvEstimator_exact_zero_variance`, and all seven `einsteinWeight*` definitions and
  properties.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Asymptotics Matrix InnerProductSpace

namespace Papers.arxiv_2605_10507

/-! ### 1. Einstein Fluctuation Formulas -/

section EinsteinFormulas

/-- Triangular reduction of a symmetric double time integral:
for $T \ge 0$ and integrable $c : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ satisfying
$c(s, t) = c(t, s)$ on $(0, T]^2$,
$$\frac{1}{2 T}\int_0^T \int_0^T c(s, t)\,\mathrm{d}s\,\mathrm{d}t
= \frac{1}{T}\int_0^T \int_0^t c(s, t)\,\mathrm{d}s\,\mathrm{d}t.$$ -/
theorem einstein_double_integral_symm {c : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hint : Integrable (fun p : ℝ × ℝ ↦ c p.1 p.2)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T))))
    (hsym : ∀ s ∈ Set.Ioc 0 T, ∀ t ∈ Set.Ioc 0 T, c s t = c t s) :
    (2 * T)⁻¹ * (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, c s t) =
      T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, c s t := by
  let μ := volume.restrict (Set.Ioc 0 T)
  let A : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  let B : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_fst measurable_snd
  have hB_meas : MeasurableSet B := measurableSet_lt measurable_snd measurable_fst
  have hdisj : Disjoint A B :=
    Set.disjoint_left.mpr fun p (ha : p.1 ≤ p.2) (hb : p.2 < p.1) ↦ not_lt_of_ge ha hb
  have hunion : A ∪ B = Set.univ := by
    ext p; simp only [Set.mem_union, Set.mem_univ, iff_true, A, B]
    exact le_or_gt p.1 p.2
  have hfull : (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, c s t) =
      ∫ p, c p.1 p.2 ∂(μ.prod μ) := by
    simp only [intervalIntegral.integral_of_le hT]
    exact (integral_prod_symm (fun p : ℝ × ℝ ↦ c p.1 p.2) hint).symm
  have hint' : Integrable (fun p : ℝ × ℝ ↦ c p.1 p.2) (μ.prod μ) := hint
  have hsplit : ∫ p, c p.1 p.2 ∂(μ.prod μ) =
      (∫ p in A, c p.1 p.2 ∂(μ.prod μ)) + ∫ p in B, c p.1 p.2 ∂(μ.prod μ) := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj hB_meas hint'.integrableOn hint'.integrableOn]
  have hswap_pres : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  have hB_eq_A : (∫ p in B, c p.1 p.2 ∂(μ.prod μ)) =
      ∫ p in {q : ℝ × ℝ | q.1 < q.2}, c p.1 p.2 ∂(μ.prod μ) := by
    have hpre : Prod.swap ⁻¹' B = {q : ℝ × ℝ | q.1 < q.2} := rfl
    rw [← hswap_pres.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
      (fun p ↦ c p.1 p.2) B, hpre]
    refine setIntegral_congr_ae (measurableSet_lt measurable_fst measurable_snd) ?_
    have hae_mem : ∀ᵐ q ∂(μ.prod μ), q.1 ∈ Set.Ioc 0 T ∧ q.2 ∈ Set.Ioc 0 T := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hae_mem] with q hq _
    exact hsym q.2 hq.2 q.1 hq.1
  have hdiag_zero : (μ.prod μ) {q : ℝ × ℝ | q.1 = q.2} = 0 := by
    have h1 : (μ.prod μ) {q : ℝ × ℝ | q.1 = q.2} ≤
        (volume.prod volume : Measure (ℝ × ℝ)) {q : ℝ × ℝ | q.1 = q.2} := by
      rw [Measure.prod_restrict]
      exact Measure.restrict_le_self _
    have hvol0 : (volume.prod volume : Measure (ℝ × ℝ)) {q : ℝ × ℝ | q.1 = q.2} = 0 := by
      rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
      have hsec (x : ℝ) : volume (Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = 0 := by
        have hsing : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {x} := by
          ext y; simp [eq_comm]
        rw [hsing, Real.volume_singleton]
      simp_rw [hsec]
      simp
    exact le_antisymm (h1.trans_eq hvol0) bot_le
  have hlt_eq_A : (∫ p in {q : ℝ × ℝ | q.1 < q.2}, c p.1 p.2 ∂(μ.prod μ)) =
      ∫ p in A, c p.1 p.2 ∂(μ.prod μ) := by
    let S_lt : Set (ℝ × ℝ) := {q | q.1 < q.2}
    have hlt_meas : MeasurableSet S_lt := measurableSet_lt measurable_fst measurable_snd
    have hsub : S_lt ⊆ A := fun q (h : q.1 < q.2) ↦ show q.1 ≤ q.2 from le_of_lt h
    have hdiff_sub : A \ S_lt ⊆ {q : ℝ × ℝ | q.1 = q.2} := fun q ⟨hq1, hq2⟩ ↦
      le_antisymm hq1 (not_lt.mp hq2)
    have hdiff_zero : (μ.prod μ) (A \ S_lt) = 0 := measure_mono_null hdiff_sub hdiag_zero
    have hlt_int : IntegrableOn (fun p : ℝ × ℝ ↦ c p.1 p.2) S_lt (μ.prod μ) := hint'.integrableOn
    have hdiff_int : IntegrableOn (fun p : ℝ × ℝ ↦ c p.1 p.2) (A \ S_lt) (μ.prod μ) :=
      hint'.integrableOn
    change (∫ p in S_lt, c p.1 p.2 ∂(μ.prod μ)) = _
    rw [← union_sdiff_cancel hsub,
      setIntegral_union disjoint_sdiff_self_right (hA_meas.diff hlt_meas) hlt_int hdiff_int,
      setIntegral_measure_zero _ hdiff_zero, add_zero]
  have hA_tri : (∫ p in A, c p.1 p.2 ∂(μ.prod μ)) =
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, c s t := by
    have h1 : (∫ p in A, c p.1 p.2 ∂(μ.prod μ)) =
        ∫ p, A.indicator (fun q ↦ c q.1 q.2) p ∂(μ.prod μ) :=
      (integral_indicator hA_meas).symm
    rw [h1, integral_prod_symm _ (hint'.indicator hA_meas), intervalIntegral.integral_of_le hT]
    dsimp only [μ]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [intervalIntegral.integral_of_le ht.1.le]
    have hpt_t : (fun s : ℝ ↦ A.indicator (fun q : ℝ × ℝ ↦ c q.1 q.2) (s, t)) =
        (Set.Iic t).indicator (fun s ↦ c s t) := by
      ext s; by_cases h : s ≤ t <;> simp [A, h]
    have hinter : Set.Ioc 0 T ∩ Set.Iic t = Set.Ioc 0 t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩⟩
    rw [hpt_t, setIntegral_indicator measurableSet_Iic, hinter]
  rw [hfull, hsplit, hB_eq_A, hlt_eq_A, hA_tri]
  ring

/-- Expectation of a squared trajectory integral as a triangular double correlation integral:
$$\frac{1}{2T}\,\mathbb{E}\!\left[\left(\int_0^T p_t\,\mathrm{d}t\right)^2\right]
= \frac{1}{2T}\int_0^T \int_0^T \mathbb{E}[p_s p_t]\,\mathrm{d}s\,\mathrm{d}t
= \frac{1}{T}\int_0^T \int_0^t \mathbb{E}[p_s p_t]\,\mathrm{d}s\,\mathrm{d}t.$$ -/
theorem einstein_expectation_sq_integral_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [SFinite P] {p : ℝ → Ω → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hprod_int : Integrable (fun q : (ℝ × ℝ) × Ω ↦ p q.1.1 q.2 * p q.1.2 q.2)
      (((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T))).prod P))
    (hsing_int : ∀ᵐ ω ∂P, Integrable (fun t : ℝ ↦ p t ω) (volume.restrict (Set.Ioc 0 T))) :
    (2 * T)⁻¹ * (∫ ω, (∫ t in (0 : ℝ)..T, p t ω) ^ 2 ∂P) =
      (2 * T)⁻¹ * (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, ∫ ω, p s ω * p t ω ∂P) ∧
    (2 * T)⁻¹ * (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, ∫ ω, p s ω * p t ω ∂P) =
      T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, ∫ ω, p s ω * p t ω ∂P := by
  let μT := volume.restrict (Set.Ioc 0 T)
  let c : ℝ → ℝ → ℝ := fun s t ↦ ∫ ω, p s ω * p t ω ∂P
  have hc_int : Integrable (fun q : ℝ × ℝ ↦ c q.1 q.2) (μT.prod μT) := hprod_int.integral_prod_left
  have hc_sym : ∀ s ∈ Set.Ioc 0 T, ∀ t ∈ Set.Ioc 0 T, c s t = c t s := fun s _ t _ ↦
    integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)
  refine ⟨?_, einstein_double_integral_symm hT hc_int hc_sym⟩
  congr 1
  have hlhs : (∫ ω, (∫ t in (0 : ℝ)..T, p t ω) ^ 2 ∂P) =
      ∫ ω, (∫ q, p q.1 ω * p q.2 ω ∂(μT.prod μT)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hsing_int, hprod_int.prod_left_ae] with ω _ _
    rw [intervalIntegral.integral_of_le hT, sq, ← integral_prod_mul]
  rw [hlhs, ← integral_prod_symm _ hprod_int, integral_prod _ hprod_int,
    intervalIntegral.integral_of_le hT]
  have hrhs : (∫ q, c q.1 q.2 ∂(μT.prod μT)) =
      ∫ t in Set.Ioc 0 T, ∫ s in (0 : ℝ)..T, c s t := by
    rw [integral_prod_symm _ hc_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [intervalIntegral.integral_of_le hT]
  exact hrhs

/-- Weighted Einstein limit for an integrable correlation function $c$ on $(0, +\infty)$:
for any bounded measurable weight $w : \mathbb{R} \to \mathbb{R}$ continuous within $[0, 1]$ at
$0$ with $w(0) = 1$,
$$\lim_{T \to +\infty} \frac{1}{T}\int_0^T \int_0^t w\!\left(\frac{t - s}{T}\right) c(t - s)\,
\mathrm{d}s\,\mathrm{d}t = \int_0^{+\infty} c(u)\,\mathrm{d}u.$$ -/
theorem einsteinFormula_corr_limit {w c : ℝ → ℝ} {M_w : ℝ} (hMw : 0 ≤ M_w)
    (hw_meas : Measurable w)
    (hw_bdd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |w u| ≤ M_w)
    (hw_zero : w 0 = 1)
    (hw_cont : ContinuousWithinAt w (Set.Icc 0 1) 0)
    (hc_int : IntegrableOn c (Set.Ioi 0)) :
    Tendsto (fun T : ℝ ↦
        T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, w ((t - s) / T) * c (t - s))
      atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ), c u)) := by
  let F (T u : ℝ) : ℝ :=
    Set.indicator (Set.Ioc (0 : ℝ) T) (fun v ↦ (1 - v / T) * w (v / T) * c v) u
  have hF_meas (T : ℝ) : AEStronglyMeasurable (F T) (volume.restrict (Set.Ioi 0)) := by
    have hwm : Measurable (fun v : ℝ ↦ (1 - v / T) * w (v / T)) :=
      ((measurable_const.sub (measurable_id.div_const T)).mul
        (hw_meas.comp (measurable_id.div_const T)))
    exact ((hwm.aestronglyMeasurable.mul hc_int.aestronglyMeasurable).indicator measurableSet_Ioc)
  have hdom_int : Integrable (fun u : ℝ ↦ M_w * ‖c u‖) (volume.restrict (Set.Ioi 0)) :=
    hc_int.norm.const_mul M_w
  have hF_bound : ∀ᶠ T : ℝ in atTop, ∀ᵐ u ∂(volume.restrict (Set.Ioi 0)),
      ‖F T u‖ ≤ M_w * ‖c u‖ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    refine (ae_restrict_mem measurableSet_Ioi).mono fun u _ ↦ ?_
    dsimp only [F]
    by_cases huT : u ∈ Set.Ioc 0 T
    · rw [Set.indicator_of_mem huT, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      have hdiv_mem : u / T ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg huT.1.le hT.le, (div_le_one hT).mpr huT.2⟩
      have h1_le : |1 - u / T| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hdiv_mem.2)]
        linarith [hdiv_mem.1]
      calc |1 - u / T| * |w (u / T)| * |c u|
          ≤ 1 * M_w * |c u| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h1_le (hw_bdd (u / T) hdiv_mem) (abs_nonneg _) zero_le_one)
              (abs_nonneg _)
        _ = M_w * |c u| := by rw [one_mul]
    · rw [Set.indicator_of_notMem huT, norm_zero]
      positivity
  have hF_lim : ∀ᵐ u ∂(volume.restrict (Set.Ioi 0)), Tendsto (fun T ↦ F T u) atTop (𝓝 (c u)) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 0 < u) ↦ ?_
    have hdiv0 : Tendsto (fun T : ℝ ↦ u / T) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul u
    have hdiv_mem : ∀ᶠ T : ℝ in atTop, u / T ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [eventually_ge_atTop u] with T hTu
      have hT_pos : 0 < T := hu.trans_le hTu
      exact ⟨div_nonneg hu.le hT_pos.le, (div_le_one hT_pos).mpr hTu⟩
    have hw_lim : Tendsto (fun T : ℝ ↦ w (u / T)) atTop (𝓝 1) := by
      rw [← hw_zero]
      exact hw_cont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hdiv0 hdiv_mem)
    have h1_lim : Tendsto (fun T : ℝ ↦ 1 - u / T) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv0
    have hprod_lim : Tendsto (fun T : ℝ ↦ (1 - u / T) * w (u / T) * c u) atTop (𝓝 (c u)) := by
      simpa using (h1_lim.mul hw_lim).mul_const (c u)
    refine hprod_lim.congr' ?_
    filter_upwards [eventually_ge_atTop u] with T hTu
    dsimp only [F]
    exact (Set.indicator_of_mem (s := Set.Ioc 0 T) ⟨hu, hTu⟩
      (fun v ↦ (1 - v / T) * w (v / T) * c v)).symm
  have hdct := tendsto_integral_filter_of_dominated_convergence (fun u ↦ M_w * ‖c u‖)
    (Eventually.of_forall hF_meas) hF_bound hdom_int hF_lim
  refine hdct.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hF_Ioc : (∫ u in Set.Ioi (0 : ℝ), F T u) =
      ∫ u in Set.Ioc (0 : ℝ) T, (1 - u / T) * w (u / T) * c u := by
    dsimp only [F]
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self]
  rw [hF_Ioc]
  let μT := volume.restrict (Set.Ioc (0 : ℝ) T)
  let Tri : Set (ℝ × ℝ) := {q | q.1 ≤ q.2}
  have hTri_meas : MeasurableSet Tri := measurableSet_le measurable_fst measurable_snd
  let g (u : ℝ) : ℝ := w (u / T) * c u
  have hg_int : Integrable g μT := by
    have hwm : Measurable (fun u : ℝ ↦ w (u / T)) := hw_meas.comp (measurable_id.div_const T)
    refine ((hc_int.mono_set Set.Ioc_subset_Ioi_self).norm.const_mul M_w).mono'
      (hwm.aestronglyMeasurable.mul (hc_int.mono_set Set.Ioc_subset_Ioi_self).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
    dsimp only [g]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (hw_bdd (u / T) ⟨div_nonneg hu.1.le hT.le, (div_le_one hT).mpr hu.2⟩) (abs_nonneg _)
  have hTri_prod_int : Integrable (Tri.indicator (fun q : ℝ × ℝ ↦ g q.1)) (μT.prod μT) := by
    have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
    have hp1 : Integrable (fun q : ℝ × ℝ ↦ g q.1) (μT.prod μT) :=
      hg_int.comp_fst μT
    exact hp1.indicator hTri_meas
  have h1 : ∫ q, Tri.indicator (fun p : ℝ × ℝ ↦ g p.1) q ∂(μT.prod μT) =
      ∫ u in Set.Ioc (0 : ℝ) T, (T - u) * g u := by
    rw [integral_prod _ hTri_prod_int]
    dsimp only [μT]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hsec : (∫ t in Set.Ioc 0 T, Tri.indicator (fun p : ℝ × ℝ ↦ g p.1) (u, t)) =
        ∫ t in Set.Icc u T, g u := by
      have hpt_u : (fun t : ℝ ↦ Tri.indicator (fun p : ℝ × ℝ ↦ g p.1) (u, t)) =
          (Set.Ici u).indicator (fun _ ↦ g u) := by
        ext t; by_cases h : u ≤ t <;> simp [Tri, h]
      have hinter : Set.Ioc 0 T ∩ Set.Ici u = Set.Icc u T := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
        exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hu.1.trans_le h.1, h.2⟩, h.1⟩⟩
      rw [hpt_u, setIntegral_indicator measurableSet_Ici, hinter]
    rw [hsec, setIntegral_const, Real.volume_real_Icc_of_le hu.2, smul_eq_mul]
  have h2 : ∫ q, Tri.indicator (fun p : ℝ × ℝ ↦ g p.1) q ∂(μT.prod μT) =
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, w ((t - s) / T) * c (t - s) := by
    rw [integral_prod_symm _ hTri_prod_int, intervalIntegral.integral_of_le hT.le]
    dsimp only [μT]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hsec : (∫ u in Set.Ioc 0 T, Tri.indicator (fun p : ℝ × ℝ ↦ g p.1) (u, t)) =
        ∫ u in (0 : ℝ)..t, g u := by
      have hpt_t : (fun u : ℝ ↦ Tri.indicator (fun p : ℝ × ℝ ↦ g p.1) (u, t)) =
          (Set.Iic t).indicator g := by
        ext u; by_cases h : u ≤ t <;> simp [Tri, h]
      have hinter : Set.Ioc 0 T ∩ Set.Iic t = Set.Ioc 0 t := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩⟩
      rw [hpt_t, setIntegral_indicator measurableSet_Iic, hinter,
        intervalIntegral.integral_of_le ht.1.le]
    rw [hsec]
    have hsub := intervalIntegral.integral_comp_sub_left (fun u ↦ g u) t (a := 0) (b := t)
    simp only [sub_self, sub_zero] at hsub
    exact hsub.symm
  rw [← h2, h1, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  dsimp only [g]
  field_simp [hT.ne']

/-- Semigroup specialization of the weighted Einstein formula on $L^2_0(\pi)$:
for any bounded measurable weight $w$ continuous within $[0, 1]$ at $0$ with $w(0) = 1$ and an
exponentially decaying semigroup $T_0$ on $L^2_0(\pi)$,
$$\lim_{T \to +\infty} \frac{1}{T}\int_0^T \int_0^t w\!\left(\frac{t - s}{T}\right)
\langle s, T_0(t - s) r \rangle\,\mathrm{d}s\,\mathrm{d}t
= \langle s, -\mathcal{L}_0^{-1} r \rangle.$$ -/
theorem einsteinFormula_limit {E : Type*} [MeasurableSpace E] (π : Measure E) [IsFiniteMeasure π]
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (zeroMeanL2 π))
    {κ C M_w : ℝ} (hκ : 0 < κ) (hb : T₀.HasGrowthBound (-κ) C)
    {w : ℝ → ℝ} (hMw : 0 ≤ M_w) (hw_meas : Measurable w)
    (hw_bdd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |w u| ≤ M_w)
    (hw_zero : w 0 = 1) (hw_cont : ContinuousWithinAt w (Set.Icc 0 1) 0)
    (r s : zeroMeanL2 π) :
    Tendsto (fun T : ℝ ↦
        T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ τ in (0 : ℝ)..t,
          w ((t - τ) / T) *
            ⟪(s : Lp ℝ 2 π),
              ((T₀.realOperator (t - τ) r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ)
      atTop (𝓝 ⟪(s : Lp ℝ 2 π),
        ((-generatorInverse T₀ hκ hb r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ) := by
  have hgk := greenKubo_semigroup_eq_resolvent π T₀ hκ hb (s : Lp ℝ 2 π) r
  have hinv : (-generatorInverse T₀ hκ hb r : zeroMeanL2 π) =
      T₀.resolvent hb 0 (neg_lt_zero.mpr hκ) r := by
    rw [generatorInverse_apply_eq_neg_integral, neg_neg, T₀.resolvent_apply]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
  rw [hinv, ← hgk.2.2.1]
  exact einsteinFormula_corr_limit hMw hw_meas hw_bdd hw_zero hw_cont hgk.2.1

/-- Empirical Einstein estimator
$$\widehat{\alpha}_{K,T}^{\mathrm{Ein}} = \frac{1}{T K}\sum_{k=1}^K
\int_0^T \int_0^t w\!\left(\frac{t - s}{T}\right) R(x_t^k) S(x_s^k)\,\mathrm{d}s\,\mathrm{d}t.$$ -/
noncomputable def einsteinEstimator {E : Type*} (K : ℕ) (T : ℝ) (w : ℝ → ℝ) (R S : E → ℝ)
    (x : Fin K → ℝ → E) : ℝ :=
  (T * (K : ℝ))⁻¹ * ∑ k : Fin K,
    ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, w ((t - s) / T) * (R (x k t) * S (x k s))

lemma einsteinEstimator_def {E : Type*} (K : ℕ) (T : ℝ) (w : ℝ → ℝ) (R S : E → ℝ) :
    einsteinEstimator K T w R S = fun x ↦
      (T * (K : ℝ))⁻¹ * ∑ k : Fin K,
        ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, w ((t - s) / T) * (R (x k t) * S (x k s)) := by
  ext x; rw [einsteinEstimator]

@[simp, grind =]
lemma einsteinEstimator_apply {E : Type*} (K : ℕ) (T : ℝ) (w : ℝ → ℝ) (R S : E → ℝ)
    (x : Fin K → ℝ → E) :
    einsteinEstimator K T w R S x =
      (T * (K : ℝ))⁻¹ * ∑ k : Fin K,
        ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, w ((t - s) / T) * (R (x k t) * S (x k s)) := by
  rw [einsteinEstimator]

/-- Finite-horizon expectation of `einsteinEstimator` for $K > 0$ trajectories with stationary
two-point correlation $c(t - s) = \mathbb{E}[R(X_t^k) S(X_s^k)]$. -/
theorem einsteinEstimator_expectation_eq {E Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [SFinite P] {K : ℕ} (hK : 0 < K) {T : ℝ} (hT : 0 ≤ T)
    (w c : ℝ → ℝ) (R S : E → ℝ) (X : Fin K → ℝ → Ω → E)
    (hint : ∀ k : Fin K, Integrable (fun q : (ℝ × ℝ) × Ω ↦
      Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2}
        (fun p ↦ w ((p.2 - p.1) / T) * (R (X k p.2 q.2) * S (X k p.1 q.2))) q.1)
      (((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T))).prod P))
    (hcorr : ∀ k : Fin K, ∀ t ∈ Set.Ioc 0 T, ∀ s ∈ Set.Ioc 0 t,
      ∫ ω, R (X k t ω) * S (X k s ω) ∂P = c (t - s)) :
    Integrable (fun ω ↦ einsteinEstimator K T w R S (fun k t ↦ X k t ω)) P ∧
      ∫ ω, einsteinEstimator K T w R S (fun k t ↦ X k t ω) ∂P =
        T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, w ((t - s) / T) * c (t - s) := by
  let μT := volume.restrict (Set.Ioc 0 T)
  let Tri : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  have hTri_meas : MeasurableSet Tri := measurableSet_le measurable_fst measurable_snd
  let Z (k : Fin K) (ω : Ω) : ℝ :=
    ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, w ((t - s) / T) * (R (X k t ω) * S (X k s ω))
  have hZ_eq_prod (k : Fin K) : Z k =ᵐ[P] fun ω ↦
      ∫ p, Tri.indicator (fun p' ↦ w ((p'.2 - p'.1) / T) * (R (X k p'.2 ω) * S (X k p'.1 ω))) p
        ∂(μT.prod μT) := by
    filter_upwards [(hint k).prod_left_ae] with ω hω
    dsimp only [Z]
    rw [integral_prod_symm _ hω, intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [intervalIntegral.integral_of_le ht.1.le]
    have hpt_s : (fun s : ℝ ↦
          Tri.indicator (fun p' : ℝ × ℝ ↦ w ((p'.2 - p'.1) / T) * (R (X k p'.2 ω) * S (X k p'.1 ω)))
            (s, t)) =
        (Set.Iic t).indicator (fun s ↦ w ((t - s) / T) * (R (X k t ω) * S (X k s ω))) := by
      ext s; by_cases h : s ≤ t <;> simp [Tri, h]
    have hinter : Set.Ioc 0 T ∩ Set.Iic t = Set.Ioc 0 t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩⟩
    rw [hpt_s, setIntegral_indicator measurableSet_Iic, hinter]
  have hZ_int (k : Fin K) : Integrable (Z k) P :=
    (hint k).integral_prod_right.congr (hZ_eq_prod k).symm
  have hZ_mean (k : Fin K) : ∫ ω, Z k ω ∂P =
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, w ((t - s) / T) * c (t - s) := by
    rw [integral_congr_ae (hZ_eq_prod k), ← integral_prod_symm _ (hint k),
      integral_prod _ (hint k), integral_prod_symm _ (hint k).integral_prod_left,
      intervalIntegral.integral_of_le hT]
    dsimp only [μT]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [intervalIntegral.integral_of_le ht.1.le]
    have hpt : ∀ s ∈ Set.Ioc 0 T,
        (∫ ω, Tri.indicator
          (fun p' : ℝ × ℝ ↦ w ((p'.2 - p'.1) / T) * (R (X k p'.2 ω) * S (X k p'.1 ω)))
          (s, t) ∂P) =
        (Set.Iic t).indicator (fun s' ↦ w ((t - s') / T) * c (t - s')) s := by
      intro s hs
      by_cases hst : s ≤ t
      · have hm1 : (s, t) ∈ Tri := hst
        have hm2 : s ∈ Set.Iic t := hst
        rw [Set.indicator_of_mem hm2]
        simp_rw [Set.indicator_of_mem hm1]
        rw [integral_const_mul, hcorr k t ht s ⟨hs.1, hst⟩]
      · have hm1 : (s, t) ∉ Tri := hst
        have hm2 : s ∉ Set.Iic t := hst
        rw [Set.indicator_of_notMem hm2]
        simp_rw [Set.indicator_of_notMem hm1]
        simp
    have hinter : Set.Ioc 0 T ∩ Set.Iic t = Set.Ioc 0 t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩⟩
    rw [setIntegral_congr_fun measurableSet_Ioc hpt, setIntegral_indicator measurableSet_Iic,
      hinter]
  have hest_int : Integrable (fun ω ↦ einsteinEstimator K T w R S (fun k t ↦ X k t ω)) P := by
    simp_rw [einsteinEstimator_apply]
    exact (integrable_finsetSum Finset.univ fun k _ ↦ hZ_int k).const_mul (T * (K : ℝ))⁻¹
  refine ⟨hest_int, ?_⟩
  simp_rw [einsteinEstimator_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hZ_int k]
  simp_rw [hZ_mean]
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hK_ne]

/-- Asymptotic unbiasedness of `einsteinEstimator` as $T \to +\infty$. -/
theorem einsteinEstimator_tendsto_alpha {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    (π : Measure E) [IsFiniteMeasure π] (P : Measure Ω) [SFinite P]
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (zeroMeanL2 π))
    {κ C M_w : ℝ} (hκ : 0 < κ) (hb : T₀.HasGrowthBound (-κ) C)
    {w : ℝ → ℝ} (hMw : 0 ≤ M_w) (hw_meas : Measurable w)
    (hw_bdd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |w u| ≤ M_w)
    (hw_zero : w 0 = 1) (hw_cont : ContinuousWithinAt w (Set.Icc 0 1) 0)
    (r s : zeroMeanL2 π) {K : ℕ} (hK : 0 < K)
    (R S : E → ℝ) (X : Fin K → ℝ → Ω → E)
    (hint : ∀ T : ℝ, 0 < T → ∀ k : Fin K, Integrable (fun q : (ℝ × ℝ) × Ω ↦
      Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2}
        (fun p ↦ w ((p.2 - p.1) / T) * (R (X k p.2 q.2) * S (X k p.1 q.2))) q.1)
      (((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T))).prod P))
    (hcorr : ∀ T : ℝ, 0 < T → ∀ k : Fin K, ∀ t ∈ Set.Ioc 0 T, ∀ τ ∈ Set.Ioc 0 t,
      ∫ ω, R (X k t ω) * S (X k τ ω) ∂P =
        ⟪(s : Lp ℝ 2 π), ((T₀.realOperator (t - τ) r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ) :
    Tendsto (fun T : ℝ ↦ ∫ ω, einsteinEstimator K T w R S (fun k t ↦ X k t ω) ∂P)
      atTop (𝓝 ⟪(s : Lp ℝ 2 π),
        ((-generatorInverse T₀ hκ hb r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ) := by
  refine (einsteinFormula_limit π T₀ hκ hb hMw hw_meas hw_bdd hw_zero hw_cont r s).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (einsteinEstimator_expectation_eq P hK hT.le w
    (fun u ↦ ⟪(s : Lp ℝ 2 π), ((T₀.realOperator u r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ)
    R S X (hint T hT) (hcorr T hT)).2.symm

/-- Control-variate Einstein estimator combining static $L^2(\pi)$ inner products of approximate
Poisson solutions $\mathfrak{R}, \mathfrak{S}^\star$ with the Einstein estimator applied to the
residuals $R + \mathcal{L}_0 \mathfrak{R}$ and $S + \mathcal{L}_0^\star \mathfrak{S}^\star$. -/
noncomputable def einsteinCvEstimator {E : Type*} [MeasurableSpace E] (π : Measure E)
    (K : ℕ) (T : ℝ) (w : ℝ → ℝ) (L₀ L₀Star : (E → ℝ) → E → ℝ)
    (R S frakR frakSstar : E → ℝ) (x : Fin K → ℝ → E) : ℝ :=
  (∫ y, frakR y * S y ∂π) +
    (∫ y, (R y + L₀ frakR y) * frakSstar y ∂π) +
    einsteinEstimator K T w (fun y ↦ R y + L₀ frakR y) (fun y ↦ S y + L₀Star frakSstar y) x

lemma einsteinCvEstimator_def {E : Type*} [MeasurableSpace E] (π : Measure E)
    (K : ℕ) (T : ℝ) (w : ℝ → ℝ) (L₀ L₀Star : (E → ℝ) → E → ℝ)
    (R S frakR frakSstar : E → ℝ) :
    einsteinCvEstimator π K T w L₀ L₀Star R S frakR frakSstar = fun x ↦
      (∫ y, frakR y * S y ∂π) +
        (∫ y, (R y + L₀ frakR y) * frakSstar y ∂π) +
        einsteinEstimator K T w (fun y ↦ R y + L₀ frakR y)
          (fun y ↦ S y + L₀Star frakSstar y) x := by
  ext x; rw [einsteinCvEstimator]

@[simp, grind =]
lemma einsteinCvEstimator_apply {E : Type*} [MeasurableSpace E] (π : Measure E)
    (K : ℕ) (T : ℝ) (w : ℝ → ℝ) (L₀ L₀Star : (E → ℝ) → E → ℝ)
    (R S frakR frakSstar : E → ℝ) (x : Fin K → ℝ → E) :
    einsteinCvEstimator π K T w L₀ L₀Star R S frakR frakSstar x =
      (∫ y, frakR y * S y ∂π) +
        (∫ y, (R y + L₀ frakR y) * frakSstar y ∂π) +
        einsteinEstimator K T w (fun y ↦ R y + L₀ frakR y)
          (fun y ↦ S y + L₀Star frakSstar y) x := by
  rw [einsteinCvEstimator]

/-- Asymptotic unbiasedness of `einsteinCvEstimator` as $T \to +\infty$. -/
theorem einsteinCvEstimator_tendsto_alpha {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    (π : Measure E) [IsFiniteMeasure π] (P : Measure Ω) [IsProbabilityMeasure P] [SFinite P]
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (zeroMeanL2 π))
    {κ C M_w : ℝ} (hκ : 0 < κ) (hb : T₀.HasGrowthBound (-κ) C)
    {w : ℝ → ℝ} (hMw : 0 ≤ M_w) (hw_meas : Measurable w)
    (hw_bdd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |w u| ≤ M_w)
    (hw_zero : w 0 = 1) (hw_cont : ContinuousWithinAt w (Set.Icc 0 1) 0)
    (r_res s_res : zeroMeanL2 π) {K : ℕ} (hK : 0 < K)
    (L₀ L₀Star L₀Inv : (E → ℝ) → E → ℝ)
    (R S ℛ frakR frakSstar : E → ℝ) (X : Fin K → ℝ → Ω → E)
    (hℛ_S : Integrable (fun x ↦ ℛ x * S x) π)
    (hfrakR_S : Integrable (fun x ↦ frakR x * S x) π)
    (hdiff_Lstar : Integrable (fun x ↦ (ℛ x - frakR x) * L₀Star frakSstar x) π)
    (hpoisson_R : ∀ x, -L₀ ℛ x = R x)
    (hL₀_sub : ∀ x, L₀ (fun y ↦ ℛ y - frakR y) x = L₀ ℛ x - L₀ frakR x)
    (hadj : ∫ x, L₀ (fun y ↦ ℛ y - frakR y) x * frakSstar x ∂π =
      ∫ x, (ℛ x - frakR x) * L₀Star frakSstar x ∂π)
    (hinv_res : ∀ x, -L₀Inv (fun y ↦ R y + L₀ frakR y) x = ℛ x - frakR x)
    (hres_inner :
      ⟪(s_res : Lp ℝ 2 π),
        ((-generatorInverse T₀ hκ hb r_res : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ =
        ∫ x, (-L₀Inv (fun y ↦ R y + L₀ frakR y) x) * (S x + L₀Star frakSstar x) ∂π)
    (hint : ∀ T : ℝ, 0 < T → ∀ k : Fin K, Integrable (fun q : (ℝ × ℝ) × Ω ↦
      Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2}
        (fun p ↦ w ((p.2 - p.1) / T) *
          ((R (X k p.2 q.2) + L₀ frakR (X k p.2 q.2)) *
            (S (X k p.1 q.2) + L₀Star frakSstar (X k p.1 q.2)))) q.1)
      (((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T))).prod P))
    (hcorr : ∀ T : ℝ, 0 < T → ∀ k : Fin K, ∀ t ∈ Set.Ioc 0 T, ∀ τ ∈ Set.Ioc 0 t,
      ∫ ω, (R (X k t ω) + L₀ frakR (X k t ω)) *
          (S (X k τ ω) + L₀Star frakSstar (X k τ ω)) ∂P =
        ⟪(s_res : Lp ℝ 2 π),
          ((T₀.realOperator (t - τ) r_res : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ) :
    Tendsto (fun T : ℝ ↦
        ∫ ω, einsteinCvEstimator π K T w L₀ L₀Star R S frakR frakSstar (fun k t ↦ X k t ω) ∂P)
      atTop (𝓝 (∫ x, ℛ x * S x ∂π)) := by
  let R_res : E → ℝ := fun y ↦ R y + L₀ frakR y
  let S_res : E → ℝ := fun y ↦ S y + L₀Star frakSstar y
  let c_det : ℝ := (∫ y, frakR y * S y ∂π) + ∫ y, R_res y * frakSstar y ∂π
  have hbase := einsteinEstimator_tendsto_alpha π P T₀ hκ hb hMw hw_meas hw_bdd hw_zero hw_cont
    r_res s_res hK R_res S_res X hint hcorr
  have hcv : ∫ x, ℛ x * S x ∂π =
      c_det + ⟪(s_res : Lp ℝ 2 π),
        ((-generatorInverse T₀ hκ hb r_res : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ := by
    have h1 := (
      have hres_eq (x : E) : R x + L₀ frakR x = -L₀ (fun y ↦ ℛ y - frakR y) x := by
        rw [hL₀_sub x]; linarith [hpoisson_R x]
      have hmid : ∫ x, (R x + L₀ frakR x) * frakSstar x ∂π =
          -∫ x, (ℛ x - frakR x) * L₀Star frakSstar x ∂π := by
        have hfun : (fun x ↦ (R x + L₀ frakR x) * frakSstar x) =
            fun x ↦ -(L₀ (fun y ↦ ℛ y - frakR y) x * frakSstar x) := by
          ext x; rw [hres_eq x]; ring
        rw [hfun, integral_neg, hadj]
      have hdiff_S : Integrable (fun x ↦ (ℛ x - frakR x) * S x) π :=
        (hℛ_S.sub hfrakR_S).congr (.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
      have hthird : ∫ x, (-L₀Inv (fun y ↦ R y + L₀ frakR y) x) * (S x + L₀Star frakSstar x) ∂π =
          (∫ x, ℛ x * S x ∂π - ∫ x, frakR x * S x ∂π) +
            ∫ x, (ℛ x - frakR x) * L₀Star frakSstar x ∂π := by
        have hfun :
            (fun x ↦ (-L₀Inv (fun y ↦ R y + L₀ frakR y) x) * (S x + L₀Star frakSstar x)) =
            fun x ↦ (ℛ x - frakR x) * S x + (ℛ x - frakR x) * L₀Star frakSstar x := by
          ext x; rw [hinv_res x]; ring
        have hsub_eq : ∫ x, (ℛ x - frakR x) * S x ∂π =
            ∫ x, ℛ x * S x ∂π - ∫ x, frakR x * S x ∂π := by
          rw [← integral_sub hℛ_S hfrakR_S]
          exact integral_congr_ae (.of_forall fun _ ↦ by ring)
        rw [hfun, integral_add hdiff_S hdiff_Lstar, hsub_eq]
      show ∫ x, ℛ x * S x ∂π = c_det +
        ∫ x, (-L₀Inv (fun y ↦ R y + L₀ frakR y) x) * (S x + L₀Star frakSstar x) ∂π by
        dsimp only [c_det, R_res]; rw [hmid, hthird]; ring)
    rw [h1, hres_inner]
  rw [hcv]
  refine ((tendsto_const_nhds (x := c_det)).add hbase).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hest_int := (einsteinEstimator_expectation_eq P hK hT.le w
    (fun u ↦ ⟪(s_res : Lp ℝ 2 π),
      ((T₀.realOperator u r_res : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ)
    R_res S_res X (hint T hT) (hcorr T hT)).1
  simp_rw [einsteinCvEstimator_apply]
  change c_det + ∫ ω, einsteinEstimator K T w R_res S_res (fun k t ↦ X k t ω) ∂P =
    ∫ ω, (c_det + einsteinEstimator K T w R_res S_res (fun k t ↦ X k t ω)) ∂P
  rw [integral_add (integrable_const c_det) hest_int, integral_const, probReal_univ, one_smul]

/-- Exact-Poisson zero-variance optimality of `einsteinCvEstimator`:
if either $\mathfrak{R} = \mathcal{R}$ or $S + \mathcal{L}_0^\star \mathfrak{S}^\star = 0$,
then `einsteinCvEstimator` is pathwise constant equal to $\int \mathcal{R} S\,\mathrm{d}\pi$ and
has zero variance for every $K$ and $T$. -/
theorem einsteinCvEstimator_exact_zero_variance {E Ω : Type*} [MeasurableSpace E]
    {mΩ : MeasurableSpace Ω} (π : Measure E) (P : Measure Ω) [IsProbabilityMeasure P]
    (K : ℕ) (T : ℝ) (w : ℝ → ℝ) (L₀ L₀Star : (E → ℝ) → E → ℝ)
    {R S ℛ frakR frakSstar : E → ℝ} (X : Fin K → ℝ → Ω → E)
    (hℛ_S : Integrable (fun x ↦ ℛ x * S x) π)
    (hfrakR_S : Integrable (fun x ↦ frakR x * S x) π)
    (hpoisson_R : ∀ x, -L₀ ℛ x = R x)
    (hL₀_sub : ∀ x, L₀ (fun y ↦ ℛ y - frakR y) x = L₀ ℛ x - L₀ frakR x)
    (hadj : ∫ x, L₀ (fun y ↦ ℛ y - frakR y) x * frakSstar x ∂π =
      ∫ x, (ℛ x - frakR x) * L₀Star frakSstar x ∂π)
    (hexact : frakR = ℛ ∨ (∀ x, S x + L₀Star frakSstar x = 0)) :
    (∀ ω, einsteinCvEstimator π K T w L₀ L₀Star R S frakR frakSstar (fun k t ↦ X k t ω) =
      ∫ x, ℛ x * S x ∂π) ∧
    variance (fun ω ↦
      einsteinCvEstimator π K T w L₀ L₀Star R S frakR frakSstar (fun k t ↦ X k t ω)) P = 0 := by
  have hval : ∀ ω, einsteinCvEstimator π K T w L₀ L₀Star R S frakR frakSstar (fun k t ↦ X k t ω) =
      ∫ x, ℛ x * S x ∂π := by
    intro ω
    rw [einsteinCvEstimator_apply]
    rcases hexact with hR_eq | hS0
    · rw [hR_eq]
      have hR0 (y : E) : R y + L₀ ℛ y = 0 := by linarith [hpoisson_R y]
      simp [einsteinEstimator_apply, hR0]
    · have hein0 : einsteinEstimator K T w (fun y ↦ R y + L₀ frakR y)
          (fun y ↦ S y + L₀Star frakSstar y) (fun k t ↦ X k t ω) = 0 := by
        simp [einsteinEstimator_apply, hS0]
      have hres_eq (x : E) : R x + L₀ frakR x = -L₀ (fun y ↦ ℛ y - frakR y) x := by
        rw [hL₀_sub x]; linarith [hpoisson_R x]
      have hmid : ∫ x, (R x + L₀ frakR x) * frakSstar x ∂π =
          -∫ x, (ℛ x - frakR x) * L₀Star frakSstar x ∂π := by
        have hfun : (fun x ↦ (R x + L₀ frakR x) * frakSstar x) =
            fun x ↦ -(L₀ (fun y ↦ ℛ y - frakR y) x * frakSstar x) := by
          ext x; rw [hres_eq x]; ring
        rw [hfun, integral_neg, hadj]
      have hL_eq_S : (fun x ↦ (ℛ x - frakR x) * L₀Star frakSstar x) =
          fun x ↦ -((ℛ x - frakR x) * S x) := by
        ext x; have hx : L₀Star frakSstar x = -S x := by linarith [hS0 x]
        rw [hx]; ring
      have hsub_eq : ∫ x, (ℛ x - frakR x) * S x ∂π =
          ∫ x, ℛ x * S x ∂π - ∫ x, frakR x * S x ∂π := by
        rw [← integral_sub hℛ_S hfrakR_S]
        exact integral_congr_ae (.of_forall fun _ ↦ by ring)
      rw [hein0, add_zero, hmid, hL_eq_S, integral_neg, neg_neg, hsub_eq]
      ring
  refine ⟨hval, ?_⟩
  rw [show (fun ω ↦ einsteinCvEstimator π K T w L₀ L₀Star R S frakR frakSstar (fun k t ↦ X k t ω)) =
      fun _ ↦ ∫ x, ℛ x * S x ∂π from funext hval, variance_eq_integral aemeasurable_const]
  simp [integral_const, probReal_univ]

end EinsteinFormulas

/-! ### 2. Lag-Window Weight Functions -/

section EinsteinWeights

/-- Constant lag-window weight $w(t) = 1$ on $[0, 1]$ and $0$ outside $[0, 1]$. -/
noncomputable def einsteinWeightConstant (t : ℝ) : ℝ :=
  if t ∈ Set.Icc (0 : ℝ) 1 then 1 else 0

lemma einsteinWeightConstant_def :
    einsteinWeightConstant = fun t ↦ if t ∈ Set.Icc (0 : ℝ) 1 then 1 else 0 := by
  ext t; rw [einsteinWeightConstant]

@[simp, grind =]
lemma einsteinWeightConstant_apply (t : ℝ) :
    einsteinWeightConstant t = if t ∈ Set.Icc (0 : ℝ) 1 then 1 else 0 := by
  rw [einsteinWeightConstant]

/-- Bartlett triangular lag-window weight $w(t) = 1 - t$ on $[0, 1]$ and $0$ outside $[0, 1]$. -/
noncomputable def einsteinWeightBartlett (t : ℝ) : ℝ :=
  if t ∈ Set.Icc (0 : ℝ) 1 then 1 - t else 0

lemma einsteinWeightBartlett_def :
    einsteinWeightBartlett = fun t ↦ if t ∈ Set.Icc (0 : ℝ) 1 then 1 - t else 0 := by
  ext t; rw [einsteinWeightBartlett]

@[simp, grind =]
lemma einsteinWeightBartlett_apply (t : ℝ) :
    einsteinWeightBartlett t = if t ∈ Set.Icc (0 : ℝ) 1 then 1 - t else 0 := by
  rw [einsteinWeightBartlett]

/-- Parzen cubic spline lag-window weight $w(t) = 1 - 6t^2 + 6t^3$ for $0 \le t \le 1/2$,
$w(t) = 2(1 - t)^3$ for $1/2 < t \le 1$, and $0$ outside $[0, 1]$. -/
noncomputable def einsteinWeightParzen (t : ℝ) : ℝ :=
  if t ∈ Set.Icc (0 : ℝ) 1 then
    if t ≤ (1 / 2 : ℝ) then 1 - 6 * t ^ 2 + 6 * t ^ 3 else 2 * (1 - t) ^ 3
  else 0

lemma einsteinWeightParzen_def :
    einsteinWeightParzen = fun t ↦
      if t ∈ Set.Icc (0 : ℝ) 1 then
        if t ≤ (1 / 2 : ℝ) then 1 - 6 * t ^ 2 + 6 * t ^ 3 else 2 * (1 - t) ^ 3
      else 0 := by
  ext t; rw [einsteinWeightParzen]

@[simp, grind =]
lemma einsteinWeightParzen_apply (t : ℝ) :
    einsteinWeightParzen t =
      if t ∈ Set.Icc (0 : ℝ) 1 then
        if t ≤ (1 / 2 : ℝ) then 1 - 6 * t ^ 2 + 6 * t ^ 3 else 2 * (1 - t) ^ 3
      else 0 := by
  rw [einsteinWeightParzen]

/-- Tukey–Hanning raised-cosine lag-window weight $w(t) = \frac{1 + \cos(\pi t)}{2}$ on $[0, 1]$
and $0$ outside $[0, 1]$. -/
noncomputable def einsteinWeightTukeyHanning (t : ℝ) : ℝ :=
  if t ∈ Set.Icc (0 : ℝ) 1 then (1 + Real.cos (Real.pi * t)) / 2 else 0

lemma einsteinWeightTukeyHanning_def :
    einsteinWeightTukeyHanning = fun t ↦
      if t ∈ Set.Icc (0 : ℝ) 1 then (1 + Real.cos (Real.pi * t)) / 2 else 0 := by
  ext t; rw [einsteinWeightTukeyHanning]

@[simp, grind =]
lemma einsteinWeightTukeyHanning_apply (t : ℝ) :
    einsteinWeightTukeyHanning t =
      if t ∈ Set.Icc (0 : ℝ) 1 then (1 + Real.cos (Real.pi * t)) / 2 else 0 := by
  rw [einsteinWeightTukeyHanning]

/-- Parzen–Riesz quadratic lag-window weight $w(t) = 1 - t^2$ on $[0, 1]$ and $0$ outside
$[0, 1]$. -/
noncomputable def einsteinWeightParzenRiesz (t : ℝ) : ℝ :=
  if t ∈ Set.Icc (0 : ℝ) 1 then 1 - t ^ 2 else 0

lemma einsteinWeightParzenRiesz_def :
    einsteinWeightParzenRiesz = fun t ↦ if t ∈ Set.Icc (0 : ℝ) 1 then 1 - t ^ 2 else 0 := by
  ext t; rw [einsteinWeightParzenRiesz]

@[simp, grind =]
lemma einsteinWeightParzenRiesz_apply (t : ℝ) :
    einsteinWeightParzenRiesz t = if t ∈ Set.Icc (0 : ℝ) 1 then 1 - t ^ 2 else 0 := by
  rw [einsteinWeightParzenRiesz]

/-- Parzen–Geometric rational lag-window weight $w(t) = \frac{1}{1 + t}$ on $[0, 1]$ and $0$
outside $[0, 1]$. -/
noncomputable def einsteinWeightParzenGeometric (t : ℝ) : ℝ :=
  if t ∈ Set.Icc (0 : ℝ) 1 then (1 + t)⁻¹ else 0

lemma einsteinWeightParzenGeometric_def :
    einsteinWeightParzenGeometric = fun t ↦ if t ∈ Set.Icc (0 : ℝ) 1 then (1 + t)⁻¹ else 0 := by
  ext t; rw [einsteinWeightParzenGeometric]

@[simp, grind =]
lemma einsteinWeightParzenGeometric_apply (t : ℝ) :
    einsteinWeightParzenGeometric t = if t ∈ Set.Icc (0 : ℝ) 1 then (1 + t)⁻¹ else 0 := by
  rw [einsteinWeightParzenGeometric]

/-- Parzen–Cauchy rational lag-window weight $w(t) = \frac{1}{1 + t^2}$ on $[0, 1]$ and $0$
outside $[0, 1]$. -/
noncomputable def einsteinWeightParzenCauchy (t : ℝ) : ℝ :=
  if t ∈ Set.Icc (0 : ℝ) 1 then (1 + t ^ 2)⁻¹ else 0

lemma einsteinWeightParzenCauchy_def :
    einsteinWeightParzenCauchy = fun t ↦ if t ∈ Set.Icc (0 : ℝ) 1 then (1 + t ^ 2)⁻¹ else 0 := by
  ext t; rw [einsteinWeightParzenCauchy]

@[simp, grind =]
lemma einsteinWeightParzenCauchy_apply (t : ℝ) :
    einsteinWeightParzenCauchy t = if t ∈ Set.Icc (0 : ℝ) 1 then (1 + t ^ 2)⁻¹ else 0 := by
  rw [einsteinWeightParzenCauchy]

/-- Normalization, continuity on $[0, 1]$, unit-interval bounds, and compact support of
`einsteinWeightConstant`. -/
theorem einsteinWeightConstant_props :
    einsteinWeightConstant 0 = 1 ∧
      ContinuousOn einsteinWeightConstant (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ einsteinWeightConstant t ∧ einsteinWeightConstant t ≤ 1) ∧
      (∀ t ∉ Set.Icc (0 : ℝ) 1, einsteinWeightConstant t = 0) := by
  refine ⟨by simp, ?_, fun t ht ↦ by simp [ht], fun t ht ↦ by simp [ht]⟩
  exact (continuousOn_const (c := (1 : ℝ))).congr fun t ht ↦ by simp [ht]

/-- Normalization, continuity on $[0, 1]$, unit-interval bounds, and compact support of
`einsteinWeightBartlett`. -/
theorem einsteinWeightBartlett_props :
    einsteinWeightBartlett 0 = 1 ∧
      ContinuousOn einsteinWeightBartlett (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ einsteinWeightBartlett t ∧ einsteinWeightBartlett t ≤ 1) ∧
      (∀ t ∉ Set.Icc (0 : ℝ) 1, einsteinWeightBartlett t = 0) := by
  refine ⟨by simp, ?_, fun t ht ↦ ?_, fun t ht ↦ by simp [ht]⟩
  · exact ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id).congr fun t ht ↦ by simp [ht]
  · simp only [einsteinWeightBartlett_apply, ht, ↓reduceIte]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Normalization, continuity across the spline knot $t = 1/2$ on $[0, 1]$, unit-interval bounds,
and compact support of `einsteinWeightParzen`. -/
theorem einsteinWeightParzen_props :
    einsteinWeightParzen 0 = 1 ∧
      ContinuousOn einsteinWeightParzen (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ einsteinWeightParzen t ∧ einsteinWeightParzen t ≤ 1) ∧
      (∀ t ∉ Set.Icc (0 : ℝ) 1, einsteinWeightParzen t = 0) := by
  refine ⟨by norm_num [einsteinWeightParzen_apply], ?_, fun t ht ↦ ?_, fun t ht ↦ by simp [ht]⟩
  · let g : ℝ → ℝ := fun t ↦
      if t ≤ (1 / 2 : ℝ) then 1 - 6 * t ^ 2 + 6 * t ^ 3 else 2 * (1 - t) ^ 3
    have hg_cont : Continuous g := by
      refine Continuous.if_le
        ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).add
          (continuous_const.mul (continuous_pow 3)))
        (continuous_const.mul ((continuous_const.sub continuous_id).pow 3))
        continuous_id continuous_const fun t ht ↦ ?_
      rw [ht]; norm_num
    exact hg_cont.continuousOn.congr fun t ht ↦ by simp [g, ht]
  · simp only [einsteinWeightParzen_apply, ht, ↓reduceIte]
    by_cases hhalf : t ≤ (1 / 2 : ℝ)
    · simp only [hhalf, ↓reduceIte]
      have ht0 := ht.1
      have ht1 := ht.2
      constructor
      · nlinarith [sq_nonneg (t - 1 / 2), mul_nonneg ht0 (sq_nonneg (t - 1 / 2))]
      · nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1)]
    · simp only [hhalf, ↓reduceIte]
      have hgt : (1 / 2 : ℝ) < t := lt_of_not_ge hhalf
      have hsub_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hsub_le : 1 - t ≤ 1 / 2 := by linarith
      constructor
      · exact mul_nonneg zero_le_two (pow_nonneg hsub_nn 3)
      · have hp : (1 - t) ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hsub_nn hsub_le 3
        linarith

/-- Normalization, continuity on $[0, 1]$, unit-interval bounds, and compact support of
`einsteinWeightTukeyHanning`. -/
theorem einsteinWeightTukeyHanning_props :
    einsteinWeightTukeyHanning 0 = 1 ∧
      ContinuousOn einsteinWeightTukeyHanning (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ einsteinWeightTukeyHanning t ∧ einsteinWeightTukeyHanning t ≤ 1) ∧
      (∀ t ∉ Set.Icc (0 : ℝ) 1, einsteinWeightTukeyHanning t = 0) := by
  refine ⟨by simp, ?_, fun t ht ↦ ?_, fun t ht ↦ by simp [ht]⟩
  · exact ((((continuous_const (y := (1 : ℝ))).add
      (Real.continuous_cos.comp ((continuous_const (y := Real.pi)).mul continuous_id))).div_const 2)
      |>.continuousOn.congr fun t ht ↦ by simp [ht])
  · simp only [einsteinWeightTukeyHanning_apply, ht, ↓reduceIte]
    exact ⟨by linarith [Real.neg_one_le_cos (Real.pi * t)],
      by linarith [Real.cos_le_one (Real.pi * t)]⟩

/-- Normalization, continuity on $[0, 1]$, unit-interval bounds, and compact support of
`einsteinWeightParzenRiesz`. -/
theorem einsteinWeightParzenRiesz_props :
    einsteinWeightParzenRiesz 0 = 1 ∧
      ContinuousOn einsteinWeightParzenRiesz (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ einsteinWeightParzenRiesz t ∧ einsteinWeightParzenRiesz t ≤ 1) ∧
      (∀ t ∉ Set.Icc (0 : ℝ) 1, einsteinWeightParzenRiesz t = 0) := by
  refine ⟨by simp, ?_, fun t ht ↦ ?_, fun t ht ↦ by simp [ht]⟩
  · exact ((continuousOn_const (c := (1 : ℝ))).sub (continuousOn_id.pow 2)).congr
      fun t ht ↦ by simp [ht]
  · simp only [einsteinWeightParzenRiesz_apply, ht, ↓reduceIte]
    have hsq_le : t ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ ht.1 ht.2 2
    exact ⟨by linarith, by linarith [sq_nonneg t]⟩

/-- Normalization, continuity on $[0, 1]$, unit-interval bounds, and compact support of
`einsteinWeightParzenGeometric`. -/
theorem einsteinWeightParzenGeometric_props :
    einsteinWeightParzenGeometric 0 = 1 ∧
      ContinuousOn einsteinWeightParzenGeometric (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ einsteinWeightParzenGeometric t ∧ einsteinWeightParzenGeometric t ≤ 1) ∧
      (∀ t ∉ Set.Icc (0 : ℝ) 1, einsteinWeightParzenGeometric t = 0) := by
  refine ⟨by simp, ?_, fun t ht ↦ ?_, fun t ht ↦ by simp [ht]⟩
  · exact (((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).inv₀
      fun t ht ↦ by simp only [Pi.add_apply, id_eq]; linarith [ht.1]).congr
      fun t ht ↦ by simp [ht]
  · simp only [einsteinWeightParzenGeometric_apply, ht, ↓reduceIte]
    have hpos : 0 < 1 + t := by linarith [ht.1]
    exact ⟨inv_nonneg.mpr hpos.le, inv_le_one_of_one_le₀ (by linarith [ht.1])⟩

/-- Normalization, continuity on $[0, 1]$, unit-interval bounds, and compact support of
`einsteinWeightParzenCauchy`. -/
theorem einsteinWeightParzenCauchy_props :
    einsteinWeightParzenCauchy 0 = 1 ∧
      ContinuousOn einsteinWeightParzenCauchy (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ einsteinWeightParzenCauchy t ∧ einsteinWeightParzenCauchy t ≤ 1) ∧
      (∀ t ∉ Set.Icc (0 : ℝ) 1, einsteinWeightParzenCauchy t = 0) := by
  refine ⟨by simp, ?_, fun t ht ↦ ?_, fun t ht ↦ by simp [ht]⟩
  · exact (((continuousOn_const (c := (1 : ℝ))).add (continuousOn_id.pow 2)).inv₀ fun t _ ↦
      by simp only [Pi.add_apply, Pi.pow_apply, id_eq]; positivity).congr fun t ht ↦ by simp [ht]
  · simp only [einsteinWeightParzenCauchy_apply, ht, ↓reduceIte]
    have hpos : 0 < 1 + t ^ 2 := by positivity
    exact ⟨inv_nonneg.mpr hpos.le, inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])⟩

/-- Exact Einstein asymptotic-variance weight integral for `einsteinWeightConstant`:
$\int_0^1 (1 - u)\,w_{\mathrm{const}}(u)^2\,\mathrm{d}u = \frac{1}{2}$. -/
theorem einsteinWeightConstant_var_integral :
    (∫ u in (0 : ℝ)..1, (1 - u) * (einsteinWeightConstant u) ^ 2) = (1 / 2 : ℝ) := by
  have hcongr : Set.EqOn (fun u : ℝ ↦ (1 - u) * (einsteinWeightConstant u) ^ 2)
      (fun u ↦ 1 - u) (Set.uIcc 0 1) := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    simp [hu]
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - u) u := fun u _ ↦ by
    have h1 := (hasDerivAt_id u).sub (((hasDerivAt_id u).pow 2).div_const 2)
    exact h1.congr_deriv (by simp only [id_eq]; ring)
  have hint : IntervalIntegrable (fun u : ℝ ↦ 1 - u) volume 0 1 :=
    (continuous_const.sub continuous_id).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-- Exact Einstein asymptotic-variance weight integral for `einsteinWeightBartlett`:
$\int_0^1 (1 - u)\,w_{\mathrm{Bartlett}}(u)^2\,\mathrm{d}u = \int_0^1 (1 - u)^3\,\mathrm{d}u =
\frac{1}{4}$. -/
theorem einsteinWeightBartlett_var_integral :
    (∫ u in (0 : ℝ)..1, (1 - u) * (einsteinWeightBartlett u) ^ 2) = (1 / 4 : ℝ) := by
  have hcongr : Set.EqOn (fun u : ℝ ↦ (1 - u) * (einsteinWeightBartlett u) ^ 2)
      (fun u ↦ (1 - u) ^ 3) (Set.uIcc 0 1) := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    simp only [einsteinWeightBartlett_apply, hu, ↓reduceIte]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ -(1 / 4 : ℝ) * (1 - x) ^ 4) ((1 - u) ^ 3) u := by
    intro u _
    have h1 :=
      (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).pow 4).const_mul (-(1 / 4 : ℝ))
    exact h1.congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
  have hint : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ 3) volume 0 1 :=
    ((continuous_const.sub continuous_id).pow 3).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

end EinsteinWeights

end Papers.arxiv_2605_10507
