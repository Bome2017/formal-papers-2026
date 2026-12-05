module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato de Paula, Helena Mouriño, Tiago Dias
   Domingues, "Parametric ROC Analysis and Optimal Cutoff Selection under Scale Mixtures of
   Skew-Normal Distributions: A Decision-Theoretic Framework with Asymptotic Inference",
   arXiv:2605.07829 (v1), https://arxiv.org/abs/2605.07829v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_07829.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Parametric ROC Geometry, Bamber's AUC Theorem, and MLR Optimal Cutoff Theory

Proofs for Sections 4 and 5.1–5.4 of de Paula, Mouriño, and Domingues (`arXiv:2605.07829v1`)
under standard Lean axioms.

## Main declarations

* `rocCurve_mem_Icc`, `monotoneOn_rocCurve`, `rocCurve_fpf_eq_tpf`, `deriv_tpf_div_deriv_fpf`,
  `hasDerivAt_rocCurve`: ROC bounds, monotonicity, quantile inversion, and both parametric and
  tangent-slope forms of the ROC likelihood-ratio slope identity.
* `nonempty_youdenMaximizerSet`, `hasDerivAt_youdenIndex`,
  `likelihoodRatio_eq_one_of_mem_youdenMaximizerSet`: Youden maximiser existence, derivative, and
  unit likelihood-ratio condition.
* `rocIntegralAuc_eq_integral_quantile`, `rocIntegralAuc_eq_prob_gt`,
  `rocIntegralAuc_eq_distributionalAuc`, `abs_integral_sub_trapezoidal_le`,
  `abs_rocIntegralAuc_sub_trapezoidalAucApprox_le`: Bamber's theorem and sharp $M / (12 h^2)$
  composite trapezoidal error bound.
* `hasDerivAt_misclassificationRisk`, `estimatingFunction_eq_zero_iff_likelihoodRatio`,
  `nonempty_optimalCutoffSet`, `estimatingFunction_eq_zero_of_mem_optimalCutoffSet`,
  `likelihoodRatio_eq_costPrevRatio_of_mem_optimalCutoffSet`,
  `existsUnique_optimalCutoff_of_mlr`, `existsUnique_optimalCutoff_of_mlr_Icc`,
  `existsUnique_youdenCutoff_of_mlr`, `optimalCutoff_lt_iff_costPrevRatio_lt`: Propositions 5.2,
  5.3, and 5.7, symmetric Youden specialization, and strict monotonicity in `costPrevRatio`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2605.07829v1`):
* `\label{sec:roc}`:
  `rocCurve_mem_Icc`, `monotoneOn_rocCurve`, `quantile_one_sub_fpf_eq`, `rocCurve_fpf_eq_tpf`,
  `hasDerivAt_fpf`, `hasDerivAt_tpf`, `deriv_tpf_div_deriv_fpf`, `hasDerivAt_rocCurve`,
  `deriv_rocCurve_fpf`.
* `\label{subsec:youden}`:
  `nonempty_youdenMaximizerSet`, `hasDerivAt_youdenIndex`,
  `likelihoodRatio_eq_one_of_mem_youdenMaximizerSet`,
  `hasDerivAt_rocCurve_one_of_mem_youdenMaximizerSet`.
* `\label{subsec:auc}`: `rocIntegralAuc_eq_integral_quantile`, `rocIntegralAuc_eq_prob_gt`,
  `rocIntegralAuc_eq_distributionalAuc`, `abs_integral_sub_trapezoidal_le`,
  `abs_rocIntegralAuc_sub_trapezoidalAucApprox_le`.
* `\label{sec:cutoff}`:
  `hasDerivAt_misclassificationRisk`, `estimatingFunction_eq_zero_iff_likelihoodRatio`,
  `costPrevRatio_eq_one_iff`, `optimalCutoffSet_eq_youdenMaximizerSet`,
  `nonempty_optimalCutoffSet`, `estimatingFunction_eq_zero_of_mem_optimalCutoffSet`,
  `likelihoodRatio_eq_costPrevRatio_of_mem_optimalCutoffSet`,
  `hasDerivAt_rocCurve_costPrevRatio_of_mem_optimalCutoffSet`, `estimatingFunction_eq_mul_sub_one`,
  `existsUnique_optimalCutoff_of_mlr`, `existsUnique_optimalCutoff_of_mlr_Icc`,
  `existsUnique_youdenCutoff_of_mlr`, `optimalCutoff_lt_iff_costPrevRatio_lt`,
  `optimalCutoff_lt_of_costPrevRatio_lt`, `optimalCutoff_eq_youdenCutoff_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_07829

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators

/-! ### 1. Parametric ROC Curve and Slope Identity (Section 4.1) -/

/-- `rocCurve P₀ P₁ r` takes values in `[0, 1]` for all `r : ℝ`. -/
theorem rocCurve_mem_Icc (P₀ P₁ : Measure ℝ) (r : ℝ) : rocCurve P₀ P₁ r ∈ Icc 0 1 := by
  rw [rocCurve_apply]
  exact ⟨sub_nonneg.mpr (cdf_le_one (μ := P₁) _), sub_le_self 1 (cdf_nonneg (μ := P₁) _)⟩

/-- `rocCurve P₀ P₁` is monotone non-decreasing on `(0, 1)`. -/
theorem monotoneOn_rocCurve (P₀ P₁ : Measure ℝ) : MonotoneOn (rocCurve P₀ P₁) (Ioo 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hr
  rw [rocCurve_apply, rocCurve_apply]
  have hu₂ : 1 - r₂ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr₂.2], by linarith [hr₂.1]⟩
  have hu₁ : 1 - r₁ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr₁.2], by linarith [hr₁.1]⟩
  linarith [monotone_cdf (μ := P₁) (P₀.monotoneOn_quantile hu₂ hu₁ (by linarith))]

/-- Quantile inversion of `fpf`: when `cdf P₀` is strictly increasing on `cdf P₀ ⁻¹' Ioo 0 1` and
`fpf P₀ c ∈ (0, 1)`, `P₀.quantile (1 - fpf P₀ c) = c`. -/
theorem quantile_one_sub_fpf_eq {P₀ : Measure ℝ}
    (hmono : StrictMonoOn (cdf P₀) (cdf P₀ ⁻¹' Ioo 0 1)) {c : ℝ} (hc : fpf P₀ c ∈ Ioo 0 1) :
    P₀.quantile (1 - fpf P₀ c) = c := by
  have hsub : 1 - fpf P₀ c = cdf P₀ c := by rw [fpf_apply]; ring
  rw [hsub]
  exact P₀.quantile_cdf hmono ⟨by rw [← hsub]; linarith [hc.2], by rw [← hsub]; linarith [hc.1]⟩

/-- Operating-point recovery (`\eqref{eq:roc-smsn}`): `rocCurve P₀ P₁ (fpf P₀ c) = tpf P₁ c`. -/
theorem rocCurve_fpf_eq_tpf {P₀ : Measure ℝ} (P₁ : Measure ℝ)
    (hmono : StrictMonoOn (cdf P₀) (cdf P₀ ⁻¹' Ioo 0 1)) {c : ℝ} (hc : fpf P₀ c ∈ Ioo 0 1) :
    rocCurve P₀ P₁ (fpf P₀ c) = tpf P₁ c := by
  rw [rocCurve_apply, quantile_one_sub_fpf_eq hmono hc, tpf_apply]

/-- Threshold derivative of `fpf P₀`. -/
theorem hasDerivAt_fpf {P₀ : Measure ℝ} {f₀ : ℝ → ℝ} {c : ℝ}
    (hF₀ : HasDerivAt (cdf P₀) (f₀ c) c) : HasDerivAt (fpf P₀) (-f₀ c) c := by
  rw [fpf_def]; exact hF₀.const_sub 1

/-- Threshold derivative of `tpf P₁`. -/
theorem hasDerivAt_tpf {P₁ : Measure ℝ} {f₁ : ℝ → ℝ} {c : ℝ}
    (hF₁ : HasDerivAt (cdf P₁) (f₁ c) c) : HasDerivAt (tpf P₁) (-f₁ c) c := by
  rw [tpf_def]; exact hF₁.const_sub 1

/-- Parametric ROC slope identity (`\eqref{eq:roc-slope}`, Remark `\ref{rem:roc-geometry}`):
`(deriv (tpf P₁) c) / (deriv (fpf P₀) c) = likelihoodRatio f₀ f₁ c` when `f₀ c ≠ 0`. -/
theorem deriv_tpf_div_deriv_fpf {P₀ P₁ : Measure ℝ} {f₀ f₁ : ℝ → ℝ} {c : ℝ}
    (hF₀ : HasDerivAt (cdf P₀) (f₀ c) c) (hF₁ : HasDerivAt (cdf P₁) (f₁ c) c) (hf₀ : f₀ c ≠ 0) :
    deriv (tpf P₁) c / deriv (fpf P₀) c = likelihoodRatio f₀ f₁ c := by
  rw [(hasDerivAt_tpf hF₁).deriv, (hasDerivAt_fpf hF₀).deriv, likelihoodRatio_apply,
    div_eq_div_iff (neg_ne_zero.mpr hf₀) hf₀]
  ring

/-- Genuine ROC curve tangent derivative (`\eqref{eq:roc-slope}`, Remark `\ref{rem:roc-geometry}`):
`rocCurve P₀ P₁` has derivative `likelihoodRatio f₀ f₁ c` at `r = fpf P₀ c ∈ (0, 1)`. -/
theorem hasDerivAt_rocCurve {P₀ P₁ : Measure ℝ} {f₀ f₁ : ℝ → ℝ} {c : ℝ}
    (hcont : Continuous (cdf P₀)) (hmono : StrictMonoOn (cdf P₀) (cdf P₀ ⁻¹' Ioo 0 1))
    (hc : fpf P₀ c ∈ Ioo 0 1) (hF₀ : HasDerivAt (cdf P₀) (f₀ c) c)
    (hF₁ : HasDerivAt (cdf P₁) (f₁ c) c) (hf₀ : 0 < f₀ c) :
    HasDerivAt (rocCurve P₀ P₁) (likelihoodRatio f₀ f₁ c) (fpf P₀ c) := by
  set r₀ := fpf P₀ c
  have hu₀ : 1 - r₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have hq_eq : P₀.quantile (1 - r₀) = c := quantile_one_sub_fpf_eq hmono hc
  have hq_cont : ContinuousAt P₀.quantile (1 - r₀) :=
    (P₀.continuousOn_quantile hmono).continuousAt (Ioo_mem_nhds hu₀.1 hu₀.2)
  have hfg : ∀ᶠ u in 𝓝 (1 - r₀), cdf P₀ (P₀.quantile u) = u :=
    eventually_of_mem (Ioo_mem_nhds hu₀.1 hu₀.2) fun u hu ↦ P₀.cdf_quantile hcont hu.1 hu.2
  have hq_deriv : HasDerivAt P₀.quantile (f₀ c)⁻¹ (1 - r₀) :=
    HasDerivAt.of_local_left_inverse hq_cont (hq_eq ▸ hF₀) hf₀.ne' hfg
  have hinner : HasDerivAt (fun r : ℝ ↦ P₀.quantile (1 - r)) ((f₀ c)⁻¹ * (-1)) r₀ :=
    hq_deriv.comp r₀ ((hasDerivAt_id r₀).const_sub 1)
  have houter : HasDerivAt (fun x : ℝ ↦ 1 - cdf P₁ x) (-f₁ c) (P₀.quantile (1 - r₀)) := by
    rw [hq_eq]; exact hF₁.const_sub 1
  rw [rocCurve_def]
  refine (houter.comp r₀ hinner).congr_deriv ?_
  rw [likelihoodRatio_apply, div_eq_mul_inv]; ring

/-- Value of `deriv (rocCurve P₀ P₁)` at `fpf P₀ c`. -/
theorem deriv_rocCurve_fpf {P₀ P₁ : Measure ℝ} {f₀ f₁ : ℝ → ℝ} {c : ℝ}
    (hcont : Continuous (cdf P₀)) (hmono : StrictMonoOn (cdf P₀) (cdf P₀ ⁻¹' Ioo 0 1))
    (hc : fpf P₀ c ∈ Ioo 0 1) (hF₀ : HasDerivAt (cdf P₀) (f₀ c) c)
    (hF₁ : HasDerivAt (cdf P₁) (f₁ c) c) (hf₀ : 0 < f₀ c) :
    deriv (rocCurve P₀ P₁) (fpf P₀ c) = likelihoodRatio f₀ f₁ c :=
  (hasDerivAt_rocCurve hcont hmono hc hF₀ hF₁ hf₀).deriv

/-! ### 2. Youden Index and Unit Likelihood-Ratio Condition (Section 4.2) -/

/-- Existence of a population Youden maximiser on `[a, b]` (`\eqref{eq:youden-cutoff}`). -/
theorem nonempty_youdenMaximizerSet {a b : ℝ} (hab : a ≤ b) {P₀ P₁ : Measure ℝ}
    (hcont : ContinuousOn (youdenIndex P₀ P₁) (Icc a b)) :
    (youdenMaximizerSet a b P₀ P₁).Nonempty := by
  obtain ⟨c, hc_mem, hc_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hcont
  exact ⟨c, mem_youdenMaximizerSet_iff.mpr ⟨hc_mem, hc_max⟩⟩

/-- Threshold derivative of the Youden index: $\partial_c J(c) = f_0(c) - f_1(c)$. -/
theorem hasDerivAt_youdenIndex {P₀ P₁ : Measure ℝ} {f₀ f₁ : ℝ → ℝ} {c : ℝ}
    (hF₀ : HasDerivAt (cdf P₀) (f₀ c) c) (hF₁ : HasDerivAt (cdf P₁) (f₁ c) c) :
    HasDerivAt (youdenIndex P₀ P₁) (f₀ c - f₁ c) c := by
  rw [youdenIndex_def]; exact hF₀.sub hF₁

/-- Equal-density and unit likelihood-ratio condition at an interior Youden maximiser
(`\eqref{eq:youden-condition}`). -/
theorem likelihoodRatio_eq_one_of_mem_youdenMaximizerSet {a b : ℝ} {P₀ P₁ : Measure ℝ}
    {f₀ f₁ : ℝ → ℝ} {cY : ℝ} (hcY_int : cY ∈ Ioo a b)
    (hcY_max : cY ∈ youdenMaximizerSet a b P₀ P₁)
    (hF₀ : HasDerivAt (cdf P₀) (f₀ cY) cY) (hF₁ : HasDerivAt (cdf P₁) (f₁ cY) cY)
    (hf₀ : f₀ cY ≠ 0) : f₁ cY = f₀ cY ∧ likelihoodRatio f₀ f₁ cY = 1 := by
  have heq : f₁ cY = f₀ cY := by
    linarith [((mem_youdenMaximizerSet_iff.mp hcY_max).2.isLocalMax
      (Icc_mem_nhds hcY_int.1 hcY_int.2)).hasDerivAt_eq_zero (hasDerivAt_youdenIndex hF₀ hF₁)]
  exact ⟨heq, by rw [likelihoodRatio_apply, heq, div_self hf₀]⟩

/-- Unit ROC tangent slope at an interior Youden maximiser (`\eqref{eq:youden-condition}`). -/
theorem hasDerivAt_rocCurve_one_of_mem_youdenMaximizerSet {a b : ℝ} {P₀ P₁ : Measure ℝ}
    {f₀ f₁ : ℝ → ℝ} {cY : ℝ} (hcont : Continuous (cdf P₀))
    (hmono : StrictMonoOn (cdf P₀) (cdf P₀ ⁻¹' Ioo 0 1)) (hcY_int : cY ∈ Ioo a b)
    (hcY_max : cY ∈ youdenMaximizerSet a b P₀ P₁) (hfpf : fpf P₀ cY ∈ Ioo 0 1)
    (hF₀ : HasDerivAt (cdf P₀) (f₀ cY) cY) (hF₁ : HasDerivAt (cdf P₁) (f₁ cY) cY)
    (hf₀ : 0 < f₀ cY) : HasDerivAt (rocCurve P₀ P₁) 1 (fpf P₀ cY) := by
  rw [← (likelihoodRatio_eq_one_of_mem_youdenMaximizerSet hcY_int hcY_max hF₀ hF₁ hf₀.ne').2]
  exact hasDerivAt_rocCurve hcont hmono hfpf hF₀ hF₁ hf₀

/-! ### 3. Area Under the ROC Curve, Bamber's Theorem, and Trapezoidal Error (Section 4.3) -/

/-- Change of variables $u = 1 - r$ on `(0, 1)` rewriting `rocIntegralAuc P₀ P₁` as
$\int_0^1 (1 - F_1(Q_0(u)))\,\mathrm{d}u$. -/
theorem rocIntegralAuc_eq_integral_quantile (P₀ P₁ : Measure ℝ) :
    rocIntegralAuc P₀ P₁ = ∫ u in Ioo (0 : ℝ) 1, (1 - cdf P₁ (P₀.quantile u)) := by
  let g : ℝ → ℝ := fun u ↦ 1 - cdf P₁ (P₀.quantile u)
  rw [rocIntegralAuc_def]; simp_rw [rocCurve_apply]
  change ∫ r in Ioo (0 : ℝ) 1, g (1 - r) = ∫ u in Ioo (0 : ℝ) 1, g u
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left g 1, sub_self, sub_zero,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- **Bamber's Theorem** (strict exceedance form): for any two Borel probability measures `P₀` and
`P₁` on `ℝ`, `rocIntegralAuc P₀ P₁ = (P₁.prod P₀).real {p | p.2 < p.1}`. -/
theorem rocIntegralAuc_eq_prob_gt (P₀ P₁ : Measure ℝ)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    rocIntegralAuc P₀ P₁ = (P₁.prod P₀).real {p : ℝ × ℝ | p.2 < p.1} := by
  rw [rocIntegralAuc_eq_integral_quantile]
  have htail : ∀ x : ℝ, 1 - cdf P₁ x = P₁.real (Ioi x) := fun x ↦ by
    rw [← tpf_apply, tpf_eq_measureReal_Ioi]
  have hmeas_tail : Measurable fun x : ℝ ↦ P₁.real (Ioi x) := by
    simp_rw [← htail]; exact measurable_const.sub (monotone_cdf (μ := P₁)).measurable
  simp_rw [htail]
  rw [show ∫ u in Ioo (0 : ℝ) 1, P₁.real (Ioi (P₀.quantile u)) = ∫ y, P₁.real (Ioi y) ∂P₀ by
    conv_rhs => rw [← P₀.map_quantile_volume_Ioo]
    rw [integral_map P₀.measurable_quantile.aemeasurable hmeas_tail.aestronglyMeasurable]]
  have hlt_meas : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  calc
    ∫ y, P₁.real (Ioi y) ∂P₀
        = ∫ y, (∫ x, Set.indicator {p : ℝ × ℝ | p.2 < p.1} (fun _ ↦ (1 : ℝ)) (x, y) ∂P₁) ∂P₀ := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
          rw [show (fun x : ℝ ↦ Set.indicator {p : ℝ × ℝ | p.2 < p.1} (fun _ ↦ (1 : ℝ)) (x, y)) =
              Set.indicator (Ioi y) (fun _ ↦ (1 : ℝ)) by ext x; simp [Set.indicator_apply],
            integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one]
    _ = ∫ p, Set.indicator {q : ℝ × ℝ | q.2 < q.1} (fun _ ↦ (1 : ℝ)) p ∂(P₁.prod P₀) :=
          (integral_prod_symm _ ((integrable_const (1 : ℝ)).indicator hlt_meas)).symm
    _ = (P₁.prod P₀).real {p : ℝ × ℝ | p.2 < p.1} := by
          rw [integral_indicator_const _ hlt_meas, smul_eq_mul, mul_one]

/-- **Bamber's Theorem** (`distributionalAuc` bridge): for Borel probability measures `P₀, P₁` on
`ℝ` with atomless `P₀`, `rocIntegralAuc P₀ P₁ = ProbabilityTheory.distributionalAuc P₁ P₀`. -/
theorem rocIntegralAuc_eq_distributionalAuc (P₀ P₁ : Measure ℝ)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] [NullSingletonClass P₀] :
    rocIntegralAuc P₀ P₁ = distributionalAuc P₁ P₀ := by
  have hdiag_zero : (P₁.prod P₀) {p : ℝ × ℝ | p.2 = p.1} = 0 := by
    rw [Measure.measure_prod_null (isClosed_eq continuous_snd continuous_fst).measurableSet]
    refine Eventually.of_forall fun x ↦ ?_; simp only [Pi.zero_apply]
    rw [show Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = p.1} = ({x} : Set ℝ) by ext y; simp [eq_comm],
      measure_singleton]
  rw [distributionalAuc_eq_measureReal_lt_add_half_eq,
    show (P₁.prod P₀).real {p : ℝ × ℝ | p.2 = p.1} = 0 by simp [measureReal_def, hdiag_zero],
    mul_zero, add_zero, rocIntegralAuc_eq_prob_gt]

/-- Single-panel Peano-kernel integral `(b - a)^3 / 12`. -/
private lemma integral_peano_kernel (a b : ℝ) :
    ∫ x in a..b, (x - a) * (b - x) / 2 = (b - a) ^ 3 / 12 := by
  let P : ℝ → ℝ := fun x ↦ (x - a) * (x - a) * (b - a) / 4 - (x - a) * (x - a) * (x - a) / 6
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt P ((x - a) * (b - x) / 2) x := fun x _ ↦ by
    have hsub : HasDerivAt (fun t ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
    exact ((((hsub.mul hsub).mul_const (b - a)).div_const 4).sub
      (((hsub.mul hsub).mul hsub).div_const 6)).congr_deriv (by simp only [Pi.mul_apply]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by continuity) a b)]
  simp only [P]; ring

/-- Single-panel Peano-kernel error bound `M * (b - a)^3 / 12` on `[a, b] ⊆ [0, 1]`. -/
private lemma subinterval_trapezoidal_error_le {g : ℝ → ℝ} {M : ℝ}
    (hg : ContDiffOn ℝ 2 g (Icc 0 1)) (hbound : ∀ u ∈ Icc (0 : ℝ) 1, |iteratedDeriv 2 g u| ≤ M)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    |(∫ x in a..b, g x) - (b - a) / 2 * (g a + g b)| ≤ M * ((b - a) ^ 3 / 12) := by
  rcases eq_or_lt_of_le hab with rfl | _hlt
  · simp
  have hsub_Icc : uIcc a b ⊆ Icc (0 : ℝ) 1 := by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha0 hb1
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  let g₁ : ℝ → ℝ := derivWithin g (Icc 0 1)
  let g₂ : ℝ → ℝ := derivWithin g₁ (Icc 0 1)
  have hg₁_c1 : ContDiffOn ℝ 1 g₁ (Icc 0 1) :=
    hg.derivWithin hud (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hg_cont : ContinuousOn g (uIcc a b) := hg.continuousOn.mono hsub_Icc
  have hg₁_cont : ContinuousOn g₁ (uIcc a b) := hg₁_c1.continuousOn.mono hsub_Icc
  have hg₂_cont : ContinuousOn g₂ (uIcc a b) :=
    (hg₁_c1.continuousOn_derivWithin hud le_rfl).mono hsub_Icc
  have hIoo_sub : Ioo (min a b) (max a b) ⊆ Ioo (0 : ℝ) 1 := by
    rw [min_eq_left hab, max_eq_right hab]
    exact fun x hx ↦ ⟨lt_of_le_of_lt ha0 hx.1, lt_of_lt_of_le hx.2 hb1⟩
  have hg_deriv : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt g (g₁ x) x := fun x hx ↦ by
    have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds (hIoo_sub hx).1 (hIoo_sub hx).2
    rw [show g₁ x = deriv g x from derivWithin_of_mem_nhds hmem]
    exact ((hg.contDiffAt hmem).differentiableAt (by norm_num)).hasDerivAt
  have hg₁_deriv : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt g₁ (iteratedDeriv 2 g x) x :=
    fun x hx ↦ by
      have hx01 := hIoo_sub hx
      have heq : g₁ =ᶠ[𝓝 x] deriv g := by
        filter_upwards [Ioo_mem_nhds hx01.1 hx01.2] with y hy
        exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
      have hdiff₁ : DifferentiableAt ℝ (deriv g) x :=
        (((hg.mono Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).contDiffAt
          (Ioo_mem_nhds hx01.1 hx01.2)).differentiableAt one_ne_zero
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hdiff₁.hasDerivAt.congr_of_eventuallyEq heq
  have hg₂_eq : EqOn g₂ (iteratedDeriv 2 g) (uIoo a b) := fun x hx ↦ by
    have hx_min : x ∈ Ioo (min a b) (max a b) := by simpa [uIoo] using hx
    rw [show g₂ x = deriv g₁ x from
      derivWithin_of_mem_nhds (Icc_mem_nhds (hIoo_sub hx_min).1 (hIoo_sub hx_min).2),
      (hg₁_deriv x hx_min).deriv]
  have hg₁_int : IntervalIntegrable g₁ volume a b := hg₁_cont.intervalIntegrable
  have hg₂_int : IntervalIntegrable (iteratedDeriv 2 g) volume a b :=
    hg₂_cont.intervalIntegrable.congr_uIoo hg₂_eq
  let K : ℝ → ℝ := fun x ↦ (x - a) * (b - x) / 2
  let K' : ℝ → ℝ := fun x ↦ (a + b) / 2 - x
  have hK_deriv : ∀ x : ℝ, HasDerivAt K (K' x) x := fun x ↦
    ((((hasDerivAt_id x).sub_const a).mul ((hasDerivAt_id x).const_sub b)).div_const 2).congr_deriv
      (by simp only [K', id_eq]; ring)
  have hK'_deriv : ∀ x : ℝ, HasDerivAt K' (-1) x := fun x ↦
    (hasDerivAt_id x).const_sub ((a + b) / 2)
  have hibp₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (fun x _ ↦ (hK_deriv x).continuousAt.continuousWithinAt) hg₁_cont
    (fun x _ ↦ hK_deriv x) hg₁_deriv (Continuous.intervalIntegrable (by continuity) a b) hg₂_int
  have hibp₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (fun x _ ↦ (hK'_deriv x).continuousAt.continuousWithinAt) hg_cont
    (fun x _ ↦ hK'_deriv x) hg_deriv intervalIntegrable_const hg₁_int
  have hpeano : (∫ x in a..b, g x) - (b - a) / 2 * (g a + g b) =
      -(∫ x in a..b, K x * iteratedDeriv 2 g x) := by
    have hneg : ∫ x in a..b, (-1 : ℝ) * g x = -(∫ x in a..b, g x) := by
      simp_rw [neg_one_mul, intervalIntegral.integral_neg]
    rw [hibp₁, show K a = 0 by simp [K], show K b = 0 by simp [K], hibp₂, hneg]
    simp only [K']; ring
  rw [hpeano, abs_neg, intervalIntegral.integral_of_le hab]
  calc
    |∫ x in Ioc a b, K x * iteratedDeriv 2 g x|
        ≤ ∫ x in Ioc a b, |K x * iteratedDeriv 2 g x| := by
          simp_rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioc a b, K x * M := by
          refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun x hx ↦ ?_
          · have hprod :=
              hg₂_int.continuousOn_mul (Continuous.continuousOn (f := K) (by continuity))
            exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hprod).norm
          · exact (Continuous.intervalIntegrable (by continuity) a b).1
          · have hK_nonneg : 0 ≤ K x :=
              div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr hx.2)) (by norm_num)
            rw [abs_mul, abs_of_nonneg hK_nonneg]
            exact mul_le_mul_of_nonneg_left (hbound x ⟨le_trans ha0 hx.1.le, le_trans hx.2 hb1⟩)
              hK_nonneg
    _ = M * ((b - a) ^ 3 / 12) := by
          rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_mul_const,
            integral_peano_kernel]; ring

/-- **Composite Trapezoidal Rule $O(h^{-2})$ Error Bound**: for any $C^2$ function `g` on `[0, 1]`
with `g 0 = 1`, `g 1 = 0`, and `∀ u ∈ Icc 0 1, |iteratedDeriv 2 g u| ≤ M`, the `h`-panel composite
trapezoidal rule approximates `∫ u in (0 : ℝ)..1, g u` within `M / (12 * h ^ 2)` for `1 ≤ h`. -/
theorem abs_integral_sub_trapezoidal_le {g : ℝ → ℝ} {M : ℝ}
    (hg : ContDiffOn ℝ 2 g (Icc 0 1)) (hg0 : g 0 = 1) (hg1 : g 1 = 0)
    (hbound : ∀ u ∈ Icc (0 : ℝ) 1, |iteratedDeriv 2 g u| ≤ M) {h : ℕ} (hh : 1 ≤ h) :
    |(∫ u in (0 : ℝ)..1, g u) -
        (h : ℝ)⁻¹ * (1 / 2 + ∑ i ∈ Finset.Ico 1 h, g ((i : ℝ) / (h : ℝ)))| ≤
      M / (12 * (h : ℝ) ^ 2) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / (h : ℝ)
  have ha0 : a 0 = 0 := by simp [a]
  have hah : a h = 1 := by simp [a, div_self hh_pos.ne']
  have ha_step : ∀ k : ℕ, a (k + 1) - a k = (h : ℝ)⁻¹ := fun k ↦ by
    simp only [a, Nat.cast_add, Nat.cast_one]; field_simp; ring
  have hint_split : ∫ u in (0 : ℝ)..1, g u =
      ∑ k ∈ Finset.range h, ∫ u in a k..a (k + 1), g u := by
    rw [← ha0, ← hah]
    refine (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ ?_).symm
    have hak_le : a k ≤ a (k + 1) := by linarith [ha_step k, inv_pos.mpr hh_pos]
    have hsub : uIcc (a k) (a (k + 1)) ⊆ Icc (0 : ℝ) 1 := by
      rw [uIcc_of_le hak_le]
      exact Icc_subset_Icc (div_nonneg (Nat.cast_nonneg k) hh_pos.le)
        ((div_le_one hh_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hk))
    exact (hg.continuousOn.mono hsub).intervalIntegrable
  have htrap_split : (h : ℝ)⁻¹ * (1 / 2 + ∑ i ∈ Finset.Ico 1 h, g ((i : ℝ) / (h : ℝ))) =
      ∑ k ∈ Finset.range h, (a (k + 1) - a k) / 2 * (g (a k) + g (a (k + 1))) := by
    simp_rw [ha_step]
    rw [← Finset.mul_sum, Finset.sum_add_distrib,
      show ∑ k ∈ Finset.range h, g (a k) = 1 + ∑ i ∈ Finset.Ico 1 h, g ((i : ℝ) / (h : ℝ)) by
        rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < h), ha0, hg0],
      show ∑ k ∈ Finset.range h, g (a (k + 1)) = ∑ i ∈ Finset.Ico 1 h, g ((i : ℝ) / (h : ℝ)) by
        rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun i ↦ g (a i)) 0 h 1, zero_add,
          Finset.sum_Ico_succ_top hh, hah, hg1, add_zero]]
    ring
  rw [hint_split, htrap_split, ← Finset.sum_sub_distrib]
  calc
    |∑ k ∈ Finset.range h,
        ((∫ u in a k..a (k + 1), g u) - (a (k + 1) - a k) / 2 * (g (a k) + g (a (k + 1))))|
        ≤ ∑ k ∈ Finset.range h,
            |(∫ u in a k..a (k + 1), g u) - (a (k + 1) - a k) / 2 * (g (a k) + g (a (k + 1)))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range h, M * ((h : ℝ)⁻¹ ^ 3 / 12) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_lt : k < h := Finset.mem_range.mp hk
          have hak_le : a k ≤ a (k + 1) := by linarith [ha_step k, inv_pos.mpr hh_pos]
          rw [← ha_step k]
          exact subinterval_trapezoidal_error_le (a := a k) (b := a (k + 1)) hg hbound
            (div_nonneg (Nat.cast_nonneg k) hh_pos.le) hak_le
            ((div_le_one hh_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hk_lt))
    _ = M / (12 * (h : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

/-- Specialization of the $O(h^{-2})$ trapezoidal error bound to `rocIntegralAuc` and
`trapezoidalAucApprox`. -/
theorem abs_rocIntegralAuc_sub_trapezoidalAucApprox_le {P₀ P₁ : Measure ℝ} {g : ℝ → ℝ} {M : ℝ}
    (hg : ContDiffOn ℝ 2 g (Icc 0 1)) (hg0 : g 0 = 1) (hg1 : g 1 = 0)
    (heq : EqOn g (fun u ↦ 1 - cdf P₁ (P₀.quantile u)) (Ioo 0 1))
    (hbound : ∀ u ∈ Icc (0 : ℝ) 1, |iteratedDeriv 2 g u| ≤ M) {h : ℕ} (hh : 1 ≤ h) :
    |rocIntegralAuc P₀ P₁ - trapezoidalAucApprox P₀ P₁ h| ≤ M / (12 * (h : ℝ) ^ 2) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [rocIntegralAuc_eq_integral_quantile, ← setIntegral_congr_fun measurableSet_Ioo heq,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    show trapezoidalAucApprox P₀ P₁ h =
        (h : ℝ)⁻¹ * (1 / 2 + ∑ i ∈ Finset.Ico 1 h, g ((i : ℝ) / (h : ℝ))) by
      rw [trapezoidalAucApprox_def]; congr 2; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      exact (heq ⟨div_pos (Nat.cast_pos.mpr (by omega)) hh_pos,
        (div_lt_one hh_pos).mpr (by exact_mod_cast hi.2)⟩).symm]
  exact abs_integral_sub_trapezoidal_le hg hg0 hg1 hbound hh

/-! ### 4. Misclassification Risk and MLR Optimal Cutoff (Sections 5.1–5.4) -/

/-- Threshold derivative of `misclassificationRisk` (`\eqref{eq:estimating-eq}`). -/
theorem hasDerivAt_misclassificationRisk {lam₀ lam₁ π₀ π₁ : ℝ} {F₀ F₁ f₀ f₁ : ℝ → ℝ} {c : ℝ}
    (hF₀ : HasDerivAt F₀ (f₀ c) c) (hF₁ : HasDerivAt F₁ (f₁ c) c) :
    HasDerivAt (misclassificationRisk lam₀ lam₁ π₀ π₁ F₀ F₁)
      (estimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ c) c := by
  rw [misclassificationRisk_def, estimatingFunction_apply]
  exact ((hF₁.const_mul (lam₁ * π₁)).add
    ((hF₀.const_sub 1).const_mul (lam₀ * π₀))).congr_deriv (by ring)

/-- Equivalence between $\varphi(c) = 0$ and $\Lambda(c) = (\lambda_0 \pi_0) / (\lambda_1 \pi_1)$
(`\eqref{eq:likelihood-ratio-condition}`). -/
theorem estimatingFunction_eq_zero_iff_likelihoodRatio {lam₀ lam₁ π₀ π₁ : ℝ}
    (hlam₁ : 0 < lam₁) (hπ₁ : 0 < π₁) {f₀ f₁ : ℝ → ℝ} {c : ℝ} (hf₀ : f₀ c ≠ 0) :
    estimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ c = 0 ↔
      likelihoodRatio f₀ f₁ c = costPrevRatio lam₀ lam₁ π₀ π₁ := by
  rw [estimatingFunction_apply, likelihoodRatio_apply, costPrevRatio_apply, sub_eq_zero,
    div_eq_div_iff hf₀ (mul_pos hlam₁ hπ₁).ne']
  constructor <;> intro h <;> linarith

/-- Characterization of unit cost-prevalence ratio `costPrevRatio lam₀ lam₁ π₀ π₁ = 1`. -/
theorem costPrevRatio_eq_one_iff {lam₀ lam₁ π₀ π₁ : ℝ} (hlam₁ : 0 < lam₁) (hπ₁ : 0 < π₁) :
    costPrevRatio lam₀ lam₁ π₀ π₁ = 1 ↔ lam₀ * π₀ = lam₁ * π₁ := by
  rw [costPrevRatio_apply, div_eq_one_iff_eq (mul_pos hlam₁ hπ₁).ne']

/-- Under symmetric weighted costs `lam₀ * π₀ = lam₁ * π₁` (`0 < lam₀`, `0 < π₀`),
`optimalCutoffSet` coincides with `youdenMaximizerSet`. -/
theorem optimalCutoffSet_eq_youdenMaximizerSet {a b lam₀ lam₁ π₀ π₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hπ₀ : 0 < π₀) (hsym : lam₀ * π₀ = lam₁ * π₁) (P₀ P₁ : Measure ℝ) :
    optimalCutoffSet a b lam₀ lam₁ π₀ π₁ (cdf P₀) (cdf P₁) = youdenMaximizerSet a b P₀ P₁ := by
  have hpos : 0 < lam₀ * π₀ := mul_pos hlam₀ hπ₀
  ext c
  simp only [mem_optimalCutoffSet_iff, mem_youdenMaximizerSet_iff, isMinOn_iff, isMaxOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [misclassificationRisk_eq_mul_one_sub_youdenIndex hsym P₀ P₁ c,
    misclassificationRisk_eq_mul_one_sub_youdenIndex hsym P₀ P₁ x, mul_le_mul_iff_right₀ hpos]
  constructor <;> intro h <;> linarith

/-- **Proposition 5.2 (Existence of the Optimal Cutoff)**: if
`misclassificationRisk` is continuous on `[a, b]` (`a ≤ b`), `optimalCutoffSet` is nonempty. -/
theorem nonempty_optimalCutoffSet {a b lam₀ lam₁ π₀ π₁ : ℝ} (hab : a ≤ b) {F₀ F₁ : ℝ → ℝ}
    (hcont : ContinuousOn (misclassificationRisk lam₀ lam₁ π₀ π₁ F₀ F₁) (Icc a b)) :
    (optimalCutoffSet a b lam₀ lam₁ π₀ π₁ F₀ F₁).Nonempty := by
  obtain ⟨cStar, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hcont
  exact ⟨cStar, mem_optimalCutoffSet_iff.mpr ⟨hc_mem, hc_min⟩⟩

/-- **Proposition 5.3 (First-Order Necessary Condition)**: any interior
global risk minimiser `cStar ∈ (a, b)` satisfies
`estimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ cStar = 0`. -/
theorem estimatingFunction_eq_zero_of_mem_optimalCutoffSet {a b lam₀ lam₁ π₀ π₁ : ℝ}
    {F₀ F₁ f₀ f₁ : ℝ → ℝ} {cStar : ℝ} (hcStar_int : cStar ∈ Ioo a b)
    (hcStar_opt : cStar ∈ optimalCutoffSet a b lam₀ lam₁ π₀ π₁ F₀ F₁)
    (hderiv : ∀ c ∈ Ioo a b, HasDerivAt (misclassificationRisk lam₀ lam₁ π₀ π₁ F₀ F₁)
      (estimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ c) c) :
    estimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ cStar = 0 :=
  ((mem_optimalCutoffSet_iff.mp hcStar_opt).2.isLocalMin
    (Icc_mem_nhds hcStar_int.1 hcStar_int.2)).hasDerivAt_eq_zero (hderiv cStar hcStar_int)

/-- **Proposition 5.3 (Likelihood-Ratio Form)**: any interior global
risk minimiser `cStar ∈ (a, b)` with `f₀ cStar ≠ 0` satisfies
`likelihoodRatio f₀ f₁ cStar = costPrevRatio lam₀ lam₁ π₀ π₁`. -/
theorem likelihoodRatio_eq_costPrevRatio_of_mem_optimalCutoffSet {a b lam₀ lam₁ π₀ π₁ : ℝ}
    (hlam₁ : 0 < lam₁) (hπ₁ : 0 < π₁) {F₀ F₁ f₀ f₁ : ℝ → ℝ} {cStar : ℝ}
    (hcStar_int : cStar ∈ Ioo a b)
    (hcStar_opt : cStar ∈ optimalCutoffSet a b lam₀ lam₁ π₀ π₁ F₀ F₁)
    (hderiv : ∀ c ∈ Ioo a b, HasDerivAt (misclassificationRisk lam₀ lam₁ π₀ π₁ F₀ F₁)
      (estimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ c) c) (hf₀ : f₀ cStar ≠ 0) :
    likelihoodRatio f₀ f₁ cStar = costPrevRatio lam₀ lam₁ π₀ π₁ :=
  (estimatingFunction_eq_zero_iff_likelihoodRatio hlam₁ hπ₁ hf₀).mp
    (estimatingFunction_eq_zero_of_mem_optimalCutoffSet hcStar_int hcStar_opt hderiv)

/-- Geometric ROC tangency at an interior optimal cutoff (Remarks `\ref{rem:auc-connection}` and
`\ref{rem:roc-geometry}`): `rocCurve P₀ P₁` has tangent slope `costPrevRatio lam₀ lam₁ π₀ π₁` at
`r = fpf P₀ cStar`. -/
theorem hasDerivAt_rocCurve_costPrevRatio_of_mem_optimalCutoffSet {a b lam₀ lam₁ π₀ π₁ : ℝ}
    (hlam₁ : 0 < lam₁) (hπ₁ : 0 < π₁) {P₀ P₁ : Measure ℝ} {f₀ f₁ : ℝ → ℝ} {cStar : ℝ}
    (hcont : Continuous (cdf P₀)) (hmono : StrictMonoOn (cdf P₀) (cdf P₀ ⁻¹' Ioo 0 1))
    (hcStar_int : cStar ∈ Ioo a b)
    (hcStar_opt : cStar ∈ optimalCutoffSet a b lam₀ lam₁ π₀ π₁ (cdf P₀) (cdf P₁))
    (hfpf : fpf P₀ cStar ∈ Ioo 0 1) (hF₀ : ∀ c ∈ Ioo a b, HasDerivAt (cdf P₀) (f₀ c) c)
    (hF₁ : ∀ c ∈ Ioo a b, HasDerivAt (cdf P₁) (f₁ c) c) (hf₀ : 0 < f₀ cStar) :
    HasDerivAt (rocCurve P₀ P₁) (costPrevRatio lam₀ lam₁ π₀ π₁) (fpf P₀ cStar) := by
  rw [← likelihoodRatio_eq_costPrevRatio_of_mem_optimalCutoffSet hlam₁ hπ₁ hcStar_int hcStar_opt
    (fun c hc ↦ hasDerivAt_misclassificationRisk (hF₀ c hc) (hF₁ c hc)) hf₀.ne']
  exact hasDerivAt_rocCurve hcont hmono hfpf (hF₀ cStar hcStar_int) (hF₁ cStar hcStar_int) hf₀

/-- Factorization of `estimatingFunction` (`\eqref{eq:derivada}`). -/
theorem estimatingFunction_eq_mul_sub_one {lam₀ lam₁ π₀ π₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hπ₀ : 0 < π₀) {f₀ f₁ : ℝ → ℝ} {c : ℝ} (hf₀ : f₀ c ≠ 0) :
    estimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ c =
      lam₀ * π₀ * f₀ c * ((costPrevRatio lam₀ lam₁ π₀ π₁)⁻¹ * likelihoodRatio f₀ f₁ c - 1) := by
  have hprod_ne : lam₀ * π₀ ≠ 0 := (mul_pos hlam₀ hπ₀).ne'
  rw [estimatingFunction_apply, costPrevRatio_apply, likelihoodRatio_apply, inv_div]
  field_simp

/-- **Proposition 5.7 (Existence, Uniqueness, and Global Optimality under MLR)**: under positive
costs/prevalences, continuous CDFs on `[a, b]`
with continuous densities `f₀ > 0` and `f₁` on `(a, b)` (whence `likelihoodRatio f₀ f₁` is
continuous on `(a, b)`), strict MLR on `(a, b)`, and `EReal` boundary limits bracketing
`costPrevRatio`, there is a unique `cStar ∈ (a, b)` solving `likelihoodRatio = costPrevRatio`, and
`cStar` is the unique global minimiser of `misclassificationRisk` on `[a, b]`. -/
theorem existsUnique_optimalCutoff_of_mlr {a b lam₀ lam₁ π₀ π₁ : ℝ} (hab : a < b)
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁) {F₀ F₁ f₀ f₁ : ℝ → ℝ}
    (hF₀_cont : ContinuousOn F₀ (Icc a b)) (hF₁_cont : ContinuousOn F₁ (Icc a b))
    (hF₀_deriv : ∀ c ∈ Ioo a b, HasDerivAt F₀ (f₀ c) c)
    (hF₁_deriv : ∀ c ∈ Ioo a b, HasDerivAt F₁ (f₁ c) c)
    (hf₀_cont : ContinuousOn f₀ (Ioo a b)) (hf₁_cont : ContinuousOn f₁ (Ioo a b))
    (hf₀_pos : ∀ c ∈ Ioo a b, 0 < f₀ c) (hmlr : StrictMonoOn (likelihoodRatio f₀ f₁) (Ioo a b))
    (hLa : ∃ La : EReal, Tendsto (fun c ↦ (likelihoodRatio f₀ f₁ c : EReal)) (𝓝[>] a) (𝓝 La) ∧
      La < (costPrevRatio lam₀ lam₁ π₀ π₁ : EReal))
    (hLb : ∃ Lb : EReal, Tendsto (fun c ↦ (likelihoodRatio f₀ f₁ c : EReal)) (𝓝[<] b) (𝓝 Lb) ∧
      (costPrevRatio lam₀ lam₁ π₀ π₁ : EReal) < Lb) :
    (∃! cStar, cStar ∈ Ioo a b ∧
        likelihoodRatio f₀ f₁ cStar = costPrevRatio lam₀ lam₁ π₀ π₁) ∧
      ∀ cStar ∈ Ioo a b, likelihoodRatio f₀ f₁ cStar = costPrevRatio lam₀ lam₁ π₀ π₁ →
        optimalCutoffSet a b lam₀ lam₁ π₀ π₁ F₀ F₁ = {cStar} ∧
          ∀ c ∈ Icc a b, c ≠ cStar →
            misclassificationRisk lam₀ lam₁ π₀ π₁ F₀ F₁ cStar <
              misclassificationRisk lam₀ lam₁ π₀ π₁ F₀ F₁ c := by
  set κ := costPrevRatio lam₀ lam₁ π₀ π₁
  have hκ_pos : 0 < κ := costPrevRatio_pos hlam₀ hlam₁ hπ₀ hπ₁
  have hLR_cont : ContinuousOn (likelihoodRatio f₀ f₁) (Ioo a b) := by
    rw [likelihoodRatio_def]; exact hf₁_cont.div hf₀_cont fun c hc ↦ (hf₀_pos c hc).ne'
  let h : ℝ → ℝ := fun c ↦ κ⁻¹ * likelihoodRatio f₀ f₁ c - 1
  have hh_cont : ContinuousOn h (Ioo a b) :=
    (continuousOn_const.mul hLR_cont).sub continuousOn_const
  have hh_zero_iff : ∀ c : ℝ, h c = 0 ↔ likelihoodRatio f₀ f₁ c = κ := fun c ↦ by
    dsimp only [h]; rw [sub_eq_zero, inv_mul_eq_one₀ hκ_pos.ne', eq_comm]
  obtain ⟨La, hLa_tend, hLa_lt⟩ := hLa
  obtain ⟨Lb, hLb_tend, hLb_gt⟩ := hLb
  have hgt_neBot : (𝓝[>] a).NeBot := nhdsGT_neBot_of_exists_gt ⟨b, hab⟩
  have hlt_neBot : (𝓝[<] b).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, hab⟩
  obtain ⟨c₁, hc₁_mem, hc₁_neg⟩ : ∃ c ∈ Ioo a b, h c < 0 := by
    refine (?_ : ∀ᶠ c in 𝓝[>] a, c ∈ Ioo a b ∧ h c < 0).exists
    filter_upwards [Ioo_mem_nhdsGT hab, hLa_tend.eventually (Iio_mem_nhds hLa_lt)] with c hc hlt
    have hlt_real : likelihoodRatio f₀ f₁ c < κ := EReal.coe_lt_coe_iff.mp hlt
    exact ⟨hc, by dsimp only [h]; nlinarith [inv_pos.mpr hκ_pos, inv_mul_cancel₀ hκ_pos.ne']⟩
  obtain ⟨c₂, hc₂_mem, hc₂_pos⟩ : ∃ c ∈ Ioo a b, 0 < h c := by
    refine (?_ : ∀ᶠ c in 𝓝[<] b, c ∈ Ioo a b ∧ 0 < h c).exists
    filter_upwards [Ioo_mem_nhdsLT hab, hLb_tend.eventually (Ioi_mem_nhds hLb_gt)] with c hc hgt
    have hgt_real : κ < likelihoodRatio f₀ f₁ c := EReal.coe_lt_coe_iff.mp hgt
    exact ⟨hc, by dsimp only [h]; nlinarith [inv_pos.mpr hκ_pos, inv_mul_cancel₀ hκ_pos.ne']⟩
  obtain ⟨c₀, hc₀_mem, hc₀_zero⟩ :=
    isPreconnected_Ioo.intermediate_value₂ hc₁_mem hc₂_mem hh_cont continuousOn_const
      hc₁_neg.le hc₂_pos.le
  have hglobal : ∀ cStar ∈ Ioo a b, likelihoodRatio f₀ f₁ cStar = κ →
      ∀ c ∈ Icc a b, c ≠ cStar →
        misclassificationRisk lam₀ lam₁ π₀ π₁ F₀ F₁ cStar <
          misclassificationRisk lam₀ lam₁ π₀ π₁ F₀ F₁ c := by
    intro cStar hcStar_mem hcStar_eq
    let R := misclassificationRisk lam₀ lam₁ π₀ π₁ F₀ F₁
    have hR_cont : ContinuousOn R (Icc a b) := by
      rw [show R = _ from misclassificationRisk_def lam₀ lam₁ π₀ π₁ F₀ F₁]
      exact (continuousOn_const.mul hF₁_cont).add
        (continuousOn_const.mul (continuousOn_const.sub hF₀_cont))
    have hR_deriv : ∀ c ∈ Ioo a b,
        HasDerivAt R (estimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ c) c := fun c hc ↦
      hasDerivAt_misclassificationRisk (hF₀_deriv c hc) (hF₁_deriv c hc)
    have hanti : StrictAntiOn R (Icc a cStar) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (f' := estimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁)
        (convex_Icc a cStar) (hR_cont.mono (Icc_subset_Icc_right hcStar_mem.2.le))
        (fun c hc ↦ ?_) (fun c hc ↦ ?_)
      · rw [interior_Icc] at hc ⊢
        exact (hR_deriv c ⟨hc.1, lt_trans hc.2 hcStar_mem.2⟩).hasDerivWithinAt
      · rw [interior_Icc] at hc
        have hc_ioo : c ∈ Ioo a b := ⟨hc.1, lt_trans hc.2 hcStar_mem.2⟩
        have hLR_lt : likelihoodRatio f₀ f₁ c < κ := hcStar_eq ▸ hmlr hc_ioo hcStar_mem hc.2
        have hh_neg : h c < 0 := by
          dsimp only [h]; nlinarith [inv_pos.mpr hκ_pos, inv_mul_cancel₀ hκ_pos.ne']
        rw [estimatingFunction_eq_mul_sub_one hlam₀ hπ₀ (hf₀_pos c hc_ioo).ne']
        exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hlam₀ hπ₀) (hf₀_pos c hc_ioo)) hh_neg
    have hmono_right : StrictMonoOn R (Icc cStar b) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (f' := estimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁)
        (convex_Icc cStar b) (hR_cont.mono (Icc_subset_Icc_left hcStar_mem.1.le))
        (fun c hc ↦ ?_) (fun c hc ↦ ?_)
      · rw [interior_Icc] at hc ⊢
        exact (hR_deriv c ⟨lt_trans hcStar_mem.1 hc.1, hc.2⟩).hasDerivWithinAt
      · rw [interior_Icc] at hc
        have hc_ioo : c ∈ Ioo a b := ⟨lt_trans hcStar_mem.1 hc.1, hc.2⟩
        have hLR_gt : κ < likelihoodRatio f₀ f₁ c := hcStar_eq ▸ hmlr hcStar_mem hc_ioo hc.1
        have hh_pos : 0 < h c := by
          dsimp only [h]; nlinarith [inv_pos.mpr hκ_pos, inv_mul_cancel₀ hκ_pos.ne']
        rw [estimatingFunction_eq_mul_sub_one hlam₀ hπ₀ (hf₀_pos c hc_ioo).ne']
        exact mul_pos (mul_pos (mul_pos hlam₀ hπ₀) (hf₀_pos c hc_ioo)) hh_pos
    intro c hc hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hanti ⟨hc.1, hlt.le⟩ ⟨hcStar_mem.1.le, le_rfl⟩ hlt
    · exact hmono_right ⟨le_rfl, hcStar_mem.2.le⟩ ⟨hgt.le, hc.2⟩ hgt
  refine ⟨⟨c₀, ⟨hc₀_mem, (hh_zero_iff c₀).mp hc₀_zero⟩,
    fun c' ⟨hc'_mem, hc'_eq⟩ ↦ hmlr.injOn hc'_mem hc₀_mem
      (hc'_eq.trans ((hh_zero_iff c₀).mp hc₀_zero).symm)⟩,
    fun cStar hcStar_mem hcStar_eq ↦ ⟨?_, hglobal cStar hcStar_mem hcStar_eq⟩⟩
  ext c
  simp only [mem_optimalCutoffSet_iff, mem_singleton_iff, isMinOn_iff]
  refine ⟨fun ⟨hc_mem, hc_min⟩ ↦ ?_, fun hc_eq ↦ ?_⟩
  · by_contra hne
    exact not_lt_of_ge (hc_min cStar ⟨hcStar_mem.1.le, hcStar_mem.2.le⟩)
      (hglobal cStar hcStar_mem hcStar_eq c hc_mem hne)
  · subst hc_eq
    refine ⟨⟨hcStar_mem.1.le, hcStar_mem.2.le⟩, fun x hx ↦ ?_⟩
    rcases eq_or_ne x c with rfl | hne
    · exact le_rfl
    · exact (hglobal c hcStar_mem hcStar_eq x hx hne).le

/-- Finite-endpoint bracketing corollary of **Proposition 5.7**: when `f₀ > 0` and `f₁` are
continuous on `[a, b]` and `estimatingFunction ... a < 0 < estimatingFunction ... b`. -/
theorem existsUnique_optimalCutoff_of_mlr_Icc {a b lam₀ lam₁ π₀ π₁ : ℝ} (hab : a < b)
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁) {F₀ F₁ f₀ f₁ : ℝ → ℝ}
    (hF₀_cont : ContinuousOn F₀ (Icc a b)) (hF₁_cont : ContinuousOn F₁ (Icc a b))
    (hF₀_deriv : ∀ c ∈ Ioo a b, HasDerivAt F₀ (f₀ c) c)
    (hF₁_deriv : ∀ c ∈ Ioo a b, HasDerivAt F₁ (f₁ c) c)
    (hf₀_cont : ContinuousOn f₀ (Icc a b)) (hf₁_cont : ContinuousOn f₁ (Icc a b))
    (hf₀_pos : ∀ c ∈ Icc a b, 0 < f₀ c) (hmlr : StrictMonoOn (likelihoodRatio f₀ f₁) (Ioo a b))
    (ha_neg : estimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ a < 0)
    (hb_pos : 0 < estimatingFunction lam₀ lam₁ π₀ π₁ f₀ f₁ b) :
    (∃! cStar, cStar ∈ Ioo a b ∧
        likelihoodRatio f₀ f₁ cStar = costPrevRatio lam₀ lam₁ π₀ π₁) ∧
      ∀ cStar ∈ Ioo a b, likelihoodRatio f₀ f₁ cStar = costPrevRatio lam₀ lam₁ π₀ π₁ →
        optimalCutoffSet a b lam₀ lam₁ π₀ π₁ F₀ F₁ = {cStar} ∧
          ∀ c ∈ Icc a b, c ≠ cStar →
            misclassificationRisk lam₀ lam₁ π₀ π₁ F₀ F₁ cStar <
              misclassificationRisk lam₀ lam₁ π₀ π₁ F₀ F₁ c := by
  have hLR_Icc : ContinuousOn (likelihoodRatio f₀ f₁) (Icc a b) := by
    rw [likelihoodRatio_def]; exact hf₁_cont.div hf₀_cont fun c hc ↦ (hf₀_pos c hc).ne'
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have ha_lt : likelihoodRatio f₀ f₁ a < costPrevRatio lam₀ lam₁ π₀ π₁ := by
    rw [likelihoodRatio_apply, costPrevRatio_apply,
      div_lt_div_iff₀ (hf₀_pos a ha_mem) (mul_pos hlam₁ hπ₁)]
    rw [estimatingFunction_apply] at ha_neg; linarith
  have hb_gt : costPrevRatio lam₀ lam₁ π₀ π₁ < likelihoodRatio f₀ f₁ b := by
    rw [likelihoodRatio_apply, costPrevRatio_apply,
      div_lt_div_iff₀ (mul_pos hlam₁ hπ₁) (hf₀_pos b hb_mem)]
    rw [estimatingFunction_apply] at hb_pos; linarith
  exact existsUnique_optimalCutoff_of_mlr hab hlam₀ hlam₁ hπ₀ hπ₁ hF₀_cont hF₁_cont
    hF₀_deriv hF₁_deriv (hf₀_cont.mono Ioo_subset_Icc_self) (hf₁_cont.mono Ioo_subset_Icc_self)
    (fun c hc ↦ hf₀_pos c (Ioo_subset_Icc_self hc)) hmlr
    ⟨_, EReal.tendsto_coe.mpr ((hLR_Icc a ha_mem).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsGT hab)))),
      EReal.coe_lt_coe_iff.mpr ha_lt⟩
    ⟨_, EReal.tendsto_coe.mpr ((hLR_Icc b hb_mem).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsLT hab)))),
      EReal.coe_lt_coe_iff.mpr hb_gt⟩

/-- Symmetric specialization of **Proposition 5.7** to the population Youden index when
`La < 1 < Lb`: unique `cY ∈ (a, b)` with `likelihoodRatio f₀ f₁ cY = 1` and global maximiser
`youdenMaximizerSet a b P₀ P₁ = {cY}`. -/
theorem existsUnique_youdenCutoff_of_mlr {a b : ℝ} (hab : a < b) {P₀ P₁ : Measure ℝ}
    {f₀ f₁ : ℝ → ℝ} (hF₀_cont : ContinuousOn (cdf P₀) (Icc a b))
    (hF₁_cont : ContinuousOn (cdf P₁) (Icc a b))
    (hF₀_deriv : ∀ c ∈ Ioo a b, HasDerivAt (cdf P₀) (f₀ c) c)
    (hF₁_deriv : ∀ c ∈ Ioo a b, HasDerivAt (cdf P₁) (f₁ c) c)
    (hf₀_cont : ContinuousOn f₀ (Ioo a b)) (hf₁_cont : ContinuousOn f₁ (Ioo a b))
    (hf₀_pos : ∀ c ∈ Ioo a b, 0 < f₀ c) (hmlr : StrictMonoOn (likelihoodRatio f₀ f₁) (Ioo a b))
    (hLa : ∃ La : EReal, Tendsto (fun c ↦ (likelihoodRatio f₀ f₁ c : EReal)) (𝓝[>] a) (𝓝 La) ∧
      La < 1)
    (hLb : ∃ Lb : EReal, Tendsto (fun c ↦ (likelihoodRatio f₀ f₁ c : EReal)) (𝓝[<] b) (𝓝 Lb) ∧
      1 < Lb) :
    (∃! cY, cY ∈ Ioo a b ∧ likelihoodRatio f₀ f₁ cY = 1) ∧
      ∀ cY ∈ Ioo a b, likelihoodRatio f₀ f₁ cY = 1 →
        youdenMaximizerSet a b P₀ P₁ = {cY} ∧
          ∀ c ∈ Icc a b, c ≠ cY → youdenIndex P₀ P₁ c < youdenIndex P₀ P₁ cY := by
  have hcpr1 : costPrevRatio 1 1 1 1 = 1 := by simp [costPrevRatio_apply]
  obtain ⟨hex, hopt⟩ := existsUnique_optimalCutoff_of_mlr hab zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one hF₀_cont hF₁_cont hF₀_deriv hF₁_deriv hf₀_cont hf₁_cont hf₀_pos hmlr
    (by simpa [hcpr1] using hLa) (by simpa [hcpr1] using hLb)
  rw [hcpr1] at hex hopt
  refine ⟨hex, fun cY hcY_mem hcY_eq ↦ ?_⟩
  obtain ⟨hset, hstrict⟩ := hopt cY hcY_mem hcY_eq
  rw [optimalCutoffSet_eq_youdenMaximizerSet zero_lt_one zero_lt_one rfl] at hset
  refine ⟨hset, fun c hc hne ↦ ?_⟩
  have hlt := hstrict c hc hne
  rw [misclassificationRisk_eq_mul_one_sub_youdenIndex rfl P₀ P₁ cY,
    misclassificationRisk_eq_mul_one_sub_youdenIndex rfl P₀ P₁ c] at hlt
  linarith

/-- **Strict Monotonicity of the Optimal Cutoff in `costPrevRatio` (Iff Form)**. -/
theorem optimalCutoff_lt_iff_costPrevRatio_lt
    {a b lam₀₁ lam₁₁ π₀₁ π₁₁ lam₀₂ lam₁₂ π₀₂ π₁₂ : ℝ} {f₀ f₁ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hmlr : StrictMonoOn (likelihoodRatio f₀ f₁) (Ioo a b)) (hc₁ : c₁ ∈ Ioo a b)
    (hc₂ : c₂ ∈ Ioo a b) (hLR₁ : likelihoodRatio f₀ f₁ c₁ = costPrevRatio lam₀₁ lam₁₁ π₀₁ π₁₁)
    (hLR₂ : likelihoodRatio f₀ f₁ c₂ = costPrevRatio lam₀₂ lam₁₂ π₀₂ π₁₂) :
    c₁ < c₂ ↔ costPrevRatio lam₀₁ lam₁₁ π₀₁ π₁₁ < costPrevRatio lam₀₂ lam₁₂ π₀₂ π₁₂ := by
  rw [← hLR₁, ← hLR₂]; exact (hmlr.lt_iff_lt hc₁ hc₂).symm

/-- **Strict Monotonicity of the Optimal Cutoff in `costPrevRatio`**. -/
theorem optimalCutoff_lt_of_costPrevRatio_lt
    {a b lam₀₁ lam₁₁ π₀₁ π₁₁ lam₀₂ lam₁₂ π₀₂ π₁₂ : ℝ} {f₀ f₁ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hmlr : StrictMonoOn (likelihoodRatio f₀ f₁) (Ioo a b)) (hc₁ : c₁ ∈ Ioo a b)
    (hc₂ : c₂ ∈ Ioo a b) (hLR₁ : likelihoodRatio f₀ f₁ c₁ = costPrevRatio lam₀₁ lam₁₁ π₀₁ π₁₁)
    (hLR₂ : likelihoodRatio f₀ f₁ c₂ = costPrevRatio lam₀₂ lam₁₂ π₀₂ π₁₂)
    (hratio : costPrevRatio lam₀₁ lam₁₁ π₀₁ π₁₁ < costPrevRatio lam₀₂ lam₁₂ π₀₂ π₁₂) :
    c₁ < c₂ :=
  (optimalCutoff_lt_iff_costPrevRatio_lt hmlr hc₁ hc₂ hLR₁ hLR₂).mpr hratio

/-- Under strict MLR on `(a, b)`, the interior optimal cutoff `cStar` coincides with the interior
Youden cutoff `cY` if and only if `lam₀ * π₀ = lam₁ * π₁`. -/
theorem optimalCutoff_eq_youdenCutoff_iff {a b lam₀ lam₁ π₀ π₁ : ℝ}
    (hlam₁ : 0 < lam₁) (hπ₁ : 0 < π₁) {f₀ f₁ : ℝ → ℝ} {cStar cY : ℝ}
    (hmlr : StrictMonoOn (likelihoodRatio f₀ f₁) (Ioo a b)) (hcStar : cStar ∈ Ioo a b)
    (hcY : cY ∈ Ioo a b) (hLR_star : likelihoodRatio f₀ f₁ cStar = costPrevRatio lam₀ lam₁ π₀ π₁)
    (hLR_Y : likelihoodRatio f₀ f₁ cY = 1) :
    cStar = cY ↔ lam₀ * π₀ = lam₁ * π₁ := by
  rw [← costPrevRatio_eq_one_iff hlam₁ hπ₁, ← hLR_star, ← hLR_Y]
  exact ⟨fun h ↦ h ▸ rfl, fun h ↦ hmlr.injOn hcStar hcY h⟩

end Papers.arxiv_2605_07829
