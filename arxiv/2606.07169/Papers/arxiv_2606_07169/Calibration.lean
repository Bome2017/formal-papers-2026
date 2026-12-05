module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Anh Le, "When can a posterior
   predictive check identify the learning rate? Exact degeneracy in Gaussian models and
   implications for Generalised Bayesian Inerence", arXiv:2606.07169 (v1),
   https://arxiv.org/abs/2606.07169v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07169.UnknownVariance
public import TauCeti.Probability.Distributions.StudentT.ChiSquared

import Mathlib.Probability.Distributions.Gaussian.CharFun
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Predictive Calibration under Unknown-Variance Reference Priors

Finite-sample predictive calibration consequences of reference-prior tempering in the
unknown-variance Gaussian linear model, formalizing Section 5 and Figure 4 of Nam Anh Le
(`arXiv:2606.07169v1`).

## Main declarations

- **Student-$t$ CDF and quantile monotonicity in degrees of freedom**:
  `Papers.arxiv_2606_07169.cdf_studentTMeasure_strictMono_df`,
  `Papers.arxiv_2606_07169.quantile_studentTMeasure_strictAnti_df`.
- **Exact Student-$t$ predictive law and half-width monotonicity**:
  `Papers.arxiv_2606_07169.predictiveLawUnknown`,
  `Papers.arxiv_2606_07169.predictiveHalfWidth`,
  `Papers.arxiv_2606_07169.predictiveHalfWidth_nonneg`,
  `Papers.arxiv_2606_07169.predictiveHalfWidth_pos`,
  `Papers.arxiv_2606_07169.predictiveLawUnknown_eq_map_studentT`,
  `Papers.arxiv_2606_07169.predictiveLawUnknown_coverage`,
  `Papers.arxiv_2606_07169.predictiveLawUnknown_coverage_Icc`,
  `Papers.arxiv_2606_07169.predictiveHalfWidth_strictAnti_eta`.
- **Well-specified Gaussian DGP coverage, width inflation, and almost-sure positive RSS**:
  `Papers.arxiv_2606_07169.hasLaw_predictivePivot_gaussianDGP`,
  `Papers.arxiv_2606_07169.ae_pos_rss_gaussianDGP`,
  `Papers.arxiv_2606_07169.predictiveCoverage_one_gaussianDGP`,
  `Papers.arxiv_2606_07169.widthRatio`,
  `Papers.arxiv_2606_07169.one_lt_widthRatio`,
  `Papers.arxiv_2606_07169.predictiveHalfWidth_eq_widthRatio_mul`,
  `Papers.arxiv_2606_07169.predictiveCoverage_gt_of_lt_one_gaussianDGP`.

## Source correspondence

From `main.tex` (`arXiv:2606.07169v1`):

- Section 5: exact Student-$t$ predictive distribution,
  half-width monotonicity in $\eta$, exact `1 - α` frequentist coverage at $\eta = 1$, and strict
  over-coverage and interval-width inflation for $\eta < 1$ under a well-specified Gaussian DGP.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_07169

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal RealInnerProductSpace Matrix

/-! ### Student-t CDF and Quantile Monotonicity in Degrees of Freedom -/

section StudentTMonotonicity

private lemma prod_gamma_beta_studentT_eq {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν : ν₁ < ν₂) :
    let a := ν₁ / 2
    let b := (ν₂ - ν₁) / 2
    (((gaussianReal 0 1).prod (gammaMeasure a (1 / 2))).prod (gammaMeasure b (1 / 2))).map
        (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1 / √((p.1.2 + p.2) / ν₂), p.1.2 / (p.1.2 + p.2))) =
      (studentTMeasure ν₂).prod (betaMeasure a b) := by
  intro a b
  have ha : 0 < a := half_pos hν₁
  have hb : 0 < b := half_pos (sub_pos.mpr hν)
  have hν₂ : 0 < ν₂ := hν₁.trans hν
  have hab : a + b = ν₂ / 2 := by dsimp [a, b]; ring
  let _ := isProbabilityMeasure_gammaMeasure ha one_half_pos
  let _ := isProbabilityMeasure_gammaMeasure hb one_half_pos
  let _ := isProbabilityMeasure_gammaMeasure (add_pos ha hb) one_half_pos
  let _ := isProbabilityMeasureBeta ha hb
  let _ := isProbabilityMeasure_chiSquaredMeasure hν₂.le
  let _ := isProbabilityMeasure_studentTMeasure hν₂
  let μZ := gaussianReal (0 : ℝ) 1
  let μX := gammaMeasure a (1 / 2)
  let μY := gammaMeasure b (1 / 2)
  let φ₁ : ℝ × ℝ → ℝ × ℝ := Prod.swap ∘ fun z : ℝ × ℝ ↦ (z.1 / (z.1 + z.2), z.1 + z.2)
  have hφ₁ : Measurable φ₁ :=
    measurable_swap.comp
      ((measurable_fst.div (measurable_fst.add measurable_snd)).prodMk
        (measurable_fst.add measurable_snd))
  let φ₂ : ℝ × ℝ → ℝ := fun z : ℝ × ℝ ↦ z.1 / √(z.2 / ν₂)
  have hφ₂ : Measurable φ₂ := measurable_fst.div ((measurable_snd.div_const ν₂).sqrt)
  have hgb : (μX.prod μY).map φ₁ = (chiSquaredMeasure ν₂).prod (betaMeasure a b) := by
    rw [← Measure.map_map measurable_swap (by fun_prop),
      map_div_add_prod_gammaMeasure ha hb one_half_pos, hab,
      ← chiSquaredMeasure_eq_gammaMeasure hν₂, Measure.prod_swap]
  have hstep1 : ((μZ.prod μX).prod μY).map (fun p : (ℝ × ℝ) × ℝ ↦
        (p.1.1, (p.1.2 + p.2, p.1.2 / (p.1.2 + p.2)))) =
      μZ.prod ((chiSquaredMeasure ν₂).prod (betaMeasure a b)) := by
    calc ((μZ.prod μX).prod μY).map
          (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1, (p.1.2 + p.2, p.1.2 / (p.1.2 + p.2))))
        = (μZ.prod (μX.prod μY)).map (Prod.map id φ₁) := by
          have hm1 : Measurable (Prod.map (id : ℝ → ℝ) φ₁) := measurable_id.prodMap hφ₁
          rw [← Measure.prodAssoc_prod,
            Measure.map_map hm1 MeasurableEquiv.prodAssoc.measurable]
          rfl
      _ = (μZ.map id).prod ((μX.prod μY).map φ₁) :=
          (Measure.map_prod_map _ _ measurable_id hφ₁).symm
      _ = μZ.prod ((chiSquaredMeasure ν₂).prod (betaMeasure a b)) := by
          rw [Measure.map_id, hgb]
  have hstep2 : (μZ.prod ((chiSquaredMeasure ν₂).prod (betaMeasure a b))).map
        (fun q : ℝ × ℝ × ℝ ↦ (q.1 / √(q.2.1 / ν₂), q.2.2)) =
      (studentTMeasure ν₂).prod (betaMeasure a b) := by
    calc (μZ.prod ((chiSquaredMeasure ν₂).prod (betaMeasure a b))).map
          (fun q : ℝ × ℝ × ℝ ↦ (q.1 / √(q.2.1 / ν₂), q.2.2))
        = ((μZ.prod (chiSquaredMeasure ν₂)).prod (betaMeasure a b)).map (Prod.map φ₂ id) := by
          rw [← Measure.prodAssoc_prod, Measure.map_map (by fun_prop) (by fun_prop)]
          rfl
      _ = ((μZ.prod (chiSquaredMeasure ν₂)).map φ₂).prod ((betaMeasure a b).map id) :=
          (Measure.map_prod_map _ _ hφ₂ measurable_id).symm
      _ = (studentTMeasure ν₂).prod (betaMeasure a b) := by
          rw [map_div_sqrt_chiSquaredMeasure hν₂, Measure.map_id]
  rw [← hstep2, ← hstep1, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private lemma cdf_studentTMeasure_eq_integral_beta {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν : ν₁ < ν₂)
    (c : ℝ) :
    cdf (studentTMeasure ν₁) c =
      ∫ u, cdf (studentTMeasure ν₂) (c * √((ν₂ / ν₁) * u))
        ∂(betaMeasure (ν₁ / 2) ((ν₂ - ν₁) / 2)) := by
  let a := ν₁ / 2
  let b := (ν₂ - ν₁) / 2
  have ha : 0 < a := half_pos hν₁
  have hb : 0 < b := half_pos (sub_pos.mpr hν)
  have hν₂ : 0 < ν₂ := hν₁.trans hν
  let _ := isProbabilityMeasure_gammaMeasure ha one_half_pos
  let _ := isProbabilityMeasure_gammaMeasure hb one_half_pos
  let _ := isProbabilityMeasureBeta ha hb
  let _ := isProbabilityMeasure_studentTMeasure hν₁
  let _ := isProbabilityMeasure_studentTMeasure hν₂
  let μZ := gaussianReal (0 : ℝ) 1
  let μX := gammaMeasure a (1 / 2)
  let μY := gammaMeasure b (1 / 2)
  let μ := (μZ.prod μX).prod μY
  let ratio₁ : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ p.1.1 / √(p.1.2 / ν₁)
  let g : (ℝ × ℝ) × ℝ → ℝ × ℝ :=
    fun p ↦ (p.1.1 / √((p.1.2 + p.2) / ν₂), p.1.2 / (p.1.2 + p.2))
  have hratio₁ : μ.map ratio₁ = studentTMeasure ν₁ := by
    have hf : ratio₁ = (fun z : ℝ × ℝ ↦ z.1 / √(z.2 / ν₁)) ∘ Prod.fst := rfl
    rw [hf, ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul, show μX = chiSquaredMeasure ν₁ from (chiSquaredMeasure_eq_gammaMeasure hν₁).symm,
      map_div_sqrt_chiSquaredMeasure hν₁]
  have hae_pos : ∀ᵐ p ∂μ, 0 < p.1.2 ∧ 0 < p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_snd.ae (ae_pos_gammaMeasure a (1 / 2)))).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_pos_gammaMeasure b (1 / 2)))
  let E : Set (ℝ × ℝ) := {q | q.1 ≤ c * √((ν₂ / ν₁) * q.2)}
  have hE : MeasurableSet E := measurableSet_le measurable_fst (by fun_prop)
  have hset_ae : (ratio₁ ⁻¹' Set.Iic c : Set ((ℝ × ℝ) × ℝ)) =ᵐ[μ] g ⁻¹' E := by
    filter_upwards [hae_pos] with p ⟨hx, hy⟩
    have hsum : 0 < p.1.2 + p.2 := add_pos hx hy
    have hfactor : 0 < √((ν₂ / ν₁) * (p.1.2 / (p.1.2 + p.2))) :=
      Real.sqrt_pos.mpr (mul_pos (div_pos hν₂ hν₁) (div_pos hx hsum))
    have hsqrt : √(p.1.2 / ν₁) =
        √((p.1.2 + p.2) / ν₂) * √((ν₂ / ν₁) * (p.1.2 / (p.1.2 + p.2))) := by
      rw [← Real.sqrt_mul (div_pos hsum hν₂).le]
      congr 1
      field_simp [hν₁.ne', hν₂.ne', hsum.ne']
    simp only [Set.mem_preimage, Set.mem_Iic, E, Set.mem_ofPred_eq, ratio₁, g]
    rw [hsqrt, ← div_div, div_le_iff₀ hfactor]
  have hprod_eq : cdf (studentTMeasure ν₁) c =
      ((studentTMeasure ν₂).prod (betaMeasure a b)).real E := by
    rw [cdf_eq_real, ← hratio₁, map_measureReal_apply (by fun_prop) measurableSet_Iic,
      measureReal_congr hset_ae, ← map_measureReal_apply (by fun_prop) hE,
      prod_gamma_beta_studentT_eq hν₁ hν]
  rw [hprod_eq, measureReal_def]
  have hswap : ((studentTMeasure ν₂).prod (betaMeasure a b)) E =
      ∫⁻ u, (studentTMeasure ν₂) {t | t ≤ c * √((ν₂ / ν₁) * u)} ∂(betaMeasure a b) := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hE,
      Measure.prod_apply (measurable_swap hE)]
    rfl
  rw [hswap]
  have hsec : ∀ u, (studentTMeasure ν₂) {t | t ≤ c * √((ν₂ / ν₁) * u)} =
      ENNReal.ofReal (cdf (studentTMeasure ν₂) (c * √((ν₂ / ν₁) * u))) := fun u ↦ by
    rw [ofReal_cdf]
    rfl
  simp_rw [hsec]
  have hcont : Continuous (fun u : ℝ ↦ cdf (studentTMeasure ν₂) (c * √((ν₂ / ν₁) * u))) :=
    (continuous_cdf_studentTMeasure hν₂).comp (by fun_prop)
  have hfin : ∀ᵐ u ∂(betaMeasure a b),
      ENNReal.ofReal (cdf (studentTMeasure ν₂) (c * √((ν₂ / ν₁) * u))) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [← integral_toReal hcont.measurable.ennreal_ofReal.aemeasurable hfin]
  exact integral_congr_ae (ae_of_all _ fun u ↦ ENNReal.toReal_ofReal (cdf_nonneg _ _))

private lemma continuous_studentTPDFReal_of_pos {ν : ℝ} (hν : 0 < ν) :
    Continuous (studentTPDFReal ν) := by
  have heq : studentTPDFReal ν = fun x ↦
      Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * Real.Gamma (ν / 2)) *
        (1 + x ^ 2 / ν) ^ (-((ν + 1) / 2)) :=
    funext (studentTPDFReal_of_pos hν)
  rw [heq]
  refine continuous_const.mul (Continuous.rpow_const (by fun_prop) fun x ↦ ?_)
  left
  positivity

private lemma strictAntiOn_studentT_scaled_deriv {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) :
    StrictAntiOn (fun w ↦ studentTPDFReal ν (c * √w) * (c / (2 * √w))) (Set.Ioi 0) := by
  intro w₁ hw₁ w₂ hw₂ hw₁₂
  have hsw₁ : 0 < √w₁ := Real.sqrt_pos.mpr hw₁
  have hsw₁₂ : √w₁ < √w₂ := Real.sqrt_lt_sqrt hw₁.le hw₁₂
  have hc₁ : 0 < c * √w₁ := mul_pos hc hsw₁
  have hc₁₂ : c * √w₁ < c * √w₂ := mul_lt_mul_of_pos_left hsw₁₂ hc
  have hsq : (c * √w₁) ^ 2 < (c * √w₂) ^ 2 := sq_lt_sq' (by linarith) hc₁₂
  have hbase1 : 0 < 1 + (c * √w₁) ^ 2 / ν := by positivity
  have hbase12 : 1 + (c * √w₁) ^ 2 / ν < 1 + (c * √w₂) ^ 2 / ν := by gcongr
  have hrpow : (1 + (c * √w₂) ^ 2 / ν) ^ (-((ν + 1) / 2)) <
      (1 + (c * √w₁) ^ 2 / ν) ^ (-((ν + 1) / 2)) :=
    Real.rpow_lt_rpow_of_neg hbase1 hbase12 (by linarith)
  have hpdf_lt : studentTPDFReal ν (c * √w₂) < studentTPDFReal ν (c * √w₁) := by
    rw [studentTPDFReal_of_pos hν, studentTPDFReal_of_pos hν]
    exact mul_lt_mul_of_pos_left hrpow (studentT_const_pos hν)
  have hder_lt : c / (2 * √w₂) < c / (2 * √w₁) :=
    div_lt_div_of_pos_left hc (by positivity) (by linarith)
  exact mul_lt_mul' hpdf_lt.le hder_lt (by positivity) (studentTPDFReal_pos hν _)

/-- **Student-$t$ CDF monotonicity in degrees of freedom**: for `0 < ν₁ < ν₂` and `0 < c`,
`cdf (studentTMeasure ν₁) c < cdf (studentTMeasure ν₂) c`. -/
theorem cdf_studentTMeasure_strictMono_df {ν₁ ν₂ c : ℝ} (hν₁ : 0 < ν₁) (hν : ν₁ < ν₂)
    (hc : 0 < c) :
    cdf (studentTMeasure ν₁) c < cdf (studentTMeasure ν₂) c := by
  let a := ν₁ / 2
  let b := (ν₂ - ν₁) / 2
  have ha : 0 < a := half_pos hν₁
  have hb : 0 < b := half_pos (sub_pos.mpr hν)
  have hν₂ : 0 < ν₂ := hν₁.trans hν
  let _ := isProbabilityMeasureBeta ha hb
  let _ := isProbabilityMeasure_studentTMeasure hν₂
  let f : ℝ → ℝ := fun w ↦ cdf (studentTMeasure ν₂) (c * √w)
  let f' : ℝ → ℝ := fun w ↦ studentTPDFReal ν₂ (c * √w) * (c / (2 * √w))
  have hf_cont : Continuous f := (continuous_cdf_studentTMeasure hν₂).comp (by fun_prop)
  have hderiv : ∀ w ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' w) w := by
    intro w hw
    have hw_pos : 0 < w := hw
    have hsqrt : HasDerivAt (fun x : ℝ ↦ c * √x) (c / (2 * √w)) w := by
      simpa only [mul_one_div] using (Real.hasDerivAt_sqrt hw_pos.ne').const_mul c
    have hcdf_deriv :
        HasDerivAt (cdf (studentTMeasure ν₂)) (studentTPDFReal ν₂ (c * √w)) (c * √w) :=
      hasDerivAt_cdf_of_eq_withDensity
        (by rw [studentTMeasure_def, funext (studentTPDF_eq_ofReal ν₂)])
        (measurable_studentTPDFReal ν₂).aemeasurable
        (ae_of_all _ (studentTPDFReal_nonneg ν₂))
        (continuous_studentTPDFReal_of_pos hν₂).continuousAt
    exact hcdf_deriv.comp w hsqrt
  have hanti := strictAntiOn_studentT_scaled_deriv hν₂ hc
  have hmvt_lt : ∀ w ∈ Set.Ioi (0 : ℝ), w ≠ 1 → f w < f 1 + f' 1 * (w - 1) := by
    intro w hw hne
    rcases lt_or_gt_of_ne hne with hw1 | hw1
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hw1 hf_cont.continuousOn
        fun x hx ↦ hderiv x (lt_trans hw hx.1)
      have hder_gt : f' 1 < f' ξ := hanti (lt_trans hw hξ.1) (by norm_num) hξ.2
      rw [hslope] at hder_gt
      have hmul : f' 1 * (1 - w) < f 1 - f w := (lt_div_iff₀ (sub_pos.mpr hw1)).mp hder_gt
      linarith
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hw1 hf_cont.continuousOn
        fun x hx ↦ hderiv x (lt_trans one_pos hx.1)
      have hder_lt : f' ξ < f' 1 := hanti (by norm_num) (lt_trans one_pos hξ.1) hξ.1
      rw [hslope] at hder_lt
      have hmul : f w - f 1 < f' 1 * (w - 1) := (div_lt_iff₀ (sub_pos.mpr hw1)).mp hder_lt
      linarith
  let g : ℝ → ℝ := fun u ↦ f 1 + f' 1 * ((ν₂ / ν₁) * u - 1) - f ((ν₂ / ν₁) * u)
  have hnull : NullSingletonClass (betaMeasure a b) :=
    ⟨fun x ↦ by
      rw [betaMeasure_eq_withDensity_ofReal]
      exact withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩
  have hae_pos_g : ∀ᵐ u ∂(betaMeasure a b), 0 < g u := by
    filter_upwards [ae_mem_Ioo_betaMeasure a b, (betaMeasure a b).ae_ne (ν₁ / ν₂)] with u hu hne
    have hw_ne : (ν₂ / ν₁) * u ≠ 1 := fun heq ↦
      hne (by field_simp [hν₁.ne', hν₂.ne'] at heq ⊢; linarith)
    exact sub_pos.mpr (hmvt_lt ((ν₂ / ν₁) * u) (mul_pos (div_pos hν₂ hν₁) hu.1) hw_ne)
  have hint_id : Integrable (fun u : ℝ ↦ u) (betaMeasure a b) := by
    simpa only [pow_one] using integrable_pow_betaMeasure ha hb 1
  have hint_lin : Integrable (fun u : ℝ ↦ f 1 + f' 1 * ((ν₂ / ν₁) * u - 1)) (betaMeasure a b) :=
    (integrable_const _).add (((hint_id.const_mul (ν₂ / ν₁)).sub (integrable_const _)).const_mul _)
  have hint_f : Integrable (fun u : ℝ ↦ f ((ν₂ / ν₁) * u)) (betaMeasure a b) :=
    Integrable.of_mem_Icc (0 : ℝ) 1
      (hf_cont.comp (continuous_const.mul continuous_id)).measurable.aemeasurable
      (ae_of_all _ fun u ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
  have hsupp_pos : 0 < (betaMeasure a b) (Function.support g) := by
    have hcompl : (betaMeasure a b) (Function.support g)ᶜ = 0 :=
      ae_iff.mp (hae_pos_g.mono fun _ h ↦ h.ne')
    rw [measure_congr (ae_eq_univ.2 hcompl), measure_univ]
    exact zero_lt_one
  have hg_pos : 0 < ∫ u, g u ∂(betaMeasure a b) :=
    (integral_pos_iff_support_of_nonneg_ae (hae_pos_g.mono fun _ h ↦ h.le)
      (hint_lin.sub hint_f)).mpr hsupp_pos
  have hmean : ∫ u, ((ν₂ / ν₁) * u - 1) ∂(betaMeasure a b) = 0 := by
    rw [integral_sub (hint_id.const_mul (ν₂ / ν₁)) (integrable_const 1),
      integral_const_mul, integral_id_betaMeasure ha hb, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    dsimp [a, b]
    field_simp [hν₁.ne', hν₂.ne']
    ring
  have hint_lin_eq : ∫ u, (f 1 + f' 1 * ((ν₂ / ν₁) * u - 1)) ∂(betaMeasure a b) = f 1 := by
    rw [integral_add (f := fun _ ↦ f 1) (g := fun u ↦ f' 1 * ((ν₂ / ν₁) * u - 1))
        (integrable_const (f 1))
        (((hint_id.const_mul (ν₂ / ν₁)).sub (integrable_const 1)).const_mul (f' 1)),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hmean, mul_zero,
      add_zero]
  rw [integral_sub hint_lin hint_f, hint_lin_eq] at hg_pos
  have hf1 : f 1 = cdf (studentTMeasure ν₂) c := by simp [f]
  rw [cdf_studentTMeasure_eq_integral_beta hν₁ hν c]
  linarith

private lemma quantile_studentTMeasure_pos {ν u : ℝ} (hν : 0 < ν)
    (hu : u ∈ Set.Ioo (2⁻¹ : ℝ) 1) :
    0 < (studentTMeasure ν).quantile u := by
  let _ := isProbabilityMeasure_studentTMeasure hν
  have h0 : cdf (studentTMeasure ν) 0 = 2⁻¹ := by
    have hneg : cdf (studentTMeasure ν) (-0) = 1 - cdf (studentTMeasure ν) 0 := by
      rw [cdf_eq_real, ← measureReal_congr (Iio_ae_eq_Iic' (studentTMeasure_absolutelyContinuous ν
        (measure_singleton (-0)))), Measure.measureReal_Iio_neg]
    rw [neg_zero] at hneg
    linarith
  have hq : cdf (studentTMeasure ν) ((studentTMeasure ν).quantile u) = u :=
    Measure.cdf_quantile _ (continuous_cdf_studentTMeasure hν) (by linarith [hu.1]) hu.2
  refine (strictMono_cdf_studentTMeasure hν).lt_iff_lt.mp ?_
  rw [h0, hq]
  exact hu.1

/-- **Student-$t$ quantile monotonicity in degrees of freedom**: for `0 < ν₁ < ν₂` and
`u ∈ Set.Ioo (1 / 2) 1`, `(studentTMeasure ν₂).quantile u < (studentTMeasure ν₁).quantile u`. -/
theorem quantile_studentTMeasure_strictAnti_df {ν₁ ν₂ u : ℝ} (hν₁ : 0 < ν₁) (hν : ν₁ < ν₂)
    (hu : u ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    (studentTMeasure ν₂).quantile u < (studentTMeasure ν₁).quantile u := by
  have hν₂ : 0 < ν₂ := hν₁.trans hν
  have hu' : u ∈ Set.Ioo (2⁻¹ : ℝ) 1 := by simpa only [one_div] using hu
  have hq₂ : 0 < (studentTMeasure ν₂).quantile u := quantile_studentTMeasure_pos hν₂ hu'
  have hc₂ : cdf (studentTMeasure ν₂) ((studentTMeasure ν₂).quantile u) = u :=
    Measure.cdf_quantile _ (continuous_cdf_studentTMeasure hν₂) (by linarith [hu.1]) hu.2
  have hc₁ : cdf (studentTMeasure ν₁) ((studentTMeasure ν₁).quantile u) = u :=
    Measure.cdf_quantile _ (continuous_cdf_studentTMeasure hν₁) (by linarith [hu.1]) hu.2
  have hlt : cdf (studentTMeasure ν₁) ((studentTMeasure ν₂).quantile u) <
      cdf (studentTMeasure ν₁) ((studentTMeasure ν₁).quantile u) :=
    calc cdf (studentTMeasure ν₁) ((studentTMeasure ν₂).quantile u)
        < cdf (studentTMeasure ν₂) ((studentTMeasure ν₂).quantile u) :=
          cdf_studentTMeasure_strictMono_df hν₁ hν hq₂
      _ = u := hc₂
      _ = cdf (studentTMeasure ν₁) ((studentTMeasure ν₁).quantile u) := hc₁.symm
  exact (strictMono_cdf_studentTMeasure hν₁).lt_iff_lt.mp hlt

end StudentTMonotonicity

/-! ### Exact Student-t Predictive Law and Half-Width Monotonicity (Section 5 & Figure 4) -/

section PredictiveLaw

/-- Reference-prior posterior predictive distribution for a new observation `Ynew` at covariate
`xNew`, under power posterior `powerPosteriorUnknown η X y`. -/
def predictiveLawUnknown (η : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (xNew : EuclideanSpace ℝ (Fin d)) : Measure ℝ :=
  (powerPosteriorUnknown η X y).bind (fun p ↦ gaussianReal ⟪xNew, p.1⟫ (Real.toNNReal p.2))

/-- Unfolding equation for `predictiveLawUnknown`. -/
lemma predictiveLawUnknown_def (η : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (xNew : EuclideanSpace ℝ (Fin d)) :
    predictiveLawUnknown η X y xNew =
      (powerPosteriorUnknown η X y).bind
        (fun p ↦ gaussianReal ⟪xNew, p.1⟫ (Real.toNNReal p.2)) := rfl

/-- Exact equal-tailed `1 - α` Student-$t$ predictive half-width at learning rate `η`,
$\mathrm{t}_{\eta n - d, 1 - \alpha/2} \sqrt{\frac{\mathrm{RSS}}{\eta n - d}
(\eta + x_{\mathrm{new}}^\top (X^\top X)^{-1} x_{\mathrm{new}})}$. -/
def predictiveHalfWidth (n d : ℕ) (η α : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (xNew : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (studentTMeasure (η * (n : ℝ) - d)).quantile (1 - α / 2) *
    √((rss X y / (η * (n : ℝ) - d)) * (η + leverage X xNew))

/-- Unfolding equation for `predictiveHalfWidth`. -/
lemma predictiveHalfWidth_def (n d : ℕ) (η α : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (xNew : EuclideanSpace ℝ (Fin d)) :
    predictiveHalfWidth n d η α X y xNew =
      (studentTMeasure (η * (n : ℝ) - d)).quantile (1 - α / 2) *
        √((rss X y / (η * (n : ℝ) - d)) * (η + leverage X xNew)) := rfl

private lemma mem_Ioo_one_sub_half_of_mem_Ioo {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 - α / 2 ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
  ⟨by linarith [hα.2], by linarith [hα.1]⟩

private lemma mem_Ioo_one_sub_half_bounds {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 - α / 2 ∈ Set.Ioo (2⁻¹ : ℝ) 1 ∧ 0 < 1 - α / 2 ∧ 1 - α / 2 < 1 := by
  have hu : 1 - α / 2 ∈ Set.Ioo (2⁻¹ : ℝ) 1 := by
    simpa only [one_div] using mem_Ioo_one_sub_half_of_mem_Ioo hα
  exact ⟨hu, by linarith [hu.1], hu.2⟩

/-- Nonnegativity of `predictiveHalfWidth` for `α ∈ Set.Ioo 0 1`, `(d : ℝ) < η * n`, and full
column rank. -/
theorem predictiveHalfWidth_nonneg {n d : ℕ} {η α : ℝ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {xNew : EuclideanSpace ℝ (Fin d)}
    (hX : Function.Injective X.mulVec) (hnd : (d : ℝ) < η * (n : ℝ))
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ predictiveHalfWidth n d η α X y xNew := by
  have hν : 0 < η * (n : ℝ) - d := sub_pos.mpr hnd
  have hu : 1 - α / 2 ∈ Set.Ioo (2⁻¹ : ℝ) 1 := by
    simpa only [one_div] using mem_Ioo_one_sub_half_of_mem_Ioo hα
  have hq : 0 < (studentTMeasure (η * (n : ℝ) - d)).quantile (1 - α / 2) :=
    quantile_studentTMeasure_pos hν hu
  have _ : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
  rw [predictiveHalfWidth_def]
  exact mul_nonneg hq.le (Real.sqrt_nonneg _)

/-- Strict positivity of `predictiveHalfWidth` when `0 < rss X y` in addition to the standing
regularity hypotheses. -/
theorem predictiveHalfWidth_pos {n d : ℕ} {η α : ℝ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {xNew : EuclideanSpace ℝ (Fin d)}
    (hX : Function.Injective X.mulVec) (hη : 0 < η) (hnd : (d : ℝ) < η * (n : ℝ))
    (hrss : 0 < rss X y) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < predictiveHalfWidth n d η α X y xNew := by
  have hν : 0 < η * (n : ℝ) - d := sub_pos.mpr hnd
  have hu : 1 - α / 2 ∈ Set.Ioo (2⁻¹ : ℝ) 1 := by
    simpa only [one_div] using mem_Ioo_one_sub_half_of_mem_Ioo hα
  have hq : 0 < (studentTMeasure (η * (n : ℝ) - d)).quantile (1 - α / 2) :=
    quantile_studentTMeasure_pos hν hu
  have hG : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
  have hlev : 0 ≤ leverage X xNew := leverage_nonneg hG xNew
  have hrad : 0 < (rss X y / (η * (n : ℝ) - d)) * (η + leverage X xNew) :=
    mul_pos (div_pos hrss hν) (by linarith)
  rw [predictiveHalfWidth_def]
  exact mul_pos hq (Real.sqrt_pos.mpr hrad)

private lemma measurable_predictiveKernel {d : ℕ} (xNew : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      gaussianReal ⟪xNew, p.1⟫ (Real.toNNReal p.2)) :=
  measurable_gaussianReal.comp
    (((continuous_const.inner continuous_fst).measurable).prodMk measurable_snd.real_toNNReal)

private lemma charFun_bind_eq_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (κ : α → Measure ℝ) (hκ : Measurable κ)
    [∀ a, IsProbabilityMeasure (κ a)] (t : ℝ) :
    charFun (μ.bind κ) t = ∫ a, charFun (κ a) t ∂μ := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp (⟪x, t⟫ * Complex.I)) (μ.bind κ) := by
    fun_prop
  have hbound : ∀ x : ℝ, ‖Complex.exp (⟪x, t⟫ * Complex.I)‖ ≤ 1 := fun x ↦ by
    rw [RCLike.inner_apply, conj_trivial]
    norm_cast
    rw [Complex.norm_exp_ofReal_mul_I]
  have hint : Integrable (fun x : ℝ ↦ Complex.exp (⟪x, t⟫ * Complex.I)) (μ.bind κ) := by
    have _ : IsProbabilityMeasure (μ.bind κ) :=
      isProbabilityMeasure_bind hκ.aemeasurable (ae_of_all _ fun _ ↦ inferInstance)
    exact Integrable.of_bound hmeas 1 (ae_of_all _ hbound)
  simp_rw [charFun_apply]
  rw [Measure.integral_bind hκ.aemeasurable hint]

private lemma gaussian_bind_gaussianReal_eq {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : Function.Injective X.mulVec) (m : EuclideanSpace ℝ (Fin d))
    (xNew : EuclideanSpace ℝ (Fin d)) {η σ2 : ℝ} (hη : 0 < η) (hσ2 : 0 < σ2) :
    (multivariateGaussian m ((σ2 / η) • (gramMatrix X)⁻¹)).bind
        (fun β ↦ gaussianReal ⟪xNew, β⟫ (Real.toNNReal σ2)) =
      gaussianReal ⟪xNew, m⟫ (Real.toNNReal (σ2 * (1 + leverage X xNew / η))) := by
  have hG : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
  have hS : ((σ2 / η) • (gramMatrix X)⁻¹).PosSemidef := hG.inv.posSemidef.smul (div_pos hσ2 hη).le
  have hlev : 0 ≤ leverage X xNew := leverage_nonneg hG xNew
  have hvar_nn : 0 ≤ σ2 * (1 + leverage X xNew / η) :=
    mul_nonneg hσ2.le (add_nonneg zero_le_one (div_nonneg hlev hη.le))
  have hκ : Measurable (fun β : EuclideanSpace ℝ (Fin d) ↦
      gaussianReal ⟪xNew, β⟫ (Real.toNNReal σ2)) :=
    measurable_gaussianReal.comp
      (((continuous_const.inner continuous_id).measurable).prodMk measurable_const)
  have _ : IsProbabilityMeasure
      ((multivariateGaussian m ((σ2 / η) • (gramMatrix X)⁻¹)).bind
        (fun β ↦ gaussianReal ⟪xNew, β⟫ (Real.toNNReal σ2))) :=
    isProbabilityMeasure_bind hκ.aemeasurable (ae_of_all _ fun _ ↦ inferInstance)
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_bind_eq_integral _ _ hκ t]
  have hinner : ∀ β : EuclideanSpace ℝ (Fin d),
      charFun (gaussianReal ⟪xNew, β⟫ (Real.toNNReal σ2)) t =
        Complex.exp (-(σ2 : ℂ) * (t : ℂ) ^ 2 / 2) *
          Complex.exp (⟪t • xNew, β⟫ * Complex.I) := fun β ↦ by
    rw [charFun_gaussianReal, Real.coe_toNNReal _ hσ2.le, ← Complex.exp_add]
    congr 1
    rw [real_inner_smul_left]
    push_cast
    ring
  simp_rw [hinner, integral_const_mul]
  have hcomm : (fun β : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (⟪t • xNew, β⟫ * Complex.I)) =
      fun β ↦ Complex.exp (⟪β, t • xNew⟫ * Complex.I) := funext fun β ↦ by
    rw [real_inner_comm]
  rw [hcomm, ← charFun_apply, charFun_multivariateGaussian hS (t • xNew), ← Complex.exp_add,
    charFun_gaussianReal, Real.coe_toNNReal _ hvar_nn]
  congr 1
  have hquad : (t • xNew).ofLp ⬝ᵥ ((σ2 / η) • (gramMatrix X)⁻¹) *ᵥ (t • xNew).ofLp =
      t ^ 2 * (σ2 / η) * leverage X xNew := by
    have hsmul : (t • xNew).ofLp = t • xNew.ofLp := rfl
    simp only [hsmul, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, leverage_apply]
    have hinner_eq : ⟪xNew, (gramMatrix X)⁻¹.toEuclideanLin xNew⟫ =
        xNew.ofLp ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ xNew.ofLp) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hinner_eq]
    ring
  change -↑σ2 * ↑t ^ 2 / 2 +
      (↑⟪t • xNew, m⟫ * Complex.I -
        ↑((t • xNew).ofLp ⬝ᵥ ((σ2 / η) • (gramMatrix X)⁻¹) *ᵥ (t • xNew).ofLp) / 2) =
    ↑t * ↑⟪xNew, m⟫ * Complex.I - ↑(σ2 * (1 + leverage X xNew / η)) * ↑t ^ 2 / 2
  rw [hquad, real_inner_smul_left]
  push_cast
  ring

private lemma map_scale_div_chiSquaredMeasure {η c : ℝ} {n d : ℕ} (hη : 0 < η)
    (hnd : (d : ℝ) < η * (n : ℝ)) (hc : 0 < c) :
    (chiSquaredMeasure (η * (n : ℝ) - d)).map (fun v ↦ η * c / v) =
      inverseGammaMeasure ((η * (n : ℝ) - d) / 2) (η * c / 2) := by
  have ha : 0 < (η * (n : ℝ) - d) / 2 := by linarith
  have hr : 0 < η * c / 2 := by positivity
  have hηc : 0 < η * c := mul_pos hη hc
  have hchi : chiSquaredMeasure (η * (n : ℝ) - d) =
      (gammaMeasure ((η * (n : ℝ) - d) / 2) (η * c / 2)).map (fun τ ↦ (η * c) * τ) := by
    rw [gammaMeasure_map_const_mul hηc,
      show η * c / 2 / (η * c) = 1 / 2 by field_simp [hηc.ne'],
      chiSquaredMeasure_eq_gammaMeasure (sub_pos.mpr hnd)]
  have hcomp : (fun v : ℝ ↦ η * c / v) ∘ (fun τ : ℝ ↦ (η * c) * τ) = Inv.inv := by
    funext τ
    simp only [Function.comp_apply]
    field_simp [hηc.ne']
  rw [hchi, Measure.map_map (by fun_prop) (by fun_prop), hcomp, inverseGammaMeasure_of_pos ha hr]

private lemma bind_map_gaussianReal_eq_prod {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ → ℝ) (hf : Measurable (fun p : α × ℝ ↦ f p.1 p.2)) :
    μ.bind (fun a ↦ (gaussianReal 0 1).map (fun z ↦ f a z)) =
      (μ.prod (gaussianReal 0 1)).map (fun p ↦ f p.1 p.2) := by
  have hfa : ∀ a : α, Measurable (fun z ↦ f a z) := fun a ↦ hf.comp measurable_prodMk_left
  have hm : Measurable (fun a ↦ (gaussianReal 0 1).map (fun z ↦ f a z)) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hfun : (fun a ↦ ((gaussianReal 0 1).map (fun z ↦ f a z)) s) =
        fun a ↦ gaussianReal 0 1 (Prod.mk a ⁻¹' (fun p : α × ℝ ↦ f p.1 p.2) ⁻¹' s) := by
      ext a
      rw [Measure.map_apply (hfa a) hs]
      rfl
    rw [hfun]
    let κ : Kernel α ℝ := Kernel.const α (gaussianReal 0 1)
    have hmk : IsMarkovKernel κ := ⟨fun _ ↦ inferInstance⟩
    exact Kernel.measurable_kernel_prodMk_left (κ := κ) (hs.preimage hf)
  ext s hs
  rw [Measure.bind_apply hs hm.aemeasurable, Measure.map_apply hf hs,
    Measure.prod_apply (hs.preimage hf)]
  refine lintegral_congr fun a ↦ ?_
  rw [Measure.map_apply (hfa a) hs]
  rfl

/-- **Exact Student-$t$ predictive law**: under full column rank, `0 < η`, `(d : ℝ) < η * n`, and
`0 < rss X y`, the predictive distribution `predictiveLawUnknown η X y xNew` is the Student-$t$
location-scale family with `η * n - d` degrees of freedom, location `⟪xNew, olsBetaHat X y⟫`,
and scale `√((rss X y / (η * n - d)) * (η + leverage X xNew))`. -/
theorem predictiveLawUnknown_eq_map_studentT {η : ℝ} {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {xNew : EuclideanSpace ℝ (Fin d)}
    (hX : Function.Injective X.mulVec) (hη : 0 < η) (hnd : (d : ℝ) < η * (n : ℝ))
    (hrss : 0 < rss X y) :
    predictiveLawUnknown η X y xNew =
      (studentTMeasure (η * (n : ℝ) - d)).map
        (fun t ↦ ⟪xNew, olsBetaHat X y⟫ +
          √((rss X y / (η * (n : ℝ) - d)) * (η + leverage X xNew)) * t) := by
  have ha : 0 < (η * (n : ℝ) - d) / 2 := by linarith
  have hr : 0 < η * rss X y / 2 := by positivity
  have hν : 0 < η * (n : ℝ) - d := sub_pos.mpr hnd
  let _ := isProbabilityMeasure_inverseGammaMeasure ha hr
  let _ := isProbabilityMeasure_chiSquaredMeasure hν.le
  let ν := η * (n : ℝ) - d
  let c₁ := ⟪xNew, olsBetaHat X y⟫
  let c₂ := 1 + leverage X xNew / η
  have hG : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
  have hc₂ : 0 < c₂ :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg (leverage_nonneg hG xNew) hη.le)
  let κ₁ : ℝ → Measure (EuclideanSpace ℝ (Fin d) × ℝ) := fun σ2 ↦
    (multivariateGaussian (olsBetaHat X y) ((σ2 / η) • (gramMatrix X)⁻¹)).map (fun β ↦ (β, σ2))
  have hκ₁ : Measurable κ₁ := by
    refine Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_
    have hfun : (fun σ2 ↦ κ₁ σ2 t) =
        fun σ2 ↦ multivariateGaussian (olsBetaHat X y) ((σ2 / η) • (gramMatrix X)⁻¹)
          (Prod.mk σ2 ⁻¹' (Prod.swap ⁻¹' t)) := by
      ext σ2
      rw [Measure.map_apply measurable_prodMk_right ht]
      rfl
    rw [hfun]
    exact measurable_multivariateGaussian_prodMk_left_apply measurable_const (by fun_prop)
      measurable_id (measurable_swap ht)
  let κ₂ : EuclideanSpace ℝ (Fin d) × ℝ → Measure ℝ :=
    fun p ↦ gaussianReal ⟪xNew, p.1⟫ (Real.toNNReal p.2)
  have hκ₂ : Measurable κ₂ := measurable_predictiveKernel xNew
  have hstep1 : predictiveLawUnknown η X y xNew =
      (inverseGammaMeasure (ν / 2) (η * rss X y / 2)).bind
        (fun σ2 ↦ gaussianReal c₁ (Real.toNNReal (σ2 * c₂))) := by
    rw [predictiveLawUnknown_def, powerPosteriorUnknown_eq_bind hX hη hnd hrss,
      Measure.bind_bind hκ₁.aemeasurable hκ₂.aemeasurable]
    refine Measure.bind_congr_right ?_
    filter_upwards [ae_pos_inverseGammaMeasure (ν / 2) (η * rss X y / 2)] with σ2 hσ2
    rw [Measure.bind_map measurable_prodMk_right.aemeasurable hκ₂.aemeasurable]
    exact gaussian_bind_gaussianReal_eq hX (olsBetaHat X y) xNew hη hσ2
  have hstep2 : (inverseGammaMeasure (ν / 2) (η * rss X y / 2)).bind
        (fun σ2 ↦ gaussianReal c₁ (Real.toNNReal (σ2 * c₂))) =
      (inverseGammaMeasure (ν / 2) (η * rss X y / 2)).bind
        (fun σ2 ↦ (gaussianReal 0 1).map (fun z ↦ c₁ + √(σ2 * c₂) * z)) := by
    refine Measure.bind_congr_right ?_
    filter_upwards [ae_pos_inverseGammaMeasure (ν / 2) (η * rss X y / 2)] with σ2 hσ2
    rw [gaussianReal_map_const_add_const_mul]
    simp only [mul_zero, add_zero, mul_one]
    congr 1
    apply NNReal.coe_injective
    simp [Real.coe_toNNReal _ (mul_pos hσ2 hc₂).le, Real.sq_sqrt (mul_pos hσ2 hc₂).le]
  rw [hstep1, hstep2, bind_map_gaussianReal_eq_prod _ _ (by fun_prop),
    ← map_scale_div_chiSquaredMeasure hη hnd hrss,
    ← Measure.map_id (μ := gaussianReal (0 : ℝ) 1),
    Measure.map_prod_map _ _ (by fun_prop) measurable_id,
    Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.prod_swap (μ := gaussianReal (0 : ℝ) 1) (ν := chiSquaredMeasure ν),
    Measure.map_map (by fun_prop) measurable_swap]
  have hae_v : ∀ᵐ p ∂((gaussianReal (0 : ℝ) 1).prod (chiSquaredMeasure ν)), 0 < p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_pos_chiSquaredMeasure hν)
  have hcongr : (fun p : ℝ × ℝ ↦ c₁ + √((η * rss X y / p.2) * c₂) * p.1) =ᵐ[(gaussianReal 0 1).prod
      (chiSquaredMeasure ν)]
      (fun p : ℝ × ℝ ↦
        c₁ + √((rss X y / ν) * (η + leverage X xNew)) * (p.1 / √(p.2 / ν))) := by
    filter_upwards [hae_v] with p hp
    have hrad : (η * rss X y / p.2) * c₂ =
        ((rss X y / ν) * (η + leverage X xNew)) / (p.2 / ν) := by
      have h1 : (η * rss X y / p.2) * (1 + leverage X xNew / η) =
          rss X y * (η + leverage X xNew) / p.2 := by
        field_simp [hη.ne', hp.ne']
      have h2 : ((rss X y / ν) * (η + leverage X xNew)) / (p.2 / ν) =
          rss X y * (η + leverage X xNew) / p.2 := by
        rw [div_mul_eq_mul_div, div_eq_mul_inv, div_eq_mul_inv p.2 ν, mul_inv_rev, inv_inv]
        calc (rss X y * (η + leverage X xNew)) * ν⁻¹ * (ν * p.2⁻¹)
            = (rss X y * (η + leverage X xNew)) * (ν⁻¹ * ν) * p.2⁻¹ := by ring
          _ = rss X y * (η + leverage X xNew) * p.2⁻¹ := by rw [inv_mul_cancel₀ hν.ne', mul_one]
          _ = rss X y * (η + leverage X xNew) / p.2 := (div_eq_mul_inv _ _).symm
      dsimp [c₂]
      exact h1.trans h2.symm
    rw [hrad, Real.sqrt_div (mul_nonneg (div_nonneg hrss.le hν.le)
      (by linarith [leverage_nonneg hG xNew]))]
    ring
  dsimp only [c₁, ν] at hcongr ⊢
  rw [show ((fun p : ℝ × ℝ ↦ ⟪xNew, olsBetaHat X y⟫ + √(p.1 * c₂) * p.2) ∘
        Prod.map (fun v ↦ η * rss X y / v) id) ∘ Prod.swap =
      fun p : ℝ × ℝ ↦ ⟪xNew, olsBetaHat X y⟫ + √((η * rss X y / p.2) * c₂) * p.1 from rfl,
    Measure.map_congr hcongr,
    show (fun p : ℝ × ℝ ↦ ⟪xNew, olsBetaHat X y⟫ +
        √((rss X y / (η * (n : ℝ) - d)) * (η + leverage X xNew)) *
          (p.1 / √(p.2 / (η * (n : ℝ) - d)))) =
      (fun t : ℝ ↦ ⟪xNew, olsBetaHat X y⟫ +
        √((rss X y / (η * (n : ℝ) - d)) * (η + leverage X xNew)) * t) ∘
        (fun p : ℝ × ℝ ↦ p.1 / √(p.2 / (η * (n : ℝ) - d))) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    map_div_sqrt_chiSquaredMeasure hν]

private lemma studentTMeasure_real_Icc_symm {ν a : ℝ} (hν : 0 < ν) (ha : 0 ≤ a) :
    (studentTMeasure ν).real (Set.Icc (-a) a) = 2 * cdf (studentTMeasure ν) a - 1 := by
  let _ := isProbabilityMeasure_studentTMeasure hν
  have hnull : NullSingletonClass (studentTMeasure ν) :=
    ⟨fun x ↦ studentTMeasure_absolutelyContinuous ν (measure_singleton x)⟩
  rw [← measureReal_congr (Ioc_ae_eq_Icc (a := -a) (b := a)),
    Measure.measureReal_Ioc_eq_cdf_sub _ (by linarith)]
  have hneg : cdf (studentTMeasure ν) (-a) = 1 - cdf (studentTMeasure ν) a := by
    rw [cdf_eq_real, ← measureReal_congr (Iio_ae_eq_Iic' (measure_singleton (-a))),
      Measure.measureReal_Iio_neg]
  rw [hneg]
  ring

/-- **Exact Student-$t$ predictive coverage**: under `predictiveLawUnknown η X y xNew`, the
equal-tailed `1 - α` predictive interval centered at `⟪xNew, olsBetaHat X y⟫` with half-width
`predictiveHalfWidth n d η α X y xNew` has exact probability `1 - α`. -/
theorem predictiveLawUnknown_coverage {η α : ℝ} {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {xNew : EuclideanSpace ℝ (Fin d)}
    (hX : Function.Injective X.mulVec) (hη : 0 < η) (hnd : (d : ℝ) < η * (n : ℝ))
    (hrss : 0 < rss X y) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (predictiveLawUnknown η X y xNew).real
        {z | |z - ⟪xNew, olsBetaHat X y⟫| ≤ predictiveHalfWidth n d η α X y xNew} =
      1 - α := by
  have hν : 0 < η * (n : ℝ) - d := sub_pos.mpr hnd
  obtain ⟨hu, hu0, hu1⟩ := mem_Ioo_one_sub_half_bounds hα
  have hG : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
  let m := ⟪xNew, olsBetaHat X y⟫
  let s := √((rss X y / (η * (n : ℝ) - d)) * (η + leverage X xNew))
  have hs : 0 < s :=
    Real.sqrt_pos.mpr (mul_pos (div_pos hrss hν) (by linarith [leverage_nonneg hG xNew]))
  let q := (studentTMeasure (η * (n : ℝ) - d)).quantile (1 - α / 2)
  have hq : 0 < q := quantile_studentTMeasure_pos hν hu
  have hpre : (fun t : ℝ ↦ m + s * t) ⁻¹'
      {z | |z - m| ≤ predictiveHalfWidth n d η α X y xNew} = Set.Icc (-q) q := by
    ext t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc, add_sub_cancel_left,
      abs_mul, abs_of_pos hs, predictiveHalfWidth_def]
    change s * |t| ≤ q * s ↔ -q ≤ t ∧ t ≤ q
    rw [mul_comm q s, mul_le_mul_iff_right₀ hs, abs_le]
  have hmeas : MeasurableSet {z : ℝ | |z - m| ≤ predictiveHalfWidth n d η α X y xNew} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [predictiveLawUnknown_eq_map_studentT hX hη hnd hrss,
    map_measureReal_apply (by fun_prop) hmeas, hpre,
    studentTMeasure_real_Icc_symm hν hq.le,
    Measure.cdf_quantile _ (continuous_cdf_studentTMeasure hν) hu0 hu1]
  ring

/-- Interval-set companion to `predictiveLawUnknown_coverage`. -/
theorem predictiveLawUnknown_coverage_Icc {η α : ℝ} {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {xNew : EuclideanSpace ℝ (Fin d)}
    (hX : Function.Injective X.mulVec) (hη : 0 < η) (hnd : (d : ℝ) < η * (n : ℝ))
    (hrss : 0 < rss X y) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (predictiveLawUnknown η X y xNew).real
        (Set.Icc (⟪xNew, olsBetaHat X y⟫ - predictiveHalfWidth n d η α X y xNew)
          (⟪xNew, olsBetaHat X y⟫ + predictiveHalfWidth n d η α X y xNew)) =
      1 - α := by
  have heq : Set.Icc (⟪xNew, olsBetaHat X y⟫ - predictiveHalfWidth n d η α X y xNew)
        (⟪xNew, olsBetaHat X y⟫ + predictiveHalfWidth n d η α X y xNew) =
      {z | |z - ⟪xNew, olsBetaHat X y⟫| ≤ predictiveHalfWidth n d η α X y xNew} := by
    ext z
    simp only [Set.mem_Icc, Set.mem_ofPred_eq, abs_sub_le_iff]
    constructor <;> intro h <;> constructor <;> linarith
  rw [heq]
  exact predictiveLawUnknown_coverage hX hη hnd hrss hα

/-- **Strict half-width monotonicity in $\eta$**: smaller learning rates $\eta_1 < \eta_2$ produce
strictly wider predictive intervals whenever $d < \eta_1 n$, $\mathrm{RSS}(X, y) > 0$,
$\alpha \in (0, 1)$, and $X$ has full column rank. -/
theorem predictiveHalfWidth_strictAnti_eta {n d : ℕ} {η₁ η₂ α : ℝ}
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {xNew : EuclideanSpace ℝ (Fin d)} (hη₁ : 0 < η₁) (hη : η₁ < η₂)
    (hnd : (d : ℝ) < η₁ * (n : ℝ)) (hX : Function.Injective X.mulVec)
    (hrss : 0 < rss X y) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    predictiveHalfWidth n d η₂ α X y xNew < predictiveHalfWidth n d η₁ α X y xNew := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hn
    have hn0 : (n : ℝ) = 0 := le_antisymm (not_lt.mp hn) (Nat.cast_nonneg n)
    rw [hn0, mul_zero] at hnd
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hν₁ : 0 < η₁ * (n : ℝ) - d := sub_pos.mpr hnd
  have hν₁₂ : η₁ * (n : ℝ) - d < η₂ * (n : ℝ) - d := by nlinarith
  have hν₂ : 0 < η₂ * (n : ℝ) - d := hν₁.trans hν₁₂
  have hq : (studentTMeasure (η₂ * (n : ℝ) - d)).quantile (1 - α / 2) <
      (studentTMeasure (η₁ * (n : ℝ) - d)).quantile (1 - α / 2) :=
    quantile_studentTMeasure_strictAnti_df hν₁ hν₁₂ (mem_Ioo_one_sub_half_of_mem_Ioo hα)
  have hu : 1 - α / 2 ∈ Set.Ioo (2⁻¹ : ℝ) 1 := by
    simpa only [one_div] using mem_Ioo_one_sub_half_of_mem_Ioo hα
  have hq₂ : 0 < (studentTMeasure (η₂ * (n : ℝ) - d)).quantile (1 - α / 2) :=
    quantile_studentTMeasure_pos hν₂ hu
  have hG : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
  have hlev : 0 ≤ leverage X xNew := leverage_nonneg hG xNew
  have hratio : (rss X y / (η₂ * (n : ℝ) - d)) * (η₂ + leverage X xNew) ≤
      (rss X y / (η₁ * (n : ℝ) - d)) * (η₁ + leverage X xNew) := by
    have hdiff : 0 ≤ (η₂ - η₁) * ((d : ℝ) + (n : ℝ) * leverage X xNew) :=
      mul_nonneg (sub_pos.mpr hη).le (add_nonneg (Nat.cast_nonneg d) (mul_nonneg hn_pos.le hlev))
    have hfrac : (η₂ + leverage X xNew) / (η₂ * (n : ℝ) - d) ≤
        (η₁ + leverage X xNew) / (η₁ * (n : ℝ) - d) := by
      rw [div_le_div_iff₀ hν₂ hν₁]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hfrac hrss.le
    simpa only [mul_div_assoc', div_mul_eq_mul_div] using hmul
  have hs₂ : 0 < √((rss X y / (η₂ * (n : ℝ) - d)) * (η₂ + leverage X xNew)) :=
    Real.sqrt_pos.mpr (mul_pos (div_pos hrss hν₂) (by linarith))
  have hs : √((rss X y / (η₂ * (n : ℝ) - d)) * (η₂ + leverage X xNew)) ≤
      √((rss X y / (η₁ * (n : ℝ) - d)) * (η₁ + leverage X xNew)) :=
    Real.sqrt_le_sqrt hratio
  rw [predictiveHalfWidth_def, predictiveHalfWidth_def]
  exact (mul_lt_mul_of_pos_right hq hs₂).trans_le
    (mul_le_mul_of_nonneg_left hs (hq₂.trans hq).le)

end PredictiveLaw

/-! ### Well-Specified Gaussian DGP Coverage and Width Inflation (Section 5 & Figure 4) -/

section GaussianDGPCoverage

private lemma olsBetaHat_inner_eq {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (xNew : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin n)) :
    ⟪xNew, olsBetaHat X u⟫ = ⟪X.toEuclideanLin ((gramMatrix X)⁻¹.toEuclideanLin xNew), u⟫ := by
  have hsymm : (gramMatrix X)⁻¹ᵀ = (gramMatrix X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, gramMatrix_transpose]
  simp only [olsBetaHat_def, multipleOlsEstimate_def, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  change (∑ j : Fin d, ((gramMatrix X)⁻¹ *ᵥ (Xᵀ *ᵥ u.ofLp)) j * xNew.ofLp j) =
      ∑ i : Fin n, u.ofLp i * (X *ᵥ ((gramMatrix X)⁻¹ *ᵥ xNew.ofLp)) i
  have h1 : (∑ j : Fin d, ((gramMatrix X)⁻¹ *ᵥ (Xᵀ *ᵥ u.ofLp)) j * xNew.ofLp j) =
      xNew.ofLp ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ (Xᵀ *ᵥ u.ofLp)) := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have h2 : (∑ i : Fin n, u.ofLp i * (X *ᵥ ((gramMatrix X)⁻¹ *ᵥ xNew.ofLp)) i) =
      (X *ᵥ ((gramMatrix X)⁻¹ *ᵥ xNew.ofLp)) ⬝ᵥ u.ofLp := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [h1, h2]
  calc xNew.ofLp ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ (Xᵀ *ᵥ u.ofLp))
      = (xNew.ofLp ᵥ* (gramMatrix X)⁻¹) ⬝ᵥ (Xᵀ *ᵥ u.ofLp) :=
        Matrix.dotProduct_mulVec xNew.ofLp (gramMatrix X)⁻¹ (Xᵀ *ᵥ u.ofLp)
    _ = ((gramMatrix X)⁻¹ᵀ *ᵥ xNew.ofLp) ⬝ᵥ (Xᵀ *ᵥ u.ofLp) := by
        rw [← Matrix.mulVec_transpose (gramMatrix X)⁻¹ xNew.ofLp]
    _ = ((gramMatrix X)⁻¹ *ᵥ xNew.ofLp) ⬝ᵥ (Xᵀ *ᵥ u.ofLp) := by rw [hsymm]
    _ = (((gramMatrix X)⁻¹ *ᵥ xNew.ofLp) ᵥ* Xᵀ) ⬝ᵥ u.ofLp :=
        Matrix.dotProduct_mulVec ((gramMatrix X)⁻¹ *ᵥ xNew.ofLp) Xᵀ u.ofLp
    _ = (X *ᵥ ((gramMatrix X)⁻¹ *ᵥ xNew.ofLp)) ⬝ᵥ u.ofLp := by
        rw [Matrix.vecMul_transpose X ((gramMatrix X)⁻¹ *ᵥ xNew.ofLp)]

private lemma norm_sq_hat_weight_eq_leverage {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : Function.Injective X.mulVec) (xNew : EuclideanSpace ℝ (Fin d)) :
    ‖X.toEuclideanLin ((gramMatrix X)⁻¹.toEuclideanLin xNew)‖ ^ 2 = leverage X xNew := by
  let w : EuclideanSpace ℝ (Fin d) := (gramMatrix X)⁻¹.toEuclideanLin xNew
  let v : EuclideanSpace ℝ (Fin n) := X.toEuclideanLin w
  have hunit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  have hbeta : olsBetaHat X v = w := by
    ext j
    simp only [olsBetaHat_apply, v, Matrix.toLpLin_apply]
    exact congrFun (multipleOlsEstimate_mulVec hunit w.ofLp) j
  rw [← real_inner_self_eq_norm_sq, ← olsBetaHat_inner_eq xNew v, hbeta, leverage_apply]

private lemma map_inner_stdGaussian {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun u ↦ -⟪v, u⟫) =
      gaussianReal 0 (Real.toNNReal (‖v‖ ^ 2)) := by
  have _ : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun u ↦ -⟪v, u⟫)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hcf : charFun ((stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun u ↦ -⟪v, u⟫)) t =
      charFun (stdGaussian (EuclideanSpace ℝ (Fin n))) ((-t) • v) := by
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, real_inner_smul_right, real_inner_comm]
    push_cast
    ring
  have hnorm : ‖(-t) • v‖ ^ 2 = ‖v‖ ^ 2 * t ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hcf, charFun_stdGaussian, charFun_gaussianReal, Real.coe_toNNReal _ (sq_nonneg ‖v‖)]
  congr 1
  rw [← Complex.ofReal_pow, hnorm]
  push_cast
  ring

private lemma predictiveStandardNormal_eq {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : Function.Injective X.mulVec) {σ : ℝ} (hσ : 0 < σ)
    (β₀ xNew : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin n)) (unew : ℝ) :
    ((⟪xNew, β₀⟫ + σ * unew) -
        ⟪xNew, olsBetaHat X (X.toEuclideanLin β₀ + σ • u)⟫) / (σ * √(1 + leverage X xNew)) =
      (unew + (-⟪X.toEuclideanLin ((gramMatrix X)⁻¹.toEuclideanLin xNew), u⟫)) /
        √(1 + ‖X.toEuclideanLin ((gramMatrix X)⁻¹.toEuclideanLin xNew)‖ ^ 2) := by
  let v : EuclideanSpace ℝ (Fin n) := X.toEuclideanLin ((gramMatrix X)⁻¹.toEuclideanLin xNew)
  have hunit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  have hnorm : ‖v‖ ^ 2 = leverage X xNew := norm_sq_hat_weight_eq_leverage hX xNew
  have hbeta : olsBetaHat X (X.toEuclideanLin β₀ + σ • u) = β₀ + σ • olsBetaHat X u := by
    ext j
    simp only [olsBetaHat_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_add, WithLp.ofLp_smul]
    change multipleOlsEstimate X (X *ᵥ β₀.ofLp + σ • u.ofLp) j = _
    rw [multipleOlsEstimate_mulVec_add hunit β₀.ofLp (σ • u.ofLp), multipleOlsEstimate_smul]
    rfl
  rw [hbeta, inner_add_right, inner_smul_right, olsBetaHat_inner_eq, hnorm]
  rw [show ((⟪xNew, β₀⟫ + σ * unew) - (⟪xNew, β₀⟫ + σ * ⟪v, u⟫)) =
      σ * (unew + (-⟪v, u⟫)) by ring, mul_div_mul_left _ _ hσ.ne']

private lemma hasLaw_predictiveStandardNormal_gaussianDGP {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : Function.Injective X.mulVec) {σ : ℝ} (hσ : 0 < σ)
    (β₀ xNew : EuclideanSpace ℝ (Fin d)) {U : Ω → EuclideanSpace ℝ (Fin n)} {Unew : Ω → ℝ}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (hUnew : HasLaw Unew (gaussianReal 0 1) P) (hIndep : IndepFun U Unew P) :
    HasLaw (fun ω ↦ ((⟪xNew, β₀⟫ + σ * Unew ω) -
        ⟪xNew, olsBetaHat X (X.toEuclideanLin β₀ + σ • U ω)⟫) / (σ * √(1 + leverage X xNew)))
      (gaussianReal 0 1) P := by
  let _ : IsProbabilityMeasure P := hU.isProbabilityMeasure
  let v : EuclideanSpace ℝ (Fin n) := X.toEuclideanLin ((gramMatrix X)⁻¹.toEuclideanLin xNew)
  have hrew : (fun ω ↦ ((⟪xNew, β₀⟫ + σ * Unew ω) -
        ⟪xNew, olsBetaHat X (X.toEuclideanLin β₀ + σ • U ω)⟫) / (σ * √(1 + leverage X xNew))) =
      fun ω ↦ (Unew ω + (-⟪v, U ω⟫)) / √(1 + ‖v‖ ^ 2) :=
    funext fun ω ↦ predictiveStandardNormal_eq hX hσ β₀ xNew (U ω) (Unew ω)
  rw [hrew]
  let varV : NNReal := Real.toNNReal (‖v‖ ^ 2)
  have hneg : HasLaw (fun ω ↦ -⟪v, U ω⟫) (gaussianReal 0 varV) P :=
    (HasLaw.mk (by fun_prop) (map_inner_stdGaussian v)).fun_comp hU
  have hind : IndepFun Unew (fun ω ↦ -⟪v, U ω⟫) P :=
    hIndep.symm.comp measurable_id ((continuous_const.inner continuous_id).measurable.neg)
  have hsum_map : P.map (Unew + fun ω ↦ -⟪v, U ω⟫) =
      gaussianReal 0 (1 + varV) := by
    simpa only [zero_add] using gaussianReal_add_gaussianReal_of_indepFun hind hUnew hneg
  have hsum : HasLaw (fun ω ↦ Unew ω + (-⟪v, U ω⟫)) (gaussianReal 0 (1 + varV)) P :=
    ⟨hUnew.aemeasurable.add hneg.aemeasurable, hsum_map⟩
  have hscaled := ProbabilityTheory.gaussianReal_div_const hsum √(1 + ‖v‖ ^ 2)
  have heq_law : gaussianReal (0 / √(1 + ‖v‖ ^ 2))
      ((1 + varV) / NNReal.mk (√(1 + ‖v‖ ^ 2) ^ 2) (sq_nonneg _)) = gaussianReal 0 1 := by
    have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
    congr 1
    · exact zero_div _
    · apply NNReal.coe_injective
      change (((1 + varV : NNReal) : ℝ) / √(1 + ‖v‖ ^ 2) ^ 2) = 1
      have hcoe : ((1 + varV : NNReal) : ℝ) = 1 + ‖v‖ ^ 2 := by
        simp [varV, Real.coe_toNNReal _ (sq_nonneg ‖v‖)]
      rw [hcoe, Real.sq_sqrt hpos.le, div_self hpos.ne']
  rwa [heq_law] at hscaled

private lemma rss_div_sq_eq {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : Function.Injective X.mulVec) {σ : ℝ} (hσ : 0 < σ)
    (β₀ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin n)) :
    rss X (X.toEuclideanLin β₀ + σ • u) / σ ^ 2 =
      ‖(LinearMap.range X.toEuclideanLin)ᗮ.orthogonalProjectionOnto u‖ ^ 2 := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (LinearMap.range X.toEuclideanLin)ᗮ
  have hunit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  have hzero : K.starProjection (X.toEuclideanLin β₀) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self _ β₀)
  rw [rss_eq_norm_sq_starProjection_orthogonal hunit, map_add, hzero, zero_add, map_smul,
    norm_smul, Real.norm_of_nonneg hσ.le, mul_pow, Submodule.starProjection_apply,
    Submodule.norm_coe]
  field_simp [hσ.ne']

private lemma hasLaw_rss_div_sq_gaussianDGP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ} (hX : Function.Injective X.mulVec) (hdn : d < n)
    {σ : ℝ} (hσ : 0 < σ) (β₀ : EuclideanSpace ℝ (Fin d)) {U : Ω → EuclideanSpace ℝ (Fin n)}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ (Fin n))) P) :
    HasLaw (fun ω ↦ rss X (X.toEuclideanLin β₀ + σ • U ω) / σ ^ 2)
      (chiSquaredMeasure ((n : ℝ) - d)) P := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (LinearMap.range X.toEuclideanLin)ᗮ
  have hinj_lin : Function.Injective X.toEuclideanLin := by
    intro u v huv
    have hmul : X *ᵥ u.ofLp = X *ᵥ v.ofLp := by
      have h := congrArg WithLp.ofLp huv
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h
    ext j
    exact congrFun (hX hmul) j
  have hdim_range : Module.finrank ℝ (LinearMap.range X.toEuclideanLin) = d := by
    rw [LinearMap.finrank_range_of_inj hinj_lin, finrank_euclideanSpace_fin]
  have hdim_orth : Module.finrank ℝ K = n - d := by
    have hsum := (LinearMap.range X.toEuclideanLin).finrank_add_finrank_orthogonal
    change Module.finrank ℝ (LinearMap.range X.toEuclideanLin) + Module.finrank ℝ K =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) at hsum
    rw [hdim_range, finrank_euclideanSpace_fin] at hsum
    omega
  have hlaw_K := hU.norm_sq_orthogonalProjectionOnto_stdGaussian K
  rw [hdim_orth, Nat.cast_sub hdn.le] at hlaw_K
  have heq : (fun ω ↦ rss X (X.toEuclideanLin β₀ + σ • U ω) / σ ^ 2) =
      fun ω ↦ ‖K.orthogonalProjectionOnto (U ω)‖ ^ 2 :=
    funext fun ω ↦ rss_div_sq_eq hX hσ β₀ (U ω)
  rwa [heq]

private lemma indepFun_prod_swap_of_indepFun {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P)
    (hAB : IndepFun A B P) (hABC : IndepFun (fun ω ↦ (A ω, B ω)) C P) :
    IndepFun (fun ω ↦ (A ω, C ω)) B P := by
  have hAC : IndepFun A C P := hABC.comp measurable_fst measurable_id
  rw [indepFun_iff_map_prod_eq_prod_map_map (hA.prodMk hC) hB, hAC.map_prod_eq_prod_map_map hA hC]
  let ψ : (α × β) × γ → (α × γ) × β := fun q ↦ ((q.1.1, q.2), q.1.2)
  have hψ : Measurable ψ := (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have htriple : P.map (fun ω ↦ ((A ω, B ω), C ω)) =
      ((P.map A).prod (P.map B)).prod (P.map C) := by
    rw [hABC.map_prod_eq_prod_map_map (hA.prodMk hB) hC, hAB.map_prod_eq_prod_map_map hA hB]
  have hcomp : (fun ω ↦ ((A ω, C ω), B ω)) = ψ ∘ fun ω ↦ ((A ω, B ω), C ω) := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable ((hA.prodMk hB).prodMk hC),
    htriple]
  calc (((P.map A).prod (P.map B)).prod (P.map C)).map ψ
      = ((P.map A).prod ((P.map B).prod (P.map C))).map
          (fun q : α × β × γ ↦ ((q.1, q.2.2), q.2.1)) := by
        rw [← Measure.prodAssoc_prod, Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
    _ = ((P.map A).prod ((P.map C).prod (P.map B))).map
          (fun q : α × γ × β ↦ ((q.1, q.2.1), q.2.2)) := by
        conv_lhs =>
          rw [← Measure.prod_swap (μ := P.map C) (ν := P.map B), ← Measure.map_id (μ := P.map A),
            Measure.map_prod_map _ _ measurable_id measurable_swap,
            Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
    _ = ((P.map A).prod (P.map C)).prod (P.map B) := by
        have hback : ((P.map A).prod ((P.map C).prod (P.map B))).map
            (MeasurableEquiv.prodAssoc.symm) = ((P.map A).prod (P.map C)).prod (P.map B) := by
          rw [← Measure.prodAssoc_prod, Measure.map_map (by fun_prop) (by fun_prop)]
          simp
        exact hback

private lemma indepFun_predictiveStandardNormal_rss_gaussianDGP {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : Function.Injective X.mulVec) {σ : ℝ} (hσ : 0 < σ)
    (β₀ xNew : EuclideanSpace ℝ (Fin d)) {U : Ω → EuclideanSpace ℝ (Fin n)} {Unew : Ω → ℝ}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (hUnew : HasLaw Unew (gaussianReal 0 1) P) (hIndep : IndepFun U Unew P) :
    IndepFun
      (fun ω ↦ ((⟪xNew, β₀⟫ + σ * Unew ω) -
        ⟪xNew, olsBetaHat X (X.toEuclideanLin β₀ + σ • U ω)⟫) / (σ * √(1 + leverage X xNew)))
      (fun ω ↦ rss X (X.toEuclideanLin β₀ + σ • U ω) / σ ^ 2) P := by
  let _ : IsProbabilityMeasure P := hU.isProbabilityMeasure
  let V₀ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range X.toEuclideanLin
  let V₁ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := V₀ᗮ
  let projFun : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ if i = 0 then V₀ else V₁
  have hpair_orth : Pairwise fun i j : Fin 2 ↦ projFun i ⟂ projFun j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp [projFun, V₁, Submodule.isOrtho_orthogonal_right]
    · simp [projFun, V₁, Submodule.isOrtho_orthogonal_left]
    · exact (hij rfl).elim
  have hind_AB : IndepFun (fun ω ↦ (projFun 0).orthogonalProjectionOnto (U ω))
      (fun ω ↦ (projFun 1).orthogonalProjectionOnto (U ω)) P :=
    (hU.iIndepFun_orthogonalProjectionOnto_stdGaussian projFun hpair_orth).indepFun
      (by norm_num : (0 : Fin 2) ≠ 1)
  let A : Ω → V₀ := fun ω ↦ V₀.orthogonalProjectionOnto (U ω)
  let B : Ω → V₁ := fun ω ↦ V₁.orthogonalProjectionOnto (U ω)
  let C : Ω → ℝ := Unew
  have hind_AB' : IndepFun A B P := hind_AB
  have hind_AB_C : IndepFun (fun ω ↦ (A ω, B ω)) C P :=
    hIndep.comp (V₀.orthogonalProjectionOnto.continuous.measurable.prodMk
      V₁.orthogonalProjectionOnto.continuous.measurable) measurable_id
  have hind_AC_B : IndepFun (fun ω ↦ (A ω, C ω)) B P :=
    indepFun_prod_swap_of_indepFun
      (V₀.orthogonalProjectionOnto.continuous.measurable.comp_aemeasurable hU.aemeasurable)
      (V₁.orthogonalProjectionOnto.continuous.measurable.comp_aemeasurable hU.aemeasurable)
      hUnew.aemeasurable hind_AB' hind_AB_C
  let v : EuclideanSpace ℝ (Fin n) := X.toEuclideanLin ((gramMatrix X)⁻¹.toEuclideanLin xNew)
  have hv_mem : v ∈ V₀ := LinearMap.mem_range_self _ _
  have hv_inner : ∀ u : EuclideanSpace ℝ (Fin n),
      ⟪v, u⟫ = ⟪v, (V₀.orthogonalProjectionOnto u : EuclideanSpace ℝ (Fin n))⟫ := fun u ↦ by
    have horth : u - V₀.starProjection u ∈ V₀ᗮ := Submodule.sub_starProjection_mem_orthogonal u
    have h0 : ⟪v, u - V₀.starProjection u⟫ = 0 := (Submodule.mem_orthogonal V₀ _).mp horth v hv_mem
    rw [inner_sub_right, sub_eq_zero] at h0
    simpa only [Submodule.starProjection_apply] using h0
  let φ₁ : V₀ × ℝ → ℝ :=
    fun p ↦ (p.2 + (-⟪v, (p.1 : EuclideanSpace ℝ (Fin n))⟫)) / √(1 + ‖v‖ ^ 2)
  let φ₂ : V₁ → ℝ := fun b ↦ ‖(b : EuclideanSpace ℝ (Fin n))‖ ^ 2
  have hφ₁ : Measurable φ₁ :=
    ((measurable_snd.add (((continuous_const.inner
      V₀.subtypeL.continuous).measurable.comp measurable_fst).neg)).div_const _)
  have hφ₂ : Measurable φ₂ := (V₁.subtypeL.continuous.measurable.norm).pow_const 2
  have hZ : (fun ω ↦ ((⟪xNew, β₀⟫ + σ * Unew ω) -
        ⟪xNew, olsBetaHat X (X.toEuclideanLin β₀ + σ • U ω)⟫) / (σ * √(1 + leverage X xNew))) =
      φ₁ ∘ fun ω ↦ (A ω, C ω) := by
    funext ω
    rw [predictiveStandardNormal_eq hX hσ β₀ xNew (U ω) (Unew ω)]
    dsimp only [Function.comp_apply, φ₁, A, C]
    rw [← hv_inner]
  have hS : (fun ω ↦ rss X (X.toEuclideanLin β₀ + σ • U ω) / σ ^ 2) = φ₂ ∘ B := by
    funext ω
    rw [rss_div_sq_eq hX hσ β₀ (U ω)]
    dsimp only [Function.comp_apply, φ₂, B, V₁, V₀]
    rw [Submodule.norm_coe]
  rw [hZ, hS]
  exact hind_AC_B.comp hφ₁ hφ₂

/-- **Exact Student-$t$ predictive pivot under a well-specified Gaussian DGP**: under
`Y = X β₀ + σ U` and `Ynew = ⟪xNew, β₀⟫ + σ Unew` with independent `U ~ N(0, I_n)` and
`Unew ~ N(0, 1)`, `d < n`, `0 < σ`, and full column rank, the predictive pivot
`(Ynew - ⟪xNew, olsBetaHat X Y⟫) / √((rss X Y / (n - d)) * (1 + leverage X xNew))` has exact law
`studentTMeasure (n - d)`. -/
theorem hasLaw_predictivePivot_gaussianDGP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ} (hX : Function.Injective X.mulVec) (hdn : d < n)
    {σ : ℝ} (hσ : 0 < σ) (β₀ xNew : EuclideanSpace ℝ (Fin d))
    {U : Ω → EuclideanSpace ℝ (Fin n)} {Unew : Ω → ℝ}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (hUnew : HasLaw Unew (gaussianReal 0 1) P) (hIndep : IndepFun U Unew P) :
    let Y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ X.toEuclideanLin β₀ + σ • U ω
    let Ynew : Ω → ℝ := fun ω ↦ ⟪xNew, β₀⟫ + σ * Unew ω
    HasLaw (fun ω ↦ (Ynew ω - ⟪xNew, olsBetaHat X (Y ω)⟫) /
        √((rss X (Y ω) / ((n : ℝ) - d)) * (1 + leverage X xNew)))
      (studentTMeasure ((n : ℝ) - d)) P := by
  intro Y Ynew
  have hν : (0 : ℝ) < (n : ℝ) - d := by
    have : (d : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hdn
    linarith
  let Z : Ω → ℝ := fun ω ↦
    (Ynew ω - ⟪xNew, olsBetaHat X (Y ω)⟫) / (σ * √(1 + leverage X xNew))
  let S : Ω → ℝ := fun ω ↦ rss X (Y ω) / σ ^ 2
  have hZ : HasLaw Z (gaussianReal 0 1) P :=
    hasLaw_predictiveStandardNormal_gaussianDGP hX hσ β₀ xNew hU hUnew hIndep
  have hS : HasLaw S (chiSquaredMeasure ((n : ℝ) - d)) P :=
    hasLaw_rss_div_sq_gaussianDGP hX hdn hσ β₀ hU
  have hZS : IndepFun Z S P :=
    indepFun_predictiveStandardNormal_rss_gaussianDGP hX hσ β₀ xNew hU hUnew hIndep
  have hT := hasLaw_studentT_of_gaussian_chiSquared hν hZS hZ hS
  have heq : (fun ω ↦ Z ω / √(S ω / ((n : ℝ) - d))) =
      fun ω ↦ (Ynew ω - ⟪xNew, olsBetaHat X (Y ω)⟫) /
        √((rss X (Y ω) / ((n : ℝ) - d)) * (1 + leverage X xNew)) := by
    funext ω
    dsimp only [Z, S]
    have hden : (σ * √(1 + leverage X xNew)) * √((rss X (Y ω) / σ ^ 2) / ((n : ℝ) - d)) =
        √((rss X (Y ω) / ((n : ℝ) - d)) * (1 + leverage X xNew)) := by
      have h1 : σ * √((rss X (Y ω) / σ ^ 2) / ((n : ℝ) - d)) = √(rss X (Y ω) / ((n : ℝ) - d)) := by
        calc σ * √((rss X (Y ω) / σ ^ 2) / ((n : ℝ) - d))
            = √(σ ^ 2) * √((rss X (Y ω) / σ ^ 2) / ((n : ℝ) - d)) := by
              rw [Real.sqrt_sq hσ.le]
          _ = √(σ ^ 2 * ((rss X (Y ω) / σ ^ 2) / ((n : ℝ) - d))) := by
              rw [← Real.sqrt_mul (sq_nonneg σ)]
          _ = √(rss X (Y ω) / ((n : ℝ) - d)) := by
              congr 1
              field_simp [hσ.ne']
      calc (σ * √(1 + leverage X xNew)) * √((rss X (Y ω) / σ ^ 2) / ((n : ℝ) - d))
          = (σ * √((rss X (Y ω) / σ ^ 2) / ((n : ℝ) - d))) * √(1 + leverage X xNew) := by ring
        _ = √(rss X (Y ω) / ((n : ℝ) - d)) * √(1 + leverage X xNew) := by rw [h1]
        _ = √((rss X (Y ω) / ((n : ℝ) - d)) * (1 + leverage X xNew)) := by
            rw [← Real.sqrt_mul (div_nonneg (rss_nonneg X (Y ω)) hν.le)]
    rw [div_div, hden]
  rwa [heq] at hT

/-- **Almost-sure positivity of $\mathrm{RSS}(X, Y)$ under a well-specified Gaussian DGP** with
$d < n$, $\sigma > 0$, and full column rank. -/
theorem ae_pos_rss_gaussianDGP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : Function.Injective X.mulVec) (hdn : d < n)
    {σ : ℝ} (hσ : 0 < σ) (β₀ : EuclideanSpace ℝ (Fin d)) {U : Ω → EuclideanSpace ℝ (Fin n)}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ (Fin n))) P) :
    ∀ᵐ ω ∂P, 0 < rss X (X.toEuclideanLin β₀ + σ • U ω) := by
  have hν : (0 : ℝ) < (n : ℝ) - d := by
    have : (d : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hdn
    linarith
  have hS := hasLaw_rss_div_sq_gaussianDGP hX hdn hσ β₀ hU
  have hae_chi : ∀ᵐ x ∂(chiSquaredMeasure ((n : ℝ) - d)), 0 < x := ae_pos_chiSquaredMeasure hν
  have hae_div : ∀ᵐ ω ∂P, 0 < rss X (X.toEuclideanLin β₀ + σ • U ω) / σ ^ 2 :=
    ae_of_ae_map hS.aemeasurable (by simpa only [hS.map_eq] using hae_chi)
  filter_upwards [hae_div] with ω hω
  exact (div_pos_iff_of_pos_right (sq_pos_of_pos hσ)).mp hω

/-- **Exact `1 - α` predictive coverage at $\eta = 1$ under a well-specified Gaussian DGP**:
with untempered reference-prior learning rate $\eta = 1$, the equal-tailed Student-$t$ predictive
interval achieves exact frequentist coverage probability `1 - α`. -/
theorem predictiveCoverage_one_gaussianDGP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ} (hX : Function.Injective X.mulVec) (hdn : d < n)
    {σ α : ℝ} (hσ : 0 < σ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (β₀ xNew : EuclideanSpace ℝ (Fin d)) {U : Ω → EuclideanSpace ℝ (Fin n)} {Unew : Ω → ℝ}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (hUnew : HasLaw Unew (gaussianReal 0 1) P) (hIndep : IndepFun U Unew P) :
    let Y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ X.toEuclideanLin β₀ + σ • U ω
    let Ynew : Ω → ℝ := fun ω ↦ ⟪xNew, β₀⟫ + σ * Unew ω
    P.real {ω | |Ynew ω - ⟪xNew, olsBetaHat X (Y ω)⟫| ≤
        predictiveHalfWidth n d 1 α X (Y ω) xNew} =
      1 - α := by
  intro Y Ynew
  have hν : (0 : ℝ) < (n : ℝ) - d := by
    have : (d : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hdn
    linarith
  obtain ⟨hu, hu0, hu1⟩ := mem_Ioo_one_sub_half_bounds hα
  have hG : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
  have hlev : 0 ≤ leverage X xNew := leverage_nonneg hG xNew
  let q := (studentTMeasure ((n : ℝ) - d)).quantile (1 - α / 2)
  have hq : 0 < q := quantile_studentTMeasure_pos hν hu
  let pivot : Ω → ℝ := fun ω ↦ (Ynew ω - ⟪xNew, olsBetaHat X (Y ω)⟫) /
    √((rss X (Y ω) / ((n : ℝ) - d)) * (1 + leverage X xNew))
  have hpivot : HasLaw pivot (studentTMeasure ((n : ℝ) - d)) P :=
    hasLaw_predictivePivot_gaussianDGP hX hdn hσ β₀ xNew hU hUnew hIndep
  have hae_rss : ∀ᵐ ω ∂P, 0 < rss X (Y ω) := ae_pos_rss_gaussianDGP hX hdn hσ β₀ hU
  have hset_ae : {ω | |Ynew ω - ⟪xNew, olsBetaHat X (Y ω)⟫| ≤
        predictiveHalfWidth n d 1 α X (Y ω) xNew} =ᵐ[P]
      (pivot ⁻¹' Set.Icc (-q) q) := by
    filter_upwards [hae_rss] with ω hrss
    have hs : 0 < √((rss X (Y ω) / ((n : ℝ) - d)) * (1 + leverage X xNew)) :=
      Real.sqrt_pos.mpr (mul_pos (div_pos hrss hν) (by linarith))
    simp only [Set.mem_preimage, Set.mem_Icc, pivot, predictiveHalfWidth_def, one_mul]
    rw [← abs_le, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  rw [measureReal_congr hset_ae,
    ← map_measureReal_apply_of_aemeasurable hpivot.aemeasurable measurableSet_Icc,
    hpivot.map_eq, studentTMeasure_real_Icc_symm hν hq.le,
    Measure.cdf_quantile _ (continuous_cdf_studentTMeasure hν) hu0 hu1]
  ring

/-- Predictive interval half-width inflation factor
`predictiveHalfWidth n d η α / predictiveHalfWidth n d 1 α`, independent of the response `y`. -/
def widthRatio (n d : ℕ) (η α : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (xNew : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((studentTMeasure (η * (n : ℝ) - d)).quantile (1 - α / 2) /
      (studentTMeasure ((n : ℝ) - d)).quantile (1 - α / 2)) *
    √(((n : ℝ) - d) / (η * (n : ℝ) - d) * ((η + leverage X xNew) / (1 + leverage X xNew)))

/-- Unfolding equation for `widthRatio`. -/
lemma widthRatio_def (n d : ℕ) (η α : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (xNew : EuclideanSpace ℝ (Fin d)) :
    widthRatio n d η α X xNew =
      ((studentTMeasure (η * (n : ℝ) - d)).quantile (1 - α / 2) /
          (studentTMeasure ((n : ℝ) - d)).quantile (1 - α / 2)) *
        √(((n : ℝ) - d) / (η * (n : ℝ) - d) * ((η + leverage X xNew) / (1 + leverage X xNew))) :=
  rfl

private lemma pos_eta_of_lt_mul {n d : ℕ} {η : ℝ} (hnd : (d : ℝ) < η * (n : ℝ)) : 0 < η := by
  by_contra hle
  have hmul : η * (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (Nat.cast_nonneg n)
  linarith [Nat.cast_nonneg (α := ℝ) d]

/-- **Strict width inflation (`1 < widthRatio`)**: for tempered learning rates $\eta < 1$ above
the propriety edge $d / n < \eta$, with $d < n$, $\alpha \in (0, 1)$, and full column rank, the
predictive half-width ratio strictly exceeds $1$. -/
theorem one_lt_widthRatio {n d : ℕ} {η α : ℝ} {X : Matrix (Fin n) (Fin d) ℝ}
    (xNew : EuclideanSpace ℝ (Fin d)) (hnd : (d : ℝ) < η * (n : ℝ)) (hη1 : η < 1)
    (hdn : d < n) (hX : Function.Injective X.mulVec) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 < widthRatio n d η α X xNew := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le d) hdn)
  have hν_η : 0 < η * (n : ℝ) - d := sub_pos.mpr hnd
  have hν_1 : (0 : ℝ) < (n : ℝ) - d := by
    have : (d : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hdn
    linarith
  have hν_lt : η * (n : ℝ) - d < (n : ℝ) - d := by nlinarith
  have hu : 1 - α / 2 ∈ Set.Ioo (2⁻¹ : ℝ) 1 := by
    simpa only [one_div] using mem_Ioo_one_sub_half_of_mem_Ioo hα
  have hq₁ : 0 < (studentTMeasure ((n : ℝ) - d)).quantile (1 - α / 2) :=
    quantile_studentTMeasure_pos hν_1 hu
  have hq_lt : (studentTMeasure ((n : ℝ) - d)).quantile (1 - α / 2) <
      (studentTMeasure (η * (n : ℝ) - d)).quantile (1 - α / 2) :=
    quantile_studentTMeasure_strictAnti_df hν_η hν_lt (mem_Ioo_one_sub_half_of_mem_Ioo hα)
  have hq_ratio : 1 < (studentTMeasure (η * (n : ℝ) - d)).quantile (1 - α / 2) /
      (studentTMeasure ((n : ℝ) - d)).quantile (1 - α / 2) := (one_lt_div hq₁).mpr hq_lt
  have hG : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
  have hlev : 0 ≤ leverage X xNew := leverage_nonneg hG xNew
  have hrad_ge : 1 ≤ ((n : ℝ) - d) / (η * (n : ℝ) - d) *
      ((η + leverage X xNew) / (1 + leverage X xNew)) := by
    have hden_pos : 0 < (η * (n : ℝ) - d) * (1 + leverage X xNew) :=
      mul_pos hν_η (by linarith)
    have hdiff : 0 ≤ (1 - η) * ((d : ℝ) + (n : ℝ) * leverage X xNew) :=
      mul_nonneg (sub_pos.mpr hη1).le (add_nonneg (Nat.cast_nonneg d) (mul_nonneg hn_pos.le hlev))
    rw [div_mul_div_comm, one_le_div hden_pos]
    nlinarith
  have hsqrt_ge : 1 ≤ √(((n : ℝ) - d) / (η * (n : ℝ) - d) *
      ((η + leverage X xNew) / (1 + leverage X xNew))) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hrad_ge
  rw [widthRatio_def]
  exact one_lt_mul_of_lt_of_le hq_ratio hsqrt_ge

/-- Exact factorization of `predictiveHalfWidth n d η α` as
`widthRatio n d η α * predictiveHalfWidth n d 1 α`. -/
theorem predictiveHalfWidth_eq_widthRatio_mul {n d : ℕ} {η α : ℝ}
    {X : Matrix (Fin n) (Fin d) ℝ} (y : EuclideanSpace ℝ (Fin n))
    (xNew : EuclideanSpace ℝ (Fin d)) (hnd : (d : ℝ) < η * (n : ℝ)) (hdn : d < n)
    (hX : Function.Injective X.mulVec) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    predictiveHalfWidth n d η α X y xNew =
      widthRatio n d η α X xNew * predictiveHalfWidth n d 1 α X y xNew := by
  have hη_pos : 0 < η := pos_eta_of_lt_mul hnd
  have hν_η : 0 < η * (n : ℝ) - d := sub_pos.mpr hnd
  have hν_1 : (0 : ℝ) < (n : ℝ) - d := by
    have : (d : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hdn
    linarith
  have hu : 1 - α / 2 ∈ Set.Ioo (2⁻¹ : ℝ) 1 := by
    simpa only [one_div] using mem_Ioo_one_sub_half_of_mem_Ioo hα
  have hq₁ : 0 < (studentTMeasure ((n : ℝ) - d)).quantile (1 - α / 2) :=
    quantile_studentTMeasure_pos hν_1 hu
  have hG : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
  have hlev : 0 ≤ leverage X xNew := leverage_nonneg hG xNew
  have hrss : 0 ≤ rss X y := rss_nonneg X y
  have hfac1 : 0 ≤ ((n : ℝ) - d) / (η * (n : ℝ) - d) *
      ((η + leverage X xNew) / (1 + leverage X xNew)) := by positivity
  rw [predictiveHalfWidth_def, widthRatio_def, predictiveHalfWidth_def]
  simp_rw [one_mul]
  have hsqrt : √(((n : ℝ) - d) / (η * (n : ℝ) - d) *
        ((η + leverage X xNew) / (1 + leverage X xNew))) *
      √((rss X y / ((n : ℝ) - d)) * (1 + leverage X xNew)) =
      √((rss X y / (η * (n : ℝ) - d)) * (η + leverage X xNew)) := by
    rw [← Real.sqrt_mul hfac1]
    congr 1
    field_simp [hν_η.ne', hν_1.ne', (show (0 : ℝ) < 1 + leverage X xNew by linarith).ne']
  set q := (studentTMeasure ((n : ℝ) - d)).quantile (1 - α / 2)
  set qη := (studentTMeasure (η * (n : ℝ) - d)).quantile (1 - α / 2)
  calc qη * √((rss X y / (η * (n : ℝ) - d)) * (η + leverage X xNew))
      = qη * (√(((n : ℝ) - d) / (η * (n : ℝ) - d) *
            ((η + leverage X xNew) / (1 + leverage X xNew))) *
          √((rss X y / ((n : ℝ) - d)) * (1 + leverage X xNew))) := by
        rw [hsqrt]
    _ = (qη / q * √(((n : ℝ) - d) / (η * (n : ℝ) - d) *
            ((η + leverage X xNew) / (1 + leverage X xNew)))) *
          (q * √((rss X y / ((n : ℝ) - d)) * (1 + leverage X xNew))) := by
        field_simp [hq₁.ne']

/-- **Strict over-coverage for $\eta < 1$ under a well-specified Gaussian DGP** (Figure 4):
whenever $(d : \mathbb{R}) < \eta n$, $\eta < 1$, $d < n$, $\alpha \in (0, 1)$, and $X$ has full
column rank, the tempered `1 - α` predictive interval achieves strictly greater than `1 - α`
frequentist coverage. -/
theorem predictiveCoverage_gt_of_lt_one_gaussianDGP {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : Function.Injective X.mulVec) (hdn : d < n) {η σ α : ℝ}
    (hnd : (d : ℝ) < η * (n : ℝ)) (hη1 : η < 1) (hσ : 0 < σ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (β₀ xNew : EuclideanSpace ℝ (Fin d)) {U : Ω → EuclideanSpace ℝ (Fin n)} {Unew : Ω → ℝ}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (hUnew : HasLaw Unew (gaussianReal 0 1) P) (hIndep : IndepFun U Unew P) :
    let Y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ X.toEuclideanLin β₀ + σ • U ω
    let Ynew : Ω → ℝ := fun ω ↦ ⟪xNew, β₀⟫ + σ * Unew ω
    1 - α < P.real {ω | |Ynew ω - ⟪xNew, olsBetaHat X (Y ω)⟫| ≤
        predictiveHalfWidth n d η α X (Y ω) xNew} := by
  intro Y Ynew
  have hν : (0 : ℝ) < (n : ℝ) - d := by
    have : (d : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hdn
    linarith
  obtain ⟨hu, hu0, hu1⟩ := mem_Ioo_one_sub_half_bounds hα
  have hG : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
  have hlev : 0 ≤ leverage X xNew := leverage_nonneg hG xNew
  let q := (studentTMeasure ((n : ℝ) - d)).quantile (1 - α / 2)
  have hq : 0 < q := quantile_studentTMeasure_pos hν hu
  let w := widthRatio n d η α X xNew
  have hw : 1 < w := one_lt_widthRatio xNew hnd hη1 hdn hX hα
  have hqw : q < w * q := lt_mul_of_one_lt_left hq hw
  let pivot : Ω → ℝ := fun ω ↦ (Ynew ω - ⟪xNew, olsBetaHat X (Y ω)⟫) /
    √((rss X (Y ω) / ((n : ℝ) - d)) * (1 + leverage X xNew))
  have hpivot : HasLaw pivot (studentTMeasure ((n : ℝ) - d)) P :=
    hasLaw_predictivePivot_gaussianDGP hX hdn hσ β₀ xNew hU hUnew hIndep
  have hae_rss : ∀ᵐ ω ∂P, 0 < rss X (Y ω) := ae_pos_rss_gaussianDGP hX hdn hσ β₀ hU
  have hset_ae : {ω | |Ynew ω - ⟪xNew, olsBetaHat X (Y ω)⟫| ≤
        predictiveHalfWidth n d η α X (Y ω) xNew} =ᵐ[P]
      (pivot ⁻¹' Set.Icc (-(w * q)) (w * q)) := by
    filter_upwards [hae_rss] with ω hrss
    have hs : 0 < √((rss X (Y ω) / ((n : ℝ) - d)) * (1 + leverage X xNew)) :=
      Real.sqrt_pos.mpr (mul_pos (div_pos hrss hν) (by linarith))
    simp only [Set.mem_preimage, Set.mem_Icc, pivot]
    rw [predictiveHalfWidth_eq_widthRatio_mul (Y ω) xNew hnd hdn hX hα]
    simp only [predictiveHalfWidth_def, one_mul]
    rw [← abs_le, abs_div, abs_of_pos hs, div_le_iff₀ hs, mul_assoc]
  have hcov1 : 1 - α = 2 * cdf (studentTMeasure ((n : ℝ) - d)) q - 1 := by
    rw [Measure.cdf_quantile _ (continuous_cdf_studentTMeasure hν) hu0 hu1]
    ring
  have hcdf_lt : cdf (studentTMeasure ((n : ℝ) - d)) q <
      cdf (studentTMeasure ((n : ℝ) - d)) (w * q) :=
    strictMono_cdf_studentTMeasure hν hqw
  rw [measureReal_congr hset_ae,
    ← map_measureReal_apply_of_aemeasurable hpivot.aemeasurable measurableSet_Icc,
    hpivot.map_eq, studentTMeasure_real_Icc_symm hν (mul_pos (by linarith) hq).le]
  linarith

end GaussianDGPCoverage

end Papers.arxiv_2606_07169

end
