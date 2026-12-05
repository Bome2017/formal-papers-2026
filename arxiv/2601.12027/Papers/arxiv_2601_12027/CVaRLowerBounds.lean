module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Tobias J. Oechtering,
   Mikael Skoglund, "Generalizing the Fano inequality further", arXiv:2601.12027 (v1),
   https://arxiv.org/abs/2601.12027. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_12027.Defs

import Papers.arxiv_2601_12027.BoundedTransformFano

/-!
# Bayesian Conditional Value-at-Risk Lower Bounds via Generalized Interactive Fano

This module formalizes the hinge excess-loss lower bound and the resulting Bayesian Conditional
Value-at-Risk (`CVaR` / `ProbabilityTheory.rvExpectedShortfall`) lower bounds for bounded losses:
the hinge sublevel lower bound (`hingeExcessExpectation_lower`,
`hingeExcessExpectation_lower_kernel`), the general $f$-divergence variational `CVaR` lower bounds
(`cvarSublevelObj_le_rockafellarUryasevObj`, `cvar_lower_bt_sInf`, `cvar_lower_bt_isMinOn`, and
kernel-integral counterparts), and the explicit Kullback–Leibler + mixture mutual-information `CVaR`
lower bounds (`cvar_lower_kl_mixture_Icc`, `cvar_lower_kl_mixture`, `cvar_lower_kl_mixture_sInf`).

## Main declarations

* `Papers.arxiv_2601_12027.hingeExcessExpectation_eq_mul_transformExpectation`,
  `Papers.arxiv_2601_12027.hingeExcessExpectation_lower`,
  `Papers.arxiv_2601_12027.hingeExcessExpectation_lower_kernel`: lower bounds on
  `𝔼_{μ ⊗ₘ κ}[(L - t)_+]` for `t ≥ 0` and losses `L` taking values in `[0, Lmax]`.
* `Papers.arxiv_2601_12027.cvarSublevelObj_le_rockafellarUryasevObj`,
  `Papers.arxiv_2601_12027.cvarSublevelObj_le_rockafellarUryasevObj_kernel`,
  `Papers.arxiv_2601_12027.cvar_lower_bt_sInf`,
  `Papers.arxiv_2601_12027.cvar_lower_bt_sInf_kernel`,
  `Papers.arxiv_2601_12027.cvar_lower_bt_sInf_Ici`,
  `Papers.arxiv_2601_12027.cvar_lower_bt_sInf_Ici_kernel`,
  `Papers.arxiv_2601_12027.cvar_lower_bt_isMinOn`,
  `Papers.arxiv_2601_12027.cvar_lower_bt_isMinOn_kernel`: general $f$-divergence variational
  `CVaR` lower bounds (both unconditional infimum formulations over `[0, Lmax]` / `[0, ∞)` and
  attained minimum formulations when `hingeBenchmarkProb μ Q L hLmax hL_mem le_rfl < 1` or
  `B = ⊤`).
* `Papers.arxiv_2601_12027.cvar_lower_kl_mixture_Icc`,
  `Papers.arxiv_2601_12027.cvar_lower_kl_mixture`,
  `Papers.arxiv_2601_12027.cvar_lower_kl_mixture_sInf`,
  `Papers.arxiv_2601_12027.cvar_lower_kl_mixture_kernel`: explicit Kullback–Leibler + mixture
  benchmark `CVaR` lower bounds in terms of `channelMutualInfo μ κ` and its fiberwise kernel
  integral `∫⁻ m, klDiv (κ m) (κ ∘ₘ μ) ∂μ`.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2601.12027v1`, Section 6,
  , , ).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2601_12027/Errata.lean` regarding the
`t ≥ 0` domain condition in  /  and infimum vs.
attained minimum at `b 0 = 1` under the strict absolute-continuity `InformationTheory.fDiv`
convention in  (`bare_jrnl.tex` line 623 leaves `0 * f(p/0)`
unspecified).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2601_12027

section HingeLowerBound

/-- Excess-loss expectation `𝔼_{μ ⊗ₘ κ}[max (L p - t) 0]` equals
`Lmax * transformExpectation μ κ L (hingeTransform Lmax t)` whenever `Lmax ≠ 0`. -/
theorem hingeExcessExpectation_eq_mul_transformExpectation {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    (μ : Measure ℳ) (κ : Kernel ℳ 𝒳) (L : ℳ × 𝒳 → ℝ) {Lmax : ℝ} (hLmax : Lmax ≠ 0)
    (t : ℝ) :
    hingeExcessExpectation (μ ⊗ₘ κ) L t =
      Lmax * transformExpectation μ κ L (hingeTransform Lmax t) := by
  rw [transformExpectation_hingeTransform, mul_div_cancel₀ _ hLmax]

/-- **Hinge excess-loss lower bound**: for `0 < Lmax`, measurable loss `L` taking values in
`[0, Lmax]`, and `0 ≤ t`,
`Lmax * binaryFDivSublevelInf f (fDiv f (μ ⊗ₘ κ) (μ.prod Q)) (hingeBenchmarkProb ...) ≤
hingeExcessExpectation (μ ⊗ₘ κ) L t`. -/
theorem hingeExcessExpectation_lower {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {t : ℝ} (ht : 0 ≤ t) :
    Lmax * binaryFDivSublevelInf f (fDiv f (μ ⊗ₘ κ) (μ.prod Q))
        (hingeBenchmarkProb μ Q L hLmax hL_mem ht) ≤
      hingeExcessExpectation (μ ⊗ₘ κ) L t := by
  let φ : ℝ → ℝ := fun r ↦ hingeTransform Lmax t (max 0 (min r Lmax))
  have hφm : Measurable φ :=
    (measurable_hingeTransform Lmax t).comp
      (measurable_const.max (measurable_id.min measurable_const))
  have hφb : ∀ r, φ r ∈ Set.Icc (0 : ℝ) 1 := fun r ↦
    hingeTransform_mem_Icc hLmax ht ⟨le_max_left 0 _, max_le hLmax.le (min_le_right r Lmax)⟩
  have hφ_eq : ∀ p, φ (L p) = hingeTransform Lmax t (L p) := fun p ↦ by
    dsimp [φ]
    rw [min_eq_left (hL_mem p).2, max_eq_right (hL_mem p).1]
  have ht_eq : (transformProb μ κ L φ hφb : ℝ) =
      hingeExcessExpectation (μ ⊗ₘ κ) L t / Lmax := by
    rw [coe_transformProb, transformExpectation_def]
    simp_rw [hφ_eq]
    rw [← transformExpectation_def, transformExpectation_hingeTransform]
  have hb_eq : benchmarkTransformProb μ Q L φ hφb =
      hingeBenchmarkProb μ Q L hLmax hL_mem ht := by
    ext
    rw [coe_benchmarkTransformProb, benchmarkTransformExpectation_def]
    simp_rw [hφ_eq]
    rw [← benchmarkTransformExpectation_def, benchmarkTransformExpectation_hingeTransform,
      coe_hingeBenchmarkProb]
  have hgen := (generalized_interactive_fano hf hf1 μ κ Q L hL φ hφm hφb).1
  rw [ht_eq, hb_eq] at hgen
  have hmul := mul_le_mul_of_nonneg_left hgen hLmax.le
  rwa [mul_div_cancel₀ _ hLmax.ne'] at hmul

/-- **Hinge excess-loss lower bound (kernel-integral form)**: under
`CountableOrCountablyGenerated ℳ 𝒳`, for `0 < Lmax`, `L` taking values in `[0, Lmax]`, and `0 ≤ t`,
`Lmax * binaryFDivSublevelInf f (∫⁻ m, fDiv f (κ m) Q ∂μ) (hingeBenchmarkProb ...) ≤
hingeExcessExpectation (μ ⊗ₘ κ) L t`. -/
theorem hingeExcessExpectation_lower_kernel {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    [MeasurableSpace.CountableOrCountablyGenerated ℳ 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {t : ℝ} (ht : 0 ≤ t) :
    Lmax * binaryFDivSublevelInf f (∫⁻ m, fDiv f (κ m) Q ∂μ)
        (hingeBenchmarkProb μ Q L hLmax hL_mem ht) ≤
      hingeExcessExpectation (μ ⊗ₘ κ) L t := by
  rw [← fDiv_compProd_prod_const hf hf1 μ κ Q]
  exact hingeExcessExpectation_lower hf hf1 μ κ Q L hL hLmax hL_mem ht

end HingeLowerBound

section GeneralCVaRLowerBounds

private lemma integrable_bounded_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : Ω → ℝ} (hL : Measurable L)
    {Lmax : ℝ} (hL_mem : ∀ ω, L ω ∈ Set.Icc (0 : ℝ) Lmax) :
    Integrable L P := by
  refine Integrable.of_bound hL.aestronglyMeasurable Lmax (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (hL_mem ω).1]
  exact (hL_mem ω).2

private lemma integrable_hingeExcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : Ω → ℝ} (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 ≤ Lmax) (hL_mem : ∀ ω, L ω ∈ Set.Icc (0 : ℝ) Lmax) (t : ℝ) :
    Integrable (fun ω ↦ max (L ω - t) 0) P := by
  refine Integrable.of_bound
    ((hL.sub measurable_const).max measurable_const).aestronglyMeasurable
    (Lmax + |t|) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  refine max_le ?_ (add_nonneg hLmax (abs_nonneg t))
  have h1 : L ω ≤ Lmax := (hL_mem ω).2
  have h2 : -t ≤ |t| := neg_le_abs t
  linarith

private lemma continuous_hingeExcessExpectation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : Ω → ℝ} (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 ≤ Lmax) (hL_mem : ∀ ω, L ω ∈ Set.Icc (0 : ℝ) Lmax) :
    Continuous (fun t ↦ ∫ ω, max (L ω - t) 0 ∂P) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  refine ⟨ε, hε, fun t' ht' ↦ ?_⟩
  rw [Real.dist_eq] at ht' ⊢
  have h1 := integrable_hingeExcess P hL hLmax hL_mem t'
  have h2 := integrable_hingeExcess P hL hLmax hL_mem t
  have hpt : ∀ ω, |max (L ω - t') 0 - max (L ω - t) 0| ≤ |t' - t| := fun ω ↦ by
    refine (abs_max_sub_max_le_abs (L ω - t') (L ω - t) 0).trans_eq ?_
    rw [show (L ω - t') - (L ω - t) = -(t' - t) by ring, abs_neg]
  calc |(∫ ω, max (L ω - t') 0 ∂P) - ∫ ω, max (L ω - t) 0 ∂P|
      = |∫ ω, (max (L ω - t') 0 - max (L ω - t) 0) ∂P| := by
        rw [← integral_sub h1 h2]
    _ ≤ ∫ ω, |max (L ω - t') 0 - max (L ω - t) 0| ∂P :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ : Ω, |t' - t| ∂P :=
        integral_mono (h1.sub h2).abs (integrable_const _) hpt
    _ = |t' - t| := by simp
    _ < ε := ht'

private lemma hingeExcessExpectation_eq_zero_of_le {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳] (P : Measure (ℳ × 𝒳))
    {L : ℳ × 𝒳 → ℝ} {Lmax : ℝ} (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {t : ℝ} (ht : Lmax ≤ t) :
    hingeExcessExpectation P L t = 0 := by
  rw [hingeExcessExpectation_def]
  have hzero : (fun p ↦ max (L p - t) 0) = fun _ ↦ (0 : ℝ) := by
    ext p
    exact max_eq_right (sub_nonpos.mpr ((hL_mem p).2.trans ht))
  rw [hzero, integral_zero]

private lemma binaryFDivSublevelInf_zero {f : ℝ → ℝ} (hf1 : f 1 = 0) (B : ℝ≥0∞) :
    binaryFDivSublevelInf f B 0 = 0 :=
  le_antisymm (binaryFDivSublevelInf_le_self hf1 B 0)
    (binaryFDivSublevelInf_mem_Icc f B 0).1

private lemma binaryFDivSublevelInf_top (f : ℝ → ℝ) (q : unitInterval) :
    binaryFDivSublevelInf f ⊤ q = 0 :=
  le_antisymm (binaryFDivSublevelInf_le_of_le f ⊤ (p := 0) le_top)
    (binaryFDivSublevelInf_mem_Icc f ⊤ q).1

private lemma lowerSemicontinuousOn_binaryFDivSublevelInf {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (B : ℝ≥0∞) :
    LowerSemicontinuousOn (fun q : unitInterval ↦ binaryFDivSublevelInf f B q)
      {q : unitInterval | (q : ℝ) < 1} := by
  intro q₀ hq₀ y hy
  by_cases hy0 : y < 0
  · exact Eventually.of_forall fun q ↦ hy0.trans_le (binaryFDivSublevelInf_mem_Icc f B q).1
  · have hy_nn : 0 ≤ y := le_of_not_gt hy0
    have hq₀_lt_one : (q₀ : ℝ) < 1 := hq₀
    have hq₀_ne : q₀ ≠ 0 := by
      rintro rfl
      have h0 := binaryFDivSublevelInf_le_self hf1 B 0
      change binaryFDivSublevelInf f B 0 ≤ (0 : ℝ) at h0
      linarith
    have hq₀_pos : 0 < (q₀ : ℝ) := lt_of_le_of_ne q₀.2.1 (Subtype.coe_ne_coe.mpr hq₀_ne).symm
    have hy_lt_q₀ : y < (q₀ : ℝ) := hy.trans_le (binaryFDivSublevelInf_le_self hf1 B q₀)
    have hy_lt_one : y < 1 := hy_lt_q₀.trans hq₀_lt_one
    let p₀ : unitInterval := ⟨y, hy_nn, hy_lt_one.le⟩
    have hp₀_lt_q₀ : (p₀ : ℝ) < (q₀ : ℝ) := hy_lt_q₀
    have hB_lt : B < binaryFDiv f p₀ q₀ :=
      lt_of_not_ge fun hle ↦ hy.not_ge (binaryFDivSublevelInf_le_of_le f B hle)
    have hc_int : ContinuousOn (fDivIntegrand f) (Set.Ici 0) := by
      rw [show fDivIntegrand f = fDivShifted f (fDivSubgrad f) from funext (fDivIntegrand_def f)]
      exact continuousOn_fDivShifted hf hf1 (fun _ ht ↦ fDivSubgrad_spec hf hf1 ht)
    let U : Set unitInterval := {q : unitInterval | 0 < (q : ℝ) ∧ (q : ℝ) < 1}
    have hU_nhds : U ∈ 𝓝 q₀ :=
      (isOpen_Ioo.preimage continuous_subtype_val).mem_nhds ⟨hq₀_pos, hq₀_lt_one⟩
    have hg₁ : ContinuousAt (fun q : unitInterval ↦ ENNReal.ofReal (q : ℝ)) q₀ :=
      (ENNReal.continuous_ofReal.comp continuous_subtype_val).continuousAt
    have hg₃ : ContinuousAt (fun q : unitInterval ↦ ENNReal.ofReal (1 - (q : ℝ))) q₀ :=
      (ENNReal.continuous_ofReal.comp
        (continuous_const.sub continuous_subtype_val)).continuousAt
    have hg₂ : ContinuousAt
        (fun q : unitInterval ↦ fDivIntegrand f ((p₀ : ℝ) / (q : ℝ))) q₀ :=
      (hc_int ((p₀ : ℝ) / (q₀ : ℝ)) (div_nonneg p₀.2.1 q₀.2.1)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuousAt_const.div continuous_subtype_val.continuousAt hq₀_pos.ne')
          (Eventually.of_forall fun q ↦ div_nonneg p₀.2.1 q.2.1))
    have h1q₀_pos : 0 < 1 - (q₀ : ℝ) := sub_pos.mpr hq₀_lt_one
    have hg₄ : ContinuousAt
        (fun q : unitInterval ↦ fDivIntegrand f ((1 - (p₀ : ℝ)) / (1 - (q : ℝ)))) q₀ :=
      (hc_int ((1 - (p₀ : ℝ)) / (1 - (q₀ : ℝ)))
        (div_nonneg (sub_nonneg.mpr p₀.2.2) (sub_nonneg.mpr q₀.2.2))).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuousAt_const.sub continuousAt_const).div
            (continuousAt_const.sub continuous_subtype_val.continuousAt) h1q₀_pos.ne')
          (Eventually.of_forall fun q ↦
            div_nonneg (sub_nonneg.mpr p₀.2.2) (sub_nonneg.mpr q.2.2)))
    have hmul₁ := ENNReal.Tendsto.mul hg₁.tendsto
      (Or.inl (ENNReal.ofReal_pos.mpr hq₀_pos).ne') hg₂.tendsto (Or.inr ENNReal.ofReal_ne_top)
    have hmul₂ := ENNReal.Tendsto.mul hg₃.tendsto
      (Or.inl (ENNReal.ofReal_pos.mpr h1q₀_pos).ne') hg₄.tendsto (Or.inr ENNReal.ofReal_ne_top)
    have hsum := hmul₁.add hmul₂
    have heq_on : (fun q : unitInterval ↦ binaryFDiv f p₀ q) =ᶠ[𝓝 q₀]
        fun q : unitInterval ↦
          ENNReal.ofReal (q : ℝ) * fDivIntegrand f ((p₀ : ℝ) / (q : ℝ)) +
            ENNReal.ofReal (1 - (q : ℝ)) *
              fDivIntegrand f ((1 - (p₀ : ℝ)) / (1 - (q : ℝ))) := by
      filter_upwards [hU_nhds] with q hq
      rw [binaryFDiv_of_pos_of_lt_one f p₀ hq.1 hq.2]
      have hq_nn : (unitInterval.toNNReal q : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) := by
        rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
      have hq_symm : (unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0∞) =
          ENNReal.ofReal (1 - (q : ℝ)) := by
        rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
      rw [hq_nn, hq_symm]
    have hcont : ContinuousAt (fun q : unitInterval ↦ binaryFDiv f p₀ q) q₀ := by
      have hval := heq_on.eq_of_nhds
      rw [ContinuousAt, hval]
      exact hsum.congr' heq_on.symm
    have hev_lt : ∀ᶠ q in 𝓝 q₀, B < binaryFDiv f p₀ q :=
      hcont.tendsto (Ioi_mem_nhds hB_lt)
    have hev_pq : ∀ᶠ q : unitInterval in 𝓝 q₀, (p₀ : ℝ) < (q : ℝ) :=
      (continuous_subtype_val.continuousAt (x := q₀)).tendsto (Ioi_mem_nhds hp₀_lt_q₀)
    refine ((hev_lt.and hev_pq).filter_mono nhdsWithin_le_nhds).mono fun q ⟨hBq, hpq⟩ ↦ ?_
    by_contra hnot
    have hle_y : binaryFDivSublevelInf f B q ≤ y := le_of_not_gt hnot
    let pInf : unitInterval :=
      ⟨binaryFDivSublevelInf f B q, binaryFDivSublevelInf_mem_Icc f B q⟩
    have hpInf_p₀ : pInf ≤ p₀ := hle_y
    have hp₀_q : p₀ ≤ q := hpq.le
    have hdiv_le : binaryFDiv f p₀ q ≤ B :=
      (binaryFDiv_le_of_le_of_le' hf hf1 hpInf_p₀ hp₀_q).trans
        (binaryFDiv_binaryFDivSublevelInf_le hf hf1 B q)
    exact hBq.not_ge hdiv_le

/-- **Pointwise `CVaR` variational inequality**: for `0 < Lmax`, measurable loss `L` taking
values in `[0, Lmax]`, `α ∈ (0, 1)`, and any `t ≥ 0`,
`cvarSublevelObj f (fDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α (hingeBenchmarkProbFun μ Q L hLmax hL_mem) t`
is at most `t + (1 - α)⁻¹ * hingeExcessExpectation (μ ⊗ₘ κ) L t`. -/
theorem cvarSublevelObj_le_rockafellarUryasevObj {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    cvarSublevelObj f (fDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α
        (hingeBenchmarkProbFun μ Q L hLmax hL_mem) t ≤
      t + (1 - α)⁻¹ * hingeExcessExpectation (μ ⊗ₘ κ) L t := by
  have hlow := hingeExcessExpectation_lower hf hf1 μ κ Q L hL hLmax hL_mem ht
  have h1α : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hα.2).le
  have hmul := mul_le_mul_of_nonneg_left hlow h1α
  have hassoc : (1 - α)⁻¹ * (Lmax *
      binaryFDivSublevelInf f (fDiv f (μ ⊗ₘ κ) (μ.prod Q))
        (hingeBenchmarkProb μ Q L hLmax hL_mem ht)) =
      (Lmax / (1 - α)) *
        binaryFDivSublevelInf f (fDiv f (μ ⊗ₘ κ) (μ.prod Q))
          (hingeBenchmarkProb μ Q L hLmax hL_mem ht) := by
    ring
  rw [hassoc] at hmul
  rw [cvarSublevelObj_apply, hingeBenchmarkProbFun_of_nonneg μ Q L hLmax hL_mem ht]
  linarith

/-- **Pointwise `CVaR` variational inequality (kernel-integral form)**: under
`CountableOrCountablyGenerated ℳ 𝒳`, for `0 < Lmax`, `L` taking values in `[0, Lmax]`,
`α ∈ (0, 1)`, and `t ≥ 0`,
`cvarSublevelObj f (∫⁻ m, fDiv f (κ m) Q ∂μ) Lmax α (hingeBenchmarkProbFun μ Q L hLmax hL_mem) t ≤
t + (1 - α)⁻¹ * hingeExcessExpectation (μ ⊗ₘ κ) L t`. -/
theorem cvarSublevelObj_le_rockafellarUryasevObj_kernel {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    [MeasurableSpace.CountableOrCountablyGenerated ℳ 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    cvarSublevelObj f (∫⁻ m, fDiv f (κ m) Q ∂μ) Lmax α
        (hingeBenchmarkProbFun μ Q L hLmax hL_mem) t ≤
      t + (1 - α)⁻¹ * hingeExcessExpectation (μ ⊗ₘ κ) L t := by
  rw [← fDiv_compProd_prod_const hf hf1 μ κ Q]
  exact cvarSublevelObj_le_rockafellarUryasevObj hf hf1 μ κ Q L hL hLmax hL_mem hα ht

private lemma cvarSublevelObj_nonneg {f : ℝ → ℝ} {B : ℝ≥0∞} {Lmax α : ℝ}
    (hLmax : 0 < Lmax) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (b : ℝ → unitInterval)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ cvarSublevelObj f B Lmax α b t := by
  rw [cvarSublevelObj_apply]
  exact add_nonneg ht (mul_nonneg (div_nonneg hLmax.le (sub_pos.mpr hα.2).le)
    (binaryFDivSublevelInf_mem_Icc f B (b t)).1)

/-- **Bayesian `CVaR` lower bound via generalized interactive Fano (compact interval infimum)**:
for `0 < Lmax`, measurable loss `L` taking values in `[0, Lmax]`, and `α ∈ (0, 1)`,
`sInf (cvarSublevelObj f (fDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α (hingeBenchmarkProbFun ...) ''
Set.Icc 0 Lmax) ≤ rvExpectedShortfall (μ ⊗ₘ κ) α L`. -/
theorem cvar_lower_bt_sInf {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    sInf (cvarSublevelObj f (fDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α
        (hingeBenchmarkProbFun μ Q L hLmax hL_mem) '' Set.Icc 0 Lmax) ≤
      rvExpectedShortfall (μ ⊗ₘ κ) α L := by
  let b := hingeBenchmarkProbFun μ Q L hLmax hL_mem
  rw [rvExpectedShortfall_eq_sInf_Icc hL hL_mem hα]
  refine le_csInf ⟨_, 0, ⟨le_rfl, hLmax.le⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  have hbdd : BddBelow
      (cvarSublevelObj f (fDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α b '' Set.Icc 0 Lmax) :=
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact cvarSublevelObj_nonneg hLmax hα b hs.1⟩
  dsimp only
  rw [← hingeExcessExpectation_apply (μ ⊗ₘ κ) L t]
  exact (csInf_le hbdd ⟨t, ht, rfl⟩).trans
    (cvarSublevelObj_le_rockafellarUryasevObj hf hf1 μ κ Q L hL hLmax hL_mem hα ht.1)

/-- **Bayesian `CVaR` lower bound via generalized interactive Fano (compact interval infimum,
kernel-integral form)**: under `CountableOrCountablyGenerated ℳ 𝒳`,
`sInf (cvarSublevelObj f (∫⁻ m, fDiv f (κ m) Q ∂μ) Lmax α (hingeBenchmarkProbFun ...) ''
Set.Icc 0 Lmax) ≤ rvExpectedShortfall (μ ⊗ₘ κ) α L`. -/
theorem cvar_lower_bt_sInf_kernel {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    [MeasurableSpace.CountableOrCountablyGenerated ℳ 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    sInf (cvarSublevelObj f (∫⁻ m, fDiv f (κ m) Q ∂μ) Lmax α
        (hingeBenchmarkProbFun μ Q L hLmax hL_mem) '' Set.Icc 0 Lmax) ≤
      rvExpectedShortfall (μ ⊗ₘ κ) α L := by
  rw [← fDiv_compProd_prod_const hf hf1 μ κ Q]
  exact cvar_lower_bt_sInf hf hf1 μ κ Q L hL hLmax hL_mem hα

/-- **Bayesian `CVaR` lower bound via generalized interactive Fano (`[0, ∞)` infimum)**:
for `0 < Lmax`, measurable loss `L` taking values in `[0, Lmax]`, and `α ∈ (0, 1)`,
`sInf (cvarSublevelObj f (fDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α (hingeBenchmarkProbFun ...) ''
Set.Ici 0) ≤ rvExpectedShortfall (μ ⊗ₘ κ) α L`. -/
theorem cvar_lower_bt_sInf_Ici {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    sInf (cvarSublevelObj f (fDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α
        (hingeBenchmarkProbFun μ Q L hLmax hL_mem) '' Set.Ici 0) ≤
      rvExpectedShortfall (μ ⊗ₘ κ) α L := by
  let b := hingeBenchmarkProbFun μ Q L hLmax hL_mem
  have hle : sInf (cvarSublevelObj f (fDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α b '' Set.Ici 0) ≤
      sInf (cvarSublevelObj f (fDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α b '' Set.Icc 0 Lmax) :=
    csInf_le_csInf
      ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact cvarSublevelObj_nonneg hLmax hα b ht⟩
      ⟨_, ⟨0, ⟨le_rfl, hLmax.le⟩, rfl⟩⟩
      (Set.image_mono Set.Icc_subset_Ici_self)
  exact hle.trans (cvar_lower_bt_sInf hf hf1 μ κ Q L hL hLmax hL_mem hα)

/-- **Bayesian `CVaR` lower bound via generalized interactive Fano (`[0, ∞)` infimum,
kernel-integral form)**: under `CountableOrCountablyGenerated ℳ 𝒳`,
`sInf (cvarSublevelObj f (∫⁻ m, fDiv f (κ m) Q ∂μ) Lmax α (hingeBenchmarkProbFun ...) ''
Set.Ici 0) ≤ rvExpectedShortfall (μ ⊗ₘ κ) α L`. -/
theorem cvar_lower_bt_sInf_Ici_kernel {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    [MeasurableSpace.CountableOrCountablyGenerated ℳ 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    sInf (cvarSublevelObj f (∫⁻ m, fDiv f (κ m) Q ∂μ) Lmax α
        (hingeBenchmarkProbFun μ Q L hLmax hL_mem) '' Set.Ici 0) ≤
      rvExpectedShortfall (μ ⊗ₘ κ) α L := by
  rw [← fDiv_compProd_prod_const hf hf1 μ κ Q]
  exact cvar_lower_bt_sInf_Ici hf hf1 μ κ Q L hL hLmax hL_mem hα

/-- **Bayesian `CVaR` lower bound via generalized interactive Fano (attained minimum)**: when
`(hingeBenchmarkProb μ Q L hLmax hL_mem le_rfl : ℝ) < 1` or `fDiv f (μ ⊗ₘ κ) (μ.prod Q) = ⊤`,
`cvarSublevelObj f (fDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α (hingeBenchmarkProbFun ...)` attains its
minimum over `[0, Lmax]` and `[0, ∞)` at some `tMin ∈ [0, Lmax]`, and that minimum value is at
most `rvExpectedShortfall (μ ⊗ₘ κ) α L`. -/
theorem cvar_lower_bt_isMinOn {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hreg : (hingeBenchmarkProb μ Q L hLmax hL_mem le_rfl : ℝ) < 1 ∨
      fDiv f (μ ⊗ₘ κ) (μ.prod Q) = ⊤) :
    ∃ tMin ∈ Set.Icc 0 Lmax,
      IsMinOn (cvarSublevelObj f (fDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α
        (hingeBenchmarkProbFun μ Q L hLmax hL_mem)) (Set.Icc 0 Lmax) tMin ∧
      IsMinOn (cvarSublevelObj f (fDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α
        (hingeBenchmarkProbFun μ Q L hLmax hL_mem)) (Set.Ici 0) tMin ∧
      cvarSublevelObj f (fDiv f (μ ⊗ₘ κ) (μ.prod Q)) Lmax α
        (hingeBenchmarkProbFun μ Q L hLmax hL_mem) tMin ≤
        rvExpectedShortfall (μ ⊗ₘ κ) α L := by
  let b : ℝ → unitInterval := hingeBenchmarkProbFun μ Q L hLmax hL_mem
  set B : ℝ≥0∞ := fDiv f (μ ⊗ₘ κ) (μ.prod Q)
  set g : ℝ → ℝ := cvarSublevelObj f B Lmax α b
  have hb_cont_Ici : ContinuousOn (fun t ↦ (b t : ℝ)) (Set.Ici 0) :=
    ((continuous_hingeExcessExpectation (μ.prod Q) hL hLmax.le hL_mem).div_const
      Lmax).continuousOn.congr fun t ht ↦ by
      dsimp [b]
      rw [coe_hingeBenchmarkProbFun_of_nonneg μ Q L hLmax hL_mem ht, hingeExcessExpectation_apply]
  have hb_sub_cont : ContinuousOn b (Set.Icc 0 Lmax) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((continuousOn_iff_continuous_domRestrict.mp
        (hb_cont_Ici.mono Set.Icc_subset_Ici_self)).subtype_mk _)
  have hlsc_g : LowerSemicontinuousOn g (Set.Icc 0 Lmax) := by
    rcases hreg with hb0 | hB_top
    · have hb_lt : ∀ t ∈ Set.Icc 0 Lmax, (b t : ℝ) < 1 := fun t ht ↦ by
        have hle : (b t : ℝ) ≤ (hingeBenchmarkProb μ Q L hLmax hL_mem le_rfl : ℝ) := by
          dsimp [b]
          rw [coe_hingeBenchmarkProbFun_of_nonneg μ Q L hLmax hL_mem ht.1,
            coe_hingeBenchmarkProb]
          refine div_le_div_of_nonneg_right ?_ hLmax.le
          rw [hingeExcessExpectation_def, hingeExcessExpectation_def]
          exact integral_mono
            (integrable_hingeExcess (μ.prod Q) hL hLmax.le hL_mem t)
            (integrable_hingeExcess (μ.prod Q) hL hLmax.le hL_mem 0)
            fun p ↦ max_le_max_right 0 (sub_le_sub_left ht.1 (L p))
        exact hle.trans_lt hb0
      have hcomp := (lowerSemicontinuousOn_binaryFDivSublevelInf hf hf1 B).comp
        hb_sub_cont hb_lt
      have hmul := (continuous_const_mul (Lmax / (1 - α))).comp_lowerSemicontinuousOn
        hcomp (monotone_mul_left_of_nonneg (div_nonneg hLmax.le (sub_pos.mpr hα.2).le))
      have hg_eq : g = fun t ↦ t + (Lmax / (1 - α)) * binaryFDivSublevelInf f B (b t) :=
        funext fun t ↦ cvarSublevelObj_apply f B Lmax α b t
      rw [hg_eq]
      exact continuousOn_id.lowerSemicontinuousOn.add hmul
    · have hcont_g : ContinuousOn g (Set.Icc 0 Lmax) :=
        continuousOn_id.congr fun t _ ↦ by
          dsimp [g]
          rw [cvarSublevelObj_apply, hB_top, binaryFDivSublevelInf_top, mul_zero, add_zero]
      exact hcont_g.lowerSemicontinuousOn
  obtain ⟨tMin, htMin_mem, htMin_min⟩ :=
    hlsc_g.exists_isMinOn ⟨0, left_mem_Icc.mpr hLmax.le⟩ isCompact_Icc
  have hg_tail : ∀ t, Lmax ≤ t → g t = t := fun t ht ↦ by
    have hb_zero : b t = 0 := by
      ext
      dsimp [b]
      rw [coe_hingeBenchmarkProbFun_of_nonneg μ Q L hLmax hL_mem (hLmax.le.trans ht),
        hingeExcessExpectation_eq_zero_of_le (μ.prod Q) hL_mem ht, zero_div]
    dsimp [g]
    rw [cvarSublevelObj_apply, hb_zero, binaryFDivSublevelInf_zero hf1 B, mul_zero, add_zero]
  have htMin_min_Ici : IsMinOn g (Set.Ici 0) tMin := by
    intro t ht
    rcases le_total t Lmax with ht_le | hLmax_le
    · exact htMin_min ⟨ht, ht_le⟩
    · exact (htMin_min (right_mem_Icc.mpr hLmax.le)).trans
        ((hg_tail Lmax le_rfl).trans_le (hLmax_le.trans_eq (hg_tail t hLmax_le).symm))
  have hle_cvar : g tMin ≤ rvExpectedShortfall (μ ⊗ₘ κ) α L := by
    have hle_inf : g tMin ≤ sInf (g '' Set.Icc 0 Lmax) :=
      le_csInf ⟨g 0, 0, left_mem_Icc.mpr hLmax.le, rfl⟩ fun y ⟨t, ht, hy⟩ ↦
        hy ▸ htMin_min ht
    exact hle_inf.trans (cvar_lower_bt_sInf hf hf1 μ κ Q L hL hLmax hL_mem hα)
  exact ⟨tMin, htMin_mem, htMin_min, htMin_min_Ici, hle_cvar⟩

/-- **Bayesian `CVaR` lower bound via generalized interactive Fano (attained minimum,
kernel-integral form)**: under `CountableOrCountablyGenerated ℳ 𝒳`, when
`(hingeBenchmarkProb μ Q L hLmax hL_mem le_rfl : ℝ) < 1` or `(∫⁻ m, fDiv f (κ m) Q ∂μ) = ⊤`,
`cvarSublevelObj f (∫⁻ m, fDiv f (κ m) Q ∂μ) Lmax α (hingeBenchmarkProbFun ...)` attains its
minimum over `[0, Lmax]` and `[0, ∞)` at some `tMin ∈ [0, Lmax]`, bounded above by
`rvExpectedShortfall (μ ⊗ₘ κ) α L`. -/
theorem cvar_lower_bt_isMinOn_kernel {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    [MeasurableSpace.CountableOrCountablyGenerated ℳ 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hreg : (hingeBenchmarkProb μ Q L hLmax hL_mem le_rfl : ℝ) < 1 ∨
      (∫⁻ m, fDiv f (κ m) Q ∂μ) = ⊤) :
    ∃ tMin ∈ Set.Icc 0 Lmax,
      IsMinOn (cvarSublevelObj f (∫⁻ m, fDiv f (κ m) Q ∂μ) Lmax α
        (hingeBenchmarkProbFun μ Q L hLmax hL_mem)) (Set.Icc 0 Lmax) tMin ∧
      IsMinOn (cvarSublevelObj f (∫⁻ m, fDiv f (κ m) Q ∂μ) Lmax α
        (hingeBenchmarkProbFun μ Q L hLmax hL_mem)) (Set.Ici 0) tMin ∧
      cvarSublevelObj f (∫⁻ m, fDiv f (κ m) Q ∂μ) Lmax α
        (hingeBenchmarkProbFun μ Q L hLmax hL_mem) tMin ≤
        rvExpectedShortfall (μ ⊗ₘ κ) α L := by
  rw [← fDiv_compProd_prod_const hf hf1 μ κ Q] at hreg ⊢
  exact cvar_lower_bt_isMinOn hf hf1 μ κ Q L hL hLmax hL_mem hα hreg

end GeneralCVaRLowerBounds

section KLMixtureCVaRLowerBounds

/-- **KL + mixture explicit `CVaR` lower bound (compact interval infimum)**: for `0 < Lmax`,
measurable loss `L` taking values in `[0, Lmax]`, `α ∈ (0, 1)`, and finite channel mutual
information `channelMutualInfo μ κ ≠ ⊤`,
`sInf (cvarKlMixtureObj Lmax α (channelMutualInfo μ κ).toReal (fun t ↦
benchmarkTransformExpectation μ (κ ∘ₘ μ) L (hingeTransform Lmax t)) '' Set.Icc 0 Lmax) ≤
rvExpectedShortfall (μ ⊗ₘ κ) α L`. -/
theorem cvar_lower_kl_mixture_Icc {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hfin : channelMutualInfo μ κ ≠ ⊤) :
    sInf (cvarKlMixtureObj Lmax α (channelMutualInfo μ κ).toReal
        (fun t ↦ benchmarkTransformExpectation μ (κ ∘ₘ μ) L (hingeTransform Lmax t)) ''
        Set.Icc 0 Lmax) ≤
      rvExpectedShortfall (μ ⊗ₘ κ) α L := by
  let f : ℝ → ℝ := fun u ↦ u * Real.log u
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f :=
    convexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  have hf1 : f 1 = 0 := by simp [f]
  let Qstar : Measure 𝒳 := κ ∘ₘ μ
  let Ival : ℝ := (channelMutualInfo μ κ).toReal
  let b : ℝ → ℝ := fun t ↦ benchmarkTransformExpectation μ Qstar L (hingeTransform Lmax t)
  let bUnit : ℝ → unitInterval := hingeBenchmarkProbFun μ Qstar L hLmax hL_mem
  have hB_eq : fDiv f (μ ⊗ₘ κ) (μ.prod Qstar) = ENNReal.ofReal Ival := by
    rw [fDiv_mul_log, ← channelMutualInfo_eq_klDiv_compProd_prod,
      ENNReal.ofReal_toReal hfin]
  have hpt : ∀ t ∈ Set.Icc 0 Lmax,
      cvarKlMixtureObj Lmax α Ival b t ≤
        cvarSublevelObj f (fDiv f (μ ⊗ₘ κ) (μ.prod Qstar)) Lmax α bUnit t := by
    intro t ht
    have hb_match : (bUnit t : ℝ) = b t := by
      dsimp [bUnit, b]
      rw [coe_hingeBenchmarkProbFun_of_nonneg μ Qstar L hLmax hL_mem ht.1,
        benchmarkTransformExpectation_hingeTransform]
    have hpinsker := sub_sqrt_le_binaryFDivSublevelInf_mul_log Ival (bUnit t)
    rw [hb_match, ← hB_eq] at hpinsker
    rw [cvarKlMixtureObj_apply, cvarSublevelObj_apply]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left hpinsker (div_nonneg hLmax.le (sub_pos.mpr hα.2).le)) t
  have hle_sInf : sInf (cvarKlMixtureObj Lmax α Ival b '' Set.Icc 0 Lmax) ≤
      sInf (cvarSublevelObj f (fDiv f (μ ⊗ₘ κ) (μ.prod Qstar)) Lmax α bUnit ''
        Set.Icc 0 Lmax) := by
    refine le_csInf ⟨_, 0, ⟨le_rfl, hLmax.le⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have hbdd : BddBelow (cvarKlMixtureObj Lmax α Ival b '' Set.Icc 0 Lmax) :=
      ⟨0, by
        rintro _ ⟨s, hs, rfl⟩
        rw [cvarKlMixtureObj_apply]
        exact add_nonneg hs.1
          (mul_nonneg (div_nonneg hLmax.le (sub_pos.mpr hα.2).le) (le_max_left 0 _))⟩
    exact (csInf_le hbdd ⟨t, ht, rfl⟩).trans (hpt t ht)
  exact hle_sInf.trans (cvar_lower_bt_sInf hcvx hf1 μ κ Qstar L hL hLmax hL_mem hα)

/-- **KL + mixture explicit `CVaR` lower bound (attained global minimum on `ℝ`)**: for `0 < Lmax`,
measurable loss `L` taking values in `[0, Lmax]`, `α ∈ (0, 1)`, and finite channel mutual
information `channelMutualInfo μ κ ≠ ⊤`,
`cvarKlMixtureObj Lmax α (channelMutualInfo μ κ).toReal (fun t ↦
benchmarkTransformExpectation μ (κ ∘ₘ μ) L (hingeTransform Lmax t))` attains a global minimum on
`ℝ` at some `tMin : ℝ`, and that minimum value is at most `rvExpectedShortfall (μ ⊗ₘ κ) α L`. -/
theorem cvar_lower_kl_mixture {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hfin : channelMutualInfo μ κ ≠ ⊤) :
    ∃ tMin : ℝ,
      IsMinOn (cvarKlMixtureObj Lmax α (channelMutualInfo μ κ).toReal
        (fun t ↦ benchmarkTransformExpectation μ (κ ∘ₘ μ) L (hingeTransform Lmax t)))
        Set.univ tMin ∧
      cvarKlMixtureObj Lmax α (channelMutualInfo μ κ).toReal
        (fun t ↦ benchmarkTransformExpectation μ (κ ∘ₘ μ) L (hingeTransform Lmax t)) tMin ≤
        rvExpectedShortfall (μ ⊗ₘ κ) α L := by
  let Qstar : Measure 𝒳 := κ ∘ₘ μ
  let Ival : ℝ := (channelMutualInfo μ κ).toReal
  let b : ℝ → ℝ := fun t ↦ benchmarkTransformExpectation μ Qstar L (hingeTransform Lmax t)
  let g : ℝ → ℝ := cvarKlMixtureObj Lmax α Ival b
  have hb_eq : ∀ t : ℝ, b t = hingeExcessExpectation (μ.prod Qstar) L t / Lmax := fun t ↦
    benchmarkTransformExpectation_hingeTransform μ Qstar L Lmax t
  have hb_cont : Continuous b := by
    have hfun : b = fun t ↦ (∫ p, max (L p - t) 0 ∂(μ.prod Qstar)) / Lmax :=
      funext fun t ↦ (hb_eq t).trans (by rw [hingeExcessExpectation_apply])
    rw [hfun]
    exact (continuous_hingeExcessExpectation (μ.prod Qstar) hL hLmax.le hL_mem).div_const Lmax
  have hg_cont : Continuous g := by
    have hg_eq : g = fun t ↦ t + (Lmax / (1 - α)) * max 0 (b t - √(Ival / 2)) :=
      funext fun t ↦ cvarKlMixtureObj_apply Lmax α Ival b t
    rw [hg_eq]
    exact continuous_id.add
      (continuous_const.mul (continuous_const.max (hb_cont.sub continuous_const)))
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have hb_nonpos : ∀ t ≤ 0, b t = b 0 - t / Lmax := fun t ht ↦ by
    rw [hb_eq t, hb_eq 0, hingeExcessExpectation_def, hingeExcessExpectation_def]
    have hpt : (fun p ↦ max (L p - t) 0) = fun p ↦ L p - t := by
      ext p
      exact max_eq_left (sub_nonneg.mpr (ht.trans (hL_mem p).1))
    have hpt0 : (fun p ↦ max (L p - 0) 0) = L := by
      ext p
      rw [sub_zero]
      exact max_eq_left (hL_mem p).1
    have hL_int : Integrable L (μ.prod Qstar) :=
      integrable_bounded_of_mem_Icc (μ.prod Qstar) hL hL_mem
    rw [hpt, hpt0, integral_sub hL_int (integrable_const t), integral_const, probReal_univ,
      one_smul, sub_div]
  let t₀ : ℝ := min 0 (Lmax * (b 0 - √(Ival / 2)))
  have ht₀_nonpos : t₀ ≤ 0 := min_le_left _ _
  have ht₀_bound : t₀ ≤ Lmax * (b 0 - √(Ival / 2)) := min_le_right _ _
  have ht₀_lt_Lmax : t₀ < Lmax := ht₀_nonpos.trans_lt hLmax
  have hg_left : ∀ t ≤ t₀, g t₀ ≤ g t := fun t htt₀ ↦ by
    have ht_nonpos : t ≤ 0 := htt₀.trans ht₀_nonpos
    have hbt : b t = b 0 - t / Lmax := hb_nonpos t ht_nonpos
    have hbt₀ : b t₀ = b 0 - t₀ / Lmax := hb_nonpos t₀ ht₀_nonpos
    have hpos_t : 0 ≤ b t - √(Ival / 2) := by
      rw [hbt]
      have hdiv : t / Lmax ≤ b 0 - √(Ival / 2) :=
        (div_le_iff₀ hLmax).mpr (by linarith [htt₀.trans ht₀_bound])
      linarith
    have hpos_t₀ : 0 ≤ b t₀ - √(Ival / 2) := by
      rw [hbt₀]
      have hdiv : t₀ / Lmax ≤ b 0 - √(Ival / 2) :=
        (div_le_iff₀ hLmax).mpr (by linarith [ht₀_bound])
      linarith
    have hdiff : g t - g t₀ = -(α / (1 - α)) * (t - t₀) := by
      dsimp [g]
      rw [cvarKlMixtureObj_apply, cvarKlMixtureObj_apply, max_eq_right hpos_t,
        max_eq_right hpos_t₀, hbt, hbt₀]
      field_simp [hLmax.ne', h1α_pos.ne']
      ring
    have hnonneg : 0 ≤ -(α / (1 - α)) * (t - t₀) :=
      mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr (div_nonneg hα.1.le h1α_pos.le))
        (sub_nonpos.mpr htt₀)
    linarith
  have hg_right : ∀ t, Lmax ≤ t → g t = t := fun t ht ↦ by
    have hbt : b t = 0 := by
      rw [hb_eq t, hingeExcessExpectation_eq_zero_of_le (μ.prod Qstar) hL_mem ht, zero_div]
    dsimp [g]
    rw [cvarKlMixtureObj_apply, hbt, max_eq_left (sub_nonpos.mpr (Real.sqrt_nonneg _)),
      mul_zero, add_zero]
  obtain ⟨tMin, _, htMin_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨t₀, left_mem_Icc.mpr ht₀_lt_Lmax.le⟩ hg_cont.continuousOn
  have htMin_univ : IsMinOn g Set.univ tMin := by
    intro t _
    rcases le_total t t₀ with htt₀ | ht₀t
    · exact (htMin_min (left_mem_Icc.mpr ht₀_lt_Lmax.le)).trans (hg_left t htt₀)
    · rcases le_total t Lmax with htLmax | hLmaxt
      · exact htMin_min ⟨ht₀t, htLmax⟩
      · exact (htMin_min (right_mem_Icc.mpr ht₀_lt_Lmax.le)).trans
          ((hg_right Lmax le_rfl).trans_le (hLmaxt.trans_eq (hg_right t hLmaxt).symm))
  have hle_cvar : g tMin ≤ rvExpectedShortfall (μ ⊗ₘ κ) α L := by
    have hle_inf : g tMin ≤ sInf (g '' Set.Icc 0 Lmax) :=
      le_csInf ⟨g 0, 0, left_mem_Icc.mpr hLmax.le, rfl⟩ fun y ⟨t, _, hy⟩ ↦
        hy ▸ htMin_univ (Set.mem_univ t)
    exact hle_inf.trans (cvar_lower_kl_mixture_Icc μ κ L hL hLmax hL_mem hα hfin)
  exact ⟨tMin, htMin_univ, hle_cvar⟩

/-- **KL + mixture explicit `CVaR` lower bound (global infimum over `ℝ`)**: for `0 < Lmax`,
measurable loss `L` taking values in `[0, Lmax]`, `α ∈ (0, 1)`, and finite channel mutual
information `channelMutualInfo μ κ ≠ ⊤`,
`sInf (Set.range (cvarKlMixtureObj Lmax α (channelMutualInfo μ κ).toReal (fun t ↦
benchmarkTransformExpectation μ (κ ∘ₘ μ) L (hingeTransform Lmax t)))) ≤
rvExpectedShortfall (μ ⊗ₘ κ) α L`. -/
theorem cvar_lower_kl_mixture_sInf {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hfin : channelMutualInfo μ κ ≠ ⊤) :
    sInf (Set.range (cvarKlMixtureObj Lmax α (channelMutualInfo μ κ).toReal
        (fun t ↦ benchmarkTransformExpectation μ (κ ∘ₘ μ) L (hingeTransform Lmax t)))) ≤
      rvExpectedShortfall (μ ⊗ₘ κ) α L := by
  obtain ⟨tMin, htMin_univ, hle⟩ :=
    cvar_lower_kl_mixture μ κ L hL hLmax hL_mem hα hfin
  let obj := cvarKlMixtureObj Lmax α (channelMutualInfo μ κ).toReal
    (fun t ↦ benchmarkTransformExpectation μ (κ ∘ₘ μ) L (hingeTransform Lmax t))
  have hbdd : BddBelow (Set.range obj) :=
    ⟨obj tMin, by rintro _ ⟨t, rfl⟩; exact htMin_univ (Set.mem_univ t)⟩
  exact (csInf_le hbdd ⟨tMin, rfl⟩).trans hle

/-- **KL + mixture explicit `CVaR` lower bound (kernel-expectation form)**: under
`CountableOrCountablyGenerated ℳ 𝒳`, when `(∫⁻ m, klDiv (κ m) (κ ∘ₘ μ) ∂μ) ≠ ⊤`, the variational
objective with `(∫⁻ m, klDiv (κ m) (κ ∘ₘ μ) ∂μ).toReal` attains a global minimum on `ℝ` bounded
above by `rvExpectedShortfall (μ ⊗ₘ κ) α L`. -/
theorem cvar_lower_kl_mixture_kernel {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    [MeasurableSpace.CountableOrCountablyGenerated ℳ 𝒳]
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {Lmax : ℝ} (hLmax : 0 < Lmax) (hL_mem : ∀ p, L p ∈ Set.Icc (0 : ℝ) Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hfin : (∫⁻ m, klDiv (κ m) (κ ∘ₘ μ) ∂μ) ≠ ⊤) :
    ∃ tMin : ℝ,
      IsMinOn (cvarKlMixtureObj Lmax α (∫⁻ m, klDiv (κ m) (κ ∘ₘ μ) ∂μ).toReal
        (fun t ↦ benchmarkTransformExpectation μ (κ ∘ₘ μ) L (hingeTransform Lmax t)))
        Set.univ tMin ∧
      cvarKlMixtureObj Lmax α (∫⁻ m, klDiv (κ m) (κ ∘ₘ μ) ∂μ).toReal
        (fun t ↦ benchmarkTransformExpectation μ (κ ∘ₘ μ) L (hingeTransform Lmax t)) tMin ≤
        rvExpectedShortfall (μ ⊗ₘ κ) α L := by
  rw [← channelMutualInfo_eq_lintegral_klDiv μ κ] at hfin ⊢
  exact cvar_lower_kl_mixture μ κ L hL hLmax hL_mem hα hfin

end KLMixtureCVaRLowerBounds

end Papers.arxiv_2601_12027
