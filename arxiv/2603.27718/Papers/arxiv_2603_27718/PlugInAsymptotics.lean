module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2603_27718.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Papers.arxiv_2603_27718.GaussianWeakConvergence
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Plug-In Consistency and Convergence in Distribution

This module formalizes Section 4.3 (`secEstimateParam`, `eqHatVersion`, `eqUhat`, `eqNormal`,
`inducedRepl20261115.tex`, lines 361–388) of H. S. Battey and N. Reid, *Induced replication and
the assessment of models* (`arXiv:2603.27718v3`), under standard Lean axioms.

## Main declarations

* Event-splitting bounded-Lipschitz inequality `abs_integral_boundedLipschitz_sub_le`.
* Plug-in convergence in probability (`tendstoInMeasure_uhat`) and in distribution
  (`tendstoInDistribution_uhat_ae`, `tendstoInDistribution_uhat`,
  `tendstoInDistribution_uhat_continuous`, `tendsto_integral_boundedLipschitz_uhat`,
  `tendstoInDistribution_uhat_uniform`, `tendstoInDistribution_uhat_uniform_continuous`).
* Bounded-derivative local linearization (`ae_local_lipschitz_of_boundedDeriv`) and plug-in
  convergence in probability and distribution (`tendstoInMeasure_uhat_of_boundedDeriv`,
  `tendstoInDistribution_uhat_of_boundedDeriv`).
* Normal-quantile calibration and uniform standardized-CLT upper-tail approximation (`eqNormal`):
  `tendsto_one_sub_cdf_gaussianReal_quantile_eq` and
  `tendsto_measureReal_gt_of_standardized_clt`.
* Joint non-vacuity instantiation on the proportional exponential model
  (`isProbabilityMeasure_propExpPairMeasure`, `tendstoInDistribution_propExpRatioCDF_example`).
-/

public section

namespace Papers.arxiv_2603_27718

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability Set
open scoped ENNReal NNReal Topology

/-! ### Section 4.3: Plug-in consistency and convergence in distribution -/

/-- Event-splitting bounded-Lipschitz bound on `|E[f(U_hat)] - E[f(U_star)]|`. -/
theorem abs_integral_boundedLipschitz_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U_hat U_star : Ω → ℝ} (h_hat : AEMeasurable U_hat P)
    (h_star : AEMeasurable U_star P) {f : ℝ → ℝ} {K : ℝ≥0} {M : ℝ} (hlip : LipschitzWith K f)
    (hbdd : ∀ x, |f x| ≤ M) {ε : ℝ} (hε : 0 ≤ ε) :
    |∫ ω, f (U_hat ω) ∂P - ∫ ω, f (U_star ω) ∂P| ≤
      (K : ℝ) * ε + 2 * M * P.real {ω | ε < |U_hat ω - U_star ω|} := by
  let U₁ := h_hat.mk U_hat; let U₀ := h_star.mk U_star
  let A : Set Ω := {ω | |U₁ ω - U₀ ω| ≤ ε}
  have hA : MeasurableSet A := measurableSet_le
    (continuous_abs.measurable.comp (h_hat.measurable_mk.sub h_star.measurable_mk))
    measurable_const
  have hint₁ : Integrable (fun ω ↦ f (U₁ ω)) P := Integrable.of_bound
    (hlip.continuous.measurable.comp h_hat.measurable_mk).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun ω ↦ by simpa using hbdd (U₁ ω))
  have hint₀ : Integrable (fun ω ↦ f (U₀ ω)) P := Integrable.of_bound
    (hlip.continuous.measurable.comp h_star.measurable_mk).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun ω ↦ by simpa using hbdd (U₀ ω))
  have hc₁ : ∫ ω, f (U_hat ω) ∂P = ∫ ω, f (U₁ ω) ∂P :=
    integral_congr_ae (by filter_upwards [h_hat.ae_eq_mk] with ω hω using congr_arg f hω)
  have hc₀ : ∫ ω, f (U_star ω) ∂P = ∫ ω, f (U₀ ω) ∂P :=
    integral_congr_ae (by filter_upwards [h_star.ae_eq_mk] with ω hω using congr_arg f hω)
  rw [hc₁, hc₀, ← integral_sub hint₁ hint₀,
    ← integral_add_compl (f := fun ω ↦ f (U₁ ω) - f (U₀ ω)) hA (hint₁.sub hint₀)]
  have h_partA : |∫ ω in A, (f (U₁ ω) - f (U₀ ω)) ∂P| ≤ (K : ℝ) * ε := by
    refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on (g := fun _ ↦ (K : ℝ) * ε)
      (hint₁.sub hint₀).abs.integrableOn integrableOn_const hA fun ω hω ↦ ?_).trans ?_)
    · have hd := hlip.dist_le_mul (U₁ ω) (U₀ ω); simp only [Real.dist_eq] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left hω (NNReal.coe_nonneg K))
    · rw [setIntegral_const, smul_eq_mul]
      exact (mul_le_mul_of_nonneg_right measureReal_le_one
        (mul_nonneg (NNReal.coe_nonneg K) hε)).trans_eq (one_mul _)
  have h_partAc : |∫ ω in Aᶜ, (f (U₁ ω) - f (U₀ ω)) ∂P| ≤
      2 * M * P.real {ω | ε < |U_hat ω - U_star ω|} := by
    have hAc : (Aᶜ : Set Ω) =ᵐ[P] {ω | ε < |U_hat ω - U_star ω|} := by
      filter_upwards [h_hat.ae_eq_mk, h_star.ae_eq_mk] with ω h1 h0
      simp [A, U₁, U₀, h1, h0, not_le]
    refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on (g := fun _ ↦ 2 * M)
      (hint₁.sub hint₀).abs.integrableOn integrableOn_const hA.compl fun ω _ ↦ ?_).trans ?_)
    · dsimp only [Pi.sub_apply]
      linarith [abs_sub (f (U₁ ω)) (f (U₀ ω)), hbdd (U₁ ω), hbdd (U₀ ω)]
    · rw [setIntegral_const, smul_eq_mul, Measure.real, Measure.real, measure_congr hAc, mul_comm]
  exact (abs_add_le _ _).trans (add_le_add h_partA h_partAc)

/-- Plug-in convergence in probability under `P`-almost-sure continuity of `ψ ↦ g (Z ω) ψ`. -/
theorem tendstoInMeasure_uhat {Ω α Ψ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Ψ]
    {P : Measure Ω} [IsProbabilityMeasure P] (Z : Ω → α) {ψ₀_star : Ψ} {ψ_hat : ℕ → Ω → Ψ}
    (hψ : TendstoInMeasure P ψ_hat atTop (fun _ ↦ ψ₀_star)) (g : α → Ψ → ℝ)
    (hcont : ∀ᵐ ω ∂P, ContinuousAt (g (Z ω)) ψ₀_star)
    (hmeas : ∀ n, AEMeasurable (fun ω ↦ g (Z ω) (ψ_hat n ω)) P) :
    TendstoInMeasure P (fun n ω ↦ g (Z ω) (ψ_hat n ω)) atTop (fun ω ↦ g (Z ω) ψ₀_star) := by
  rw [exists_seq_tendstoInMeasure_atTop_iff (fun n ↦ (hmeas n).aestronglyMeasurable)]
  intro ns hns; obtain ⟨ns', hns', hae⟩ := (hψ.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ns', hns', ?_⟩
  filter_upwards [hcont, hae] with ω hω_cont hω_tendsto using hω_cont.tendsto.comp hω_tendsto

/-- Plug-in convergence in distribution under `P`-almost-sure continuity of `ψ ↦ g (Z ω) ψ`. -/
theorem tendstoInDistribution_uhat_ae {Ω α Ψ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Ψ]
    {P : Measure Ω} [IsProbabilityMeasure P] (Z : Ω → α) {ψ₀_star : Ψ} {ψ_hat : ℕ → Ω → Ψ}
    (hψ : TendstoInMeasure P ψ_hat atTop (fun _ ↦ ψ₀_star)) (g : α → Ψ → ℝ)
    (hcont : ∀ᵐ ω ∂P, ContinuousAt (g (Z ω)) ψ₀_star)
    (hmeas : ∀ n, AEMeasurable (fun ω ↦ g (Z ω) (ψ_hat n ω)) P) :
    TendstoInDistribution (fun n ω ↦ g (Z ω) (ψ_hat n ω)) atTop
      (fun ω ↦ g (Z ω) ψ₀_star) (fun _ ↦ P) P :=
  (tendstoInMeasure_uhat Z hψ g hcont hmeas).tendstoInDistribution hmeas

/-- Plug-in convergence in distribution under pointwise continuity of `ψ ↦ g z ψ` at `ψ₀_star`. -/
theorem tendstoInDistribution_uhat {Ω α Ψ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Ψ]
    {P : Measure Ω} [IsProbabilityMeasure P] (Z : Ω → α) {ψ₀_star : Ψ} {ψ_hat : ℕ → Ω → Ψ}
    (hψ : TendstoInMeasure P ψ_hat atTop (fun _ ↦ ψ₀_star)) (g : α → Ψ → ℝ)
    (hcont : ∀ z, ContinuousAt (g z) ψ₀_star)
    (hmeas : ∀ n, AEMeasurable (fun ω ↦ g (Z ω) (ψ_hat n ω)) P) :
    TendstoInDistribution (fun n ω ↦ g (Z ω) (ψ_hat n ω)) atTop
      (fun ω ↦ g (Z ω) ψ₀_star) (fun _ ↦ P) P :=
  tendstoInDistribution_uhat_ae Z hψ g (Filter.Eventually.of_forall fun ω ↦ hcont (Z ω)) hmeas

/-- Bounded-Lipschitz expectation convergence for plug-in replicates `g (Z ω) (ψ_hat n ω)`. -/
theorem tendsto_integral_boundedLipschitz_uhat {Ω α Ψ : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Ψ] {P : Measure Ω} [IsProbabilityMeasure P] (Z : Ω → α) {ψ₀_star : Ψ}
    {ψ_hat : ℕ → Ω → Ψ} (hψ : TendstoInMeasure P ψ_hat atTop (fun _ ↦ ψ₀_star))
    (g : α → Ψ → ℝ) (hcont : ∀ᵐ ω ∂P, ContinuousAt (g (Z ω)) ψ₀_star)
    (hmeas : ∀ n, AEMeasurable (fun ω ↦ g (Z ω) (ψ_hat n ω)) P)
    {f : ℝ → ℝ} (hBL : ∃ (K : ℝ≥0) (M : ℝ), LipschitzWith K f ∧ ∀ x, |f x| ≤ M) :
    Tendsto (fun n ↦ ∫ ω, f (g (Z ω) (ψ_hat n ω)) ∂P) atTop
      (𝓝 (∫ ω, f (g (Z ω) ψ₀_star) ∂P)) := by
  obtain ⟨K, M, hlip, hbdd⟩ := hBL; have hd := tendstoInDistribution_uhat_ae Z hψ g hcont hmeas
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hmeas
    hd.aemeasurable_limit).mp hd (BoundedContinuousFunction.ofNormedAddCommGroup f hlip.continuous
      M fun x ↦ by simpa using hbdd x)

/-- Null-consistent plug-in convergence in distribution to `uniformMeasure 0 1`. -/
theorem tendstoInDistribution_uhat_uniform {Ω α Ψ : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Ψ] {P : Measure Ω} [IsProbabilityMeasure P] (Z : Ω → α) {ψ_star : Ψ}
    {ψ_hat : ℕ → Ω → Ψ} (hψ : TendstoInMeasure P ψ_hat atTop (fun _ ↦ ψ_star))
    (g : α → Ψ → ℝ) (hcont : ∀ z, ContinuousAt (g z) ψ_star)
    (hmeas : ∀ n, AEMeasurable (fun ω ↦ g (Z ω) (ψ_hat n ω)) P)
    (hunif : HasLaw (fun ω ↦ g (Z ω) ψ_star) (uniformMeasure 0 1) P) :
    TendstoInDistribution (fun n ω ↦ g (Z ω) (ψ_hat n ω)) atTop id
      (fun _ ↦ P) (uniformMeasure 0 1) := by
  refine ⟨hmeas, aemeasurable_id, ?_⟩
  have hlim : (⟨(uniformMeasure 0 1).map id, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨P.map (fun ω ↦ g (Z ω) ψ_star), inferInstance⟩ := by ext1; simp [hunif.map_eq]
  exact hlim ▸ (tendstoInDistribution_uhat Z hψ g hcont hmeas).tendsto

/-- Plug-in convergence in distribution for jointly continuous `g : α → Ψ → ℝ`, deducing
`AEMeasurable` of `ω ↦ g (Z ω) (ψ_hat n ω)` automatically from `hZ` and `hψ_meas`. -/
theorem tendstoInDistribution_uhat_continuous {Ω α Ψ : Type*} [MeasurableSpace Ω]
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [PseudoMetricSpace Ψ] [MeasurableSpace Ψ] [OpensMeasurableSpace Ψ]
    [SecondCountableTopologyEither α Ψ] {P : Measure Ω} [IsProbabilityMeasure P] (Z : Ω → α)
    {ψ₀_star : Ψ} {ψ_hat : ℕ → Ω → Ψ} (hZ : AEMeasurable Z P)
    (hψ_meas : ∀ n, AEMeasurable (ψ_hat n) P)
    (hψ : TendstoInMeasure P ψ_hat atTop (fun _ ↦ ψ₀_star)) (g : α → Ψ → ℝ)
    (hg : Continuous (Function.uncurry g)) :
    TendstoInDistribution (fun n ω ↦ g (Z ω) (ψ_hat n ω)) atTop
      (fun ω ↦ g (Z ω) ψ₀_star) (fun _ ↦ P) P :=
  tendstoInDistribution_uhat Z hψ g
    (fun _ ↦ (hg.comp (continuous_const.prodMk continuous_id)).continuousAt)
    (fun n ↦ hg.measurable.comp_aemeasurable (hZ.prodMk (hψ_meas n)))

/-- Null-consistent plug-in convergence in distribution to `uniformMeasure 0 1` for jointly
continuous `g : α → Ψ → ℝ`, deducing `AEMeasurable` automatically. -/
theorem tendstoInDistribution_uhat_uniform_continuous {Ω α Ψ : Type*} [MeasurableSpace Ω]
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [PseudoMetricSpace Ψ] [MeasurableSpace Ψ] [OpensMeasurableSpace Ψ]
    [SecondCountableTopologyEither α Ψ] {P : Measure Ω} [IsProbabilityMeasure P] (Z : Ω → α)
    {ψ_star : Ψ} {ψ_hat : ℕ → Ω → Ψ} (hZ : AEMeasurable Z P)
    (hψ_meas : ∀ n, AEMeasurable (ψ_hat n) P)
    (hψ : TendstoInMeasure P ψ_hat atTop (fun _ ↦ ψ_star)) (g : α → Ψ → ℝ)
    (hg : Continuous (Function.uncurry g))
    (hunif : HasLaw (fun ω ↦ g (Z ω) ψ_star) (uniformMeasure 0 1) P) :
    TendstoInDistribution (fun n ω ↦ g (Z ω) (ψ_hat n ω)) atTop id
      (fun _ ↦ P) (uniformMeasure 0 1) :=
  tendstoInDistribution_uhat_uniform Z hψ g
    (fun _ ↦ (hg.comp (continuous_const.prodMk continuous_id)).continuousAt)
    (fun n ↦ hg.measurable.comp_aemeasurable (hZ.prodMk (hψ_meas n))) hunif

/-- Almost-sure local Lipschitz linearization bound (`|g (Z ω) ψ - g (Z ω) ψ₀_star| ≤
M * |ψ - ψ₀_star|` on `Metric.ball ψ₀_star δ`) when the `ψ`-derivative of `g (Z ω)` is
almost-surely bounded in a neighborhood of `ψ₀_star`. -/
theorem ae_local_lipschitz_of_boundedDeriv {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Z : Ω → α) {ψ₀_star : ℝ} (g : α → ℝ → ℝ)
    (hderiv : ∀ᵐ ω ∂P, ∃ δ > 0, ∃ M : ℝ, ∀ ψ ∈ Metric.ball ψ₀_star δ,
      DifferentiableAt ℝ (g (Z ω)) ψ ∧ |deriv (g (Z ω)) ψ| ≤ M) :
    ∀ᵐ ω ∂P, ∃ δ > 0, ∃ M : ℝ, ∀ ψ ∈ Metric.ball ψ₀_star δ,
      |g (Z ω) ψ - g (Z ω) ψ₀_star| ≤ M * |ψ - ψ₀_star| := by
  filter_upwards [hderiv] with ω ⟨δ, hδ, M, hω⟩
  refine ⟨δ, hδ, M, fun ψ hψ ↦ ?_⟩
  simpa [Real.norm_eq_abs] using (convex_ball ψ₀_star δ).norm_image_sub_le_of_norm_deriv_le
    (fun x hx ↦ (hω x hx).1) (fun x hx ↦ by simpa [Real.norm_eq_abs] using (hω x hx).2)
    (Metric.mem_ball_self hδ) hψ

/-- Plug-in convergence in probability (`eqUhat`, `inducedRepl20261115.tex:375-379`) when the
`ψ`-derivative of `g (Z ω)` is almost-surely bounded in a neighborhood of `ψ₀_star`. -/
theorem tendstoInMeasure_uhat_of_boundedDeriv {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Z : Ω → α) {ψ₀_star : ℝ} {ψ_hat : ℕ → Ω → ℝ}
    (hψ : TendstoInMeasure P ψ_hat atTop (fun _ ↦ ψ₀_star)) (g : α → ℝ → ℝ)
    (hderiv : ∀ᵐ ω ∂P, ∃ δ > 0, ∃ M : ℝ, ∀ ψ ∈ Metric.ball ψ₀_star δ,
      DifferentiableAt ℝ (g (Z ω)) ψ ∧ |deriv (g (Z ω)) ψ| ≤ M)
    (hmeas : ∀ n, AEMeasurable (fun ω ↦ g (Z ω) (ψ_hat n ω)) P) :
    TendstoInMeasure P (fun n ω ↦ g (Z ω) (ψ_hat n ω)) atTop (fun ω ↦ g (Z ω) ψ₀_star) := by
  refine tendstoInMeasure_uhat Z hψ g ?_ hmeas
  filter_upwards [hderiv] with ω ⟨δ, hδ, _, hω⟩
  exact (hω ψ₀_star (Metric.mem_ball_self hδ)).1.continuousAt

/-- Plug-in convergence in distribution (`eqUhat`, `inducedRepl20261115.tex:375-379`) when the
`ψ`-derivative of `g (Z ω)` is almost-surely bounded in a neighborhood of `ψ₀_star`. -/
theorem tendstoInDistribution_uhat_of_boundedDeriv {Ω α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Z : Ω → α) {ψ₀_star : ℝ} {ψ_hat : ℕ → Ω → ℝ}
    (hψ : TendstoInMeasure P ψ_hat atTop (fun _ ↦ ψ₀_star)) (g : α → ℝ → ℝ)
    (hderiv : ∀ᵐ ω ∂P, ∃ δ > 0, ∃ M : ℝ, ∀ ψ ∈ Metric.ball ψ₀_star δ,
      DifferentiableAt ℝ (g (Z ω)) ψ ∧ |deriv (g (Z ω)) ψ| ≤ M)
    (hmeas : ∀ n, AEMeasurable (fun ω ↦ g (Z ω) (ψ_hat n ω)) P) :
    TendstoInDistribution (fun n ω ↦ g (Z ω) (ψ_hat n ω)) atTop
      (fun ω ↦ g (Z ω) ψ₀_star) (fun _ ↦ P) P :=
  (tendstoInMeasure_uhat_of_boundedDeriv Z hψ g hderiv hmeas).tendstoInDistribution hmeas

/-- For positive `γ` and `ψ`, `propExpPairMeasure γ ψ` is a probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_propExpPairMeasure {γ ψ : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ) :
    IsProbabilityMeasure (propExpPairMeasure γ ψ) := by
  have : IsProbabilityMeasure (expMeasure (γ * ψ)) :=
    isProbabilityMeasure_expMeasure (mul_pos hγ hψ)
  have : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hγ
  rw [propExpPairMeasure_def]; infer_instance

private theorem measurable_propExpRatioCDF_ratioStat (ψ : ℝ) :
    Measurable (fun y : ℝ × ℝ ↦ propExpRatioCDF ψ (ratioStat y)) :=
  (propExpRatioCDF_def ψ ▸ ((measurable_const.mul measurable_id).div
    (measurable_const.add (measurable_const.mul measurable_id))).ite
    (measurableSet_lt measurable_const measurable_id) measurable_const).comp
    (show Measurable ratioStat from ratioStat_def ▸ measurable_fst.div measurable_snd)

private theorem hasLaw_propExpRatioCDF_ratioStat {γ ψ_star : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ_star) :
    HasLaw (fun y ↦ propExpRatioCDF ψ_star (ratioStat y)) (uniformMeasure 0 1)
      (propExpPairMeasure γ ψ_star) := by
  have : IsProbabilityMeasure (expMeasure (γ * ψ_star)) :=
    isProbabilityMeasure_expMeasure (mul_pos hγ hψ)
  have : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hγ
  have : IsProbabilityMeasure (propExpPairMeasure γ ψ_star) :=
    isProbabilityMeasure_propExpPairMeasure hγ hψ
  have hm := measurable_propExpRatioCDF_ratioStat ψ_star
  have : IsProbabilityMeasure ((propExpPairMeasure γ ψ_star).map
      (fun y ↦ propExpRatioCDF ψ_star (ratioStat y))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hae_pos : ∀ᵐ y ∂propExpPairMeasure γ ψ_star, y ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    rw [propExpPairMeasure_def,
      Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioi)]
    filter_upwards [ae_pos_expMeasure (γ * ψ_star)] with y₁ hy₁
    filter_upwards [ae_pos_expMeasure γ] with y₂ hy₂ using ⟨hy₁, hy₂⟩
  refine ⟨hm.aemeasurable, Measure.eq_of_cdf _ _ ?_⟩
  ext u; rw [Measure.cdf_map _ _ hm.aemeasurable, cdf_uniformMeasure zero_lt_one]
  simp only [sub_zero, div_one]
  change (propExpPairMeasure γ ψ_star).real {y | propExpRatioCDF ψ_star (ratioStat y) ≤ u} = _
  by_cases hu0 : u ≤ 0
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hu0).elim]
    have hsub0 : {y | propExpRatioCDF ψ_star (ratioStat y) ≤ u} ⊆ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))ᶜ :=
      fun y (hy : propExpRatioCDF ψ_star (ratioStat y) ≤ u) (hpos : 0 < y.1 ∧ 0 < y.2) ↦ by
        have hz := div_pos hpos.1 hpos.2
        rw [ratioStat_apply, propExpRatioCDF_apply, ite_eq_left_iff.mpr fun h ↦ (h hz).elim] at hy
        linarith [div_pos (mul_pos hψ hz) (by positivity : 0 < 1 + ψ_star * (y.1 / y.2))]
    rw [Measure.real, measure_mono_null hsub0 (ae_iff.mp hae_pos), ENNReal.toReal_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hu0 h).elim]; push Not at hu0
    by_cases hu1 : 1 ≤ u
    · have huniv : {y : ℝ × ℝ | propExpRatioCDF ψ_star (ratioStat y) ≤ u} = univ :=
        eq_univ_of_forall fun y ↦ by
          simp only [mem_ofPred_eq]; rw [propExpRatioCDF_apply]; split_ifs with hz
          · have hd : 0 < 1 + ψ_star * ratioStat y := by positivity
            have hlt1 : ψ_star * ratioStat y / (1 + ψ_star * ratioStat y) < 1 :=
              (div_lt_one hd).mpr (by linarith)
            linarith
          · linarith
      rw [ite_eq_left_iff.mpr fun h ↦ (h hu1).elim, huniv, probReal_univ]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hu1 h).elim]; push Not at hu1
      let c := u / (ψ_star * (1 - u))
      have hc_pos : 0 < c := div_pos hu0 (mul_pos hψ (by linarith))
      let S : Set (ℝ × ℝ) := {y | y.1 ≤ c * y.2}
      have hS_meas : MeasurableSet S :=
        measurableSet_le measurable_fst (measurable_snd.const_mul c)
      have hae_set : ({y | propExpRatioCDF ψ_star (ratioStat y) ≤ u} : Set (ℝ × ℝ)) =ᵐ[
          propExpPairMeasure γ ψ_star] S := by
        filter_upwards [hae_pos] with y ⟨(hy1 : 0 < y.1), (hy2 : 0 < y.2)⟩
        have hz := div_pos hy1 hy2
        simp only [mem_ofPred_eq, S, ratioStat_apply, propExpRatioCDF_apply,
          ite_eq_left_iff.mpr fun h ↦ (h hz).elim]
        rw [show ψ_star * (y.1 / y.2) / (1 + ψ_star * (y.1 / y.2)) =
            (ψ_star * y.1) / (y.2 + ψ_star * y.1) by field_simp [hy2.ne'],
          div_le_iff₀ (by positivity)]
        dsimp only [c]; rw [div_mul_eq_mul_div, le_div_iff₀' (mul_pos hψ (by linarith))]
        exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
      rw [Measure.real, measure_congr hae_set, propExpPairMeasure_def,
        Measure.prod_apply_symm hS_meas]
      let r := γ * u / (1 - u)
      have hr_pos : 0 < r := div_pos (mul_pos hγ hu0) (by linarith)
      have h_slice : ∀ᵐ y₂ ∂expMeasure γ,
          expMeasure (γ * ψ_star) ((fun y₁ ↦ (y₁, y₂)) ⁻¹' S) =
            ENNReal.ofReal (1 - Real.exp (-r * y₂)) := by
        filter_upwards [ae_pos_expMeasure γ] with y₂ hy₂
        change expMeasure (γ * ψ_star) (Iic (c * y₂)) = _
        rw [← ofReal_cdf, cdf_expMeasure_eq (mul_pos hγ hψ),
          ite_eq_left_iff.mpr fun h ↦ (h (mul_pos hc_pos hy₂).le).elim, neg_mul]
        congr 4; simp only [c, r]
        have h1u : 1 - u ≠ 0 := by linarith
        field_simp [hψ.ne', h1u]
      rw [lintegral_congr_ae h_slice]
      have hint_exp : Integrable (fun y₂ : ℝ ↦ Real.exp (-r * y₂)) (expMeasure γ) :=
        (integrable_exp_mul_expMeasure_iff hγ).mpr (by linarith)
      have hnn_sub : 0 ≤ᵐ[expMeasure γ] fun y₂ : ℝ ↦ 1 - Real.exp (-r * y₂) := by
        filter_upwards [ae_pos_expMeasure γ] with y₂ hy₂
        rw [Pi.zero_apply]; linarith [Real.exp_le_one_iff.mpr (by nlinarith : -r * y₂ ≤ 0)]
      have hint_sub : Integrable (fun y₂ : ℝ ↦ 1 - Real.exp (-r * y₂)) (expMeasure γ) :=
        (integrable_const (1 : ℝ)).sub hint_exp
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sub hnn_sub]
      have h_eval : ∫ y₂ : ℝ, (1 - Real.exp (-r * y₂)) ∂expMeasure γ = u := by
        rw [integral_sub (integrable_const 1) hint_exp, integral_const, probReal_univ, one_smul]
        change 1 - mgf id (expMeasure γ) (-r) = u
        rw [mgf_id_expMeasure hγ (by linarith : -r < γ)]
        simp only [r]; have h1u : 1 - u ≠ 0 := by linarith
        field_simp [hγ.ne', h1u]; ring
      rw [h_eval, ENNReal.toReal_ofReal hu0.le]

/-- Joint non-vacuity instantiation of plug-in convergence on `propExpPairMeasure γ ψ_star`. -/
theorem tendstoInDistribution_propExpRatioCDF_example {γ ψ_star : ℝ} (hγ : 0 < γ)
    (hψ_pos : 0 < ψ_star) :
    have : IsProbabilityMeasure (propExpPairMeasure γ ψ_star) :=
      isProbabilityMeasure_propExpPairMeasure hγ hψ_pos
    let ψ_hat : ℕ → ℝ × ℝ → ℝ := fun n _ ↦ ψ_star + 1 / ((n : ℝ) + 1)
    TendstoInMeasure (propExpPairMeasure γ ψ_star) ψ_hat atTop (fun _ ↦ ψ_star) ∧
      HasLaw (fun y ↦ propExpRatioCDF ψ_star (ratioStat y)) (uniformMeasure 0 1)
        (propExpPairMeasure γ ψ_star) ∧
      TendstoInDistribution (fun n y ↦ propExpRatioCDF (ψ_hat n y) (ratioStat y)) atTop id
        (fun _ ↦ propExpPairMeasure γ ψ_star) (uniformMeasure 0 1) := by
  have : IsProbabilityMeasure (propExpPairMeasure γ ψ_star) :=
    isProbabilityMeasure_propExpPairMeasure hγ hψ_pos
  dsimp only
  have hψ_inm : TendstoInMeasure (propExpPairMeasure γ ψ_star)
      (fun (n : ℕ) _ ↦ ψ_star + 1 / ((n : ℝ) + 1)) atTop (fun _ ↦ ψ_star) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun _ ↦ by
        simpa using (tendsto_const_nhds (x := ψ_star)).add
          tendsto_one_div_add_atTop_nhds_zero_nat)
  have hcont : ∀ z : ℝ, ContinuousAt (fun ψ ↦ propExpRatioCDF ψ z) ψ_star := fun z ↦ by
    by_cases hz : 0 < z
    · rw [show (fun ψ ↦ propExpRatioCDF ψ z) = fun ψ ↦ ψ * z / (1 + ψ * z) by
        ext ψ; rw [propExpRatioCDF_apply, ite_eq_left_iff.mpr fun h ↦ (h hz).elim]]
      exact ((continuous_id.mul continuous_const).continuousAt).div
        ((continuous_const.add (continuous_id.mul continuous_const)).continuousAt) (by positivity)
    · rw [show (fun ψ ↦ propExpRatioCDF ψ z) = fun _ ↦ 0 by
        ext ψ; rw [propExpRatioCDF_apply, ite_eq_right_iff.mpr fun h ↦ (hz h).elim]]
      exact continuousAt_const
  have hunif := hasLaw_propExpRatioCDF_ratioStat hγ hψ_pos
  exact ⟨hψ_inm, hunif, tendstoInDistribution_uhat_uniform ratioStat hψ_inm
    (fun z ψ ↦ propExpRatioCDF ψ z) hcont
    (fun _ ↦ (measurable_propExpRatioCDF_ratioStat _).aemeasurable) hunif⟩

/-! ### Section 4.3: Normal-quantile calibration and standardized CLT upper-tail convergence -/

/-- Normal-quantile calibration for the upper tail of the standard normal CDF: if `0 < m n`
eventually, `k_α n = 2 * m n + 2 * √(m n) * z_α + err n` with `err n / √(m n) → 0`, and
`cdf (gaussianReal 0 1) z_α = 1 - α`, then
`1 - cdf (gaussianReal 0 1) ((k_α n - 2 * m n) / (2 * √(m n))) → α`. -/
theorem tendsto_one_sub_cdf_gaussianReal_quantile_eq {m k_α err : ℕ → ℝ} {z_α α : ℝ}
    (hm : ∀ᶠ n in atTop, 0 < m n)
    (hk : ∀ᶠ n in atTop, k_α n = 2 * m n + 2 * Real.sqrt (m n) * z_α + err n)
    (herr : Tendsto (fun n ↦ err n / Real.sqrt (m n)) atTop (𝓝 0))
    (hz : cdf (gaussianReal 0 1) z_α = 1 - α) :
    Tendsto (fun n ↦ 1 - cdf (gaussianReal 0 1) ((k_α n - 2 * m n) / (2 * Real.sqrt (m n))))
      atTop (𝓝 α) := by
  have hlim : Tendsto (fun n ↦ z_α + err n / Real.sqrt (m n) / 2) atTop (𝓝 z_α) := by
    simpa only [zero_div, add_zero] using (tendsto_const_nhds (x := z_α)).add (herr.div_const 2)
  have harg : Tendsto (fun n ↦ (k_α n - 2 * m n) / (2 * Real.sqrt (m n))) atTop (𝓝 z_α) := by
    refine hlim.congr' ?_
    filter_upwards [hm, hk] with n hmn hkn
    have hsq : Real.sqrt (m n) ≠ 0 := (Real.sqrt_pos.mpr hmn).ne'
    rw [hkn]; field_simp [hsq]; ring
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hcont : Continuous (cdf (gaussianReal 0 1)) :=
    Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub ((hcont.tendsto z_α).comp harg)
  simpa only [Function.comp_apply, hz, sub_sub_cancel] using hsub

/-- Upper-tail normal approximation and quantile calibration under a standardized Gaussian CLT:
if `(A_hat n - 2 * m n) / (2 * √(m n))` converges in distribution to `Z ~ gaussianReal 0 1`,
`0 < m n` eventually, `k_α n = 2 * m n + 2 * √(m n) * z_α + err n` with `err n / √(m n) → 0`,
and `cdf (gaussianReal 0 1) z_α = 1 - α`, then `(P n).real {ω | k_α n < A_hat n ω} → α` and
`⨆ x, |(P n).real {ω | x < A_hat n ω} - (1 - Φ((x - 2 * m n) / (2 * √(m n))))| → 0`. -/
theorem tendsto_measureReal_gt_of_standardized_clt {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {A_hat : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ} {m k_α err : ℕ → ℝ} {z_α α : ℝ}
    (hm : ∀ᶠ n in atTop, 0 < m n) (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hclt : TendstoInDistribution
      (fun n ω ↦ (A_hat n ω - 2 * m n) / (2 * Real.sqrt (m n))) atTop Z P P')
    (hk : ∀ᶠ n in atTop, k_α n = 2 * m n + 2 * Real.sqrt (m n) * z_α + err n)
    (herr : Tendsto (fun n ↦ err n / Real.sqrt (m n)) atTop (𝓝 0))
    (hz : cdf (gaussianReal 0 1) z_α = 1 - α) :
    Tendsto (fun n ↦ (P n).real {ω | k_α n < A_hat n ω}) atTop (𝓝 α) ∧
      Tendsto (fun n ↦ ⨆ x : ℝ,
        |(P n).real {ω | x < A_hat n ω} -
          (1 - cdf (gaussianReal 0 1) ((x - 2 * m n) / (2 * Real.sqrt (m n))))|)
        atTop (𝓝 0) := by
  let W (n : ℕ) (ω : Ω n) : ℝ := (A_hat n ω - 2 * m n) / (2 * Real.sqrt (m n))
  let D (n : ℕ) : ℝ :=
    sSup (range fun t : ℝ ↦ |(P n).real {ω | W n ω ≤ t} - cdf (gaussianReal 0 1) t|)
  let S (n : ℕ) : ℝ := ⨆ x : ℝ,
    |(P n).real {ω | x < A_hat n ω} -
      (1 - cdf (gaussianReal 0 1) ((x - 2 * m n) / (2 * Real.sqrt (m n))))|
  have hpolya : Tendsto D atTop (𝓝 0) :=
    tendsto_sSup_abs_cdf_gaussianReal_sub_of_tendstoInDistribution one_ne_zero
      hclt.forall_aemeasurable hZ hclt
  have hbdd_S (n : ℕ) : BddAbove (range fun x : ℝ ↦
      |(P n).real {ω | x < A_hat n ω} -
        (1 - cdf (gaussianReal 0 1) ((x - 2 * m n) / (2 * Real.sqrt (m n))))|) := ⟨2, by
    rintro _ ⟨x, rfl⟩
    rw [abs_le]; constructor <;>
      linarith [measureReal_nonneg (μ := P n) (s := {ω | x < A_hat n ω}),
        measureReal_le_one (μ := P n) (s := {ω | x < A_hat n ω}),
        cdf_nonneg (gaussianReal 0 1) ((x - 2 * m n) / (2 * Real.sqrt (m n))),
        cdf_le_one (gaussianReal 0 1) ((x - 2 * m n) / (2 * Real.sqrt (m n)))]⟩
  have hbdd_D (n : ℕ) : BddAbove (range fun t : ℝ ↦
      |(P n).real {ω | W n ω ≤ t} - cdf (gaussianReal 0 1) t|) := ⟨2, by
    rintro _ ⟨t, rfl⟩
    rw [abs_le]; constructor <;>
      linarith [measureReal_nonneg (μ := P n) (s := {ω | W n ω ≤ t}),
        measureReal_le_one (μ := P n) (s := {ω | W n ω ≤ t}),
        cdf_nonneg (gaussianReal 0 1) t, cdf_le_one (gaussianReal 0 1) t]⟩
  have hS_le_D : ∀ᶠ n in atTop, S n ≤ D n := by
    filter_upwards [hm] with n hmn
    have h2s : 0 < 2 * Real.sqrt (m n) := mul_pos two_pos (Real.sqrt_pos.mpr hmn)
    refine ciSup_le fun x ↦ ?_
    let y : ℝ := (x - 2 * m n) / (2 * Real.sqrt (m n))
    have hset : {ω | x < A_hat n ω} = {ω | W n ω ≤ y}ᶜ := by
      ext ω; simp only [mem_ofPred_eq, mem_compl_iff, not_le, y, W]
      rw [div_lt_div_iff_of_pos_right h2s]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hcompl : (P n).real {ω | x < A_hat n ω} = 1 - (P n).real {ω | W n ω ≤ y} := by
      rw [hset]
      exact probReal_compl_eq_one_sub₀
        ((hclt.forall_aemeasurable n).nullMeasurable measurableSet_Iic)
    rw [hcompl, show 1 - (P n).real {ω | W n ω ≤ y} - (1 - cdf (gaussianReal 0 1) y) =
        -((P n).real {ω | W n ω ≤ y} - cdf (gaussianReal 0 1) y) by ring, abs_neg]
    exact le_csSup (hbdd_D n) ⟨y, rfl⟩
  have hS_tend : Tendsto S atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n ↦ le_ciSup_of_le (hbdd_S n) 0 (abs_nonneg _))
      hS_le_D hpolya
  have hq : Tendsto (fun n ↦ 1 - cdf (gaussianReal 0 1)
      ((k_α n - 2 * m n) / (2 * Real.sqrt (m n)))) atTop (𝓝 α) :=
    tendsto_one_sub_cdf_gaussianReal_quantile_eq hm hk herr hz
  have hdiff_abs : Tendsto (fun n ↦ |(P n).real {ω | k_α n < A_hat n ω} -
      (1 - cdf (gaussianReal 0 1) ((k_α n - 2 * m n) / (2 * Real.sqrt (m n))))|)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ le_ciSup (hbdd_S n) (k_α n)) hS_tend
  have hdiff : Tendsto (fun n ↦ (P n).real {ω | k_α n < A_hat n ω} -
      (1 - cdf (gaussianReal 0 1) ((k_α n - 2 * m n) / (2 * Real.sqrt (m n)))))
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hdiff_abs)
  refine ⟨?_, hS_tend⟩
  simpa only [sub_add_cancel, zero_add] using hdiff.add hq

end Papers.arxiv_2603_27718
