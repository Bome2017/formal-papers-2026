module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xijia Liu, "Rethinking Individual Risk and
   Aggregation in Survival Analysis: A Latent Mechanism Framework", arXiv:2603.24276 (v1),
   https://arxiv.org/abs/2603.24276. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.CoxPartialLikelihood
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2603_24276.Representation

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Marginal Cox Proportional Hazards and Mechanism-Level Implications

Formalization of Section 4.1 and Appendix C (`\label{prop:mechanismPH}`) of Xijia Liu
(`arXiv:2603.24276v1`), together with bridges to `ProbabilityTheory.HasProportionalHazards`,
`ProbabilityTheory.coxRelativeRisk`, `ProbabilityTheory.cumHazardFun`, and
`ProbabilityTheory.hazardRate`.

## Main declarations
- `IsCoxProportionalHazards`, `isCoxProportionalHazards_iff_coxRelativeRisk`, `cox_hazard_ratio`,
  `cox_hazard_ratio_eq_coxRelativeRisk`, `cox_ratio_eq_riskSet_mixture_ratio`,
  `observableHazard_eq_of_hasDerivWithinAt`.
- `observableHazard_eq_hazardRate_mul_coxRelativeRisk`,
  `isCoxProportionalHazards_of_hasProportionalHazards`,
  `hasProportionalHazards_of_groupSurvival_eq_rpow`, `hasProportionalHazards_of_cox_groupSurvival`.
- `proportional_hazards_common_shape_of_timeInvariant_weights`,
  `proportional_hazards_common_shape_nonneg`, `proportional_hazards_common_shape_pos`,
  `proportional_hazards_common_shape_of_mechanismAvgHazard`,
  `proportional_hazards_submixture_of_linearIndependent`,
  `individualSurvival_mem_span_of_invertible_prior_weights`,
  `individualHazard_proportional_of_constant_cox_exponent`.

## Source correspondence
- `M0_arXiv_v1_afterSS.tex:643-675`, `1052-1191` (`\label{sec:cox}`, `\label{app:cox-mechanism}`,
  `\label{prop:mechanismPH}`).

## Formalization notes
- `M0_arXiv_v1_afterSS.tex:1083-1170` (`\label{prop:mechanismPH}`): risk-set weights `w_k(t, x)`
  vary with `t`, `x`-variation neither guarantees `K × K` invertibility nor constrains inactive
  components, and positivity `a_k > 0` requires non-vanishing hazards at some `t_k ≥ 0`.
  See `Papers/arxiv_2603_24276/CoxCounterexamples.lean` and `README.md#formalization-notes`.
-/

public section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2603_24276

/-! ### 1. Marginal Cox proportional hazards framework and `CoxPartialLikelihood` bridges -/

section CoxFramework
section CoxSpecVars
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) (T : Ω → ℝ≥0∞)
  (X : Ω → EuclideanSpace ℝ (Fin d)) (h0 : ℝ → ℝ) (β : EuclideanSpace ℝ (Fin d))

/-- Marginal Cox proportional hazards specification `h_obs(t | x) = h₀(t) exp⟨β, x⟩`. -/
def IsCoxProportionalHazards : Prop :=
  ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin d), P (X ⁻¹' {x}) ≠ 0 →
    observableHazard P T X x t = h0 t * Real.exp (inner ℝ β x)

/-- Definitional expansion of `IsCoxProportionalHazards`. -/
theorem isCoxProportionalHazards_def : IsCoxProportionalHazards P T X h0 β =
    (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin d), P (X ⁻¹' {x}) ≠ 0 →
      observableHazard P T X x t = h0 t * Real.exp (inner ℝ β x)) := by rfl

/-- Logical characterization of `IsCoxProportionalHazards`. -/
@[simp] theorem isCoxProportionalHazards_iff : IsCoxProportionalHazards P T X h0 β ↔
    ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin d), P (X ⁻¹' {x}) ≠ 0 →
      observableHazard P T X x t = h0 t * Real.exp (inner ℝ β x) := by rfl

/-- Characterization of `IsCoxProportionalHazards` via `ProbabilityTheory.coxRelativeRisk`. -/
theorem isCoxProportionalHazards_iff_coxRelativeRisk : IsCoxProportionalHazards P T X h0 β ↔
    ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin d), P (X ⁻¹' {x}) ≠ 0 →
      observableHazard P T X x t = h0 t * ProbabilityTheory.coxRelativeRisk β x := by
  simp [isCoxProportionalHazards_iff, ProbabilityTheory.coxRelativeRisk_def]

/-- Cox hazard ratio `h_obs(t | x₁) / h_obs(t | x₂) = exp⟨β, x₁ - x₂⟩` when `h₀(t) ≠ 0`. -/
theorem cox_hazard_ratio (hcox : IsCoxProportionalHazards P T X h0 β) {t : ℝ} (ht : 0 ≤ t)
    (ht0 : h0 t ≠ 0) {x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hx₁ : P (X ⁻¹' {x₁}) ≠ 0)
    (hx₂ : P (X ⁻¹' {x₂}) ≠ 0) :
    observableHazard P T X x₁ t / observableHazard P T X x₂ t =
      Real.exp (inner ℝ β (x₁ - x₂)) := by
  rw [hcox ht x₁ hx₁, hcox ht x₂ hx₂, mul_div_mul_left _ _ ht0, ← Real.exp_sub, ← inner_sub_right]

/-- Cox hazard ratio expressed via `ProbabilityTheory.coxRelativeRisk β (x₁ - x₂)`. -/
theorem cox_hazard_ratio_eq_coxRelativeRisk (hcox : IsCoxProportionalHazards P T X h0 β)
    {t : ℝ} (ht : 0 ≤ t) (ht0 : h0 t ≠ 0) {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    (hx₁ : P (X ⁻¹' {x₁}) ≠ 0) (hx₂ : P (X ⁻¹' {x₂}) ≠ 0) :
    observableHazard P T X x₁ t / observableHazard P T X x₂ t =
      ProbabilityTheory.coxRelativeRisk β (x₁ - x₂) :=
  (cox_hazard_ratio P T X h0 β hcox ht ht0 hx₁ hx₂).trans
    (ProbabilityTheory.coxRelativeRisk_def β (x₁ - x₂)).symm
end CoxSpecVars

/-- Cox hazard ratio expressed as a ratio of survivor-weighted risk-set hazard expectations. -/
theorem cox_ratio_eq_riskSet_mixture_ratio {Ω ΘSpace : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ΘSpace] {d : ℕ} (M : IndividualHazardMechanism Ω ΘSpace) (P : Measure Ω)
    [IsProbabilityMeasure P] {T : Ω → ℝ≥0∞} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hdet : MechanismDeterminesSurvival M T P) (hsuff : MechanismSufficiency M T X P)
    (hX : Measurable X) (h0 : ℝ → ℝ) (β : EuclideanSpace ℝ (Fin d))
    (hcox : IsCoxProportionalHazards P T X h0 β) {t : ℝ} (ht : 0 < t) (ht0 : h0 t ≠ 0)
    (hcont : ∀ θ, ContinuousAt (M.hazard θ) t) {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    (hx₁ : P (X ⁻¹' {x₁}) ≠ 0) (hx₂ : P (X ⁻¹' {x₂}) ≠ 0) {bound₁ bound₂ : ΘSpace → ℝ}
    (hbound₁_int : Integrable bound₁ (condMechanismLaw M X P x₁))
    (hdom₁ : ∀ᶠ u in 𝓝 t, ∀ θ, M.hazard θ u ≤ bound₁ θ)
    (hbound₂_int : Integrable bound₂ (condMechanismLaw M X P x₂))
    (hdom₂ : ∀ᶠ u in 𝓝 t, ∀ θ, M.hazard θ u ≤ bound₂ θ) :
    riskSetHazardExpectation M P T X x₁ t / riskSetHazardExpectation M P T X x₂ t =
      Real.exp (inner ℝ β (x₁ - x₂)) := by
  rw [← observableHazard_eq_riskSetHazardExpectation M P hdet hsuff hX (measurableSet_singleton x₁)
      hx₁ ht hcont hbound₁_int hdom₁,
    ← observableHazard_eq_riskSetHazardExpectation M P hdet hsuff hX (measurableSet_singleton x₂)
      hx₂ ht hcont hbound₂_int hdom₂]
  exact cox_hazard_ratio P T X h0 β hcox ht.le ht0 hx₁ hx₂

/-- Right-derivative evaluation of `observableHazard` from a survival formula on `[0, ∞)`. -/
theorem observableHazard_eq_of_hasDerivWithinAt {Ω XSpace : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : Ω → ℝ≥0∞) (X : Ω → XSpace) (x : XSpace) {t : ℝ} (ht : 0 ≤ t)
    {S : ℝ → ℝ} (hS_pos : S t ≠ 0) {d : ℝ} (hd : HasDerivWithinAt S d (Set.Ici t) t)
    (hev : ∀ ⦃u : ℝ⦄, 0 ≤ u → groupSurvival P T X x u = S u) :
    observableHazard P T X x t = -(d / S t) := by
  have hcongr : Set.EqOn (fun u ↦ Real.log (groupSurvival P T X x u))
      (fun u ↦ Real.log (S u)) (Set.Ici t) := fun u hu ↦ by
    dsimp only; rw [hev (ht.trans hu)]
  rw [observableHazard_def, derivWithin_congr hcongr (hcongr self_mem_Ici),
    (hd.log hS_pos).derivWithin (uniqueDiffWithinAt_Ici t)]

/-- Derivative evaluation of `observableHazard` from a survival formula on `[0, ∞)`. -/
theorem observableHazard_eq_of_eventuallyEq {Ω XSpace : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : Ω → ℝ≥0∞) (X : Ω → XSpace) (x : XSpace) {t : ℝ} (ht : 0 < t)
    {S : ℝ → ℝ} (hS_pos : S t ≠ 0) {d : ℝ} (hd : HasDerivAt S d t)
    (hev : ∀ ⦃u : ℝ⦄, 0 ≤ u → groupSurvival P T X x u = S u) :
    observableHazard P T X x t = -(d / S t) :=
  observableHazard_eq_of_hasDerivWithinAt P T X x ht.le hS_pos hd.hasDerivWithinAt hev

/-- Exponential group survival curves `exp(-(c * exp⟨β, x⟩) * t)` yield
`IsCoxProportionalHazards` with constant baseline `fun _ ↦ c` on `[0, ∞)`. -/
theorem isCoxProportionalHazards_of_exp_groupSurvival {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) {T : Ω → ℝ≥0∞} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (c : ℝ) (β : EuclideanSpace ℝ (Fin d))
    (hS : ∀ x, P (X ⁻¹' {x}) ≠ 0 → ∀ ⦃t : ℝ⦄, 0 ≤ t →
      groupSurvival P T X x t = Real.exp (-(c * Real.exp (inner ℝ β x)) * t)) :
    IsCoxProportionalHazards P T X (fun _ ↦ c) β := fun t ht x hx ↦ by
  let r := c * Real.exp (inner ℝ β x)
  have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-r * u)) (-r * Real.exp (-r * t)) t :=
    ((hasDerivAt_id t).const_mul (-r)).exp.congr_deriv (by simp; ring)
  rw [observableHazard_eq_of_hasDerivWithinAt P T X x ht (S := fun u ↦ Real.exp (-r * u))
    (Real.exp_pos _).ne' hd.hasDerivWithinAt (hS x hx)]
  dsimp only [r]; field_simp [(Real.exp_pos _).ne']

/-- Pointwise bridge from `ProbabilityTheory.HasProportionalHazards` to `observableHazard`:
for all `t ≥ 0`, `observableHazard P T X x t = hazardRate μ₀ t * coxRelativeRisk β x`. -/
theorem observableHazard_eq_hazardRate_mul_coxRelativeRisk {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (P : Measure Ω) [IsFiniteMeasure P] {T : Ω → ℝ≥0∞} {T_real : Ω → ℝ}
    (hT_real : Measurable T_real) (hT_ae : T =ᵐ[P] fun ω ↦ ENNReal.ofReal (T_real ω))
    (X : Ω → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : P (X ⁻¹' {x}) ≠ 0)
    (μ₀ : Measure ℝ) (β : EuclideanSpace ℝ (Fin d))
    (hph : ProbabilityTheory.HasProportionalHazards ((P[|X ⁻¹' {x}]).map T_real) μ₀
      (ProbabilityTheory.coxRelativeRisk β x)) {t : ℝ} (ht : 0 ≤ t) :
    observableHazard P T X x t =
      ProbabilityTheory.hazardRate μ₀ t * ProbabilityTheory.coxRelativeRisk β x := by
  have hT_ae_x : T =ᵐ[P[|X ⁻¹' {x}]] fun ω ↦ ENNReal.ofReal (T_real ω) :=
    ae_iff.mpr (cond_absolutelyContinuous (ae_iff.mp hT_ae))
  let r := ProbabilityTheory.coxRelativeRisk β x
  have hr_pos : 0 < r := ProbabilityTheory.coxRelativeRisk_pos β x
  have hcongr : Set.EqOn (fun u ↦ Real.log (groupSurvival P T X x u))
      (fun u ↦ -(r * ProbabilityTheory.cumHazardFun μ₀ u)) (Set.Ici t) := fun u hu ↦ by
    have hset : {ω | ENNReal.ofReal u < T ω} =ᵐ[P[|X ⁻¹' {x}]]
        {ω | ENNReal.ofReal u < ENNReal.ofReal (T_real ω)} :=
      hT_ae_x.mono fun _ hω ↦ by simp [hω]
    dsimp only
    rw [groupSurvival_def, measureReal_def, measure_congr hset, ← measureReal_def,
      ← groupSurvival_def, groupSurvival_ofReal_eq_survivalFun P hT_real hx (ht.trans hu),
      ← neg_neg (Real.log _), ← ProbabilityTheory.cumHazardFun_def, hph.cumHazardFun_eq u]
  rw [observableHazard_def, derivWithin_congr hcongr (hcongr self_mem_Ici),
    ProbabilityTheory.hazardRate_def]
  by_cases hd : DifferentiableWithinAt ℝ (ProbabilityTheory.cumHazardFun μ₀) (Set.Ici t) t
  · have hdn : derivWithin (fun u ↦ -(r * ProbabilityTheory.cumHazardFun μ₀ u)) (Set.Ici t) t =
        -(r * derivWithin (ProbabilityTheory.cumHazardFun μ₀) (Set.Ici t) t) :=
      ((hd.hasDerivWithinAt.const_mul r).neg).derivWithin (uniqueDiffWithinAt_Ici t)
    rw [hdn, neg_neg, mul_comm]
  · have hd' : ¬ DifferentiableWithinAt ℝ
        (fun u ↦ -(r * ProbabilityTheory.cumHazardFun μ₀ u)) (Set.Ici t) t := by
      intro h; apply hd
      exact (h.neg.const_mul r⁻¹).congr
        (fun u _ ↦ by simp [inv_mul_cancel_left₀ hr_pos.ne'])
        (by simp [inv_mul_cancel_left₀ hr_pos.ne'])
    rw [derivWithin_zero_of_not_differentiableWithinAt hd,
      derivWithin_zero_of_not_differentiableWithinAt hd', neg_zero, zero_mul]

/-- Global bridge from `ProbabilityTheory.HasProportionalHazards` across all positive-probability
covariate fibers to `IsCoxProportionalHazards` with baseline `ProbabilityTheory.hazardRate μ₀`. -/
theorem isCoxProportionalHazards_of_hasProportionalHazards {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (P : Measure Ω) [IsFiniteMeasure P] {T : Ω → ℝ≥0∞} {T_real : Ω → ℝ}
    (hT_real : Measurable T_real) (hT_ae : T =ᵐ[P] fun ω ↦ ENNReal.ofReal (T_real ω))
    (X : Ω → EuclideanSpace ℝ (Fin d)) (μ₀ : Measure ℝ) (β : EuclideanSpace ℝ (Fin d))
    (hph : ∀ x : EuclideanSpace ℝ (Fin d), P (X ⁻¹' {x}) ≠ 0 →
      ProbabilityTheory.HasProportionalHazards ((P[|X ⁻¹' {x}]).map T_real) μ₀
        (ProbabilityTheory.coxRelativeRisk β x)) :
    IsCoxProportionalHazards P T X (ProbabilityTheory.hazardRate μ₀) β := fun _ ht x hx ↦ by
  rw [observableHazard_eq_hazardRate_mul_coxRelativeRisk P hT_real hT_ae X hx μ₀ β (hph x hx) ht,
    ProbabilityTheory.coxRelativeRisk_def]

/-- Power-law survival identity on `[0, ∞)` together with `MechanismDeterminesSurvival` yields
`ProbabilityTheory.HasProportionalHazards ((P[|X ⁻¹' {x}]).map T_real) μ₀ (coxRelativeRisk β x)`. -/
theorem hasProportionalHazards_of_groupSurvival_eq_rpow {Ω ΘSpace : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ΘSpace] {d : ℕ} (M : IndividualHazardMechanism Ω ΘSpace) (P : Measure Ω)
    [IsProbabilityMeasure P] {T : Ω → ℝ≥0∞} (hdet : MechanismDeterminesSurvival M T P)
    {T_real : Ω → ℝ} (hT_real : Measurable T_real)
    (hT_ae : T =ᵐ[P] fun ω ↦ ENNReal.ofReal (T_real ω)) (X : Ω → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : P (X ⁻¹' {x}) ≠ 0) (μ₀ : Measure ℝ)
    [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Set.Iio 0) = 0) (β : EuclideanSpace ℝ (Fin d))
    (hpow : ∀ ⦃t : ℝ⦄, 0 ≤ t → groupSurvival P T X x t =
      ProbabilityTheory.survivalFun μ₀ t ^ ProbabilityTheory.coxRelativeRisk β x) :
    ProbabilityTheory.HasProportionalHazards ((P[|X ⁻¹' {x}]).map T_real) μ₀
      (ProbabilityTheory.coxRelativeRisk β x) := by
  rw [ProbabilityTheory.hasProportionalHazards_iff]
  refine ⟨ProbabilityTheory.coxRelativeRisk_pos β x, fun t ↦ ?_⟩
  have hzP : P {ω | T ω = 0} = 0 := by simpa using measure_eq_ofReal_zero M P hdet le_rfl
  have hT_ne_P : ∀ᵐ ω ∂P, T ω ≠ 0 := ae_iff.mpr (by simpa using hzP)
  have hT_pos_P : ∀ᵐ ω ∂P, 0 < T_real ω :=
    (hT_ae.and hT_ne_P).mono fun ω ⟨h1, h2⟩ ↦ by
      dsimp only at h1
      have hne : ENNReal.ofReal (T_real ω) ≠ 0 := by rw [← h1]; exact h2
      exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hne)
  have hT_pos_Px : ∀ᵐ ω ∂(P[|X ⁻¹' {x}]), 0 < T_real ω :=
    ae_iff.mpr (cond_absolutelyContinuous (ae_iff.mp hT_pos_P))
  have hT_ae_x : T =ᵐ[P[|X ⁻¹' {x}]] fun ω ↦ ENNReal.ofReal (T_real ω) :=
    ae_iff.mpr (cond_absolutelyContinuous (ae_iff.mp hT_ae))
  have _ := cond_isProbabilityMeasure hx
  have _ : IsProbabilityMeasure ((P[|X ⁻¹' {x}]).map T_real) :=
    (Measure.isProbabilityMeasure_map_iff hT_real.aemeasurable).mpr inferInstance
  by_cases ht : 0 ≤ t
  · have hset : {ω | ENNReal.ofReal t < T ω} =ᵐ[P[|X ⁻¹' {x}]]
        {ω | ENNReal.ofReal t < ENNReal.ofReal (T_real ω)} :=
      hT_ae_x.mono fun _ hω ↦ by simp [hω]
    rw [← groupSurvival_ofReal_eq_survivalFun P hT_real hx ht, groupSurvival_def, measureReal_def,
      ← measure_congr hset, ← measureReal_def, ← groupSurvival_def, hpow ht]
  · have ht' : t < 0 := not_le.mp ht
    have hIic_x : ((P[|X ⁻¹' {x}]).map T_real) (Set.Iic t) = 0 := by
      rw [Measure.map_apply hT_real measurableSet_Iic]
      exact measure_mono_null (fun ω (hω : T_real ω ≤ t) ↦ not_lt.mpr (hω.trans ht'.le)) hT_pos_Px
    have hIic_0 : μ₀ (Set.Iic t) = 0 :=
      le_antisymm ((measure_mono (Set.Iic_subset_Iio.mpr ht')).trans_eq hμ₀) zero_le
    rw [ProbabilityTheory.survivalFun_eq_one_of_measure_Iic_eq_zero hIic_x,
      ProbabilityTheory.survivalFun_eq_one_of_measure_Iic_eq_zero hIic_0, Real.one_rpow]

/-- Converse bridge: under `IsCoxProportionalHazards P T X h0 β`, differentiability of `S(· | x)`
on `(0, ∞)`, local integrability of `h0`, and matching baseline survival `μ₀`, the conditional event
time satisfies `HasProportionalHazards ((P[|X ⁻¹' {x}]).map T_real) μ₀ (coxRelativeRisk β x)`. -/
theorem hasProportionalHazards_of_cox_groupSurvival {Ω ΘSpace : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ΘSpace] {d : ℕ} (M : IndividualHazardMechanism Ω ΘSpace) (P : Measure Ω)
    [IsProbabilityMeasure P] {T : Ω → ℝ≥0∞} (hdet : MechanismDeterminesSurvival M T P)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (hsuff : MechanismSufficiency M T X P)
    (hX : Measurable X) {T_real : Ω → ℝ}
    (hT_real : Measurable T_real) (hT_ae : T =ᵐ[P] fun ω ↦ ENNReal.ofReal (T_real ω))
    {x : EuclideanSpace ℝ (Fin d)} (hx : P (X ⁻¹' {x}) ≠ 0) {h0 : ℝ → ℝ}
    (β : EuclideanSpace ℝ (Fin d)) (hcox : IsCoxProportionalHazards P T X h0 β)
    (hdiff : ∀ ⦃t : ℝ⦄, 0 < t → DifferentiableAt ℝ (groupSurvival P T X x) t)
    (hh0_int : ∀ ⦃t : ℝ⦄, 0 ≤ t → IntervalIntegrable h0 volume 0 t)
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (hμ₀_neg : μ₀ (Set.Iio 0) = 0)
    (hμ₀_surv : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      ProbabilityTheory.survivalFun μ₀ t = Real.exp (-∫ u in (0 : ℝ)..t, h0 u)) :
    ProbabilityTheory.HasProportionalHazards ((P[|X ⁻¹' {x}]).map T_real) μ₀
      (ProbabilityTheory.coxRelativeRisk β x) := by
  refine hasProportionalHazards_of_groupSurvival_eq_rpow M P hdet hT_real hT_ae X hx μ₀ hμ₀_neg β
    fun t ht ↦ ?_
  have _ := isProbabilityMeasure_condMechanismLaw M X P hx
  have hx_meas : MeasurableSet ({x} : Set (EuclideanSpace ℝ (Fin d))) := measurableSet_singleton x
  let F : ℝ → ℝ := fun u ↦ ∫ θ, M.individualSurvival θ u ∂(condMechanismLaw M X P x)
  have hF_eq : ∀ ⦃u : ℝ⦄, 0 ≤ u → groupSurvival P T X x u = F u := fun u hu ↦
    groupSurvival_eq_integral_condMechanismLaw M P hdet hsuff hX hx_meas hx hu
  have hF0 : F 0 = 1 := by
    simp [F, IndividualHazardMechanism.individualSurvival_zero]
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [hF_eq le_rfl, hF0, hμ₀_surv le_rfl]; simp
  · have hF_cont : Continuous F := continuous_of_dominated
      (fun u ↦ (M.measurable_individualSurvival u).aestronglyMeasurable)
      (fun u ↦ Eventually.of_forall fun θ ↦ (Real.norm_of_nonneg
        (M.individualSurvival_pos θ u).le).trans_le (M.individualSurvival_le_one θ u))
      (integrable_const 1)
      (Eventually.of_forall fun θ ↦ M.continuous_individualSurvival θ)
    let r : ℝ := ProbabilityTheory.coxRelativeRisk β x
    let f : ℝ → ℝ := fun u ↦ -(h0 u * r)
    have hf_int : IntervalIntegrable f volume 0 t :=
      ((hh0_int ht_pos.le).mul_const r).neg
    let ε : ℕ → ℝ := fun n ↦ t / ((n : ℝ) + 2)
    have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ div_pos ht_pos (by positivity)
    have hε_lt : ∀ n : ℕ, ε n < t := fun n ↦
      div_lt_self ht_pos (by linarith : (1 : ℝ) < (n : ℝ) + 2)
    have hε_lim : Tendsto ε atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hFTC (n : ℕ) : Real.log (groupSurvival P T X x t) - ∫ u in (0 : ℝ)..t, f u =
        Real.log (F (ε n)) - ∫ u in (0 : ℝ)..(ε n), f u := by
      have hderiv : ∀ u ∈ Set.uIcc (ε n) t,
          HasDerivAt (fun s ↦ Real.log (groupSurvival P T X x s)) (f u) u := fun u hu ↦ by
        rw [Set.uIcc_of_le (hε_lt n).le] at hu
        have hu_pos : 0 < u := (hε_pos n).trans_le hu.1
        have hS_pos := (groupSurvival_pos M P hdet hsuff hX hx_meas hx hu_pos.le).ne'
        have hlog := (hdiff hu_pos).hasDerivAt.log hS_pos
        have hneg : deriv (fun s ↦ Real.log (groupSurvival P T X x s)) u = f u := by
          have hcoxu := hcox hu_pos.le x hx
          rw [observableHazard_def,
            hlog.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici u), ← hlog.deriv] at hcoxu
          rw [← neg_neg (deriv _ u), hcoxu]
          simp [f, r, ProbabilityTheory.coxRelativeRisk_def]
        exact hneg ▸ hlog.deriv ▸ hlog
      have hint_sub : IntervalIntegrable f volume (ε n) t :=
        hf_int.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (hε_pos n).le (hε_lt n).le)
          right_mem_uIcc)
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_sub
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hf_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le (hε_pos n).le
          (hε_lt n).le)))
        hint_sub
      rw [← hF_eq (hε_pos n).le]; linarith
    have hlog_lim : Tendsto (fun n : ℕ ↦ Real.log (F (ε n))) atTop (𝓝 0) := by
      have hc := (Real.continuousAt_log (by rw [hF0]; exact one_ne_zero)).tendsto.comp
        (hF_cont.continuousAt.tendsto.comp hε_lim)
      rw [hF0, Real.log_one] at hc
      exact hc
    have hint_lim : Tendsto (fun n : ℕ ↦ ∫ u in (0 : ℝ)..(ε n), f u) atTop (𝓝 0) := by
      have hcont_prim : ContinuousOn (fun u ↦ ∫ s in (0 : ℝ)..u, f s) (Set.uIcc 0 t) :=
        intervalIntegral.continuousOn_primitive_interval' hf_int left_mem_uIcc
      have hc0 : ContinuousWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, f s) (Set.uIcc 0 t) 0 :=
        hcont_prim 0 left_mem_uIcc
      have h0 := hc0.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
          (Eventually.of_forall fun n ↦ by
            rw [Set.uIcc_of_le ht_pos.le]; exact ⟨(hε_pos n).le, (hε_lt n).le⟩))
      rw [intervalIntegral.integral_same] at h0
      exact h0
    have hconst_lim := hlog_lim.sub hint_lim
    rw [sub_zero] at hconst_lim
    simp_rw [← hFTC] at hconst_lim
    have hlogS : Real.log (groupSurvival P T X x t) = -(r * ∫ u in (0 : ℝ)..t, h0 u) := by
      have h0 : Real.log (groupSurvival P T X x t) - ∫ u in (0 : ℝ)..t, f u = 0 :=
        tendsto_nhds_unique tendsto_const_nhds hconst_lim
      rw [sub_eq_zero] at h0
      rw [h0]
      simp [f, intervalIntegral.integral_neg, intervalIntegral.integral_mul_const, mul_comm]
    rw [← Real.exp_log (groupSurvival_pos M P hdet hsuff hX hx_meas hx ht_pos.le), hlogS,
      hμ₀_surv ht_pos.le, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1; ring
end CoxFramework

/-! ### 2. Repaired common-shape and survival-span theorems (`\label{prop:mechanismPH}`) -/

section AppendixCGeneral
section CommonShapeVars
variable {d K : ℕ} (h : Fin K → ℝ → ℝ) (h0 : ℝ → ℝ) (β : EuclideanSpace ℝ (Fin d))
  (x : Fin K → EuclideanSpace ℝ (Fin d)) (W : Matrix (Fin K) (Fin K) ℝ) (hW : IsUnit W.det)
  (h_eq : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ j : Fin K,
    (∑ k : Fin K, W j k * h k t) = h0 t * Real.exp (inner ℝ β (x j)))
include hW h_eq

/-- Under a time-invariant invertible weight matrix `W`, proportional hazards implies all individual
hazards share the baseline shape: `h k t = (W⁻¹ c)_k * h₀ t` for all `k` and `t ≥ 0`. -/
theorem proportional_hazards_common_shape_of_timeInvariant_weights :
    let a : Fin K → ℝ := Matrix.mulVec W⁻¹ (fun j ↦ Real.exp (inner ℝ β (x j)))
    ∀ (k : Fin K) ⦃t : ℝ⦄, 0 ≤ t → h k t = a k * h0 t := by
  intro a k t ht
  have hmul := congrArg (fun v ↦ Matrix.mulVec W⁻¹ v) (show Matrix.mulVec W (fun i ↦ h i t) =
      h0 t • (fun j ↦ Real.exp (inner ℝ β (x j))) by
    ext j; simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using h_eq ht j)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul W hW, Matrix.one_mulVec,
    Matrix.mulVec_smul] at hmul
  simpa [a, smul_eq_mul, mul_comm] using congrFun hmul k

/-- Nonnegativity of `(W⁻¹ c)_k` when individual hazards are nonnegative and `h₀(t₀) > 0`. -/
theorem proportional_hazards_common_shape_nonneg
    (hh_nonneg : ∀ (k : Fin K) ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ h k t)
    (h0_pos : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ 0 < h0 t₀) :
    ∀ k : Fin K, 0 ≤ Matrix.mulVec W⁻¹ (fun j ↦ Real.exp (inner ℝ β (x j))) k := by
  obtain ⟨t₀, ht₀, h0t₀⟩ := h0_pos; intro k; exact nonneg_of_mul_nonneg_left
    (proportional_hazards_common_shape_of_timeInvariant_weights h h0 β x W hW h_eq k ht₀ ▸
      hh_nonneg k ht₀) h0t₀

/-- Strict positivity of `(W⁻¹ c)_k` when each `h_k` is positive at some `t_k ≥ 0` with
`h₀(t_k) > 0`. -/
theorem proportional_hazards_common_shape_pos
    (hk_pos : ∀ k : Fin K, ∃ tₖ : ℝ, 0 ≤ tₖ ∧ 0 < h0 tₖ ∧ 0 < h k tₖ) :
    ∀ k : Fin K, 0 < Matrix.mulVec W⁻¹ (fun j ↦ Real.exp (inner ℝ β (x j))) k := by
  intro k; obtain ⟨tₖ, htₖ, h0tₖ, hktₖ⟩ := hk_pos k; exact pos_of_mul_pos_left
    (proportional_hazards_common_shape_of_timeInvariant_weights h h0 β x W hW h_eq k htₖ ▸ hktₖ)
    h0tₖ.le
end CommonShapeVars

/-- Specialization to `IndividualHazardMechanism` via `mechanismAvgHazard`. -/
theorem proportional_hazards_common_shape_of_mechanismAvgHazard {Ω : Type*} [MeasurableSpace Ω]
    {d K : ℕ} (M : IndividualHazardMechanism Ω (Fin K)) (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → EuclideanSpace ℝ (Fin d)) (h0 : ℝ → ℝ) (β : EuclideanSpace ℝ (Fin d))
    (x : Fin K → EuclideanSpace ℝ (Fin d)) (hx : ∀ j : Fin K, P (X ⁻¹' {x j}) ≠ 0)
    (hW : IsUnit (Matrix.of (fun j k : Fin K ↦ (condMechanismLaw M X P (x j)).real {k})).det)
    (havg : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ j : Fin K,
      mechanismAvgHazard M P X (x j) t = h0 t * Real.exp (inner ℝ β (x j))) :
    let W : Matrix (Fin K) (Fin K) ℝ :=
      Matrix.of (fun j k : Fin K ↦ (condMechanismLaw M X P (x j)).real {k})
    let a : Fin K → ℝ := Matrix.mulVec W⁻¹ (fun j ↦ Real.exp (inner ℝ β (x j)))
    ∀ (k : Fin K) ⦃t : ℝ⦄, 0 ≤ t → M.hazard k t = a k * h0 t := by
  intro W a k t ht
  refine proportional_hazards_common_shape_of_timeInvariant_weights M.hazard h0 β x W hW
    (fun s hs j ↦ ?_) k ht
  have hprob := isProbabilityMeasure_condMechanismLaw M X P (hx j)
  rw [← show mechanismAvgHazard M P X (x j) s = ∑ r : Fin K, W j r * M.hazard r s by
    rw [mechanismAvgHazard_def, integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [smul_eq_mul]; rfl]
  exact havg hs j

/-- Effective `m`-component submixture reduction under linearly independent rows and vanishing
weights outside the active `m`-element support `active`. -/
theorem proportional_hazards_submixture_of_linearIndependent {d K R m : ℕ}
    (w : Fin R → Fin K → ℝ) (h : Fin K → ℝ → ℝ) (h0 : ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin d)) (x : Fin R → EuclideanSpace ℝ (Fin d))
    (active : Fin m → Fin K) (hactive : Function.Injective active) (row : Fin m → Fin R)
    (hsupp : ∀ (j : Fin m) (k : Fin K), k ∉ Set.range active → w (row j) k = 0)
    (hli : LinearIndependent ℝ (fun j : Fin m ↦ fun l : Fin m ↦ w (row j) (active l)))
    (h_eq : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ j : Fin m,
      (∑ k : Fin K, w (row j) k * h k t) = h0 t * Real.exp (inner ℝ β (x (row j)))) :
    let W_sub : Matrix (Fin m) (Fin m) ℝ := Matrix.of (fun j l : Fin m ↦ w (row j) (active l))
    let a_sub : Fin m → ℝ := Matrix.mulVec W_sub⁻¹ (fun j ↦ Real.exp (inner ℝ β (x (row j))))
    IsUnit W_sub.det ∧ ∀ (l : Fin m) ⦃t : ℝ⦄, 0 ≤ t → h (active l) t = a_sub l * h0 t := by
  intro W_sub a_sub
  have hdet_unit : IsUnit W_sub.det := by
    rw [isUnit_iff_ne_zero]; intro hdet0
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
      (by simpa [Matrix.det_transpose] using hdet0 : W_sub.transpose.det = 0)
    exact hv_ne (funext ((Fintype.linearIndependent_iff.mp hli) v (by
      ext l; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, Matrix.mulVec,
        dotProduct, W_sub] using congrFun hv_zero l)))
  refine ⟨hdet_unit, proportional_hazards_common_shape_of_timeInvariant_weights
    (fun l t ↦ h (active l) t) h0 β (fun j ↦ x (row j)) W_sub hdet_unit fun t ht j ↦ ?_⟩
  rw [show (∑ l : Fin m, W_sub j l * h (active l) t) =
      ∑ k ∈ Finset.univ.image active, w (row j) k * h k t by
      rw [Finset.sum_image fun _ _ _ _ hab ↦ hactive hab]; rfl,
    Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
      rw [hsupp j k (fun ⟨l, hl⟩ ↦ hk (hl ▸ Finset.mem_image_of_mem _ (Finset.mem_univ l))),
        zero_mul]]
  exact h_eq ht j

section SurvivalSpanVars
variable {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ}
  (M : IndividualHazardMechanism Ω (Fin K)) (P : Measure Ω) [IsProbabilityMeasure P]
  {T : Ω → ℝ≥0∞} {X : Ω → EuclideanSpace ℝ (Fin d)}
  (hdet : MechanismDeterminesSurvival M T P) (hsuff : MechanismSufficiency M T X P)
  (hX : Measurable X) (x : Fin K → EuclideanSpace ℝ (Fin d))
  (hx : ∀ j : Fin K, P (X ⁻¹' {x j}) ≠ 0)
  (hW : IsUnit (Matrix.of (fun j k : Fin K ↦ (condMechanismLaw M X P (x j)).real {k})).det)
  (H0 : ℝ → ℝ) (β : EuclideanSpace ℝ (Fin d))
  (hS : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ j : Fin K,
    groupSurvival P T X (x j) t = Real.exp (-H0 t * Real.exp (inner ℝ β (x j))))
include hdet hsuff hX hx hW hS

/-- Under an invertible prior weight matrix `W` and Cox group survivals
`exp(-H₀(t) exp⟨β, x_j⟩)`, each `S_k` lies in the span `{t ↦ exp(-H₀(t) exp⟨β, x_j⟩)}`. -/
theorem individualSurvival_mem_span_of_invertible_prior_weights :
    let W : Matrix (Fin K) (Fin K) ℝ :=
      Matrix.of (fun j k : Fin K ↦ (condMechanismLaw M X P (x j)).real {k})
    ∀ (k : Fin K) ⦃t : ℝ⦄, 0 ≤ t →
      M.individualSurvival k t =
        ∑ j : Fin K, W⁻¹ k j * Real.exp (-H0 t * Real.exp (inner ℝ β (x j))) := by
  intro W k t ht
  have hmul := congrArg (fun v ↦ Matrix.mulVec W⁻¹ v)
    (show Matrix.mulVec W (fun i ↦ M.individualSurvival i t) =
        fun j ↦ Real.exp (-H0 t * Real.exp (inner ℝ β (x j))) by
      ext j; have hprob := isProbabilityMeasure_condMechanismLaw M X P (hx j)
      rw [Matrix.mulVec, dotProduct, ← hS ht j, groupSurvival_eq_integral_condMechanismLaw M P hdet
        hsuff hX (measurableSet_singleton (x j)) (hx j) ht, integral_fintype Integrable.of_finite]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [smul_eq_mul]; rfl)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul W hW, Matrix.one_mulVec] at hmul
  exact congrFun hmul k

/-- Constant-exponent specialization at the survival level: if `⟨β, x_j⟩ = c` across an
invertible prior group, every right-continuous `M.hazard k` equals `exp c * h₀(t)` for `t ≥ 0`. -/
theorem individualHazard_proportional_of_constant_cox_exponent (h0 : ℝ → ℝ) (c : ℝ)
    (hc : ∀ j : Fin K, inner ℝ β (x j) = c)
    (hH0 : ∀ ⦃t : ℝ⦄, 0 ≤ t → HasDerivWithinAt H0 (h0 t) (Set.Ici t) t)
    (hcont : ∀ k : Fin K, ∀ ⦃t : ℝ⦄, 0 ≤ t → ContinuousWithinAt (M.hazard k) (Set.Ici t) t) :
    ∀ (k : Fin K) ⦃t : ℝ⦄, 0 ≤ t → M.hazard k t = Real.exp c * h0 t := by
  set W : Matrix (Fin K) (Fin K) ℝ :=
    Matrix.of (fun j k : Fin K ↦ (condMechanismLaw M X P (x j)).real {k})
  have hrow : Matrix.mulVec W (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
    ext j; have hprob := isProbabilityMeasure_condMechanismLaw M X P (hx j)
    simp [Matrix.mulVec, dotProduct, W]
  have hinv_row : Matrix.mulVec W⁻¹ (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
    have hmul := congrArg (fun v ↦ Matrix.mulVec W⁻¹ v) hrow
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul W hW, Matrix.one_mulVec] at hmul
    exact hmul.symm
  intro k t ht
  have hsurv : ∀ u ∈ Set.Ici t,
      M.individualSurvival k u = Real.exp (-H0 u * Real.exp c) := fun u hu ↦ by
    rw [individualSurvival_mem_span_of_invertible_prior_weights M P hdet hsuff hX x hx hW H0 β hS
      k (ht.trans hu)]
    simp_rw [hc, ← Finset.sum_mul]
    rw [show (∑ j : Fin K, W⁻¹ k j) = Matrix.mulVec W⁻¹ (fun _ ↦ (1 : ℝ)) k by
      simp [Matrix.mulVec, dotProduct], hinv_row, one_mul]
  have hd := congrArg (· 1) ((uniqueDiffWithinAt_Ici t).eq
    ((M.hasDerivWithinAt_individualSurvival_Ici k ht (hcont k ht)).congr
      (fun u hu ↦ (hsurv u hu).symm) (hsurv t self_mem_Ici).symm)
    ((((hH0 ht).neg.mul_const (Real.exp c)).exp).congr_deriv (by simp; ring) :
      HasDerivWithinAt (fun u ↦ Real.exp (-H0 u * Real.exp c))
        (-(Real.exp c * h0 t) * Real.exp (-H0 t * Real.exp c)) (Set.Ici t) t))
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, hsurv t self_mem_Ici] at hd
  linarith [mul_right_cancel₀ (Real.exp_pos (-H0 t * Real.exp c)).ne' hd]
end SurvivalSpanVars
end AppendixCGeneral

end Papers.arxiv_2603_24276
