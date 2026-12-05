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

public import Papers.arxiv_2603_27718.CoxScoreMartingale
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Truncated Cox Score Martingale Summand and Exact Moment Identities

This module defines the truncated single-subject Cox score martingale summand `coxMartingaleTerm`
and centered risk-set deviation kernel `coxCenteredRiskKernel`, and proves the exact zero-mean
property `integral_coxMartingaleTerm_eq_zero`, the truncated Fisher information second-moment
identity `integral_sq_coxMartingaleTerm_eq`, and convergence to `coxAsympInfo` as `τ → ∞`
(`tendsto_integral_sq_coxMartingaleTerm_atTop`) for Section 7 (`secSynthetic`, `examplePH`,
`eqPartialLik`, `inducedRepl20261115.tex`, lines 682–716; note line 711 prints product index `l`
with `\mathscr{R}_j`) of H. S. Battey and N. Reid, *Induced replication and the assessment of
models* (`arXiv:2603.27718v3`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.27718».coxMartingaleTerm`: single-subject asymptotic Cox score summand
  `M_τ(e, z) = 1_{0 ≤ e ≤ τ} (⟨v, z⟩ - z̄(e, β*)) - ∫_0^{min e τ} r(z) (⟨v, z⟩ - z̄(x, β*)) dx`.
* `Papers.«arxiv-2603.27718».coxCenteredRiskKernel`: centered risk-set deviation kernel
  `K_τ(x; e, z) = 1_{0 ≤ x ≤ τ ∧ x ≤ e} r(z) (⟨v, z⟩ - z̄(x, β*))`.
* `Papers.«arxiv-2603.27718».integral_coxMartingaleTerm_eq_zero`,
  `integral_sq_coxMartingaleTerm_eq`, `tendsto_integral_sq_coxMartingaleTerm_atTop`:
  exact zero mean, truncated Fisher information second moment, and `τ → ∞` variance convergence.
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

section CoxScoreKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Centered single-subject asymptotic Cox score martingale on `[0, τ]`:
`M_τ(e, z) = 1_{0 ≤ e ≤ τ} (⟨v, z⟩ - z̄(e, β*)) - ∫_0^{min e τ} r(z) (⟨v, z⟩ - z̄(x, β*)) dx`. -/
noncomputable def coxMartingaleTerm (μ_Z : Measure E) (β_star v : E) (τ : ℝ) (p : ℝ × E) : ℝ :=
  let m := coxAsympMean μ_Z β_star β_star v
  (if 0 ≤ p.1 ∧ p.1 ≤ τ then inner ℝ v p.2 - m p.1 else 0) -
    ∫ x in Ioc (0 : ℝ) (min p.1 τ), coxRelativeRisk β_star p.2 * (inner ℝ v p.2 - m x)

theorem coxMartingaleTerm_def (μ_Z : Measure E) (β_star v : E) (τ : ℝ) (p : ℝ × E) :
    coxMartingaleTerm μ_Z β_star v τ p =
      (if 0 ≤ p.1 ∧ p.1 ≤ τ then inner ℝ v p.2 - coxAsympMean μ_Z β_star β_star v p.1 else 0) -
        ∫ x in Ioc (0 : ℝ) (min p.1 τ),
          coxRelativeRisk β_star p.2 * (inner ℝ v p.2 - coxAsympMean μ_Z β_star β_star v x) := by
  rfl

/-- Centered risk-set deviation kernel evaluated at failure time `x` and subject `(e, z)`:
`K_τ(x; e, z) = 1_{0 ≤ x ≤ τ ∧ x ≤ e} r(z) (⟨v, z⟩ - z̄(x, β*))`. -/
noncomputable def coxCenteredRiskKernel (μ_Z : Measure E) (β_star v : E) (τ x : ℝ) (p : ℝ × E) :
    ℝ :=
  if 0 ≤ x ∧ x ≤ τ ∧ x ≤ p.1 then
    coxRelativeRisk β_star p.2 * (inner ℝ v p.2 - coxAsympMean μ_Z β_star β_star v x)
  else 0

theorem coxCenteredRiskKernel_def (μ_Z : Measure E) (β_star v : E) (τ x : ℝ) (p : ℝ × E) :
    coxCenteredRiskKernel μ_Z β_star v τ x p =
      if 0 ≤ x ∧ x ≤ τ ∧ x ≤ p.1 then
        coxRelativeRisk β_star p.2 * (inner ℝ v p.2 - coxAsympMean μ_Z β_star β_star v x)
      else 0 := by rfl

/-- Truncated martingale compensator integral subtracted in `coxMartingaleTerm`. -/
noncomputable def coxCompensator (μ_Z : Measure E) (β_star v : E) (τ : ℝ) (p : ℝ × E) :
    ℝ :=
  ∫ x in Ioc (0 : ℝ) (min p.1 τ),
    coxRelativeRisk β_star p.2 * (inner ℝ v p.2 - coxAsympMean μ_Z β_star β_star v x)

theorem coxCompensator_def (μ_Z : Measure E) (β_star v : E) (τ : ℝ) (p : ℝ × E) :
    coxCompensator μ_Z β_star v τ p =
      ∫ x in Ioc (0 : ℝ) (min p.1 τ),
        coxRelativeRisk β_star p.2 * (inner ℝ v p.2 - coxAsympMean μ_Z β_star β_star v x) := by
  rfl

lemma isProb_snd_of_isCoxPHLaw {μ : Measure (ℝ × E)} {μ₀ : Measure ℝ}
    {β_star : E} (hph : IsCoxPHLaw μ μ₀ β_star) : IsProbabilityMeasure (μ.map Prod.snd) :=
  (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr
    ((isCoxPHLaw_def μ μ₀ β_star).mp hph).1

variable [OpensMeasurableSpace E]

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
lemma coxRelativeRisk_le_exp_of_norm_le (β z : E) {C : ℝ} (hz : ‖z‖ ≤ C) :
    coxRelativeRisk β z ≤ Real.exp (‖β‖ * C) := by
  rw [coxRelativeRisk_def, Real.exp_le_exp]
  exact (real_inner_le_norm β z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg β))

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
lemma exp_neg_le_coxRelativeRisk_of_norm_le (β z : E) {C : ℝ} (hz : ‖z‖ ≤ C) :
    Real.exp (-(‖β‖ * C)) ≤ coxRelativeRisk β z := by
  rw [coxRelativeRisk_def, Real.exp_le_exp]
  linarith [(abs_le.mp ((abs_real_inner_le_norm β z).trans
    (mul_le_mul_of_nonneg_left hz (norm_nonneg β)))).1]

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
lemma coxWeightedMean_abs_le {b : ℕ} {e : Fin b → ℝ} {z : Fin b → E} {C : ℝ}
    (hz : ∀ j, ‖z j‖ ≤ C) (β_star v : E) (i : Fin b) :
    |coxWeightedMean (fun j ↦ coxRelativeRisk β_star (z j))
        (fun j ↦ inner ℝ (z j) v) e i| ≤ ‖v‖ * C := by
  rw [coxWeightedMean_apply]
  have hden : 0 < ∑ j ∈ coxRiskSet e i, coxRelativeRisk β_star (z j) :=
    Finset.sum_pos (fun j _ ↦ coxRelativeRisk_pos β_star (z j)) ⟨i, by simp [mem_coxRiskSet_iff]⟩
  rw [abs_div, abs_of_pos hden, div_le_iff₀ hden, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_of_pos (coxRelativeRisk_pos β_star (z j)), mul_comm (‖v‖ * C), real_inner_comm]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm v (z j)).trans
    (mul_le_mul_of_nonneg_left (hz j) (norm_nonneg v))) (coxRelativeRisk_pos β_star (z j)).le

lemma continuous_coxAsympMean_max {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star β v : E) :
    Continuous (fun x : ℝ ↦ coxAsympMean μ_Z β_star β v (max x 0)) := by
  have hc : ContinuousOn (coxAsympMean μ_Z β_star β v) (Ici 0) := by
    have heq : coxAsympMean μ_Z β_star β v =
        fun x ↦ coxAsympRiskOne μ_Z β_star β v x / coxAsympRiskZero μ_Z β_star β x :=
      funext fun x ↦ coxAsympMean_def μ_Z β_star β v x
    rw [heq]; exact (continuous_coxAsympRiskOne hC β_star β v).div
      (continuous_coxAsympRiskZero hC β_star β)
      fun x hx ↦ (coxAsympRiskZero_pos_of_nonneg hC β_star β hx).2.ne'
  exact hc.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x 0

lemma ae_pos_and_norm_le_coxExpSwap {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star : E) :
    ∀ᵐ p : ℝ × E ∂((μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap), 0 < p.1 ∧ ‖p.2‖ ≤ C := by
  have hset : MeasurableSet {p : ℝ × E | 0 < p.1 ∧ ‖p.2‖ ≤ C} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le (continuous_norm.measurable.comp measurable_snd) measurable_const)
  rw [ae_map_iff measurable_swap.aemeasurable hset]
  have hset' : MeasurableSet {q : E × ℝ | 0 < q.2 ∧ ‖q.1‖ ≤ C} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le (continuous_norm.measurable.comp measurable_fst) measurable_const)
  refine (Measure.ae_compProd_iff hset').mpr ?_
  filter_upwards [hC] with z hz
  rw [coxExpKernel_apply]
  exact (ae_pos_expMeasure (coxRelativeRisk β_star z)).mono fun _ he ↦ ⟨he, hz⟩

lemma integral_coxExpSwap {μ_Z : Measure E} [IsProbabilityMeasure μ_Z] (β_star : E)
    {f : ℝ × E → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable f ((μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap)) :
    ∫ p : ℝ × E, f p ∂((μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap) =
      ∫ z : E, ∫ e : ℝ, f (e, z) ∂(expMeasure (coxRelativeRisk β_star z)) ∂μ_Z := by
  have hint_comp : Integrable (fun q : E × ℝ ↦ f q.swap) (μ_Z ⊗ₘ coxExpKernel β_star) :=
    (integrable_map_measure hf_meas.aestronglyMeasurable measurable_swap.aemeasurable).mp hf_int
  rw [integral_map measurable_swap.aemeasurable hf_meas.aestronglyMeasurable,
    Measure.integral_compProd hint_comp]
  simp_rw [Prod.swap_prod_mk, coxExpKernel_apply]

lemma integrable_coxExpWeight {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star β : E) {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun z : E ↦ Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β z)
      μ_Z := by
  refine Integrable.of_bound ((Real.continuous_exp.measurable.comp
    ((measurable_coxRelativeRisk_score.mul measurable_const).neg)).mul
    measurable_coxRelativeRisk_score).aestronglyMeasurable (Real.exp (‖β‖ * C)) ?_
  filter_upwards [hC] with z hz
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (coxRelativeRisk_pos β z).le)]
  have hexp1 : Real.exp (-(coxRelativeRisk β_star z * x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (coxRelativeRisk_pos β_star z).le hx))
  exact (mul_le_of_le_one_left (coxRelativeRisk_pos β z).le hexp1).trans
    (coxRelativeRisk_le_exp_of_norm_le β z hz)

lemma integrable_coxExpWeight_mul_inner {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star β v : E) {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun z : E ↦
      Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β z * inner ℝ v z) μ_Z := by
  refine Integrable.of_bound ((((Real.continuous_exp.measurable.comp
    ((measurable_coxRelativeRisk_score.mul measurable_const).neg)).mul
    measurable_coxRelativeRisk_score).mul
    (continuous_const.inner continuous_id).measurable).aestronglyMeasurable)
    (Real.exp (‖β‖ * C) * (‖v‖ * max C 0)) ?_
  filter_upwards [hC] with z hz
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (coxRelativeRisk_pos β z).le)]
  have hexp1 : Real.exp (-(coxRelativeRisk β_star z * x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (coxRelativeRisk_pos β_star z).le hx))
  exact mul_le_mul ((mul_le_of_le_one_left (coxRelativeRisk_pos β z).le hexp1).trans
      (coxRelativeRisk_le_exp_of_norm_le β z hz))
    ((abs_real_inner_le_norm v z).trans
      (mul_le_mul_of_nonneg_left (hz.trans (le_max_left C 0)) (norm_nonneg v)))
    (abs_nonneg _) (Real.exp_pos _).le

lemma coxAsympRiskZero_bounds {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star : E) {τ x : ℝ} (hx : 0 ≤ x) (hxτ : x ≤ τ) :
    Real.exp (-(Real.exp (‖β_star‖ * C) * τ)) * Real.exp (-(‖β_star‖ * C)) ≤
        coxAsympRiskZero μ_Z β_star β_star x ∧
      coxAsympRiskZero μ_Z β_star β_star x ≤ Real.exp (‖β_star‖ * C) := by
  refine ⟨?_, ?_⟩
  · have hexp : Real.exp (-(Real.exp (‖β_star‖ * C) * τ)) ≤
        Real.exp (-(Real.exp (‖β_star‖ * C) * x)) := by
      rw [Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left hxτ (Real.exp_pos (‖β_star‖ * C)).le]
    exact (mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le).trans
      (coxAsympRiskZero_pos_of_nonneg hC β_star β_star hx).1
  · rw [coxAsympRiskZero_def]
    calc ∫ z, Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β_star z ∂μ_Z
        ≤ ∫ _z : E, Real.exp (‖β_star‖ * C) ∂μ_Z := by
          refine integral_mono_ae (integrable_coxExpWeight hC β_star β_star hx)
            (integrable_const _) ?_
          filter_upwards [hC] with z hz
          have hexp1 : Real.exp (-(coxRelativeRisk β_star z * x)) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (neg_nonpos.mpr (mul_nonneg (coxRelativeRisk_pos β_star z).le hx))
          exact (mul_le_of_le_one_left (coxRelativeRisk_pos β_star z).le hexp1).trans
            (coxRelativeRisk_le_exp_of_norm_le β_star z hz)
      _ = Real.exp (‖β_star‖ * C) := by simp

lemma integrable_coxExpProd_Ioc {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star : E) {a M : ℝ}
    {h : E → ℝ → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh_bdd : ∀ z, ‖z‖ ≤ C → ∀ x ∈ Ioc (0 : ℝ) a, |h z x| ≤ M) :
    Integrable (Function.uncurry fun z x ↦
        coxRelativeRisk β_star z * Real.exp (-(coxRelativeRisk β_star z * x)) * h z x)
      (μ_Z.prod (volume.restrict (Ioc (0 : ℝ) a))) := by
  have _ : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) a)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hr : Measurable (fun q : E × ℝ ↦ coxRelativeRisk β_star q.1) :=
    measurable_coxRelativeRisk_score.comp measurable_fst
  refine Integrable.of_bound ((hr.mul (Real.continuous_exp.measurable.comp
    (hr.mul measurable_snd).neg)).mul hh_meas).aestronglyMeasurable
    (Real.exp (‖β_star‖ * C) * M) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hC,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with ⟨z, x⟩ hz hx
  rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul,
    abs_of_pos (mul_pos (coxRelativeRisk_pos β_star z) (Real.exp_pos _))]
  have hexp1 : Real.exp (-(coxRelativeRisk β_star z * x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (coxRelativeRisk_pos β_star z).le hx.1.le))
  exact mul_le_mul ((mul_le_of_le_one_right (coxRelativeRisk_pos β_star z).le hexp1).trans
    (coxRelativeRisk_le_exp_of_norm_le β_star z hz)) (hh_bdd z hz x hx)
    (abs_nonneg _) (Real.exp_pos _).le

lemma coxAsympMean_abs_le {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (_hC_nn : 0 ≤ C) (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star β v : E)
    {x : ℝ} (hx : 0 ≤ x) :
    |coxAsympMean μ_Z β_star β v x| ≤ ‖v‖ * C := by
  have hs0_pos := (coxAsympRiskZero_pos_of_nonneg hC β_star β hx).2
  rw [coxAsympMean_def, abs_div, abs_of_pos hs0_pos, div_le_iff₀ hs0_pos, coxAsympRiskOne_def,
    coxAsympRiskZero_def, ← integral_const_mul]
  let w : E → ℝ := fun z ↦ Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β z
  calc |∫ z, w z * inner ℝ v z ∂μ_Z|
      ≤ ∫ z, |w z * inner ℝ v z| ∂μ_Z := abs_integral_le_integral_abs
    _ ≤ ∫ z, (‖v‖ * C) * w z ∂μ_Z := by
        refine integral_mono_ae (integrable_coxExpWeight_mul_inner hC β_star β v hx).abs
          ((integrable_coxExpWeight hC β_star β hx).const_mul (‖v‖ * C)) ?_
        filter_upwards [hC] with z hz
        have hw_nn : 0 ≤ w z := mul_nonneg (Real.exp_pos _).le (coxRelativeRisk_pos β z).le
        rw [abs_mul, abs_of_nonneg hw_nn, mul_comm (‖v‖ * C) (w z)]
        exact mul_le_mul_of_nonneg_left
          ((abs_real_inner_le_norm v z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg v))) hw_nn

lemma measurable_coxCenteredRiskKernel {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star v : E) (τ : ℝ) :
    Measurable (Function.uncurry (coxCenteredRiskKernel μ_Z β_star v τ)) := by
  have heq : Function.uncurry (coxCenteredRiskKernel μ_Z β_star v τ) =
      fun q : ℝ × (ℝ × E) ↦ if 0 ≤ q.1 ∧ q.1 ≤ τ ∧ q.1 ≤ q.2.1 then
        coxRelativeRisk β_star q.2.2 *
          (inner ℝ v q.2.2 - coxAsympMean μ_Z β_star β_star v (max q.1 0)) else 0 := by
    ext ⟨x, e, z⟩; dsimp only [Function.uncurry, coxCenteredRiskKernel]
    split_ifs with h
    · simp [max_eq_left h.1]
    · rfl
  rw [heq]
  refine Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd)))) ?_ measurable_const
  exact (measurable_coxRelativeRisk_score.comp (measurable_snd.comp measurable_snd)).mul
    (((continuous_const.inner continuous_id).measurable.comp
      (measurable_snd.comp measurable_snd)).sub
      ((continuous_coxAsympMean_max hC β_star β_star v).measurable.comp measurable_fst))

lemma coxCenteredRiskKernel_abs_le {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (hC_nn : 0 ≤ C) (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star v : E) (τ x : ℝ)
    {e : ℝ} {z : E} (hz : ‖z‖ ≤ C) :
    |coxCenteredRiskKernel μ_Z β_star v τ x (e, z)| ≤
      Real.exp (‖β_star‖ * C) * (2 * (‖v‖ * C)) := by
  dsimp only [coxCenteredRiskKernel]; split_ifs with h
  · rw [abs_mul, abs_of_pos (coxRelativeRisk_pos β_star z)]
    have hin := (abs_real_inner_le_norm v z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg v))
    have hm := coxAsympMean_abs_le hC_nn hC β_star β_star v h.1
    exact mul_le_mul (coxRelativeRisk_le_exp_of_norm_le β_star z hz)
      (by linarith [abs_sub (inner ℝ v z) (coxAsympMean μ_Z β_star β_star v x)])
      (abs_nonneg _) (Real.exp_pos _).le
  · rw [abs_zero]; positivity

lemma measurable_coxCompensator {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star v : E) (τ : ℝ) :
    Measurable (coxCompensator μ_Z β_star v τ) := by
  let m_ext : ℝ → ℝ := fun x ↦ coxAsympMean μ_Z β_star β_star v (max x 0)
  have hm_cont := continuous_coxAsympMean_max hC β_star β_star v
  have hM_cont : Continuous (fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, m_ext x) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hm_cont.intervalIntegrable a b) 0
  have heq : coxCompensator μ_Z β_star v τ = fun p : ℝ × E ↦
      coxRelativeRisk β_star p.2 *
        (inner ℝ v p.2 * max 0 (min p.1 τ) -
          ∫ x in (0 : ℝ)..(max 0 (min p.1 τ)), m_ext x) := by
    ext ⟨e, z⟩; dsimp only [coxCompensator]
    have hioc : Ioc (0 : ℝ) (min e τ) = Ioc (0 : ℝ) (max 0 (min e τ)) := by
      rcases le_or_gt 0 (min e τ) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h.le, Ioc_eq_empty (not_lt.mpr h.le), Ioc_eq_empty (lt_irrefl 0)]
    have hcongr : (∫ x in Ioc (0 : ℝ) (max 0 (min e τ)),
          (inner ℝ v z - coxAsympMean μ_Z β_star β_star v x)) =
        ∫ x in Ioc (0 : ℝ) (max 0 (min e τ)), (inner ℝ v z - m_ext x) :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        dsimp only [m_ext]; rw [max_eq_left hx.1.le]
    rw [hioc, integral_const_mul, hcongr, ← intervalIntegral.integral_of_le (le_max_left 0 _),
      intervalIntegral.integral_sub intervalIntegrable_const (hm_cont.intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm (max 0 (min e τ))]
  rw [heq]
  have hcap : Continuous (fun p : ℝ × E ↦ max (0 : ℝ) (min p.1 τ)) :=
    continuous_const.max (continuous_fst.min continuous_const)
  exact (measurable_coxRelativeRisk_score.comp measurable_snd).mul
    ((((continuous_const.inner continuous_id).measurable.comp measurable_snd).mul
      hcap.measurable).sub (hM_cont.comp hcap).measurable)

lemma coxCompensator_abs_le {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (hC_nn : 0 ≤ C) (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star v : E) {τ : ℝ} (hτ : 0 ≤ τ)
    {e : ℝ} {z : E} (hz : ‖z‖ ≤ C) :
    |coxCompensator μ_Z β_star v τ (e, z)| ≤
      τ * (Real.exp (‖β_star‖ * C) * (2 * (‖v‖ * C))) := by
  dsimp only [coxCompensator]
  have hc : Continuous (fun x : ℝ ↦
      coxRelativeRisk β_star z * (inner ℝ v z - coxAsympMean μ_Z β_star β_star v (max x 0))) :=
    continuous_const.mul (continuous_const.sub (continuous_coxAsympMean_max hC β_star β_star v))
  have hint : IntegrableOn (fun x ↦
      coxRelativeRisk β_star z * (inner ℝ v z - coxAsympMean μ_Z β_star β_star v x))
      (Ioc (0 : ℝ) (min e τ)) :=
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun x hx ↦ by simp [max_eq_left hx.1.le]) measurableSet_Ioc
  have hvol : volume.real (Ioc (0 : ℝ) (min e τ)) ≤ τ := by
    rw [Real.volume_real_Ioc, sub_zero]; exact max_le (min_le_right e τ) hτ
  calc |∫ x in Ioc (0 : ℝ) (min e τ),
          coxRelativeRisk β_star z * (inner ℝ v z - coxAsympMean μ_Z β_star β_star v x)|
      ≤ ∫ x in Ioc (0 : ℝ) (min e τ),
          |coxRelativeRisk β_star z * (inner ℝ v z - coxAsympMean μ_Z β_star β_star v x)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _x in Ioc (0 : ℝ) (min e τ), (Real.exp (‖β_star‖ * C) * (2 * (‖v‖ * C))) := by
        refine setIntegral_mono_on hint.abs
          (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
          measurableSet_Ioc fun x hx ↦ ?_
        rw [abs_mul, abs_of_pos (coxRelativeRisk_pos β_star z)]
        have hin :=
          (abs_real_inner_le_norm v z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg v))
        have hm := coxAsympMean_abs_le hC_nn hC β_star β_star v hx.1.le
        exact mul_le_mul (coxRelativeRisk_le_exp_of_norm_le β_star z hz)
          (by linarith [abs_sub (inner ℝ v z) (coxAsympMean μ_Z β_star β_star v x)])
          (abs_nonneg _) (Real.exp_pos _).le
    _ = volume.real (Ioc (0 : ℝ) (min e τ)) *
          (Real.exp (‖β_star‖ * C) * (2 * (‖v‖ * C))) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ τ * (Real.exp (‖β_star‖ * C) * (2 * (‖v‖ * C))) :=
        mul_le_mul_of_nonneg_right hvol (by positivity)

lemma measurable_coxMartingaleTerm {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star v : E) (τ : ℝ) :
    Measurable (coxMartingaleTerm μ_Z β_star v τ) := by
  have heq : coxMartingaleTerm μ_Z β_star v τ = fun p : ℝ × E ↦
      (if 0 ≤ p.1 ∧ p.1 ≤ τ then inner ℝ v p.2 - coxAsympMean μ_Z β_star β_star v (max p.1 0)
        else 0) - coxCompensator μ_Z β_star v τ p := by
    ext ⟨e, z⟩; rw [coxMartingaleTerm_def]; dsimp only [coxCompensator]
    congr 1; split_ifs with h
    · simp [max_eq_left h.1]
    · rfl
  rw [heq]
  exact (Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_const))
    (((continuous_const.inner continuous_id).measurable.comp measurable_snd).sub
      ((continuous_coxAsympMean_max hC β_star β_star v).measurable.comp measurable_fst))
    measurable_const).sub (measurable_coxCompensator hC β_star v τ)

lemma coxMartingaleTerm_abs_le {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (hC_nn : 0 ≤ C) (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star v : E) {τ : ℝ} (hτ : 0 ≤ τ)
    {e : ℝ} {z : E} (hz : ‖z‖ ≤ C) :
    |coxMartingaleTerm μ_Z β_star v τ (e, z)| ≤
      (1 + τ * Real.exp (‖β_star‖ * C)) * (2 * (‖v‖ * C)) := by
  rw [coxMartingaleTerm_def]
  have hin := (abs_real_inner_le_norm v z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg v))
  have h1 : |if 0 ≤ e ∧ e ≤ τ then inner ℝ v z - coxAsympMean μ_Z β_star β_star v e else 0| ≤
      2 * (‖v‖ * C) := by
    split_ifs with h
    · linarith [coxAsympMean_abs_le hC_nn hC β_star β_star v h.1,
        abs_sub (inner ℝ v z) (coxAsympMean μ_Z β_star β_star v e)]
    · rw [abs_zero]; positivity
  have h2 := coxCompensator_abs_le hC_nn hC β_star v hτ (e := e) hz
  dsimp only [coxCompensator] at h2
  calc _ ≤ 2 * (‖v‖ * C) + τ * (Real.exp (‖β_star‖ * C) * (2 * (‖v‖ * C))) :=
        (abs_sub _ _).trans (add_le_add h1 h2)
    _ = (1 + τ * Real.exp (‖β_star‖ * C)) * (2 * (‖v‖ * C)) := by ring

lemma integral_coxCenteredRiskKernel_eq_zero {μ_Z : Measure E} [IsProbabilityMeasure μ_Z]
    {C : ℝ} (hC : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ C) (β_star v : E) (τ x : ℝ) :
    ∫ p : ℝ × E, coxCenteredRiskKernel μ_Z β_star v τ x p
      ∂(((μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap)) = 0 := by
  by_cases hx : 0 ≤ x ∧ x ≤ τ
  · have hm : Measurable (coxCenteredRiskKernel μ_Z β_star v τ x) :=
      (measurable_coxCenteredRiskKernel hC β_star v τ).comp (measurable_const.prodMk measurable_id)
    have hC' : ∀ᵐ z ∂μ_Z, ‖z‖ ≤ max C 0 := hC.mono fun z hz ↦ hz.trans (le_max_left C 0)
    have hint_swap : Integrable (coxCenteredRiskKernel μ_Z β_star v τ x)
        ((μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap) :=
      Integrable.of_bound hm.aestronglyMeasurable
        (Real.exp (‖β_star‖ * max C 0) * (2 * (‖v‖ * max C 0)))
        ((ae_pos_and_norm_le_coxExpSwap hC' β_star).mono fun ⟨_, _⟩ ⟨_, hz⟩ ↦ by
          rw [Real.norm_eq_abs]
          exact coxCenteredRiskKernel_abs_le (le_max_right C 0) hC' β_star v τ x hz)
    rw [integral_coxExpSwap β_star hm hint_swap]
    have hinner : ∀ z : E,
        ∫ e : ℝ, coxCenteredRiskKernel μ_Z β_star v τ x (e, z)
          ∂(expMeasure (coxRelativeRisk β_star z)) =
          Real.exp (-(coxRelativeRisk β_star z * x)) *
            (coxRelativeRisk β_star z *
              (inner ℝ v z - coxAsympMean μ_Z β_star β_star v x)) := fun z ↦ by
      have hr := coxRelativeRisk_pos β_star z
      have _ := isProbabilityMeasure_expMeasure hr
      have _ := nullSingletonClass_expMeasure (coxRelativeRisk β_star z)
      have heq_e : (fun e : ℝ ↦ coxCenteredRiskKernel μ_Z β_star v τ x (e, z)) =
          (Ici x).indicator (fun _ ↦
            coxRelativeRisk β_star z * (inner ℝ v z - coxAsympMean μ_Z β_star β_star v x)) := by
        ext e; dsimp only [coxCenteredRiskKernel]; by_cases he : x ≤ e <;> simp [hx.1, hx.2, he]
      rw [heq_e, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul,
        measureReal_congr Ioi_ae_eq_Ici.symm, measureReal_Ioi_expMeasure hr x,
        ite_eq_left_iff.mpr fun hn ↦ absurd hx.1 hn]
    simp_rw [hinner]
    set m := coxAsympMean μ_Z β_star β_star v x
    have hsplit : (fun z : E ↦ Real.exp (-(coxRelativeRisk β_star z * x)) *
        (coxRelativeRisk β_star z * (inner ℝ v z - m))) = fun z ↦
        Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β_star z * inner ℝ v z -
          m * (Real.exp (-(coxRelativeRisk β_star z * x)) * coxRelativeRisk β_star z) := by
      ext z; ring
    rw [hsplit, integral_sub (integrable_coxExpWeight_mul_inner hC' β_star β_star v hx.1)
      ((integrable_coxExpWeight hC' β_star β_star hx.1).const_mul m), integral_const_mul,
      ← coxAsympRiskOne_def, ← coxAsympRiskZero_def]
    dsimp only [m]; rw [coxAsympMean_def]
    exact sub_eq_zero.mpr ((div_mul_cancel₀ _
      (coxAsympRiskZero_pos_of_nonneg hC β_star β_star hx.1).2.ne').symm)
  · have h0 : coxCenteredRiskKernel μ_Z β_star v τ x = 0 := by
      ext p; dsimp only [coxCenteredRiskKernel]; split_ifs with h
      · exact absurd ⟨h.1, h.2.1⟩ hx
      · rfl
    rw [h0]; simp

/-! ### Exact first and second moments of `coxMartingaleTerm` -/

private lemma integral_expMartingale1D_moments {r τ : ℝ} (hr : 0 < r) (hτ : 0 ≤ τ)
    {h : ℝ → ℝ} (hh : Continuous h) :
    (∫ e : ℝ, ((if 0 ≤ e ∧ e ≤ τ then h e else 0) -
        ∫ x in Ioc (0 : ℝ) (min e τ), r * h x) ∂(expMeasure r) = 0) ∧
    (∫ e : ℝ, ((if 0 ≤ e ∧ e ≤ τ then h e else 0) -
        ∫ x in Ioc (0 : ℝ) (min e τ), r * h x) ^ 2 ∂(expMeasure r) =
      ∫ e in Ioc (0 : ℝ) τ, r * Real.exp (-(r * e)) * (h e) ^ 2) := by
  let F : ℝ → ℝ := fun e ↦ ∫ x in (0 : ℝ)..e, r * h x
  have hF_deriv : ∀ e : ℝ, HasDerivAt F (r * h e) e := fun e ↦
    intervalIntegral.integral_hasDerivAt_right ((hh.const_mul r).intervalIntegrable 0 e)
      ((hh.const_mul r).stronglyMeasurableAtFilter volume (𝓝 e)) (hh.const_mul r).continuousAt
  have hF_cont : Continuous F :=
    intervalIntegral.continuous_primitive (fun a b ↦ (hh.const_mul r).intervalIntegrable a b) 0
  have hcont_exp : Continuous (fun e ↦ r * Real.exp (-(r * e))) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
  have hdisj : Disjoint (Ioc (0 : ℝ) τ) (Ioi τ) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
  have hexp_int : ∀ c : ℝ, IntegrableOn (fun e : ℝ ↦ r * Real.exp (-(r * e)) * c) (Ioi τ) :=
    fun c ↦ by
    have h0 : IntegrableOn (fun e : ℝ ↦ (r * c) * Real.exp (-r * e)) (Ioi τ) :=
      (integrableOn_exp_mul_Ioi (a := -r) (neg_lt_zero.mpr hr) τ).const_mul (r * c)
    exact h0.congr_fun (fun _ _ ↦ by ring_nf) measurableSet_Ioi
  have hIoi_dens : ∀ c : ℝ, ∫ e in Ioi τ, r * Real.exp (-(r * e)) * c =
    c * Real.exp (-(r * τ)) := by
    intro c
    have h1 : ∫ e in Ioi τ, r * Real.exp (-(r * e)) * c =
      c * ∫ e in Ioi τ, r * Real.exp (-(r * e)) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [h1]; congr 1
    have h2 : ∫ e in Ioi τ, r * Real.exp (-(r * e)) =
        ∫ e in Ioi (0 : ℝ), (r * Real.exp (-(r * e))) • (Ioi τ).indicator (fun _ ↦ (1 : ℝ)) e := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun e ↦ ?_)
      by_cases he : τ < e
      · simp [he, lt_of_le_of_lt hτ he]
      · by_cases he0 : 0 < e <;> simp [he, he0]
    rw [h2, ← integral_expMeasure_eq_integral_Ioi hr, integral_indicator measurableSet_Ioi,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_Ioi_expMeasure hr τ,
      ite_eq_left_iff.mpr fun hn ↦ absurd hτ hn]
  have hderiv_exp : ∀ e : ℝ,
      HasDerivAt (fun x : ℝ ↦ Real.exp (-(r * x))) (Real.exp (-(r * e)) * (-r)) e := fun e ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ -(r * x)) (-r) e := by
      convert (hasDerivAt_id e).const_mul (-r) using 1
      · ext x; dsimp only [id]; ring
      · ring
    exact hlin.exp
  constructor
  · have h_Ioc : EqOn (fun e ↦ (r * Real.exp (-(r * e))) •
        ((if 0 ≤ e ∧ e ≤ τ then h e else 0) - ∫ x in Ioc (0 : ℝ) (min e τ), r * h x))
        (fun e ↦ r * Real.exp (-(r * e)) * (h e - F e)) (Ioc (0 : ℝ) τ) := fun e he ↦ by
      simp only [smul_eq_mul, he.1.le, he.2, and_self, ↓reduceIte, min_eq_left he.2,
        ← intervalIntegral.integral_of_le he.1.le, F]
    have h_Ioi : EqOn (fun e ↦ (r * Real.exp (-(r * e))) •
        ((if 0 ≤ e ∧ e ≤ τ then h e else 0) - ∫ x in Ioc (0 : ℝ) (min e τ), r * h x))
        (fun e ↦ r * Real.exp (-(r * e)) * (-F τ)) (Ioi τ) := fun e he ↦ by
      have hnot : ¬ (0 ≤ e ∧ e ≤ τ) := fun h' ↦ not_lt.mpr h'.2 he
      simp only [smul_eq_mul, hnot, ↓reduceIte, zero_sub, min_eq_right he.le,
        ← intervalIntegral.integral_of_le hτ, F]
    rw [integral_expMeasure_eq_integral_Ioi hr, (Ioc_union_Ioi_eq_Ioi hτ).symm,
      setIntegral_union hdisj measurableSet_Ioi
        (((hcont_exp.mul (hh.sub hF_cont)).integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
          (fun e he ↦ (h_Ioc he).symm) measurableSet_Ioc)
        ((hexp_int (-F τ)).congr_fun (fun e he ↦ (h_Ioi he).symm) measurableSet_Ioi),
      setIntegral_congr_fun measurableSet_Ioc h_Ioc, setIntegral_congr_fun measurableSet_Ioi h_Ioi,
      hIoi_dens (-F τ), ← intervalIntegral.integral_of_le hτ]
    have hG_deriv : ∀ e ∈ uIcc (0 : ℝ) τ,
        HasDerivAt (fun x ↦ Real.exp (-(r * x)) * F x) (r * Real.exp (-(r * e)) * (h e - F e)) e :=
      fun e _ ↦ by convert (hderiv_exp e).mul (hF_deriv e) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
      ((hcont_exp.mul (hh.sub hF_cont)).intervalIntegrable 0 τ)]
    simp only [F, intervalIntegral.integral_same]; ring
  · have h_Ioc : EqOn (fun e ↦ (r * Real.exp (-(r * e))) •
        ((if 0 ≤ e ∧ e ≤ τ then h e else 0) - ∫ x in Ioc (0 : ℝ) (min e τ), r * h x) ^ 2)
        (fun e ↦ r * Real.exp (-(r * e)) * (h e) ^ 2 +
          r * Real.exp (-(r * e)) * ((F e) ^ 2 - 2 * h e * F e)) (Ioc (0 : ℝ) τ) := fun e he ↦ by
      simp only [smul_eq_mul, he.1.le, he.2, and_self, ↓reduceIte, min_eq_left he.2,
        ← intervalIntegral.integral_of_le he.1.le, F]; ring
    have h_Ioi : EqOn (fun e ↦ (r * Real.exp (-(r * e))) •
        ((if 0 ≤ e ∧ e ≤ τ then h e else 0) - ∫ x in Ioc (0 : ℝ) (min e τ), r * h x) ^ 2)
        (fun e ↦ r * Real.exp (-(r * e)) * (F τ) ^ 2) (Ioi τ) := fun e he ↦ by
      have hnot : ¬ (0 ≤ e ∧ e ≤ τ) := fun h' ↦ not_lt.mpr h'.2 he
      simp only [smul_eq_mul, hnot, ↓reduceIte, zero_sub, neg_sq, min_eq_right he.le,
        ← intervalIntegral.integral_of_le hτ, F]
    have hint_a : IntegrableOn (fun e ↦ r * Real.exp (-(r * e)) * (h e) ^ 2) (Ioc (0 : ℝ) τ) :=
      ((hcont_exp.mul (hh.pow 2)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hint_b : IntegrableOn (fun e ↦ r * Real.exp (-(r * e)) * ((F e) ^ 2 - 2 * h e * F e))
        (Ioc (0 : ℝ) τ) :=
      ((hcont_exp.mul ((hF_cont.pow 2).sub
        ((continuous_const.mul hh).mul hF_cont))).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [integral_expMeasure_eq_integral_Ioi hr, (Ioc_union_Ioi_eq_Ioi hτ).symm,
      setIntegral_union hdisj measurableSet_Ioi
        ((hint_a.add hint_b).congr_fun (fun e he ↦ (h_Ioc he).symm) measurableSet_Ioc)
        ((hexp_int ((F τ) ^ 2)).congr_fun (fun e he ↦ (h_Ioi he).symm) measurableSet_Ioi),
      setIntegral_congr_fun measurableSet_Ioc h_Ioc, setIntegral_congr_fun measurableSet_Ioi h_Ioi,
      integral_add hint_a hint_b, hIoi_dens ((F τ) ^ 2)]
    have hcross : ∫ e in Ioc (0 : ℝ) τ, r * Real.exp (-(r * e)) * ((F e) ^ 2 - 2 * h e * F e) =
        -(F τ) ^ 2 * Real.exp (-(r * τ)) := by
      rw [← intervalIntegral.integral_of_le hτ]
      have hG_deriv : ∀ e ∈ uIcc (0 : ℝ) τ,
          HasDerivAt (fun x ↦ -Real.exp (-(r * x)) * (F x) ^ 2)
            (r * Real.exp (-(r * e)) * ((F e) ^ 2 - 2 * h e * F e)) e := fun e _ ↦ by
        have h1 : HasDerivAt (fun x ↦ -Real.exp (-(r * x))) (r * Real.exp (-(r * e))) e := by
          convert (hderiv_exp e).neg using 1; ring
        have h2 : HasDerivAt (fun x ↦ (F x) ^ 2) (2 * F e * (r * h e)) e := by
          convert (hF_deriv e).pow 2 using 1; ring
        convert h1.mul h2 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
        ((hcont_exp.mul ((hF_cont.pow 2).sub
          ((continuous_const.mul hh).mul hF_cont))).intervalIntegrable 0 τ)]
      simp only [F, intervalIntegral.integral_same]; ring
    rw [hcross]; ring

omit [OpensMeasurableSpace E] in
private lemma coxMartingaleTerm_eq_ext (μ_Z : Measure E) (β_star v : E) (τ e : ℝ) (z : E) :
    coxMartingaleTerm μ_Z β_star v τ (e, z) =
      (if 0 ≤ e ∧ e ≤ τ then inner ℝ v z - coxAsympMean μ_Z β_star β_star v (max e 0) else 0) -
        ∫ x in Ioc (0 : ℝ) (min e τ), coxRelativeRisk β_star z *
          (inner ℝ v z - coxAsympMean μ_Z β_star β_star v (max x 0)) := by
  rw [coxMartingaleTerm_def]; congr 1
  · split_ifs with h
    · simp [max_eq_left h.1]
    · rfl
  · exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by simp [max_eq_left hx.1.le]

/-- Exact zero-mean property of the truncated Cox score martingale term `coxMartingaleTerm`
under the transformed exponential law `ν = ((μ.map Prod.snd) ⊗ₘ coxExpKernel β_star).map Swap`. -/
theorem integral_coxMartingaleTerm_eq_zero {μ : Measure (ℝ × E)} {μ₀ : Measure ℝ} {β_star : E}
    (hph : IsCoxPHLaw μ μ₀ β_star) (v : E) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ p : ℝ × E, coxMartingaleTerm (μ.map Prod.snd) β_star v τ p
      ∂(((μ.map Prod.snd) ⊗ₘ coxExpKernel β_star).map Prod.swap) = 0 := by
  let μ_Z := μ.map Prod.snd
  have _ : IsProbabilityMeasure μ_Z := isProb_snd_of_isCoxPHLaw hph
  obtain ⟨C, hC_nn, hC⟩ := ae_bounded_of_isCoxPHLaw hph
  have hm := measurable_coxMartingaleTerm hC β_star v τ
  have hint : Integrable (coxMartingaleTerm μ_Z β_star v τ)
      ((μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap) :=
    Integrable.of_bound hm.aestronglyMeasurable
      ((1 + τ * Real.exp (‖β_star‖ * C)) * (2 * (‖v‖ * C)))
      ((ae_pos_and_norm_le_coxExpSwap hC β_star).mono fun ⟨_, _⟩ ⟨_, hz⟩ ↦ by
        rw [Real.norm_eq_abs]; exact coxMartingaleTerm_abs_le hC_nn hC β_star v hτ hz)
  rw [integral_coxExpSwap β_star hm hint]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  simp_rw [coxMartingaleTerm_eq_ext]
  exact (integral_expMartingale1D_moments (coxRelativeRisk_pos β_star z) hτ
    (continuous_const.sub (continuous_coxAsympMean_max hC β_star β_star v))).1

/-- Exact second-moment identity for the truncated Cox score martingale term:
`𝔼[M_τ^2] = ∫_{x ∈ (0, τ]} (s^(2)(x) - s^(1)(x)^2 / s^(0)(x)) dx`. -/
theorem integral_sq_coxMartingaleTerm_eq {μ : Measure (ℝ × E)} {μ₀ : Measure ℝ} {β_star : E}
    (hph : IsCoxPHLaw μ μ₀ β_star) (v : E) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ p : ℝ × E, coxMartingaleTerm (μ.map Prod.snd) β_star v τ p ^ 2
        ∂(((μ.map Prod.snd) ⊗ₘ coxExpKernel β_star).map Prod.swap) =
      ∫ x in Ioc (0 : ℝ) τ,
        (coxAsympRiskTwo (μ.map Prod.snd) β_star β_star v x -
          (coxAsympRiskOne (μ.map Prod.snd) β_star β_star v x) ^ 2 /
            coxAsympRiskZero (μ.map Prod.snd) β_star β_star x) := by
  let μ_Z := μ.map Prod.snd
  have _ : IsProbabilityMeasure μ_Z := isProb_snd_of_isCoxPHLaw hph
  obtain ⟨C, hC_nn, hC⟩ := ae_bounded_of_isCoxPHLaw hph
  have hm := (measurable_coxMartingaleTerm hC β_star v τ).pow_const 2
  have hint : Integrable (fun p : ℝ × E ↦ coxMartingaleTerm μ_Z β_star v τ p ^ 2)
      ((μ_Z ⊗ₘ coxExpKernel β_star).map Prod.swap) :=
    Integrable.of_bound hm.aestronglyMeasurable
      (((1 + τ * Real.exp (‖β_star‖ * C)) * (2 * (‖v‖ * C))) ^ 2)
      ((ae_pos_and_norm_le_coxExpSwap hC β_star).mono fun ⟨_, _⟩ ⟨_, hz⟩ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (coxMartingaleTerm_abs_le hC_nn hC β_star v hτ hz) 2)
  rw [integral_coxExpSwap β_star hm hint]
  let m_ext : ℝ → ℝ := fun x ↦ coxAsympMean μ_Z β_star β_star v (max x 0)
  have hm_cont := continuous_coxAsympMean_max hC β_star β_star v
  have hinner : ∀ z : E,
      ∫ e : ℝ, coxMartingaleTerm μ_Z β_star v τ (e, z) ^ 2
        ∂(expMeasure (coxRelativeRisk β_star z)) =
        ∫ x in Ioc (0 : ℝ) τ, coxRelativeRisk β_star z *
          Real.exp (-(coxRelativeRisk β_star z * x)) * (inner ℝ v z - m_ext x) ^ 2 := fun z ↦ by
    simp_rw [coxMartingaleTerm_eq_ext]
    exact (integral_expMartingale1D_moments (coxRelativeRisk_pos β_star z) hτ
      (continuous_const.sub hm_cont)).2
  rw [integral_congr_ae (Filter.Eventually.of_forall hinner)]
  have hF_int := integrable_coxExpProd_Ioc hC β_star (a := τ) (M := (2 * (‖v‖ * C)) ^ 2)
    (h := fun z x ↦ (inner ℝ v z - m_ext x) ^ 2)
    ((((continuous_const.inner continuous_id).measurable.comp measurable_fst).sub
      (hm_cont.measurable.comp measurable_snd)).pow_const 2)
    fun z hz x hx ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have hin := (abs_real_inner_le_norm v z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg v))
      have hm_le := coxAsympMean_abs_le hC_nn hC β_star β_star v hx.1.le
      dsimp only [m_ext]; rw [max_eq_left hx.1.le]
      linarith [abs_sub (inner ℝ v z) (coxAsympMean μ_Z β_star β_star v x)]
  rw [integral_integral_swap hF_int]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
  rw [coxAsympInfo_integrand_eq_integral hC β_star β_star v hx.1.le]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
    dsimp only [m_ext]; rw [max_eq_left hx.1.le]; ring)

/-- As the truncation horizon `τ → ∞`, the second moment of `coxMartingaleTerm` converges to
the full population asymptotic Fisher information `coxAsympInfo μ β_star β_star v`. -/
theorem tendsto_integral_sq_coxMartingaleTerm_atTop {μ : Measure (ℝ × E)} {μ₀ : Measure ℝ}
    {β_star : E} (hph : IsCoxPHLaw μ μ₀ β_star) (v : E) :
    Tendsto (fun τ : ℝ ↦
        ∫ p : ℝ × E, coxMartingaleTerm (μ.map Prod.snd) β_star v τ p ^ 2
          ∂(((μ.map Prod.snd) ⊗ₘ coxExpKernel β_star).map Prod.swap))
      atTop (𝓝 (coxAsympInfo μ β_star β_star v)) := by
  let μ_Z := μ.map Prod.snd
  have _ : IsProbabilityMeasure μ_Z := isProb_snd_of_isCoxPHLaw hph
  obtain ⟨C, _, hC⟩ := ae_bounded_of_isCoxPHLaw hph
  let g : ℝ → ℝ := fun x ↦ coxAsympRiskTwo μ_Z β_star β_star v x -
    (coxAsympRiskOne μ_Z β_star β_star v x) ^ 2 / coxAsympRiskZero μ_Z β_star β_star x
  have hg_aem : AEStronglyMeasurable g (volume.restrict (Ioi 0)) :=
    (((continuous_coxAsympRiskTwo hC β_star β_star v).sub
      ((continuous_coxAsympRiskOne hC β_star β_star v).pow 2 |>.div
        (continuous_coxAsympRiskZero hC β_star β_star)
        fun x hx ↦ (coxAsympRiskZero_pos_of_nonneg hC β_star β_star hx).2.ne')).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hg_int : IntegrableOn g (Ioi 0) := by
    set r₀ : ℝ := Real.exp (-(‖β_star‖ * C))
    set A₀ : ℝ := Real.exp (‖β_star‖ * C) * (‖v‖ * max C 0) ^ 2
    have hdom : IntegrableOn (fun x : ℝ ↦ A₀ * Real.exp (-(r₀ * x))) (Ioi 0) :=
      ((integrableOn_exp_mul_Ioi (a := -r₀) (neg_lt_zero.mpr (Real.exp_pos _)) 0).congr_fun
        (fun _ _ ↦ by ring_nf) measurableSet_Ioi).const_mul A₀
    refine hdom.mono' hg_aem ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    obtain ⟨hnn, hle⟩ := coxAsympInfo_integrand_nonneg_and_le hC β_star β_star v hx.le
    rw [Real.norm_of_nonneg hnn]
    calc g x ≤ Real.exp (-(r₀ * x)) * Real.exp (‖β_star‖ * C) * (‖v‖ * max C 0) ^ 2 := hle
      _ = A₀ * Real.exp (-(r₀ * x)) := by dsimp only [A₀]; ring
  have hlim : Tendsto (fun τ : ℝ ↦ ∫ x in Ioi (0 : ℝ), (Iic τ).indicator g x)
      atTop (𝓝 (∫ x in Ioi (0 : ℝ), g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence g
      (Filter.Eventually.of_forall fun τ ↦ hg_aem.indicator measurableSet_Iic)
      (Filter.Eventually.of_forall fun τ ↦ ?_) hg_int ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hnn : 0 ≤ g x := (coxAsympInfo_integrand_nonneg_and_le hC β_star β_star v hx.le).1
      by_cases hle : x ≤ τ
      · simp [hle, abs_of_nonneg hnn]
      · simp [hle, hnn]
    · filter_upwards with x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop x] with τ hτ; simp [hτ]
  rw [coxAsympInfo_def]; refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  rw [integral_sq_coxMartingaleTerm_eq hph v hτ, setIntegral_indicator measurableSet_Iic]; rfl

end CoxScoreKernel

end Papers.arxiv_2603_27718
