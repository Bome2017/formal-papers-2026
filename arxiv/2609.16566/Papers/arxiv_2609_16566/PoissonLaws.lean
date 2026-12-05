module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, Zhipeng Lu, "On Completion
   Times under Memoryless Catastrophe", arXiv:2609.16566, https://arxiv.org/abs/2609.16566.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16566.ContinuousHazard
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.Map

/-!
# Poisson Resetting Attempt Laws and Canonical Attempt Decomposition

This module formalizes constant-hazard Poisson resetting at rate `r > 0` as a specialization of
general continuous-time age-based catastrophe mechanisms (`ContinuousHazard`), defines the
single-attempt conditional laws `poissonSuccLaw` and `poissonFailLaw`, constructs the canonical
attempt-decomposition measure `poissonDecompMeasure` and completion law `poissonCompletionLaw`,
and proves atomlessness and mutual independence properties under standard Lean axioms
(`arXiv:2609.16566`, §5.1).

## Main declarations

* `Papers.arxiv_2609_16566.poissonHazard`, `poissonSuccessProb`, `poissonSuccLaw`,
  `poissonFailLaw` — constant hazard rate, single-attempt success probability, and conditional
  attempt laws.
* `Papers.arxiv_2609_16566.poissonDecompMeasure`, `poissonCompletionLaw` — canonical attempt
  decomposition and completion-time law under Poisson resetting.
* `Papers.arxiv_2609_16566.contGenSuccessProb_poissonHazard`,
  `contGenSuccLaw_poissonHazard`, `contGenFailLaw_poissonHazard`,
  `contGenDecompMeasure_poissonHazard`, `contGenCompletionLaw_poissonHazard` — consistency bridges
  with general hazard mechanisms.
* `Papers.arxiv_2609_16566.nullSingletonClass_poissonCompletionLaw` — preservation of atomless
  laws under Poisson resetting.

## Source correspondence

* `arXiv:2609.16566`, §5.1.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Constant Hazard Specialization and Single-Attempt Conditional Laws -/

private lemma measure_Iic_zero_eq_zero_iff {μ₀ : Measure ℝ} :
    μ₀ (Iic 0) = 0 ↔ ∀ᵐ x ∂μ₀, 0 < x := by
  rw [ae_iff]; suffices Iic (0 : ℝ) = {x : ℝ | ¬ 0 < x} by rw [this]
  ext x; simp

private lemma measure_Iio_zero_of_measure_Iic_zero {μ₀ : Measure ℝ} (hμ₀ : μ₀ (Iic 0) = 0) :
    μ₀ (Iio 0) = 0 := measure_mono_null Iio_subset_Iic_self hμ₀

/-- Constant hazard rate `h(t) = r` for Poisson resetting at rate `r > 0`. -/
def poissonHazard (r : ℝ) : ℝ → ℝ := fun _ ↦ r

/-- Defining equation for `poissonHazard`. -/
theorem poissonHazard_def (r : ℝ) : poissonHazard r = fun _ ↦ r := by rfl

@[simp] theorem poissonHazard_apply (r t : ℝ) : poissonHazard r t = r := by rfl

/-- Constant rate `r > 0` defines a valid continuous-time hazard mechanism. -/
theorem isContHazardMech_poissonHazard {r : ℝ} (hr : 0 < r) :
    IsContHazardMech (poissonHazard r) :=
  ⟨measurable_const, fun _ _ ↦ hr,
    fun _ _ ↦ integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)⟩

/-- Survival function `S(x) = exp(-r x)` on `[0, ∞)` under constant hazard `r`. -/
theorem contSurvival_poissonHazard {r x : ℝ} (hx : 0 ≤ x) :
    contSurvival (poissonHazard r) x = Real.exp (-r * x) := by
  rw [contSurvival_def, poissonHazard_def, setIntegral_const, measureReal_def, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal hx, smul_eq_mul]; congr 1; ring

/-- Cumulative survival function `F(x) = (1 - exp(-r x)) / r` on `[0, ∞)` for `r > 0`. -/
theorem contCumSurvival_poissonHazard {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    contCumSurvival (poissonHazard r) x = (1 - Real.exp (-r * x)) / r := by
  rw [contCumSurvival_def]
  have hcongr : ∫ t in Ioc 0 x, contSurvival (poissonHazard r) t =
      ∫ t in Ioc 0 x, Real.exp (-r * t) :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ contSurvival_poissonHazard ht.1.le
  rw [hcongr, ← intervalIntegral.integral_of_le hx]
  have hderiv : ∀ t ∈ uIcc 0 x,
      HasDerivAt (fun u ↦ (1 - Real.exp (-r * u)) / r) (Real.exp (-r * t)) t := fun t _ ↦ by
    have hd : HasDerivAt (fun u ↦ -r * u) (-r) t := by simpa using (hasDerivAt_id t).const_mul (-r)
    convert ((hasDerivAt_const t (1 : ℝ)).sub hd.exp).div_const r using 1
    field_simp [hr.ne']; ring
  have hint : IntervalIntegrable (fun t ↦ Real.exp (-r * t)) volume 0 x :=
    (by fun_prop : Continuous fun t ↦ Real.exp (-r * t)).intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp

/-- Single-attempt success probability `p = f̂₀(r)` under Poisson resetting at rate `r`. -/
def poissonSuccessProb (μ₀ : Measure ℝ) (r : ℝ) : ℝ := contLaplace μ₀ r

/-- Unapplied defining equation for `poissonSuccessProb`. -/
theorem poissonSuccessProb_def : poissonSuccessProb = fun μ₀ r ↦ contLaplace μ₀ r := by rfl

@[simp] theorem poissonSuccessProb_apply (μ₀ : Measure ℝ) (r : ℝ) :
    poissonSuccessProb μ₀ r = contLaplace μ₀ r := by rfl

/-- For any positive probability measure `μ₀` and `r > 0`, `poissonSuccessProb μ₀ r ∈ (0, 1)`. -/
theorem poissonSuccessProb_mem_Ioo {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) : poissonSuccessProb μ₀ r ∈ Ioo 0 1 :=
  contLaplace_mem_Ioo hμ₀ hr

/-- Consistency of `contGenSuccessProb` under `poissonHazard r` with `poissonSuccessProb`. -/
theorem contGenSuccessProb_poissonHazard {μ₀ : Measure ℝ} (hμ₀ : μ₀ (Iic 0) = 0) (r : ℝ) :
    contGenSuccessProb (poissonHazard r) μ₀ = poissonSuccessProb μ₀ r := by
  rw [contGenSuccessProb_def, poissonSuccessProb_apply, contLaplace_def]
  refine integral_congr_ae ?_
  filter_upwards [measure_Iic_zero_eq_zero_iff.mp hμ₀] with x hx
  exact contSurvival_poissonHazard hx.le

/-- Integrability of `contCumSurvival (poissonHazard r)` under any positive probability law. -/
theorem integrable_contCumSurvival_poissonHazard {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    Integrable (contCumSurvival (poissonHazard r)) μ₀ := by
  refine (((integrable_const 1).sub
    (integrable_exp_neg_mul_of_nonneg (measure_Iio_zero_of_measure_Iic_zero hμ₀) hr.le)).div_const
    r).congr ?_
  filter_upwards [measure_Iic_zero_eq_zero_iff.mp hμ₀] with x hx
  exact (contCumSurvival_poissonHazard hr hx.le).symm

/-- Expected single-attempt duration `E[ℓ] = (1 - p) / r` under Poisson resetting at rate `r`. -/
theorem contGenAttemptMean_poissonHazard {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    contGenAttemptMean (poissonHazard r) μ₀ = (1 - poissonSuccessProb μ₀ r) / r := by
  rw [contGenAttemptMean_def]
  have hcongr : contCumSurvival (poissonHazard r) =ᵐ[μ₀]
      fun x ↦ (1 - Real.exp (-r * x)) / r := by
    filter_upwards [measure_Iic_zero_eq_zero_iff.mp hμ₀] with x hx
    exact contCumSurvival_poissonHazard hr hx.le
  rw [integral_congr_ae hcongr, integral_div,
    integral_sub (integrable_const 1)
      (integrable_exp_neg_mul_of_nonneg (measure_Iio_zero_of_measure_Iic_zero hμ₀) hr.le)]
  simp [poissonSuccessProb_apply, contLaplace_def]

/-- Successful-attempt conditional law `(exp(-r x) / p) dμ₀(x)` under Poisson resetting. -/
def poissonSuccLaw (μ₀ : Measure ℝ) (r : ℝ) : Measure ℝ :=
  μ₀.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-r * x) / poissonSuccessProb μ₀ r)

/-- Defining equation for `poissonSuccLaw`. -/
theorem poissonSuccLaw_def (μ₀ : Measure ℝ) (r : ℝ) :
    poissonSuccLaw μ₀ r =
      μ₀.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-r * x) / poissonSuccessProb μ₀ r) := by rfl

/-- Consistency of `contGenSuccLaw` under `poissonHazard r` with `poissonSuccLaw`. -/
theorem contGenSuccLaw_poissonHazard {μ₀ : Measure ℝ} (hμ₀ : μ₀ (Iic 0) = 0) (r : ℝ) :
    contGenSuccLaw (poissonHazard r) μ₀ = poissonSuccLaw μ₀ r := by
  rw [contGenSuccLaw_def, poissonSuccLaw_def, contGenSuccessProb_poissonHazard hμ₀]
  refine withDensity_congr_ae ?_
  filter_upwards [measure_Iic_zero_eq_zero_iff.mp hμ₀] with x hx
  rw [contSurvival_poissonHazard hx.le]

/-- `poissonSuccLaw μ₀ r` is a probability measure for any positive probability law `μ₀`. -/
theorem isProbabilityMeasure_poissonSuccLaw {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (poissonSuccLaw μ₀ r) := by
  rw [← contGenSuccLaw_poissonHazard hμ₀]
  exact isProbabilityMeasure_contGenSuccLaw (isContHazardMech_poissonHazard hr) hμ₀

/-- `poissonSuccLaw μ₀ r` puts zero mass on `(-∞, 0]`. -/
theorem poissonSuccLaw_Iic_zero {μ₀ : Measure ℝ} (hμ₀ : μ₀ (Iic 0) = 0) (r : ℝ) :
    poissonSuccLaw μ₀ r (Iic 0) = 0 :=
  withDensity_absolutelyContinuous μ₀ _ hμ₀

/-- Atomlessness of `μ₀` transfers to `poissonSuccLaw μ₀ r`. -/
theorem nullSingletonClass_poissonSuccLaw (μ₀ : Measure ℝ) [NullSingletonClass μ₀] (r : ℝ) :
    NullSingletonClass (poissonSuccLaw μ₀ r) :=
  ⟨fun x ↦ withDensity_absolutelyContinuous μ₀ _ (measure_singleton x)⟩

/-- Failed-attempt conditional law `Law(τ | τ < T₀)` under `T₀ ~ μ₀` independent of
`τ ~ expMeasure r`. -/
def poissonFailLaw (μ₀ : Measure ℝ) (r : ℝ) : Measure ℝ :=
  (cond (μ₀.prod (expMeasure r)) {z : ℝ × ℝ | z.2 < z.1}).map Prod.snd

/-- Defining equation for `poissonFailLaw`. -/
theorem poissonFailLaw_def (μ₀ : Measure ℝ) (r : ℝ) :
    poissonFailLaw μ₀ r =
      (cond (μ₀.prod (expMeasure r)) {z : ℝ × ℝ | z.2 < z.1}).map Prod.snd := by rfl

private lemma expMeasure_Ioo_of_nonneg {r t x : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (htx : t < x) :
    expMeasure r (Ioo t x) = ENNReal.ofReal (Real.exp (-r * t) - Real.exp (-r * x)) := by
  let _ := isProbabilityMeasure_expMeasure hr
  have hx0 : 0 ≤ x := ht.trans htx.le
  have hsplit : Ioi t = Ioo t x ∪ ({x} ∪ Ioi x) := by
    ext u; simp only [mem_Ioi, mem_union, mem_Ioo, mem_singleton_iff]
    exact ⟨fun hu ↦ (lt_trichotomy u x).imp (fun h ↦ ⟨hu, h⟩) fun h ↦ h.imp id id,
      fun h ↦ h.elim And.left fun h2 ↦ h2.elim (fun heq ↦ heq ▸ htx) htx.trans⟩
  have hdisj : Disjoint (Ioo t x) ({x} ∪ Ioi x) := by
    rw [Set.disjoint_left]; rintro u ⟨_, hux⟩ (rfl | (hxu : x < u)) <;> linarith
  have hm_right : expMeasure r ({x} ∪ Ioi x) = ENNReal.ofReal (Real.exp (-r * x)) := by
    rw [measure_union (by simp) measurableSet_Ioi, measure_singleton, zero_add,
      TauCeti.Probability.measure_Ioi_expMeasure hr]
    simp [hx0, neg_mul]
  have hm_left : expMeasure r (Ioi t) = ENNReal.ofReal (Real.exp (-r * t)) := by
    rw [TauCeti.Probability.measure_Ioi_expMeasure hr]; simp [ht, neg_mul]
  have heq : expMeasure r (Ioo t x) + ENNReal.ofReal (Real.exp (-r * x)) =
      ENNReal.ofReal (Real.exp (-r * t) - Real.exp (-r * x)) +
        ENNReal.ofReal (Real.exp (-r * x)) := by
    calc expMeasure r (Ioo t x) + ENNReal.ofReal (Real.exp (-r * x))
      _ = expMeasure r (Ioo t x) + expMeasure r ({x} ∪ Ioi x) := by rw [hm_right]
      _ = expMeasure r (Ioi t) := by
            rw [← measure_union hdisj ((measurableSet_singleton x).union measurableSet_Ioi),
              ← hsplit]
      _ = ENNReal.ofReal (Real.exp (-r * t)) := hm_left
      _ = ENNReal.ofReal (Real.exp (-r * t) - Real.exp (-r * x)) +
            ENNReal.ofReal (Real.exp (-r * x)) := by
            rw [← ENNReal.ofReal_add (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
              (Real.exp_pos _).le, sub_add_cancel]
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp heq

/-- Probability `(μ₀.prod (expMeasure r)) {z | z.2 < z.1} = ENNReal.ofReal (1 - p)` of catastrophe
prior to base completion in a single trial. -/
theorem prod_exp_failEvent {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    (μ₀.prod (expMeasure r)) {z : ℝ × ℝ | z.2 < z.1} =
      ENNReal.ofReal (1 - poissonSuccessProb μ₀ r) := by
  let _ := isProbabilityMeasure_expMeasure hr
  rw [Measure.prod_apply (isOpen_lt continuous_snd continuous_fst).measurableSet]
  have hae : (fun x ↦ expMeasure r (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.2 < z.1})) =ᵐ[μ₀]
      fun x ↦ ENNReal.ofReal (1 - Real.exp (-r * x)) := by
    filter_upwards [measure_Iic_zero_eq_zero_iff.mp hμ₀] with x hx
    change expMeasure r (Iio x) = _
    have hae_pos : ∀ᵐ u ∂expMeasure r, u ∈ Ioi (0 : ℝ) := TauCeti.Probability.ae_pos_expMeasure r
    have hrestrict : expMeasure r (Iio x) = expMeasure r (Ioo 0 x) := by
      rw [← Measure.restrict_eq_self_of_ae_mem hae_pos, Measure.restrict_apply measurableSet_Iio,
        Measure.restrict_apply measurableSet_Ioo]
      congr 1; ext u; simp [and_comm]
    rw [hrestrict, expMeasure_Ioo_of_nonneg hr le_rfl hx]; simp
  have hint : Integrable (fun x ↦ 1 - Real.exp (-r * x)) μ₀ :=
    (integrable_const 1).sub
      (integrable_exp_neg_mul_of_nonneg (measure_Iio_zero_of_measure_Iic_zero hμ₀) hr.le)
  have hnn : 0 ≤ᵐ[μ₀] fun x ↦ 1 - Real.exp (-r * x) := by
    filter_upwards [measure_Iic_zero_eq_zero_iff.mp hμ₀] with x hx
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_sub (integrable_const 1)
      (integrable_exp_neg_mul_of_nonneg (measure_Iio_zero_of_measure_Iic_zero hμ₀) hr.le)]
  simp [poissonSuccessProb_apply, contLaplace_def]

/-- Upper-tail probability `P(A > t)` of a failed attempt under Poisson resetting (`t ≥ 0`). -/
theorem measure_Ioi_poissonFailLaw {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    poissonFailLaw μ₀ r (Ioi t) =
      ENNReal.ofReal ((∫ x in Ioi t, (Real.exp (-r * t) - Real.exp (-r * x)) ∂μ₀) /
        (1 - poissonSuccessProb μ₀ r)) := by
  let _ := isProbabilityMeasure_expMeasure hr
  have hp := poissonSuccessProb_mem_Ioo hμ₀ hr
  have hE : MeasurableSet {z : ℝ × ℝ | z.2 < z.1} :=
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  rw [poissonFailLaw_def, Measure.map_apply measurable_snd measurableSet_Ioi,
    cond_apply hE, prod_exp_failEvent hμ₀ hr,
    Measure.prod_apply (hE.inter (measurable_snd measurableSet_Ioi))]
  have hae : (fun x ↦ expMeasure r
      (Prod.mk x ⁻¹' ({z : ℝ × ℝ | z.2 < z.1} ∩ Prod.snd ⁻¹' Ioi t))) =ᵐ[μ₀]
      fun x ↦ (Ioi t).indicator
        (fun y ↦ ENNReal.ofReal (Real.exp (-r * t) - Real.exp (-r * y))) x := by
    filter_upwards [measure_Iic_zero_eq_zero_iff.mp hμ₀] with x _
    have hpre : Prod.mk x ⁻¹' ({z : ℝ × ℝ | z.2 < z.1} ∩ Prod.snd ⁻¹' Ioi t) = Ioo t x := by
      ext u; simp [and_comm]
    rw [hpre]
    by_cases htx : t < x
    · rw [indicator_of_mem htx, expMeasure_Ioo_of_nonneg hr ht htx]
    · rw [indicator_of_notMem htx, Ioo_eq_empty htx, measure_empty]
  have hint_sub : IntegrableOn (fun x ↦ Real.exp (-r * t) - Real.exp (-r * x)) (Ioi t) μ₀ :=
    ((integrable_const _).sub (integrable_exp_neg_mul_of_nonneg
      (measure_Iio_zero_of_measure_Iic_zero hμ₀) hr.le)).integrableOn
  have hnn_sub : 0 ≤ᵐ[μ₀.restrict (Ioi t)] fun x ↦ Real.exp (-r * t) - Real.exp (-r * x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hx]))
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal hint_sub hnn_sub,
    ← ENNReal.ofReal_inv_of_pos (by linarith [hp.2]),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith [hp.2])), inv_mul_eq_div]

/-- `poissonFailLaw μ₀ r` is a probability measure for any positive probability law `μ₀`. -/
theorem isProbabilityMeasure_poissonFailLaw {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (poissonFailLaw μ₀ r) := by
  let _ := isProbabilityMeasure_expMeasure hr
  have hp := poissonSuccessProb_mem_Ioo hμ₀ hr
  have hne : (μ₀.prod (expMeasure r)) {z : ℝ × ℝ | z.2 < z.1} ≠ 0 := by
    rw [prod_exp_failEvent hμ₀ hr]; exact (ENNReal.ofReal_pos.mpr (by linarith [hp.2])).ne'
  let _ := cond_isProbabilityMeasure hne
  exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance

/-- `poissonFailLaw μ₀ r` puts zero mass on `(-∞, 0]` for `r > 0`. -/
theorem poissonFailLaw_Iic_zero (μ₀ : Measure ℝ) {r : ℝ} (hr : 0 < r) :
    poissonFailLaw μ₀ r (Iic 0) = 0 := by
  let _ := isProbabilityMeasure_expMeasure hr
  have hE : MeasurableSet {z : ℝ × ℝ | z.2 < z.1} :=
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  rw [poissonFailLaw_def, Measure.map_apply measurable_snd measurableSet_Iic, cond_apply hE]
  have hzero : (μ₀.prod (expMeasure r)) ({z : ℝ × ℝ | z.2 < z.1} ∩ Prod.snd ⁻¹' Iic 0) = 0 := by
    refine measure_mono_null inter_subset_right ?_
    rw [Measure.prod_apply (measurable_snd measurableSet_Iic)]
    have h0 : expMeasure r (Iic 0) = 0 :=
      measure_Iic_zero_eq_zero_iff.mpr (TauCeti.Probability.ae_pos_expMeasure r)
    change ∫⁻ _, expMeasure r (Iic 0) ∂μ₀ = 0
    simp [h0]
  rw [hzero, mul_zero]

/-- Consistency of `contGenFailLaw` under `poissonHazard r` with `poissonFailLaw`. -/
theorem contGenFailLaw_poissonHazard {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    contGenFailLaw (poissonHazard r) μ₀ = poissonFailLaw μ₀ r := by
  have hh := isContHazardMech_poissonHazard hr
  let _ := isProbabilityMeasure_contGenFailLaw hh hμ₀
  let _ := isProbabilityMeasure_poissonFailLaw hμ₀ hr
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rcases lt_or_ge t 0 with ht | ht
  · rw [measure_mono_null (Iic_subset_Iic.mpr ht.le) (contGenFailLaw_Iic_zero hh hμ₀),
      measure_mono_null (Iic_subset_Iic.mpr ht.le) (poissonFailLaw_Iic_zero μ₀ hr)]
  · have htail : contGenFailLaw (poissonHazard r) μ₀ (Ioi t) = poissonFailLaw μ₀ r (Ioi t) := by
      rw [measure_Ioi_contGenFailLaw hh hμ₀ ht, measure_Ioi_poissonFailLaw hμ₀ hr ht,
        contGenSuccessProb_poissonHazard hμ₀]
      congr 2; refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [contSurvival_poissonHazard ht, contSurvival_poissonHazard (ht.trans (mem_Ioi.mp hx).le)]
    have hu₁ : contGenFailLaw (poissonHazard r) μ₀ (Iic t) +
        contGenFailLaw (poissonHazard r) μ₀ (Ioi t) = 1 := by
      rw [← measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Iic_union_Ioi, measure_univ]
    have hu₂ : poissonFailLaw μ₀ r (Iic t) + poissonFailLaw μ₀ r (Ioi t) = 1 := by
      rw [← measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Iic_union_Ioi, measure_univ]
    exact (ENNReal.add_left_inj (measure_ne_top _ _)).mp (by rw [hu₁, ← hu₂, htail])

/-- `poissonFailLaw μ₀ r` is atomless for every measure `μ₀` since `expMeasure r` is atomless. -/
scoped instance nullSingletonClass_poissonFailLaw (μ₀ : Measure ℝ) (r : ℝ) :
    NullSingletonClass (poissonFailLaw μ₀ r) := by
  let _ : IsFiniteMeasure (expMeasure r) := by
    rcases le_or_gt r 0 with hr | hr
    · rw [expMeasure_of_nonpos hr]; infer_instance
    · let _ := isProbabilityMeasure_expMeasure hr; infer_instance
  refine ⟨fun c ↦ ?_⟩
  have hE : MeasurableSet {z : ℝ × ℝ | z.2 < z.1} :=
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  rw [poissonFailLaw_def, Measure.map_apply measurable_snd (measurableSet_singleton c),
    cond_apply hE]
  have h0 : (μ₀.prod (expMeasure r)) ({z : ℝ × ℝ | z.2 < z.1} ∩ Prod.snd ⁻¹' {c}) = 0 := by
    refine measure_mono_null inter_subset_right ?_
    have hprod : Prod.snd ⁻¹' ({c} : Set ℝ) = (univ : Set ℝ) ×ˢ ({c} : Set ℝ) := by ext z; simp
    rw [hprod, Measure.prod_prod, measure_singleton, mul_zero]
  rw [h0, mul_zero]

/-- Real-valued upper-tail probability `(poissonFailLaw μ₀ r).real (Ioi t)` for `t ≥ 0`. -/
theorem measureReal_Ioi_poissonFailLaw {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    (poissonFailLaw μ₀ r).real (Ioi t) =
      (∫ x in Ioi t, (Real.exp (-r * t) - Real.exp (-r * x)) ∂μ₀) /
        (1 - poissonSuccessProb μ₀ r) := by
  have hp := poissonSuccessProb_mem_Ioo hμ₀ hr
  have hnn : 0 ≤ (∫ x in Ioi t, (Real.exp (-r * t) - Real.exp (-r * x)) ∂μ₀) /
      (1 - poissonSuccessProb μ₀ r) := by
    refine div_nonneg (integral_nonneg_of_ae ?_) (by linarith [hp.2])
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hx]))
  rw [measureReal_def, measure_Ioi_poissonFailLaw hμ₀ hr ht, ENNReal.toReal_ofReal hnn]

/-- Real-valued closed upper-tail probability `(poissonFailLaw μ₀ r).real (Ici t)` for `t ≥ 0`. -/
theorem measureReal_Ici_poissonFailLaw {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    (poissonFailLaw μ₀ r).real (Ici t) =
      (∫ x in Ioi t, (Real.exp (-r * t) - Real.exp (-r * x)) ∂μ₀) /
        (1 - poissonSuccessProb μ₀ r) := by
  let _ := isProbabilityMeasure_poissonFailLaw hμ₀ hr
  have heq : Ici t = {t} ∪ Ioi t := by ext u; simp [le_iff_eq_or_lt]
  rw [heq, measureReal_def, measure_union (by simp) measurableSet_Ioi, measure_singleton, zero_add,
    ← measureReal_def, measureReal_Ioi_poissonFailLaw hμ₀ hr ht]

/-! ### 2. Attempt Decomposition, Independence, and Completion Law -/

/-- Attempt-decomposition product measure under Poisson resetting at rate `r`. -/
def poissonDecompMeasure (μ₀ : Measure ℝ) (r : ℝ) : Measure ContCatastropheSpace :=
  (geometricMeasure (projIcc 0 1 zero_le_one (poissonSuccessProb μ₀ r))).prod
    ((Measure.infinitePi fun _ : ℕ ↦ poissonFailLaw μ₀ r).prod (poissonSuccLaw μ₀ r))

/-- Defining equation for `poissonDecompMeasure`. -/
theorem poissonDecompMeasure_def (μ₀ : Measure ℝ) (r : ℝ) :
    poissonDecompMeasure μ₀ r =
      (geometricMeasure (projIcc 0 1 zero_le_one (poissonSuccessProb μ₀ r))).prod
        ((Measure.infinitePi fun _ : ℕ ↦ poissonFailLaw μ₀ r).prod (poissonSuccLaw μ₀ r)) := by rfl

/-- Consistency of `contGenDecompMeasure` under `poissonHazard r` with `poissonDecompMeasure`. -/
theorem contGenDecompMeasure_poissonHazard {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    contGenDecompMeasure (poissonHazard r) μ₀ = poissonDecompMeasure μ₀ r := by
  rw [contGenDecompMeasure_def, poissonDecompMeasure_def, contGenSuccessProb_poissonHazard hμ₀,
    contGenFailLaw_poissonHazard hμ₀ hr, contGenSuccLaw_poissonHazard hμ₀]

/-- `poissonDecompMeasure μ₀ r` is a probability measure for any positive probability law `μ₀`. -/
theorem isProbabilityMeasure_poissonDecompMeasure {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (poissonDecompMeasure μ₀ r) := by
  rw [← contGenDecompMeasure_poissonHazard hμ₀ hr]
  exact isProbabilityMeasure_contGenDecompMeasure (isContHazardMech_poissonHazard hr) hμ₀

/-- Marginal geometric law of failed-attempt count `N` under `poissonDecompMeasure`. -/
theorem hasLaw_fst_poissonDecompMeasure {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    HasLaw Prod.fst (geometricMeasure (projIcc 0 1 zero_le_one (poissonSuccessProb μ₀ r)))
      (poissonDecompMeasure μ₀ r) := by
  let _ := isProbabilityMeasure_poissonFailLaw hμ₀ hr
  let _ := isProbabilityMeasure_poissonSuccLaw hμ₀ hr
  exact ⟨measurable_fst.aemeasurable, by
    rw [poissonDecompMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]⟩

/-- Marginal law `poissonFailLaw μ₀ r` of the `i`-th failed attempt under `poissonDecompMeasure`. -/
theorem hasLaw_fail_poissonDecompMeasure {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) (i : ℕ) :
    HasLaw (fun ω : ContCatastropheSpace ↦ ω.2.1 i) (poissonFailLaw μ₀ r)
      (poissonDecompMeasure μ₀ r) := by
  let _ := isProbabilityMeasure_poissonFailLaw hμ₀ hr
  let _ := isProbabilityMeasure_poissonSuccLaw hμ₀ hr
  refine ⟨(((measurable_pi_apply i).comp measurable_fst).comp measurable_snd).aemeasurable, ?_⟩
  change (poissonDecompMeasure μ₀ r).map (((fun a : ℕ → ℝ ↦ a i) ∘ Prod.fst) ∘ Prod.snd) = _
  rw [poissonDecompMeasure_def,
    ← Measure.map_map ((measurable_pi_apply i).comp measurable_fst) measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul,
    ← Measure.map_map (measurable_pi_apply i) measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]

/-- Marginal law `poissonSuccLaw μ₀ r` of the final successful attempt under
`poissonDecompMeasure`. -/
theorem hasLaw_succ_poissonDecompMeasure {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    HasLaw (fun ω : ContCatastropheSpace ↦ ω.2.2) (poissonSuccLaw μ₀ r)
      (poissonDecompMeasure μ₀ r) := by
  let _ := isProbabilityMeasure_poissonFailLaw hμ₀ hr
  let _ := isProbabilityMeasure_poissonSuccLaw hμ₀ hr
  refine ⟨(measurable_snd.comp measurable_snd).aemeasurable, ?_⟩
  change (poissonDecompMeasure μ₀ r).map (Prod.snd ∘ Prod.snd) = _
  rw [poissonDecompMeasure_def, ← Measure.map_map measurable_snd measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]

/-- Independence of `N` and `((A_i)_{i ≥ 0}, B)` under `poissonDecompMeasure`. -/
theorem indepFun_fst_snd_poissonDecompMeasure {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    IndepFun Prod.fst Prod.snd (poissonDecompMeasure μ₀ r) := by
  let _ := isProbabilityMeasure_poissonFailLaw hμ₀ hr
  let _ := isProbabilityMeasure_poissonSuccLaw hμ₀ hr
  rw [poissonDecompMeasure_def]; exact indepFun_prod measurable_id measurable_id

/-- Independence of the failed-attempt sequence `(A_i)_{i ≥ 0}` and final successful attempt `B`. -/
theorem indepFun_failSeq_succ_poissonDecompMeasure {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    IndepFun (fun ω : ContCatastropheSpace ↦ ω.2.1) (fun ω : ContCatastropheSpace ↦ ω.2.2)
      (poissonDecompMeasure μ₀ r) := by
  let _ := isProbabilityMeasure_poissonFailLaw hμ₀ hr
  let _ := isProbabilityMeasure_poissonSuccLaw hμ₀ hr
  have hind := indepFun_prod (μ := Measure.infinitePi fun _ : ℕ ↦ poissonFailLaw μ₀ r)
    (ν := poissonSuccLaw μ₀ r) measurable_id measurable_id
  have hmap : (poissonDecompMeasure μ₀ r).map Prod.snd =
      (Measure.infinitePi fun _ : ℕ ↦ poissonFailLaw μ₀ r).prod (poissonSuccLaw μ₀ r) := by
    rw [poissonDecompMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]
  rw [← hmap] at hind
  exact (indepFun_map_iff_comp measurable_snd.aemeasurable (by fun_prop) (by fun_prop)).mp hind

/-- Mutual independence of the failed-attempt durations `(A_i)_{i ≥ 0}` under
`poissonDecompMeasure`. -/
theorem iIndepFun_fail_poissonDecompMeasure {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    iIndepFun (fun (i : ℕ) (ω : ContCatastropheSpace) ↦ ω.2.1 i)
      (poissonDecompMeasure μ₀ r) := by
  let _ := isProbabilityMeasure_poissonFailLaw hμ₀ hr
  let _ := isProbabilityMeasure_poissonSuccLaw hμ₀ hr
  let _ := isProbabilityMeasure_poissonDecompMeasure hμ₀ hr
  have hm : AEMeasurable (fun ω : ContCatastropheSpace ↦ ω.2.1) (poissonDecompMeasure μ₀ r) :=
    (measurable_fst.comp measurable_snd).aemeasurable
  refine (iIndepFun_iff_hasLaw_Pi_infinitePi
    (fun i ↦ hasLaw_fail_poissonDecompMeasure hμ₀ hr i) hm).mpr ⟨hm, ?_⟩
  change (poissonDecompMeasure μ₀ r).map (Prod.fst ∘ Prod.snd) = _
  rw [poissonDecompMeasure_def, ← Measure.map_map measurable_fst measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]

/-- Completion-time law under Poisson resetting at rate `r` and base law `μ₀`. -/
def poissonCompletionLaw (μ₀ : Measure ℝ) (r : ℝ) : Measure ℝ :=
  (poissonDecompMeasure μ₀ r).map contDecompCompletionTime

/-- Defining equation for `poissonCompletionLaw`. -/
theorem poissonCompletionLaw_def (μ₀ : Measure ℝ) (r : ℝ) :
    poissonCompletionLaw μ₀ r = (poissonDecompMeasure μ₀ r).map contDecompCompletionTime := by rfl

/-- Consistency of `contGenCompletionLaw` under `poissonHazard r` with `poissonCompletionLaw`. -/
theorem contGenCompletionLaw_poissonHazard {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    contGenCompletionLaw (poissonHazard r) μ₀ = poissonCompletionLaw μ₀ r := by
  rw [contGenCompletionLaw_def, poissonCompletionLaw_def, contGenDecompMeasure_poissonHazard hμ₀ hr]

/-- `poissonCompletionLaw μ₀ r` is a probability measure for any positive probability law `μ₀`. -/
theorem isProbabilityMeasure_poissonCompletionLaw {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (poissonCompletionLaw μ₀ r) := by
  rw [← contGenCompletionLaw_poissonHazard hμ₀ hr]
  exact isProbabilityMeasure_contGenCompletionLaw (isContHazardMech_poissonHazard hr) hμ₀

/-- `poissonCompletionLaw μ₀ r` puts zero mass on `(-∞, 0]`. -/
theorem poissonCompletionLaw_Iic_zero {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    poissonCompletionLaw μ₀ r (Iic 0) = 0 := by
  rw [← contGenCompletionLaw_poissonHazard hμ₀ hr]
  exact contGenCompletionLaw_Iic_zero (isContHazardMech_poissonHazard hr) hμ₀

/-- An atomless positive base law `μ₀` induces an atomless completion law
`poissonCompletionLaw μ₀ r`. -/
theorem nullSingletonClass_poissonCompletionLaw {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    [NullSingletonClass μ₀] (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    NullSingletonClass (poissonCompletionLaw μ₀ r) := by
  let _ := isProbabilityMeasure_poissonFailLaw hμ₀ hr
  let _ := isProbabilityMeasure_poissonSuccLaw hμ₀ hr
  let _ := nullSingletonClass_poissonSuccLaw μ₀ r
  refine ⟨fun c ↦ ?_⟩
  rw [poissonCompletionLaw_def,
    Measure.map_apply measurable_contDecompCompletionTime (measurableSet_singleton c),
    poissonDecompMeasure_def,
    Measure.prod_apply (measurable_contDecompCompletionTime (measurableSet_singleton c))]
  have h0 : ∀ n : ℕ, ((Measure.infinitePi fun _ : ℕ ↦ poissonFailLaw μ₀ r).prod
      (poissonSuccLaw μ₀ r)) (Prod.mk n ⁻¹' (contDecompCompletionTime ⁻¹' {c})) = 0 := fun n ↦ by
    have hm_n : MeasurableSet (Prod.mk n ⁻¹' (contDecompCompletionTime ⁻¹' ({c} : Set ℝ))) :=
      (measurable_contDecompCompletionTime.comp measurable_prodMk_left) (measurableSet_singleton c)
    rw [Measure.prod_apply hm_n]
    have hslice : ∀ a : ℕ → ℝ, poissonSuccLaw μ₀ r
        (Prod.mk a ⁻¹' (Prod.mk n ⁻¹' (contDecompCompletionTime ⁻¹' ({c} : Set ℝ)))) = 0 :=
      fun a ↦ by
        have heq_set : Prod.mk a ⁻¹' (Prod.mk n ⁻¹' (contDecompCompletionTime ⁻¹' ({c} : Set ℝ))) =
            {c - ∑ i ∈ Finset.range n, a i} := by
          ext b; simp only [mem_preimage, mem_singleton_iff, contDecompCompletionTime_apply]
          constructor <;> intro h <;> linarith
        rw [heq_set, measure_singleton]
    simp [hslice]
  simp [h0]

end Papers.arxiv_2609_16566
