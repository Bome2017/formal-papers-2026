module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Akame Mfoumou, David Holcman,
   "Accelerated Simulation Algorithms for Extreme First-Passage Problems with General Emission
   Profiles", arXiv:2605.25295, https://arxiv.org/abs/2605.25295v1, DOI:
   https://doi.org/10.1098/rspa.2025.0990. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Levy.Basic
public import TauCeti.Probability.HasLaw

import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Extreme First-Passage Sampling under Uniform Exponential Killing

Uniform exponential killing, online candidate-filtering recursion, rejection-and-sorting
order-statistic laws, killing-rate stochastic dominance, and 1D Brownian Lévy first-passage
instantiation under standard Lean axioms for *Accelerated Simulation Algorithms for Extreme
First-Passage Problems with General Emission Profiles* (`arXiv:2605.25295`,
Emmanuel Akame Mfoumou and David Holcman).

## Main declarations

* `killedEscapePdf`, `killedEscapeMeasure`, `isProbabilityMeasure_killedEscapeMeasure`,
  `antitoneOn_survivalBeforeKilling`, `cdf_killedEscape_mono`, `measureReal_lt_killingTime`,
  `measureReal_mem_and_lt_killingTime`, `map_cond_lt_killingTime_eq_withDensity`,
  `hasLaw_orderStatistics_cond_lt_killingTime`, `measureReal_forall_not_le_and_lt_killingTime`,
  `measureReal_forall_not_le_and_lt_killingTime_mono`.
* `survivingIndices`, `survivingEscape`, `survivingEscapeList`, `survivingCandidatesAfter`,
  `nextSurvivingEscape`, `strictMono_survivingEscape`, `survivingEscape_zero_eq_min'`,
  `survivingEscape_succ_eq_nextSurvivingEscape`, `mergeSort_survivingEscapeList`,
  `orderStatistic_survivingEscape`.
* `survivalBeforeKilling_levyPDFReal_pos`, `survivalBeforeKilling_levyPDFReal_lt_one`,
  `measureReal_lt_killingTime_levyMeasure`, `map_cond_lt_killingTime_levyMeasure_eq_withDensity`,
  `cdf_killedEscape_levyMeasure_mono`, `hasLaw_orderStatistics_cond_lt_killingTime_levyMeasure`,
  `canonical_prod_levyMeasure_killing`.

## Source correspondence (`ProcRoyalrevision2026FINALnoredArxiv.tex`, `arXiv:2605.25295`)

* Section 4, lines 457–472 (lifetime eq. 467, online minimum eq. 471): `survivingIndices`,
  `survivingEscape`, `survivingCandidatesAfter`, `nextSurvivingEscape`,
  `strictMono_survivingEscape`, `survivingEscape_zero_eq_min'`,
  `survivingEscape_succ_eq_nextSurvivingEscape`.
* Section 4, lines 473–504 (survival eq. 475, density eq. 479, rejection-and-sorting lines
  483–496): `killedEscapePdf`, `killedEscapeMeasure`, `measureReal_lt_killingTime`,
  `measureReal_mem_and_lt_killingTime`, `map_cond_lt_killingTime_eq_withDensity`,
  `hasLaw_orderStatistics_cond_lt_killingTime`, `measureReal_forall_not_le_and_lt_killingTime`,
  `survivingEscapeList`, `mergeSort_survivingEscapeList`, `orderStatistic_survivingEscape`.
* Section 6.2, lines 768–771 (killing-rate filter shift) and 1D Brownian Lévy instantiation:
  `antitoneOn_survivalBeforeKilling`, `cdf_killedEscape_mono`,
  `measureReal_forall_not_le_and_lt_killingTime_mono`,
  `survivalBeforeKilling_levyPDFReal_pos`, `survivalBeforeKilling_levyPDFReal_lt_one`,
  `measureReal_lt_killingTime_levyMeasure`, `map_cond_lt_killingTime_levyMeasure_eq_withDensity`,
  `cdf_killedEscape_levyMeasure_mono`, `hasLaw_orderStatistics_cond_lt_killingTime_levyMeasure`,
  `canonical_prod_levyMeasure_killing`.
-/

public section

namespace Papers.arxiv_2605_25295

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal

/-! ### 1. Uniform Exponential Killing, Effective Density, and Rejection-Sampling Laws -/

/-- Effective unnormalized sub-probability density `f t * exp (-γ * t)` under killing rate `γ`. -/
noncomputable def killedEscapePdf (f : ℝ → ℝ) (γ t : ℝ) : ℝ := f t * Real.exp (-γ * t)

theorem killedEscapePdf_def (f : ℝ → ℝ) (γ : ℝ) :
    killedEscapePdf f γ = fun t ↦ f t * Real.exp (-γ * t) := (rfl)

@[simp] theorem killedEscapePdf_apply (f : ℝ → ℝ) (γ t : ℝ) :
    killedEscapePdf f γ t = f t * Real.exp (-γ * t) := (rfl)

/-- Conditional escape-time probability measure on `ℝ` given survival before killing at rate `γ`. -/
noncomputable def killedEscapeMeasure (f : ℝ → ℝ) (γ : ℝ) : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal
    (if 0 < t then f t * Real.exp (-γ * t) / (∫ s in Set.Ioi 0, f s * Real.exp (-γ * s)) else 0)

theorem killedEscapeMeasure_def (f : ℝ → ℝ) (γ : ℝ) :
    killedEscapeMeasure f γ = volume.withDensity fun t ↦ ENNReal.ofReal
      (if 0 < t then f t * Real.exp (-γ * t) / (∫ s in Set.Ioi 0, f s * Real.exp (-γ * s))
      else 0) := (rfl)

section ExponentialKilling

private lemma cond_pi_univ_pi {ι α : Type*} [Fintype ι] [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s) (hs0 : ν s ≠ 0) :
    cond (Measure.pi fun _ : ι ↦ ν) (Set.univ.pi fun _ : ι ↦ s) =
      Measure.pi fun _ : ι ↦ cond ν s := by
  let _ : IsProbabilityMeasure (cond ν s) := cond_isProbabilityMeasure hs0
  refine (Measure.pi_eq fun t ht ↦ ?_).symm
  rw [cond_apply (MeasurableSet.univ_pi fun _ ↦ hs),
    show (Set.univ.pi fun _ : ι ↦ s) ∩ Set.univ.pi t = Set.univ.pi fun i ↦ s ∩ t i by
      ext x; simp [forall_and],
    Measure.pi_pi, Measure.pi_pi, Finset.prod_const, Finset.card_univ, ENNReal.inv_pow,
    show (ν s)⁻¹ ^ Fintype.card ι = ∏ _ : ι, (ν s)⁻¹ by simp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (cond_apply hs ν (t i)).symm

private lemma integrableOn_Ioi_mul_exp_neg {f : ℝ → ℝ} (hf_int : Integrable f volume)
    (hf0 : ∀ t, 0 ≤ f t) (hf_meas : Measurable f) {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun t ↦ f t * Real.exp (-γ * t)) (Set.Ioi 0) volume := by
  refine hf_int.integrableOn.mono' ((hf_meas.mul (Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_id))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have := hf0 t; have := Real.exp_le_one_iff.mpr (by nlinarith [ht.out, hγ] : -γ * t ≤ 0)
  rw [Real.norm_of_nonneg (by positivity)]
  exact (by gcongr : f t * Real.exp (-γ * t) ≤ f t * 1).trans_eq (mul_one _)

/-- **Monotone decrease of survival fraction with killing rate**: for a nonnegative integrable
measurable density `f`, `γ ↦ ∫ t in (0, ∞), f t * exp (-γ * t)` is antitone on `(0, ∞)`. -/
theorem antitoneOn_survivalBeforeKilling {f : ℝ → ℝ} (hf_int : Integrable f volume)
    (hf0 : ∀ t, 0 ≤ f t) (hf_meas : Measurable f) :
    AntitoneOn (fun γ ↦ ∫ t in Set.Ioi 0, f t * Real.exp (-γ * t)) (Set.Ioi 0) :=
  fun _ hγ₁ _ hγ₂ hγ ↦ setIntegral_mono_on (integrableOn_Ioi_mul_exp_neg hf_int hf0 hf_meas hγ₂)
    (integrableOn_Ioi_mul_exp_neg hf_int hf0 hf_meas hγ₁) measurableSet_Ioi fun t ht ↦
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.out, hγ])) (hf0 t)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}

private lemma measure_prod_mem_and_lt_eq_ofReal
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (hf0 : ∀ t, 0 ≤ f t)
    (hf_neg : ∀ t < 0, f t = 0) (hf_meas : Measurable f) {γ : ℝ} (hγ : 0 < γ) {B : Set ℝ}
    (hB : MeasurableSet B) : (μ.prod (expMeasure γ)) {p : ℝ × ℝ | p.1 ∈ B ∧ p.1 < p.2} =
      ENNReal.ofReal (∫ t in B ∩ Set.Ioi 0, f t * Real.exp (-γ * t)) := by
  let _ : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hγ
  have hf_int := integrable_of_eq_withDensity hμ hf_meas.aemeasurable (ae_of_all _ hf0)
  have hμ_Ioi : μ = (volume.restrict (Set.Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (f t)) := by
    rw [← withDensity_indicator measurableSet_Ioi, hμ]; refine withDensity_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht0
    by_cases ht : 0 < t
    · exact (Set.indicator_of_mem (s := Set.Ioi (0 : ℝ)) ht (fun t ↦ ENNReal.ofReal (f t))).symm
    · rw [Set.indicator_of_notMem (s := Set.Ioi (0 : ℝ)) ht (fun t ↦ ENNReal.ofReal (f t)),
        hf_neg t (lt_of_le_of_ne (not_lt.mp ht) ht0), ENNReal.ofReal_zero]
  let E : Set (ℝ × ℝ) := {p | p.1 ∈ B ∧ p.1 < p.2}
  have hE : MeasurableSet E :=
    (hB.preimage measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd)
  have htail : Measurable (fun t : ℝ ↦ expMeasure γ (Set.Ioi t)) :=
    (Antitone.measurable fun _ _ h ↦ measure_mono (Set.Ioi_subset_Ioi h))
  have hslice (t : ℝ) : expMeasure γ (Prod.mk t ⁻¹' E) =
      B.indicator (fun t ↦ expMeasure γ (Set.Ioi t)) t := by
    by_cases ht : t ∈ B
    · rw [Set.indicator_of_mem ht]; congr 1; ext v; simp [E, ht]
    · rw [Set.indicator_of_notMem ht,
        Set.eq_empty_of_forall_notMem fun v (hv : v ∈ Prod.mk t ⁻¹' E) ↦ ht hv.1, measure_empty]
  rw [Measure.prod_apply hE]; simp_rw [hslice]
  rw [lintegral_indicator hB, hμ_Ioi,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hf_meas.ennreal_ofReal htail hB,
    Measure.restrict_restrict hB, ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_Ioi_mul_exp_neg hf_int hf0 hf_meas hγ).mono_set Set.inter_subset_right)
      (ae_of_all _ fun t ↦ by have := hf0 t; positivity)]
  refine setLIntegral_congr_fun (hB.inter measurableSet_Ioi) fun t ht ↦ ?_
  simp only [Pi.mul_apply, measure_Ioi_expMeasure hγ,
    ite_eq_left_iff.mpr fun h ↦ absurd ht.2.le h, ← neg_mul, ← ENNReal.ofReal_mul (hf0 t)]

private lemma measure_prod_lt_eq_ofReal
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (hf0 : ∀ t, 0 ≤ f t)
    (hf_neg : ∀ t < 0, f t = 0) (hf_meas : Measurable f) {γ : ℝ} (hγ : 0 < γ) :
    (μ.prod (expMeasure γ)) {p : ℝ × ℝ | p.1 < p.2} =
      ENNReal.ofReal (∫ t in Set.Ioi 0, f t * Real.exp (-γ * t)) := by
  rw [show {p : ℝ × ℝ | p.1 < p.2} = {p : ℝ × ℝ | p.1 ∈ Set.univ ∧ p.1 < p.2} by ext p; simp,
    measure_prod_mem_and_lt_eq_ofReal hμ hf0 hf_neg hf_meas hγ MeasurableSet.univ, Set.univ_inter]

private lemma killedEscapeMeasure_apply
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (hf0 : ∀ t, 0 ≤ f t)
    (hf_meas : Measurable f) {γ : ℝ} (hγ : 0 < γ)
    (hZ : 0 < ∫ s in Set.Ioi 0, f s * Real.exp (-γ * s)) {B : Set ℝ} (hB : MeasurableSet B) :
    killedEscapeMeasure f γ B = ENNReal.ofReal ((∫ t in B ∩ Set.Ioi 0, f t * Real.exp (-γ * t)) /
      (∫ s in Set.Ioi 0, f s * Real.exp (-γ * s))) := by
  let Z := ∫ s in Set.Ioi 0, f s * Real.exp (-γ * s)
  have hf_int := integrable_of_eq_withDensity hμ hf_meas.aemeasurable (ae_of_all _ hf0)
  have hind : (fun t : ℝ ↦ ENNReal.ofReal (if 0 < t then f t * Real.exp (-γ * t) / Z else 0)) =
      (Set.Ioi 0).indicator (fun t ↦ ENNReal.ofReal (f t * Real.exp (-γ * t) / Z)) := by
    funext t; by_cases ht : 0 < t <;> simp [ht]
  rw [killedEscapeMeasure_def, withDensity_apply _ hB, hind, lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Set.inter_comm (Set.Ioi 0) B,
    ← ofReal_integral_eq_lintegral_ofReal (((integrableOn_Ioi_mul_exp_neg hf_int hf0 hf_meas
      hγ).mono_set Set.inter_subset_right).div_const Z)
      (ae_of_all _ fun t ↦ div_nonneg (by have := hf0 t; positivity) hZ.le), integral_div]

/-- When the survival integral is positive, `killedEscapeMeasure f γ` is a probability measure. -/
theorem isProbabilityMeasure_killedEscapeMeasure
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (hf0 : ∀ t, 0 ≤ f t)
    (hf_meas : Measurable f) {γ : ℝ} (hγ : 0 < γ)
    (hZ : 0 < ∫ s in Set.Ioi 0, f s * Real.exp (-γ * s)) :
    IsProbabilityMeasure (killedEscapeMeasure f γ) :=
  ⟨by rw [killedEscapeMeasure_apply hμ hf0 hf_meas hγ hZ MeasurableSet.univ, Set.univ_inter,
        div_self hZ.ne', ENNReal.ofReal_one]⟩

private lemma map_fst_cond_prod_lt_eq_killedEscapeMeasure
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (hf0 : ∀ t, 0 ≤ f t)
    (hf_neg : ∀ t < 0, f t = 0) (hf_meas : Measurable f) {γ : ℝ} (hγ : 0 < γ)
    (hZ : 0 < ∫ s in Set.Ioi 0, f s * Real.exp (-γ * s)) :
    (cond (μ.prod (expMeasure γ)) {p : ℝ × ℝ | p.1 < p.2}).map Prod.fst =
      killedEscapeMeasure f γ := by
  ext B hB; rw [Measure.map_apply measurable_fst hB,
    cond_apply (measurableSet_lt measurable_fst measurable_snd),
    killedEscapeMeasure_apply hμ hf0 hf_meas hγ hZ hB,
    show {p : ℝ × ℝ | p.1 < p.2} ∩ Prod.fst ⁻¹' B = {p : ℝ × ℝ | p.1 ∈ B ∧ p.1 < p.2} by
      ext p; simp [and_comm],
    measure_prod_mem_and_lt_eq_ofReal hμ hf0 hf_neg hf_meas hγ hB,
    measure_prod_lt_eq_ofReal hμ hf0 hf_neg hf_meas hγ,
    ENNReal.ofReal_div_of_pos hZ, ENNReal.div_eq_inv_mul]

/-- **Stochastic filter shift toward faster arrivals under increasing killing rate**: for
`0 < γ₁ ≤ γ₂` with positive survival probability at `γ₂`, `cdf (killedEscapeMeasure f γ₁) t ≤
cdf (killedEscapeMeasure f γ₂) t` for all `t : ℝ`. -/
theorem cdf_killedEscape_mono (hμ : μ = volume.withDensity fun s ↦ ENNReal.ofReal (f s))
    (hf0 : ∀ s, 0 ≤ f s) (hf_meas : Measurable f) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂)
    (hZ₂ : 0 < ∫ s in Set.Ioi 0, f s * Real.exp (-γ₂ * s)) (t : ℝ) :
    cdf (killedEscapeMeasure f γ₁) t ≤ cdf (killedEscapeMeasure f γ₂) t := by
  have hγ₂ : 0 < γ₂ := lt_of_lt_of_le hγ₁ hγ
  have hf_int := integrable_of_eq_withDensity hμ hf_meas.aemeasurable (ae_of_all _ hf0)
  have hint1 := integrableOn_Ioi_mul_exp_neg hf_int hf0 hf_meas hγ₁
  have hint2 := integrableOn_Ioi_mul_exp_neg hf_int hf0 hf_meas hγ₂
  have hZ₁ : 0 < ∫ s in Set.Ioi 0, f s * Real.exp (-γ₁ * s) :=
    lt_of_lt_of_le hZ₂ (antitoneOn_survivalBeforeKilling hf_int hf0 hf_meas hγ₁ hγ₂ hγ)
  have hcdf_eq (γ : ℝ) (hγ_pos : 0 < γ) (hZ : 0 < ∫ s in Set.Ioi 0, f s * Real.exp (-γ * s)) :
      cdf (killedEscapeMeasure f γ) t = (∫ u in Set.Ioc 0 t, f u * Real.exp (-γ * u)) /
        (∫ s in Set.Ioi 0, f s * Real.exp (-γ * s)) := by
    let _ := isProbabilityMeasure_killedEscapeMeasure hμ hf0 hf_meas hγ_pos hZ
    rw [cdf_eq_real, measureReal_def,
      killedEscapeMeasure_apply hμ hf0 hf_meas hγ_pos hZ measurableSet_Iic,
      Set.inter_comm (Set.Iic t) (Set.Ioi 0), Set.Ioi_inter_Iic,
      ENNReal.toReal_ofReal (div_nonneg
        (integral_nonneg fun u ↦ by have := hf0 u; positivity) hZ.le)]
  rw [hcdf_eq γ₁ hγ₁ hZ₁, hcdf_eq γ₂ hγ₂ hZ₂]; rcases le_or_gt t 0 with ht | ht
  · rw [Set.Ioc_eq_empty (not_lt.mpr ht), setIntegral_empty, setIntegral_empty, zero_div, zero_div]
  · let A (γ : ℝ) := ∫ u in Set.Ioc 0 t, f u * Real.exp (-γ * u)
    let B (γ : ℝ) := ∫ v in Set.Ioi t, f v * Real.exp (-γ * v)
    have hZ_split (γ : ℝ)
        (hint : IntegrableOn (fun s ↦ f s * Real.exp (-γ * s)) (Set.Ioi 0) volume) :
        (∫ s in Set.Ioi 0, f s * Real.exp (-γ * s)) = A γ + B γ := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi ht.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hint.mono_set Set.Ioc_subset_Ioi_self)
        (hint.mono_set (Set.Ioi_subset_Ioi ht.le))]
    have hexp_int {S : Set ℝ} (hS : MeasurableSet S) (hsub : S ⊆ Set.Ioi 0) {α β c : ℝ}
        (hα : 0 < α) (hβ : 0 < β) (hle : ∀ u ∈ S, -α * u ≤ c + -β * u) :
        (∫ u in S, f u * Real.exp (-α * u)) ≤ Real.exp c * ∫ u in S, f u * Real.exp (-β * u) := by
      rw [← integral_const_mul]; refine setIntegral_mono_on
        ((integrableOn_Ioi_mul_exp_neg hf_int hf0 hf_meas hα).mono_set hsub)
        (((integrableOn_Ioi_mul_exp_neg hf_int hf0 hf_meas hβ).mono_set hsub).const_mul _)
        hS fun u hu ↦ (mul_le_mul_of_nonneg_left
          ((Real.exp_le_exp.mpr (hle u hu)).trans_eq (Real.exp_add c (-β * u)))
          (hf0 u)).trans_eq (by ring)
    have hA_le : A γ₁ ≤ Real.exp ((γ₂ - γ₁) * t) * A γ₂ :=
      hexp_int measurableSet_Ioc Set.Ioc_subset_Ioi_self hγ₁ hγ₂ (c := (γ₂ - γ₁) * t)
        fun u hu ↦ by nlinarith [hu.2, hγ]
    have hB_le : B γ₂ ≤ Real.exp (-((γ₂ - γ₁) * t)) * B γ₁ :=
      hexp_int measurableSet_Ioi (Set.Ioi_subset_Ioi ht.le) hγ₂ hγ₁ (c := -((γ₂ - γ₁) * t))
        fun v hv ↦ by nlinarith [hv.out, hγ]
    have hB_nn : 0 ≤ B γ₂ := setIntegral_nonneg measurableSet_Ioi fun v _ ↦ by
      have := hf0 v; positivity
    have hA_nn : 0 ≤ A γ₂ := setIntegral_nonneg measurableSet_Ioc fun u _ ↦ by
      have := hf0 u; positivity
    have hmul := mul_le_mul hA_le hB_le hB_nn (mul_nonneg (Real.exp_pos _).le hA_nn)
    have hcancel : Real.exp ((γ₂ - γ₁) * t) * A γ₂ * (Real.exp (-((γ₂ - γ₁) * t)) * B γ₁) =
        A γ₂ * B γ₁ := by
      rw [show Real.exp ((γ₂ - γ₁) * t) * A γ₂ * (Real.exp (-((γ₂ - γ₁) * t)) * B γ₁) =
        (Real.exp ((γ₂ - γ₁) * t) * Real.exp (-((γ₂ - γ₁) * t))) * (A γ₂ * B γ₁) by ring,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [div_le_div_iff₀ hZ₁ hZ₂, hZ_split γ₁ hint1, hZ_split γ₂ hint2]; linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Observed sub-probability escape distribution under exponential killing**. -/
theorem measureReal_mem_and_lt_killingTime
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (hf0 : ∀ t, 0 ≤ f t)
    (hf_neg : ∀ t < 0, f t = 0) (hf_meas : Measurable f) {γ : ℝ} (hγ : 0 < γ)
    {τ' τDeath : Ω → ℝ} (hτ' : HasLaw τ' μ P) (hDeath : HasLaw τDeath (expMeasure γ) P)
    (hindep : IndepFun τ' τDeath P) {B : Set ℝ} (hB : MeasurableSet B) :
    P.real {ω | τ' ω ∈ B ∧ τ' ω < τDeath ω} = ∫ t in B ∩ Set.Ioi 0, killedEscapePdf f γ t := by
  let _ : IsProbabilityMeasure P := hτ'.isProbabilityMeasure
  have hE : MeasurableSet {p : ℝ × ℝ | p.1 ∈ B ∧ p.1 < p.2} :=
    (hB.preimage measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd)
  rw [(hindep.hasLaw_prod hτ' hDeath).measureReal_eq (p := fun p ↦ p.1 ∈ B ∧ p.1 < p.2) hE,
    measureReal_def, measure_prod_mem_and_lt_eq_ofReal hμ hf0 hf_neg hf_meas hγ hB,
    ENNReal.toReal_ofReal (integral_nonneg fun t ↦ by have := hf0 t; positivity)]; rfl

/-- **Survival probability before exponential killing**:
`P.real {τ' < τDeath} = ∫ t in (0, ∞), f t * exp (-γ * t)`. -/
theorem measureReal_lt_killingTime
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (hf0 : ∀ t, 0 ≤ f t)
    (hf_neg : ∀ t < 0, f t = 0) (hf_meas : Measurable f) {γ : ℝ} (hγ : 0 < γ)
    {τ' τDeath : Ω → ℝ} (hτ' : HasLaw τ' μ P) (hDeath : HasLaw τDeath (expMeasure γ) P)
    (hindep : IndepFun τ' τDeath P) :
    P.real {ω | τ' ω < τDeath ω} = ∫ t in Set.Ioi 0, f t * Real.exp (-γ * t) := by
  simpa only [Set.mem_univ, true_and, Set.univ_inter, killedEscapePdf_apply] using
    measureReal_mem_and_lt_killingTime hμ hf0 hf_neg hf_meas hγ hτ' hDeath hindep MeasurableSet.univ

/-- **Rejection-sampling conditional escape law**: conditioning `P` on `{ω | τ' ω < τDeath ω}`
pushes `τ'` forward to the normalized exponentially tilted density on `(0, ∞)`. -/
theorem map_cond_lt_killingTime_eq_withDensity
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (hf0 : ∀ t, 0 ≤ f t)
    (hf_neg : ∀ t < 0, f t = 0) (hf_meas : Measurable f) {γ : ℝ} (hγ : 0 < γ)
    {τ' τDeath : Ω → ℝ} (hτ' : HasLaw τ' μ P) (hDeath : HasLaw τDeath (expMeasure γ) P)
    (hindep : IndepFun τ' τDeath P) (hZ : 0 < ∫ t in Set.Ioi 0, f t * Real.exp (-γ * t)) :
    (cond P {ω | τ' ω < τDeath ω}).map τ' = volume.withDensity (fun t ↦ ENNReal.ofReal
      (if 0 < t then f t * Real.exp (-γ * t) / (∫ s in Set.Ioi 0, f s * Real.exp (-γ * s))
      else 0)) := by
  let _ : IsProbabilityMeasure P := hτ'.isProbabilityMeasure
  have hcond := (hindep.hasLaw_prod hτ' hDeath).cond
    (s := {p : ℝ × ℝ | p.1 < p.2}) (measurableSet_lt measurable_fst measurable_snd)
  exact ((hasLaw_map measurable_fst.aemeasurable).fun_comp hcond).map_eq.trans
    (map_fst_cond_prod_lt_eq_killedEscapeMeasure hμ hf0 hf_neg hf_meas hγ hZ)

/-- **Multi-particle rejection-sampling order-statistic law**: sorting `k` surviving escape times
has the exact joint order-statistic law of `k` i.i.d. draws from `killedEscapeMeasure f γ`. -/
theorem hasLaw_orderStatistics_cond_lt_killingTime [IsProbabilityMeasure P]
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (hf0 : ∀ t, 0 ≤ f t)
    (hf_neg : ∀ t < 0, f t = 0) (hf_meas : Measurable f) {γ : ℝ} (hγ : 0 < γ)
    {k : ℕ} {τ' τDeath : Fin k → Ω → ℝ}
    (hindep_pairs : iIndepFun (fun i ω ↦ (τ' i ω, τDeath i ω)) P)
    (hpair_indep : ∀ i, IndepFun (τ' i) (τDeath i) P) (hτ' : ∀ i, HasLaw (τ' i) μ P)
    (hDeath : ∀ i, HasLaw (τDeath i) (expMeasure γ) P)
    (hZ : 0 < ∫ t in Set.Ioi 0, f t * Real.exp (-γ * t)) :
    HasLaw (fun ω (j : Fin k) ↦ orderStatistic j (fun i ↦ τ' i ω))
      ((Measure.pi fun _ : Fin k ↦ killedEscapeMeasure f γ).map (fun x j ↦ orderStatistic j x))
      (cond P {ω | ∀ i : Fin k, τ' i ω < τDeath i ω}) := by
  let _ : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hγ
  let ν : Measure (ℝ × ℝ) := μ.prod (expMeasure γ); let s : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hs_meas : MeasurableSet s := measurableSet_lt measurable_fst measurable_snd
  have hs0 : ν s ≠ 0 := by
    rw [measure_prod_lt_eq_ofReal hμ hf0 hf_neg hf_meas hγ]; exact (ENNReal.ofReal_pos.mpr hZ).ne'
  have hcond := (hindep_pairs.hasLaw_pi fun i ↦
    (hpair_indep i).hasLaw_prod (hτ' i) (hDeath i)).cond (s := Set.univ.pi fun _ : Fin k ↦ s)
    (MeasurableSet.univ_pi fun _ ↦ hs_meas)
  rw [cond_pi_univ_pi ν hs_meas hs0] at hcond
  have hfst_pi_meas : Measurable (fun z : Fin k → ℝ × ℝ ↦ fun i : Fin k ↦ (z i).1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  let _ : IsProbabilityMeasure (cond ν s) := cond_isProbabilityMeasure hs0
  have hmap_pi : (Measure.pi fun _ : Fin k ↦ cond ν s).map (fun z i ↦ (z i).1) =
      Measure.pi fun _ : Fin k ↦ killedEscapeMeasure f γ := by
    rw [Measure.pi_map_pi fun _ ↦ measurable_fst.aemeasurable]; congr 1; funext _
    exact map_fst_cond_prod_lt_eq_killedEscapeMeasure hμ hf0 hf_neg hf_meas hγ hZ
  have h1 := (hasLaw_map hfst_pi_meas.aemeasurable).fun_comp hcond
  rw [hmap_pi, show (fun ω (i : Fin k) ↦ (τ' i ω, τDeath i ω)) ⁻¹' (Set.univ.pi fun _ ↦ s) =
    {ω | ∀ i : Fin k, τ' i ω < τDeath i ω} by ext ω; simp [s]] at h1
  exact (hasLaw_map (measurable_pi_iff.mpr fun j ↦
    measurable_orderStatistic j).aemeasurable).fun_comp h1

/-- **`n`-particle killed fastest-arrival survival probability**. -/
theorem measureReal_forall_not_le_and_lt_killingTime [IsProbabilityMeasure P]
    (hμ : μ = volume.withDensity fun s ↦ ENNReal.ofReal (f s)) (hf0 : ∀ s, 0 ≤ f s)
    (hf_neg : ∀ s < 0, f s = 0) (hf_meas : Measurable f) {γ : ℝ} (hγ : 0 < γ)
    {n : ℕ} {τ' τDeath : Fin n → Ω → ℝ}
    (hindep_pairs : iIndepFun (fun i ω ↦ (τ' i ω, τDeath i ω)) P)
    (hpair_indep : ∀ i, IndepFun (τ' i) (τDeath i) P) (hτ' : ∀ i, HasLaw (τ' i) μ P)
    (hDeath : ∀ i, HasLaw (τDeath i) (expMeasure γ) P) (t : ℝ) :
    P.real {ω | ∀ i : Fin n, ¬ (τ' i ω ≤ t ∧ τ' i ω < τDeath i ω)} =
      (1 - ∫ s in Set.Ioc 0 t, f s * Real.exp (-γ * s)) ^ n := by
  let _ : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hγ
  have hpi_pairs := hindep_pairs.hasLaw_pi fun i ↦ (hpair_indep i).hasLaw_prod (hτ' i) (hDeath i)
  let A : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Iic t ∧ p.1 < p.2}
  have hA_meas : MeasurableSet A :=
    (measurableSet_Iic.preimage measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  have hcompl_meas : MeasurableSet {z : Fin n → ℝ × ℝ | ∀ i : Fin n, z i ∈ Aᶜ} := by
    rw [show {z : Fin n → ℝ × ℝ | ∀ i : Fin n, z i ∈ Aᶜ} = Set.univ.pi fun _ ↦ Aᶜ by ext z; simp]
    exact MeasurableSet.univ_pi fun _ ↦ hA_meas.compl
  rw [show {ω | ∀ i : Fin n, ¬ (τ' i ω ≤ t ∧ τ' i ω < τDeath i ω)} =
      {ω | ∀ i : Fin n, (τ' i ω, τDeath i ω) ∈ Aᶜ} by ext ω; simp [A],
    hpi_pairs.measureReal_eq (p := fun z : Fin n → ℝ × ℝ ↦ ∀ i, z i ∈ Aᶜ) hcompl_meas,
    show {z : Fin n → ℝ × ℝ | ∀ i, z i ∈ Aᶜ} = Set.univ.pi fun _ ↦ Aᶜ by ext z; simp,
    measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ← measureReal_def, probReal_compl_eq_one_sub hA_meas, measureReal_def,
    measure_prod_mem_and_lt_eq_ofReal hμ hf0 hf_neg hf_meas hγ measurableSet_Iic,
    Set.inter_comm (Set.Iic t) (Set.Ioi 0), Set.Ioi_inter_Iic,
    ENNReal.toReal_ofReal (integral_nonneg fun s ↦ by have := hf0 s; positivity)]

/-- **Killing-rate monotonicity of unconditional survival**: increasing the killing rate
`γ₁ ≤ γ₂` increases the probability that no particle escapes before time `t` and before its
killing time (explaining why early-arrival termination increases observed survival past `t`). -/
theorem measureReal_forall_not_le_and_lt_killingTime_mono
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hμ : μ = volume.withDensity fun s ↦ ENNReal.ofReal (f s)) (hf0 : ∀ s, 0 ≤ f s)
    (hf_neg : ∀ s < 0, f s = 0) (hf_meas : Measurable f) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁)
    (hγ : γ₁ ≤ γ₂) {n : ℕ} {τ'₁ τDeath₁ : Fin n → Ω₁ → ℝ} {τ'₂ τDeath₂ : Fin n → Ω₂ → ℝ}
    (hindep₁ : iIndepFun (fun i ω ↦ (τ'₁ i ω, τDeath₁ i ω)) P₁)
    (hpair₁ : ∀ i, IndepFun (τ'₁ i) (τDeath₁ i) P₁) (hτ'₁ : ∀ i, HasLaw (τ'₁ i) μ P₁)
    (hDeath₁ : ∀ i, HasLaw (τDeath₁ i) (expMeasure γ₁) P₁)
    (hindep₂ : iIndepFun (fun i ω ↦ (τ'₂ i ω, τDeath₂ i ω)) P₂)
    (hpair₂ : ∀ i, IndepFun (τ'₂ i) (τDeath₂ i) P₂) (hτ'₂ : ∀ i, HasLaw (τ'₂ i) μ P₂)
    (hDeath₂ : ∀ i, HasLaw (τDeath₂ i) (expMeasure γ₂) P₂) (t : ℝ) :
    P₁.real {ω | ∀ i : Fin n, ¬ (τ'₁ i ω ≤ t ∧ τ'₁ i ω < τDeath₁ i ω)} ≤
      P₂.real {ω | ∀ i : Fin n, ¬ (τ'₂ i ω ≤ t ∧ τ'₂ i ω < τDeath₂ i ω)} := by
  have hγ₂ : 0 < γ₂ := lt_of_lt_of_le hγ₁ hγ
  rw [measureReal_forall_not_le_and_lt_killingTime hμ hf0 hf_neg hf_meas hγ₁ hindep₁ hpair₁
      hτ'₁ hDeath₁ t,
    measureReal_forall_not_le_and_lt_killingTime hμ hf0 hf_neg hf_meas hγ₂ hindep₂ hpair₂
      hτ'₂ hDeath₂ t]
  have hf_int := integrable_of_eq_withDensity hμ hf_meas.aemeasurable (ae_of_all _ hf0)
  have hint1 : IntegrableOn (fun s ↦ f s * Real.exp (-γ₁ * s)) (Set.Ioc 0 t) volume :=
    (integrableOn_Ioi_mul_exp_neg hf_int hf0 hf_meas hγ₁).mono_set Set.Ioc_subset_Ioi_self
  have hint2 : IntegrableOn (fun s ↦ f s * Real.exp (-γ₂ * s)) (Set.Ioc 0 t) volume :=
    (integrableOn_Ioi_mul_exp_neg hf_int hf0 hf_meas hγ₂).mono_set Set.Ioc_subset_Ioi_self
  have hle_int : (∫ s in Set.Ioc 0 t, f s * Real.exp (-γ₂ * s)) ≤
      ∫ s in Set.Ioc 0 t, f s * Real.exp (-γ₁ * s) :=
    setIntegral_mono_on hint2 hint1 measurableSet_Ioc fun s hs ↦
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hs.1, hγ])) (hf0 s)
  have h_one_int : ∫ s, f s = 1 := by
    have h1 : ENNReal.ofReal (∫ s, f s) = 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf0),
        ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hμ, measure_univ]
    exact ENNReal.ofReal_eq_one.mp h1
  have h_le_one : (∫ s in Set.Ioc 0 t, f s * Real.exp (-γ₁ * s)) ≤ 1 := by
    calc (∫ s in Set.Ioc 0 t, f s * Real.exp (-γ₁ * s))
        ≤ ∫ s in Set.Ioc 0 t, f s := setIntegral_mono_on hint1 hf_int.integrableOn
          measurableSet_Ioc fun s hs ↦ mul_le_of_le_one_right (hf0 s)
            (Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hγ₁]))
      _ ≤ ∫ s, f s := setIntegral_le_integral hf_int (ae_of_all _ hf0)
      _ = 1 := h_one_int
  exact pow_le_pow_left₀ (sub_nonneg.mpr h_le_one) (sub_le_sub_left hle_int 1) n

end ExponentialKilling

/-! ### 2. Online Candidate-Filtering Recursion and Equivalence with Batch Sorting -/

section OnlineCandidateFiltering

/-- Indices `i : Fin n` of prospective escape times surviving killing (`τ' i < τDeath i`). -/
noncomputable def survivingIndices {n : ℕ} (τ' τDeath : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ τ' i < τDeath i
theorem survivingIndices_def {n : ℕ} (τ' τDeath : Fin n → ℝ) :
    survivingIndices τ' τDeath = Finset.univ.filter fun i ↦ τ' i < τDeath i := (rfl)
@[simp] theorem mem_survivingIndices {n : ℕ} {τ' τDeath : Fin n → ℝ} {i : Fin n} :
    i ∈ survivingIndices τ' τDeath ↔ τ' i < τDeath i := by simp [survivingIndices]

/-- The `r`-th surviving escape time collected in candidate-index order. -/
noncomputable def survivingEscape {n : ℕ} (τ' τDeath : Fin n → ℝ)
    (r : Fin #(survivingIndices τ' τDeath)) : ℝ :=
  τ' ((survivingIndices τ' τDeath).orderEmbOfFin rfl r)
theorem survivingEscape_def {n : ℕ} (τ' τDeath : Fin n → ℝ) : survivingEscape τ' τDeath =
    fun r ↦ τ' ((survivingIndices τ' τDeath).orderEmbOfFin rfl r) := (rfl)
@[simp] theorem survivingEscape_apply {n : ℕ} (τ' τDeath : Fin n → ℝ)
    (r : Fin #(survivingIndices τ' τDeath)) :
    survivingEscape τ' τDeath r = τ' ((survivingIndices τ' τDeath).orderEmbOfFin rfl r) := (rfl)

/-- Online filtered list of surviving escape times retained in candidate-index order. -/
noncomputable def survivingEscapeList {n : ℕ} (τ' τDeath : Fin n → ℝ) : List ℝ :=
  ((List.ofFn fun i ↦ (τ' i, τDeath i)).filter fun p ↦ decide (p.1 < p.2)).map Prod.fst
theorem survivingEscapeList_def {n : ℕ} (τ' τDeath : Fin n → ℝ) : survivingEscapeList τ' τDeath =
    ((List.ofFn fun i ↦ (τ' i, τDeath i)).filter fun p ↦ decide (p.1 < p.2)).map Prod.fst := (rfl)

/-- Candidate escape times strictly after `t` surviving killing (`t < τ' i < τDeath i`). -/
noncomputable def survivingCandidatesAfter {n : ℕ} (τ' τDeath : Fin n → ℝ) (t : ℝ) : Finset ℝ :=
  ((survivingIndices τ' τDeath).filter fun i ↦ t < τ' i).image τ'
theorem survivingCandidatesAfter_def {n : ℕ} (τ' τDeath : Fin n → ℝ) (t : ℝ) :
    survivingCandidatesAfter τ' τDeath t =
      ((survivingIndices τ' τDeath).filter fun i ↦ t < τ' i).image τ' := (rfl)
@[simp] theorem mem_survivingCandidatesAfter {n : ℕ} {τ' τDeath : Fin n → ℝ} {t x : ℝ} :
    x ∈ survivingCandidatesAfter τ' τDeath t ↔
      ∃ i : Fin n, t < τ' i ∧ τ' i < τDeath i ∧ τ' i = x := by
  simp [survivingCandidatesAfter, and_left_comm, and_assoc]

/-- Next observed escape time after `t`, defined as `min {τ' i | t < τ' i ∧ τ' i < τDeath i}`. -/
noncomputable def nextSurvivingEscape {n : ℕ} (τ' τDeath : Fin n → ℝ) (t : ℝ)
    (hne : (survivingCandidatesAfter τ' τDeath t).Nonempty) : ℝ :=
  (survivingCandidatesAfter τ' τDeath t).min' hne
theorem nextSurvivingEscape_def {n : ℕ} (τ' τDeath : Fin n → ℝ) (t : ℝ)
    (hne : (survivingCandidatesAfter τ' τDeath t).Nonempty) :
    nextSurvivingEscape τ' τDeath t hne = (survivingCandidatesAfter τ' τDeath t).min' hne := (rfl)

/-- When `StrictMono τ'`, surviving escapes in candidate-index order are strictly increasing. -/
theorem strictMono_survivingEscape {n : ℕ} {τ' τDeath : Fin n → ℝ} (hmono : StrictMono τ') :
    StrictMono (survivingEscape τ' τDeath) :=
  hmono.comp ((survivingIndices τ' τDeath).orderEmbOfFin rfl).strictMono

/-- Nonemptiness of `survivingCandidatesAfter` at `survivingEscape τ' τDeath ⟨r, _⟩`. -/
theorem survivingCandidatesAfter_survivingEscape_nonempty {n : ℕ} {τ' τDeath : Fin n → ℝ}
    (hmono : StrictMono τ') {r : ℕ} (hr : r + 1 < #(survivingIndices τ' τDeath)) :
    (survivingCandidatesAfter τ' τDeath
      (survivingEscape τ' τDeath ⟨r, Nat.lt_of_succ_lt hr⟩)).Nonempty :=
  let i₁ := (survivingIndices τ' τDeath).orderEmbOfFin rfl ⟨r + 1, hr⟩
  ⟨τ' i₁, mem_survivingCandidatesAfter.mpr
    ⟨i₁, strictMono_survivingEscape hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r)),
      mem_survivingIndices.mp ((survivingIndices τ' τDeath).orderEmbOfFin_mem rfl ⟨r + 1, hr⟩),
      rfl⟩⟩

/-- **Initial surviving escape minimum characterization**: `min {τ' i | τ' i < τDeath i}`. -/
theorem survivingEscape_zero_eq_min' {n : ℕ} {τ' τDeath : Fin n → ℝ} (hmono : StrictMono τ')
    (h0 : 0 < #(survivingIndices τ' τDeath)) : survivingEscape τ' τDeath ⟨0, h0⟩ =
      ((survivingIndices τ' τDeath).image τ').min' ((Finset.card_pos.mp h0).image τ') := by
  let s := survivingIndices τ' τDeath; let e := s.orderEmbOfFin rfl
  refine le_antisymm (Finset.le_min' _ _ _ fun x hx ↦ ?_)
    (Finset.min'_le _ _ (Finset.mem_image_of_mem τ' (s.orderEmbOfFin_mem rfl ⟨0, h0⟩)))
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, rfl⟩ : i ∈ Set.range e := by rwa [Finset.range_orderEmbOfFin]
  exact (strictMono_survivingEscape hmono).monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))

/-- **Online candidate-filtering minimum characterization**: when `StrictMono τ'`, the `(r + 1)`-th
surviving escape equals `nextSurvivingEscape` (`min {τ' i | τ_r < τ' i ∧ τ' i < τDeath i}`). -/
theorem survivingEscape_succ_eq_nextSurvivingEscape {n : ℕ} {τ' τDeath : Fin n → ℝ}
    (hmono : StrictMono τ') {r : ℕ} (hr : r + 1 < #(survivingIndices τ' τDeath)) :
    survivingEscape τ' τDeath ⟨r + 1, hr⟩ =
      nextSurvivingEscape τ' τDeath (survivingEscape τ' τDeath ⟨r, Nat.lt_of_succ_lt hr⟩)
        (survivingCandidatesAfter_survivingEscape_nonempty hmono hr) := by
  let s := survivingIndices τ' τDeath; let e := s.orderEmbOfFin rfl
  rw [nextSurvivingEscape_def]; refine le_antisymm (Finset.le_min' _ _ _ fun x hx ↦ ?_) ?_
  · obtain ⟨i, hlt, hi_surv, rfl⟩ := mem_survivingCandidatesAfter.mp hx
    obtain ⟨j, rfl⟩ : i ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact mem_survivingIndices.mpr hi_surv
    exact (strictMono_survivingEscape hmono).monotone (Fin.le_iff_val_le_val.mpr
      (Nat.succ_le_of_lt ((strictMono_survivingEscape hmono).lt_iff_lt.mp hlt)))
  · exact Finset.min'_le _ _ (mem_survivingCandidatesAfter.mpr
      ⟨e ⟨r + 1, hr⟩, strictMono_survivingEscape hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r)),
        mem_survivingIndices.mp (s.orderEmbOfFin_mem rfl ⟨r + 1, hr⟩), rfl⟩)

/-- `survivingEscapeList τ' τDeath` coincides with `List.ofFn (survivingEscape τ' τDeath)`. -/
theorem survivingEscapeList_eq_ofFn_survivingEscape {n : ℕ} (τ' τDeath : Fin n → ℝ) :
    survivingEscapeList τ' τDeath = List.ofFn (survivingEscape τ' τDeath) := by
  let s := survivingIndices τ' τDeath; let e := s.orderEmbOfFin rfl
  have hidx : ((List.finRange n).filter fun i ↦ decide (τ' i < τDeath i)) = List.ofFn e := by
    refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ((List.sortedLT_finRange n).pairwise.filter _)
      (List.sortedLT_ofFn_iff.mpr e.strictMono).pairwise fun i ↦ ?_
    rw [List.mem_filter, List.mem_ofFn, ← Set.mem_range, Finset.range_orderEmbOfFin]; simp [s]
  rw [survivingEscapeList_def, List.ofFn_eq_map, List.filter_map, List.map_map]
  change (((List.finRange n).filter fun i ↦ decide (τ' i < τDeath i)).map τ') = _
  rw [hidx, List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]; rfl

/-- When `StrictMono τ'`, `survivingEscapeList τ' τDeath` is strictly sorted (`List.SortedLT`). -/
theorem sortedLT_survivingEscapeList {n : ℕ} {τ' τDeath : Fin n → ℝ} (hmono : StrictMono τ') :
    (survivingEscapeList τ' τDeath).SortedLT :=
  (survivingEscapeList_eq_ofFn_survivingEscape τ' τDeath).symm ▸
    List.sortedLT_ofFn_iff.mpr (strictMono_survivingEscape hmono)

/-- **Equivalence of online candidate filtering and batch sorting (`List.mergeSort`)**. -/
theorem mergeSort_survivingEscapeList {n : ℕ} {τ' τDeath : Fin n → ℝ} (hmono : StrictMono τ') :
    (survivingEscapeList τ' τDeath).mergeSort (fun a b ↦ decide (a ≤ b)) =
      survivingEscapeList τ' τDeath :=
  List.mergeSort_eq_self (r := (· ≤ ·))
    (List.sortedLE_iff_pairwise.mp (sortedLT_survivingEscapeList hmono).sortedLE)

/-- **Equivalence of online candidate filtering and tuple `orderStatistic` sorting**. -/
theorem orderStatistic_survivingEscape {n : ℕ} {τ' τDeath : Fin n → ℝ} (hmono : StrictMono τ')
    (r : Fin #(survivingIndices τ' τDeath)) :
    orderStatistic r (survivingEscape τ' τDeath) = survivingEscape τ' τDeath r := by
  rw [orderStatistic_def,
    Tuple.sort_eq_refl_iff_monotone.mpr (strictMono_survivingEscape hmono).monotone]; rfl

end OnlineCandidateFiltering

/-! ### 3. Genuine 1D Brownian Lévy First-Passage Instantiation -/

section BrownianLevyInstantiation

/-- `withDensity` presentation of `levyMeasure 0 c` via `ENNReal.ofReal ∘ levyPDFReal 0 c`. -/
theorem levyMeasure_zero_eq_withDensity_ofReal (c : ℝ) :
    levyMeasure 0 c = volume.withDensity fun t ↦ ENNReal.ofReal (levyPDFReal 0 c t) := by
  rw [levyMeasure_eq_withDensity]; congr 1; funext t; exact levyPDF_eq_ofReal 0 c t

private lemma levyPDFReal_zero_pos {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    0 < levyPDFReal 0 c t := by
  rw [levyPDFReal_of_lt ht, sub_zero]
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr (div_pos hc (mul_pos zero_lt_two Real.pi_pos)))
    (Real.rpow_pos_of_pos ht _)) (Real.exp_pos _)

private lemma integrable_levyPDFReal_zero {c : ℝ} (hc : 0 < c) :
    Integrable (levyPDFReal 0 c) volume := by
  let _ := isProbabilityMeasure_levyMeasure hc 0
  exact integrable_of_eq_withDensity (levyMeasure_zero_eq_withDensity_ofReal c)
    (measurable_levyPDFReal 0 c).aemeasurable (ae_of_all _ (levyPDFReal_nonneg 0 c))

private lemma setIntegral_Ioi_pos_of_pos {g : ℝ → ℝ} (hg_int : IntegrableOn g (Set.Ioi 0) volume)
    (hg_pos : ∀ t > 0, 0 < g t) : 0 < ∫ t in Set.Ioi 0, g t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hg_pos t ht).le) hg_int]
  have hsupp : Function.support g ∩ Set.Ioi 0 = Set.Ioi 0 :=
    Set.ext fun t ↦ ⟨And.right, fun ht ↦ ⟨(hg_pos t ht).ne', ht⟩⟩
  rw [hsupp, Real.volume_Ioi]; exact ENNReal.zero_lt_top

/-- **Strict positivity of the 1D Brownian survival probability before exponential killing**: for
`D > 0`, `δ > 0`, `γ > 0`, `0 < ∫ t in (0, ∞), levyPDFReal 0 (δ ^ 2 / (2 * D)) t * exp (-γ * t)`. -/
theorem survivalBeforeKilling_levyPDFReal_pos {D δ γ : ℝ} (hD : 0 < D) (hδ : 0 < δ) (hγ : 0 < γ) :
    0 < ∫ t in Set.Ioi 0, levyPDFReal 0 (δ ^ 2 / (2 * D)) t * Real.exp (-γ * t) := by
  have hc : 0 < δ ^ 2 / (2 * D) := by positivity
  exact setIntegral_Ioi_pos_of_pos (integrableOn_Ioi_mul_exp_neg (integrable_levyPDFReal_zero hc)
    (levyPDFReal_nonneg 0 _) (measurable_levyPDFReal 0 _) hγ) fun t ht ↦
    mul_pos (levyPDFReal_zero_pos hc ht) (Real.exp_pos _)

/-- **Strict upper bound `< 1` on the 1D Brownian survival probability before killing**. -/
theorem survivalBeforeKilling_levyPDFReal_lt_one {D δ γ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (hγ : 0 < γ) :
    ∫ t in Set.Ioi 0, levyPDFReal 0 (δ ^ 2 / (2 * D)) t * Real.exp (-γ * t) < 1 := by
  let c : ℝ := δ ^ 2 / (2 * D); have hc : 0 < c := by positivity
  have hint_f := (integrable_levyPDFReal_zero hc).integrableOn (s := Set.Ioi 0)
  have hint_k := integrableOn_Ioi_mul_exp_neg (integrable_levyPDFReal_zero hc)
    (levyPDFReal_nonneg 0 c) (measurable_levyPDFReal 0 c) hγ
  have hfull : ∫ t in Set.Ioi 0, levyPDFReal 0 c t = 1 := by
    rw [← integral_levyPDFReal_eq_one hc 0, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : 0 < t
    · exact Set.indicator_of_mem ht _
    · rw [Set.indicator_of_notMem ht, levyPDFReal_of_le (not_lt.mp ht)]
  have hpos := setIntegral_Ioi_pos_of_pos
    (g := fun t ↦ levyPDFReal 0 c t - levyPDFReal 0 c t * Real.exp (-γ * t)) (hint_f.sub hint_k)
    fun t ht ↦ sub_pos.mpr (mul_lt_of_lt_one_right (levyPDFReal_zero_pos hc ht)
      (Real.exp_lt_one_iff.mpr (by nlinarith [ht, hγ])))
  rw [integral_sub hint_f hint_k, hfull] at hpos; linarith

/-- **1D Brownian survival probability before killing** on `levyMeasure 0 (δ ^ 2 / (2 * D))`. -/
theorem measureReal_lt_killingTime_levyMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D δ γ : ℝ} (hD : 0 < D) (hδ : 0 < δ) (hγ : 0 < γ) {τ' τDeath : Ω → ℝ}
    (hτ' : HasLaw τ' (levyMeasure 0 (δ ^ 2 / (2 * D))) P)
    (hDeath : HasLaw τDeath (expMeasure γ) P) (hindep : IndepFun τ' τDeath P) :
    P.real {ω | τ' ω < τDeath ω} =
      ∫ t in Set.Ioi 0, levyPDFReal 0 (δ ^ 2 / (2 * D)) t * Real.exp (-γ * t) := by
  let _ := isProbabilityMeasure_levyMeasure (by positivity : 0 < δ ^ 2 / (2 * D)) 0
  exact measureReal_lt_killingTime (levyMeasure_zero_eq_withDensity_ofReal _)
    (levyPDFReal_nonneg 0 _) (fun t ht ↦ levyPDFReal_of_le ht.le _) (measurable_levyPDFReal 0 _)
    hγ hτ' hDeath hindep

/-- **1D Brownian conditional escape law given survival before killing**, with positivity of the
normalizing survival integral proved unconditionally. -/
theorem map_cond_lt_killingTime_levyMeasure_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D δ γ : ℝ} (hD : 0 < D) (hδ : 0 < δ) (hγ : 0 < γ) {τ' τDeath : Ω → ℝ}
    (hτ' : HasLaw τ' (levyMeasure 0 (δ ^ 2 / (2 * D))) P)
    (hDeath : HasLaw τDeath (expMeasure γ) P) (hindep : IndepFun τ' τDeath P) :
    (cond P {ω | τ' ω < τDeath ω}).map τ' = volume.withDensity (fun t ↦ ENNReal.ofReal
      (if 0 < t then levyPDFReal 0 (δ ^ 2 / (2 * D)) t * Real.exp (-γ * t) /
        (∫ s in Set.Ioi 0, levyPDFReal 0 (δ ^ 2 / (2 * D)) s * Real.exp (-γ * s)) else 0)) := by
  let _ := isProbabilityMeasure_levyMeasure (by positivity : 0 < δ ^ 2 / (2 * D)) 0
  exact map_cond_lt_killingTime_eq_withDensity (levyMeasure_zero_eq_withDensity_ofReal _)
    (levyPDFReal_nonneg 0 _) (fun t ht ↦ levyPDFReal_of_le ht.le _) (measurable_levyPDFReal 0 _)
    hγ hτ' hDeath hindep (survivalBeforeKilling_levyPDFReal_pos hD hδ hγ)

/-- **1D Brownian killing-rate stochastic dominance** for `0 < γ₁ ≤ γ₂`. -/
theorem cdf_killedEscape_levyMeasure_mono {D δ γ₁ γ₂ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) (t : ℝ) :
    cdf (killedEscapeMeasure (levyPDFReal 0 (δ ^ 2 / (2 * D))) γ₁) t ≤
      cdf (killedEscapeMeasure (levyPDFReal 0 (δ ^ 2 / (2 * D))) γ₂) t := by
  let _ := isProbabilityMeasure_levyMeasure (by positivity : 0 < δ ^ 2 / (2 * D)) 0
  exact cdf_killedEscape_mono (levyMeasure_zero_eq_withDensity_ofReal _)
    (levyPDFReal_nonneg 0 _) (measurable_levyPDFReal 0 _) hγ₁ hγ
    (survivalBeforeKilling_levyPDFReal_pos hD hδ (lt_of_lt_of_le hγ₁ hγ)) t

/-- **1D Brownian multi-particle rejection-sampling order-statistic law**. -/
theorem hasLaw_orderStatistics_cond_lt_killingTime_levyMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D δ γ : ℝ} (hD : 0 < D) (hδ : 0 < δ) (hγ : 0 < γ)
    {k : ℕ} {τ' τDeath : Fin k → Ω → ℝ}
    (hindep_pairs : iIndepFun (fun i ω ↦ (τ' i ω, τDeath i ω)) P)
    (hpair_indep : ∀ i, IndepFun (τ' i) (τDeath i) P)
    (hτ' : ∀ i, HasLaw (τ' i) (levyMeasure 0 (δ ^ 2 / (2 * D))) P)
    (hDeath : ∀ i, HasLaw (τDeath i) (expMeasure γ) P) :
    HasLaw (fun ω (j : Fin k) ↦ orderStatistic j (fun i ↦ τ' i ω))
      ((Measure.pi fun _ : Fin k ↦ killedEscapeMeasure (levyPDFReal 0 (δ ^ 2 / (2 * D))) γ).map
        (fun x j ↦ orderStatistic j x))
      (cond P {ω | ∀ i : Fin k, τ' i ω < τDeath i ω}) := by
  let _ := isProbabilityMeasure_levyMeasure (by positivity : 0 < δ ^ 2 / (2 * D)) 0
  exact hasLaw_orderStatistics_cond_lt_killingTime (levyMeasure_zero_eq_withDensity_ofReal _)
    (levyPDFReal_nonneg 0 _) (fun t ht ↦ levyPDFReal_of_le ht.le _) (measurable_levyPDFReal 0 _)
    hγ hindep_pairs hpair_indep hτ' hDeath (survivalBeforeKilling_levyPDFReal_pos hD hδ hγ)

/-- Canonical product-space instantiation witnessing joint non-vacuity of 1D Brownian passage and
exponential killing with survival strictly in `(0, 1)` and law `killedEscapeMeasure`. -/
theorem canonical_prod_levyMeasure_killing {D δ γ : ℝ} (hD : 0 < D) (hδ : 0 < δ) (hγ : 0 < γ) :
    let P := (levyMeasure 0 (δ ^ 2 / (2 * D))).prod (expMeasure γ)
    P.real {p : ℝ × ℝ | p.1 < p.2} ∈ Set.Ioo 0 1 ∧
      (cond P {p : ℝ × ℝ | p.1 < p.2}).map Prod.fst =
        killedEscapeMeasure (levyPDFReal 0 (δ ^ 2 / (2 * D))) γ := by
  let _ := isProbabilityMeasure_levyMeasure (by positivity : 0 < δ ^ 2 / (2 * D)) 0
  let _ := isProbabilityMeasure_expMeasure hγ
  let P := (levyMeasure 0 (δ ^ 2 / (2 * D))).prod (expMeasure γ)
  have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (levyMeasure 0 (δ ^ 2 / (2 * D))) P :=
    measurePreserving_fst.hasLaw
  have hsnd : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (expMeasure γ) P := measurePreserving_snd.hasLaw
  have hindep := (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr HasLaw.id
  exact ⟨by rw [measureReal_lt_killingTime_levyMeasure hD hδ hγ hfst hsnd hindep]
            exact ⟨survivalBeforeKilling_levyPDFReal_pos hD hδ hγ,
              survivalBeforeKilling_levyPDFReal_lt_one hD hδ hγ⟩,
    (map_cond_lt_killingTime_levyMeasure_eq_withDensity hD hδ hγ hfst hsnd hindep).trans
      (killedEscapeMeasure_def _ _).symm⟩

end BrownianLevyInstantiation

end Papers.arxiv_2605_25295
