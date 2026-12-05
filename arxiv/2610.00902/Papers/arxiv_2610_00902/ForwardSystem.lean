module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, "Mean field games as a
   tool for AI safety: a worked example from the July 2026 Hugging Face incident",
   arXiv:2610.00902, https://arxiv.org/abs/2610.00902. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00902.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Forward Population System, Reference Board Mass, and Cohort Flow (`arXiv:2610.00902`)

Formalization of `huggingface-mfg-v4.tex` (§3.5–3.6, `sec:fwd`–
`sec:aggregates`, and Appendix A, `app:proofs`):

* Arrival-exit measure `μ : Measure (ℝ × ℝ)` and aggregates `everBoardMass` (Eq. (3.11)),
  `totalEverBoardMass`, `refBoardMass` (Eq. (3.12) and its footnote), plus `indepJointLaw`.
* Regularity of `refBoardMass` (CDF decomposition, measurability, local integrability,
  right-continuity, vanishing at `+∞`) and `exists_exiting_cohort_near_peak`.
* Forward cohort policies `σ : ℝ × ℝ → WithTop ℝ`, stocks (`nonAttackerMass`, `attackerStock`,
  `removedLiveMass`, `boardMass`), cumulative counts (`everAttackedMass`, `totalEverAttackedMass`,
  `attackFraction`), live-mass balance (`boardMass_add_removedLiveMass`), and `lem_Mref`.
* Generic equilibrium interface (`IsNoAttackProfile`, `IsRuleConsistent`).
-/

public section

namespace Papers.arxiv_2610_00902

open MeasureTheory Set Filter
open scoped ENNReal intervalIntegral Topology

/-! ### 1. Population Arrival-Exit Measure, Aggregates, and Convolution Formulas -/

section PopulationAggregates

/-- Cumulative mass arriving by time `t`, `M^{\mathrm{ev}}_t = \mu\{(s, \tau) : s \le t\}`
(Eq. (3.11)). -/
noncomputable def everBoardMass (μ : Measure (ℝ × ℝ)) (t : ℝ) : ℝ :=
  μ.real {p : ℝ × ℝ | p.1 ≤ t}
theorem everBoardMass_def (μ : Measure (ℝ × ℝ)) :
    everBoardMass μ = fun t ↦ μ.real {p : ℝ × ℝ | p.1 ≤ t} := by rfl
theorem everBoardMass_apply (μ : Measure (ℝ × ℝ)) (t : ℝ) :
    everBoardMass μ t = μ.real {p : ℝ × ℝ | p.1 ≤ t} := by rfl

/-- Total mass ever visiting the board, `M^{\mathrm{ev}}_\infty = \mu(\mathbb{R}^2)`
(Eq. (3.11)). -/
noncomputable def totalEverBoardMass (μ : Measure (ℝ × ℝ)) : ℝ := μ.real Set.univ
theorem totalEverBoardMass_def (μ : Measure (ℝ × ℝ)) :
    totalEverBoardMass μ = μ.real Set.univ := by rfl

/-- Counterfactual no-removal reference board mass at time `t`,
`M^{\mathrm{ref}}_t = \mu\{(s, \tau) : s \le t < \tau\}` (Eq. (3.12) and its footnote). -/
noncomputable def refBoardMass (μ : Measure (ℝ × ℝ)) (t : ℝ) : ℝ :=
  μ.real {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2}
theorem refBoardMass_def (μ : Measure (ℝ × ℝ)) :
    refBoardMass μ = fun t ↦ μ.real {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2} := by rfl
theorem refBoardMass_apply (μ : Measure (ℝ × ℝ)) (t : ℝ) :
    refBoardMass μ t = μ.real {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2} := by rfl

theorem everBoardMass_nonneg (μ : Measure (ℝ × ℝ)) (t : ℝ) : 0 ≤ everBoardMass μ t :=
  measureReal_nonneg

theorem totalEverBoardMass_nonneg (μ : Measure (ℝ × ℝ)) : 0 ≤ totalEverBoardMass μ :=
  measureReal_nonneg

theorem refBoardMass_nonneg (μ : Measure (ℝ × ℝ)) (t : ℝ) : 0 ≤ refBoardMass μ t :=
  measureReal_nonneg

theorem everBoardMass_mono (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    Monotone (everBoardMass μ) := fun _ _ hle ↦ measureReal_mono fun _ hp ↦ le_trans hp hle

theorem everBoardMass_le_total (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (t : ℝ) :
    everBoardMass μ t ≤ totalEverBoardMass μ := measureReal_mono (subset_univ _)

theorem refBoardMass_le_everBoardMass (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (t : ℝ) :
    refBoardMass μ t ≤ everBoardMass μ t := measureReal_mono fun _ hp ↦ hp.1

theorem refBoardMass_le_total (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (t : ℝ) :
    refBoardMass μ t ≤ totalEverBoardMass μ :=
  (refBoardMass_le_everBoardMass μ t).trans (everBoardMass_le_total μ t)

private lemma tendsto_cdf_atTop (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (f : ℝ × ℝ → ℝ) :
    Tendsto (fun t : ℝ ↦ μ.real {p : ℝ × ℝ | f p ≤ t}) atTop (𝓝 (μ.real Set.univ)) := by
  have hmono : Monotone (fun n : ℕ ↦ {p : ℝ × ℝ | f p ≤ (n : ℝ)}) := fun m n hmn p hp ↦ by
    dsimp only [mem_ofPred_eq] at hp ⊢; exact le_trans hp (Nat.cast_le.mpr hmn)
  have hunion : (⋃ n : ℕ, {p : ℝ × ℝ | f p ≤ (n : ℝ)}) = Set.univ := by
    ext p; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]; exact exists_nat_ge (f p)
  have hnat_enn : Tendsto (fun n : ℕ ↦ μ {p : ℝ × ℝ | f p ≤ (n : ℝ)}) atTop (𝓝 (μ Set.univ)) := by
    simpa only [Function.comp_def, hunion] using tendsto_measure_iUnion_atTop hmono
  have hnat : Tendsto (fun n : ℕ ↦ μ.real {p : ℝ × ℝ | f p ≤ (n : ℝ)}) atTop
      (𝓝 (μ.real Set.univ)) := by
    simpa only [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top μ Set.univ)).comp hnat_enn
  rw [Metric.tendsto_atTop] at hnat ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hnat ε hε
  refine ⟨(N : ℝ), fun t ht ↦ ?_⟩
  have hle1 : μ.real {p : ℝ × ℝ | f p ≤ (N : ℝ)} ≤ μ.real {p : ℝ × ℝ | f p ≤ t} :=
    measureReal_mono fun _ hp ↦ le_trans hp ht
  have hle2 : μ.real {p : ℝ × ℝ | f p ≤ t} ≤ μ.real Set.univ := measureReal_mono (subset_univ _)
  have hdistN := hN N le_rfl
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (measureReal_mono (subset_univ _)))] at hdistN
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle2)]
  linarith

/-- As `t → +∞`, `everBoardMass μ t` converges to `totalEverBoardMass μ`. -/
theorem tendsto_everBoardMass_atTop (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    Tendsto (everBoardMass μ) atTop (𝓝 (totalEverBoardMass μ)) := by
  simpa only [everBoardMass_def, totalEverBoardMass_def] using tendsto_cdf_atTop μ Prod.fst

/-- Joint arrival-exit law `(s, s + b)` for arrivals on `[0, ∞)` at rate `Λ` with independent
budget law `ρ` (Eq. (3.11), Eq. (3.12)). -/
noncomputable def indepJointLaw (Λ : ℝ → ℝ) (ρ : Measure ℝ) : Measure (ℝ × ℝ) :=
  (((volume.restrict (Ici (0 : ℝ))).withDensity (fun s ↦ ENNReal.ofReal (Λ s))).prod ρ).map
    (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2))

theorem indepJointLaw_def (Λ : ℝ → ℝ) (ρ : Measure ℝ) :
    indepJointLaw Λ ρ =
      (((volume.restrict (Ici (0 : ℝ))).withDensity (fun s ↦ ENNReal.ofReal (Λ s))).prod ρ).map
        (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) := by rfl

private lemma measurable_shiftPair : Measurable (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) :=
  measurable_fst.prodMk (measurable_fst.add measurable_snd)

private lemma isFiniteMeasure_arrivalMeasure {Λ : ℝ → ℝ}
    (hΛ_int : IntegrableOn Λ (Ici (0 : ℝ)) volume) :
    IsFiniteMeasure ((volume.restrict (Ici (0 : ℝ))).withDensity
      (fun s ↦ ENNReal.ofReal (Λ s))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lt_of_le_of_lt (lintegral_mono fun s ↦ Real.ofReal_le_eNorm (Λ s)) hΛ_int.2

/-- `indepJointLaw Λ ρ` is finite whenever `Λ` is integrable on `[0, ∞)`. -/
theorem isFiniteMeasure_indepJointLaw {Λ : ℝ → ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hΛ_int : IntegrableOn Λ (Ici (0 : ℝ)) volume) :
    IsFiniteMeasure (indepJointLaw Λ ρ) := by
  have := isFiniteMeasure_arrivalMeasure hΛ_int
  refine ⟨?_⟩
  rw [indepJointLaw_def, Measure.map_apply measurable_shiftPair MeasurableSet.univ, preimage_univ]
  exact measure_lt_top _ _

/-- Under `indepJointLaw Λ ρ` with `ρ (Iic 0) = 0`, almost every cohort satisfies `0 ≤ s < τ`. -/
theorem ae_lt_indepJointLaw {Λ : ℝ → ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hΛ_int : IntegrableOn Λ (Ici (0 : ℝ)) volume) (hρ : ρ (Iic (0 : ℝ)) = 0) :
    ∀ᵐ p ∂(indepJointLaw Λ ρ), 0 ≤ p.1 ∧ p.1 < p.2 := by
  let ν : Measure ℝ :=
    (volume.restrict (Ici (0 : ℝ))).withDensity (fun s ↦ ENNReal.ofReal (Λ s))
  have : IsFiniteMeasure ν := isFiniteMeasure_arrivalMeasure hΛ_int
  have hmeas : MeasurableSet {p : ℝ × ℝ | ¬ (0 ≤ p.1 ∧ p.1 < p.2)} :=
    ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)).compl
  rw [ae_iff, indepJointLaw_def, Measure.map_apply measurable_shiftPair hmeas]
  have hsub : (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) ⁻¹' {p : ℝ × ℝ | ¬ (0 ≤ p.1 ∧ p.1 < p.2)} ⊆
      Iio (0 : ℝ) ×ˢ Set.univ ∪ Set.univ ×ˢ Iic (0 : ℝ) := by
    intro p hp
    simp only [mem_preimage, mem_ofPred_eq, not_and, not_lt] at hp
    by_cases h0 : 0 ≤ p.1
    · exact Or.inr ⟨mem_univ _, show p.2 ≤ 0 by linarith [hp h0]⟩
    · exact Or.inl ⟨lt_of_not_ge h0, mem_univ _⟩
  have hν0 : ν (Iio (0 : ℝ)) = 0 := by
    rw [withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hempty : Iio (0 : ℝ) ∩ Ici (0 : ℝ) = ∅ := by ext x; simp [not_le]
    rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
  refine le_antisymm ?_ zero_le
  calc (ν.prod ρ) _ ≤ (ν.prod ρ) (Iio (0 : ℝ) ×ˢ Set.univ ∪ Set.univ ×ˢ Iic (0 : ℝ)) :=
        measure_mono hsub
    _ ≤ (ν.prod ρ) (Iio (0 : ℝ) ×ˢ Set.univ) + (ν.prod ρ) (Set.univ ×ˢ Iic (0 : ℝ)) :=
        measure_union_le _ _
    _ = ν (Iio (0 : ℝ)) * ρ Set.univ + ν Set.univ * ρ (Iic (0 : ℝ)) := by
        rw [Measure.prod_prod, Measure.prod_prod]
    _ = 0 := by simp [hν0, hρ]

/-- Total ever-on-board mass under `indepJointLaw Λ ρ` equals `∫ s in Ici 0, Λ s`
(Eq. (3.11)). -/
theorem totalEverBoardMass_indepJointLaw {Λ : ℝ → ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hΛ_nonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ Λ s) (hΛ_int : IntegrableOn Λ (Ici (0 : ℝ)) volume) :
    totalEverBoardMass (indepJointLaw Λ ρ) = ∫ s in Ici (0 : ℝ), Λ s := by
  have := isFiniteMeasure_arrivalMeasure hΛ_int
  rw [totalEverBoardMass_def, measureReal_def, indepJointLaw_def,
    Measure.map_apply measurable_shiftPair MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
    Measure.prod_prod, measure_univ (μ := ρ), mul_one,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  symm
  exact integral_eq_lintegral_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ici hΛ_nonneg) hΛ_int.aestronglyMeasurable

private lemma Iic_inter_Ici_zero (t : ℝ) : Iic t ∩ Ici (0 : ℝ) = Icc 0 t := by
  ext x; simp [and_comm]

/-- Cumulative ever-on-board mass under `indepJointLaw Λ ρ` recovers Eq. (3.11). -/
theorem everBoardMass_indepJointLaw {Λ : ℝ → ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hΛ_nonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ Λ s) (hΛ_int : IntegrableOn Λ (Ici (0 : ℝ)) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    everBoardMass (indepJointLaw Λ ρ) t = ∫ s in (0 : ℝ)..t, Λ s := by
  have := isFiniteMeasure_arrivalMeasure hΛ_int
  have hpre : (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) ⁻¹' {p : ℝ × ℝ | p.1 ≤ t} =
      Iic t ×ˢ Set.univ := by ext p; simp
  rw [everBoardMass_apply, measureReal_def, indepJointLaw_def,
    Measure.map_apply measurable_shiftPair (measurableSet_le measurable_fst measurable_const),
    hpre, Measure.prod_prod, measure_univ (μ := ρ), mul_one,
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ici_zero, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    intervalIntegral.integral_of_le ht]
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hΛ_nonneg s (le_of_lt hs.1))
    (hΛ_int.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (s := Ioc 0 t) (fun _ hs ↦ le_of_lt hs.1) le_rfl))).symm

/-- Reference board mass under `indepJointLaw Λ ρ` recovers the convolution formula
Eq. (3.12):
`refBoardMass (indepJointLaw Λ ρ) t = ∫ s in 0..t, Λ s * ρ.real (Ioi (t - s))`. -/
theorem refBoardMass_indepJointLaw {Λ : ℝ → ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hΛ_nonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ Λ s) (hΛ_int : IntegrableOn Λ (Ici (0 : ℝ)) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    refBoardMass (indepJointLaw Λ ρ) t = ∫ s in (0 : ℝ)..t, Λ s * ρ.real (Ioi (t - s)) := by
  have := isFiniteMeasure_arrivalMeasure hΛ_int
  have hmeasS : MeasurableSet {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2} :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const measurable_snd)
  let A : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) ⁻¹' {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2}
  have hmeasA : MeasurableSet A := measurable_shiftPair hmeasS
  have hρ_mono : Monotone (fun s : ℝ ↦ ρ.real (Ioi (t - s))) :=
    fun _ _ h12 ↦ measureReal_mono fun _ hb ↦ lt_of_le_of_lt (sub_le_sub_left h12 t) hb
  rw [refBoardMass_apply, measureReal_def, indepJointLaw_def,
    Measure.map_apply measurable_shiftPair hmeasS, Measure.prod_apply hmeasA,
    lintegral_withDensity_eq_lintegral_mul₀
      hΛ_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (measurable_measure_prodMk_left hmeasA).aemeasurable]
  simp only [Pi.mul_apply]
  have h1 : (∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (Λ s) * ρ (Prod.mk s ⁻¹' A)) =
      ∫⁻ s in Ici (0 : ℝ),
        (Iic t).indicator (fun r ↦ ENNReal.ofReal (Λ r) * ρ (Ioi (t - r))) s := by
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ≤ t
    · rw [indicator_of_mem (mem_Iic.mpr hs)]; congr 2; ext b
      simp only [A, mem_preimage, mem_ofPred_eq, mem_Ioi, hs, true_and]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · rw [indicator_of_notMem (show s ∉ Iic t from hs)]
      have hempty : Prod.mk s ⁻¹' A = ∅ := by ext b; simp [A, hs]
      rw [hempty, measure_empty, mul_zero]
  rw [h1, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ici_zero, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  have hcongr : (∫⁻ s in Ioc 0 t, ENNReal.ofReal (Λ s) * ρ (Ioi (t - s))) =
      ∫⁻ s in Ioc 0 t, ENNReal.ofReal (Λ s * ρ.real (Ioi (t - s))) :=
    setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [ENNReal.ofReal_mul (hΛ_nonneg s (le_of_lt hs.1)), measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top ρ _)]
  rw [hcongr, intervalIntegral.integral_of_le ht]
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
      mul_nonneg (hΛ_nonneg s (le_of_lt hs.1)) measureReal_nonneg)
    ((hΛ_int.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (s := Ioc 0 t) (fun _ hs ↦ le_of_lt hs.1) le_rfl)).mul
      hρ_mono.measurable.aestronglyMeasurable)).symm

end PopulationAggregates

/-! ### 2. Regularity of `refBoardMass` and the Peak-Cohort Exiting Lemma -/

section ReferenceBoardRegularity

/-- For any finite arrival-exit law supported on `s < τ`, `refBoardMass μ t` is the difference of
arrival and exit CDFs. -/
theorem refBoardMass_eq_sub_cdf {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, p.1 < p.2) (t : ℝ) :
    refBoardMass μ t = μ.real {p : ℝ × ℝ | p.1 ≤ t} - μ.real {p : ℝ × ℝ | p.2 ≤ t} := by
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2}
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ t ∧ p.2 ≤ t}
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ hA hB ↦ not_lt_of_ge hB.2 hA.2
  have hBmeas : MeasurableSet B :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_snd measurable_const)
  have hunion : A ∪ B = {p : ℝ × ℝ | p.1 ≤ t} := by
    ext p; simp only [A, B, mem_union, mem_ofPred_eq]
    exact ⟨by rintro (h | h) <;> exact h.1, fun hp ↦ (lt_or_ge t p.2).imp (⟨hp, ·⟩) (⟨hp, ·⟩)⟩
  have hadd : μ.real {p : ℝ × ℝ | p.1 ≤ t} = μ.real A + μ.real B := by
    rw [← hunion, measureReal_union hdisj hBmeas]
  have hBC : μ.real B = μ.real {p : ℝ × ℝ | p.2 ≤ t} := by
    have hae : B =ᵐ[μ] {p : ℝ × ℝ | p.2 ≤ t} := by
      filter_upwards [hμ] with p hp
      simp only [B, mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(le_of_lt hp).trans h, h⟩⟩
    simp only [measureReal_def, measure_congr hae]
  rw [refBoardMass_apply]
  linarith

/-- `refBoardMass μ` is measurable whenever `μ` is finite and supported on `s < τ`. -/
theorem measurable_refBoardMass {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, p.1 < p.2) : Measurable (refBoardMass μ) := by
  rw [funext (refBoardMass_eq_sub_cdf hμ)]
  have h1 : Monotone (fun t : ℝ ↦ μ.real {p : ℝ × ℝ | p.1 ≤ t}) :=
    fun _ _ h ↦ measureReal_mono fun _ hp ↦ le_trans hp h
  have h2 : Monotone (fun t : ℝ ↦ μ.real {p : ℝ × ℝ | p.2 ≤ t}) :=
    fun _ _ h ↦ measureReal_mono fun _ hp ↦ le_trans hp h
  exact h1.measurable.sub h2.measurable

private lemma intervalIntegrable_of_measurable_bounded {f : ℝ → ℝ} {C : ℝ}
    (hf : Measurable f) (h0 : ∀ t, 0 ≤ f t) (hC : ∀ t, f t ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  have hmeas : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  have hbound : ∀ t : ℝ, ‖f t‖ ≤ C := fun t ↦ by rw [Real.norm_of_nonneg (h0 t)]; exact hC t
  exact ⟨(integrableOn_const (hs := measure_Ioc_lt_top.ne)).mono' hmeas.restrict
      (Filter.Eventually.of_forall hbound),
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mono' hmeas.restrict
      (Filter.Eventually.of_forall hbound)⟩

/-- `refBoardMass μ` is interval-integrable on every interval `[a, b]`. -/
theorem intervalIntegrable_refBoardMass {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, p.1 < p.2) (a b : ℝ) :
    IntervalIntegrable (refBoardMass μ) volume a b :=
  intervalIntegrable_of_measurable_bounded (measurable_refBoardMass hμ)
    (refBoardMass_nonneg μ) (refBoardMass_le_total μ) a b

private lemma continuousWithinAt_Ici_cdf (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) (t : ℝ) :
    ContinuousWithinAt (fun x : ℝ ↦ μ.real {p : ℝ × ℝ | f p ≤ x}) (Ici t) t := by
  let g : ℝ → ℝ := fun x ↦ μ.real {p : ℝ × ℝ | f p ≤ x}
  let S : ℕ → Set (ℝ × ℝ) := fun n ↦ {p : ℝ × ℝ | f p ≤ t + ((n : ℝ) + 1)⁻¹}
  have hg_mono : Monotone g := fun _ _ hle ↦ measureReal_mono fun _ hp ↦ le_trans hp hle
  have hS_anti : Antitone S := fun m n hmn p hp ↦ by
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
    dsimp only [S, mem_ofPred_eq] at hp ⊢; linarith
  have hS_meas : ∀ n : ℕ, NullMeasurableSet (S n) μ := fun n ↦
    (measurableSet_le hf measurable_const).nullMeasurableSet
  have hS_inter : (⋂ n : ℕ, S n) = {p : ℝ × ℝ | f p ≤ t} := by
    ext p; simp only [S, mem_iInter, mem_ofPred_eq]
    refine ⟨fun h ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_, fun h n ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε; rw [one_div] at hn; linarith [h n]
    · have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
  have hlim_enn : Tendsto (fun n : ℕ ↦ μ (S n)) atTop (𝓝 (μ {p : ℝ × ℝ | f p ≤ t})) := by
    simpa only [Function.comp_def, hS_inter] using
      tendsto_measure_iInter_atTop hS_meas hS_anti ⟨0, measure_ne_top μ _⟩
  have hlim : Tendsto (fun n : ℕ ↦ g (t + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (g t)) := by
    simpa only [g, S, measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hlim_enn
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨((N : ℝ) + 1)⁻¹, by positivity, fun x hx hdist ↦ ?_⟩
  have hxt : t ≤ x := hx
  have hxlt : x < t + ((N : ℝ) + 1)⁻¹ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxt)] at hdist; linarith
  have hdistN := hN N le_rfl
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
    (hg_mono (le_add_of_nonneg_right (by positivity))))] at hdistN
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hg_mono hxt))]
  linarith [hg_mono (le_of_lt hxlt)]

/-- `refBoardMass μ` is right-continuous everywhere. -/
theorem isRightContinuous_refBoardMass {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, p.1 < p.2) (t : ℝ) :
    ContinuousWithinAt (refBoardMass μ) (Ici t) t := by
  rw [funext (refBoardMass_eq_sub_cdf hμ)]
  exact (continuousWithinAt_Ici_cdf μ measurable_fst t).sub
    (continuousWithinAt_Ici_cdf μ measurable_snd t)

/-- `refBoardMass μ` vanishes as `t → +∞`. -/
theorem tendsto_refBoardMass_atTop_zero {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, p.1 < p.2) :
    Tendsto (refBoardMass μ) atTop (𝓝 0) := by
  rw [funext (refBoardMass_eq_sub_cdf hμ), ← sub_self (μ.real Set.univ)]
  exact (tendsto_cdf_atTop μ Prod.fst).sub (tendsto_cdf_atTop μ Prod.snd)

/-- The range of `refBoardMass μ` is bounded above by `totalEverBoardMass μ`. -/
theorem bddAbove_range_refBoardMass (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    BddAbove (Set.range (refBoardMass μ)) :=
  ⟨totalEverBoardMass μ, by rintro _ ⟨t, rfl⟩; exact refBoardMass_le_total μ t⟩

/-- **Peak-cohort exiting lemma**: for `0 < δ < M̄ := sup_t M^{\mathrm{ref}}_t`, there exists a
nondegenerate interval `[t₁, t₂)` on which `refBoardMass μ` stays strictly above `M̄ - δ` while
cohorts of mass at least `δ / 2` arrive by `t₁` and exit in `(t₁, t₂]`. -/
theorem exists_exiting_cohort_near_peak {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, p.1 < p.2) {δ : ℝ}
    (hδ0 : 0 < δ) (hδlt : δ < sSup (Set.range (refBoardMass μ))) :
    ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧
      (∀ u ∈ Set.Ico t₁ t₂, sSup (Set.range (refBoardMass μ)) - δ < refBoardMass μ u) ∧
      δ / 2 ≤ μ.real {p : ℝ × ℝ | p.1 ≤ t₁ ∧ t₁ < p.2 ∧ p.2 ≤ t₂} := by
  set Mbar : ℝ := sSup (Set.range (refBoardMass μ))
  obtain ⟨_, ⟨t₁, rfl⟩, ht₁⟩ :=
    exists_lt_of_lt_csSup (Set.range_nonempty _) (by linarith : Mbar - δ / 2 < Mbar)
  let S : Set ℝ := {t : ℝ | t₁ ≤ t ∧ refBoardMass μ t ≤ Mbar - δ}
  have hS_ne : S.Nonempty := by
    have hev : ∀ᶠ t in atTop, refBoardMass μ t < Mbar - δ :=
      (tendsto_refBoardMass_atTop_zero hμ).eventually (gt_mem_nhds (by linarith : 0 < Mbar - δ))
    obtain ⟨t, ht1, ht2⟩ := (eventually_ge_atTop t₁ |>.and hev).exists
    exact ⟨t, ht1, le_of_lt ht2⟩
  have hS_bdd : BddBelow S := ⟨t₁, fun _ ht ↦ ht.1⟩
  let t₂ : ℝ := sInf S
  have ht₁_lt_t₂ : t₁ < t₂ := by
    obtain ⟨r, hr0, hr⟩ := Metric.continuousWithinAt_iff.mp (isRightContinuous_refBoardMass hμ t₁)
      (refBoardMass μ t₁ - (Mbar - δ)) (by linarith)
    have hle : t₁ + r ≤ t₂ := le_csInf hS_ne fun s hs ↦ by
      by_contra hlt; push Not at hlt
      have hdiff := hr hs.1 (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith)
      rw [Real.dist_eq] at hdiff; linarith [abs_lt.mp hdiff, hs.2]
    linarith
  have hIco : ∀ u ∈ Set.Ico t₁ t₂, Mbar - δ < refBoardMass μ u := fun u hu ↦ by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (csInf_le hS_bdd ⟨hu.1, hle⟩) hu.2
  have ht₂_le : refBoardMass μ t₂ ≤ Mbar - δ := by
    by_contra hgt; push Not at hgt
    obtain ⟨r, hr0, hr⟩ := Metric.continuousWithinAt_iff.mp (isRightContinuous_refBoardMass hμ t₂)
      (refBoardMass μ t₂ - (Mbar - δ)) (by linarith)
    obtain ⟨s, hsS, hslt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : sInf S < t₂ + r)
    have ht₂s : t₂ ≤ s := csInf_le hS_bdd hsS
    have hdiff := hr ht₂s (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₂s)]; linarith)
    rw [Real.dist_eq] at hdiff; linarith [abs_lt.mp hdiff, hsS.2]
  have hsub : {p : ℝ × ℝ | p.1 ≤ t₁ ∧ t₁ < p.2} ⊆
      {p : ℝ × ℝ | p.1 ≤ t₂ ∧ t₂ < p.2} ∪ {p : ℝ × ℝ | p.1 ≤ t₁ ∧ t₁ < p.2 ∧ p.2 ≤ t₂} :=
    fun p hp ↦ (lt_or_ge t₂ p.2).imp (⟨hp.1.trans (le_of_lt ht₁_lt_t₂), ·⟩) (⟨hp.1, hp.2, ·⟩)
  have hmass : refBoardMass μ t₁ ≤
      refBoardMass μ t₂ + μ.real {p : ℝ × ℝ | p.1 ≤ t₁ ∧ t₁ < p.2 ∧ p.2 ≤ t₂} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  exact ⟨t₁, t₂, ht₁_lt_t₂, hIco, by linarith⟩

/-- Positive-measure corollary of `exists_exiting_cohort_near_peak`. -/
theorem exists_pos_exiting_cohort_near_peak {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, p.1 < p.2) {δ : ℝ}
    (hδ0 : 0 < δ) (hδlt : δ < sSup (Set.range (refBoardMass μ))) :
    ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧
      (∀ u ∈ Set.Ico t₁ t₂, sSup (Set.range (refBoardMass μ)) - δ < refBoardMass μ u) ∧
      0 < μ {p : ℝ × ℝ | p.1 ≤ t₁ ∧ t₁ < p.2 ∧ p.2 ≤ t₂} := by
  obtain ⟨t₁, t₂, h12, hIco, hmass⟩ := exists_exiting_cohort_near_peak hμ hδ0 hδlt
  refine ⟨t₁, t₂, h12, hIco, ?_⟩
  by_contra h0
  rw [measureReal_def, nonpos_iff_eq_zero.mp (le_of_not_gt h0), ENNReal.toReal_zero] at hmass
  linarith

end ReferenceBoardRegularity

/-! ### 3. Forward Cohort Flow and Lemma `lem:Mref` -/

section ForwardCohortFlow

/-- An irreversible cohort attack-start policy `σ : ℝ × ℝ → WithTop ℝ` is admissible for `μ` when
it is measurable and `μ`-a.e. finite attack start time `r` satisfies `s ≤ r < τ`
(Eq. (3.10)). -/
def IsAdmissiblePolicy (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) : Prop :=
  Measurable σ ∧ ∀ᵐ p ∂μ, ∀ r : ℝ, σ p = (r : WithTop ℝ) → p.1 ≤ r ∧ r < p.2
theorem isAdmissiblePolicy_iff (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) :
    IsAdmissiblePolicy μ σ ↔
      Measurable σ ∧ ∀ᵐ p ∂μ, ∀ r : ℝ, σ p = (r : WithTop ℝ) → p.1 ≤ r ∧ r < p.2 := by rfl

/-- Mass of live poisoned non-attackers on the board at time `t` (Eq. (3.10)). -/
noncomputable def nonAttackerMass (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) (t : ℝ) : ℝ :=
  μ.real {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2 ∧ (t : WithTop ℝ) < σ p}
theorem nonAttackerMass_def (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) :
    nonAttackerMass μ σ =
      fun t ↦ μ.real {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2 ∧ (t : WithTop ℝ) < σ p} := by rfl
theorem nonAttackerMass_apply (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) (t : ℝ) :
    nonAttackerMass μ σ t =
      μ.real {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2 ∧ (t : WithTop ℝ) < σ p} := by rfl

/-- Active attacking stock `\mathrm{Att}_t` at time `t` under realized removal rate `ηr`
(Eq. (3.10)). -/
noncomputable def attackerStock (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ)
    (ηr t : ℝ) : ℝ :=
  ∫ p in {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2 ∧ σ p ≤ (t : WithTop ℝ)},
    Real.exp (-ηr * (t - (σ p).untopD t)) ∂μ
theorem attackerStock_def (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) (ηr : ℝ) :
    attackerStock μ σ ηr = fun t ↦
      ∫ p in {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2 ∧ σ p ≤ (t : WithTop ℝ)},
        Real.exp (-ηr * (t - (σ p).untopD t)) ∂μ := by rfl
theorem attackerStock_apply (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) (ηr t : ℝ) :
    attackerStock μ σ ηr t =
      ∫ p in {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2 ∧ σ p ≤ (t : WithTop ℝ)},
        Real.exp (-ηr * (t - (σ p).untopD t)) ∂μ := by rfl

/-- Mass of removed attackers whose exit time still lies ahead (`t < τ`), matching the Appendix A
proof of Lemma `lem:Mref`. -/
noncomputable def removedLiveMass (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ)
    (ηr t : ℝ) : ℝ :=
  ∫ p in {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2 ∧ σ p ≤ (t : WithTop ℝ)},
    (1 - Real.exp (-ηr * (t - (σ p).untopD t))) ∂μ
theorem removedLiveMass_def (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) (ηr : ℝ) :
    removedLiveMass μ σ ηr = fun t ↦
      ∫ p in {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2 ∧ σ p ≤ (t : WithTop ℝ)},
        (1 - Real.exp (-ηr * (t - (σ p).untopD t))) ∂μ := by rfl
theorem removedLiveMass_apply (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) (ηr t : ℝ) :
    removedLiveMass μ σ ηr t =
      ∫ p in {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2 ∧ σ p ≤ (t : WithTop ℝ)},
        (1 - Real.exp (-ηr * (t - (σ p).untopD t))) ∂μ := by rfl

/-- Total board stock `M_t = \int n(t, \tau)\,d\tau + \mathrm{Att}_t` (Eq. (3.10)). -/
noncomputable def boardMass (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) (ηr t : ℝ) : ℝ :=
  nonAttackerMass μ σ t + attackerStock μ σ ηr t
theorem boardMass_def (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) (ηr : ℝ) :
    boardMass μ σ ηr = fun t ↦ nonAttackerMass μ σ t + attackerStock μ σ ηr t := by rfl
theorem boardMass_apply (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) (ηr t : ℝ) :
    boardMass μ σ ηr t = nonAttackerMass μ σ t + attackerStock μ σ ηr t := by rfl

/-- Cumulative mass `N_t` that has entered the attacking state by time `t` (Eq. (3.10)). -/
noncomputable def everAttackedMass (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) (t : ℝ) : ℝ :=
  μ.real {p : ℝ × ℝ | σ p ≤ (t : WithTop ℝ) ∧ σ p < (p.2 : WithTop ℝ)}
theorem everAttackedMass_def (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) :
    everAttackedMass μ σ =
      fun t : ℝ ↦ μ.real {p : ℝ × ℝ | σ p ≤ (t : WithTop ℝ) ∧ σ p < (p.2 : WithTop ℝ)} := by rfl
theorem everAttackedMass_apply (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) (t : ℝ) :
    everAttackedMass μ σ t =
      μ.real {p : ℝ × ℝ | σ p ≤ (t : WithTop ℝ) ∧ σ p < (p.2 : WithTop ℝ)} := by rfl

/-- Total cumulative mass `N_\infty` that ever attacks before exiting (Eq. (3.10)). -/
noncomputable def totalEverAttackedMass (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) : ℝ :=
  μ.real {p : ℝ × ℝ | σ p < (p.2 : WithTop ℝ)}
theorem totalEverAttackedMass_def (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) :
    totalEverAttackedMass μ σ = μ.real {p : ℝ × ℝ | σ p < (p.2 : WithTop ℝ)} := by rfl

/-- Total participation fraction `N_\infty / M^{\mathrm{ev}}_\infty` (`§3.6`). -/
noncomputable def attackFraction (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) : ℝ :=
  totalEverAttackedMass μ σ / totalEverBoardMass μ
theorem attackFraction_def (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) :
    attackFraction μ σ = totalEverAttackedMass μ σ / totalEverBoardMass μ := by rfl

theorem nonAttackerMass_nonneg (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) (t : ℝ) :
    0 ≤ nonAttackerMass μ σ t := measureReal_nonneg

theorem attackerStock_nonneg (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) (ηr t : ℝ) :
    0 ≤ attackerStock μ σ ηr t := integral_nonneg fun _ ↦ Real.exp_nonneg _

theorem boardMass_nonneg (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) (ηr t : ℝ) :
    0 ≤ boardMass μ σ ηr t :=
  add_nonneg (nonAttackerMass_nonneg μ σ t) (attackerStock_nonneg μ σ ηr t)

theorem totalEverAttackedMass_le_total (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (σ : ℝ × ℝ → WithTop ℝ) : totalEverAttackedMass μ σ ≤ totalEverBoardMass μ :=
  measureReal_mono (subset_univ _)

theorem attackFraction_nonneg (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) :
    0 ≤ attackFraction μ σ := div_nonneg measureReal_nonneg measureReal_nonneg

theorem attackFraction_le_one (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (σ : ℝ × ℝ → WithTop ℝ) : attackFraction μ σ ≤ 1 :=
  div_le_one_of_le₀ (totalEverAttackedMass_le_total μ σ) measureReal_nonneg

private lemma untopD_le_of_le_coe {x : WithTop ℝ} {t : ℝ} (h : x ≤ (t : WithTop ℝ)) :
    x.untopD t ≤ t := by
  cases x with
  | top => exact absurd h (not_le_of_gt (WithTop.coe_lt_top t))
  | coe r => simpa only [WithTop.untopD_coe] using WithTop.coe_le_coe.mp h

private lemma measurableSet_activeAttackSet {σ : ℝ × ℝ → WithTop ℝ} (hσ : Measurable σ) (t : ℝ) :
    MeasurableSet {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2 ∧ σ p ≤ (t : WithTop ℝ)} :=
  (measurableSet_le measurable_fst measurable_const).inter
    ((measurableSet_lt measurable_const measurable_snd).inter (hσ measurableSet_Iic))

theorem removedLiveMass_nonneg {μ : Measure (ℝ × ℝ)} {σ : ℝ × ℝ → WithTop ℝ}
    (hσ : Measurable σ) {ηr : ℝ} (hηr : 0 ≤ ηr) (t : ℝ) :
    0 ≤ removedLiveMass μ σ ηr t := by
  rw [removedLiveMass_apply]
  refine setIntegral_nonneg (measurableSet_activeAttackSet hσ t) fun p hp ↦ ?_
  have hsub : 0 ≤ t - (σ p).untopD t := sub_nonneg.mpr (untopD_le_of_le_coe hp.2.2)
  linarith [Real.exp_le_one_iff.mpr (by nlinarith : -ηr * (t - (σ p).untopD t) ≤ 0)]

@[simp, grind =] theorem removedLiveMass_zero_rate (μ : Measure (ℝ × ℝ))
    (σ : ℝ × ℝ → WithTop ℝ) (t : ℝ) :
    removedLiveMass μ σ 0 t = 0 := by simp [removedLiveMass_apply]

/-- **Exact live-mass conservation** (Appendix A proof of `lem:Mref`): for `[IsFiniteMeasure μ]`,
measurable `σ`, and `ηr ≥ 0`, `boardMass μ σ ηr t + removedLiveMass μ σ ηr t = refBoardMass μ t`.
-/
theorem boardMass_add_removedLiveMass {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {σ : ℝ × ℝ → WithTop ℝ} (hσ : Measurable σ) {ηr : ℝ} (hηr : 0 ≤ ηr) (t : ℝ) :
    boardMass μ σ ηr t + removedLiveMass μ σ ηr t = refBoardMass μ t := by
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2 ∧ σ p ≤ (t : WithTop ℝ)}
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2 ∧ (t : WithTop ℝ) < σ p}
  have hAmeas : MeasurableSet A := measurableSet_activeAttackSet hσ t
  have hfun_meas : Measurable (fun p : ℝ × ℝ ↦ Real.exp (-ηr * (t - (σ p).untopD t))) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_const.sub (hσ.untopD t)))
  have hexp_int : IntegrableOn (fun p : ℝ × ℝ ↦ Real.exp (-ηr * (t - (σ p).untopD t))) A μ := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top μ A)).mono'
      hfun_meas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem hAmeas] with p hp
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hsub : 0 ≤ t - (σ p).untopD t := sub_nonneg.mpr (untopD_le_of_le_coe hp.2.2)
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hrem_int : IntegrableOn (fun p : ℝ × ℝ ↦ 1 - Real.exp (-ηr * (t - (σ p).untopD t))) A μ :=
    (integrableOn_const (hs := measure_ne_top μ A)).sub hexp_int
  have hsum_A : attackerStock μ σ ηr t + removedLiveMass μ σ ηr t = μ.real A := by
    rw [attackerStock_apply, removedLiveMass_apply, ← integral_add hexp_int hrem_int]
    simp only [add_sub_cancel, setIntegral_const, smul_eq_mul, mul_one]
  have hdisj : Disjoint B A := Set.disjoint_left.mpr fun _ hB hA ↦ not_lt_of_ge hA.2.2 hB.2.2
  have hunion : B ∪ A = {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2} := by
    ext p; simp only [A, B, mem_union, mem_ofPred_eq]
    exact ⟨by rintro (h | h) <;> exact ⟨h.1, h.2.1⟩,
      fun ⟨h1, h2⟩ ↦ (lt_or_ge (t : WithTop ℝ) (σ p)).imp (⟨h1, h2, ·⟩) (⟨h1, h2, ·⟩)⟩
  rw [boardMass_apply, add_assoc, hsum_A, nonAttackerMass_apply, refBoardMass_apply,
    ← measureReal_union hdisj hAmeas, hunion]

theorem boardMass_le_refBoardMass {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {σ : ℝ × ℝ → WithTop ℝ} (hσ : Measurable σ) {ηr : ℝ} (hηr : 0 ≤ ηr) (t : ℝ) :
    boardMass μ σ ηr t ≤ refBoardMass μ t := by
  linarith [boardMass_add_removedLiveMass (μ := μ) hσ hηr t,
    removedLiveMass_nonneg (μ := μ) hσ hηr t]

theorem boardMass_eq_refBoardMass_of_zero_rate {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {σ : ℝ × ℝ → WithTop ℝ} (hσ : Measurable σ) (t : ℝ) :
    boardMass μ σ 0 t = refBoardMass μ t := by
  simpa only [removedLiveMass_zero_rate, add_zero] using
    boardMass_add_removedLiveMass (μ := μ) hσ le_rfl t

theorem attackerStock_le_refBoardMass {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {σ : ℝ × ℝ → WithTop ℝ} (hσ : Measurable σ) {ηr : ℝ} (hηr : 0 ≤ ηr) (t : ℝ) :
    attackerStock μ σ ηr t ≤ refBoardMass μ t := by
  have hle := boardMass_le_refBoardMass (μ := μ) hσ hηr t
  rw [boardMass_apply] at hle
  linarith [nonAttackerMass_nonneg μ σ t]

/-- **Lemma 3.4 (`lem:Mref`)**: for every measurable policy `σ` and `ηr ≥ 0`,
`boardMass μ σ ηr t ≤ refBoardMass μ t` for all `t`, with equality for all `t` when `ηr = 0`. -/
theorem lem_Mref {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] {σ : ℝ × ℝ → WithTop ℝ}
    (hσ : Measurable σ) {ηr : ℝ} (hηr : 0 ≤ ηr) :
    (∀ t, boardMass μ σ ηr t ≤ refBoardMass μ t) ∧
      (ηr = 0 → ∀ t, boardMass μ σ ηr t = refBoardMass μ t) :=
  ⟨fun t ↦ boardMass_le_refBoardMass hσ hηr t,
    fun h0 t ↦ h0 ▸ boardMass_eq_refBoardMass_of_zero_rate hσ t⟩

theorem measurable_nonAttackerMass {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {σ : ℝ × ℝ → WithTop ℝ} (hσ : Measurable σ) : Measurable (nonAttackerMass μ σ) := by
  let S : Set (ℝ × (ℝ × ℝ)) := {q | q.2.1 ≤ q.1 ∧ q.1 < q.2.2 ∧ (q.1 : WithTop ℝ) < σ q.2}
  have hS : MeasurableSet S :=
    (measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst).inter
      ((measurableSet_lt measurable_fst (measurable_snd.comp measurable_snd)).inter
        (measurableSet_lt measurable_fst.withTop_coe (hσ.comp measurable_snd)))
  rw [show nonAttackerMass μ σ =
      fun t ↦ ∫ p, S.indicator (fun _ : ℝ × (ℝ × ℝ) ↦ (1 : ℝ)) (t, p) ∂μ by
    funext t
    have hAt : MeasurableSet {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2 ∧ (t : WithTop ℝ) < σ p} :=
      (measurableSet_le measurable_fst measurable_const).inter
        ((measurableSet_lt measurable_const measurable_snd).inter (hσ measurableSet_Ioi))
    have hind : (fun p : ℝ × ℝ ↦ S.indicator (fun _ : ℝ × (ℝ × ℝ) ↦ (1 : ℝ)) (t, p)) =
        {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2 ∧ (t : WithTop ℝ) < σ p}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext p; by_cases hp : p.1 ≤ t ∧ t < p.2 ∧ (t : WithTop ℝ) < σ p <;>
        simp [S, indicator_of_mem, indicator_of_notMem, hp]
    rw [nonAttackerMass_apply, hind, integral_indicator hAt, setIntegral_const, smul_eq_mul,
      mul_one]]
  exact (stronglyMeasurable_const.indicator hS).integral_prod_right'.measurable

theorem measurable_attackerStock {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {σ : ℝ × ℝ → WithTop ℝ} (hσ : Measurable σ) (ηr : ℝ) :
    Measurable (attackerStock μ σ ηr) := by
  let S : Set (ℝ × (ℝ × ℝ)) := {q | q.2.1 ≤ q.1 ∧ q.1 < q.2.2 ∧ σ q.2 ≤ (q.1 : WithTop ℝ)}
  have hS : MeasurableSet S :=
    (measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst).inter
      ((measurableSet_lt measurable_fst (measurable_snd.comp measurable_snd)).inter
        (measurableSet_le (hσ.comp measurable_snd) measurable_fst.withTop_coe))
  let F : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ Real.exp (-ηr * (q.1 - (σ q.2).untopD 0))
  have hF : Measurable F := Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_fst.sub ((hσ.comp measurable_snd).untopD 0)))
  rw [show attackerStock μ σ ηr = fun t ↦ ∫ p, S.indicator F (t, p) ∂μ by
    funext t
    rw [attackerStock_apply, ← integral_indicator (measurableSet_activeAttackSet hσ t)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_); dsimp only
    by_cases hp : p.1 ≤ t ∧ t < p.2 ∧ σ p ≤ (t : WithTop ℝ)
    · rw [indicator_of_mem hp, indicator_of_mem (show (t, p) ∈ S from hp)]
      cases h : σ p with
      | top => exact absurd (h ▸ hp.2.2) (not_le_of_gt (WithTop.coe_lt_top t))
      | coe r => simp [F, h]
    · rw [indicator_of_notMem hp, indicator_of_notMem (show (t, p) ∉ S from hp)]]
  exact (hF.stronglyMeasurable.indicator hS).integral_prod_right'.measurable

theorem measurable_boardMass {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {σ : ℝ × ℝ → WithTop ℝ} (hσ : Measurable σ) (ηr : ℝ) : Measurable (boardMass μ σ ηr) := by
  rw [boardMass_def]; exact (measurable_nonAttackerMass hσ).add (measurable_attackerStock hσ ηr)

theorem intervalIntegrable_attackerStock {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {σ : ℝ × ℝ → WithTop ℝ} (hσ : Measurable σ) {ηr : ℝ} (hηr : 0 ≤ ηr) (a b : ℝ) :
    IntervalIntegrable (attackerStock μ σ ηr) volume a b :=
  intervalIntegrable_of_measurable_bounded (measurable_attackerStock hσ ηr)
    (attackerStock_nonneg μ σ ηr)
    (fun t ↦ (attackerStock_le_refBoardMass hσ hηr t).trans (refBoardMass_le_total μ t)) a b

theorem intervalIntegrable_boardMass {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {σ : ℝ × ℝ → WithTop ℝ} (hσ : Measurable σ) {ηr : ℝ} (hηr : 0 ≤ ηr) (a b : ℝ) :
    IntervalIntegrable (boardMass μ σ ηr) volume a b :=
  intervalIntegrable_of_measurable_bounded (measurable_boardMass hσ ηr)
    (boardMass_nonneg μ σ ηr)
    (fun t ↦ (boardMass_le_refBoardMass hσ hηr t).trans (refBoardMass_le_total μ t)) a b

theorem isAdmissiblePolicy_neverAttack (μ : Measure (ℝ × ℝ)) :
    IsAdmissiblePolicy μ (fun _ ↦ ⊤) :=
  ⟨measurable_const, Filter.Eventually.of_forall fun _ _ hr ↦ absurd hr WithTop.top_ne_coe⟩

@[simp, grind =] theorem nonAttackerMass_neverAttack (μ : Measure (ℝ × ℝ)) (t : ℝ) :
    nonAttackerMass μ (fun _ ↦ ⊤) t = refBoardMass μ t := by
  simp [nonAttackerMass_apply, refBoardMass_apply, WithTop.coe_lt_top]

private lemma activeAttackSet_neverAttack_empty (t : ℝ) :
    {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2 ∧ (⊤ : WithTop ℝ) ≤ (t : WithTop ℝ)} = ∅ := by
  ext p; simp [not_le_of_gt (WithTop.coe_lt_top t)]

@[simp, grind =] theorem attackerStock_neverAttack (μ : Measure (ℝ × ℝ)) (ηr t : ℝ) :
    attackerStock μ (fun _ ↦ ⊤) ηr t = 0 := by
  rw [attackerStock_apply, activeAttackSet_neverAttack_empty, Measure.restrict_empty,
    integral_zero_measure]

@[simp, grind =] theorem removedLiveMass_neverAttack (μ : Measure (ℝ × ℝ)) (ηr t : ℝ) :
    removedLiveMass μ (fun _ ↦ ⊤) ηr t = 0 := by
  rw [removedLiveMass_apply, activeAttackSet_neverAttack_empty, Measure.restrict_empty,
    integral_zero_measure]

@[simp, grind =] theorem boardMass_neverAttack (μ : Measure (ℝ × ℝ)) (ηr t : ℝ) :
    boardMass μ (fun _ ↦ ⊤) ηr t = refBoardMass μ t := by simp [boardMass_apply]

@[simp, grind =] theorem everAttackedMass_neverAttack (μ : Measure (ℝ × ℝ)) (t : ℝ) :
    everAttackedMass μ (fun _ ↦ ⊤) t = 0 := by
  have hempty : {p : ℝ × ℝ | (⊤ : WithTop ℝ) ≤ (t : WithTop ℝ) ∧
      (⊤ : WithTop ℝ) < (p.2 : WithTop ℝ)} = ∅ := by
    ext p; simp [not_le_of_gt (WithTop.coe_lt_top t)]
  rw [everAttackedMass_apply, hempty, measureReal_empty]

@[simp, grind =] theorem totalEverAttackedMass_neverAttack (μ : Measure (ℝ × ℝ)) :
    totalEverAttackedMass μ (fun _ ↦ ⊤) = 0 := by
  have hempty : {p : ℝ × ℝ | (⊤ : WithTop ℝ) < (p.2 : WithTop ℝ)} = ∅ := by ext p; simp
  rw [totalEverAttackedMass_def, hempty, measureReal_empty]

@[simp, grind =] theorem attackFraction_neverAttack (μ : Measure (ℝ × ℝ)) :
    attackFraction μ (fun _ ↦ ⊤) = 0 := by simp [attackFraction_def]

/-- The never-attack policy `σ ≡ ⊤` is admissible, generates zero attacking stock, realizes
`refBoardMass μ`, and has zero total participation. -/
theorem neverAttack_flow (μ : Measure (ℝ × ℝ)) (ηr : ℝ) :
    IsAdmissiblePolicy μ (fun _ ↦ ⊤) ∧
      attackerStock μ (fun _ ↦ ⊤) ηr = (fun _ ↦ 0) ∧
      boardMass μ (fun _ ↦ ⊤) ηr = refBoardMass μ ∧
      totalEverAttackedMass μ (fun _ ↦ ⊤) = 0 ∧
      attackFraction μ (fun _ ↦ ⊤) = 0 :=
  ⟨isAdmissiblePolicy_neverAttack μ, funext (attackerStock_neverAttack μ ηr),
    funext (boardMass_neverAttack μ ηr), totalEverAttackedMass_neverAttack μ,
    attackFraction_neverAttack μ⟩

/-- If `μ`-a.e. cohort attacks before exiting and `0 < totalEverBoardMass μ`, then
`attackFraction μ σ = 1`. -/
theorem attackFraction_eq_one_of_ae_attacks {μ : Measure (ℝ × ℝ)} {σ : ℝ × ℝ → WithTop ℝ}
    (hpos : 0 < totalEverBoardMass μ) (hae : ∀ᵐ p ∂μ, σ p < (p.2 : WithTop ℝ)) :
    attackFraction μ σ = 1 := by
  have hset : {p : ℝ × ℝ | σ p < (p.2 : WithTop ℝ)} =ᵐ[μ] Set.univ := by
    filter_upwards [hae] with p hp; simp [hp]
  rw [attackFraction_def, totalEverAttackedMass_def, totalEverBoardMass_def,
    measureReal_def, measureReal_def, measure_congr hset]
  exact div_self (by simpa [totalEverBoardMass_def, measureReal_def] using ne_of_gt hpos)

theorem attackerStock_eq_zero_of_ae_never {μ : Measure (ℝ × ℝ)} {σ : ℝ × ℝ → WithTop ℝ}
    (hae : ∀ᵐ p ∂μ, σ p = ⊤) (ηr t : ℝ) :
    attackerStock μ σ ηr t = 0 := by
  have hnull : μ {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2 ∧ σ p ≤ (t : WithTop ℝ)} = 0 := by
    refine measure_mono_null (fun p hp ↦ ?_) (ae_iff.mp hae)
    intro htop
    exact not_le_of_gt (WithTop.coe_lt_top t) (htop ▸ hp.2.2)
  rw [attackerStock_apply, Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]

theorem boardMass_eq_refBoardMass_of_ae_never {μ : Measure (ℝ × ℝ)} {σ : ℝ × ℝ → WithTop ℝ}
    (hae : ∀ᵐ p ∂μ, σ p = ⊤) (ηr t : ℝ) :
    boardMass μ σ ηr t = refBoardMass μ t := by
  have hset : {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2 ∧ (t : WithTop ℝ) < σ p} =ᵐ[μ]
      {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.2} := by
    filter_upwards [hae] with p hp; simp [hp, WithTop.coe_lt_top]
  rw [boardMass_apply, attackerStock_eq_zero_of_ae_never hae, add_zero, nonAttackerMass_apply,
    refBoardMass_apply, measureReal_def, measureReal_def, measure_congr hset]

theorem totalEverAttackedMass_eq_zero_of_ae_never {μ : Measure (ℝ × ℝ)} {σ : ℝ × ℝ → WithTop ℝ}
    (hae : ∀ᵐ p ∂μ, σ p = ⊤) : totalEverAttackedMass μ σ = 0 := by
  have hnull : μ {p : ℝ × ℝ | σ p < (p.2 : WithTop ℝ)} = 0 := by
    refine measure_mono_null (fun p hp ↦ ?_) (ae_iff.mp hae)
    intro htop
    exact not_lt_of_ge le_top (htop ▸ (show σ p < (p.2 : WithTop ℝ) from hp))
  rw [totalEverAttackedMass_def, measureReal_def, hnull, ENNReal.toReal_zero]

/-- If `μ`-a.e. cohort never attacks, then `attackFraction μ σ = 0` and `attackerStock ≡ 0`. -/
theorem attackFraction_eq_zero_of_ae_never {μ : Measure (ℝ × ℝ)} {σ : ℝ × ℝ → WithTop ℝ}
    (hae : ∀ᵐ p ∂μ, σ p = ⊤) (ηr : ℝ) :
    attackFraction μ σ = 0 ∧ ∀ t, attackerStock μ σ ηr t = 0 :=
  ⟨by rw [attackFraction_def, totalEverAttackedMass_eq_zero_of_ae_never hae, zero_div],
    fun t ↦ attackerStock_eq_zero_of_ae_never hae ηr t⟩

end ForwardCohortFlow

/-! ### 4. Generic Equilibrium Interface (`IsNoAttackProfile`, `IsRuleConsistent`) -/

section EquilibriumInterface

/-- A cohort attack policy `σ` is a no-attack profile when `μ`-a.e. cohort never attacks. -/
def IsNoAttackProfile (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) : Prop :=
  ∀ᵐ p ∂μ, σ p = ⊤

theorem isNoAttackProfile_iff (μ : Measure (ℝ × ℝ)) (σ : ℝ × ℝ → WithTop ℝ) :
    IsNoAttackProfile μ σ ↔ ∀ᵐ p ∂μ, σ p = ⊤ := by rfl

theorem isNoAttackProfile_neverAttack (μ : Measure (ℝ × ℝ)) :
    IsNoAttackProfile μ (fun _ ↦ ⊤) := Filter.Eventually.of_forall fun _ ↦ rfl

/-- For an admissible policy on a finite measure, `IsNoAttackProfile μ σ` is equivalent to
`totalEverAttackedMass μ σ = 0`. -/
theorem isNoAttackProfile_iff_totalEverAttackedMass_eq_zero {μ : Measure (ℝ × ℝ)}
    [IsFiniteMeasure μ] {σ : ℝ × ℝ → WithTop ℝ} (hσ : IsAdmissiblePolicy μ σ) :
    IsNoAttackProfile μ σ ↔ totalEverAttackedMass μ σ = 0 := by
  refine ⟨totalEverAttackedMass_eq_zero_of_ae_never, fun hzero ↦ ?_⟩
  rw [totalEverAttackedMass_def, measureReal_def, ENNReal.toReal_eq_zero_iff] at hzero
  have hnotlt : ∀ᵐ p ∂μ, ¬ (σ p < (p.2 : WithTop ℝ)) :=
    ae_iff.mpr (by simpa using hzero.resolve_right (measure_ne_top μ _))
  rw [isNoAttackProfile_iff]
  filter_upwards [hσ.2, hnotlt] with p hp hnp
  cases h : σ p with
  | top => rfl
  | coe r => exact absurd (h.symm ▸ WithTop.coe_lt_coe.mpr (hp r h).2) hnp

/-- Generic consistency between a forward cohort policy `σ` and a stopping-rule participation
predicate `everAttacks Att M s τ`: `σ` is admissible and `μ`-a.e. cohort attacks before exiting
iff `everAttacks` holds along `(attackerStock μ σ ηr, boardMass μ σ ηr)`. -/
def IsRuleConsistent (everAttacks : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → Prop)
    (μ : Measure (ℝ × ℝ)) (ηr : ℝ) (σ : ℝ × ℝ → WithTop ℝ) : Prop :=
  IsAdmissiblePolicy μ σ ∧
    ∀ᵐ p ∂μ,
      (σ p < (p.2 : WithTop ℝ) ↔ everAttacks (attackerStock μ σ ηr) (boardMass μ σ ηr) p.1 p.2)

theorem isRuleConsistent_iff (everAttacks : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → Prop)
    (μ : Measure (ℝ × ℝ)) (ηr : ℝ) (σ : ℝ × ℝ → WithTop ℝ) :
    IsRuleConsistent everAttacks μ ηr σ ↔
      IsAdmissiblePolicy μ σ ∧
        ∀ᵐ p ∂μ, (σ p < (p.2 : WithTop ℝ) ↔
          everAttacks (attackerStock μ σ ηr) (boardMass μ σ ηr) p.1 p.2) := by rfl

/-- `σ ≡ ⊤` is consistent with `everAttacks` iff `μ`-a.e. cohort abstains under
`(0, refBoardMass μ)`. -/
theorem isRuleConsistent_neverAttack_iff (everAttacks : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → Prop)
    (μ : Measure (ℝ × ℝ)) (ηr : ℝ) :
    IsRuleConsistent everAttacks μ ηr (fun _ ↦ ⊤) ↔
      ∀ᵐ p ∂μ, ¬ everAttacks (fun _ ↦ 0) (refBoardMass μ) p.1 p.2 := by
  have hflow := neverAttack_flow μ ηr
  rw [isRuleConsistent_iff, hflow.2.1, hflow.2.2.1]
  simp [hflow.1]

/-- A consistent profile with `μ`-a.e. abstention along its own flow is a no-attack profile. -/
theorem isNoAttackProfile_of_isRuleConsistent
    {everAttacks : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → Prop} {μ : Measure (ℝ × ℝ)} {ηr : ℝ}
    {σ : ℝ × ℝ → WithTop ℝ} (hcons : IsRuleConsistent everAttacks μ ηr σ)
    (hnever : ∀ᵐ p ∂μ, ¬ everAttacks (attackerStock μ σ ηr) (boardMass μ σ ηr) p.1 p.2) :
    IsNoAttackProfile μ σ := by
  rw [isNoAttackProfile_iff]
  filter_upwards [hcons.1.2, hcons.2, hnever] with p hp hiff hneg
  cases h : σ p with
  | top => rfl
  | coe r => exact absurd (hiff.mp (h.symm ▸ WithTop.coe_lt_coe.mpr (hp r h).2)) hneg

/-- Converse obstruction: if a positive-measure set of cohorts wants to attack against the
no-attack flow `(0, refBoardMass μ)`, then no consistent policy can be a no-attack profile. -/
theorem not_isNoAttackProfile_of_isRuleConsistent_of_pos
    {everAttacks : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → Prop} {μ : Measure (ℝ × ℝ)} {ηr : ℝ}
    {σ : ℝ × ℝ → WithTop ℝ} (hcons : IsRuleConsistent everAttacks μ ηr σ)
    {E : Set (ℝ × ℝ)} (hE_pos : 0 < μ E)
    (hE : ∀ p ∈ E, everAttacks (fun _ ↦ 0) (refBoardMass μ) p.1 p.2) :
    ¬ IsNoAttackProfile μ σ := by
  intro hno
  have hAtt : attackerStock μ σ ηr = fun _ ↦ 0 :=
    funext (attackerStock_eq_zero_of_ae_never hno ηr)
  have hM : boardMass μ σ ηr = refBoardMass μ :=
    funext (boardMass_eq_refBoardMass_of_ae_never hno ηr)
  have hneg : ∀ᵐ p ∂μ, ¬ everAttacks (fun _ ↦ 0) (refBoardMass μ) p.1 p.2 := by
    filter_upwards [hno, hcons.2] with p hp hiff
    rw [hAtt, hM] at hiff
    exact fun hEA ↦ not_lt_of_ge le_top (hp ▸ hiff.mpr hEA)
  exact ne_of_gt hE_pos (measure_mono_null (fun p hp ↦ by simpa using hE p hp) (ae_iff.mp hneg))

/-- If a consistent profile induces `μ`-a.e. participation and `0 < totalEverBoardMass μ`, then
`attackFraction μ σ = 1`. -/
theorem attackFraction_eq_one_of_isRuleConsistent
    {everAttacks : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → Prop} {μ : Measure (ℝ × ℝ)} {ηr : ℝ}
    {σ : ℝ × ℝ → WithTop ℝ} (hpos : 0 < totalEverBoardMass μ)
    (hcons : IsRuleConsistent everAttacks μ ηr σ)
    (hall : ∀ᵐ p ∂μ, everAttacks (attackerStock μ σ ηr) (boardMass μ σ ηr) p.1 p.2) :
    attackFraction μ σ = 1 :=
  attackFraction_eq_one_of_ae_attacks hpos (by
    filter_upwards [hcons.2, hall] with p hiff hp; exact hiff.mpr hp)

end EquilibriumInterface

end Papers.arxiv_2610_00902
