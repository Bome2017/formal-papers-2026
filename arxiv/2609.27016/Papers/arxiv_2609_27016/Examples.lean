module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soheyl Khalilpourazari, Hossein Hashemi
   Doulabi, "Stochastic Appointment Scheduling with Patient-and-Time-Dependent Probability
   Distributions", arXiv:2609.27016, https://arxiv.org/abs/2609.27016. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27016.Basic
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked Two-Patient Example and Concrete Counterexamples

Formalizes the worked two-patient appointment scheduling example from Appendix Section 2 of
Khalilpourazari and Hashemi Doulabi (`arXiv:2609.27016`) on a genuine discrete probability space
and provides compiling, genuine-carrier counterexamples for all mathematical discrepancies
documented in `README.md#formalization-notes`.

## Main declarations

- **Worked two-patient example**: `ExampleOmega`, `exampleMeasure`,
  `isProbabilityMeasure_exampleMeasure`, `exampleTMin`, `exampleSched`, `exampleServiceDur`,
  `measurable_exampleServiceDur`, `iIndepFun_exampleServiceDur`, `exampleServiceDur_probs`,
  `exampleSched_horizonFeasible`, `exampleSched_isFeasibleM1`, `example_finishTime_probs`,
  `example_z_0_0_of_ne`, `example_z_1_of_ne_three`, `example_z_1_other`, `example_z_2_other`,
  `example_expectedTotalCost`, and `example_m1Objective`.
- **Errata counterexamples**: `counterexample_appendix_final_transition`,
  `counterexample_strict_lt_closing_time`, `noshowMeasure`, `noshowTMin`, `noshowSched`,
  `noshowServiceDur`, `noshowAttend`, `noshowProb`, `iIndepFun_noshowAttend`, and
  `counterexample_noshow_wait_index`.

## Source correspondence

Corresponds to Appendix Section 2 (`POMS_Template_V1.tex`, lines 1445–1564, Table 14
`\label{exampletable}` and Equations (S.1)–(S.15) `\label{B.1}`–`\label{B.15}`), Section 3.1
(line 279), and Section 3.2 (lines 342–343) of `arXiv:2609.27016`.
-/

public section

namespace Papers.arxiv_2609_27016

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Uniform Finite-Space Probability and Independence Helpers -/

section UniformHelpers

private lemma uniformOfFinset_univ_apply_ennreal {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) [DecidablePred (· ∈ s)] :
    Measure.uniformOfFinset (Finset.univ : Finset α) s =
      (((Finset.univ.filter (fun x : α ↦ x ∈ s)).card : ℕ) : ℝ≥0∞) /
        (Fintype.card α : ℝ≥0∞) := by
  classical
  rw [Measure.uniformOfFinset_apply, Finset.card_univ]
  congr 2; exact congrArg Finset.card (by ext x; simp)

private lemma uniformOfFinset_univ_real {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) [DecidablePred (· ∈ s)] :
    (Measure.uniformOfFinset (Finset.univ : Finset α)).real s =
      ((Finset.univ.filter (fun x : α ↦ x ∈ s)).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [Measure.real, uniformOfFinset_univ_apply_ennreal, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma isProbabilityMeasure_uniformOfFinset_univ {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) := by
  refine ⟨?_⟩
  rw [uniformOfFinset_univ_apply_ennreal]
  have hcard : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa using ENNReal.div_self hcard (ENNReal.natCast_ne_top _)

private lemma uniformBoolProd_real_eq (s : Set (Bool × Bool)) [DecidablePred (· ∈ s)] :
    (Measure.uniformOfFinset (Finset.univ : Finset (Bool × Bool))).real s =
      ((if (false, false) ∈ s then (1 : ℝ) else 0) + (if (false, true) ∈ s then 1 else 0) +
       (if (true, false) ∈ s then 1 else 0) + (if (true, true) ∈ s then 1 else 0)) / 4 := by
  rw [uniformOfFinset_univ_real, show (Fintype.card (Bool × Bool) : ℝ) = 4 by norm_num,
    Finset.card_filter, Nat.cast_sum]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  ring

private lemma integral_uniformBoolProd (f : Bool × Bool → ℝ) :
    ∫ ω, f ω ∂(Measure.uniformOfFinset (Finset.univ : Finset (Bool × Bool))) =
      (f (false, false) + f (false, true) + f (true, false) + f (true, true)) / 4 := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Bool × Bool))) :=
    isProbabilityMeasure_uniformOfFinset_univ
  rw [integral_fintype .of_finite]
  have hpt : ∀ ω : Bool × Bool,
      (Measure.uniformOfFinset (Finset.univ : Finset (Bool × Bool))).real {ω} = 1 / 4 :=
    fun ω ↦ by rw [uniformBoolProd_real_eq]; rcases ω with ⟨_ | _, _ | _⟩ <;> norm_num
  simp only [hpt, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool]; ring

private lemma uniformBool_real_eq (s : Set Bool) [DecidablePred (· ∈ s)] :
    (Measure.uniformOfFinset (Finset.univ : Finset Bool)).real s =
      ((if false ∈ s then (1 : ℝ) else 0) + (if true ∈ s then 1 else 0)) / 2 := by
  rw [uniformOfFinset_univ_real, show (Fintype.card Bool : ℝ) = 2 by norm_num,
    Finset.card_filter, Nat.cast_sum]
  simp only [Fintype.sum_bool, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; ring

private lemma integral_uniformBool (f : Bool → ℝ) :
    ∫ ω, f ω ∂(Measure.uniformOfFinset (Finset.univ : Finset Bool)) = (f false + f true) / 2 := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
    isProbabilityMeasure_uniformOfFinset_univ
  rw [integral_fintype .of_finite]
  have hpt : ∀ ω : Bool,
      (Measure.uniformOfFinset (Finset.univ : Finset Bool)).real {ω} = 1 / 2 :=
    fun ω ↦ by rw [uniformBool_real_eq]; cases ω <;> norm_num
  simp only [hpt, smul_eq_mul, Fintype.sum_bool]; ring

private lemma iIndepFun_fin_two {Ω : Type*} {β : Fin 2 → Type*} [MeasurableSpace Ω]
    [∀ i, MeasurableSpace (β i)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ∀ i, Ω → β i} (h01 : IndepFun (f 0) (f 1) μ) : iIndepFun f μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · have hS : S = {0, 1} := by ext i; fin_cases i <;> simp [h0, h1]
    rw [hS, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    simpa [Set.biInter_insert, Set.biInter_singleton] using
      (indepFun_iff_measure_inter_preimage_eq_mul.mp h01) (sets 0) (sets 1)
        (hsets 0 h0) (hsets 1 h1)
  · have hS : S = {0} := by ext i; fin_cases i <;> simp [h0, h1]
    simp [hS]
  · have hS : S = {1} := by ext i; fin_cases i <;> simp [h0, h1]
    simp [hS]
  · have hS : S = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
    simp [hS, measure_univ]

end UniformHelpers

/-! ### Worked Two-Patient Numerical Example -/

section WorkedExample

/-- Sample space for the worked two-patient clinic session, representing independent binary
outcomes for the two patients' service durations. -/
abbrev ExampleOmega : Type := Bool × Bool

/-- Uniform probability measure on `ExampleOmega`, assigning probability `1 / 4` to each
joint realization of the two patients' service durations. -/
noncomputable def exampleMeasure : Measure ExampleOmega :=
  Measure.uniformOfFinset (Finset.univ : Finset ExampleOmega)

lemma exampleMeasure_def :
    exampleMeasure = Measure.uniformOfFinset (Finset.univ : Finset ExampleOmega) := by rfl

/-- `exampleMeasure` is a probability measure on `ExampleOmega`. -/
theorem isProbabilityMeasure_exampleMeasure : IsProbabilityMeasure exampleMeasure :=
  isProbabilityMeasure_uniformOfFinset_univ

/-- Minimum service duration grid counts `t^{min} = (2, 2)` (`20` minutes each under `θ = 10`). -/
def exampleTMin : Fin 2 → ℕ := ![2, 2]

lemma exampleTMin_def : exampleTMin = ![2, 2] := by rfl
@[simp] lemma exampleTMin_zero : exampleTMin 0 = 2 := by rfl
@[simp] lemma exampleTMin_one : exampleTMin 1 = 2 := by rfl

/-- Scheduled appointment ticks `x = (0, 3)` (`0` and `30` minutes under grid step `θ = 10`). -/
def exampleSched : Fin 2 → ℕ := ![0, 3]

lemma exampleSched_def : exampleSched = ![0, 3] := by rfl
@[simp] lemma exampleSched_zero : exampleSched 0 = 0 := by rfl
@[simp] lemma exampleSched_one : exampleSched 1 = 3 := by rfl

/-- Independent random service durations: Patient 1 takes `20` or `40` minutes w.p. `1 / 2` each,
and Patient 2 takes `20` or `30` minutes w.p. `1 / 2` each. -/
def exampleServiceDur : Fin 2 → ExampleOmega → ℝ :=
  ![fun ω ↦ if ω.1 then 40 else 20, fun ω ↦ if ω.2 then 30 else 20]

lemma exampleServiceDur_def :
    exampleServiceDur = ![fun ω ↦ if ω.1 then 40 else 20, fun ω ↦ if ω.2 then 30 else 20] := by
  rfl

@[simp] lemma exampleServiceDur_zero (ω : ExampleOmega) :
    exampleServiceDur 0 ω = if ω.1 then 40 else 20 := by rfl

@[simp] lemma exampleServiceDur_one (ω : ExampleOmega) :
    exampleServiceDur 1 ω = if ω.2 then 30 else 20 := by rfl

/-- Every service duration in the two-patient example is measurable. -/
theorem measurable_exampleServiceDur (p : Fin 2) : Measurable (exampleServiceDur p) :=
  measurable_of_countable _

private lemma indepFun_fst_snd_exampleMeasure :
    IndepFun (Prod.fst : ExampleOmega → Bool) (Prod.snd : ExampleOmega → Bool)
      exampleMeasure := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B _ _
  classical
  rw [exampleMeasure_def, uniformOfFinset_univ_apply_ennreal, uniformOfFinset_univ_apply_ennreal,
    uniformOfFinset_univ_apply_ennreal, show (Fintype.card ExampleOmega : ℝ≥0∞) = 4 by norm_num]
  have hAB : Finset.univ.filter (fun ω : ExampleOmega ↦ ω ∈ Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B) =
      (Finset.univ.filter (· ∈ A)) ×ˢ (Finset.univ.filter (· ∈ B)) := by ext ⟨a, b⟩; simp
  have hA : Finset.univ.filter (fun ω : ExampleOmega ↦ ω ∈ Prod.fst ⁻¹' A) =
      (Finset.univ.filter (· ∈ A)) ×ˢ (Finset.univ : Finset Bool) := by ext ⟨a, b⟩; simp
  have hB : Finset.univ.filter (fun ω : ExampleOmega ↦ ω ∈ Prod.snd ⁻¹' B) =
      (Finset.univ : Finset Bool) ×ˢ (Finset.univ.filter (· ∈ B)) := by ext ⟨a, b⟩; simp
  rw [hAB, hA, hB, Finset.card_product, Finset.card_product, Finset.card_product,
    show (Finset.univ : Finset Bool).card = 2 by rfl]
  set cA : ℝ≥0∞ := ((Finset.univ.filter (· ∈ A)).card : ℝ≥0∞)
  set cB : ℝ≥0∞ := ((Finset.univ.filter (· ∈ B)).card : ℝ≥0∞)
  simp only [Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv]
  have h24 : (2 : ℝ≥0∞) * 2 * 4⁻¹ = 1 := by
    rw [show (2 : ℝ≥0∞) * 2 = 4 by norm_num, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  calc cA * cB * 4⁻¹ = cA * cB * 4⁻¹ * 1 := (mul_one _).symm
    _ = cA * cB * 4⁻¹ * (2 * 2 * 4⁻¹) := by rw [h24]
    _ = cA * 2 * 4⁻¹ * (2 * cB * 4⁻¹) := by ring

/-- The two patients' service durations are mutually independent under `exampleMeasure`. -/
theorem iIndepFun_exampleServiceDur : iIndepFun exampleServiceDur exampleMeasure := by
  have : IsProbabilityMeasure exampleMeasure := isProbabilityMeasure_exampleMeasure
  exact iIndepFun_fin_two (indepFun_fst_snd_exampleMeasure.comp
    (φ := fun b : Bool ↦ if b then (40 : ℝ) else 20)
    (ψ := fun b : Bool ↦ if b then (30 : ℝ) else 20)
    (measurable_of_countable _) (measurable_of_countable _))

/-- Marginal service-duration probabilities: `(20, 40)` w.p. `(1/2, 1/2)` for Patient 1 and
`(20, 30)` w.p. `(1/2, 1/2)` for Patient 2. -/
theorem exampleServiceDur_probs :
    exampleMeasure.real {ω | exampleServiceDur 0 ω = 20} = 1 / 2 ∧
    exampleMeasure.real {ω | exampleServiceDur 0 ω = 40} = 1 / 2 ∧
    exampleMeasure.real {ω | exampleServiceDur 1 ω = 20} = 1 / 2 ∧
    exampleMeasure.real {ω | exampleServiceDur 1 ω = 30} = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [exampleMeasure_def, uniformBoolProd_real_eq]; norm_num)

private lemma example_mem_apptSlots_one (M t : ℕ) :
    t ∈ apptSlots M exampleTMin 1 ↔ 2 ≤ t ∧ t ≤ M := by
  rw [mem_apptSlots_of_pos M exampleTMin (by decide : 0 < (1 : Fin 2).1),
    show Finset.univ.filter (· < (1 : Fin 2)) = {0} by decide, Finset.sum_singleton,
    exampleTMin_zero]; omega

private lemma example_mem_finishSlots_one (M f : ℕ) :
    f ∈ finishSlots M exampleTMin 1 ↔ 2 ≤ f ∧ f ≤ M := by
  have hs : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  rw [hs, mem_finishSlots_succ, show Finset.Iic (0 : Fin 2) = {0} by decide, Finset.sum_singleton,
    exampleTMin_zero]; omega

private lemma example_mem_finishSlots_two (M f : ℕ) :
    f ∈ finishSlots M exampleTMin 2 ↔ 4 ≤ f ∧ f ≤ M := by
  have hs : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  rw [hs, mem_finishSlots_succ, show Finset.Iic (1 : Fin 2) = Finset.univ by decide,
    Fin.sum_univ_two, exampleTMin_zero, exampleTMin_one]; omega

private lemma example_finishTime_one_val (ω : ExampleOmega) :
    finishTime 10 exampleSched exampleServiceDur 1 ω = if ω.1 then 40 else 20 := by
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  have h0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  rw [h1, finishTime_succ, h0, finishTime_zero, exampleSched_zero, gridTime_zero, max_self,
    zero_add, exampleServiceDur_zero]

private lemma example_finishTime_two_val (ω : ExampleOmega) :
    finishTime 10 exampleSched exampleServiceDur 2 ω =
      max 30 (if ω.1 then 40 else 20) + (if ω.2 then 30 else 20) := by
  have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  have h1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  rw [h2, finishTime_succ, h1, example_finishTime_one_val, exampleSched_one, gridTime_def,
    exampleServiceDur_one]; norm_num

private lemma example_finishTime_mem_finishSlots {M : ℕ} (hM : 7 ≤ M) (i : Fin 3)
    (ω : ExampleOmega) :
    ∃ f ∈ finishSlots M exampleTMin i,
      finishTime 10 exampleSched exampleServiceDur i ω = gridTime 10 f := by
  fin_cases i <;> dsimp only
  · refine ⟨0, by simp, ?_⟩
    change finishTime 10 exampleSched exampleServiceDur 0 ω = gridTime 10 0
    rw [finishTime_zero, gridTime_zero]
  · change ∃ f ∈ finishSlots M exampleTMin 1,
      finishTime 10 exampleSched exampleServiceDur 1 ω = gridTime 10 f
    rw [example_finishTime_one_val]
    cases ω.1
    · exact ⟨2, (example_mem_finishSlots_one M 2).mpr (by omega), by rw [gridTime_def]; norm_num⟩
    · exact ⟨4, (example_mem_finishSlots_one M 4).mpr (by omega), by rw [gridTime_def]; norm_num⟩
  · change ∃ f ∈ finishSlots M exampleTMin 2,
      finishTime 10 exampleSched exampleServiceDur 2 ω = gridTime 10 f
    rw [example_finishTime_two_val]
    rcases ω with ⟨_ | _, _ | _⟩
    · exact ⟨5, (example_mem_finishSlots_two M 5).mpr (by omega), by rw [gridTime_def]; norm_num⟩
    · exact ⟨6, (example_mem_finishSlots_two M 6).mpr (by omega), by rw [gridTime_def]; norm_num⟩
    · exact ⟨6, (example_mem_finishSlots_two M 6).mpr (by omega), by rw [gridTime_def]; norm_num⟩
    · exact ⟨7, (example_mem_finishSlots_two M 7).mpr (by omega), by rw [gridTime_def]; norm_num⟩

/-- The two-patient schedule `x = (0, 3)` is horizon-feasible for every closing tick `M ≥ 7`
(i.e. clinic horizon `L + O ≥ 70` minutes). -/
theorem exampleSched_horizonFeasible_of_ge_seven {M : ℕ} (hM : 7 ≤ M) :
    IsHorizonFeasibleSchedule 10 M exampleTMin exampleMeasure exampleServiceDur exampleSched := by
  rw [isHorizonFeasibleSchedule_def]
  refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
  · fin_cases p <;> dsimp only
    · simp
    · change exampleSched 1 ∈ apptSlots M exampleTMin 1
      rw [example_mem_apptSlots_one, exampleSched_one]; omega
  · have h_empty : {ω | gridTime 10 M < finishTime 10 exampleSched exampleServiceDur p.succ ω} =
        ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rcases example_finishTime_mem_finishSlots hM p.succ ω with ⟨f, hf, hEq⟩
      rw [hEq]; exact (gridTime_le_iff (by norm_num)).mpr (le_of_mem_finishSlots hf)
    rw [h_empty, measureReal_empty]

/-- The two-patient schedule `x = (0, 3)` is horizon-feasible on the nine-tick grid
`T = {0, 10, ..., 90}`. -/
theorem exampleSched_horizonFeasible :
    IsHorizonFeasibleSchedule 10 9 exampleTMin exampleMeasure exampleServiceDur exampleSched :=
  exampleSched_horizonFeasible_of_ge_seven (by omega)

/-- The state variables `(scheduleToW exampleSched, scheduleToZ ...)` satisfy all constraints of
Model (M1) for every closing tick `M ≥ 7`. -/
theorem exampleSched_isFeasibleM1_of_ge_seven {M : ℕ} (hM : 7 ≤ M) :
    IsFeasibleM1 10 M exampleTMin exampleMeasure exampleServiceDur
      (scheduleToW exampleSched)
      (scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure) := by
  have : IsProbabilityMeasure exampleMeasure := isProbabilityMeasure_exampleMeasure
  have hθ : (0 : ℝ) < 10 := by norm_num
  have hfeas :=
    (isHorizonFeasibleSchedule_def ..).mp (exampleSched_horizonFeasible_of_ge_seven hM)
  have hx_mem : ∀ p : Fin 2, exampleSched p ∈ apptSlots M exampleTMin p := hfeas.1
  have h_ae : ∀ i : Fin 3, ∀ᵐ ω ∂exampleMeasure, ∃ f ∈ finishSlots M exampleTMin i,
      finishTime 10 exampleSched exampleServiceDur i ω = gridTime 10 f :=
    fun i ↦ Filter.Eventually.of_forall (example_finishTime_mem_finishSlots hM i)
  have h_sum_one : ∀ i : Fin 3,
      ∑ f ∈ finishSlots M exampleTMin i,
        exampleMeasure.real {ω | finishTime 10 exampleSched exampleServiceDur i ω =
          gridTime 10 f} = 1 :=
    fun i ↦ measureReal_sum_eq_one_of_ae_grid hθ
      (measurable_finishTime 10 exampleSched measurable_exampleServiceDur i) (h_ae i)
  have hcollapse : ∀ (p : Fin 2) (fPrev : ℕ) (g : ℕ → ℝ),
      ∑ t ∈ apptSlots M exampleTMin p,
        scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure p.castSucc fPrev (some t) *
          g t =
      exampleMeasure.real {ω | finishTime 10 exampleSched exampleServiceDur p.castSucc ω =
          gridTime 10 fPrev} * g (exampleSched p) := by
    intro p fPrev g
    rw [Finset.sum_eq_single (exampleSched p)]
    · rw [scheduleToZ_castSucc_some, scheduleToW_self, mul_one]
    · intro t _ ht
      rw [scheduleToZ_castSucc_some, scheduleToW_of_ne exampleSched ht, mul_zero, zero_mul]
    · intro hnot; exact absurd (hx_mem p) hnot
  rw [isFeasibleM1_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [Finset.sum_eq_single (exampleSched p)]
    · exact scheduleToW_self exampleSched p
    · intro t _ ht; exact scheduleToW_of_ne exampleSched ht
    · intro hnot; exact absurd (hx_mem p) hnot
  · intro p t _
    calc
      ∑ f ∈ finishSlots M exampleTMin p.castSucc,
          scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure p.castSucc f (some t)
        = (∑ f ∈ finishSlots M exampleTMin p.castSucc,
            exampleMeasure.real {ω | finishTime 10 exampleSched exampleServiceDur p.castSucc ω =
              gridTime 10 f}) * scheduleToW exampleSched p t := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun f _ ↦ scheduleToZ_castSucc_some ..
      _ = scheduleToW exampleSched p t := by rw [h_sum_one p.castSucc, one_mul]
  · intro p f _
    have hltp := measureReal_law_of_total_prob_indep (μ := exampleMeasure) hθ
      (S := finishSlots M exampleTMin p.castSucc)
      (measurable_finishTime 10 exampleSched measurable_exampleServiceDur p.castSucc)
      (measurable_exampleServiceDur p)
      (indepFun_finishTime_castSucc 10 exampleSched measurable_exampleServiceDur
        iIndepFun_exampleServiceDur p) (h_ae p.castSucc)
      (E := fun y d ↦ max (gridTime 10 (exampleSched p)) y + d = gridTime 10 f)
      (fun _ _ ↦ (measurable_const.add measurable_id) (measurableSet_singleton _))
    simp_rw [hcollapse, ← hltp, ← finishTime_succ]
    refine Fin.cases ?_ (fun q ↦ Fin.cases ?_ (fun r ↦ Fin.elim0 r) q) p
    · have hsucc : ((0 : Fin 2).succ : Fin 3) = (1 : Fin 2).castSucc := rfl
      rw [hsucc, nextApptSlots_castSucc, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h),
        Finset.sum_eq_single (exampleSched 1)]
      · rw [scheduleToZ_castSucc_some, scheduleToW_self, mul_one]
      · intro t _ ht; rw [scheduleToZ_castSucc_some, scheduleToW_of_ne exampleSched ht, mul_zero]
      · intro hnot; exact absurd (hx_mem 1) hnot
    · have hsucc : ((0 : Fin 1).succ.succ : Fin 3) = Fin.last 2 := rfl
      rw [hsucc, nextApptSlots_last, Finset.sum_singleton, scheduleToZ_last_none]
  · intro p
    have hltp := measureReal_law_of_total_prob_indep (μ := exampleMeasure) hθ
      (S := finishSlots M exampleTMin p.castSucc)
      (measurable_finishTime 10 exampleSched measurable_exampleServiceDur p.castSucc)
      (measurable_exampleServiceDur p)
      (indepFun_finishTime_castSucc 10 exampleSched measurable_exampleServiceDur
        iIndepFun_exampleServiceDur p) (h_ae p.castSucc)
      (E := fun y d ↦ gridTime 10 M < max (gridTime 10 (exampleSched p)) y + d)
      (fun _ _ ↦ measurableSet_lt measurable_const (measurable_const.add measurable_id))
    simp_rw [hcollapse, ← hltp, ← finishTime_succ]; exact hfeas.2 p
  · intro p t _; rw [scheduleToW_def]; split_ifs <;> simp
  · intro i f _ t ht
    refine Fin.lastCases ?_ (fun p ↦ ?_) i ht
    · intro htl
      rw [nextApptSlots_last, Finset.mem_singleton] at htl; subst htl
      rw [scheduleToZ_last_none]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
    · intro htp
      rw [nextApptSlots_castSucc, Finset.mem_image] at htp; rcases htp with ⟨k, _, rfl⟩
      rw [scheduleToZ_castSucc_some, scheduleToW_def]
      split_ifs
      · rw [mul_one]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
      · simp

/-- The state variables for `exampleSched` are feasible for Model (M1) on the nine-tick grid. -/
theorem exampleSched_isFeasibleM1 :
    IsFeasibleM1 10 9 exampleTMin exampleMeasure exampleServiceDur
      (scheduleToW exampleSched)
      (scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure) :=
  exampleSched_isFeasibleM1_of_ge_seven (by omega)

/-- Exact finish-time probabilities and `scheduleToZ` state variables for all six rows of the
worked two-patient example:
1. Dummy patient `0`, finish time `0`: `P(ỹ_0 = 0) = 1`, `z_{0, 0, 0} = 1`;
2. Patient `1`, finish time `20`: `P(ỹ_1 = 20) = 1 / 2`, `z_{1, 20, 30} = 1 / 2`;
3. Patient `1`, finish time `40`: `P(ỹ_1 = 40) = 1 / 2`, `z_{1, 40, 30} = 1 / 2`;
4. Patient `2`, finish time `50`: `P(ỹ_2 = 50) = 1 / 4`, `z_{2, 50, ·} = 1 / 4`;
5. Patient `2`, finish time `60`: `P(ỹ_2 = 60) = 1 / 2`, `z_{2, 60, ·} = 1 / 2`;
6. Patient `2`, finish time `70`: `P(ỹ_2 = 70) = 1 / 4`, `z_{2, 70, ·} = 1 / 4`. -/
theorem example_finishTime_probs :
    (exampleMeasure.real
      {ω | finishTime 10 exampleSched exampleServiceDur 0 ω = gridTime 10 0} = 1 ∧
      scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure 0 0 (some 0) = 1) ∧
    (exampleMeasure.real
      {ω | finishTime 10 exampleSched exampleServiceDur 1 ω = gridTime 10 2} = 1 / 2 ∧
      scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure 1 2 (some 3) = 1 / 2) ∧
    (exampleMeasure.real
      {ω | finishTime 10 exampleSched exampleServiceDur 1 ω = gridTime 10 4} = 1 / 2 ∧
      scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure 1 4 (some 3) = 1 / 2) ∧
    (exampleMeasure.real
      {ω | finishTime 10 exampleSched exampleServiceDur 2 ω = gridTime 10 5} = 1 / 4 ∧
      scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure 2 5 none = 1 / 4) ∧
    (exampleMeasure.real
      {ω | finishTime 10 exampleSched exampleServiceDur 2 ω = gridTime 10 6} = 1 / 2 ∧
      scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure 2 6 none = 1 / 2) ∧
    (exampleMeasure.real
      {ω | finishTime 10 exampleSched exampleServiceDur 2 ω = gridTime 10 7} = 1 / 4 ∧
      scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure 2 7 none = 1 / 4) := by
  have h0 : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
  have h1 : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
  have h2 : (2 : Fin 3) = Fin.last 2 := rfl
  rw [h0, scheduleToZ_castSucc_some, ← h0,
    show scheduleToW exampleSched 0 0 = 1 from scheduleToW_self exampleSched 0, mul_one,
    h1, scheduleToZ_castSucc_some, scheduleToZ_castSucc_some, ← h1,
    show scheduleToW exampleSched 1 3 = 1 from scheduleToW_self exampleSched 1, mul_one,
    h2, scheduleToZ_last_none, scheduleToZ_last_none, scheduleToZ_last_none, ← h2]
  simp only [and_self]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [exampleMeasure_def, uniformBoolProd_real_eq]
    simp only [Set.mem_ofPred_eq, finishTime_zero, example_finishTime_one_val,
      example_finishTime_two_val, gridTime_def]
    norm_num

/-- State variable `z_{0, 0, t}` vanishes for every slot `t ≠ 0`. -/
theorem example_z_0_0_of_ne {t : ℕ} (ht : t ≠ 0) :
    scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure 0 0 (some t) = 0 := by
  have h0 : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
  rw [h0, scheduleToZ_castSucc_some, scheduleToW_of_ne exampleSched (by simpa using ht), mul_zero]

/-- State variable `z_{1, f, t}` vanishes whenever `t ≠ 3`. -/
theorem example_z_1_of_ne_three (f : ℕ) {t : ℕ} (ht : t ≠ 3) :
    scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure 1 f (some t) = 0 := by
  have h1 : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
  rw [h1, scheduleToZ_castSucc_some, scheduleToW_of_ne exampleSched (by simpa using ht), mul_zero]

/-- Patient 1 has zero finish probability and zero state variables at every tick `f ∉ {2, 4}`. -/
theorem example_z_1_other {f : ℕ} (hf2 : f ≠ 2) (hf4 : f ≠ 4) (t : ℕ) :
    exampleMeasure.real
      {ω | finishTime 10 exampleSched exampleServiceDur 1 ω = gridTime 10 f} = 0 ∧
    scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure 1 f (some t) = 0 := by
  have hp : exampleMeasure.real
      {ω | finishTime 10 exampleSched exampleServiceDur 1 ω = gridTime 10 f} = 0 := by
    rw [exampleMeasure_def, uniformBoolProd_real_eq]
    simp only [Set.mem_ofPred_eq, example_finishTime_one_val, gridTime_def]
    have h20 : (20 : ℝ) ≠ 10 * (f : ℕ) := fun h ↦
      hf2 (Nat.cast_injective (R := ℝ) (by push_cast; linarith : (f : ℝ) = (2 : ℕ)))
    have h40 : (40 : ℝ) ≠ 10 * (f : ℕ) := fun h ↦
      hf4 (Nat.cast_injective (R := ℝ) (by push_cast; linarith : (f : ℝ) = (4 : ℕ)))
    norm_num [h20, h40]
  have h1 : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
  exact ⟨hp, by rw [h1, scheduleToZ_castSucc_some, ← h1, hp, zero_mul]⟩

/-- Terminal state variable `z_{2, f, ·}` vanishes for every grid tick `f ∉ {5, 6, 7}`. -/
theorem example_z_2_other {f : ℕ} (hf5 : f ≠ 5) (hf6 : f ≠ 6) (hf7 : f ≠ 7) :
    scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure 2 f none = 0 := by
  have h2 : (2 : Fin 3) = Fin.last 2 := rfl
  rw [h2, scheduleToZ_last_none, ← h2, exampleMeasure_def, uniformBoolProd_real_eq]
  simp only [Set.mem_ofPred_eq, example_finishTime_two_val, gridTime_def]
  have h50 : (50 : ℝ) ≠ 10 * (f : ℕ) := fun h ↦
    hf5 (Nat.cast_injective (R := ℝ) (by push_cast; linarith : (f : ℝ) = (5 : ℕ)))
  have h60 : (60 : ℝ) ≠ 10 * (f : ℕ) := fun h ↦
    hf6 (Nat.cast_injective (R := ℝ) (by push_cast; linarith : (f : ℝ) = (6 : ℕ)))
  have h70 : (70 : ℝ) ≠ 10 * (f : ℕ) := fun h ↦
    hf7 (Nat.cast_injective (R := ℝ) (by push_cast; linarith : (f : ℝ) = (7 : ℕ)))
  norm_num [h50, h60, h70]

/-- Exact expected total cost of `exampleSched` for regular session length `L = 60`:
expected waiting time is `5`, expected idle time is `5`, and expected overtime is `5 / 2`. -/
theorem example_expectedTotalCost (αp αd αo : ℝ) :
    expectedTotalCost 10 60 αp αd αo exampleMeasure exampleServiceDur exampleSched =
      5 * αp + 5 * αd + 5 / 2 * αo := by
  have hx0 : ∀ h : 0 < 2, exampleSched ⟨0, h⟩ = 0 := fun _ ↦ rfl
  rw [expectedTotalCost_def, exampleMeasure_def, integral_uniformBoolProd]
  have h_eval : ∀ ω : ExampleOmega,
      (∑ p : Fin 2,
          (αp * Scheduling.seqWaitTime 10 exampleSched (fun q ↦ exampleServiceDur q ω) p +
           αd * Scheduling.seqIdleTime 10 exampleSched (fun q ↦ exampleServiceDur q ω) p) +
        αo * Scheduling.seqOvertime 10 60 exampleSched (fun q ↦ exampleServiceDur q ω)) =
      αp * max 0 ((if ω.1 then 40 else 20) - 30) +
      αd * max 0 (30 - (if ω.1 then 40 else 20)) +
      αo * max 0 (max 30 (if ω.1 then 40 else 20) + (if ω.2 then 30 else 20) - 60) := by
    intro ω
    rw [Fin.sum_univ_two, Scheduling.seqWaitTime_zero, Scheduling.seqIdleTime_zero,
      Scheduling.slotTime_apply, exampleSched_zero,
      ← max_sub_eq_seqWaitTime 10 hx0 exampleServiceDur 1 ω,
      ← max_sub_eq_seqIdleTime 10 hx0 exampleServiceDur 1 ω]
    have h1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
    have h2 : (1 : Fin 2).succ = (2 : Fin 3) := rfl
    have htop : (⊤ : Fin 2) = 1 := rfl
    rw [h1, example_finishTime_one_val, exampleSched_one, gridTime_def, Scheduling.seqOvertime_eq,
      Scheduling.seqMakespan_def, htop,
      ← finishTime_succ_eq_seqCompletionTime hx0 exampleServiceDur 1 ω, h2,
      example_finishTime_two_val]
    norm_num
  simp only [h_eval]; norm_num; ring

/-- The Model (M1) objective evaluated at `scheduleToZ` on the nine-tick grid matches the true
expected total cost `5 * αp + 5 * αd + (5 / 2) * αo` for `L = 60`. -/
theorem example_m1Objective (αp αd αo : ℝ) :
    m1Objective 10 60 αp αd αo 9 exampleTMin exampleMeasure exampleServiceDur
      (scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure) =
      5 * αp + 5 * αd + 5 / 2 * αo := by
  rw [m1Objective_def, Fin.sum_univ_three]
  let term : Fin 3 → ℕ → Option ℕ → ℝ := fun i f t ↦
    (m1WaitCost αp 10 i f t + m1IdleCost αd 10 i f t +
      m1OvertimeCost αo 10 60 exampleMeasure exampleServiceDur i f t) *
      scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure i f t
  change (∑ f ∈ finishSlots 9 exampleTMin 0, ∑ t ∈ nextApptSlots 9 exampleTMin 0, term 0 f t) +
      (∑ f ∈ finishSlots 9 exampleTMin 1, ∑ t ∈ nextApptSlots 9 exampleTMin 1, term 1 f t) +
      (∑ f ∈ finishSlots 9 exampleTMin 2, ∑ t ∈ nextApptSlots 9 exampleTMin 2, term 2 f t) = _
  have h0 : ∑ f ∈ finishSlots 9 exampleTMin 0, ∑ t ∈ nextApptSlots 9 exampleTMin 0, term 0 f t =
      0 := by
    have hc0 : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
    rw [finishSlots_zero, Finset.sum_singleton, hc0, nextApptSlots_castSucc, apptSlots_zero,
      Finset.image_singleton, Finset.sum_singleton]
    dsimp only [term]
    rw [m1WaitCost_castSucc_some, m1IdleCost_castSucc_some, m1OvertimeCost_castSucc_some, ← hc0,
      example_finishTime_probs.1.2, mul_one, waitCostCoeff_def, idleCostCoeff_def,
      overtimeCostCoeff_def, gridTime_zero, exampleMeasure_def, integral_uniformBoolProd]
    norm_num
  have h2 : ∑ f ∈ finishSlots 9 exampleTMin 2, ∑ t ∈ nextApptSlots 9 exampleTMin 2, term 2 f t =
      0 := by
    have hl : (2 : Fin 3) = Fin.last 2 := rfl
    rw [hl, nextApptSlots_last]; simp [term]
  have h1 : ∑ f ∈ finishSlots 9 exampleTMin 1, ∑ t ∈ nextApptSlots 9 exampleTMin 1, term 1 f t =
      5 * αp + 5 * αd + 5 / 2 * αo := by
    have hc1 : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
    have hinner : ∀ f ∈ finishSlots 9 exampleTMin 1,
        ∑ t ∈ nextApptSlots 9 exampleTMin 1, term 1 f t = term 1 f (some 3) := by
      intro f _
      rw [hc1, nextApptSlots_castSucc, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h),
        Finset.sum_eq_single 3]
      · intro t _ ht; simp only [term, ← hc1, example_z_1_of_ne_three f ht, mul_zero]
      · intro hnot; exact absurd ((example_mem_apptSlots_one 9 3).mpr (by omega)) hnot
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_subset (s₁ := {2, 4})
      (fun f hf ↦ by rw [example_mem_finishSlots_one]; fin_cases hf <;> omega)
      (fun f _ hf ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf
        simp only [term, (example_z_1_other hf.1 hf.2 3).2, mul_zero]),
      Finset.sum_pair (by decide)]
    dsimp only [term]
    rw [hc1, m1WaitCost_castSucc_some, m1IdleCost_castSucc_some, m1OvertimeCost_castSucc_some,
      m1WaitCost_castSucc_some, m1IdleCost_castSucc_some, m1OvertimeCost_castSucc_some, ← hc1,
      example_finishTime_probs.2.1.2, example_finishTime_probs.2.2.1.2, waitCostCoeff_def,
      idleCostCoeff_def, overtimeCostCoeff_def, waitCostCoeff_def, idleCostCoeff_def,
      overtimeCostCoeff_def, exampleMeasure_def, integral_uniformBoolProd,
      integral_uniformBoolProd]
    simp only [gridTime_def, exampleServiceDur_one]; norm_num; ring
  rw [h0, h1, h2]; ring

end WorkedExample

/-! ### Genuine-Carrier Counterexamples for Source Discrepancies -/

section Counterexamples

/-- Counterexample for the final transition calculation of Patient 2 at finish time `70` on the
worked two-patient instance: `z_{2, 70, ·} = 1 / 4 ≠ 1 / 2`, `z_{2, 50, ·} = 1 / 4 ≠ 1 / 2`,
the transition term `z_{1, 40, 30} * P(max(30, 40) + d̃_2 = 70)` equals `1 / 4 ≠ 0`, and the full
transition sum over `F_1 × T_2` equals `1 / 4`. -/
theorem counterexample_appendix_final_transition :
    scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure 2 7 none = 1 / 4 ∧
    scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure 2 7 none ≠ 1 / 2 ∧
    scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure 2 5 none = 1 / 4 ∧
    scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure 2 5 none ≠ 1 / 2 ∧
    scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure 1 4 (some 3) *
      exampleMeasure.real
        {ω | max (gridTime 10 3) (gridTime 10 4) + exampleServiceDur 1 ω = gridTime 10 7} =
      1 / 4 ∧
    scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure 1 4 (some 3) *
      exampleMeasure.real
        {ω | max (gridTime 10 3) (gridTime 10 4) + exampleServiceDur 1 ω = gridTime 10 7} ≠ 0 ∧
    (∑ fPrev ∈ finishSlots 9 exampleTMin 1, ∑ t ∈ apptSlots 9 exampleTMin 1,
      scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure 1 fPrev (some t) *
        exampleMeasure.real
          {ω | max (gridTime 10 t) (gridTime 10 fPrev) + exampleServiceDur 1 ω =
            gridTime 10 7}) = 1 / 4 := by
  have hprob : exampleMeasure.real
      {ω | max (gridTime 10 3) (gridTime 10 4) + exampleServiceDur 1 ω = gridTime 10 7} =
      1 / 2 := by
    rw [exampleMeasure_def, uniformBoolProd_real_eq]
    simp only [Set.mem_ofPred_eq, gridTime_def, exampleServiceDur_one]; norm_num
  have hterm : scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure 1 4 (some 3) *
      exampleMeasure.real
        {ω | max (gridTime 10 3) (gridTime 10 4) + exampleServiceDur 1 ω = gridTime 10 7} =
      1 / 4 := by rw [example_finishTime_probs.2.2.1.2, hprob]; norm_num
  have htrans :
      (∑ fPrev ∈ finishSlots 9 exampleTMin 1, ∑ t ∈ apptSlots 9 exampleTMin 1,
        scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure 1 fPrev (some t) *
          exampleMeasure.real
            {ω | max (gridTime 10 t) (gridTime 10 fPrev) + exampleServiceDur 1 ω =
              gridTime 10 7}) = 1 / 4 := by
    have hM1 := (isFeasibleM1_def ..).mp exampleSched_isFeasibleM1
    have heq := hM1.2.2.1 1 7 ((example_mem_finishSlots_two 9 7).mpr (by omega))
    have hlast : (1 : Fin 2).succ = Fin.last 2 := rfl
    rw [hlast, nextApptSlots_last, Finset.sum_singleton] at heq
    exact heq.trans example_finishTime_probs.2.2.2.2.2.2
  refine ⟨example_finishTime_probs.2.2.2.2.2.2, ?_, example_finishTime_probs.2.2.2.1.2, ?_,
    hterm, ?_, htrans⟩
  · rw [example_finishTime_probs.2.2.2.2.2.2]; norm_num
  · rw [example_finishTime_probs.2.2.2.1.2]; norm_num
  · rw [hterm]; norm_num

/-- Counterexample showing that restricting finish-time state variables to the strict inequality
`f_i < L + O` contradicts horizon feasibility (`ỹ_i ≤ L + O`): on the genuine two-patient session
with closing horizon `M = 7` (`L + O = 70`), `exampleSched` is horizon-feasible and yields a
feasible Model (M1) solution, yet `z_{2, 70, ·} = 1 / 4 ≠ 0`, the strict-inequality sum over
`f < 7` is only `3 / 4 ≠ 1`, and every feasible Model (M1) solution satisfies `1 / 4 ≤ z 2 7 none`
and thus cannot vanish at `f = 7`. -/
theorem counterexample_strict_lt_closing_time :
    IsHorizonFeasibleSchedule 10 7 exampleTMin exampleMeasure exampleServiceDur exampleSched ∧
    IsFeasibleM1 10 7 exampleTMin exampleMeasure exampleServiceDur
      (scheduleToW exampleSched)
      (scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure) ∧
    scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure 2 7 none = 1 / 4 ∧
    (∑ f ∈ (finishSlots 7 exampleTMin 2).filter (fun f ↦ gridTime 10 f < gridTime 10 7),
      scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure 2 f none) = 3 / 4 ∧
    (∀ w z, IsFeasibleM1 10 7 exampleTMin exampleMeasure exampleServiceDur w z →
      1 / 4 ≤ z 2 7 none ∧ ¬ (∀ i f t, gridTime 10 f = gridTime 10 7 → z i f t = 0)) := by
  have hstrict_sum :
      (∑ f ∈ (finishSlots 7 exampleTMin 2).filter (fun f ↦ gridTime 10 f < gridTime 10 7),
        scheduleToZ 10 exampleSched exampleServiceDur exampleMeasure 2 f none) = 3 / 4 := by
    have hfilt : (finishSlots 7 exampleTMin 2).filter (fun f ↦ gridTime 10 f < gridTime 10 7) =
        {4, 5, 6} := by
      ext f
      simp only [Finset.mem_filter, example_mem_finishSlots_two, Finset.mem_insert,
        Finset.mem_singleton, gridTime_lt_iff (by norm_num : (0 : ℝ) < 10)]
      omega
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      example_z_2_other (f := 4) (by decide) (by decide) (by decide),
      example_finishTime_probs.2.2.2.1.2, example_finishTime_probs.2.2.2.2.1.2]
    norm_num
  have hall : ∀ w z, IsFeasibleM1 10 7 exampleTMin exampleMeasure exampleServiceDur w z →
      1 / 4 ≤ z 2 7 none ∧ ¬ (∀ i f t, gridTime 10 f = gridTime 10 7 → z i f t = 0) := by
    intro w z hM1
    rcases (isFeasibleM1_def ..).mp hM1 with ⟨hc2, hc3, hc4, hc5, _, hc7⟩
    have hz00 : z 0 0 (some 0) = 1 := by
      have hw0 : w 0 0 = 1 := by simpa using hc2 0
      have h := hc3 0 0 (by simp)
      have hc0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
      rw [hc0, finishSlots_zero, Finset.sum_singleton, hw0] at h; exact h
    have h4_mem : (4 : ℕ) ∈ finishSlots 7 exampleTMin 1 :=
      (example_mem_finishSlots_one 7 4).mpr (by omega)
    have hsum14 : ∑ t ∈ apptSlots 7 exampleTMin 1, z 1 4 (some t) = 1 / 2 := by
      have h := hc4 0 4 h4_mem
      have hc0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
      have hs0 : (0 : Fin 2).succ = (1 : Fin 2).castSucc := rfl
      rw [hc0, finishSlots_zero, apptSlots_zero, Finset.sum_singleton, Finset.sum_singleton,
        hz00, one_mul, hs0, nextApptSlots_castSucc,
        Finset.sum_image (fun _ _ _ _ heq ↦ Option.some.inj heq)] at h
      have hp : exampleMeasure.real
          {ω | max (gridTime 10 0) (gridTime 10 0) + exampleServiceDur 0 ω = gridTime 10 4} =
          1 / 2 := by
        rw [exampleMeasure_def, uniformBoolProd_real_eq]
        simp only [Set.mem_ofPred_eq, gridTime_def, exampleServiceDur_zero]; norm_num
      exact h.symm.trans hp
    have hz_nonneg : ∀ fPrev ∈ finishSlots 7 exampleTMin 1, ∀ t ∈ apptSlots 7 exampleTMin 1,
        0 ≤ z 1 fPrev (some t) := by
      intro fPrev hfPrev t ht
      have h1 : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
      refine (hc7 1 fPrev hfPrev (some t) ?_).1
      rw [h1, nextApptSlots_castSucc]; exact Finset.mem_image_of_mem some ht
    have hz_tail_zero : ∀ t ∈ apptSlots 7 exampleTMin 1, 5 ≤ t → z 1 4 (some t) = 0 := by
      intro t ht ht5
      have h5 := hc5 1; have h1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl; rw [h1] at h5
      have hsum_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun fPrev hfPrev ↦
        Finset.sum_nonneg fun s hs ↦ mul_nonneg (hz_nonneg fPrev hfPrev s hs)
          measureReal_nonneg)).mp h5 4 h4_mem
      have hprod_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun s hs ↦
        mul_nonneg (hz_nonneg 4 h4_mem s hs) measureReal_nonneg)).mp hsum_zero t ht
      have hp_pos : 0 < exampleMeasure.real
          {ω | gridTime 10 7 < max (gridTime 10 t) (gridTime 10 4) + exampleServiceDur 1 ω} := by
        have hsub : {(true, true)} ⊆
            {ω : ExampleOmega |
              gridTime 10 7 < max (gridTime 10 t) (gridTime 10 4) + exampleServiceDur 1 ω} := by
          intro ω hω; rw [Set.mem_singleton_iff] at hω; subst hω
          simp only [Set.mem_ofPred_eq, gridTime_def, exampleServiceDur_one, ↓reduceIte]
          have ht_real : (5 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht5
          have hle : 10 * (t : ℝ) ≤ max (10 * (t : ℝ)) (10 * (4 : ℕ)) := le_max_left _ _
          push_cast at *; linarith
        have hsing : exampleMeasure.real ({(true, true)} : Set ExampleOmega) = 1 / 4 := by
          rw [exampleMeasure_def, uniformBoolProd_real_eq]; norm_num
        have : IsProbabilityMeasure exampleMeasure := isProbabilityMeasure_exampleMeasure
        linarith [measureReal_mono (μ := exampleMeasure) hsub]
      exact (mul_eq_zero.mp hprod_zero).resolve_right hp_pos.ne'
    have hsub234 : ({2, 3, 4} : Finset ℕ) ⊆ apptSlots 7 exampleTMin 1 := fun t ht ↦ by
      rw [example_mem_apptSlots_one]; fin_cases ht <;> omega
    have hlow_sum : ∑ t ∈ ({2, 3, 4} : Finset ℕ), z 1 4 (some t) = 1 / 2 := by
      rw [Finset.sum_subset hsub234 (fun t ht hnt ↦ by
        rw [example_mem_apptSlots_one] at ht
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnt
        exact hz_tail_zero t ((example_mem_apptSlots_one 7 t).mpr ht) (by omega)), hsum14]
    have hz27_ge : 1 / 4 ≤ z 2 7 none := by
      have h := hc4 1 7 ((example_mem_finishSlots_two 7 7).mpr (by omega))
      have h1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
      have h2 : (1 : Fin 2).succ = Fin.last 2 := rfl
      rw [h1, h2, nextApptSlots_last, Finset.sum_singleton] at h
      have hge1 : ∑ t ∈ apptSlots 7 exampleTMin 1, z 1 4 (some t) *
            exampleMeasure.real
              {ω | max (gridTime 10 t) (gridTime 10 4) + exampleServiceDur 1 ω =
                gridTime 10 7} ≤ z 2 7 none := by
        change _ ≤ z (Fin.last 2) 7 none; rw [← h]
        refine Finset.single_le_sum
          (f := fun fPrev ↦ ∑ t ∈ apptSlots 7 exampleTMin 1, z 1 fPrev (some t) *
            exampleMeasure.real
              {ω | max (gridTime 10 t) (gridTime 10 fPrev) + exampleServiceDur 1 ω =
                gridTime 10 7})
          (fun fPrev hfPrev ↦ Finset.sum_nonneg fun t ht ↦
            mul_nonneg (hz_nonneg fPrev hfPrev t ht) measureReal_nonneg) h4_mem
      have hEq : ∑ t ∈ ({2, 3, 4} : Finset ℕ), z 1 4 (some t) * (1 / 2) =
          ∑ t ∈ apptSlots 7 exampleTMin 1, z 1 4 (some t) *
            exampleMeasure.real
              {ω | max (gridTime 10 t) (gridTime 10 4) + exampleServiceDur 1 ω =
                gridTime 10 7} := by
        rw [← Finset.sum_subset hsub234 (fun t ht hnt ↦ by
          rw [example_mem_apptSlots_one] at ht
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnt
          rw [hz_tail_zero t ((example_mem_apptSlots_one 7 t).mpr ht) (by omega), zero_mul])]
        refine Finset.sum_congr rfl fun t ht ↦ congrArg (z 1 4 (some t) * ·) ?_
        fin_cases ht
        all_goals
          rw [exampleMeasure_def, uniformBoolProd_real_eq]
          simp only [Set.mem_ofPred_eq, gridTime_def, exampleServiceDur_one]; norm_num
      rw [← hEq, ← Finset.sum_mul, hlow_sum] at hge1; linarith
    exact ⟨hz27_ge, fun hvanish ↦ by linarith [hvanish 2 7 none rfl]⟩
  exact ⟨exampleSched_horizonFeasible_of_ge_seven (by omega),
    exampleSched_isFeasibleM1_of_ge_seven (by omega),
    example_finishTime_probs.2.2.2.2.2.2, hstrict_sum, hall⟩

/-- Uniform probability measure on `Bool`, modeling a patient with no-show probability `1 / 2`. -/
noncomputable def noshowMeasure : Measure Bool :=
  Measure.uniformOfFinset (Finset.univ : Finset Bool)

lemma noshowMeasure_def :
    noshowMeasure = Measure.uniformOfFinset (Finset.univ : Finset Bool) := by rfl

/-- `noshowMeasure` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_noshowMeasure : IsProbabilityMeasure noshowMeasure :=
  isProbabilityMeasure_uniformOfFinset_univ

/-- Minimum duration grid counts `t^{min} = (1, 1)` for the two-patient no-show example. -/
def noshowTMin : Fin 2 → ℕ := ![1, 1]

lemma noshowTMin_def : noshowTMin = ![1, 1] := by rfl
@[simp] lemma noshowTMin_zero : noshowTMin 0 = 1 := by rfl
@[simp] lemma noshowTMin_one : noshowTMin 1 = 1 := by rfl

/-- Schedule `x = (0, 1)` (`0` and `10` minutes under grid step `θ = 10`). -/
def noshowSched : Fin 2 → ℕ := ![0, 1]

lemma noshowSched_def : noshowSched = ![0, 1] := by rfl
@[simp] lemma noshowSched_zero : noshowSched 0 = 0 := by rfl
@[simp] lemma noshowSched_one : noshowSched 1 = 1 := by rfl

/-- Deterministic service durations `d_1 = 20` and `d_2 = 10` for the no-show counterexample. -/
def noshowServiceDur : Fin 2 → Bool → ℝ := ![fun _ ↦ 20, fun _ ↦ 10]

lemma noshowServiceDur_def : noshowServiceDur = ![fun _ ↦ 20, fun _ ↦ 10] := by rfl
@[simp] lemma noshowServiceDur_zero (ω : Bool) : noshowServiceDur 0 ω = 20 := by rfl
@[simp] lemma noshowServiceDur_one (ω : Bool) : noshowServiceDur 1 ω = 10 := by rfl

/-- Attendance indicators: Patient 1 always attends (`true`), while Patient 2 attends with
probability `1 / 2` (`ω = true`) and is a no-show with probability `1 / 2` (`ω = false`). -/
def noshowAttend : Fin 2 → Bool → Bool := ![fun _ ↦ true, fun ω ↦ ω]

lemma noshowAttend_def : noshowAttend = ![fun _ ↦ true, fun ω ↦ ω] := by rfl
@[simp] lemma noshowAttend_zero (ω : Bool) : noshowAttend 0 ω = true := by rfl
@[simp] lemma noshowAttend_one (ω : Bool) : noshowAttend 1 ω = ω := by rfl

/-- No-show probabilities `π(p, t)` induced by `noshowAttend` under `noshowMeasure`. -/
noncomputable def noshowProb (p : Fin 2) (_ : ℕ) : ℝ :=
  noshowMeasure.real {ω | noshowAttend p ω = false}

lemma noshowProb_def (p : Fin 2) (t : ℕ) :
    noshowProb p t = noshowMeasure.real {ω | noshowAttend p ω = false} := by rfl

/-- Attendance indicators in the two-patient no-show example are mutually independent. -/
theorem iIndepFun_noshowAttend : iIndepFun noshowAttend noshowMeasure := by
  have : IsProbabilityMeasure noshowMeasure := isProbabilityMeasure_noshowMeasure
  have h01 : IndepFun (noshowAttend 0) (noshowAttend 1) noshowMeasure := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B _ _
    by_cases hT : true ∈ A
    · have hpre : noshowAttend 0 ⁻¹' A = Set.univ := by ext ω; simp [hT]
      rw [hpre, Set.univ_inter, measure_univ, one_mul]
    · have hpre : noshowAttend 0 ⁻¹' A = ∅ := by ext ω; simp [hT]
      rw [hpre, Set.empty_inter, measure_empty, zero_mul]
  exact iIndepFun_fin_two h01

/-- Counterexample showing that weighting the waiting cost coefficient `c^p_{i, f_i, t_{i+1}}` by
`(1 - π_{i, t})` instead of `(1 - π_{i+1, t_{i+1}})` overcounts waiting time for no-show patients:
on a horizon-feasible two-patient session where Patient 1 always attends (`π_1 = 0`, finishing at
`20`) and Patient 2 is scheduled at `10` with no-show probability `π_2 = 1 / 2`, the true expected
waiting cost of Patient 2 is `5`, matching `(1 - π_{2, 10}) * c^p_{1, 20, 10} = 5`, whereas
`(1 - π_{1, t}) * c^p_{1, 20, 10} = 10 ≠ 5` for every slot `t`. -/
theorem counterexample_noshow_wait_index :
    IsHorizonFeasibleSchedule 10 4 noshowTMin noshowMeasure noshowServiceDur noshowSched ∧
    (∀ t : ℕ, noshowProb 0 t = 0) ∧
    (∀ t : ℕ, noshowProb 1 t = 1 / 2) ∧
    (∫ ω, (if noshowAttend 1 ω then
        (1 : ℝ) * max 0 (finishTime 10 noshowSched noshowServiceDur 1 ω -
          gridTime 10 (noshowSched 1))
      else 0) ∂noshowMeasure) = 5 ∧
    (1 - noshowProb 1 (noshowSched 1)) * waitCostCoeff 1 10 2 1 = 5 ∧
    (∀ t : ℕ, (1 - noshowProb 0 t) * waitCostCoeff 1 10 2 1 = 10 ∧
      (1 - noshowProb 0 t) * waitCostCoeff 1 10 2 1 ≠ 5) := by
  have hpi0 : ∀ t : ℕ, noshowProb 0 t = 0 := fun _ ↦ by
    rw [noshowProb_def, noshowMeasure_def, uniformBool_real_eq]; norm_num
  have hpi1 : ∀ t : ℕ, noshowProb 1 t = 1 / 2 := fun _ ↦ by
    rw [noshowProb_def, noshowMeasure_def, uniformBool_real_eq]; norm_num
  have hf1 : ∀ ω : Bool, finishTime 10 noshowSched noshowServiceDur 1 ω = 20 := fun ω ↦ by
    have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    have h0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
    rw [h1, finishTime_succ, h0, finishTime_zero, noshowSched_zero, gridTime_zero, max_self,
      zero_add, noshowServiceDur_zero]
  have hf2 : ∀ ω : Bool, finishTime 10 noshowSched noshowServiceDur 2 ω = 30 := fun ω ↦ by
    have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
    have h1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
    rw [h2, finishTime_succ, h1, hf1, noshowSched_one, gridTime_def, noshowServiceDur_one]
    norm_num
  have hfeas :
      IsHorizonFeasibleSchedule 10 4 noshowTMin noshowMeasure noshowServiceDur noshowSched := by
    rw [isHorizonFeasibleSchedule_def]
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
    · fin_cases p <;> dsimp only
      · simp
      · change noshowSched 1 ∈ apptSlots 4 noshowTMin 1
        rw [mem_apptSlots_of_pos 4 noshowTMin (by decide : 0 < (1 : Fin 2).1),
          show Finset.univ.filter (· < (1 : Fin 2)) = {0} by decide, Finset.sum_singleton,
          noshowTMin_zero, noshowSched_one]; omega
    · have h_empty :
          {ω | gridTime 10 4 < finishTime 10 noshowSched noshowServiceDur p.succ ω} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, gridTime_def]
        fin_cases p <;> dsimp only
        · change finishTime 10 noshowSched noshowServiceDur 1 ω ≤ 10 * (4 : ℕ)
          rw [hf1]; norm_num
        · change finishTime 10 noshowSched noshowServiceDur 2 ω ≤ 10 * (4 : ℕ)
          rw [hf2]; norm_num
      rw [h_empty, measureReal_empty]
  have hint :
      (∫ ω, (if noshowAttend 1 ω then
          (1 : ℝ) * max 0 (finishTime 10 noshowSched noshowServiceDur 1 ω -
            gridTime 10 (noshowSched 1))
        else 0) ∂noshowMeasure) = 5 := by
    rw [noshowMeasure_def, integral_uniformBool]
    simp only [noshowAttend_one, hf1, noshowSched_one, gridTime_def]; norm_num
  have hrepaired : (1 - noshowProb 1 (noshowSched 1)) * waitCostCoeff 1 10 2 1 = 5 := by
    rw [hpi1, waitCostCoeff_def, gridTime_def, gridTime_def]; norm_num
  have hwrong : ∀ t : ℕ, (1 - noshowProb 0 t) * waitCostCoeff 1 10 2 1 = 10 ∧
      (1 - noshowProb 0 t) * waitCostCoeff 1 10 2 1 ≠ 5 := fun t ↦ by
    have heq : (1 - noshowProb 0 t) * waitCostCoeff 1 10 2 1 = 10 := by
      rw [hpi0, waitCostCoeff_def, gridTime_def, gridTime_def]; norm_num
    exact ⟨heq, by rw [heq]; norm_num⟩
  exact ⟨hfeas, hpi0, hpi1, hint, hrepaired, hwrong⟩

end Counterexamples

end Papers.arxiv_2609_27016
