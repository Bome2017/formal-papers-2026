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
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Basic

/-!
# Validity and Optimization Equivalence of Model (M1)

Proves Theorem 1 (`\label{thm:model_validity}`) of Khalilpourazari and Hashemi Doulabi
(`arXiv:2609.27016`), its optimization equivalence with minimizing expected total scheduling
cost, and polynomial variable/constraint size bounds versus exponential joint scenario counts.

## Main declarations

- **Service-time grid support**: `IsGridServiceDist`, `isGridServiceDist_def`,
  `isGridServiceDist_iff`.
- **Schedule extraction (Statement 1, `w` variables)**:
  `existsUnique_slot_of_sum_eq_one_of_binary`, `existsUnique_slot_of_isFeasibleM1`,
  `extractedSchedule`, `extractedSchedule_mem_apptSlots`, `w_eq_scheduleToW_extractedSchedule`,
  `extractedSchedule_zero`.
- **Forward feasibility**: `ae_finishTime_mem_finishSlots`, `isFeasibleM1_scheduleToWZ`.
- **Theorem 1, Statement 1 (inductive state identification)**:
  `isHorizonFeasibleSchedule_extractedSchedule`, `z_eq_scheduleToZ_of_isFeasibleM1`.
- **Theorem 1, Statement 2 & Validity**: `m1Objective_scheduleToZ_eq_expectedTotalCost`,
  `m1Objective_eq_expectedTotalCost`, `model_m1_validity`.
- **Optimization equivalence**: `m1Objective_image_eq_expectedTotalCost_image`,
  `isGLB_m1Objective_iff`, `sInf_m1Objective_eq_sInf_expectedTotalCost`,
  `finite_isHorizonFeasibleSchedule`, `exists_optimal_m1_solution`.
- **Polynomial model size vs. exponential scenarios**: `wVarIndex`, `zVarIndex`,
  `flowConstraintIndex`, `m1ConstraintIndex`, `card_wVarIndex_le`, `card_zVarIndex_le`,
  `card_m1ConstraintIndex_le`, `card_jointScenarios_eq`, `le_card_jointScenarios`,
  `measureReal_jointScenario_pos`.

## Source correspondence

Corresponds to Section 3.1 (`POMS_Template_V1.tex`, lines 214–326, Theorem 1), Section 4.2.1
(`lines 570–571`), and Appendix Section 1 (`Proof of Theorem 1`, lines 1393–1444) of
`arXiv:2609.27016`.
-/

public section

namespace Papers.arxiv_2609_27016

open MeasureTheory ProbabilityTheory

/-! ### Grid-Support Hypothesis for Service Times -/

section GridServiceDist

/-- Stochastic service durations `d` are supported almost surely on multiples of `θ` bounded
below by the minimum service-time grid indices `tMin`. -/
def IsGridServiceDist {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (θ : ℝ) (tMin : Fin n → ℕ) (μ : Measure Ω) (d : Fin n → Ω → ℝ) : Prop :=
  ∀ p : Fin n, ∀ᵐ ω ∂μ, ∃ k : ℕ, tMin p ≤ k ∧ d p ω = gridTime θ k

lemma isGridServiceDist_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (θ : ℝ) (tMin : Fin n → ℕ) (μ : Measure Ω) (d : Fin n → Ω → ℝ) :
    IsGridServiceDist θ tMin μ d ↔
      ∀ p : Fin n, ∀ᵐ ω ∂μ, ∃ k : ℕ, tMin p ≤ k ∧ d p ω = gridTime θ k := by rfl

@[simp] lemma isGridServiceDist_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (θ : ℝ) (tMin : Fin n → ℕ) (μ : Measure Ω) (d : Fin n → Ω → ℝ) :
    IsGridServiceDist θ tMin μ d ↔
      ∀ p : Fin n, ∀ᵐ ω ∂μ, ∃ k : ℕ, tMin p ≤ k ∧ d p ω = gridTime θ k := by rfl

private lemma gridTime_add (θ : ℝ) (a b : ℕ) :
    gridTime θ a + gridTime θ b = gridTime θ (a + b) := by
  rw [gridTime_def, gridTime_def, gridTime_def, Nat.cast_add, mul_add]

private lemma max_gridTime {θ : ℝ} (hθ : 0 ≤ θ) (a b : ℕ) :
    max (gridTime θ a) (gridTime θ b) = gridTime θ (max a b) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right (by rw [gridTime_def, gridTime_def]; exact
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) hθ), max_eq_right hab]
  · rw [max_eq_left (by rw [gridTime_def, gridTime_def]; exact
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hba) hθ), max_eq_left hba]

private lemma ae_le_of_measureReal_lt_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ}
    (h : μ.real {ω | c < X ω} = 0) : ∀ᵐ ω ∂μ, X ω ≤ c := by
  rw [ae_iff]
  simpa [not_le] using (measureReal_eq_zero_iff (measure_ne_top μ _)).mp h

private lemma measureReal_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : Set Ω) : μ.real s ≤ 1 := by
  have hle : μ s ≤ 1 := by simpa [measure_univ] using measure_mono (μ := μ) (Set.subset_univ s)
  simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top hle

private lemma eq_last_of_not_lt {n : ℕ} {i : Fin (n + 1)} (h : ¬ i.1 < n) : i = Fin.last n :=
  Fin.ext (by simp only [Fin.val_last]; omega)

private lemma slot_zero_eq_zero_of_mem_apptSlots {n : ℕ} {M : ℕ} {tMin : Fin n → ℕ}
    (h : 0 < n) {t : ℕ} (ht : t ∈ apptSlots M tMin ⟨0, h⟩) : t = 0 := by
  rw [apptSlots_def] at ht; simpa using ht

end GridServiceDist

/-! ### Schedule Extraction from Feasible `(w, z)` (Statement 1, `w` Variables) -/

section ScheduleExtraction

/-- If a `{0, 1}`-valued function on a finite set `S` sums to `1`, then there is a unique
element `t ∈ S` where it equals `1`. -/
theorem existsUnique_slot_of_sum_eq_one_of_binary {α : Type*} {S : Finset α} {f : α → ℝ}
    (hsum : ∑ t ∈ S, f t = 1) (hbin : ∀ t ∈ S, f t = 0 ∨ f t = 1) :
    ∃! t, t ∈ S ∧ f t = 1 := by
  classical
  have hex : ∃ t ∈ S, f t = 1 := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ t ∈ S, f t = 0 :=
      Finset.sum_eq_zero fun t ht ↦ (hbin t ht).resolve_right (hnone t ht)
    linarith
  rcases hex with ⟨t₀, ht₀S, hft₀⟩
  refine ⟨t₀, ⟨ht₀S, hft₀⟩, ?_⟩
  rintro t ⟨htS, hft⟩
  by_contra hne
  have hnonneg : ∀ x ∈ S, 0 ≤ f x := fun x hx ↦ by rcases hbin x hx with h0 | h1 <;> linarith
  have hsub : ({t, t₀} : Finset α) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ ↦ hnonneg x hx
  rw [Finset.sum_pair hne, hft, hft₀, hsum] at hle
  linarith

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {θ : ℝ} {M : ℕ} {tMin : Fin n → ℕ}
  {μ : Measure Ω} {d : Fin n → Ω → ℝ} {w : Fin n → ℕ → ℝ} {z : Fin (n + 1) → ℕ → Option ℕ → ℝ}

/-- Any feasible solution `(w, z)` of Model (M1) assigns each patient `p` a unique slot
`t ∈ apptSlots M tMin p` with `w p t = 1`. -/
theorem existsUnique_slot_of_isFeasibleM1
    (hfeas : IsFeasibleM1 θ M tMin μ d w z) (p : Fin n) :
    ∃! t, t ∈ apptSlots M tMin p ∧ w p t = 1 := by
  have ⟨h2, _, _, _, h6, _⟩ := (isFeasibleM1_def ..).mp hfeas
  exact existsUnique_slot_of_sum_eq_one_of_binary (h2 p) (h6 p)

/-- The unique deterministic appointment schedule extracted from a feasible solution `(w, z)`
of Model (M1). -/
noncomputable def extractedSchedule (hfeas : IsFeasibleM1 θ M tMin μ d w z) (p : Fin n) : ℕ :=
  (existsUnique_slot_of_isFeasibleM1 hfeas p).exists.choose

/-- Every slot of `extractedSchedule hfeas` belongs to `apptSlots M tMin p`. -/
theorem extractedSchedule_mem_apptSlots (hfeas : IsFeasibleM1 θ M tMin μ d w z) (p : Fin n) :
    extractedSchedule hfeas p ∈ apptSlots M tMin p :=
  ((existsUnique_slot_of_isFeasibleM1 hfeas p).exists.choose_spec).1

/-- At the extracted slot, the assignment variable `w` takes the value `1`. -/
theorem w_extractedSchedule_eq_one (hfeas : IsFeasibleM1 θ M tMin μ d w z) (p : Fin n) :
    w p (extractedSchedule hfeas p) = 1 :=
  ((existsUnique_slot_of_isFeasibleM1 hfeas p).exists.choose_spec).2

/-- Any allowed slot `t` with `w p t = 1` coincides with `extractedSchedule hfeas p`. -/
theorem eq_extractedSchedule_of_w_eq_one (hfeas : IsFeasibleM1 θ M tMin μ d w z)
    {p : Fin n} {t : ℕ} (ht : t ∈ apptSlots M tMin p) (hw : w p t = 1) :
    t = extractedSchedule hfeas p :=
  (existsUnique_slot_of_isFeasibleM1 hfeas p).unique ⟨ht, hw⟩
    ⟨extractedSchedule_mem_apptSlots hfeas p, w_extractedSchedule_eq_one hfeas p⟩

/-- On `apptSlots M tMin p`, the feasible assignment variable `w` coincides with
`scheduleToW (extractedSchedule hfeas)`. -/
theorem w_eq_scheduleToW_extractedSchedule (hfeas : IsFeasibleM1 θ M tMin μ d w z)
    (p : Fin n) {t : ℕ} (ht : t ∈ apptSlots M tMin p) :
    w p t = scheduleToW (extractedSchedule hfeas) p t := by
  have ⟨_, _, _, _, h6, _⟩ := (isFeasibleM1_def ..).mp hfeas
  by_cases hteq : t = extractedSchedule hfeas p
  · rw [hteq, w_extractedSchedule_eq_one hfeas p, scheduleToW_self]
  · rw [scheduleToW_of_ne _ hteq]
    exact (h6 p t ht).resolve_right fun h1 ↦ hteq (eq_extractedSchedule_of_w_eq_one hfeas ht h1)

/-- Patient `1` is always scheduled at slot `0` in any extracted schedule. -/
theorem extractedSchedule_zero (hfeas : IsFeasibleM1 θ M tMin μ d w z) (h : 0 < n) :
    extractedSchedule hfeas ⟨0, h⟩ = 0 :=
  slot_zero_eq_zero_of_mem_apptSlots h (extractedSchedule_mem_apptSlots hfeas ⟨0, h⟩)

end ScheduleExtraction

/-! ### Forward Feasibility and Finish-Time Support -/

section ForwardFeasibility

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {θ : ℝ} {M : ℕ} {tMin : Fin n → ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {d : Fin n → Ω → ℝ} {x : Fin n → ℕ}
  {z : Fin (n + 1) → ℕ → Option ℕ → ℝ}

private lemma sum_Iic_eq_add_filter_lt (tMin : Fin n → ℕ) (p : Fin n) :
    ∑ q ∈ Finset.Iic p, tMin q =
      tMin p + ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ q.1 < p.castSucc.1), tMin q := by
  have hset : Finset.Iic p =
      insert p (Finset.univ.filter (fun q : Fin n ↦ q.1 < p.castSucc.1)) := by
    ext q
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_castSucc, Fin.le_iff_val_le_val, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp)]

private lemma ae_finishTime_succ_mem_finishSlots
    (hθ : 0 < θ) (hd_grid : IsGridServiceDist θ tMin μ d) {p : Fin n}
    (h_prev : ∀ᵐ ω ∂μ, ∃ f ∈ finishSlots M tMin p.castSucc,
      finishTime θ x d p.castSucc ω = gridTime θ f)
    (h_hor : μ.real {ω | gridTime θ M < finishTime θ x d p.succ ω} = 0) :
    ∀ᵐ ω ∂μ, ∃ f ∈ finishSlots M tMin p.succ, finishTime θ x d p.succ ω = gridTime θ f := by
  filter_upwards [h_prev, (isGridServiceDist_def ..).mp hd_grid p,
    ae_le_of_measureReal_lt_eq_zero h_hor] with ω ⟨fPrev, hfPrev, hftPrev⟩ ⟨k, hk, hdk⟩ hωle
  have hft : finishTime θ x d p.succ ω = gridTime θ (max (x p) fPrev + k) := by
    rw [finishTime_succ, hftPrev, hdk, max_gridTime hθ.le, gridTime_add]
  refine ⟨max (x p) fPrev + k, (mem_finishSlots_succ ..).mpr
    ⟨(gridTime_le_iff hθ).mp (hft ▸ hωle), ?_⟩, hft⟩
  have hlb := sum_tMin_le_of_mem_finishSlots hfPrev
  have hmax : fPrev ≤ max (x p) fPrev := le_max_right _ _
  rw [sum_Iic_eq_add_filter_lt]; omega

/-- For a horizon-feasible schedule `x` under grid-supported service durations, every finish time
`finishTime θ x d i` almost surely takes values in `{gridTime θ f | f ∈ finishSlots M tMin i}`. -/
theorem ae_finishTime_mem_finishSlots
    (hθ : 0 < θ) (hd_grid : IsGridServiceDist θ tMin μ d)
    (hx : IsHorizonFeasibleSchedule θ M tMin μ d x) (i : Fin (n + 1)) :
    ∀ᵐ ω ∂μ, ∃ f ∈ finishSlots M tMin i, finishTime θ x d i ω = gridTime θ f := by
  have ⟨_, hx_hor⟩ := (isHorizonFeasibleSchedule_def ..).mp hx
  induction i using Fin.induction with
  | zero => exact Filter.Eventually.of_forall fun _ ↦ ⟨0, by simp, by simp⟩
  | succ p ih => exact ae_finishTime_succ_mem_finishSlots hθ hd_grid ih (hx_hor p)

private lemma sum_z_mul_prob_eq_measureReal
    (hθ : 0 < θ) (hd_meas : ∀ p, Measurable (d p)) (hd_indep : iIndepFun d μ)
    {p : Fin n} (hx_slot : x p ∈ apptSlots M tMin p)
    (h_ae : ∀ᵐ ω ∂μ, ∃ f ∈ finishSlots M tMin p.castSucc,
      finishTime θ x d p.castSucc ω = gridTime θ f)
    (hz : ∀ fPrev ∈ finishSlots M tMin p.castSucc, ∀ t ∈ apptSlots M tMin p,
      z p.castSucc fPrev (some t) = scheduleToZ θ x d μ p.castSucc fPrev (some t))
    {E : ℝ → ℝ → ℝ → Prop}
    (hE : ∀ fPrev ∈ finishSlots M tMin p.castSucc,
      MeasurableSet {y : ℝ | E (gridTime θ (x p)) (gridTime θ fPrev) y}) :
    ∑ fPrev ∈ finishSlots M tMin p.castSucc, ∑ t ∈ apptSlots M tMin p,
        z p.castSucc fPrev (some t) *
          μ.real {ω | E (gridTime θ t) (gridTime θ fPrev) (d p ω)} =
      μ.real {ω | E (gridTime θ (x p)) (finishTime θ x d p.castSucc ω) (d p ω)} := by
  have hcollapse :
      ∑ fPrev ∈ finishSlots M tMin p.castSucc, ∑ t ∈ apptSlots M tMin p,
          z p.castSucc fPrev (some t) *
            μ.real {ω | E (gridTime θ t) (gridTime θ fPrev) (d p ω)} =
        ∑ fPrev ∈ finishSlots M tMin p.castSucc,
          μ.real {ω | finishTime θ x d p.castSucc ω = gridTime θ fPrev} *
            μ.real {ω | E (gridTime θ (x p)) (gridTime θ fPrev) (d p ω)} := by
    refine Finset.sum_congr rfl fun fPrev hfPrev ↦ ?_
    rw [Finset.sum_eq_single (x p)]
    · rw [hz fPrev hfPrev (x p) hx_slot, scheduleToZ_castSucc_some, scheduleToW_self, mul_one]
    · exact fun t ht hne ↦ by
        rw [hz fPrev hfPrev t ht, scheduleToZ_castSucc_some, scheduleToW_of_ne x hne, mul_zero,
          zero_mul]
    · exact fun hnot ↦ absurd hx_slot hnot
  rw [hcollapse]
  exact (measureReal_law_of_total_prob_indep hθ (measurable_finishTime θ x hd_meas p.castSucc)
    (hd_meas p) (indepFun_finishTime_castSucc θ x hd_meas hd_indep p) h_ae
    (E := fun y dp ↦ E (gridTime θ (x p)) y dp) hE).symm

private lemma sum_z_mul_prob_eq_finishTime_eq
    (hθ : 0 < θ) (hd_meas : ∀ p, Measurable (d p)) (hd_indep : iIndepFun d μ)
    {p : Fin n} (hx_slot : x p ∈ apptSlots M tMin p)
    (h_ae : ∀ᵐ ω ∂μ, ∃ f ∈ finishSlots M tMin p.castSucc,
      finishTime θ x d p.castSucc ω = gridTime θ f)
    (hz : ∀ fPrev ∈ finishSlots M tMin p.castSucc, ∀ t ∈ apptSlots M tMin p,
      z p.castSucc fPrev (some t) = scheduleToZ θ x d μ p.castSucc fPrev (some t)) (f : ℕ) :
    ∑ fPrev ∈ finishSlots M tMin p.castSucc, ∑ t ∈ apptSlots M tMin p,
        z p.castSucc fPrev (some t) *
          μ.real {ω | max (gridTime θ t) (gridTime θ fPrev) + d p ω = gridTime θ f} =
      μ.real {ω | finishTime θ x d p.succ ω = gridTime θ f} := by
  simpa [finishTime_succ] using sum_z_mul_prob_eq_measureReal hθ hd_meas hd_indep hx_slot h_ae hz
    (E := fun t fPrev y ↦ max t fPrev + y = gridTime θ f)
    (fun _ _ ↦ (measurable_const.add measurable_id) (measurableSet_singleton _))

private lemma sum_z_mul_prob_eq_finishTime_gt
    (hθ : 0 < θ) (hd_meas : ∀ p, Measurable (d p)) (hd_indep : iIndepFun d μ)
    {p : Fin n} (hx_slot : x p ∈ apptSlots M tMin p)
    (h_ae : ∀ᵐ ω ∂μ, ∃ f ∈ finishSlots M tMin p.castSucc,
      finishTime θ x d p.castSucc ω = gridTime θ f)
    (hz : ∀ fPrev ∈ finishSlots M tMin p.castSucc, ∀ t ∈ apptSlots M tMin p,
      z p.castSucc fPrev (some t) = scheduleToZ θ x d μ p.castSucc fPrev (some t)) :
    ∑ fPrev ∈ finishSlots M tMin p.castSucc, ∑ t ∈ apptSlots M tMin p,
        z p.castSucc fPrev (some t) *
          μ.real {ω | gridTime θ M < max (gridTime θ t) (gridTime θ fPrev) + d p ω} =
      μ.real {ω | gridTime θ M < finishTime θ x d p.succ ω} := by
  simpa [finishTime_succ] using sum_z_mul_prob_eq_measureReal hθ hd_meas hd_indep hx_slot h_ae hz
    (E := fun t fPrev y ↦ gridTime θ M < max t fPrev + y)
    (fun _ _ ↦ (measurable_const.add measurable_id) measurableSet_Ioi)

/-- **Forward Feasibility**: Any horizon-feasible schedule `x` induces a feasible solution
`(scheduleToW x, scheduleToZ θ x d μ)` of Model (M1). -/
theorem isFeasibleM1_scheduleToWZ
    (hθ : 0 < θ) (hd_meas : ∀ p, Measurable (d p)) (hd_indep : iIndepFun d μ)
    (hd_grid : IsGridServiceDist θ tMin μ d)
    (hx : IsHorizonFeasibleSchedule θ M tMin μ d x) :
    IsFeasibleM1 θ M tMin μ d (scheduleToW x) (scheduleToZ θ x d μ) := by
  have ⟨hx_slot, hx_hor⟩ := (isHorizonFeasibleSchedule_def ..).mp hx
  have h_ae := ae_finishTime_mem_finishSlots hθ hd_grid hx
  rw [isFeasibleM1_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [Finset.sum_eq_single (x p)]
    · exact scheduleToW_self x p
    · exact fun _ _ hne ↦ scheduleToW_of_ne x hne
    · exact fun hnot ↦ absurd (hx_slot p) hnot
  · intro p t _
    calc
      ∑ f ∈ finishSlots M tMin p.castSucc, scheduleToZ θ x d μ p.castSucc f (some t) =
          (∑ f ∈ finishSlots M tMin p.castSucc,
            μ.real {ω | finishTime θ x d p.castSucc ω = gridTime θ f}) * scheduleToW x p t := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun f _ ↦ scheduleToZ_castSucc_some θ x d μ p f t
      _ = scheduleToW x p t := by
        rw [measureReal_sum_eq_one_of_ae_grid hθ (measurable_finishTime θ x hd_meas p.castSucc)
          (h_ae p.castSucc), one_mul]
  · intro p f _
    rw [sum_z_mul_prob_eq_finishTime_eq hθ hd_meas hd_indep (hx_slot p) (h_ae p.castSucc)
      (fun _ _ _ _ ↦ rfl) f]
    by_cases hlt : p.succ.1 < n
    · let q : Fin n := ⟨p.succ.1, hlt⟩
      have hq : p.succ = q.castSucc := Fin.ext rfl
      rw [hq, nextApptSlots_castSucc,
        Finset.sum_image (fun _ _ _ _ h ↦ Option.some_injective _ h), Finset.sum_eq_single (x q)]
      · rw [scheduleToZ_castSucc_some, scheduleToW_self, mul_one]
      · exact fun _ _ hne ↦ by rw [scheduleToZ_castSucc_some, scheduleToW_of_ne x hne, mul_zero]
      · exact fun hnot ↦ absurd (hx_slot q) hnot
    · rw [eq_last_of_not_lt hlt, nextApptSlots_last, Finset.sum_singleton, scheduleToZ_last_none]
  · intro p
    rw [sum_z_mul_prob_eq_finishTime_gt hθ hd_meas hd_indep (hx_slot p) (h_ae p.castSucc)
      (fun _ _ _ _ ↦ rfl), hx_hor p]
  · intro p t _
    by_cases hteq : t = x p
    · exact Or.inr (hteq ▸ scheduleToW_self x p)
    · exact Or.inl (scheduleToW_of_ne x hteq)
  · intro i f _ t ht
    by_cases hlt : i.1 < n
    · let q : Fin n := ⟨i.1, hlt⟩
      have hq : i = q.castSucc := Fin.ext rfl
      rw [hq, nextApptSlots_castSucc, Finset.mem_image] at ht
      rcases ht with ⟨k, _, rfl⟩
      rw [hq, scheduleToZ_castSucc_some]
      by_cases hk : k = x q
      · rw [hk, scheduleToW_self, mul_one]; exact ⟨measureReal_nonneg, measureReal_le_one _⟩
      · rw [scheduleToW_of_ne x hk, mul_zero]; exact ⟨le_refl 0, zero_le_one⟩
    · have hlast := eq_last_of_not_lt hlt
      rw [hlast, nextApptSlots_last, Finset.mem_singleton] at ht
      rw [hlast, ht, scheduleToZ_last_none]
      exact ⟨measureReal_nonneg, measureReal_le_one _⟩

end ForwardFeasibility

/-! ### Theorem 1, Statement 1: Inductive State Identification -/

section StatementOne

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {θ : ℝ} {M : ℕ} {tMin : Fin n → ℕ}
  {μ : Measure Ω} {d : Fin n → Ω → ℝ} {w : Fin n → ℕ → ℝ} {z : Fin (n + 1) → ℕ → Option ℕ → ℝ}

private lemma z_eq_zero_of_ne_extractedSchedule
    (hfeas : IsFeasibleM1 θ M tMin μ d w z) {q : Fin n} {t : ℕ}
    (ht : t ∈ apptSlots M tMin q) (hne : t ≠ extractedSchedule hfeas q)
    {f : ℕ} (hf : f ∈ finishSlots M tMin q.castSucc) :
    z q.castSucc f (some t) = 0 := by
  have ⟨_, h3, _, _, _, h7⟩ := (isFeasibleM1_def ..).mp hfeas
  have hsum0 : ∑ f' ∈ finishSlots M tMin q.castSucc, z q.castSucc f' (some t) = 0 := by
    rw [h3 q t ht, w_eq_scheduleToW_extractedSchedule hfeas q ht, scheduleToW_of_ne _ hne]
  exact (Finset.sum_eq_zero_iff_of_nonneg fun f' hf' ↦ (h7 q.castSucc f' hf' (some t)
    (by rw [nextApptSlots_castSucc]; exact Finset.mem_image_of_mem some ht)).1).mp hsum0 f hf

private lemma induction_ae_and_z_eq_scheduleToZ [NeZero n] [IsProbabilityMeasure μ]
    (hθ : 0 < θ) (hd_meas : ∀ p, Measurable (d p)) (hd_indep : iIndepFun d μ)
    (hd_grid : IsGridServiceDist θ tMin μ d) (hfeas : IsFeasibleM1 θ M tMin μ d w z)
    (i : Fin (n + 1)) :
    (∀ᵐ ω ∂μ, ∃ f ∈ finishSlots M tMin i,
        finishTime θ (extractedSchedule hfeas) d i ω = gridTime θ f) ∧
    (∀ f ∈ finishSlots M tMin i, ∀ tNext ∈ nextApptSlots M tMin i,
        z i f tNext = scheduleToZ θ (extractedSchedule hfeas) d μ i f tNext) := by
  let x := extractedSchedule hfeas
  have ⟨_, h3, h4, h5, _, _⟩ := (isFeasibleM1_def ..).mp hfeas
  induction i using Fin.induction with
  | zero =>
    refine ⟨Filter.Eventually.of_forall fun _ ↦ ⟨0, by simp, by simp⟩, ?_⟩
    intro f hf tNext htNext
    rw [finishSlots_zero, Finset.mem_singleton] at hf
    have h0_eq : (0 : Fin (n + 1)) = (0 : Fin n).castSucc := Fin.ext rfl
    rw [h0_eq, nextApptSlots_castSucc, apptSlots_zero, Finset.image_singleton,
      Finset.mem_singleton] at htNext
    subst hf; subst htNext
    have h0mem : (0 : ℕ) ∈ apptSlots M tMin 0 := by simp
    have hx0 : x 0 = 0 := extractedSchedule_zero hfeas (NeZero.pos n)
    have hz0 : z (0 : Fin n).castSucc 0 (some 0) = 1 := by
      have h30 := h3 0 0 h0mem
      rw [← h0_eq, finishSlots_zero, Finset.sum_singleton] at h30
      rw [← h0_eq, h30, w_eq_scheduleToW_extractedSchedule hfeas 0 h0mem, ← hx0, scheduleToW_self]
    have huniv : {ω : Ω | finishTime θ x d (0 : Fin n).castSucc ω = gridTime θ 0} = Set.univ := by
      ext ω; rw [← h0_eq]; simp
    rw [h0_eq, hz0, scheduleToZ_castSucc_some, huniv, Measure.real, measure_univ,
      ENNReal.toReal_one, ← hx0, scheduleToW_self, mul_one]
  | succ p ih =>
    rcases ih with ⟨ih_ae, ih_z⟩
    have ih_z' : ∀ fPrev ∈ finishSlots M tMin p.castSucc, ∀ t ∈ apptSlots M tMin p,
        z p.castSucc fPrev (some t) = scheduleToZ θ x d μ p.castSucc fPrev (some t) :=
      fun fPrev hfPrev t ht ↦ ih_z fPrev hfPrev (some t)
        (by rw [nextApptSlots_castSucc]; exact Finset.mem_image_of_mem some ht)
    have h_hor_p : μ.real {ω | gridTime θ M < finishTime θ x d p.succ ω} = 0 := by
      rw [← sum_z_mul_prob_eq_finishTime_gt hθ hd_meas hd_indep
        (extractedSchedule_mem_apptSlots hfeas p) ih_ae ih_z']
      exact h5 p
    refine ⟨ae_finishTime_succ_mem_finishSlots hθ hd_grid ih_ae h_hor_p, ?_⟩
    intro f hf tNext htNext
    have hsum_z : ∑ tN ∈ nextApptSlots M tMin p.succ, z p.succ f tN =
        μ.real {ω | finishTime θ x d p.succ ω = gridTime θ f} := by
      rw [← h4 p f hf, sum_z_mul_prob_eq_finishTime_eq hθ hd_meas hd_indep
        (extractedSchedule_mem_apptSlots hfeas p) ih_ae ih_z' f]
    by_cases hlt : p.succ.1 < n
    · let q : Fin n := ⟨p.succ.1, hlt⟩
      have hq : p.succ = q.castSucc := Fin.ext rfl
      rw [hq] at hf htNext hsum_z ⊢
      rw [nextApptSlots_castSucc, Finset.mem_image] at htNext
      rcases htNext with ⟨t', ht', rfl⟩
      by_cases hteq : t' = x q
      · rw [nextApptSlots_castSucc,
          Finset.sum_image (fun _ _ _ _ h ↦ Option.some_injective _ h),
          Finset.sum_eq_single (x q)] at hsum_z
        · rw [hteq, hsum_z, scheduleToZ_castSucc_some, scheduleToW_self, mul_one]
        · exact fun _ ht'' hne ↦ z_eq_zero_of_ne_extractedSchedule hfeas ht'' hne hf
        · exact fun hnot ↦ absurd (extractedSchedule_mem_apptSlots hfeas q) hnot
      · rw [z_eq_zero_of_ne_extractedSchedule hfeas ht' hteq hf,
          scheduleToZ_castSucc_some, scheduleToW_of_ne x hteq, mul_zero]
    · have hlast := eq_last_of_not_lt hlt
      rw [hlast] at htNext hsum_z ⊢
      rw [nextApptSlots_last, Finset.mem_singleton] at htNext
      rw [nextApptSlots_last, Finset.sum_singleton] at hsum_z
      rw [htNext, hsum_z, scheduleToZ_last_none]

/-- State-variable identification for Model (M1): for any feasible solution `(w, z)` of
Model (M1), the state variables `z` coincide on `finishSlots × nextApptSlots` with the
probability-induced state variables `scheduleToZ` of `extractedSchedule hfeas`. -/
theorem z_eq_scheduleToZ_of_isFeasibleM1 [NeZero n] [IsProbabilityMeasure μ]
    (hθ : 0 < θ) (hd_meas : ∀ p, Measurable (d p)) (hd_indep : iIndepFun d μ)
    (hd_grid : IsGridServiceDist θ tMin μ d) (hfeas : IsFeasibleM1 θ M tMin μ d w z)
    (i : Fin (n + 1)) {f : ℕ} (hf : f ∈ finishSlots M tMin i)
    {tNext : Option ℕ} (htNext : tNext ∈ nextApptSlots M tMin i) :
    z i f tNext = scheduleToZ θ (extractedSchedule hfeas) d μ i f tNext :=
  (induction_ae_and_z_eq_scheduleToZ hθ hd_meas hd_indep hd_grid hfeas i).2 f hf tNext htNext

/-- The schedule extracted from any feasible solution `(w, z)` of Model (M1) is
horizon-feasible (`IsHorizonFeasibleSchedule`). -/
theorem isHorizonFeasibleSchedule_extractedSchedule [NeZero n] [IsProbabilityMeasure μ]
    (hθ : 0 < θ) (hd_meas : ∀ p, Measurable (d p)) (hd_indep : iIndepFun d μ)
    (hd_grid : IsGridServiceDist θ tMin μ d) (hfeas : IsFeasibleM1 θ M tMin μ d w z) :
    IsHorizonFeasibleSchedule θ M tMin μ d (extractedSchedule hfeas) := by
  have ⟨_, _, _, h5, _, _⟩ := (isFeasibleM1_def ..).mp hfeas
  rw [isHorizonFeasibleSchedule_def]
  refine ⟨extractedSchedule_mem_apptSlots hfeas, fun p ↦ ?_⟩
  have hind := induction_ae_and_z_eq_scheduleToZ hθ hd_meas hd_indep hd_grid hfeas p.castSucc
  have hz' : ∀ fPrev ∈ finishSlots M tMin p.castSucc, ∀ t ∈ apptSlots M tMin p,
      z p.castSucc fPrev (some t) =
        scheduleToZ θ (extractedSchedule hfeas) d μ p.castSucc fPrev (some t) :=
    fun fPrev hfPrev t ht ↦ hind.2 fPrev hfPrev (some t)
      (by rw [nextApptSlots_castSucc]; exact Finset.mem_image_of_mem some ht)
  rw [← sum_z_mul_prob_eq_finishTime_gt hθ hd_meas hd_indep
    (extractedSchedule_mem_apptSlots hfeas p) hind.1 hz']
  exact h5 p

end StatementOne

/-! ### Theorem 1, Statement 2 and Optimization Equivalence -/

section StatementTwoAndEquivalence

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {θ L αp αd αo : ℝ} {M : ℕ}
  {tMin : Fin n → ℕ} {μ : Measure Ω} {d : Fin n → Ω → ℝ} {x : Fin n → ℕ}
  {w : Fin n → ℕ → ℝ} {z : Fin (n + 1) → ℕ → Option ℕ → ℝ}

private lemma ae_serviceTime_mem_timeGrid [IsProbabilityMeasure μ]
    (hθ : 0 < θ) (hd_grid : IsGridServiceDist θ tMin μ d)
    (hx : IsHorizonFeasibleSchedule θ M tMin μ d x) (p : Fin n) :
    ∀ᵐ ω ∂μ, ∃ k ∈ timeGrid M, d p ω = gridTime θ k := by
  have ⟨_, hx_hor⟩ := (isHorizonFeasibleSchedule_def ..).mp hx
  filter_upwards [(isGridServiceDist_def ..).mp hd_grid p,
    ae_le_of_measureReal_lt_eq_zero (hx_hor p)] with ω ⟨k, _, hdk⟩ hωle
  refine ⟨k, mem_timeGrid_iff.mpr ?_, hdk⟩
  have hmax : 0 ≤ max (gridTime θ (x p)) (finishTime θ x d p.castSucc ω) :=
    le_trans (gridTime_nonneg hθ.le (x p)) (le_max_left _ _)
  rw [finishTime_succ] at hωle
  exact (gridTime_le_iff hθ).mp (by linarith)

/-- Forward objective identity for Model (M1): for any horizon-feasible schedule `x`, the
Model (M1) objective evaluated at `scheduleToZ θ x d μ` equals the true expected total cost
`expectedTotalCost`. -/
theorem m1Objective_scheduleToZ_eq_expectedTotalCost [NeZero n] [IsProbabilityMeasure μ]
    (hθ : 0 < θ) (hL : 0 ≤ L) (hd_meas : ∀ p, Measurable (d p))
    (hd_indep : iIndepFun d μ) (hd_grid : IsGridServiceDist θ tMin μ d)
    (hx : IsHorizonFeasibleSchedule θ M tMin μ d x) :
    m1Objective θ L αp αd αo M tMin μ d (scheduleToZ θ x d μ) =
      expectedTotalCost θ L αp αd αo μ d x := by
  have ⟨hx_slot, _⟩ := (isHorizonFeasibleSchedule_def ..).mp hx
  have hx0 : ∀ h : 0 < n, x ⟨0, h⟩ = 0 := fun h ↦
    slot_zero_eq_zero_of_mem_apptSlots h (hx_slot ⟨0, h⟩)
  have h_ae := ae_finishTime_mem_finishSlots hθ hd_grid hx
  have h_wait_int : ∀ p : Fin n,
      Integrable (fun ω ↦ αp * Scheduling.seqWaitTime θ x (fun q ↦ d q ω) p) μ := fun p ↦ by
    simpa [max_sub_eq_seqWaitTime θ hx0 d p] using
      integrable_comp_of_ae_grid hθ (measurable_finishTime θ x hd_meas p.castSucc)
        (h_ae p.castSucc) (fun y ↦ αp * max 0 (y - gridTime θ (x p)))
  have h_idle_int : ∀ p : Fin n,
      Integrable (fun ω ↦ αd * Scheduling.seqIdleTime θ x (fun q ↦ d q ω) p) μ := fun p ↦ by
    simpa [max_sub_eq_seqIdleTime θ hx0 d p] using
      integrable_comp_of_ae_grid hθ (measurable_finishTime θ x hd_meas p.castSucc)
        (h_ae p.castSucc) (fun y ↦ αd * max 0 (gridTime θ (x p) - y))
  have h_ov_int : ∀ p : Fin n,
      Integrable (fun ω ↦
        αo * (max L (finishTime θ x d p.succ ω) - max L (finishTime θ x d p.castSucc ω))) μ := by
    intro p
    let g : ℝ → ℝ → ℝ := fun y dp ↦ αo * (max L (max (gridTime θ (x p)) y + dp) - max L y)
    simpa [g, finishTime_succ] using integrable_indep_of_ae_grid hθ (Y := d p) (g := g)
      (measurable_finishTime θ x hd_meas p.castSucc) (h_ae p.castSucc) fun f _ _ ↦
        integrable_comp_of_ae_grid hθ (hd_meas p) (ae_serviceTime_mem_timeGrid hθ hd_grid hx p)
          (g (gridTime θ f))
  have h_patient_eq : ∀ p : Fin n,
      ∑ f ∈ finishSlots M tMin p.castSucc, ∑ t ∈ nextApptSlots M tMin p.castSucc,
          (m1WaitCost αp θ p.castSucc f t + m1IdleCost αd θ p.castSucc f t +
            m1OvertimeCost αo θ L μ d p.castSucc f t) *
          scheduleToZ θ x d μ p.castSucc f t =
        (∫ ω, (αp * Scheduling.seqWaitTime θ x (fun q ↦ d q ω) p +
          αd * Scheduling.seqIdleTime θ x (fun q ↦ d q ω) p) ∂μ) +
        ∫ ω, αo * (max L (finishTime θ x d p.succ ω) -
          max L (finishTime θ x d p.castSucc ω)) ∂μ := by
    intro p
    let g : ℝ → ℝ → ℝ := fun y dp ↦ αo * (max L (max (gridTime θ (x p)) y + dp) - max L y)
    have hwait := integral_eq_sum_of_ae_grid hθ (measurable_finishTime θ x hd_meas p.castSucc)
      (h_ae p.castSucc) (fun y ↦ αp * max 0 (y - gridTime θ (x p)))
    have hidle := integral_eq_sum_of_ae_grid hθ (measurable_finishTime θ x hd_meas p.castSucc)
      (h_ae p.castSucc) (fun y ↦ αd * max 0 (gridTime θ (x p) - y))
    have hov := integral_indep_of_ae_grid hθ (measurable_finishTime θ x hd_meas p.castSucc)
      (hd_meas p) (indepFun_finishTime_castSucc θ x hd_meas hd_indep p) (h_ae p.castSucc) (g := g)
      (fun _ _ ↦ measurable_const.mul
        ((measurable_const.max (measurable_const.add measurable_id)).sub measurable_const))
      (fun f _ _ ↦ integrable_comp_of_ae_grid hθ (hd_meas p)
        (ae_serviceTime_mem_timeGrid hθ hd_grid hx p) (g (gridTime θ f)))
    have hcollapse :
        ∑ f ∈ finishSlots M tMin p.castSucc, ∑ t ∈ nextApptSlots M tMin p.castSucc,
            (m1WaitCost αp θ p.castSucc f t + m1IdleCost αd θ p.castSucc f t +
              m1OvertimeCost αo θ L μ d p.castSucc f t) * scheduleToZ θ x d μ p.castSucc f t =
          (∑ f ∈ finishSlots M tMin p.castSucc,
            μ.real {ω | finishTime θ x d p.castSucc ω = gridTime θ f} *
              (αp * max 0 (gridTime θ f - gridTime θ (x p)))) +
          (∑ f ∈ finishSlots M tMin p.castSucc,
            μ.real {ω | finishTime θ x d p.castSucc ω = gridTime θ f} *
              (αd * max 0 (gridTime θ (x p) - gridTime θ f))) +
          ∑ f ∈ finishSlots M tMin p.castSucc,
            μ.real {ω | finishTime θ x d p.castSucc ω = gridTime θ f} *
              ∫ ω, g (gridTime θ f) (d p ω) ∂μ := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [nextApptSlots_castSucc,
        Finset.sum_image (fun _ _ _ _ h ↦ Option.some_injective _ h), Finset.sum_eq_single (x p)]
      · rw [m1WaitCost_castSucc_some, m1IdleCost_castSucc_some, m1OvertimeCost_castSucc_some,
          scheduleToZ_castSucc_some, scheduleToW_self, mul_one, waitCostCoeff_def,
          idleCostCoeff_def, overtimeCostCoeff_def, ← integral_const_mul]
        have hovf : ∫ ω, αo * (max L (max (gridTime θ f) (gridTime θ (x p)) + d p ω) -
            max L (gridTime θ f)) ∂μ = ∫ ω, g (gridTime θ f) (d p ω) ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
            simp only [g, max_comm (gridTime θ f) (gridTime θ (x p))])
        rw [hovf]; ring
      · exact fun _ _ hne ↦ by
          rw [scheduleToZ_castSucc_some, scheduleToW_of_ne x hne, mul_zero, mul_zero]
      · exact fun hnot ↦ absurd (hx_slot p) hnot
    rw [hcollapse, ← hwait, ← hidle, ← hov, ← integral_add]
    · congr 1 <;> refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      · dsimp only; rw [max_sub_eq_seqWaitTime θ hx0 d p ω, max_sub_eq_seqIdleTime θ hx0 d p ω]
      · simp only [g, finishTime_succ]
    · simpa [max_sub_eq_seqWaitTime θ hx0 d p] using h_wait_int p
    · simpa [max_sub_eq_seqIdleTime θ hx0 d p] using h_idle_int p
  rw [m1Objective_def, Fin.sum_univ_castSucc]
  have hlast_zero :
      ∑ f ∈ finishSlots M tMin (Fin.last n), ∑ t ∈ nextApptSlots M tMin (Fin.last n),
          (m1WaitCost αp θ (Fin.last n) f t + m1IdleCost αd θ (Fin.last n) f t +
            m1OvertimeCost αo θ L μ d (Fin.last n) f t) *
          scheduleToZ θ x d μ (Fin.last n) f t = 0 := by simp
  rw [hlast_zero, add_zero, Finset.sum_congr rfl (fun p _ ↦ h_patient_eq p),
    Finset.sum_add_distrib]
  have h_wi_int : ∀ p ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω ↦ αp * Scheduling.seqWaitTime θ x (fun q ↦ d q ω) p +
        αd * Scheduling.seqIdleTime θ x (fun q ↦ d q ω) p) μ :=
    fun p _ ↦ (h_wait_int p).add (h_idle_int p)
  rw [← integral_finset_sum_fun Finset.univ h_wi_int,
    ← integral_finset_sum_fun Finset.univ (fun p _ ↦ h_ov_int p),
    ← integral_add (integrable_finset_sum_fun Finset.univ h_wi_int)
      (integrable_finset_sum_fun Finset.univ (fun p _ ↦ h_ov_int p)),
    expectedTotalCost_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; congr 1
  rw [← Finset.mul_sum, sum_overtimeIncrement_eq_seqOvertime hL hx0 d ω]

/-- Objective identity for Model (M1): for any feasible solution `(w, z)` of Model (M1),
`m1Objective` equals `expectedTotalCost` of `extractedSchedule hfeas`. -/
theorem m1Objective_eq_expectedTotalCost [NeZero n] [IsProbabilityMeasure μ]
    (hθ : 0 < θ) (hL : 0 ≤ L) (hd_meas : ∀ p, Measurable (d p))
    (hd_indep : iIndepFun d μ) (hd_grid : IsGridServiceDist θ tMin μ d)
    (hfeas : IsFeasibleM1 θ M tMin μ d w z) :
    m1Objective θ L αp αd αo M tMin μ d z =
      expectedTotalCost θ L αp αd αo μ d (extractedSchedule hfeas) := by
  have hobj_eq : m1Objective θ L αp αd αo M tMin μ d z =
      m1Objective θ L αp αd αo M tMin μ d (scheduleToZ θ (extractedSchedule hfeas) d μ) := by
    rw [m1Objective_def, m1Objective_def]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun f hf ↦
      Finset.sum_congr rfl fun t ht ↦ by
        rw [z_eq_scheduleToZ_of_isFeasibleM1 hθ hd_meas hd_indep hd_grid hfeas i hf ht]
  rw [hobj_eq]
  exact m1Objective_scheduleToZ_eq_expectedTotalCost hθ hL hd_meas hd_indep hd_grid
    (isHorizonFeasibleSchedule_extractedSchedule hθ hd_meas hd_indep hd_grid hfeas)

/-- Validity of Model (M1): for any feasible solution `(w, z)` of Model (M1), there exists a
unique schedule `x : Fin n → ℕ` that is horizon-feasible, reproduces `w` on `apptSlots` via
`scheduleToW x`, reproduces `z` on `finishSlots × nextApptSlots` via `scheduleToZ θ x d μ`,
and achieves the same expected total cost. -/
theorem model_m1_validity [NeZero n] [IsProbabilityMeasure μ]
    (hθ : 0 < θ) (hL : 0 ≤ L) (hd_meas : ∀ p, Measurable (d p))
    (hd_indep : iIndepFun d μ) (hd_grid : IsGridServiceDist θ tMin μ d)
    (hfeas : IsFeasibleM1 θ M tMin μ d w z) :
    ∃! x : Fin n → ℕ,
      IsHorizonFeasibleSchedule θ M tMin μ d x ∧
      (∀ p : Fin n, ∀ t ∈ apptSlots M tMin p, w p t = scheduleToW x p t) ∧
      (∀ i : Fin (n + 1), ∀ f ∈ finishSlots M tMin i, ∀ t ∈ nextApptSlots M tMin i,
        z i f t = scheduleToZ θ x d μ i f t) ∧
      m1Objective θ L αp αd αo M tMin μ d z = expectedTotalCost θ L αp αd αo μ d x := by
  refine ⟨extractedSchedule hfeas,
    ⟨isHorizonFeasibleSchedule_extractedSchedule hθ hd_meas hd_indep hd_grid hfeas,
      fun p _ ht ↦ w_eq_scheduleToW_extractedSchedule hfeas p ht,
      fun i _ hf _ ht ↦
        z_eq_scheduleToZ_of_isFeasibleM1 hθ hd_meas hd_indep hd_grid hfeas i hf ht,
      m1Objective_eq_expectedTotalCost hθ hL hd_meas hd_indep hd_grid hfeas⟩, ?_⟩
  rintro x' ⟨hx', hw', _, _⟩
  funext p
  have hx'_slot : x' p ∈ apptSlots M tMin p := ((isHorizonFeasibleSchedule_def ..).mp hx').1 p
  exact eq_extractedSchedule_of_w_eq_one hfeas hx'_slot
    (by rw [hw' p (x' p) hx'_slot, scheduleToW_self])

/-- The set of objective values achieved by feasible solutions of Model (M1) equals the set of
expected total costs achieved by horizon-feasible schedules. -/
theorem m1Objective_image_eq_expectedTotalCost_image [NeZero n] [IsProbabilityMeasure μ]
    (hθ : 0 < θ) (hL : 0 ≤ L) (hd_meas : ∀ p, Measurable (d p))
    (hd_indep : iIndepFun d μ) (hd_grid : IsGridServiceDist θ tMin μ d) :
    (fun q : (Fin n → ℕ → ℝ) × (Fin (n + 1) → ℕ → Option ℕ → ℝ) ↦
        m1Objective θ L αp αd αo M tMin μ d q.2) ''
        {q | IsFeasibleM1 θ M tMin μ d q.1 q.2} =
      (fun x : Fin n → ℕ ↦ expectedTotalCost θ L αp αd αo μ d x) ''
        {x | IsHorizonFeasibleSchedule θ M tMin μ d x} := by
  ext v
  constructor
  · rintro ⟨⟨w, z⟩, hfeas, rfl⟩
    exact ⟨extractedSchedule hfeas,
      isHorizonFeasibleSchedule_extractedSchedule hθ hd_meas hd_indep hd_grid hfeas,
      (m1Objective_eq_expectedTotalCost hθ hL hd_meas hd_indep hd_grid hfeas).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(scheduleToW x, scheduleToZ θ x d μ),
      isFeasibleM1_scheduleToWZ hθ hd_meas hd_indep hd_grid hx,
      m1Objective_scheduleToZ_eq_expectedTotalCost hθ hL hd_meas hd_indep hd_grid hx⟩

/-- Greatest-lower-bound equivalence between Model (M1) and the stochastic scheduling problem. -/
theorem isGLB_m1Objective_iff [NeZero n] [IsProbabilityMeasure μ]
    (hθ : 0 < θ) (hL : 0 ≤ L) (hd_meas : ∀ p, Measurable (d p))
    (hd_indep : iIndepFun d μ) (hd_grid : IsGridServiceDist θ tMin μ d) (v : ℝ) :
    IsGLB ((fun q : (Fin n → ℕ → ℝ) × (Fin (n + 1) → ℕ → Option ℕ → ℝ) ↦
        m1Objective θ L αp αd αo M tMin μ d q.2) ''
        {q | IsFeasibleM1 θ M tMin μ d q.1 q.2}) v ↔
      IsGLB ((fun x : Fin n → ℕ ↦ expectedTotalCost θ L αp αd αo μ d x) ''
        {x | IsHorizonFeasibleSchedule θ M tMin μ d x}) v := by
  rw [m1Objective_image_eq_expectedTotalCost_image hθ hL hd_meas hd_indep hd_grid]

/-- Optimal value equivalence between Model (M1) and minimizing expected total cost over
horizon-feasible schedules. -/
theorem sInf_m1Objective_eq_sInf_expectedTotalCost [NeZero n] [IsProbabilityMeasure μ]
    (hθ : 0 < θ) (hL : 0 ≤ L) (hd_meas : ∀ p, Measurable (d p))
    (hd_indep : iIndepFun d μ) (hd_grid : IsGridServiceDist θ tMin μ d) :
    sInf ((fun q : (Fin n → ℕ → ℝ) × (Fin (n + 1) → ℕ → Option ℕ → ℝ) ↦
        m1Objective θ L αp αd αo M tMin μ d q.2) ''
        {q | IsFeasibleM1 θ M tMin μ d q.1 q.2}) =
      sInf ((fun x : Fin n → ℕ ↦ expectedTotalCost θ L αp αd αo μ d x) ''
        {x | IsHorizonFeasibleSchedule θ M tMin μ d x}) :=
  congrArg sInf (m1Objective_image_eq_expectedTotalCost_image hθ hL hd_meas hd_indep hd_grid)

/-- The set of horizon-feasible schedules is finite. -/
theorem finite_isHorizonFeasibleSchedule
    (θ : ℝ) (M : ℕ) (tMin : Fin n → ℕ) (μ : Measure Ω) (d : Fin n → Ω → ℝ) :
    {x : Fin n → ℕ | IsHorizonFeasibleSchedule θ M tMin μ d x}.Finite :=
  (Set.Finite.pi fun p ↦ (apptSlots M tMin p).finite_toSet).subset fun _ hx p _ ↦
    ((isHorizonFeasibleSchedule_def ..).mp hx).1 p

/-- Whenever at least one horizon-feasible schedule exists, both the stochastic scheduling
problem and Model (M1) attain their common minimum at a matching optimal pair. -/
theorem exists_optimal_m1_solution [NeZero n] [IsProbabilityMeasure μ]
    (hθ : 0 < θ) (hL : 0 ≤ L) (hd_meas : ∀ p, Measurable (d p))
    (hd_indep : iIndepFun d μ) (hd_grid : IsGridServiceDist θ tMin μ d)
    (h_nonempty : ∃ x, IsHorizonFeasibleSchedule θ M tMin μ d x) :
    ∃ x₀ : Fin n → ℕ,
      IsHorizonFeasibleSchedule θ M tMin μ d x₀ ∧
      IsFeasibleM1 θ M tMin μ d (scheduleToW x₀) (scheduleToZ θ x₀ d μ) ∧
      (∀ x, IsHorizonFeasibleSchedule θ M tMin μ d x →
        expectedTotalCost θ L αp αd αo μ d x₀ ≤ expectedTotalCost θ L αp αd αo μ d x) ∧
      (∀ w z, IsFeasibleM1 θ M tMin μ d w z →
        m1Objective θ L αp αd αo M tMin μ d (scheduleToZ θ x₀ d μ) ≤
          m1Objective θ L αp αd αo M tMin μ d z) ∧
      m1Objective θ L αp αd αo M tMin μ d (scheduleToZ θ x₀ d μ) =
        expectedTotalCost θ L αp αd αo μ d x₀ := by
  have hfin := finite_isHorizonFeasibleSchedule θ M tMin μ d
  have hne : hfin.toFinset.Nonempty := by
    rcases h_nonempty with ⟨x, hx⟩; exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  rcases hfin.toFinset.exists_min_image (expectedTotalCost θ L αp αd αo μ d) hne with
    ⟨x₀, hx₀_mem, hmin⟩
  have hx₀ := hfin.mem_toFinset.mp hx₀_mem
  have heq₀ := m1Objective_scheduleToZ_eq_expectedTotalCost (αp := αp) (αd := αd) (αo := αo)
    hθ hL hd_meas hd_indep hd_grid hx₀
  refine ⟨x₀, hx₀, isFeasibleM1_scheduleToWZ hθ hd_meas hd_indep hd_grid hx₀,
    fun x hx ↦ hmin x (hfin.mem_toFinset.mpr hx), fun w z hfeas ↦ ?_, heq₀⟩
  rw [heq₀, m1Objective_eq_expectedTotalCost hθ hL hd_meas hd_indep hd_grid hfeas]
  exact hmin _ (hfin.mem_toFinset.mpr
    (isHorizonFeasibleSchedule_extractedSchedule hθ hd_meas hd_indep hd_grid hfeas))

end StatementTwoAndEquivalence

/-! ### Polynomial Model Size vs. Exponential Scenario Count -/

section ModelSizeAndScenarios

variable {n : ℕ}

/-- Index set of binary assignment variables `w_{p t}` in Model (M1). -/
def wVarIndex (M : ℕ) (tMin : Fin n → ℕ) : Finset (Σ _ : Fin n, ℕ) :=
  Finset.univ.sigma (apptSlots M tMin)

lemma wVarIndex_def (M : ℕ) (tMin : Fin n → ℕ) :
    wVarIndex M tMin = Finset.univ.sigma (apptSlots M tMin) := by rfl

/-- Exact number of `w` variables in Model (M1). -/
theorem card_wVarIndex (M : ℕ) (tMin : Fin n → ℕ) :
    (wVarIndex M tMin).card = ∑ p : Fin n, (apptSlots M tMin p).card := by
  rw [wVarIndex_def, Finset.card_sigma]

/-- The number of `w` variables is at most `n * (M + 1)`. -/
theorem card_wVarIndex_le (M : ℕ) (tMin : Fin n → ℕ) :
    (wVarIndex M tMin).card ≤ n * (M + 1) := by
  rw [card_wVarIndex]
  calc ∑ p : Fin n, (apptSlots M tMin p).card ≤ ∑ _p : Fin n, (M + 1) :=
        Finset.sum_le_sum fun p _ ↦ by
          simpa [card_timeGrid] using Finset.card_le_card (apptSlots_subset_timeGrid M tMin p)
    _ = n * (M + 1) := by simp

/-- Index set of state variables `z_{i f t}` in Model (M1). -/
def zVarIndex (M : ℕ) (tMin : Fin n → ℕ) : Finset (Σ _ : Fin (n + 1), ℕ × Option ℕ) :=
  Finset.univ.sigma (fun i ↦ finishSlots M tMin i ×ˢ nextApptSlots M tMin i)

lemma zVarIndex_def (M : ℕ) (tMin : Fin n → ℕ) :
    zVarIndex M tMin =
      Finset.univ.sigma (fun i ↦ finishSlots M tMin i ×ˢ nextApptSlots M tMin i) := by rfl

/-- Exact number of `z` variables in Model (M1). -/
theorem card_zVarIndex (M : ℕ) (tMin : Fin n → ℕ) :
    (zVarIndex M tMin).card =
      ∑ i : Fin (n + 1), (finishSlots M tMin i).card * (nextApptSlots M tMin i).card := by
  rw [zVarIndex_def, Finset.card_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_product _ _

/-- The number of `z` variables is at most `n * (M + 1)^2 + (M + 1)`. -/
theorem card_zVarIndex_le (M : ℕ) (tMin : Fin n → ℕ) :
    (zVarIndex M tMin).card ≤ n * (M + 1) ^ 2 + (M + 1) := by
  rw [card_zVarIndex, Fin.sum_univ_castSucc]
  refine Nat.add_le_add ?_ ?_
  · calc ∑ p : Fin n, (finishSlots M tMin p.castSucc).card *
            (nextApptSlots M tMin p.castSucc).card ≤ ∑ _p : Fin n, (M + 1) ^ 2 := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have hf : (finishSlots M tMin p.castSucc).card ≤ M + 1 := by
            simpa [card_timeGrid] using
              Finset.card_le_card (finishSlots_subset_timeGrid M tMin p.castSucc)
          have ht : (nextApptSlots M tMin p.castSucc).card ≤ M + 1 := by
            rw [nextApptSlots_castSucc,
              Finset.card_image_of_injective _ (Option.some_injective ℕ)]
            simpa [card_timeGrid] using Finset.card_le_card (apptSlots_subset_timeGrid M tMin p)
          simpa [sq] using Nat.mul_le_mul hf ht
      _ = n * (M + 1) ^ 2 := by simp
  · rw [nextApptSlots_last, Finset.card_singleton, mul_one]
    simpa [card_timeGrid] using
      Finset.card_le_card (finishSlots_subset_timeGrid M tMin (Fin.last n))

/-- Index set of Markov finish-time flow constraints in Model (M1). -/
def flowConstraintIndex (M : ℕ) (tMin : Fin n → ℕ) : Finset (Σ _ : Fin n, ℕ) :=
  Finset.univ.sigma (fun p ↦ finishSlots M tMin p.succ)

lemma flowConstraintIndex_def (M : ℕ) (tMin : Fin n → ℕ) :
    flowConstraintIndex M tMin = Finset.univ.sigma (fun p ↦ finishSlots M tMin p.succ) := by rfl

/-- Exact number of Markov finish-time flow constraints in Model (M1). -/
theorem card_flowConstraintIndex (M : ℕ) (tMin : Fin n → ℕ) :
    (flowConstraintIndex M tMin).card = ∑ p : Fin n, (finishSlots M tMin p.succ).card := by
  rw [flowConstraintIndex_def, Finset.card_sigma]

/-- Disjoint union index set of structural constraints (assignment, linking, flow, and horizon
exceedance) in Model (M1). -/
def m1ConstraintIndex (M : ℕ) (tMin : Fin n → ℕ) :
    Finset ((Fin n ⊕ (Σ _ : Fin n, ℕ)) ⊕ ((Σ _ : Fin n, ℕ) ⊕ Fin n)) :=
  (Finset.univ.disjSum (wVarIndex M tMin)).disjSum
    ((flowConstraintIndex M tMin).disjSum Finset.univ)

lemma m1ConstraintIndex_def (M : ℕ) (tMin : Fin n → ℕ) :
    m1ConstraintIndex M tMin =
      (Finset.univ.disjSum (wVarIndex M tMin)).disjSum
        ((flowConstraintIndex M tMin).disjSum Finset.univ) := by rfl

/-- Exact number of structural constraints in Model (M1). -/
theorem card_m1ConstraintIndex (M : ℕ) (tMin : Fin n → ℕ) :
    (m1ConstraintIndex M tMin).card =
      n + ∑ p : Fin n, (apptSlots M tMin p).card +
        ∑ p : Fin n, (finishSlots M tMin p.succ).card + n := by
  rw [m1ConstraintIndex_def, Finset.card_disjSum, Finset.card_disjSum, Finset.card_disjSum,
    card_wVarIndex, card_flowConstraintIndex, Finset.card_univ, Fintype.card_fin]
  omega

/-- The number of structural constraints in Model (M1) is at most
`2 * n * (M + 1) + 2 * n`. -/
theorem card_m1ConstraintIndex_le (M : ℕ) (tMin : Fin n → ℕ) :
    (m1ConstraintIndex M tMin).card ≤ 2 * n * (M + 1) + 2 * n := by
  rw [card_m1ConstraintIndex]
  have hw : ∑ p : Fin n, (apptSlots M tMin p).card ≤ n * (M + 1) := by
    rw [← card_wVarIndex]; exact card_wVarIndex_le M tMin
  have hflow : ∑ p : Fin n, (finishSlots M tMin p.succ).card ≤ n * (M + 1) := by
    calc ∑ p : Fin n, (finishSlots M tMin p.succ).card ≤ ∑ _p : Fin n, (M + 1) :=
          Finset.sum_le_sum fun p _ ↦ by
            simpa [card_timeGrid] using
              Finset.card_le_card (finishSlots_subset_timeGrid M tMin p.succ)
      _ = n * (M + 1) := by simp
  calc n + ∑ p : Fin n, (apptSlots M tMin p).card +
          ∑ p : Fin n, (finishSlots M tMin p.succ).card + n ≤
        n + n * (M + 1) + n * (M + 1) + n := by omega
    _ = 2 * n * (M + 1) + 2 * n := by ring

/-- The joint Cartesian scenario set of per-patient service-time supports `S` has cardinality
equal to the product `∏ p, (S p).card`. -/
theorem card_jointScenarios_eq (S : Fin n → Finset ℝ) :
    (Fintype.piFinset S).card = ∏ p : Fin n, (S p).card :=
  Fintype.card_piFinset S

/-- If every patient `p : Fin n` has at least `s` distinct service-time support values, then
the joint scenario set contains at least `s ^ n` scenarios (exponential in `n` for `s ≥ 2`). -/
theorem le_card_jointScenarios {s : ℕ} {S : Fin n → Finset ℝ}
    (hs : ∀ p : Fin n, s ≤ (S p).card) :
    s ^ n ≤ (Fintype.piFinset S).card := by
  rw [card_jointScenarios_eq]
  calc s ^ n = ∏ _p : Fin n, s := by simp
    _ ≤ ∏ p : Fin n, (S p).card := Finset.prod_le_prod fun p _ ↦ hs p

/-- Under mutually independent service durations `d`, every joint scenario
`v ∈ Fintype.piFinset S` built from strictly positive-probability per-patient support values
occurs with strictly positive probability. -/
theorem measureReal_jointScenario_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : Fin n → Ω → ℝ} (hd_indep : iIndepFun d μ)
    {S : Fin n → Finset ℝ} (hpos : ∀ p : Fin n, ∀ v ∈ S p, 0 < μ.real {ω | d p ω = v})
    {v : Fin n → ℝ} (hv : v ∈ Fintype.piFinset S) :
    0 < μ.real {ω | ∀ p : Fin n, d p ω = v p} := by
  have hset : {ω | ∀ p : Fin n, d p ω = v p} =
      ⋂ p ∈ (Finset.univ : Finset (Fin n)), d p ⁻¹' {v p} := by ext ω; simp
  have hmeas_inter := hd_indep.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun p ↦ {v p}) (fun p _ ↦ measurableSet_singleton (v p))
  have hreal : μ.real {ω | ∀ p : Fin n, d p ω = v p} = ∏ p : Fin n, μ.real {ω | d p ω = v p} := by
    rw [hset, Measure.real, hmeas_inter, ENNReal.toReal_prod]; rfl
  rw [hreal]
  exact Finset.prod_pos fun p _ ↦ hpos p (v p) (Fintype.mem_piFinset.mp hv p)

end ModelSizeAndScenarios

end Papers.arxiv_2609_27016
