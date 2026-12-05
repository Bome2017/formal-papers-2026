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

public import Papers.arxiv_2609_16566.CompletionTime
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Step-by-Step Trial/Catastrophe Realization and Law Equivalence

This module constructs the canonical infinite-product probability space of independent step-by-step
attempts `(T_{0,r}, τ_r)_{r ≥ 0}` interrupted by shifted-geometric catastrophes and proves under
standard Lean axioms that its first-success completion time has exact law `memorylessCompletionLaw`
(`arXiv:2609.16566`, §2.1 Definition 2.1).

## Main declarations

* `Papers.arxiv_2609_16566.stepTrialMeasure` — infinite product law of attempts and catastrophes.
* `Papers.arxiv_2609_16566.firstSuccessAttempt`, `stepCompletionTime` — first successful attempt
  index and total step-by-step completion time.
* `Papers.arxiv_2609_16566.hasLaw_stepCompletionTime` — exact distributional equivalence with
  `memorylessCompletionLaw`.

## Source correspondence

* `arXiv:2609.16566`, §2.1 Definition 2.1, `\label{eq:decomp}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Step-by-Step Trial/Catastrophe Realization and Law Equivalence -/

/-- Canonical product measure on `ℕ → ℕ × ℕ` for independent step-by-step attempts
`(T_{0,r}, τ_r)_{r ≥ 0}` with `T_{0,r} ~ π` and `τ_r ~ geom1Law q`. -/
def stepTrialMeasure (π : Measure ℕ) (q : ℝ) : Measure (ℕ → ℕ × ℕ) :=
  Measure.infinitePi fun _ : ℕ ↦ π.prod (geom1Law q)

/-- Unapplied defining equation for `stepTrialMeasure`. -/
theorem stepTrialMeasure_def :
    stepTrialMeasure = fun (π : Measure ℕ) (q : ℝ) ↦
      Measure.infinitePi fun _ : ℕ ↦ π.prod (geom1Law q) := by
  rfl

/-- Index `sInf {r | T_{0,r} < τ_r}` of the first successful attempt in the step-by-step
realization. -/
def firstSuccessAttempt (ω : ℕ → ℕ × ℕ) : ℕ :=
  sInf {r : ℕ | (ω r).1 < (ω r).2}

/-- Unapplied defining equation for `firstSuccessAttempt`. -/
theorem firstSuccessAttempt_def :
    firstSuccessAttempt = fun ω : ℕ → ℕ × ℕ ↦ sInf {r : ℕ | (ω r).1 < (ω r).2} := by
  rfl

@[simp]
theorem firstSuccessAttempt_apply (ω : ℕ → ℕ × ℕ) :
    firstSuccessAttempt ω = sInf {r : ℕ | (ω r).1 < (ω r).2} := by
  rfl

/-- Step-by-step completion time
`∑ r < firstSuccessAttempt ω, τ_r + T_{0, firstSuccessAttempt ω}`. -/
def stepCompletionTime (ω : ℕ → ℕ × ℕ) : ℕ :=
  (∑ r ∈ Finset.range (firstSuccessAttempt ω), (ω r).2) + (ω (firstSuccessAttempt ω)).1

/-- Unapplied defining equation for `stepCompletionTime`. -/
theorem stepCompletionTime_def :
    stepCompletionTime = fun ω : ℕ → ℕ × ℕ ↦
      (∑ r ∈ Finset.range (firstSuccessAttempt ω), (ω r).2) +
        (ω (firstSuccessAttempt ω)).1 := by
  rfl

@[simp]
theorem stepCompletionTime_apply (ω : ℕ → ℕ × ℕ) :
    stepCompletionTime ω =
      (∑ r ∈ Finset.range (firstSuccessAttempt ω), (ω r).2) +
        (ω (firstSuccessAttempt ω)).1 := by
  rfl

private def succAttemptEvent (n : ℕ) : Set (ℕ → ℕ × ℕ) :=
  (⋂ r ∈ Finset.range n, {ω : ℕ → ℕ × ℕ | (ω r).2 ≤ (ω r).1}) ∩
    {ω : ℕ → ℕ × ℕ | (ω n).1 < (ω n).2}

private lemma measurableSet_succAttemptEvent (n : ℕ) :
    MeasurableSet (succAttemptEvent n) := by
  refine (MeasurableSet.biInter (Finset.range n).countable_toSet fun r _ ↦ ?_).inter ?_
  · exact measurableSet_le (measurable_snd.comp (measurable_pi_apply r))
      (measurable_fst.comp (measurable_pi_apply r))
  · exact measurableSet_lt (measurable_fst.comp (measurable_pi_apply n))
      (measurable_snd.comp (measurable_pi_apply n))

private lemma firstSuccessAttempt_eq_of_mem {ω : ℕ → ℕ × ℕ} {n : ℕ}
    (hω : ω ∈ succAttemptEvent n) : firstSuccessAttempt ω = n := by
  rw [firstSuccessAttempt_apply]
  refine le_antisymm (Nat.sInf_le hω.2) (le_csInf ⟨n, hω.2⟩ fun m hm ↦ ?_)
  by_contra hlt
  have hle : (ω m).2 ≤ (ω m).1 :=
    (Set.mem_iInter₂.mp hω.1 m (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)))
  exact not_lt_of_ge hle hm

private lemma mem_succAttemptEvent_of_exists {ω : ℕ → ℕ × ℕ}
    (hex : ∃ r : ℕ, (ω r).1 < (ω r).2) : ω ∈ succAttemptEvent (firstSuccessAttempt ω) := by
  have hmem : (ω (firstSuccessAttempt ω)).1 < (ω (firstSuccessAttempt ω)).2 :=
    Nat.sInf_mem (s := {r : ℕ | (ω r).1 < (ω r).2}) hex
  refine ⟨Set.mem_iInter₂.mpr fun r hr ↦ ?_, hmem⟩
  by_contra hnot
  change ¬ (ω r).2 ≤ (ω r).1 at hnot
  have hmem_r : r ∈ {m : ℕ | (ω m).1 < (ω m).2} := lt_of_not_ge hnot
  exact (Finset.mem_range.mp hr).not_ge (Nat.sInf_le hmem_r)

/-- Measurability of `stepCompletionTime` on `(ℕ → ℕ × ℕ)`. -/
theorem measurable_stepCompletionTime : Measurable stepCompletionTime := by
  have hmeas_sInf : Measurable firstSuccessAttempt := by
    refine measurable_to_countable' fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn
      have h0 : firstSuccessAttempt ⁻¹' {0} =
          succAttemptEvent 0 ∪ (⋂ r : ℕ, {ω : ℕ → ℕ × ℕ | (ω r).2 ≤ (ω r).1}) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iInter,
          Set.mem_ofPred_eq]
        constructor
        · intro h
          by_cases hex : ∃ r : ℕ, (ω r).1 < (ω r).2
          · left; rw [← h]; exact mem_succAttemptEvent_of_exists hex
          · right; push Not at hex; exact hex
        · rintro (h | hall)
          · exact firstSuccessAttempt_eq_of_mem h
          · have hempty : {r : ℕ | (ω r).1 < (ω r).2} = ∅ :=
              Set.eq_empty_iff_forall_notMem.mpr fun r hr ↦ not_lt_of_ge (hall r) hr
            simp [firstSuccessAttempt_apply, hempty]
      rw [h0]
      exact (measurableSet_succAttemptEvent 0).union (MeasurableSet.iInter fun r ↦
        measurableSet_le (measurable_snd.comp (measurable_pi_apply r))
          (measurable_fst.comp (measurable_pi_apply r)))
    · have hn_eq : firstSuccessAttempt ⁻¹' {n} = succAttemptEvent n := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        refine ⟨fun h ↦ ?_, firstSuccessAttempt_eq_of_mem⟩
        have hex : ∃ r : ℕ, (ω r).1 < (ω r).2 := by
          by_contra hno
          push Not at hno
          have hempty : {r : ℕ | (ω r).1 < (ω r).2} = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun r hr ↦ not_lt_of_ge (hno r) hr
          simp [firstSuccessAttempt_apply, hempty] at h
          exact hn h.symm
        rw [← h]
        exact mem_succAttemptEvent_of_exists hex
      rw [hn_eq]
      exact measurableSet_succAttemptEvent n
  refine measurable_to_countable' fun k ↦ ?_
  have hpre : stepCompletionTime ⁻¹' {k} =
      ⋃ n : ℕ, (firstSuccessAttempt ⁻¹' {n}) ∩
        ((fun ω : ℕ → ℕ × ℕ ↦ (∑ r ∈ Finset.range n, (ω r).2) + (ω n).1) ⁻¹' {k}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      stepCompletionTime_apply]
    exact ⟨fun h ↦ ⟨firstSuccessAttempt ω, rfl, h⟩, fun ⟨n, hn, hk⟩ ↦ by subst hn; exact hk⟩
  rw [hpre]
  refine MeasurableSet.iUnion fun n ↦
    (hmeas_sInf (measurableSet_singleton n)).inter ((measurableSet_singleton k).preimage ?_)
  exact (Finset.measurable_sum (Finset.range n) fun r _ ↦
    measurable_snd.comp (measurable_pi_apply r)).add
      (measurable_fst.comp (measurable_pi_apply n))

/-- Under `stepTrialMeasure π q`, a successful attempt occurs almost surely, and the total
step-by-step completion time has exact law `memorylessCompletionLaw π q`. -/
theorem hasLaw_stepCompletionTime {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    HasLaw stepCompletionTime (memorylessCompletionLaw π q) (stepTrialMeasure π q) := by
  let _ : IsProbabilityMeasure (geom1Law q) := isProbabilityMeasure_geom1Law q
  let μ0 := π.prod (geom1Law q)
  let P := stepTrialMeasure π q
  let _ : IsProbabilityMeasure μ0 := inferInstance
  let _ : IsProbabilityMeasure P := by dsimp [P]; rw [stepTrialMeasure]; infer_instance
  let _ : IsProbabilityMeasure (memorylessCompletionLaw π q) :=
    isProbabilityMeasure_memorylessCompletionLaw hπ0 hq
  let _ : IsProbabilityMeasure (failedAttemptLaw π q) :=
    isProbabilityMeasure_failedAttemptLaw hπ0 hq
  let _ : IsProbabilityMeasure (succAttemptLaw π q) := isProbabilityMeasure_succAttemptLaw hπ0 hq
  have hp_mem : memSuccessProb π q ∈ Set.Ioo (0 : ℝ) 1 := memSuccessProb_mem_Ioo hπ0 hq
  refine ⟨measurable_stepCompletionTime.aemeasurable, ?_⟩
  refine measure_eq_of_pgf_eqOn fun t ht ↦ ?_
  rw [pgf_map measurable_stepCompletionTime.aemeasurable, pgf_def]
  have ht_abs : |t| < 1 := abs_lt.mpr ht
  have hfail_zero : P (⋂ r : ℕ, {ω : ℕ → ℕ × ℕ | (ω r).2 ≤ (ω r).1}) = 0 := by
    have hle_N : ∀ n : ℕ, P (⋂ r : ℕ, {ω : ℕ → ℕ × ℕ | (ω r).2 ≤ (ω r).1}) ≤
        ENNReal.ofReal ((1 - memSuccessProb π q) ^ n) := by
      intro n
      have hsub : (⋂ r : ℕ, {ω : ℕ → ℕ × ℕ | (ω r).2 ≤ (ω r).1}) ⊆
          ⋂ r ∈ Finset.range n, (fun ω : ℕ → ℕ × ℕ ↦ ω r) ⁻¹' {x : ℕ × ℕ | x.2 ≤ x.1} :=
        fun ω hω ↦ Set.mem_iInter₂.mpr fun r _ ↦ Set.mem_iInter.mp hω r
      refine (measure_mono hsub).trans ?_
      have hi := iIndepFun_iff_measure_inter_preimage_eq_mul.mp
        (TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ μ0) (Finset.range n)
        (sets := fun _ ↦ {x : ℕ × ℕ | x.2 ≤ x.1}) fun _ _ ↦ .of_discrete
      change (Measure.infinitePi fun _ : ℕ ↦ μ0) _ ≤ _
      rw [hi]
      have hsingle : ∀ r : ℕ,
          (Measure.infinitePi fun _ : ℕ ↦ μ0)
            ((fun ω : ℕ → ℕ × ℕ ↦ ω r) ⁻¹' {x : ℕ × ℕ | x.2 ≤ x.1}) =
            ENNReal.ofReal (1 - memSuccessProb π q) := fun r ↦ by
        rw [← Measure.map_apply (measurable_pi_apply r) .of_discrete,
          Measure.infinitePi_map_eval, prod_geom1Law_le hq]
      simp_rw [hsingle, Finset.prod_const, Finset.card_range,
        ← ENNReal.ofReal_pow (sub_nonneg.mpr hp_mem.2.le)]
      exact le_rfl
    exact nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds
      ((ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
        (sub_nonneg.mpr hp_mem.2.le) (by linarith [hp_mem.1]))).trans (by simp))
      (Filter.Eventually.of_forall hle_N))
  have hae_union : (⋃ n : ℕ, succAttemptEvent n) =ᵐ[P] Set.univ := by
    have hcompl : (⋃ n : ℕ, succAttemptEvent n)ᶜ =
        ⋂ r : ℕ, {ω : ℕ → ℕ × ℕ | (ω r).2 ≤ (ω r).1} := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro hno r
        by_contra hlt
        exact hno ⟨firstSuccessAttempt ω, mem_succAttemptEvent_of_exists ⟨r, lt_of_not_ge hlt⟩⟩
      · intro hall ⟨n, hn⟩
        exact not_lt_of_ge (hall n) hn.2
    rw [MeasureTheory.ae_eq_set]
    refine ⟨by simp, ?_⟩
    rw [Set.sdiff_eq, Set.univ_inter, hcompl, hfail_zero]
  have hdisj : Pairwise fun i j ↦ Disjoint (succAttemptEvent i) (succAttemptEvent j) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun ω hi hj ↦
      hij ((firstSuccessAttempt_eq_of_mem hi).symm.trans (firstSuccessAttempt_eq_of_mem hj))
  have hint_step : Integrable (fun ω : ℕ → ℕ × ℕ ↦ t ^ stepCompletionTime ω) P :=
    integrable_pow_of_abs_le_one measurable_stepCompletionTime.aemeasurable ht_abs.le
  have hhasSum := hasSum_integral_iUnion measurableSet_succAttemptEvent hdisj hint_step.integrableOn
  have hint_univ : (∫ ω in ⋃ n : ℕ, succAttemptEvent n, t ^ stepCompletionTime ω ∂P) =
      ∫ ω, t ^ stepCompletionTime ω ∂P := by
    rw [setIntegral_congr_set hae_union, Measure.restrict_univ]
  rw [hint_univ] at hhasSum
  have hterm : ∀ n : ℕ, (∫ ω in succAttemptEvent n, t ^ stepCompletionTime ω ∂P) =
      ((1 - memSuccessProb π q) * pgf id (failedAttemptLaw π q) t) ^ n *
        (memSuccessProb π q * pgf id (succAttemptLaw π q) t) := by
    intro n
    let S := Finset.range (n + 1)
    let φ : S → (ℕ × ℕ) → ℝ := fun i x ↦
      if (i : ℕ) < n then Set.indicator {y : ℕ × ℕ | y.2 ≤ y.1} (fun y ↦ t ^ y.2) x
      else Set.indicator {y : ℕ × ℕ | y.1 < y.2} (fun y ↦ t ^ y.1) x
    have hpt : Set.indicator (succAttemptEvent n) (fun ω ↦ t ^ stepCompletionTime ω) =
        fun ω : ℕ → ℕ × ℕ ↦ ∏ i : S, φ i (S.restrict ω i) := by
      ext ω
      by_cases hω : ω ∈ succAttemptEvent n
      · rw [Set.indicator_of_mem hω, stepCompletionTime_apply, firstSuccessAttempt_eq_of_mem hω,
          pow_add, ← Finset.prod_pow_eq_pow_sum]
        have hsplit : (∏ i : S, φ i (S.restrict ω i)) =
            ∏ r ∈ Finset.range (n + 1),
              (if r < n then Set.indicator {y : ℕ × ℕ | y.2 ≤ y.1} (fun y ↦ t ^ y.2) (ω r)
              else Set.indicator {y : ℕ × ℕ | y.1 < y.2} (fun y ↦ t ^ y.1) (ω r)) := by
          exact Finset.prod_coe_sort S fun r ↦
            if r < n then Set.indicator {y : ℕ × ℕ | y.2 ≤ y.1} (fun y ↦ t ^ y.2) (ω r)
            else Set.indicator {y : ℕ × ℕ | y.1 < y.2} (fun y ↦ t ^ y.1) (ω r)
        rw [hsplit, Finset.prod_range_succ]
        have hlt_prod : (∏ x ∈ Finset.range n,
            (if x < n then Set.indicator {y : ℕ × ℕ | y.2 ≤ y.1} (fun y ↦ t ^ y.2) (ω x)
            else Set.indicator {y : ℕ × ℕ | y.1 < y.2} (fun y ↦ t ^ y.1) (ω x))) =
            ∏ x ∈ Finset.range n, t ^ (ω x).2 := by
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          have hrn : r < n := Finset.mem_range.mp hr
          have hmem_r : ω r ∈ {y : ℕ × ℕ | y.2 ≤ y.1} := Set.mem_iInter₂.mp hω.1 r hr
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hrn h, Set.indicator_of_mem hmem_r]
        have hmem_n : ω n ∈ {y : ℕ × ℕ | y.1 < y.2} := hω.2
        rw [hlt_prod, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl n),
          Set.indicator_of_mem hmem_n]
      · rw [Set.indicator_of_notMem hω]
        symm
        rw [Finset.prod_eq_zero_iff]
        by_cases hsucc : (ω n).1 < (ω n).2
        · have hnot_all : ¬ ∀ r ∈ Finset.range n, (ω r).2 ≤ (ω r).1 := fun hall ↦
            hω ⟨Set.mem_iInter₂.mpr hall, hsucc⟩
          push Not at hnot_all
          obtain ⟨r, hr, hlt_r⟩ := hnot_all
          have hrS : r ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hr))
          refine ⟨⟨r, hrS⟩, Finset.mem_univ _, ?_⟩
          dsimp [φ, Finset.restrict_def]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hr) h,
            Set.indicator_of_notMem (not_le_of_gt hlt_r)]
        · refine ⟨⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n)⟩, Finset.mem_univ _, ?_⟩
          dsimp [φ, Finset.restrict_def]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl n), Set.indicator_of_notMem hsucc]
    rw [← integral_indicator (measurableSet_succAttemptEvent n), hpt]
    have hmap : P.map (S.restrict : (ℕ → ℕ × ℕ) → S → ℕ × ℕ) = Measure.pi fun _ : S ↦ μ0 :=
      Measure.infinitePi_map_restrict (μ := fun _ : ℕ ↦ μ0)
    have hmeas_res : Measurable (S.restrict : (ℕ → ℕ × ℕ) → S → ℕ × ℕ) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.1
    have hφ_int : ∀ i : S, Integrable (φ i) μ0 := by
      intro i
      refine ⟨.of_discrete, HasFiniteIntegral.of_bounded (C := 1) (Filter.Eventually.of_forall
        fun x ↦ ?_)⟩
      dsimp only [φ]
      split_ifs <;> simp only [Set.indicator_apply] <;> split_ifs
      · rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg t) ht_abs.le
      · simp
      · rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg t) ht_abs.le
      · simp
    have hasm : AEStronglyMeasurable (fun z : S → ℕ × ℕ ↦ ∏ i : S, φ i (z i))
        (P.map (S.restrict : (ℕ → ℕ × ℕ) → S → ℕ × ℕ)) := by
      rw [hmap]
      exact (Integrable.fintype_prod (f := φ) hφ_int).aestronglyMeasurable
    have hint_prod : (∫ ω : ℕ → ℕ × ℕ, (∏ i : S, φ i (S.restrict ω i)) ∂P) =
        ∏ i : S, ∫ x : ℕ × ℕ, φ i x ∂μ0 := by
      calc
        (∫ ω : ℕ → ℕ × ℕ, (∏ i : S, φ i (S.restrict ω i)) ∂P)
            = ∫ z : S → ℕ × ℕ, ∏ i : S, φ i (z i) ∂(Measure.pi fun _ : S ↦ μ0) := by
              rw [← hmap, integral_map hmeas_res.aemeasurable hasm]
        _ = ∏ i : S, ∫ x : ℕ × ℕ, φ i x ∂μ0 := integral_fintype_prod_eq_prod φ
    rw [hint_prod]
    have hfail_int : (∫ x : ℕ × ℕ, Set.indicator {y | y.2 ≤ y.1} (fun y ↦ t ^ y.2) x ∂μ0) =
        (1 - memSuccessProb π q) * pgf id (failedAttemptLaw π q) t := by
      rw [integral_indicator .of_discrete]
      have hμ_le : μ0 {y | y.2 ≤ y.1} = ENNReal.ofReal (1 - memSuccessProb π q) :=
        prod_geom1Law_le hq
      have htoReal : ((μ0 {y | y.2 ≤ y.1})⁻¹).toReal = (1 - memSuccessProb π q)⁻¹ := by
        rw [hμ_le, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hp_mem.2),
          ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_pos.mpr hp_mem.2).le)]
      have hpgf_A : pgf id (failedAttemptLaw π q) t =
          ∫ y : ℕ × ℕ, t ^ y.2 ∂(ProbabilityTheory.cond μ0 {y | y.2 ≤ y.1}) := by
        rw [← failedAttemptLaw_eq_cond_map hπ0 hq, pgf_map measurable_snd.aemeasurable, pgf_def]
      rw [ProbabilityTheory.cond, integral_smul_measure, htoReal, smul_eq_mul] at hpgf_A
      rw [hpgf_A, mul_inv_cancel_left₀ (sub_pos.mpr hp_mem.2).ne']
    have hsucc_int : (∫ x : ℕ × ℕ, Set.indicator {y | y.1 < y.2} (fun y ↦ t ^ y.1) x ∂μ0) =
        memSuccessProb π q * pgf id (succAttemptLaw π q) t := by
      rw [integral_indicator .of_discrete]
      have hμ_lt : μ0 {y | y.1 < y.2} = ENNReal.ofReal (memSuccessProb π q) :=
        prod_geom1Law_lt hq
      have htoReal : ((μ0 {y | y.1 < y.2})⁻¹).toReal = (memSuccessProb π q)⁻¹ := by
        rw [hμ_lt, ← ENNReal.ofReal_inv_of_pos hp_mem.1,
          ENNReal.toReal_ofReal (inv_nonneg.mpr hp_mem.1.le)]
      have hpgf_B : pgf id (succAttemptLaw π q) t =
          ∫ y : ℕ × ℕ, t ^ y.1 ∂(ProbabilityTheory.cond μ0 {y | y.1 < y.2}) := by
        rw [← succAttemptLaw_eq_cond_map hπ0 hq, pgf_map measurable_fst.aemeasurable, pgf_def]
      rw [ProbabilityTheory.cond, integral_smul_measure, htoReal, smul_eq_mul] at hpgf_B
      rw [hpgf_B, mul_inv_cancel_left₀ hp_mem.1.ne']
    have hprod_eval : (∏ i : S, ∫ x : ℕ × ℕ, φ i x ∂μ0) =
        ∏ r ∈ Finset.range (n + 1),
          (if r < n then (1 - memSuccessProb π q) * pgf id (failedAttemptLaw π q) t
          else memSuccessProb π q * pgf id (succAttemptLaw π q) t) := by
      rw [← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp [φ]
      by_cases hi : (i : ℕ) < n
      · have heq_fn : (fun x : ℕ × ℕ ↦ if (i : ℕ) < n then
            Set.indicator {y : ℕ × ℕ | y.2 ≤ y.1} (fun y ↦ t ^ y.2) x
            else Set.indicator {y : ℕ × ℕ | y.1 < y.2} (fun y ↦ t ^ y.1) x) =
            Set.indicator {y : ℕ × ℕ | y.2 ≤ y.1} (fun y ↦ t ^ y.2) := by
          ext x; exact ite_eq_left_iff.mpr fun h ↦ absurd hi h
        rw [heq_fn, ite_eq_left_iff.mpr fun h ↦ absurd hi h, hfail_int]
      · have heq_fn : (fun x : ℕ × ℕ ↦ if (i : ℕ) < n then
            Set.indicator {y : ℕ × ℕ | y.2 ≤ y.1} (fun y ↦ t ^ y.2) x
            else Set.indicator {y : ℕ × ℕ | y.1 < y.2} (fun y ↦ t ^ y.1) x) =
            Set.indicator {y : ℕ × ℕ | y.1 < y.2} (fun y ↦ t ^ y.1) := by
          ext x; exact ite_eq_right_iff.mpr fun h ↦ absurd h hi
        rw [heq_fn, ite_eq_right_iff.mpr fun h ↦ absurd h hi, hsucc_int]
    rw [hprod_eval, Finset.prod_range_succ, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl n)]
    congr 1
    calc
      (∏ r ∈ Finset.range n,
          if r < n then (1 - memSuccessProb π q) * pgf id (failedAttemptLaw π q) t
          else memSuccessProb π q * pgf id (succAttemptLaw π q) t)
          = ∏ _r ∈ Finset.range n,
              ((1 - memSuccessProb π q) * pgf id (failedAttemptLaw π q) t) :=
            Finset.prod_congr rfl fun r hr ↦
              ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hr) h
      _ = ((1 - memSuccessProb π q) * pgf id (failedAttemptLaw π q) t) ^ n := by simp
  have hGA_abs : |pgf id (failedAttemptLaw π q) t| ≤ 1 := by
    rw [pgf_def]
    refine (Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm _).trans ?_)
    refine (integral_mono
      (integrable_pow_of_abs_le_one measurable_id.aemeasurable ht_abs.le).norm
      (integrable_const (1 : ℝ)) fun m ↦ ?_).trans_eq (by simp)
    simp only [id_eq, norm_pow, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg t) ht_abs.le
  have hr_abs : |(1 - memSuccessProb π q) * pgf id (failedAttemptLaw π q) t| < 1 := by
    rw [abs_mul, abs_of_pos (sub_pos.mpr hp_mem.2)]
    nlinarith [hp_mem.1, hp_mem.2, abs_nonneg (pgf id (failedAttemptLaw π q) t)]
  have hgeom_sum := (hasSum_geometric_of_abs_lt_one hr_abs).mul_right
    (memSuccessProb π q * pgf id (succAttemptLaw π q) t)
  have hsum_step := hhasSum.congr_fun fun n ↦ (hterm n).symm
  rw [hsum_step.unique hgeom_sum, pgf_memorylessCompletionLaw hπ0 hq ⟨ht.1.le, ht.2.le⟩]
  have hs : 0 < 1 - q := sub_pos.mpr hq.2
  have ht_s : |t * (1 - q)| < 1 := by rw [abs_mul, abs_of_pos hs]; nlinarith [hq.1, ht_abs]
  have h1u : 1 - t * (1 - q) ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [abs_lt.mp ht_s]
  have hp1 : 1 - memSuccessProb π q ≠ 0 := (sub_pos.mpr hp_mem.2).ne'
  have hp0 : memSuccessProb π q ≠ 0 := hp_mem.1.ne'
  have hden_geom : 1 - (1 - memSuccessProb π q) * pgf id (failedAttemptLaw π q) t ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ by linarith [abs_lt.mp hr_abs]
  have hden_id : (1 - (1 - memSuccessProb π q) * pgf id (failedAttemptLaw π q) t) *
      (1 - t * (1 - q)) = 1 - t + q * t * pgf id π (t * (1 - q)) := by
    rw [pgf_failedAttemptLaw hπ0 hq ht_s]
    field_simp [hp1, h1u]
    ring
  rw [pgf_succAttemptLaw hπ0 hq ht_s.le]
  have hsimp : (1 - (1 - memSuccessProb π q) * pgf id (failedAttemptLaw π q) t)⁻¹ *
      (memSuccessProb π q * (pgf id π (t * (1 - q)) / memSuccessProb π q)) =
      pgf id π (t * (1 - q)) * (1 - t * (1 - q)) /
        ((1 - (1 - memSuccessProb π q) * pgf id (failedAttemptLaw π q) t) *
          (1 - t * (1 - q))) := by
    field_simp [hp0, hden_geom, h1u]
  rw [hsimp, hden_id]


end Papers.arxiv_2609_16566
