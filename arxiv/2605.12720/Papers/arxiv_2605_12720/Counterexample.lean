module

/- Source paper attribution (adapted work):
   Authors: Ashwin Ram and Aaditya Ramdas.
   Title: "Optimal sequential tests yield log-optimal e-processes", arXiv:2605.12720 (v1),
   https://arxiv.org/abs/2605.12720v1. Copyright (c) 2026 Ashwin Ram and Aaditya Ramdas.
   Source paper license: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties per
   Section 5 (Disclaimer of Warranties and Limitation of Liability).
   Adaptation: This Lean 4 module is an AI-generated formalization adapted from the source
   preprint; no endorsement by the original authors is implied. -/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2605_12720.Aggregation
public import Papers.arxiv_2605_12720.Optimality

import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Tail-Uniform Optimality in Probability and the Expectation-Optimality Counterexample

This module formalizes Appendix B and Appendix A of Ram and Ramdas (2026):

- **Tail-uniform optimality in probability**:
  `HasTailUniformRateInProb Q b I τ` requires that for every `ε ∈ (0, 1)` and `δ ∈ (0, 1)` there
  exists `K ≥ 1` such that `Q {∀ k ≥ K, ((1 - ε) / I) b_k ≤ τ_k ≤ ((1 + ε) / I) b_k} ≥ 1 - δ`.
- **Equivalence with pathwise almost-sure optimality**:
  `hasTailUniformRateInProb_iff_hasAlmostSureRate` proves that `HasTailUniformRateInProb Q b I τ`
  is equivalent to `HasAlmostSureRate Q b I τ`.
- **In-probability WAIT aggregation theorem**:
  `waitProcess_hasLogGrowthInProb_of_tailUniform` deduces `log M_t / t → ρ I` in `Q`-probability
  under tail-uniform optimality in probability.
- **Counterexample to expectation-only optimality**:
  On `WeakOptOmega := Bool × (ℕ → Bool)` with constant filtration `⊤`, `Y ∈ {1/2, 3/2}` equally
  likely under `Q`, and `τ_k = ⌈Y b_k / I⌉` when `B_k = 1` (else `∞`), the test family is
  `P`-valid and expectation-optimal (`𝔼_Q[τ_k] / b_k → 1 / I`), yet `τ_k / b_k → Y / I` `Q`-a.s.
  (failing in-probability optimality) and `log M_t / t → ρ I / Y` `Q`-a.s. (a nondegenerate random
  limiting growth rate taking values `2 ρ I` and `(2 / 3) ρ I` with probability `1 / 2` each).

## Main declarations

- `Papers.arxiv_2605_12720.HasTailUniformRateInProb`,
  `Papers.arxiv_2605_12720.hasTailUniformRateInProb_iff_hasAlmostSureRate`,
  `Papers.arxiv_2605_12720.waitProcess_hasLogGrowthInProb_of_tailUniform`,
  `Papers.arxiv_2605_12720.waitRealProcess_hasLogGrowthInProb_of_tailUniform`
- `Papers.arxiv_2605_12720.WeakOptOmega`, `Papers.arxiv_2605_12720.weakOptY`,
  `Papers.arxiv_2605_12720.weakOptB`, `Papers.arxiv_2605_12720.weakOptFiltration`,
  `Papers.arxiv_2605_12720.weakOptNull`, `Papers.arxiv_2605_12720.weakOptAlt`,
  `Papers.arxiv_2605_12720.weakOptTest`
- `Papers.arxiv_2605_12720.weakOptTest_isSequentialTestFamily`,
  `Papers.arxiv_2605_12720.weakOptTest_ae_ratio_tendsto`,
  `Papers.arxiv_2605_12720.weakOptTest_hasExpectationRate`,
  `Papers.arxiv_2605_12720.weakOptTest_not_hasInProbRate`,
  `Papers.arxiv_2605_12720.weakOptAggregate_ae_logGrowth_random`,
  `Papers.arxiv_2605_12720.weakOptAggregate_not_hasLogGrowthAE`

## Source correspondence

From `neurips_2026.tex`:

- `\label{def:tail-prob-opt}`: `HasTailUniformRateInProb`,
  `hasTailUniformRateInProb_iff_hasAlmostSureRate`.
- `\label{thm:main-prob}`: `waitProcess_hasLogGrowthInProb_of_tailUniform`,
  `waitRealProcess_hasLogGrowthInProb_of_tailUniform`.
- `\label{ex:expectation-too-weak}`: `WeakOptOmega`, `weakOptY`, `weakOptB`, `weakOptFiltration`,
  `weakOptNull`, `weakOptAlt`, `weakOptTest`, `weakOptTest_isSequentialTestFamily`,
  `weakOptTest_ae_ratio_tendsto`, `weakOptTest_hasExpectationRate`,
  `weakOptTest_not_hasInProbRate`, `weakOptAggregate_ae_logGrowth_random`,
  `weakOptAggregate_not_hasLogGrowthAE`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12720

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Tail-uniform optimality in probability (Appendix B) -/

section TailUniformProb

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A family of random times `τ : ℕ → Ω → WithTop ℕ` is *tail uniformly optimal* at rate `I` in
`Q`-probability at scale `b : ℕ → ℝ` if for every `ε ∈ (0, 1)` and
`δ ∈ (0, 1)` there exists `K ≥ 1` such that
`Q {ω | ∀ k ≥ K, τ k ω < ⊤ ∧ ((1 - ε) / I) b_k ≤ τ_k(ω) ≤ ((1 + ε) / I) b_k} ≥ 1 - δ`. -/
def HasTailUniformRateInProb (Q : Measure Ω) (b : ℕ → ℝ) (I : ℝ)
    (τ : ℕ → Ω → WithTop ℕ) : Prop :=
  ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℕ, 1 ≤ K ∧
    ENNReal.ofReal (1 - δ) ≤ Q {ω | ∀ k : ℕ, K ≤ k → τ k ω < ⊤ ∧
      ((1 - ε) / I) * b k ≤ (((τ k ω).untopD 0 : ℕ) : ℝ) ∧
      (((τ k ω).untopD 0 : ℕ) : ℝ) ≤ ((1 + ε) / I) * b k}

lemma hasTailUniformRateInProb_def (Q : Measure Ω) (b : ℕ → ℝ) (I : ℝ)
    (τ : ℕ → Ω → WithTop ℕ) :
    HasTailUniformRateInProb Q b I τ =
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℕ, 1 ≤ K ∧
        ENNReal.ofReal (1 - δ) ≤ Q {ω | ∀ k : ℕ, K ≤ k → τ k ω < ⊤ ∧
          ((1 - ε) / I) * b k ≤ (((τ k ω).untopD 0 : ℕ) : ℝ) ∧
          (((τ k ω).untopD 0 : ℕ) : ℝ) ≤ ((1 + ε) / I) * b k}) :=
  rfl

@[simp, grind =]
lemma hasTailUniformRateInProb_iff {Q : Measure Ω} {b : ℕ → ℝ} {I : ℝ}
    {τ : ℕ → Ω → WithTop ℕ} :
    HasTailUniformRateInProb Q b I τ ↔
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℕ, 1 ≤ K ∧
        ENNReal.ofReal (1 - δ) ≤ Q {ω | ∀ k : ℕ, K ≤ k → τ k ω < ⊤ ∧
          ((1 - ε) / I) * b k ≤ (((τ k ω).untopD 0 : ℕ) : ℝ) ∧
          (((τ k ω).untopD 0 : ℕ) : ℝ) ≤ ((1 + ε) / I) * b k} :=
  Iff.rfl

private def tailUniformEvent (b : ℕ → ℝ) (I ε : ℝ) (τ : ℕ → Ω → WithTop ℕ) (K : ℕ) : Set Ω :=
  {ω | ∀ k : ℕ, K ≤ k → τ k ω < ⊤ ∧
    ((1 - ε) / I) * b k ≤ (((τ k ω).untopD 0 : ℕ) : ℝ) ∧
    (((τ k ω).untopD 0 : ℕ) : ℝ) ≤ ((1 + ε) / I) * b k}

private lemma monotone_tailUniformEvent (b : ℕ → ℝ) (I ε : ℝ) (τ : ℕ → Ω → WithTop ℕ) :
    Monotone (tailUniformEvent b I ε τ) := by
  intro K₁ K₂ hK ω hω k hk
  exact hω k (hK.trans hk)

private lemma measurableSet_tailUniformEvent {b : ℕ → ℝ} {I ε : ℝ} {τ : ℕ → Ω → WithTop ℕ}
    {K : ℕ} (hτ : ∀ k, K ≤ k → Measurable (τ k)) :
    MeasurableSet (tailUniformEvent b I ε τ K) := by
  have heq : tailUniformEvent b I ε τ K =
      ⋂ k : ℕ, ⋂ (_ : K ≤ k), {ω | τ k ω < ⊤ ∧
        ((1 - ε) / I) * b k ≤ (((τ k ω).untopD 0 : ℕ) : ℝ) ∧
        (((τ k ω).untopD 0 : ℕ) : ℝ) ≤ ((1 + ε) / I) * b k} := by
    ext ω; simp [tailUniformEvent]
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun (hk : K ≤ k) ↦ ?_
  have hlt : MeasurableSet {ω | τ k ω < ⊤} := by
    have heq' : {ω | τ k ω < ⊤} = (τ k) ⁻¹' {(⊤ : WithTop ℕ)}ᶜ := by
      ext ω; simp [lt_top_iff_ne_top]
    rw [heq']
    exact (hτ k hk) (measurableSet_singleton (⊤ : WithTop ℕ)).compl
  have huntop : Measurable (fun ω ↦ (((τ k ω).untopD 0 : ℕ) : ℝ)) :=
    (measurable_of_countable (fun x : WithTop ℕ ↦ ((x.untopD 0 : ℕ) : ℝ))).comp (hτ k hk)
  exact hlt.inter ((measurableSet_le measurable_const huntop).inter
    (measurableSet_le huntop measurable_const))

private lemma ae_mem_of_measure_eq_one {Q : Measure Ω} [IsProbabilityMeasure Q]
    {S : Set Ω} (hmeas : MeasurableSet S) (hS : Q S = 1) : ∀ᵐ ω ∂Q, ω ∈ S := by
  rw [ae_iff]
  change Q Sᶜ = 0
  rw [measure_compl hmeas (measure_ne_top Q S), hS, measure_univ]
  norm_num

private lemma measure_eq_one_of_ae {Q : Measure Ω} [IsProbabilityMeasure Q]
    {S : Set Ω} (hS : ∀ᵐ ω ∂Q, ω ∈ S) : Q S = 1 := by
  have hcompl : Q Sᶜ = 0 := ae_iff.mp hS
  have hmeas : MeasurableSet (toMeasurable Q S) := measurableSet_toMeasurable Q S
  have hsub : (toMeasurable Q S)ᶜ ⊆ Sᶜ :=
    fun _ (hω : _ ∉ toMeasurable Q S) ↦ mt (fun hmem ↦ subset_toMeasurable Q S hmem) hω
  have hcompl' : Q (toMeasurable Q S)ᶜ = 0 := measure_mono_null hsub hcompl
  rw [measure_compl hmeas (measure_ne_top Q _), measure_toMeasurable, measure_univ] at hcompl'
  exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hcompl')

/-- **Equivalence of tail-uniform optimality in probability and pathwise almost-sure optimality
(Appendix B)**: for any probability measure `Q`, `0 < I`, eventually positive scale `b`, and
eventually measurable times `τ`, `HasTailUniformRateInProb Q b I τ ↔ HasAlmostSureRate Q b I τ`. -/
theorem hasTailUniformRateInProb_iff_hasAlmostSureRate {Q : Measure Ω} [IsProbabilityMeasure Q]
    {b : ℕ → ℝ} {I : ℝ} {τ : ℕ → Ω → WithTop ℕ}
    (hτ : ∀ᶠ k in atTop, Measurable (τ k)) (hI : 0 < I) (hb : ∀ᶠ k in atTop, 0 < b k) :
    HasTailUniformRateInProb Q b I τ ↔ HasAlmostSureRate Q b I τ := by
  constructor
  · intro htail
    rcases eventually_atTop.mp hτ with ⟨K₀, hK₀⟩
    have hq_ae : ∀ q : {q : ℚ // (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1},
        ∀ᵐ ω ∂Q, ∃ K : ℕ, ω ∈ tailUniformEvent b I (q : ℝ) τ K := by
      intro ⟨q, hq⟩
      let U : Set Ω := ⋃ K : ℕ, tailUniformEvent b I (q : ℝ) τ (max K K₀)
      have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun K ↦
        measurableSet_tailUniformEvent fun k hk ↦ hK₀ k ((le_max_right K K₀).trans hk)
      have hU_one : Q U = 1 := by
        refine le_antisymm prob_le_one ?_
        refine le_of_tendsto'
          (f := fun m : ℕ ↦ ENNReal.ofReal (1 - (1 / ((m : ℝ) + 2))))
          (x := atTop) ?_ fun m ↦ ?_
        · have hlim : Tendsto (fun m : ℕ ↦ 1 - (1 / ((m : ℝ) + 2))) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub
              (tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          rw [sub_zero] at hlim
          have hcomp : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 - (1 / ((m : ℝ) + 2))))
              atTop (𝓝 (ENNReal.ofReal 1)) :=
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
          rwa [ENNReal.ofReal_one] at hcomp
        · have hδ : 1 / ((m : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1 := by
            refine ⟨by positivity, ?_⟩
            rw [div_lt_one (by positivity)]
            linarith [Nat.cast_nonneg (α := ℝ) m]
          rcases htail (q : ℝ) hq (1 / ((m : ℝ) + 2)) hδ with ⟨K, _, hK⟩
          have hsub_ev : tailUniformEvent b I (q : ℝ) τ K ⊆
              tailUniformEvent b I (q : ℝ) τ (max K K₀) :=
            monotone_tailUniformEvent b I (q : ℝ) τ (le_max_left K K₀)
          exact (hK.trans (measure_mono hsub_ev)).trans
            (measure_mono (Set.subset_iUnion
              (fun K' ↦ tailUniformEvent b I (q : ℝ) τ (max K' K₀)) K))
      filter_upwards [ae_mem_of_measure_eq_one hU_meas hU_one] with ω hω
      rcases Set.mem_iUnion.mp hω with ⟨K, hK⟩
      exact ⟨max K K₀, hK⟩
    rw [hasAlmostSureRate_iff_eventually_lt_top_tendsto hI hb]
    filter_upwards [ae_all_iff.mpr hq_ae] with ω hall
    refine ⟨?_, ?_⟩
    · rcases hall ⟨1 / 2, by norm_num⟩ with ⟨K₀, hK₀⟩
      filter_upwards [eventually_ge_atTop K₀] with k hk
      exact (hK₀ k hk).1
    · rw [Metric.tendsto_nhds]
      intro ε hε
      rcases exists_rat_btwn (lt_min (show (0 : ℝ) < ε * I / 2 by positivity)
        (show (0 : ℝ) < 1 / 2 by norm_num)) with ⟨q, hq0, hq_lt⟩
      have hq_mem : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨hq0, (hq_lt.trans_le (min_le_right _ _)).trans (by norm_num)⟩
      rcases hall ⟨q, hq_mem⟩ with ⟨K, hK⟩
      filter_upwards [eventually_ge_atTop K, hb] with k hk hbk
      rcases hK k hk with ⟨_, hlo, hhi⟩
      rw [Real.dist_eq, abs_lt]
      have hlo' : (1 - (q : ℝ)) / I ≤ (((τ k ω).untopD 0 : ℕ) : ℝ) / b k :=
        (le_div_iff₀ hbk).mpr hlo
      have hhi' : (((τ k ω).untopD 0 : ℕ) : ℝ) / b k ≤ (1 + (q : ℝ)) / I :=
        (div_le_iff₀ hbk).mpr hhi
      have hqI : (q : ℝ) / I < ε := by
        rw [div_lt_iff₀ hI]
        linarith [hq_lt.trans_le (min_le_left _ _)]
      have hsub1 : (1 - (q : ℝ)) / I = 1 / I - (q : ℝ) / I := sub_div 1 (q : ℝ) I
      have hsub2 : (1 + (q : ℝ)) / I = 1 / I + (q : ℝ) / I := add_div 1 (q : ℝ) I
      constructor <;> linarith
  · intro hAO ε hε δ hδ
    have hae := hAO.eventually_sandwich hI hε.1 hb
    have hmem : ∀ᵐ ω ∂Q, ω ∈ ⋃ K : ℕ, tailUniformEvent b I ε τ K := by
      filter_upwards [hae] with ω ⟨K, _, hK⟩
      exact Set.mem_iUnion.mpr ⟨K, hK⟩
    have hU_one : Q (⋃ K : ℕ, tailUniformEvent b I ε τ K) = 1 :=
      measure_eq_one_of_ae hmem
    have htend : Tendsto (fun K : ℕ ↦ Q (tailUniformEvent b I ε τ K)) atTop
        (𝓝 (Q (⋃ K : ℕ, tailUniformEvent b I ε τ K))) :=
      tendsto_measure_iUnion_atTop (monotone_tailUniformEvent b I ε τ)
    rw [hU_one] at htend
    have hlt : ENNReal.ofReal (1 - δ) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith [hδ.1])
    rcases eventually_atTop.mp (htend.eventually (lt_mem_nhds hlt)) with ⟨K₀, hK₀⟩
    exact ⟨max K₀ 1, le_max_right _ _, (hK₀ (max K₀ 1) (le_max_left _ _)).le⟩

/-- **In-probability WAIT aggregation theorem**: under null validity
`\eqref{eq:V}`, subprobability weights `\eqref{eq:W}`, tail-uniform optimality in `Q`-probability
at rate `I > 0`, and cumulative profile exponent `ρ`, the WAIT aggregate `M_t = waitProcess w τ t`
satisfies `log M_t / t → ρ I` in `Q`-probability. -/
theorem waitProcess_hasLogGrowthInProb_of_tailUniform {ℱ : Filtration ℕ mΩ}
    {P₀ : Set (Measure Ω)} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {α w : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ} {I ρ : ℝ}
    (hα : IsLevelSchedule α) (hτ : IsSequentialTestFamily ℱ P₀ α τ)
    (hw : IsSubprobWeightSeq α w) (hI : 0 < I)
    (htail : HasTailUniformRateInProb Q (logLevel α) I τ)
    (hW_top : Tendsto (weightProfileENNReal (logLevel α) w) atTop (𝓝 ⊤))
    (hprof : HasProfileExponent (weightProfileENNReal (logLevel α) w) ρ) :
    HasLogGrowthInProb Q (waitProcess w τ) (ρ * I) := by
  have hb : ∀ᶠ k in atTop, 0 < logLevel α k := by
    filter_upwards [eventually_ge_atTop 1] with k hk using hα.logLevel_pos hk
  have hAO : HasAlmostSureRate Q (logLevel α) I τ := by
    refine (hasTailUniformRateInProb_iff_hasAlmostSureRate ?_ hI hb).mp htail
    filter_upwards [eventually_ge_atTop 1] with k hk using
      (hτ.1 k hk).measurable.mono (hτ.1 k hk).measurableSpace_le le_rfl
  exact (waitProcess_hasLogGrowthAE hα hw hI hAO hW_top hprof).hasLogGrowthInProb fun t ↦
    ((adapted_waitProcess w hτ.1 t).mono (ℱ.le t) le_rfl).aemeasurable

/-- Real-valued form of `waitProcess_hasLogGrowthInProb_of_tailUniform`. -/
theorem waitRealProcess_hasLogGrowthInProb_of_tailUniform {ℱ : Filtration ℕ mΩ}
    {P₀ : Set (Measure Ω)} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {α w : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ} {I ρ : ℝ}
    (hα : IsLevelSchedule α) (hτ : IsSequentialTestFamily ℱ P₀ α τ)
    (hw : IsSubprobWeightSeq α w) (hI : 0 < I)
    (htail : HasTailUniformRateInProb Q (logLevel α) I τ)
    (hW_top : Tendsto (weightProfileENNReal (logLevel α) w) atTop (𝓝 ⊤))
    (hprof : HasProfileExponent (weightProfileENNReal (logLevel α) w) ρ) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun t : ℕ ↦
      Q {ω | ¬ (0 < waitRealProcess w τ t ω ∧
        Real.log (waitRealProcess w τ t ω) / (t : ℝ) ∈
          Set.Ioo (ρ * I - ε) (ρ * I + ε))}) atTop (𝓝 0) :=
  hasLogGrowthInProb_iff_toReal.mp
    (waitProcess_hasLogGrowthInProb_of_tailUniform hα hτ hw hI htail hW_top hprof)

end TailUniformProb

/-! ### Counterexample to expectation-only optimality (Appendix A) -/

section ExpectationTooWeak

/-- Sample space `Bool × (ℕ → Bool)` supporting `(Y, (B_k)_{k ≥ 1})` in
`Example~\ref{ex:expectation-too-weak}`. -/
abbrev WeakOptOmega : Type := Bool × (ℕ → Bool)

/-- The nondegenerate two-point random variable `Y ∈ {1/2, 3/2}` with `𝔼_Q[Y] = 1`. -/
noncomputable def weakOptY (ω : WeakOptOmega) : ℝ :=
  if ω.1 then 1 / 2 else 3 / 2

lemma weakOptY_def : weakOptY = fun ω : WeakOptOmega ↦ if ω.1 then 1 / 2 else 3 / 2 := rfl

@[simp, grind =]
lemma weakOptY_apply (ω : WeakOptOmega) : weakOptY ω = if ω.1 then 1 / 2 else 3 / 2 := rfl

lemma weakOptY_pos (ω : WeakOptOmega) : 0 < weakOptY ω := by
  rw [weakOptY_apply]; split_ifs <;> norm_num

/-- The rejection indicator coin flip `B_k ∈ {false, true}` (`0` or `1`). -/
def weakOptB (k : ℕ) (ω : WeakOptOmega) : Bool :=
  ω.2 k

lemma weakOptB_def (k : ℕ) : weakOptB k = fun ω : WeakOptOmega ↦ ω.2 k := rfl

@[simp, grind =]
lemma weakOptB_apply (k : ℕ) (ω : WeakOptOmega) : weakOptB k ω = ω.2 k := rfl

/-- Constant filtration `ℱ_t ≡ ⊤` (`\sigma(Y, B_1, B_2, ...)`). -/
def weakOptFiltration : Filtration ℕ (inferInstance : MeasurableSpace WeakOptOmega) := ⊤

/-- Symmetric Bernoulli(`1/2`) distribution on `Bool` for the multiplier `Y`. -/
noncomputable def bernoulliHalfMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

instance instIsProbabilityMeasureBernoulliHalfMeasure :
    IsProbabilityMeasure bernoulliHalfMeasure := by
  unfold bernoulliHalfMeasure; infer_instance

private lemma bernoulliHalfMeasure_singleton (b : Bool) :
    bernoulliHalfMeasure {b} = ENNReal.ofReal (1 / 2) := by
  rw [bernoulliHalfMeasure,
    ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton b)]
  cases b
  · simp only [Set.mem_singleton_iff, Bool.true_eq_false, ↓reduceIte, ← ENNReal.ofReal_coe_nnreal,
      unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
  · simp only [Set.mem_singleton_iff, Bool.false_eq_true, ↓reduceIte, ← ENNReal.ofReal_coe_nnreal,
      unitInterval.coe_toNNReal]

/-- Bernoulli(`clamp(α_k, 0, 1)`) distribution on `Bool` for the `k`-th null coin flip `B_k`. -/
noncomputable def bernoulliClampedMeasure (α : ℕ → ℝ) (k : ℕ) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false
    ⟨max 0 (min 1 (α k)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

instance instIsProbabilityMeasureBernoulliClampedMeasure (α : ℕ → ℝ) (k : ℕ) :
    IsProbabilityMeasure (bernoulliClampedMeasure α k) := by
  unfold bernoulliClampedMeasure; infer_instance

private lemma bernoulliClampedMeasure_true {α : ℕ → ℝ} {k : ℕ} (hα : α k ∈ Set.Icc (0 : ℝ) 1) :
    bernoulliClampedMeasure α k {true} = ENNReal.ofReal (α k) := by
  rw [bernoulliClampedMeasure,
    ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton true)]
  simp [← ENNReal.ofReal_coe_nnreal, min_eq_right hα.2, max_eq_right hα.1]

/-- Point mass at `true` on `Bool` for the alternative coin flips `B_k = 1`. -/
noncomputable def diracTrueMeasure : Measure Bool :=
  Measure.dirac true

instance instIsProbabilityMeasureDiracTrueMeasure :
    IsProbabilityMeasure diracTrueMeasure := by
  unfold diracTrueMeasure; infer_instance

private lemma diracTrueMeasure_true : diracTrueMeasure {true} = 1 := by
  simp [diracTrueMeasure]

/-- The null probability measure `P` under which `P(B_k = 1) = α_k` independently for `k ≥ 1`. -/
noncomputable def weakOptNull (α : ℕ → ℝ) : Measure WeakOptOmega :=
  bernoulliHalfMeasure.prod (Measure.infinitePi (bernoulliClampedMeasure α))

instance instIsProbabilityMeasureWeakOptNull (α : ℕ → ℝ) :
    IsProbabilityMeasure (weakOptNull α) := by
  unfold weakOptNull; infer_instance

/-- The alternative probability measure `Q` under which `Q(B_k = 1) = 1` for all `k` and
`Q(Y = 1/2) = Q(Y = 3/2) = 1/2`. -/
noncomputable def weakOptAlt : Measure WeakOptOmega :=
  bernoulliHalfMeasure.prod (Measure.infinitePi fun _ : ℕ ↦ diracTrueMeasure)

instance instIsProbabilityMeasureWeakOptAlt : IsProbabilityMeasure weakOptAlt := by
  unfold weakOptAlt; infer_instance

private lemma prod_pi_snd_eq_true (μB : ℕ → Measure Bool) [∀ k, IsProbabilityMeasure (μB k)]
    (k : ℕ) :
    (bernoulliHalfMeasure.prod (Measure.infinitePi μB)) {ω : WeakOptOmega | ω.2 k = true} =
      μB k {true} := by
  have hset : {ω : WeakOptOmega | ω.2 k = true} =
      (Set.univ : Set Bool) ×ˢ (Set.pi (({k} : Finset ℕ) : Set ℕ) fun _ ↦ ({true} : Set Bool)) := by
    ext ω
    simp
  have hpi :
      (Measure.infinitePi μB) (Set.pi (({k} : Finset ℕ) : Set ℕ) fun _ ↦ ({true} : Set Bool)) =
        ∏ i ∈ ({k} : Finset ℕ), μB i {true} :=
    Measure.infinitePi_pi (μ := μB) (s := {k}) (t := fun _ ↦ {true}) fun _ _ ↦
      measurableSet_singleton true
  rw [hset, Measure.prod_prod, measure_univ, one_mul, hpi, Finset.prod_singleton]

private lemma weakOptNull_snd_true {α : ℕ → ℝ} {k : ℕ} (hα : α k ∈ Set.Icc (0 : ℝ) 1) :
    weakOptNull α {ω | ω.2 k = true} = ENNReal.ofReal (α k) := by
  rw [weakOptNull, prod_pi_snd_eq_true, bernoulliClampedMeasure_true hα]

private lemma weakOptAlt_snd_true (k : ℕ) :
    weakOptAlt {ω | ω.2 k = true} = 1 := by
  rw [weakOptAlt, prod_pi_snd_eq_true, diracTrueMeasure_true]

private lemma weakOptAlt_fst_eq (b : Bool) :
    weakOptAlt {ω | ω.1 = b} = ENNReal.ofReal (1 / 2) := by
  have hset : {ω : WeakOptOmega | ω.1 = b} = ({b} : Set Bool) ×ˢ (Set.univ : Set (ℕ → Bool)) := by
    ext ω; simp
  rw [weakOptAlt, hset, Measure.prod_prod, measure_univ, mul_one, bernoulliHalfMeasure_singleton]

private lemma weakOptAlt_ae_snd_true :
    ∀ᵐ ω ∂weakOptAlt, ∀ k : ℕ, ω.2 k = true := by
  refine ae_all_iff.mpr fun k ↦ ae_mem_of_measure_eq_one ?_ (weakOptAlt_snd_true k)
  exact ((measurable_pi_apply k (X := fun _ : ℕ ↦ Bool)).comp measurable_snd)
    (measurableSet_singleton true)

/-- The family of random stopping times `τ_k = ⌈Y b_k / I⌉` if `B_k = 1`, else `∞`, from
`Example~\ref{ex:expectation-too-weak}`. -/
noncomputable def weakOptTest (α : ℕ → ℝ) (I : ℝ) (k : ℕ) (ω : WeakOptOmega) : WithTop ℕ :=
  if ω.2 k then (Nat.ceil (weakOptY ω * logLevel α k / I) : WithTop ℕ) else ⊤

lemma weakOptTest_def (α : ℕ → ℝ) (I : ℝ) (k : ℕ) :
    weakOptTest α I k = fun ω : WeakOptOmega ↦
      if ω.2 k then (Nat.ceil (weakOptY ω * logLevel α k / I) : WithTop ℕ) else ⊤ := rfl

@[simp, grind =]
lemma weakOptTest_apply (α : ℕ → ℝ) (I : ℝ) (k : ℕ) (ω : WeakOptOmega) :
    weakOptTest α I k ω =
      if ω.2 k then (Nat.ceil (weakOptY ω * logLevel α k / I) : WithTop ℕ) else ⊤ := rfl

private lemma measurable_weakOptTest (α : ℕ → ℝ) (I : ℝ) (k : ℕ) :
    Measurable (weakOptTest α I k) := by
  have hB : Measurable (fun ω : WeakOptOmega ↦ ω.2 k) := (measurable_pi_apply k).comp measurable_snd
  have hY : Measurable weakOptY :=
    (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 / 2 : ℝ) else 3 / 2)).comp
      measurable_fst
  have hceil : Measurable (fun ω : WeakOptOmega ↦
      (Nat.ceil (weakOptY ω * logLevel α k / I) : WithTop ℕ)) :=
    (Measurable.of_discrete (f := fun n : ℕ ↦ (n : WithTop ℕ))).comp
      (Nat.ceil_mono.measurable.comp ((hY.mul measurable_const).div measurable_const))
  exact hceil.ite (hB (measurableSet_singleton true)) measurable_const

/-- **Null validity**: `weakOptTest α I` is a valid sequential
test family for `{weakOptNull α}` at levels `α`. -/
theorem weakOptTest_isSequentialTestFamily {α : ℕ → ℝ} (hα : IsLevelSchedule α) (I : ℝ) :
    IsSequentialTestFamily weakOptFiltration {weakOptNull α} α (weakOptTest α I) := by
  refine ⟨fun k _ t ↦ ?_, fun k hk ↦ ?_⟩
  · exact measurable_weakOptTest α I k measurableSet_Iic
  · rw [iSup_singleton]
    have hset : {ω : WeakOptOmega | weakOptTest α I k ω < ⊤} = {ω | ω.2 k = true} := by
      ext ω
      simp only [Set.mem_ofPred_eq, weakOptTest_apply]
      cases ω.2 k <;> simp
    rw [hset]
    exact (weakOptNull_snd_true ⟨(hα.pos hk).le, (hα.lt_one hk).le⟩).le

/-- **Random almost-sure ratio limit**: under `Q = weakOptAlt`,
`τ_k / b_k → Y / I` almost surely as `k → ∞`. -/
theorem weakOptTest_ae_ratio_tendsto {α : ℕ → ℝ} (hα : IsLevelSchedule α) {I : ℝ} (hI : 0 < I) :
    ∀ᵐ ω ∂weakOptAlt,
      Tendsto (fun k : ℕ ↦ (((weakOptTest α I k ω).untopD 0 : ℕ) : ℝ) / logLevel α k)
        atTop (𝓝 (weakOptY ω / I)) := by
  filter_upwards [weakOptAlt_ae_snd_true] with ω hB
  have hlim0 : Tendsto (fun k : ℕ ↦ weakOptY ω / I + 1 / logLevel α k)
      atTop (𝓝 (weakOptY ω / I + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hα.tendsto_logLevel_atTop)
  rw [add_zero] at hlim0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hbk : 0 < logLevel α k := hα.logLevel_pos hk
    simp only [weakOptTest_apply, hB k, ↓reduceIte]
    have hceil : weakOptY ω * logLevel α k / I ≤
        (Nat.ceil (weakOptY ω * logLevel α k / I) : ℝ) := Nat.le_ceil _
    rw [le_div_iff₀ hbk]
    calc (weakOptY ω / I) * logLevel α k = weakOptY ω * logLevel α k / I := by ring
      _ ≤ (Nat.ceil (weakOptY ω * logLevel α k / I) : ℝ) := hceil
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hbk : 0 < logLevel α k := hα.logLevel_pos hk
    simp only [weakOptTest_apply, hB k, ↓reduceIte]
    have hnonneg : 0 ≤ weakOptY ω * logLevel α k / I := by
      have := weakOptY_pos ω; positivity
    have hceil : (Nat.ceil (weakOptY ω * logLevel α k / I) : ℝ) ≤
        weakOptY ω * logLevel α k / I + 1 := (Nat.ceil_lt_add_one hnonneg).le
    rw [div_le_iff₀ hbk]
    calc (Nat.ceil (weakOptY ω * logLevel α k / I) : ℝ)
        ≤ weakOptY ω * logLevel α k / I + 1 := hceil
      _ = (weakOptY ω / I + 1 / logLevel α k) * logLevel α k := by field_simp [hbk.ne']

private lemma measurable_weakOptY : Measurable weakOptY :=
  (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 / 2 : ℝ) else 3 / 2)).comp
    measurable_fst

private lemma integral_weakOptY : ∫ ω : WeakOptOmega, weakOptY ω ∂weakOptAlt = 1 := by
  have hmeas_fst : MeasurableSet {ω : WeakOptOmega | ω.1 = true} :=
    measurable_fst (measurableSet_singleton true)
  have hcompl : {ω : WeakOptOmega | ω.1 = true}ᶜ = {ω : WeakOptOmega | ω.1 = false} := by
    ext ω; cases ω.1 <;> simp
  have hint : Integrable weakOptY weakOptAlt := by
    refine Integrable.of_bound measurable_weakOptY.aestronglyMeasurable 2 ?_
    refine Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs, weakOptY_apply]
    split_ifs <;> norm_num
  rw [← integral_add_compl hmeas_fst hint, hcompl]
  have h1 : ∫ ω in {ω : WeakOptOmega | ω.1 = true}, weakOptY ω ∂weakOptAlt =
      ∫ ω in {ω : WeakOptOmega | ω.1 = true}, (1 / 2 : ℝ) ∂weakOptAlt := by
    refine setIntegral_congr_fun hmeas_fst fun ω hω ↦ ?_
    simp [weakOptY_apply, show ω.1 = true from hω]
  have h2 : ∫ ω in {ω : WeakOptOmega | ω.1 = false}, weakOptY ω ∂weakOptAlt =
      ∫ ω in {ω : WeakOptOmega | ω.1 = false}, (3 / 2 : ℝ) ∂weakOptAlt := by
    refine setIntegral_congr_fun (measurable_fst (measurableSet_singleton false)) fun ω hω ↦ ?_
    simp [weakOptY_apply, show ω.1 = false from hω]
  rw [h1, h2, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    Measure.real, Measure.real, weakOptAlt_fst_eq true, weakOptAlt_fst_eq false,
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private lemma measurable_untopD_weakOptTest (α : ℕ → ℝ) (I : ℝ) (k : ℕ) :
    Measurable (fun ω : WeakOptOmega ↦ (((weakOptTest α I k ω).untopD 0 : ℕ) : ℝ)) :=
  (Measurable.of_discrete (f := fun x : WithTop ℕ ↦ ((x.untopD 0 : ℕ) : ℝ))).comp
    (measurable_weakOptTest α I k)

/-- **Expectation optimality**: `weakOptTest α I` has
expectation rate `I` under `Q = weakOptAlt` (`𝔼_Q[τ_k] / b_k → 1 / I`). -/
theorem weakOptTest_hasExpectationRate {α : ℕ → ℝ} (hα : IsLevelSchedule α) {I : ℝ} (hI : 0 < I) :
    HasExpectationRate weakOptAlt (logLevel α) I (weakOptTest α I) := by
  rw [hasExpectationRate_iff]
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hbk : 0 < logLevel α k := hα.logLevel_pos hk
    refine ⟨?_, ?_⟩
    · filter_upwards [weakOptAlt_ae_snd_true] with ω hB
      simp [weakOptTest_apply, hB k]
    · refine Integrable.of_bound (measurable_untopD_weakOptTest α I k).aestronglyMeasurable
        ((3 / 2) * logLevel α k / I + 1) ?_
      refine Eventually.of_forall fun ω ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      simp only [weakOptTest_apply]
      by_cases hB : ω.2 k = true
      · simp only [hB, ↓reduceIte, Nat.cast_withTop, WithTop.untopD_coe]
        have hnonneg : 0 ≤ weakOptY ω * logLevel α k / I := by
          have := weakOptY_pos ω; positivity
        have hle_Y : weakOptY ω ≤ 3 / 2 := by
          rw [weakOptY_apply]; split_ifs <;> norm_num
        have hceil := (Nat.ceil_lt_add_one hnonneg).le
        have hmul : weakOptY ω * logLevel α k / I ≤ (3 / 2) * logLevel α k / I :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle_Y hbk.le) hI.le
        linarith
      · simp only [hB, Bool.false_eq_true, ↓reduceIte, WithTop.untopD_top, Nat.cast_zero]
        positivity
  · have hlim0 : Tendsto (fun k : ℕ ↦ 1 / I + 1 / logLevel α k) atTop (𝓝 (1 / I + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hα.tendsto_logLevel_atTop)
    rw [add_zero] at hlim0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hbk : 0 < logLevel α k := hα.logLevel_pos hk
      have hint_τ : Integrable
          (fun ω : WeakOptOmega ↦ (((weakOptTest α I k ω).untopD 0 : ℕ) : ℝ)) weakOptAlt := by
        refine Integrable.of_bound (measurable_untopD_weakOptTest α I k).aestronglyMeasurable
          ((3 / 2) * logLevel α k / I + 1) (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        simp only [weakOptTest_apply]
        by_cases hB : ω.2 k = true
        · simp only [hB, ↓reduceIte, Nat.cast_withTop, WithTop.untopD_coe]
          have hnonneg : 0 ≤ weakOptY ω * logLevel α k / I := by
            have := weakOptY_pos ω; positivity
          have hle_Y : weakOptY ω ≤ 3 / 2 := by
            rw [weakOptY_apply]; split_ifs <;> norm_num
          linarith [(Nat.ceil_lt_add_one hnonneg).le,
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle_Y hbk.le) hI.le]
        · simp only [hB, Bool.false_eq_true, ↓reduceIte, WithTop.untopD_top, Nat.cast_zero]
          positivity
      have hint_lo : Integrable (fun ω : WeakOptOmega ↦ weakOptY ω * logLevel α k / I) weakOptAlt :=
        ((Integrable.of_bound measurable_weakOptY.aestronglyMeasurable 2
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, weakOptY_apply]; split_ifs <;> norm_num)).mul_const _).div_const _
      have hae_le : ∀ᵐ ω ∂weakOptAlt,
          weakOptY ω * logLevel α k / I ≤ (((weakOptTest α I k ω).untopD 0 : ℕ) : ℝ) := by
        filter_upwards [weakOptAlt_ae_snd_true] with ω hB
        simp only [weakOptTest_apply, hB k, ↓reduceIte, Nat.cast_withTop, WithTop.untopD_coe]
        exact Nat.le_ceil _
      have hint_ge : logLevel α k / I ≤
          ∫ ω : WeakOptOmega, (((weakOptTest α I k ω).untopD 0 : ℕ) : ℝ) ∂weakOptAlt := by
        calc logLevel α k / I = 1 * logLevel α k / I := by ring
          _ = (∫ ω : WeakOptOmega, weakOptY ω ∂weakOptAlt) * logLevel α k / I := by
                rw [integral_weakOptY]
          _ = ∫ ω : WeakOptOmega, weakOptY ω * logLevel α k / I ∂weakOptAlt := by
                rw [integral_div, integral_mul_const]
          _ ≤ ∫ ω : WeakOptOmega, (((weakOptTest α I k ω).untopD 0 : ℕ) : ℝ) ∂weakOptAlt :=
                integral_mono_ae hint_lo hint_τ hae_le
      exact (le_div_iff₀ hbk).mpr (by calc (1 / I) * logLevel α k = logLevel α k / I := by ring
        _ ≤ _ := hint_ge)
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hbk : 0 < logLevel α k := hα.logLevel_pos hk
      have hint_τ : Integrable
          (fun ω : WeakOptOmega ↦ (((weakOptTest α I k ω).untopD 0 : ℕ) : ℝ)) weakOptAlt := by
        refine Integrable.of_bound (measurable_untopD_weakOptTest α I k).aestronglyMeasurable
          ((3 / 2) * logLevel α k / I + 1) (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        simp only [weakOptTest_apply]
        by_cases hB : ω.2 k = true
        · simp only [hB, ↓reduceIte, Nat.cast_withTop, WithTop.untopD_coe]
          have hnonneg : 0 ≤ weakOptY ω * logLevel α k / I := by
            have := weakOptY_pos ω; positivity
          have hle_Y : weakOptY ω ≤ 3 / 2 := by
            rw [weakOptY_apply]; split_ifs <;> norm_num
          linarith [(Nat.ceil_lt_add_one hnonneg).le,
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle_Y hbk.le) hI.le]
        · simp only [hB, Bool.false_eq_true, ↓reduceIte, WithTop.untopD_top, Nat.cast_zero]
          positivity
      have hint_Y : Integrable weakOptY weakOptAlt :=
        Integrable.of_bound measurable_weakOptY.aestronglyMeasurable 2
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, weakOptY_apply]; split_ifs <;> norm_num)
      have hint_hi : Integrable
          (fun ω : WeakOptOmega ↦ weakOptY ω * logLevel α k / I + 1) weakOptAlt :=
        ((hint_Y.mul_const _).div_const _).add (integrable_const 1)
      have hae_le : ∀ᵐ ω ∂weakOptAlt,
          (((weakOptTest α I k ω).untopD 0 : ℕ) : ℝ) ≤ weakOptY ω * logLevel α k / I + 1 := by
        filter_upwards [weakOptAlt_ae_snd_true] with ω hB
        simp only [weakOptTest_apply, hB k, ↓reduceIte, Nat.cast_withTop, WithTop.untopD_coe]
        have hnonneg : 0 ≤ weakOptY ω * logLevel α k / I := by
          have := weakOptY_pos ω; positivity
        exact (Nat.ceil_lt_add_one hnonneg).le
      have hint_le : ∫ ω : WeakOptOmega, (((weakOptTest α I k ω).untopD 0 : ℕ) : ℝ) ∂weakOptAlt ≤
          logLevel α k / I + 1 := by
        calc ∫ ω : WeakOptOmega, (((weakOptTest α I k ω).untopD 0 : ℕ) : ℝ) ∂weakOptAlt
            ≤ ∫ ω : WeakOptOmega, (weakOptY ω * logLevel α k / I + 1) ∂weakOptAlt :=
              integral_mono_ae hint_τ hint_hi hae_le
          _ = (∫ ω : WeakOptOmega, weakOptY ω ∂weakOptAlt) * logLevel α k / I + 1 := by
              rw [integral_add ((hint_Y.mul_const _).div_const _) (integrable_const 1),
                integral_div, integral_mul_const, integral_const, Measure.real, measure_univ,
                ENNReal.toReal_one, one_smul]
          _ = logLevel α k / I + 1 := by rw [integral_weakOptY]; ring
      rw [div_le_iff₀ hbk]
      calc ∫ ω : WeakOptOmega, (((weakOptTest α I k ω).untopD 0 : ℕ) : ℝ) ∂weakOptAlt
          ≤ logLevel α k / I + 1 := hint_le
        _ = (1 / I + 1 / logLevel α k) * logLevel α k := by field_simp [hbk.ne']

/-- **Failure of in-probability optimality**: because `Y` is
nondegenerate (`Y ∈ {1/2, 3/2}`), `τ_k / b_k` does not converge to `1 / I` in `Q`-probability. -/
theorem weakOptTest_not_hasInProbRate {α : ℕ → ℝ} (hα : IsLevelSchedule α) {I : ℝ} (hI : 0 < I) :
    ¬ HasInProbRate weakOptAlt (logLevel α) I (weakOptTest α I) := by
  intro hinp
  rw [hasInProbRate_iff] at hinp
  have htend := hinp (1 / (4 * I)) (by positivity)
  have hmeas_one : ∀ᶠ k : ℕ in atTop,
      weakOptAlt {ω | ¬ (weakOptTest α I k ω < ⊤ ∧
        (((weakOptTest α I k ω).untopD 0 : ℕ) : ℝ) / logLevel α k ∈
          Set.Ioo (1 / I - 1 / (4 * I)) (1 / I + 1 / (4 * I)))} = 1 := by
    filter_upwards [eventually_ge_atTop 1,
      hα.tendsto_logLevel_atTop.eventually_gt_atTop (4 * I)] with k hk hbk_big
    have hbk : 0 < logLevel α k := hα.logLevel_pos hk
    refine measure_eq_one_of_ae ?_
    filter_upwards [weakOptAlt_ae_snd_true] with ω hB
    simp only [weakOptTest_apply, hB k, ↓reduceIte, Nat.cast_withTop, WithTop.untopD_coe,
      Set.mem_Ioo, not_and]
    intro _ hlo hhi
    have hceil_ge : weakOptY ω / I ≤
        (Nat.ceil (weakOptY ω * logLevel α k / I) : ℝ) / logLevel α k := by
      rw [le_div_iff₀ hbk]
      calc (weakOptY ω / I) * logLevel α k = weakOptY ω * logLevel α k / I := by ring
        _ ≤ (Nat.ceil (weakOptY ω * logLevel α k / I) : ℝ) := Nat.le_ceil _
    have hceil_le : (Nat.ceil (weakOptY ω * logLevel α k / I) : ℝ) / logLevel α k ≤
        weakOptY ω / I + 1 / logLevel α k := by
      rw [div_le_iff₀ hbk]
      have hnonneg : 0 ≤ weakOptY ω * logLevel α k / I := by
        have := weakOptY_pos ω; positivity
      calc (Nat.ceil (weakOptY ω * logLevel α k / I) : ℝ)
          ≤ weakOptY ω * logLevel α k / I + 1 := (Nat.ceil_lt_add_one hnonneg).le
        _ = (weakOptY ω / I + 1 / logLevel α k) * logLevel α k := by field_simp [hbk.ne']
    have h1bk : 1 / logLevel α k < 1 / (4 * I) := one_div_lt_one_div_of_lt (by positivity) hbk_big
    have h14 : 1 / (4 * I) = (1 / 4) * (1 / I) := by ring
    have hpos : 0 < 1 / I := one_div_pos.mpr hI
    cases hY : ω.1
    · simp only [weakOptY_apply, hY, Bool.false_eq_true, ↓reduceIte] at hceil_ge hhi
      have h32 : (3 / 2 : ℝ) / I = (3 / 2) * (1 / I) := by ring
      have h54 : 1 / I + 1 / (4 * I) = (5 / 4) * (1 / I) := by ring
      linarith
    · simp only [weakOptY_apply, hY, ↓reduceIte] at hceil_le hlo
      have h12 : (1 / 2 : ℝ) / I = (1 / 2) * (1 / I) := by ring
      have h34 : 1 / I - 1 / (4 * I) = (3 / 4) * (1 / I) := by ring
      linarith
  have htend1 : Tendsto (fun k : ℕ ↦ weakOptAlt {ω | ¬ (weakOptTest α I k ω < ⊤ ∧
      (((weakOptTest α I k ω).untopD 0 : ℕ) : ℝ) / logLevel α k ∈
        Set.Ioo (1 / I - 1 / (4 * I)) (1 / I + 1 / (4 * I)))}) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (hmeas_one.mono fun _ h ↦ h.symm)
  exact zero_ne_one (tendsto_nhds_unique htend htend1)

/-- **Random asymptotic logarithmic growth**: when `W` has
profile exponent `ρ` (`0 < I`), the WAIT aggregate `M_t = waitProcess w (weakOptTest α I) t`
satisfies `log M_t / t → ρ I / Y` `Q`-almost surely (taking values `2 ρ I` and `(2 / 3) ρ I` with
probability `1 / 2` each). -/
theorem weakOptAggregate_ae_logGrowth_random {α w : ℕ → ℝ}
    {I ρ : ℝ} (hI : 0 < I)
    (hprof : HasProfileExponent (weightProfileENNReal (logLevel α) w) ρ) :
    ∀ᵐ ω ∂weakOptAlt,
      (∀ᶠ t in atTop, 0 < waitRealProcess w (weakOptTest α I) t ω) ∧
        Tendsto (fun t : ℕ ↦ Real.log (waitRealProcess w (weakOptTest α I) t ω) / (t : ℝ))
          atTop (𝓝 (ρ * I / weakOptY ω)) := by
  have hprof_real := hasProfileExponent_iff_toReal.mp hprof
  filter_upwards [weakOptAlt_ae_snd_true] with ω hB
  have hY_pos : 0 < weakOptY ω := weakOptY_pos ω
  have hM_eq (t : ℕ) :
      waitRealProcess w (weakOptTest α I) t ω =
        weightProfile (logLevel α) w (I * (t : ℝ) / weakOptY ω) := by
    rw [waitRealProcess_apply, waitProcess_apply, weightProfile_apply, weightProfileENNReal_apply]
    congr 1
    refine tsum_congr fun k ↦ ?_
    by_cases hk1 : 1 ≤ k
    · simp only [hk1, ↓reduceIte, weakOptTest_apply, hB k]
      have hiff : (Nat.ceil (weakOptY ω * logLevel α k / I) : WithTop ℕ) ≤ (t : WithTop ℕ) ↔
          logLevel α k ≤ I * (t : ℝ) / weakOptY ω := by
        rw [Nat.cast_le, Nat.ceil_le, div_le_iff₀ hI, le_div_iff₀ hY_pos]
        constructor <;> intro h <;> linarith
      by_cases hle : logLevel α k ≤ I * (t : ℝ) / weakOptY ω
      · have hle' : (Nat.ceil (weakOptY ω * logLevel α k / I) : WithTop ℕ) ≤ (t : WithTop ℕ) :=
          hiff.mpr hle
        simp only [hle, hle']
      · have hle' : ¬ (Nat.ceil (weakOptY ω * logLevel α k / I) : WithTop ℕ) ≤ (t : WithTop ℕ) :=
          fun h ↦ hle (hiff.mp h)
        simp only [hle, hle']
    · simp [hk1]
  have hx_top : Tendsto (fun t : ℕ ↦ I * (t : ℝ) / weakOptY ω) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.const_mul_atTop hI).atTop_div_const hY_pos)
  refine ⟨?_, ?_⟩
  · filter_upwards [hx_top.eventually hprof_real.1] with t ht
    rw [hM_eq t]
    exact ht
  · have hcomp : Tendsto (fun t : ℕ ↦
        (Real.log (weightProfile (logLevel α) w (I * (t : ℝ) / weakOptY ω)) /
          (I * (t : ℝ) / weakOptY ω)) * (I / weakOptY ω))
        atTop (𝓝 (ρ * (I / weakOptY ω))) :=
      (hprof_real.2.comp hx_top).mul tendsto_const_nhds
    have hlim_eq : ρ * (I / weakOptY ω) = ρ * I / weakOptY ω := by ring
    rw [hlim_eq] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_ne : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr ht).ne'
    rw [hM_eq t]
    field_simp [ht_ne, hI.ne', hY_pos.ne']

/-- **No deterministic asymptotic growth rate**: whenever
`0 < ρ * I`, `waitProcess w (weakOptTest α I)` fails `HasLogGrowthAE weakOptAlt _ L` for every
deterministic constant `L : ℝ`. -/
theorem weakOptAggregate_not_hasLogGrowthAE {α w : ℕ → ℝ}
    {I ρ : ℝ} (hI : 0 < I) (hρI : 0 < ρ * I)
    (hprof : HasProfileExponent (weightProfileENNReal (logLevel α) w) ρ) :
    ¬ ∃ L : ℝ, HasLogGrowthAE weakOptAlt (waitProcess w (weakOptTest α I)) L := by
  rintro ⟨L, hL⟩
  rw [hasLogGrowthAE_waitProcess_iff_waitRealProcess] at hL
  have hboth := hL.and (weakOptAggregate_ae_logGrowth_random hI hprof)
  have hnull_compl : weakOptAlt {ω | ¬ (
      ((∀ᶠ t in atTop, 0 < waitRealProcess w (weakOptTest α I) t ω) ∧
        Tendsto (fun t : ℕ ↦ Real.log (waitRealProcess w (weakOptTest α I) t ω) / (t : ℝ))
          atTop (𝓝 L)) ∧
      ((∀ᶠ t in atTop, 0 < waitRealProcess w (weakOptTest α I) t ω) ∧
        Tendsto (fun t : ℕ ↦ Real.log (waitRealProcess w (weakOptTest α I) t ω) / (t : ℝ))
          atTop (𝓝 (ρ * I / weakOptY ω))))} = 0 :=
    ae_iff.mp hboth
  have hex1 : ∃ ω₁ : WeakOptOmega, ω₁.1 = true ∧
      ((∀ᶠ t in atTop, 0 < waitRealProcess w (weakOptTest α I) t ω₁) ∧
        Tendsto (fun t : ℕ ↦ Real.log (waitRealProcess w (weakOptTest α I) t ω₁) / (t : ℝ))
          atTop (𝓝 L)) ∧
      ((∀ᶠ t in atTop, 0 < waitRealProcess w (weakOptTest α I) t ω₁) ∧
        Tendsto (fun t : ℕ ↦ Real.log (waitRealProcess w (weakOptTest α I) t ω₁) / (t : ℝ))
          atTop (𝓝 (ρ * I / weakOptY ω₁))) := by
    by_contra hno
    push Not at hno
    have hsub : {ω : WeakOptOmega | ω.1 = true} ⊆ {ω | ¬ (
        ((∀ᶠ t in atTop, 0 < waitRealProcess w (weakOptTest α I) t ω) ∧
          Tendsto (fun t : ℕ ↦ Real.log (waitRealProcess w (weakOptTest α I) t ω) / (t : ℝ))
            atTop (𝓝 L)) ∧
        ((∀ᶠ t in atTop, 0 < waitRealProcess w (weakOptTest α I) t ω) ∧
          Tendsto (fun t : ℕ ↦ Real.log (waitRealProcess w (weakOptTest α I) t ω) / (t : ℝ))
            atTop (𝓝 (ρ * I / weakOptY ω))))} := by
      intro ω hω hgood
      exact hno ω hω hgood.1 hgood.2.1 hgood.2.2
    have hle : weakOptAlt {ω : WeakOptOmega | ω.1 = true} ≤ 0 :=
      (measure_mono hsub).trans hnull_compl.le
    rw [weakOptAlt_fst_eq true] at hle
    exact not_lt_of_ge hle (ENNReal.ofReal_pos.mpr (by norm_num))
  have hex2 : ∃ ω₂ : WeakOptOmega, ω₂.1 = false ∧
      ((∀ᶠ t in atTop, 0 < waitRealProcess w (weakOptTest α I) t ω₂) ∧
        Tendsto (fun t : ℕ ↦ Real.log (waitRealProcess w (weakOptTest α I) t ω₂) / (t : ℝ))
          atTop (𝓝 L)) ∧
      ((∀ᶠ t in atTop, 0 < waitRealProcess w (weakOptTest α I) t ω₂) ∧
        Tendsto (fun t : ℕ ↦ Real.log (waitRealProcess w (weakOptTest α I) t ω₂) / (t : ℝ))
          atTop (𝓝 (ρ * I / weakOptY ω₂))) := by
    by_contra hno
    push Not at hno
    have hsub : {ω : WeakOptOmega | ω.1 = false} ⊆ {ω | ¬ (
        ((∀ᶠ t in atTop, 0 < waitRealProcess w (weakOptTest α I) t ω) ∧
          Tendsto (fun t : ℕ ↦ Real.log (waitRealProcess w (weakOptTest α I) t ω) / (t : ℝ))
            atTop (𝓝 L)) ∧
        ((∀ᶠ t in atTop, 0 < waitRealProcess w (weakOptTest α I) t ω) ∧
          Tendsto (fun t : ℕ ↦ Real.log (waitRealProcess w (weakOptTest α I) t ω) / (t : ℝ))
            atTop (𝓝 (ρ * I / weakOptY ω))))} := by
      intro ω hω hgood
      exact hno ω hω hgood.1 hgood.2.1 hgood.2.2
    have hle : weakOptAlt {ω : WeakOptOmega | ω.1 = false} ≤ 0 :=
      (measure_mono hsub).trans hnull_compl.le
    rw [weakOptAlt_fst_eq false] at hle
    exact not_lt_of_ge hle (ENNReal.ofReal_pos.mpr (by norm_num))
  rcases hex1 with ⟨ω₁, hω₁_true, hω₁_L, hω₁_Y⟩
  rcases hex2 with ⟨ω₂, hω₂_false, hω₂_L, hω₂_Y⟩
  have hL1 : L = ρ * I / weakOptY ω₁ := tendsto_nhds_unique hω₁_L.2 hω₁_Y.2
  have hL2 : L = ρ * I / weakOptY ω₂ := tendsto_nhds_unique hω₂_L.2 hω₂_Y.2
  simp only [weakOptY_apply, hω₁_true, hω₂_false, Bool.false_eq_true, ↓reduceIte] at hL1 hL2
  linarith

end ExpectationTooWeak

end Papers.arxiv_2605_12720
