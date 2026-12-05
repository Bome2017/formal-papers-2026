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

public import Papers.arxiv_2605_12720.Setup
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Weaker Notions of Optimality and Threshold Rejection Times

This module formalizes weaker asymptotic optimality notions for sequential test families, their
implications for the logarithmic growth of Weighted Aggregates of Indicators of stopping Times
(WAIT e-processes), and threshold rejection time rates:

- **Test-time optimality modes**: convergence in probability `HasInProbRate`, convergence in `L¹`
  `HasL1Rate`, and expectation scaling `HasExpectationRate`, together with the implication chain
  from almost-sure and `L¹` rates (via Markov's inequality) and from expectation scaling plus
  vanishing normalized variance (via Chebyshev's inequality).
- **Threshold rejection times**: reciprocal threshold crossing `thresholdRejectionTime E α`,
  composite test validity `IsCompositeEProcess.thresholdRejectionTime_isSequentialTestFamily`
  via Ville's inequality, almost-sure and in-probability threshold rates `HasThresholdRateAE` and
  `HasThresholdRateInProb`, and transfer from logarithmic growth of nondecreasing processes
  (specialized to `waitRealProcess`).
- **Nested test families and concentration corollaries**: pathwise nestedness `IsNestedTestFamily`
  (equivalent to antitone rejection events), logarithmic growth in probability of WAIT aggregates
  from in-probability test optimality (`waitProcess_hasLogGrowthInProb_of_nested`), corollaries
  under `L¹` or mean-plus-variance control, and almost-sure rate via Borel–Cantelli under summable
  deviations (`hasAlmostSureRate_of_summable_deviations`).

## Main declarations

- `Papers.arxiv_2605_12720.HasInProbRate`, `Papers.arxiv_2605_12720.HasL1Rate`,
  `Papers.arxiv_2605_12720.HasExpectationRate`
- `Papers.arxiv_2605_12720.HasAlmostSureRate.hasInProbRate`,
  `Papers.arxiv_2605_12720.HasL1Rate.hasInProbRate`,
  `Papers.arxiv_2605_12720.HasL1Rate.hasExpectationRate`,
  `Papers.arxiv_2605_12720.hasInProbRate_of_hasExpectationRate_variance`
- `Papers.arxiv_2605_12720.thresholdRejectionTime`,
  `Papers.arxiv_2605_12720.IsCompositeEProcess.thresholdRejectionTime_isSequentialTestFamily`,
  `Papers.arxiv_2605_12720.HasThresholdRateAE`,
  `Papers.arxiv_2605_12720.HasThresholdRateInProb`
- `Papers.arxiv_2605_12720.hasThresholdRateAE_of_hasLogGrowthAE`,
  `Papers.arxiv_2605_12720.hasThresholdRateInProb_of_hasLogGrowthInProb`,
  `Papers.arxiv_2605_12720.waitRealProcess_hasThresholdRateAE`,
  `Papers.arxiv_2605_12720.waitRealProcess_hasThresholdRateInProb`
- `Papers.arxiv_2605_12720.IsNestedTestFamily`,
  `Papers.arxiv_2605_12720.isNestedTestFamily_iff_antitone_events`,
  `Papers.arxiv_2605_12720.waitProcess_hasLogGrowthInProb_of_nested`,
  `Papers.arxiv_2605_12720.waitProcess_hasLogGrowthInProb_of_nested_L1`,
  `Papers.arxiv_2605_12720.waitProcess_hasLogGrowthInProb_of_nested_variance`,
  `Papers.arxiv_2605_12720.hasAlmostSureRate_of_summable_deviations`

## Source correspondence

From `neurips_2026.tex`:

- `\label{sec:cutest}`: weaker notions of test-time optimality and threshold-time optimality.
- `\label{def:test-optimality}`: `HasInProbRate`, `HasL1Rate`, `HasExpectationRate`, and the
  implications `HasAlmostSureRate.hasInProbRate`, `HasL1Rate.hasInProbRate`,
  `HasL1Rate.hasExpectationRate`, `hasInProbRate_of_hasExpectationRate_variance`.
- `\label{def:threshold-time-optimality}`: `thresholdRejectionTime`,
  `IsCompositeEProcess.thresholdRejectionTime_isSequentialTestFamily`, `HasThresholdRateAE`,
  `HasThresholdRateInProb`.
- `\label{prop:log-growth-to-threshold}`: `hasThresholdRateAE_of_hasLogGrowthAE`,
  `hasThresholdRateInProb_of_hasLogGrowthInProb`, `waitRealProcess_hasThresholdRateAE`,
  `waitRealProcess_hasThresholdRateInProb`.
- `\label{def:nested}`: `IsNestedTestFamily`, `isNestedTestFamily_iff_antitone_events`.
- `\label{thm:nested-inprob}`: `waitProcess_hasLogGrowthInProb_of_nested`.
- `\label{cor:expectation-plus-concentration}`: `waitProcess_hasLogGrowthInProb_of_nested_L1`,
  `waitProcess_hasLogGrowthInProb_of_nested_variance`.
- `\label{cor:summable-deviations}`: `hasAlmostSureRate_of_summable_deviations`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2605_12720

/-! ### Test-time optimality modes and implications -/

section TestOptimalityModes

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A family of random times `τ : ℕ → Ω → WithTop ℕ` has *rate `I` in `Q`-probability* at scale
`b : ℕ → ℝ` if for every `ε > 0`, the `Q`-measure of
`{ω | ¬ (τ k ω < ⊤ ∧ (((τ k ω).untopD 0 : ℕ) : ℝ) / b k ∈ Set.Ioo (1 / I - ε) (1 / I + ε))}`
converges to `0` as `k → ∞`. -/
def HasInProbRate (Q : Measure Ω) (b : ℕ → ℝ) (I : ℝ) (τ : ℕ → Ω → WithTop ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun k : ℕ ↦ Q {ω | ¬ (τ k ω < ⊤ ∧
    (((τ k ω).untopD 0 : ℕ) : ℝ) / b k ∈ Set.Ioo (1 / I - ε) (1 / I + ε))}) atTop (𝓝 0)

lemma hasInProbRate_def (Q : Measure Ω) (b : ℕ → ℝ) (I : ℝ) (τ : ℕ → Ω → WithTop ℕ) :
    HasInProbRate Q b I τ = (∀ ε : ℝ, 0 < ε → Tendsto (fun k : ℕ ↦ Q {ω | ¬ (τ k ω < ⊤ ∧
      (((τ k ω).untopD 0 : ℕ) : ℝ) / b k ∈ Set.Ioo (1 / I - ε) (1 / I + ε))}) atTop (𝓝 0)) :=
  rfl

@[simp, grind =]
lemma hasInProbRate_iff {Q : Measure Ω} {b : ℕ → ℝ} {I : ℝ} {τ : ℕ → Ω → WithTop ℕ} :
    HasInProbRate Q b I τ ↔ ∀ ε : ℝ, 0 < ε → Tendsto (fun k : ℕ ↦ Q {ω | ¬ (τ k ω < ⊤ ∧
      (((τ k ω).untopD 0 : ℕ) : ℝ) / b k ∈ Set.Ioo (1 / I - ε) (1 / I + ε))}) atTop (𝓝 0) :=
  Iff.rfl

/-- A family of random times `τ : ℕ → Ω → WithTop ℕ` has *`L¹(Q)`-rate `I`* at scale `b : ℕ → ℝ`
if eventually `τ k` is `Q`-a.s. finite and integrable and
`(∫ ω, |(((τ k ω).untopD 0 : ℕ) : ℝ) - b k / I| ∂Q) / b k → 0` as `k → ∞`. -/
def HasL1Rate (Q : Measure Ω) (b : ℕ → ℝ) (I : ℝ) (τ : ℕ → Ω → WithTop ℕ) : Prop :=
  (∀ᶠ k in atTop, (∀ᵐ ω ∂Q, τ k ω < ⊤) ∧
    Integrable (fun ω ↦ (((τ k ω).untopD 0 : ℕ) : ℝ)) Q) ∧
    Tendsto (fun k : ℕ ↦
      (∫ ω, |(((τ k ω).untopD 0 : ℕ) : ℝ) - b k / I| ∂Q) / b k) atTop (𝓝 0)

lemma hasL1Rate_def (Q : Measure Ω) (b : ℕ → ℝ) (I : ℝ) (τ : ℕ → Ω → WithTop ℕ) :
    HasL1Rate Q b I τ = ((∀ᶠ k in atTop, (∀ᵐ ω ∂Q, τ k ω < ⊤) ∧
      Integrable (fun ω ↦ (((τ k ω).untopD 0 : ℕ) : ℝ)) Q) ∧
      Tendsto (fun k : ℕ ↦
        (∫ ω, |(((τ k ω).untopD 0 : ℕ) : ℝ) - b k / I| ∂Q) / b k) atTop (𝓝 0)) := rfl

@[simp, grind =]
lemma hasL1Rate_iff {Q : Measure Ω} {b : ℕ → ℝ} {I : ℝ} {τ : ℕ → Ω → WithTop ℕ} :
    HasL1Rate Q b I τ ↔ (∀ᶠ k in atTop, (∀ᵐ ω ∂Q, τ k ω < ⊤) ∧
      Integrable (fun ω ↦ (((τ k ω).untopD 0 : ℕ) : ℝ)) Q) ∧
      Tendsto (fun k : ℕ ↦
        (∫ ω, |(((τ k ω).untopD 0 : ℕ) : ℝ) - b k / I| ∂Q) / b k) atTop (𝓝 0) := Iff.rfl

/-- A family of random times `τ : ℕ → Ω → WithTop ℕ` has *expectation rate `I`* at scale
`b : ℕ → ℝ` under `Q` if eventually `τ k` is `Q`-a.s. finite and integrable and
`(∫ ω, (((τ k ω).untopD 0 : ℕ) : ℝ) ∂Q) / b k → 1 / I` as `k → ∞`. -/
def HasExpectationRate (Q : Measure Ω) (b : ℕ → ℝ) (I : ℝ) (τ : ℕ → Ω → WithTop ℕ) : Prop :=
  (∀ᶠ k in atTop, (∀ᵐ ω ∂Q, τ k ω < ⊤) ∧
    Integrable (fun ω ↦ (((τ k ω).untopD 0 : ℕ) : ℝ)) Q) ∧
    Tendsto (fun k : ℕ ↦
      (∫ ω, (((τ k ω).untopD 0 : ℕ) : ℝ) ∂Q) / b k) atTop (𝓝 (1 / I))

lemma hasExpectationRate_def (Q : Measure Ω) (b : ℕ → ℝ) (I : ℝ) (τ : ℕ → Ω → WithTop ℕ) :
    HasExpectationRate Q b I τ = ((∀ᶠ k in atTop, (∀ᵐ ω ∂Q, τ k ω < ⊤) ∧
      Integrable (fun ω ↦ (((τ k ω).untopD 0 : ℕ) : ℝ)) Q) ∧
      Tendsto (fun k : ℕ ↦
        (∫ ω, (((τ k ω).untopD 0 : ℕ) : ℝ) ∂Q) / b k) atTop (𝓝 (1 / I))) := rfl

@[simp, grind =]
lemma hasExpectationRate_iff {Q : Measure Ω} {b : ℕ → ℝ} {I : ℝ} {τ : ℕ → Ω → WithTop ℕ} :
    HasExpectationRate Q b I τ ↔ (∀ᶠ k in atTop, (∀ᵐ ω ∂Q, τ k ω < ⊤) ∧
      Integrable (fun ω ↦ (((τ k ω).untopD 0 : ℕ) : ℝ)) Q) ∧
      Tendsto (fun k : ℕ ↦
        (∫ ω, (((τ k ω).untopD 0 : ℕ) : ℝ) ∂Q) / b k) atTop (𝓝 (1 / I)) := Iff.rfl

private lemma lt_top_and_div_mem_Ioo_iff_toENNReal_div_mem_Ioo {t : WithTop ℕ} {b I ε : ℝ}
    (hI : 0 < I) (hb : 0 < b) (hε0 : 0 < ε) (hε1 : ε < 1 / I) :
    (t < ⊤ ∧ (((t.untopD 0 : ℕ) : ℝ) / b ∈ Set.Ioo (1 / I - ε) (1 / I + ε))) ↔
      ENat.toENNReal t / ENNReal.ofReal b ∈
        Set.Ioo (ENNReal.ofReal (1 / I - ε)) (ENNReal.ofReal (1 / I + ε)) := by
  have hlo_pos : 0 < 1 / I - ε := sub_pos.mpr hε1
  have hhi_pos : 0 < 1 / I + ε := add_pos (one_div_pos.mpr hI) hε0
  cases t with
  | top =>
    have hdiv : ENat.toENNReal (⊤ : WithTop ℕ) / ENNReal.ofReal b = ⊤ :=
      ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top
    simp [hdiv]
  | coe n =>
    simp only [WithTop.coe_lt_top, true_and, WithTop.untopD_coe]
    change (n : ℝ) / b ∈ Set.Ioo (1 / I - ε) (1 / I + ε) ↔
      ENat.toENNReal (n : ℕ∞) / ENNReal.ofReal b ∈
        Set.Ioo (ENNReal.ofReal (1 / I - ε)) (ENNReal.ofReal (1 / I + ε))
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hb,
      mem_Ioo, mem_Ioo, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlo_pos.le,
      ENNReal.ofReal_lt_ofReal_iff hhi_pos]

/-- Almost-sure stopping-time rate `HasAlmostSureRate Q b I τ` implies in-probability rate
`HasInProbRate Q b I τ` on any finite measure space whenever each `ENat.toENNReal (τ k ·)` is
`Q`-a.e. measurable, `0 < I`, and `0 < b k` eventually. -/
theorem HasAlmostSureRate.hasInProbRate {Q : Measure Ω} [IsFiniteMeasure Q]
    {b : ℕ → ℝ} {I : ℝ} {τ : ℕ → Ω → WithTop ℕ} (h : HasAlmostSureRate Q b I τ)
    (hI : 0 < I) (hb : ∀ᶠ k in atTop, 0 < b k)
    (hτ : ∀ k, AEMeasurable (fun ω ↦ ENat.toENNReal (τ k ω)) Q) :
    HasInProbRate Q b I τ := by
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / (2 * I))
  have hδ0 : 0 < δ := lt_min (half_pos hε) (one_div_pos.mpr (by linarith))
  have hδ1 : δ < 1 / I := by
    refine (min_le_right _ _).trans_lt ?_
    exact one_div_lt_one_div_of_lt hI (by linarith)
  have hδ_le : δ ≤ ε := (min_le_left _ _).trans (half_le_self hε.le)
  let I_δ : Set ℝ≥0∞ :=
    Set.Ioo (ENNReal.ofReal (1 / I - δ)) (ENNReal.ofReal (1 / I + δ))
  have hI_nhds : I_δ ∈ 𝓝 (ENNReal.ofReal (1 / I)) := isOpen_Ioo.mem_nhds
    ⟨(ENNReal.ofReal_lt_ofReal_iff (one_div_pos.mpr hI)).mpr (by linarith),
      (ENNReal.ofReal_lt_ofReal_iff (by linarith [one_div_pos.mpr hI])).mpr (by linarith)⟩
  let A : ℕ → Set Ω := fun k ↦ {ω | ENat.toENNReal (τ k ω) / ENNReal.ofReal (b k) ∉ I_δ}
  have hA_null (k : ℕ) : NullMeasurableSet (A k) Q :=
    ((hτ k).div_const _).nullMeasurable isOpen_Ioo.measurableSet.compl
  let B : ℕ → Set Ω := fun N ↦ ⋃ k ≥ N, A k
  have hB_null (N : ℕ) : NullMeasurableSet (B N) Q :=
    NullMeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ hA_null k
  have hB_anti : Antitone B := fun _ _ hmn _ hω ↦ by
    simp only [B, mem_iUnion] at hω ⊢; obtain ⟨k, hkm, hk⟩ := hω; exact ⟨k, hmn.trans hkm, hk⟩
  have hinter_zero : Q (⋂ N, B N) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with ω hω hmem
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω.eventually hI_nhds)
    have hBN : ω ∈ B N := mem_iInter.mp hmem N
    simp only [B, mem_iUnion, exists_prop] at hBN
    obtain ⟨k, hkN, hk⟩ := hBN
    exact hk (hN k hkN)
  have hB_lim : Tendsto (fun N ↦ Q (B N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hinter_zero] using
      tendsto_measure_iInter_atTop hB_null hB_anti ⟨0, measure_ne_top Q _⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    hB_lim (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hb] with k hbk
  refine measure_mono fun ω hω ↦ ?_
  simp only [B, A, mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨k, le_rfl, fun hmem ↦ hω ?_⟩
  obtain ⟨hlt, hlo, hhi⟩ :=
    (lt_top_and_div_mem_Ioo_iff_toENNReal_div_mem_Ioo hI hbk hδ0 hδ1).mpr hmem
  exact ⟨hlt, by linarith, by linarith⟩

/-- If each `τ k` (`k ≥ 1`) is an `ℱ`-stopping time, `HasAlmostSureRate Q b I τ` implies
`HasInProbRate Q b I τ`. -/
theorem HasAlmostSureRate.hasInProbRate_of_isStoppingTime {ℱ : Filtration ℕ mΩ}
    {Q : Measure Ω} [IsFiniteMeasure Q] {b : ℕ → ℝ} {I : ℝ} {τ : ℕ → Ω → WithTop ℕ}
    (h : HasAlmostSureRate Q b I τ) (hI : 0 < I) (hb : ∀ᶠ k in atTop, 0 < b k)
    (hτ : ∀ k, 1 ≤ k → IsStoppingTime ℱ (τ k)) :
    HasInProbRate Q b I τ := by
  intro ε hε
  let τ' : ℕ → Ω → WithTop ℕ := fun k ↦ if 1 ≤ k then τ k else fun _ ↦ ⊤
  have h' : HasAlmostSureRate Q b I τ' := by
    filter_upwards [h] with ω hω
    refine hω.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk using by simp [τ', hk]
  have hmeas' (k : ℕ) : AEMeasurable (fun ω ↦ ENat.toENNReal (τ' k ω)) Q := by
    by_cases hk : 1 ≤ k
    · have heq : (fun ω ↦ ENat.toENNReal (τ' k ω)) = fun ω ↦ ENat.toENNReal (τ k ω) := by
        ext ω; simp [τ', hk]
      rw [heq]
      exact ((measurable_of_countable (fun x : WithTop ℕ ↦ ENat.toENNReal x)).comp
        (hτ k hk).measurable').aemeasurable
    · have heq : (fun ω ↦ ENat.toENNReal (τ' k ω)) = fun _ ↦ ⊤ := by
        ext ω; simp [τ', hk]; rfl
      rw [heq]
      exact aemeasurable_const
  refine (h'.hasInProbRate hI hb hmeas' ε hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  congr 1; ext ω; simp [τ', hk]

/-- `L¹(Q)`-rate `HasL1Rate Q b I τ` implies in-probability rate `HasInProbRate Q b I τ` via
Markov's inequality whenever `Q` is finite and `0 < b k` eventually. -/
theorem HasL1Rate.hasInProbRate {Q : Measure Ω} [IsFiniteMeasure Q]
    {b : ℕ → ℝ} {I : ℝ} {τ : ℕ → Ω → WithTop ℕ} (h : HasL1Rate Q b I τ)
    (hb : ∀ᶠ k in atTop, 0 < b k) : HasInProbRate Q b I τ := by
  intro ε hε
  have hlim0 : Tendsto (fun k : ℕ ↦
      (1 / ε) * ((∫ ω, |(((τ k ω).untopD 0 : ℕ) : ℝ) - b k / I| ∂Q) / b k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.2.const_mul (1 / ε)
  have hlim : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal ((1 / ε) * ((∫ ω, |(((τ k ω).untopD 0 : ℕ) : ℝ) - b k / I| ∂Q) / b k)))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    hlim (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [h.1, hb] with k ⟨hfin, hint⟩ hbk
  let f : Ω → ℝ := fun ω ↦ |(((τ k ω).untopD 0 : ℕ) : ℝ) - b k / I|
  have hf_int : Integrable f Q := (hint.sub (integrable_const (b k / I))).norm
  have hsub : {ω | ¬ (τ k ω < ⊤ ∧
      (((τ k ω).untopD 0 : ℕ) : ℝ) / b k ∈ Set.Ioo (1 / I - ε) (1 / I + ε))} ≤ᵐ[Q]
      {ω | ε * b k ≤ f ω} := by
    filter_upwards [hfin] with ω hω hbad
    by_contra! hlt
    refine hbad ⟨hω, ?_⟩
    have habs : |(((τ k ω).untopD 0 : ℕ) : ℝ) / b k - 1 / I| < ε := by
      have hrewrite : (((τ k ω).untopD 0 : ℕ) : ℝ) / b k - 1 / I =
          ((((τ k ω).untopD 0 : ℕ) : ℝ) - b k / I) / b k := by
        field_simp [hbk.ne']
      rw [hrewrite, abs_div, abs_of_pos hbk, div_lt_iff₀ hbk]
      exact hlt
    exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hf_int (ε * b k)
  have hreal_le : Q.real {ω | ε * b k ≤ f ω} ≤
      (1 / ε) * ((∫ ω, f ω ∂Q) / b k) := by
    have hpos : 0 < ε * b k := mul_pos hε hbk
    have hdiv : Q.real {ω | ε * b k ≤ f ω} ≤ (∫ ω, f ω ∂Q) / (ε * b k) :=
      (le_div_iff₀' hpos).mpr hmarkov
    calc Q.real {ω | ε * b k ≤ f ω}
        ≤ (∫ ω, f ω ∂Q) / (ε * b k) := hdiv
      _ = (1 / ε) * ((∫ ω, f ω ∂Q) / b k) := by ring
  calc Q {ω | ¬ (τ k ω < ⊤ ∧
        (((τ k ω).untopD 0 : ℕ) : ℝ) / b k ∈ Set.Ioo (1 / I - ε) (1 / I + ε))}
      ≤ Q {ω | ε * b k ≤ f ω} := measure_mono_ae hsub
    _ = ENNReal.ofReal (Q.real {ω | ε * b k ≤ f ω}) :=
        (ENNReal.ofReal_toReal (measure_ne_top Q _)).symm
    _ ≤ ENNReal.ofReal ((1 / ε) * ((∫ ω, f ω ∂Q) / b k)) := ENNReal.ofReal_le_ofReal hreal_le

/-- `L¹(Q)`-rate `HasL1Rate Q b I τ` implies expectation rate `HasExpectationRate Q b I τ` on any
probability space whenever `0 < b k` eventually. -/
theorem HasL1Rate.hasExpectationRate {Q : Measure Ω} [IsProbabilityMeasure Q]
    {b : ℕ → ℝ} {I : ℝ} {τ : ℕ → Ω → WithTop ℕ} (h : HasL1Rate Q b I τ)
    (hb : ∀ᶠ k in atTop, 0 < b k) : HasExpectationRate Q b I τ := by
  refine ⟨h.1, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h.2
  filter_upwards [h.1, hb] with k ⟨_, hint⟩ hbk
  rw [Real.norm_eq_abs]
  have hsub : (∫ ω, (((τ k ω).untopD 0 : ℕ) : ℝ) ∂Q) / b k - 1 / I =
      (∫ ω, ((((τ k ω).untopD 0 : ℕ) : ℝ) - b k / I) ∂Q) / b k := by
    rw [integral_sub hint (integrable_const (b k / I)), integral_const, probReal_univ, one_smul]
    field_simp [hbk.ne']
  rw [hsub, abs_div, abs_of_pos hbk]
  exact div_le_div_of_nonneg_right abs_integral_le_integral_abs hbk.le

/-- Expectation rate `HasExpectationRate Q b I τ` together with vanishing normalized variance
`variance (fun ω ↦ (((τ k ω).untopD 0 : ℕ) : ℝ)) Q / (b k) ^ 2 → 0` (and eventual `L²`
integrability) implies in-probability rate `HasInProbRate Q b I τ` via Chebyshev's inequality. -/
theorem hasInProbRate_of_hasExpectationRate_variance {Q : Measure Ω} [IsProbabilityMeasure Q]
    {b : ℕ → ℝ} {I : ℝ} {τ : ℕ → Ω → WithTop ℕ} (hexp : HasExpectationRate Q b I τ)
    (hL2 : ∀ᶠ k in atTop, MemLp (fun ω ↦ (((τ k ω).untopD 0 : ℕ) : ℝ)) 2 Q)
    (hvar : Tendsto (fun k : ℕ ↦
      variance (fun ω ↦ (((τ k ω).untopD 0 : ℕ) : ℝ)) Q / (b k) ^ 2) atTop (𝓝 0))
    (hb : ∀ᶠ k in atTop, 0 < b k) : HasInProbRate Q b I τ := by
  intro ε hε
  have hlim0 : Tendsto (fun k : ℕ ↦
      (4 / ε ^ 2) * (variance (fun ω ↦ (((τ k ω).untopD 0 : ℕ) : ℝ)) Q / (b k) ^ 2))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hvar.const_mul (4 / ε ^ 2)
  have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((4 / ε ^ 2) *
      (variance (fun ω ↦ (((τ k ω).untopD 0 : ℕ) : ℝ)) Q / (b k) ^ 2))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    hlim (Eventually.of_forall fun _ ↦ bot_le) ?_
  have hmean : ∀ᶠ k in atTop,
      |(∫ ω, (((τ k ω).untopD 0 : ℕ) : ℝ) ∂Q) / b k - 1 / I| ≤ ε / 2 :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hexp.2).eventually (ge_mem_nhds (half_pos hε))
  filter_upwards [hexp.1, hL2, hmean, hb] with k ⟨hfin, _⟩ hkL2 hmk hbk
  let X : Ω → ℝ := fun ω ↦ (((τ k ω).untopD 0 : ℕ) : ℝ)
  let μ : ℝ := ∫ ω, X ω ∂Q
  have hsub : {ω | ¬ (τ k ω < ⊤ ∧
      (((τ k ω).untopD 0 : ℕ) : ℝ) / b k ∈ Set.Ioo (1 / I - ε) (1 / I + ε))} ≤ᵐ[Q]
      {ω | (ε * b k / 2) ^ 2 ≤ (X ω - μ) ^ 2} := by
    filter_upwards [hfin] with ω hω hbad
    by_contra! hlt
    refine hbad ⟨hω, ?_⟩
    have habs_sq : |X ω - μ| < ε * b k / 2 := by
      have hnonneg : 0 ≤ ε * b k / 2 := by positivity
      nlinarith [sq_abs (X ω - μ), abs_nonneg (X ω - μ)]
    have habs_div : |X ω / b k - μ / b k| < ε / 2 := by
      rw [← sub_div, abs_div, abs_of_pos hbk, div_lt_iff₀ hbk]
      linarith
    have htri : |X ω / b k - 1 / I| < ε := by
      calc |X ω / b k - 1 / I|
          = |(X ω / b k - μ / b k) + (μ / b k - 1 / I)| := by ring_nf
        _ ≤ |X ω / b k - μ / b k| + |μ / b k - 1 / I| := abs_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le habs_div hmk
        _ = ε := add_halves ε
    exact ⟨by linarith [(abs_lt.mp htri).1], by linarith [(abs_lt.mp htri).2]⟩
  have hsq_int : Integrable (fun ω ↦ (X ω - μ) ^ 2) Q :=
    ((hkL2.sub (memLp_const μ)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
      (Eventually.of_forall fun ω ↦ by simp [X, Real.norm_eq_abs, sq_abs])
  have hcheb := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_int ((ε * b k / 2) ^ 2)
  have hvar_eq : ∫ ω, (X ω - μ) ^ 2 ∂Q = variance X Q :=
    (variance_eq_integral hkL2.aemeasurable).symm
  have hreal_le : Q.real {ω | (ε * b k / 2) ^ 2 ≤ (X ω - μ) ^ 2} ≤
      (4 / ε ^ 2) * (variance X Q / (b k) ^ 2) := by
    have hpos : 0 < (ε * b k / 2) ^ 2 := by positivity
    rw [hvar_eq] at hcheb
    have hdiv : Q.real {ω | (ε * b k / 2) ^ 2 ≤ (X ω - μ) ^ 2} ≤
        variance X Q / (ε * b k / 2) ^ 2 := (le_div_iff₀' hpos).mpr hcheb
    calc Q.real {ω | (ε * b k / 2) ^ 2 ≤ (X ω - μ) ^ 2}
        ≤ variance X Q / (ε * b k / 2) ^ 2 := hdiv
      _ = (4 / ε ^ 2) * (variance X Q / (b k) ^ 2) := by field_simp [hε.ne', hbk.ne']; ring
  calc Q {ω | ¬ (τ k ω < ⊤ ∧
        (((τ k ω).untopD 0 : ℕ) : ℝ) / b k ∈ Set.Ioo (1 / I - ε) (1 / I + ε))}
      ≤ Q {ω | (ε * b k / 2) ^ 2 ≤ (X ω - μ) ^ 2} := measure_mono_ae hsub
    _ = ENNReal.ofReal (Q.real {ω | (ε * b k / 2) ^ 2 ≤ (X ω - μ) ^ 2}) :=
        (ofReal_measureReal (measure_ne_top Q _)).symm
    _ ≤ ENNReal.ofReal ((4 / ε ^ 2) * (variance X Q / (b k) ^ 2)) :=
        ENNReal.ofReal_le_ofReal hreal_le

end TestOptimalityModes

/-! ### Threshold rejection times and log-growth transfer -/

section ThresholdRejectionTimes

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The *threshold rejection time* `T_α(E)(ω) = inf {t ∈ ℕ | 1 / α ≤ E t ω}` valued in
`WithTop ℕ`. -/
noncomputable def thresholdRejectionTime (E : ℕ → Ω → ℝ) (α : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | 1 / α ≤ E t ω})

lemma thresholdRejectionTime_def (E : ℕ → Ω → ℝ) (α : ℝ) :
    thresholdRejectionTime E α =
      fun ω ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | 1 / α ≤ E t ω}) := rfl

@[simp, grind =]
lemma thresholdRejectionTime_apply (E : ℕ → Ω → ℝ) (α : ℝ) (ω : Ω) :
    thresholdRejectionTime E α ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | 1 / α ≤ E t ω}) := rfl

/-- `thresholdRejectionTime E α` coincides with `MeasureTheory.hittingAfter E (Set.Ici (1 / α)) 0`.
-/
theorem thresholdRejectionTime_eq_hittingAfter (E : ℕ → Ω → ℝ) (α : ℝ) :
    thresholdRejectionTime E α = hittingAfter E (Set.Ici (1 / α)) 0 := by
  classical
  ext ω
  rw [thresholdRejectionTime_apply, hittingAfter_def]
  simp only [Nat.zero_le, true_and, mem_Ici]
  split_ifs with hex
  · refine le_antisymm (sInf_le ⟨_, Nat.sInf_mem hex, rfl⟩) (le_sInf ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact WithTop.coe_le_coe.mpr (Nat.sInf_le ht)
  · have hemp : {t : ℕ | 1 / α ≤ E t ω} = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht ↦ hex ⟨t, ht⟩
    rw [hemp, image_empty, sInf_empty]

/-- `thresholdRejectionTime E α ω ≤ t` holds if and only if `1 / α ≤ E s ω` for some `s ≤ t`. -/
theorem thresholdRejectionTime_le_iff {E : ℕ → Ω → ℝ} {α : ℝ} {t : ℕ} {ω : Ω} :
    thresholdRejectionTime E α ω ≤ (t : WithTop ℕ) ↔ ∃ s ≤ t, 1 / α ≤ E s ω := by
  rw [thresholdRejectionTime_apply]
  refine ⟨fun h ↦ ?_, fun ⟨s, hst, hs⟩ ↦
    (sInf_le (show (s : WithTop ℕ) ∈
      (Nat.cast : ℕ → WithTop ℕ) '' {u : ℕ | 1 / α ≤ E u ω} from ⟨s, hs, rfl⟩)).trans
      (WithTop.coe_le_coe.mpr hst)⟩
  by_contra! hall
  have hgt : ((t + 1 : ℕ) : WithTop ℕ) ≤
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {u : ℕ | 1 / α ≤ E u ω}) := by
    refine le_sInf ?_
    rintro _ ⟨u, hu, rfl⟩
    exact WithTop.coe_le_coe.mpr
      (Nat.succ_le_of_lt (lt_of_not_ge fun hut ↦ not_le_of_gt (hall u hut) hu))
  exact (not_le_of_gt (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self t))) (hgt.trans h)

/-- `thresholdRejectionTime E α ω < ⊤` holds if and only if `1 / α ≤ E t ω` for some `t : ℕ`. -/
theorem thresholdRejectionTime_lt_top_iff {E : ℕ → Ω → ℝ} {α : ℝ} {ω : Ω} :
    thresholdRejectionTime E α ω < ⊤ ↔ ∃ t : ℕ, 1 / α ≤ E t ω := by
  rw [lt_top_iff_ne_top, ne_eq, congrFun (thresholdRejectionTime_eq_hittingAfter E α) ω,
    hittingAfter_eq_top_iff]
  push Not
  simp

/-- If `E` is `ℱ`-adapted, then `thresholdRejectionTime E α` is an `ℱ`-stopping time. -/
theorem isStoppingTime_thresholdRejectionTime {ℱ : Filtration ℕ mΩ} {E : ℕ → Ω → ℝ} {α : ℝ}
    (hadp : Adapted ℱ E) : IsStoppingTime ℱ (thresholdRejectionTime E α) := by
  rw [thresholdRejectionTime_eq_hittingAfter]
  exact hadp.isStoppingTime_hittingAfter measurableSet_Ici

/-- **Level-`α` sequential test validity of threshold rejection times**: for any `ℱ`-adapted
composite e-process `E` for `P₀` and any sequence `α` valued in `(0, 1)` on `{k | 1 ≤ k}`,
`fun k ↦ thresholdRejectionTime E (α k)` is a valid sequential test family for `P₀` at levels `α`.
-/
theorem IsCompositeEProcess.thresholdRejectionTime_isSequentialTestFamily
    {ℱ : Filtration ℕ mΩ} {P₀ : Set (Measure Ω)} {E : ℕ → Ω → ℝ} {α : ℕ → ℝ}
    (hE : IsCompositeEProcess E ℱ P₀) (hadp : Adapted ℱ E)
    (hα : ∀ k, 1 ≤ k → α k ∈ Set.Ioo (0 : ℝ) 1) :
    IsSequentialTestFamily ℱ P₀ α (fun k ↦ thresholdRejectionTime E (α k)) := by
  refine ⟨fun k _ ↦ isStoppingTime_thresholdRejectionTime hadp, fun k hk ↦ ?_⟩
  refine iSup₂_le fun P hP ↦ ?_
  have hset : {ω | thresholdRejectionTime E (α k) ω < ⊤} = {ω | ∃ t : ℕ, 1 / α k ≤ E t ω} := by
    ext ω; exact thresholdRejectionTime_lt_top_iff
  rw [hset]
  exact (hE.isEProcess hP).measure_exists_one_div_le (hα k hk).1

/-- Threshold rejection times `thresholdRejectionTime E α` achieve *almost-sure first-order
rate `L`* under `Q` as `α → 𝓝[>] 0` if `Q`-almost surely `thresholdRejectionTime E α ω < ⊤`
eventually and `(((thresholdRejectionTime E α ω).untopD 0 : ℕ) : ℝ) / Real.log (1 / α) → 1 / L`. -/
def HasThresholdRateAE (Q : Measure Ω) (E : ℕ → Ω → ℝ) (L : ℝ) : Prop :=
  ∀ᵐ ω ∂Q, (∀ᶠ α : ℝ in 𝓝[>] 0, thresholdRejectionTime E α ω < ⊤) ∧
    Tendsto (fun α : ℝ ↦
      (((thresholdRejectionTime E α ω).untopD 0 : ℕ) : ℝ) / Real.log (1 / α))
      (𝓝[>] 0) (𝓝 (1 / L))

lemma hasThresholdRateAE_def (Q : Measure Ω) (E : ℕ → Ω → ℝ) (L : ℝ) :
    HasThresholdRateAE Q E L =
      (∀ᵐ ω ∂Q, (∀ᶠ α : ℝ in 𝓝[>] 0, thresholdRejectionTime E α ω < ⊤) ∧
        Tendsto (fun α : ℝ ↦
          (((thresholdRejectionTime E α ω).untopD 0 : ℕ) : ℝ) / Real.log (1 / α))
          (𝓝[>] 0) (𝓝 (1 / L))) := rfl

@[simp, grind =]
lemma hasThresholdRateAE_iff {Q : Measure Ω} {E : ℕ → Ω → ℝ} {L : ℝ} :
    HasThresholdRateAE Q E L ↔
      ∀ᵐ ω ∂Q, (∀ᶠ α : ℝ in 𝓝[>] 0, thresholdRejectionTime E α ω < ⊤) ∧
        Tendsto (fun α : ℝ ↦
          (((thresholdRejectionTime E α ω).untopD 0 : ℕ) : ℝ) / Real.log (1 / α))
          (𝓝[>] 0) (𝓝 (1 / L)) := Iff.rfl

/-- Threshold rejection times `thresholdRejectionTime E α` achieve *first-order rate `L` in
`Q`-probability* as `α → 𝓝[>] 0` if for every `ε > 0`, the `Q`-measure of the failure event
where `thresholdRejectionTime E α ω = ⊤` or the normalized rejection time lies outside
`(1 / L - ε, 1 / L + ε)` converges to `0` as `α → 𝓝[>] 0`. -/
def HasThresholdRateInProb (Q : Measure Ω) (E : ℕ → Ω → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun α : ℝ ↦ Q {ω | ¬ (thresholdRejectionTime E α ω < ⊤ ∧
    (((thresholdRejectionTime E α ω).untopD 0 : ℕ) : ℝ) / Real.log (1 / α) ∈
      Set.Ioo (1 / L - ε) (1 / L + ε))}) (𝓝[>] 0) (𝓝 0)

lemma hasThresholdRateInProb_def (Q : Measure Ω) (E : ℕ → Ω → ℝ) (L : ℝ) :
    HasThresholdRateInProb Q E L =
      (∀ ε : ℝ, 0 < ε → Tendsto (fun α : ℝ ↦ Q {ω | ¬ (thresholdRejectionTime E α ω < ⊤ ∧
        (((thresholdRejectionTime E α ω).untopD 0 : ℕ) : ℝ) / Real.log (1 / α) ∈
          Set.Ioo (1 / L - ε) (1 / L + ε))}) (𝓝[>] 0) (𝓝 0)) := rfl

@[simp, grind =]
lemma hasThresholdRateInProb_iff {Q : Measure Ω} {E : ℕ → Ω → ℝ} {L : ℝ} :
    HasThresholdRateInProb Q E L ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun α : ℝ ↦ Q {ω | ¬ (thresholdRejectionTime E α ω < ⊤ ∧
        (((thresholdRejectionTime E α ω).untopD 0 : ℕ) : ℝ) / Real.log (1 / α) ∈
          Set.Ioo (1 / L - ε) (1 / L + ε))}) (𝓝[>] 0) (𝓝 0) := Iff.rfl

private lemma tendsto_log_one_div_nhdsGT_zero :
    Tendsto (fun α : ℝ ↦ Real.log (1 / α)) (𝓝[>] 0) atTop := by
  refine (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr fun α ↦ ?_
  simp only [Function.comp_apply, one_div, Real.log_inv]

private noncomputable def thresholdUpperIdx (L η b : ℝ) : ℕ :=
  Nat.ceil (b / ((1 - η) * L))

private noncomputable def thresholdLowerIdx (L η b : ℝ) : ℕ :=
  Nat.floor (b / ((1 + η) * L)) - 1

private lemma tendsto_thresholdUpperIdx {L η : ℝ} (hL : 0 < L) (hη : η < 1) :
    Tendsto (fun α : ℝ ↦ thresholdUpperIdx L η (Real.log (1 / α))) (𝓝[>] 0) atTop := by
  have hden : 0 < (1 - η) * L := mul_pos (sub_pos.mpr hη) hL
  refine tendsto_nat_ceil_atTop.comp ?_
  exact tendsto_log_one_div_nhdsGT_zero.atTop_div_const hden

private lemma tendsto_thresholdLowerIdx {L η : ℝ} (hL : 0 < L) (hη : 0 < η) :
    Tendsto (fun α : ℝ ↦ thresholdLowerIdx L η (Real.log (1 / α))) (𝓝[>] 0) atTop := by
  have hden : 0 < (1 + η) * L := mul_pos (by linarith) hL
  have hfl : Tendsto (fun α : ℝ ↦ Nat.floor (Real.log (1 / α) / ((1 + η) * L))) (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_log_one_div_nhdsGT_zero.atTop_div_const hden)
  rw [tendsto_atTop] at hfl ⊢
  intro N
  filter_upwards [hfl (N + 1)] with α hα
  dsimp only [thresholdLowerIdx]
  omega

private lemma thresholdRejectionTime_sandwich_at_indices {E : ℕ → Ω → ℝ} {ω : Ω} {L η α : ℝ}
    (hmono : Monotone fun t ↦ E t ω) (hL : 0 < L) (hη0 : 0 < η) (hη1 : η < 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hb_ge : (1 + η) * L ≤ Real.log (1 / α))
    (hE_lo_pos : 0 < E (thresholdLowerIdx L η (Real.log (1 / α))) ω)
    (hE_hi_pos : 0 < E (thresholdUpperIdx L η (Real.log (1 / α))) ω)
    (hlog_lo : Real.log (E (thresholdLowerIdx L η (Real.log (1 / α))) ω) ≤
      (1 + η) * L * (thresholdLowerIdx L η (Real.log (1 / α)) : ℝ))
    (hlog_hi : (1 - η) * L * (thresholdUpperIdx L η (Real.log (1 / α)) : ℝ) ≤
      Real.log (E (thresholdUpperIdx L η (Real.log (1 / α))) ω)) :
    thresholdRejectionTime E α ω < ⊤ ∧
      1 / ((1 + η) * L) - 1 / Real.log (1 / α) <
        (((thresholdRejectionTime E α ω).untopD 0 : ℕ) : ℝ) / Real.log (1 / α) ∧
      (((thresholdRejectionTime E α ω).untopD 0 : ℕ) : ℝ) / Real.log (1 / α) <
        1 / ((1 - η) * L) + 1 / Real.log (1 / α) := by
  let b := Real.log (1 / α)
  have hb_pos : 0 < b := Real.log_pos (one_lt_one_div hα.1 hα.2)
  have h1α_pos : 0 < 1 / α := one_div_pos.mpr hα.1
  let tPlus := thresholdUpperIdx L η b
  let tMinus := thresholdLowerIdx L η b
  have hden_sub : 0 < (1 - η) * L := mul_pos (sub_pos.mpr hη1) hL
  have hden_add : 0 < (1 + η) * L := mul_pos (by linarith) hL
  have hle_tPlus : thresholdRejectionTime E α ω ≤ (tPlus : WithTop ℕ) := by
    refine thresholdRejectionTime_le_iff.mpr ⟨tPlus, le_rfl, ?_⟩
    have hb_le_log : b ≤ Real.log (E tPlus ω) := by
      have hceil : b / ((1 - η) * L) ≤ (tPlus : ℝ) := Nat.le_ceil _
      calc b = (1 - η) * L * (b / ((1 - η) * L)) := by field_simp [hden_sub.ne']
        _ ≤ (1 - η) * L * (tPlus : ℝ) := mul_le_mul_of_nonneg_left hceil hden_sub.le
        _ ≤ Real.log (E tPlus ω) := hlog_hi
    rwa [← Real.log_le_log_iff h1α_pos hE_hi_pos]
  have hfin : thresholdRejectionTime E α ω < ⊤ := hle_tPlus.trans_lt (WithTop.coe_lt_top tPlus)
  have hnot_tMinus : ¬ (thresholdRejectionTime E α ω ≤ (tMinus : WithTop ℕ)) := by
    intro hle
    obtain ⟨s, hst, hs⟩ := thresholdRejectionTime_le_iff.mp hle
    have hE_lt : E tMinus ω < 1 / α := by
      rw [← Real.log_lt_log_iff hE_lo_pos h1α_pos]
      have hfl_ge : 1 ≤ Nat.floor (b / ((1 + η) * L)) := by
        dsimp only [b]
        exact Nat.le_floor (by exact_mod_cast (one_le_div hden_add).mpr hb_ge)
      have htMinus_cast : (tMinus : ℝ) = (Nat.floor (b / ((1 + η) * L)) : ℝ) - 1 := by
        dsimp only [tMinus, thresholdLowerIdx]
        rw [Nat.cast_sub hfl_ge, Nat.cast_one]
      have hlt_b : (tMinus : ℝ) < b / ((1 + η) * L) := by
        have hfl_le : (Nat.floor (b / ((1 + η) * L)) : ℝ) ≤ b / ((1 + η) * L) :=
          Nat.floor_le (div_nonneg hb_pos.le hden_add.le)
        linarith
      calc Real.log (E tMinus ω)
          ≤ (1 + η) * L * (tMinus : ℝ) := hlog_lo
        _ < (1 + η) * L * (b / ((1 + η) * L)) := mul_lt_mul_of_pos_left hlt_b hden_add
        _ = b := by field_simp [hden_add.ne']
    exact not_lt_of_ge (hs.trans (hmono hst)) hE_lt
  refine ⟨hfin, ?_, ?_⟩
  · cases hT : thresholdRejectionTime E α ω with
    | top => exact absurd hT hfin.ne
    | coe n =>
      rw [hT, ENat.some_eq_natCast, Nat.cast_le, not_le] at hnot_tMinus
      simp only [WithTop.untopD_coe]
      have hfl_lt : b / ((1 + η) * L) - 1 < (Nat.floor (b / ((1 + η) * L)) : ℝ) :=
        Nat.sub_one_lt_floor _
      have hn_ge : Nat.floor (b / ((1 + η) * L)) ≤ n := by
        dsimp only [tMinus, thresholdLowerIdx] at hnot_tMinus
        omega
      have hn_gt : b / ((1 + η) * L) - 1 < (n : ℝ) := hfl_lt.trans_le (Nat.cast_le.mpr hn_ge)
      rw [lt_div_iff₀ hb_pos, sub_mul, div_mul_cancel₀ _ hb_pos.ne', one_div_mul_eq_div]
      exact hn_gt
  · cases hT : thresholdRejectionTime E α ω with
    | top => exact absurd hT hfin.ne
    | coe n =>
      rw [hT, ENat.some_eq_natCast, Nat.cast_le] at hle_tPlus
      simp only [WithTop.untopD_coe]
      have hceil_lt : (tPlus : ℝ) < b / ((1 - η) * L) + 1 :=
        Nat.ceil_lt_add_one (div_nonneg hb_pos.le hden_sub.le)
      have hn_lt : (n : ℝ) < b / ((1 - η) * L) + 1 :=
        (Nat.cast_le.mpr hle_tPlus).trans_lt hceil_lt
      rw [div_lt_iff₀ hb_pos, add_mul, div_mul_cancel₀ _ hb_pos.ne', one_div_mul_eq_div]
      exact hn_lt

/-- **Almost-sure threshold-time rate from almost-sure logarithmic growth**: if `E` is pathwise
nondecreasing, `0 < L`, and `HasLogGrowthAE Q (fun t ω ↦ ENNReal.ofReal (E t ω)) L`, then
`HasThresholdRateAE Q E L`. -/
theorem hasThresholdRateAE_of_hasLogGrowthAE {Q : Measure Ω} {E : ℕ → Ω → ℝ} {L : ℝ}
    (hmono : ∀ ω, Monotone fun t ↦ E t ω) (hL : 0 < L)
    (hlog : HasLogGrowthAE Q (fun t ω ↦ ENNReal.ofReal (E t ω)) L) :
    HasThresholdRateAE Q E L := by
  filter_upwards [hasLogGrowthAE_ofReal_iff.mp hlog] with ω ⟨hpos, hlim⟩
  have h12 : (1 : ℝ) / 2 ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hfin_half : ∀ᶠ α : ℝ in 𝓝[>] 0, thresholdRejectionTime E α ω < ⊤ := by
    have hev_t : ∀ᶠ t : ℕ in atTop, 0 < E t ω ∧ (1 - 1 / 2) * L * (t : ℝ) ≤ Real.log (E t ω) ∧
        Real.log (E t ω) ≤ (1 + 1 / 2) * L * (t : ℝ) := by
      have hmem : ∀ᶠ t : ℕ in atTop,
          Real.log (E t ω) / (t : ℝ) ∈ Set.Ioo ((1 - 1 / 2) * L) ((1 + 1 / 2) * L) :=
        hlim.eventually (isOpen_Ioo.mem_nhds ⟨by nlinarith, by nlinarith⟩)
      filter_upwards [eventually_gt_atTop 0, hpos, hmem] with t ht hEt hmt
      have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
      exact ⟨hEt, (le_div_iff₀ ht_pos).mp hmt.1.le, (div_le_iff₀ ht_pos).mp hmt.2.le⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      tendsto_log_one_div_nhdsGT_zero.eventually_ge_atTop ((1 + 1 / 2) * L),
      (tendsto_thresholdLowerIdx hL h12.1).eventually hev_t,
      (tendsto_thresholdUpperIdx hL h12.2).eventually hev_t] with α hα hb_ge hlo hhi
    exact (thresholdRejectionTime_sandwich_at_indices (hmono ω) hL h12.1 h12.2 hα hb_ge
      hlo.1 hhi.1 hlo.2.2 hhi.2.1).1
  refine ⟨hfin_half, tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
  · have ha_lt : a < 1 / L := ha
    have hη_exists : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ a < 1 / ((1 + η) * L) := by
      by_cases ha0 : a ≤ 0
      · exact ⟨1 / 2, by norm_num, by norm_num, ha0.trans_lt (one_div_pos.mpr (by linarith))⟩
      · push Not at ha0
        let η := min (1 / 2) ((1 / (a * L) - 1) / 2)
        have haL : a * L < 1 := (lt_div_iff₀ hL).mp ha_lt
        have hη0 : 0 < η := lt_min (by norm_num)
          (half_pos (sub_pos.mpr ((one_lt_div (mul_pos ha0 hL)).mpr haL)))
        have hη1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
        have hη_bound : (1 + η) * L < 1 / a := by
          have h1 : η < 1 / (a * L) - 1 := (min_le_right _ _).trans_lt
            (half_lt_self (sub_pos.mpr ((one_lt_div (mul_pos ha0 hL)).mpr haL)))
          calc (1 + η) * L < (1 + (1 / (a * L) - 1)) * L :=
                mul_lt_mul_of_pos_right (by linarith) hL
            _ = 1 / (a * L) * L := by ring
            _ = 1 / a := by field_simp [ha0.ne', hL.ne']
        exact ⟨η, hη0, hη1, (lt_div_iff₀ (mul_pos (by linarith) hL)).mpr
          (by simpa [mul_comm] using (lt_div_iff₀ ha0).mp hη_bound)⟩
    obtain ⟨η, hη0, hη1, ha_η⟩ := hη_exists
    have hgap : 0 < 1 / ((1 + η) * L) - a := sub_pos.mpr ha_η
    have hev_t : ∀ᶠ t : ℕ in atTop, 0 < E t ω ∧ (1 - η) * L * (t : ℝ) ≤ Real.log (E t ω) ∧
        Real.log (E t ω) ≤ (1 + η) * L * (t : ℝ) := by
      have hmem : ∀ᶠ t : ℕ in atTop,
          Real.log (E t ω) / (t : ℝ) ∈ Set.Ioo ((1 - η) * L) ((1 + η) * L) :=
        hlim.eventually (isOpen_Ioo.mem_nhds ⟨by nlinarith, by nlinarith⟩)
      filter_upwards [eventually_gt_atTop 0, hpos, hmem] with t ht hEt hmt
      have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
      exact ⟨hEt, (le_div_iff₀ ht_pos).mp hmt.1.le, (div_le_iff₀ ht_pos).mp hmt.2.le⟩
    have hinv_b : Tendsto (fun α : ℝ ↦ 1 / Real.log (1 / α)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_one_div_nhdsGT_zero
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      tendsto_log_one_div_nhdsGT_zero.eventually_ge_atTop ((1 + η) * L),
      (tendsto_thresholdLowerIdx hL hη0).eventually hev_t,
      (tendsto_thresholdUpperIdx hL hη1).eventually hev_t,
      hinv_b.eventually (gt_mem_nhds hgap)] with α hα hb_ge hlo hhi hsmall
    have hs := (thresholdRejectionTime_sandwich_at_indices (hmono ω) hL hη0 hη1 hα hb_ge
      hlo.1 hhi.1 hlo.2.2 hhi.2.1).2.1
    linarith
  · have hb_gt : 1 / L < b := hb
    have hb_pos : 0 < b := (one_div_pos.mpr hL).trans hb_gt
    have hbL : 1 < b * L := (div_lt_iff₀ hL).mp hb_gt
    let η := min (1 / 2) ((1 - 1 / (b * L)) / 2)
    have hη0 : 0 < η := lt_min (by norm_num)
      (half_pos (sub_pos.mpr ((div_lt_one (mul_pos hb_pos hL)).mpr hbL)))
    have hη1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hb_η : 1 / ((1 - η) * L) < b := by
      have h1 : η < 1 - 1 / (b * L) := (min_le_right _ _).trans_lt
        (half_lt_self (sub_pos.mpr ((div_lt_one (mul_pos hb_pos hL)).mpr hbL)))
      have hden_pos : 0 < (1 - η) * L := mul_pos (sub_pos.mpr hη1) hL
      rw [div_lt_iff₀ hden_pos]
      calc (1 : ℝ) = b * L * (1 / (b * L)) := by field_simp [hb_pos.ne', hL.ne']
        _ < b * L * (1 - η) := mul_lt_mul_of_pos_left (by linarith) (mul_pos hb_pos hL)
        _ = b * ((1 - η) * L) := by ring
    have hgap : 0 < b - 1 / ((1 - η) * L) := sub_pos.mpr hb_η
    have hev_t : ∀ᶠ t : ℕ in atTop, 0 < E t ω ∧ (1 - η) * L * (t : ℝ) ≤ Real.log (E t ω) ∧
        Real.log (E t ω) ≤ (1 + η) * L * (t : ℝ) := by
      have hmem : ∀ᶠ t : ℕ in atTop,
          Real.log (E t ω) / (t : ℝ) ∈ Set.Ioo ((1 - η) * L) ((1 + η) * L) :=
        hlim.eventually (isOpen_Ioo.mem_nhds ⟨by nlinarith, by nlinarith⟩)
      filter_upwards [eventually_gt_atTop 0, hpos, hmem] with t ht hEt hmt
      have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
      exact ⟨hEt, (le_div_iff₀ ht_pos).mp hmt.1.le, (div_le_iff₀ ht_pos).mp hmt.2.le⟩
    have hinv_b : Tendsto (fun α : ℝ ↦ 1 / Real.log (1 / α)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_one_div_nhdsGT_zero
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      tendsto_log_one_div_nhdsGT_zero.eventually_ge_atTop ((1 + η) * L),
      (tendsto_thresholdLowerIdx hL hη0).eventually hev_t,
      (tendsto_thresholdUpperIdx hL hη1).eventually hev_t,
      hinv_b.eventually (gt_mem_nhds hgap)] with α hα hb_ge hlo hhi hsmall
    have hs := (thresholdRejectionTime_sandwich_at_indices (hmono ω) hL hη0 hη1 hα hb_ge
      hlo.1 hhi.1 hlo.2.2 hhi.2.1).2.2
    linarith

/-- **Threshold-time rate in probability from logarithmic growth in probability**: if `E` is
pathwise nondecreasing, `0 < L`, and `HasLogGrowthInProb Q (fun t ω ↦ ENNReal.ofReal (E t ω)) L`,
then `HasThresholdRateInProb Q E L`. -/
theorem hasThresholdRateInProb_of_hasLogGrowthInProb {Q : Measure Ω} {E : ℕ → Ω → ℝ} {L : ℝ}
    (hmono : ∀ ω, Monotone fun t ↦ E t ω) (hL : 0 < L)
    (hlog : HasLogGrowthInProb Q (fun t ω ↦ ENNReal.ofReal (E t ω)) L) :
    HasThresholdRateInProb Q E L := by
  intro ε hε
  let η : ℝ := min (1 / 2) (ε * L / 4)
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hη_le : η ≤ ε * L / 4 := min_le_right _ _
  have hlo_gap : 0 < 1 / ((1 + η) * L) - (1 / L - ε) := by
    have hden : 0 < (1 + η) * L := mul_pos (by linarith) hL
    have hdiff : 1 / L - 1 / ((1 + η) * L) < ε / 2 := by
      have h1 : 1 / L - 1 / ((1 + η) * L) = η / ((1 + η) * L) := by
        field_simp [hL.ne', hden.ne']; ring
      rw [h1, div_lt_iff₀ hden]
      nlinarith
    linarith
  have hhi_gap : 0 < (1 / L + ε) - 1 / ((1 - η) * L) := by
    have hden : 0 < (1 - η) * L := mul_pos (sub_pos.mpr hη1) hL
    have h12 : (1 : ℝ) / 2 ≤ 1 - η := by linarith [min_le_left (1 / 2) (ε * L / 4)]
    have hdiff : 1 / ((1 - η) * L) - 1 / L ≤ ε / 2 := by
      have h1 : 1 / ((1 - η) * L) - 1 / L = η / ((1 - η) * L) := by
        field_simp [hL.ne', hden.ne']; ring
      rw [h1, div_le_iff₀ hden]
      nlinarith
    linarith [hdiff, half_pos hε]
  let δ_gap := min (1 / ((1 + η) * L) - (1 / L - ε)) ((1 / L + ε) - 1 / ((1 - η) * L))
  have hδ_gap_pos : 0 < δ_gap := lt_min hlo_gap hhi_gap
  let badLog : ℕ → Set Ω := fun t ↦
    {ω | ¬ (0 < E t ω ∧ Real.log (E t ω) / (t : ℝ) ∈ Set.Ioo (L - η * L) (L + η * L))}
  have hbad_lim : Tendsto (fun t : ℕ ↦ Q (badLog t)) atTop (𝓝 0) :=
    hasLogGrowthInProb_ofReal_iff.mp hlog (η * L) (mul_pos hη0 hL)
  have hsum_lim : Tendsto (fun α : ℝ ↦
      Q (badLog (thresholdLowerIdx L η (Real.log (1 / α)))) +
      Q (badLog (thresholdUpperIdx L η (Real.log (1 / α))))) (𝓝[>] 0) (𝓝 0) := by
    have h00 : (0 : ℝ≥0∞) + 0 = 0 := add_zero 0
    rw [← h00]
    exact (hbad_lim.comp (tendsto_thresholdLowerIdx hL hη0)).add
      (hbad_lim.comp (tendsto_thresholdUpperIdx hL hη1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    hsum_lim (Eventually.of_forall fun _ ↦ bot_le) ?_
  have hinv_b : Tendsto (fun α : ℝ ↦ 1 / Real.log (1 / α)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_one_div_nhdsGT_zero
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    tendsto_log_one_div_nhdsGT_zero.eventually_ge_atTop ((1 + η) * L),
    (tendsto_thresholdLowerIdx hL hη0).eventually_ge_atTop 1,
    (tendsto_thresholdUpperIdx hL hη1).eventually_ge_atTop 1,
    hinv_b.eventually (gt_mem_nhds hδ_gap_pos)] with α hα hb_ge htlo_pos hthi_pos hsmall
  let tLo := thresholdLowerIdx L η (Real.log (1 / α))
  let tHi := thresholdUpperIdx L η (Real.log (1 / α))
  have hsub : {ω | ¬ (thresholdRejectionTime E α ω < ⊤ ∧
      (((thresholdRejectionTime E α ω).untopD 0 : ℕ) : ℝ) / Real.log (1 / α) ∈
        Set.Ioo (1 / L - ε) (1 / L + ε))} ⊆ badLog tLo ∪ badLog tHi := by
    intro ω hω
    by_contra hnot
    obtain ⟨hgood_lo, hgood_hi⟩ := not_or.mp hnot
    dsimp only [badLog] at hgood_lo hgood_hi
    rw [Set.mem_ofPred_eq, not_not] at hgood_lo hgood_hi
    have htLo_r : 0 < (tLo : ℝ) := Nat.cast_pos.mpr htlo_pos
    have htHi_r : 0 < (tHi : ℝ) := Nat.cast_pos.mpr hthi_pos
    have hlog_lo : Real.log (E tLo ω) ≤ (1 + η) * L * (tLo : ℝ) := by
      have hdiv := (div_le_iff₀ htLo_r).mp hgood_lo.2.2.le
      linarith
    have hlog_hi : (1 - η) * L * (tHi : ℝ) ≤ Real.log (E tHi ω) := by
      have hdiv := (le_div_iff₀ htHi_r).mp hgood_hi.2.1.le
      linarith
    obtain ⟨hfin, h1, h2⟩ := thresholdRejectionTime_sandwich_at_indices (hmono ω) hL hη0 hη1 hα
      hb_ge hgood_lo.1 hgood_hi.1 hlog_lo hlog_hi
    have h1' : 1 / L - ε <
        (((thresholdRejectionTime E α ω).untopD 0 : ℕ) : ℝ) / Real.log (1 / α) := by
      have := min_le_left (1 / ((1 + η) * L) - (1 / L - ε)) ((1 / L + ε) - 1 / ((1 - η) * L))
      linarith
    have h2' :
        (((thresholdRejectionTime E α ω).untopD 0 : ℕ) : ℝ) / Real.log (1 / α) < 1 / L + ε := by
      have := min_le_right (1 / ((1 + η) * L) - (1 / L - ε)) ((1 / L + ε) - 1 / ((1 - η) * L))
      linarith
    exact hω ⟨hfin, h1', h2'⟩
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- Application of Proposition `hasThresholdRateAE_of_hasLogGrowthAE` to the real-valued WAIT
aggregate `waitRealProcess w τ`: if `0 < ρ * I` and `HasLogGrowthAE Q (waitProcess w τ) (ρ * I)`,
then `HasThresholdRateAE Q (waitRealProcess w τ) (ρ * I)`. -/
theorem waitRealProcess_hasThresholdRateAE {Q : Measure Ω} {w : ℕ → ℝ}
    {τ : ℕ → Ω → WithTop ℕ} {ρ I : ℝ} (hρI : 0 < ρ * I)
    (hlog : HasLogGrowthAE Q (waitProcess w τ) (ρ * I)) :
    HasThresholdRateAE Q (waitRealProcess w τ) (ρ * I) := by
  have hmono_ae : ∀ᵐ ω ∂Q, Monotone fun t ↦ waitRealProcess w τ t ω := by
    filter_upwards [hasLogGrowthAE_waitProcess_iff_waitRealProcess.mp hlog] with ω ⟨hpos, _⟩ s t hst
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hpos
    have hT_lt : waitProcess w τ (max t T) ω < ⊤ :=
      (ENNReal.toReal_pos_iff.mp (hT (max t T) (le_max_right t T))).2
    have ht_lt : waitProcess w τ t ω < ⊤ :=
      (monotone_waitProcess w τ ω (le_max_left t T)).trans_lt hT_lt
    exact ENNReal.toReal_mono ht_lt.ne (monotone_waitProcess w τ ω hst)
  filter_upwards [hmono_ae, hasLogGrowthAE_waitProcess_iff_waitRealProcess.mp hlog] with
    ω hmono_ω hlog_ω
  have h_dirac := hasThresholdRateAE_of_hasLogGrowthAE (Q := Measure.dirac ω)
    (fun _ ↦ hmono_ω) hρI
    (hasLogGrowthAE_ofReal_iff.mpr ((ae_dirac_iff (MeasurableSet.const _)).mpr hlog_ω))
  exact (ae_dirac_iff (MeasurableSet.const _)).mp h_dirac

/-- Application of Proposition `hasThresholdRateInProb_of_hasLogGrowthInProb` to the real-valued
WAIT aggregate `waitRealProcess w τ`: if `0 < ρ * I` and
`HasLogGrowthInProb Q (waitProcess w τ) (ρ * I)`, then
`HasThresholdRateInProb Q (waitRealProcess w τ) (ρ * I)`. -/
theorem waitRealProcess_hasThresholdRateInProb {Q : Measure Ω} {w : ℕ → ℝ}
    {τ : ℕ → Ω → WithTop ℕ} {ρ I : ℝ} (hρI : 0 < ρ * I)
    (hlog : HasLogGrowthInProb Q (waitProcess w τ) (ρ * I)) :
    HasThresholdRateInProb Q (waitRealProcess w τ) (ρ * I) := by
  intro ε hε
  let η : ℝ := min (1 / 2) (ε * (ρ * I) / 4)
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hη_le : η ≤ ε * (ρ * I) / 4 := min_le_right _ _
  have hlo_gap : 0 < 1 / ((1 + η) * (ρ * I)) - (1 / (ρ * I) - ε) := by
    have hden : 0 < (1 + η) * (ρ * I) := mul_pos (by linarith) hρI
    have hdiff : 1 / (ρ * I) - 1 / ((1 + η) * (ρ * I)) < ε / 2 := by
      have h1 : 1 / (ρ * I) - 1 / ((1 + η) * (ρ * I)) = η / ((1 + η) * (ρ * I)) := by
        field_simp [hρI.ne', hden.ne']; ring
      rw [h1, div_lt_iff₀ hden]
      nlinarith
    linarith
  have hhi_gap : 0 < (1 / (ρ * I) + ε) - 1 / ((1 - η) * (ρ * I)) := by
    have hden : 0 < (1 - η) * (ρ * I) := mul_pos (sub_pos.mpr hη1) hρI
    have h12 : (1 : ℝ) / 2 ≤ 1 - η := by linarith [min_le_left (1 / 2) (ε * (ρ * I) / 4)]
    have hdiff : 1 / ((1 - η) * (ρ * I)) - 1 / (ρ * I) ≤ ε / 2 := by
      have h1 : 1 / ((1 - η) * (ρ * I)) - 1 / (ρ * I) = η / ((1 - η) * (ρ * I)) := by
        field_simp [hρI.ne', hden.ne']; ring
      rw [h1, div_le_iff₀ hden]
      nlinarith
    linarith [hdiff, half_pos hε]
  let δ_gap := min (1 / ((1 + η) * (ρ * I)) - (1 / (ρ * I) - ε))
    ((1 / (ρ * I) + ε) - 1 / ((1 - η) * (ρ * I)))
  have hδ_gap_pos : 0 < δ_gap := lt_min hlo_gap hhi_gap
  let badLog : ℕ → Set Ω := fun t ↦
    {ω | ¬ (0 < waitRealProcess w τ t ω ∧
      Real.log (waitRealProcess w τ t ω) / (t : ℝ) ∈
        Set.Ioo (ρ * I - η * (ρ * I)) (ρ * I + η * (ρ * I)))}
  have hbad_lim : Tendsto (fun t : ℕ ↦ Q (badLog t)) atTop (𝓝 0) :=
    hasLogGrowthInProb_waitProcess_iff_waitRealProcess.mp hlog (η * (ρ * I)) (mul_pos hη0 hρI)
  have hsum_lim : Tendsto (fun α : ℝ ↦
      Q (badLog (thresholdLowerIdx (ρ * I) η (Real.log (1 / α)))) +
      Q (badLog (thresholdUpperIdx (ρ * I) η (Real.log (1 / α))))) (𝓝[>] 0) (𝓝 0) := by
    have h00 : (0 : ℝ≥0∞) + 0 = 0 := add_zero 0
    rw [← h00]
    exact (hbad_lim.comp (tendsto_thresholdLowerIdx hρI hη0)).add
      (hbad_lim.comp (tendsto_thresholdUpperIdx hρI hη1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    hsum_lim (Eventually.of_forall fun _ ↦ bot_le) ?_
  have hinv_b : Tendsto (fun α : ℝ ↦ 1 / Real.log (1 / α)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_one_div_nhdsGT_zero
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    tendsto_log_one_div_nhdsGT_zero.eventually_ge_atTop ((1 + η) * (ρ * I)),
    (tendsto_thresholdLowerIdx hρI hη0).eventually_ge_atTop 1,
    (tendsto_thresholdUpperIdx hρI hη1).eventually_ge_atTop 1,
    hinv_b.eventually (gt_mem_nhds hδ_gap_pos)] with α hα hb_ge htlo_pos hthi_pos hsmall
  let tLo := thresholdLowerIdx (ρ * I) η (Real.log (1 / α))
  let tHi := thresholdUpperIdx (ρ * I) η (Real.log (1 / α))
  have htLo_le_tHi : tLo ≤ tHi := by
    have hb_pos : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα.1 hα.2)
    have hden1 : 0 < (1 + η) * (ρ * I) := mul_pos (by linarith) hρI
    have hden2 : 0 < (1 - η) * (ρ * I) := mul_pos (sub_pos.mpr hη1) hρI
    have hdiv_le :
        Real.log (1 / α) / ((1 + η) * (ρ * I)) ≤ Real.log (1 / α) / ((1 - η) * (ρ * I)) :=
      div_le_div_of_nonneg_left hb_pos.le hden2 (mul_le_mul_of_nonneg_right (by linarith) hρI.le)
    exact (Nat.sub_le _ 1).trans ((Nat.floor_mono hdiv_le).trans (Nat.floor_le_ceil _))
  have hsub : {ω | ¬ (thresholdRejectionTime (waitRealProcess w τ) α ω < ⊤ ∧
      (((thresholdRejectionTime (waitRealProcess w τ) α ω).untopD 0 : ℕ) : ℝ) / Real.log (1 / α) ∈
        Set.Ioo (1 / (ρ * I) - ε) (1 / (ρ * I) + ε))} ⊆ badLog tLo ∪ badLog tHi := by
    intro ω hω
    by_contra hnot
    obtain ⟨hgood_lo, hgood_hi⟩ := not_or.mp hnot
    dsimp only [badLog] at hgood_lo hgood_hi
    rw [Set.mem_ofPred_eq, not_not] at hgood_lo hgood_hi
    have htHi_lt_top : waitProcess w τ tHi ω < ⊤ :=
      (ENNReal.toReal_pos_iff.mp hgood_hi.1).2
    let Eω : ℕ → ℝ := fun t ↦ if t ≤ tHi then waitRealProcess w τ t ω else waitRealProcess w τ tHi ω
    have hEω_mono : Monotone Eω := by
      intro s t hst
      by_cases ht : t ≤ tHi
      · simp only [Eω, ht, hst.trans ht, ↓reduceIte]
        exact ENNReal.toReal_mono ((monotone_waitProcess w τ ω ht).trans_lt htHi_lt_top).ne
          (monotone_waitProcess w τ ω hst)
      · by_cases hs : s ≤ tHi
        · simp only [Eω, hs, ht, ↓reduceIte]
          exact ENNReal.toReal_mono htHi_lt_top.ne (monotone_waitProcess w τ ω hs)
        · simp [Eω, hs, ht]
    have hEω_tLo : Eω tLo = waitRealProcess w τ tLo ω := by simp [Eω, htLo_le_tHi]
    have hEω_tHi : Eω tHi = waitRealProcess w τ tHi ω := by simp [Eω]
    have hlog_lo : Real.log (Eω tLo) ≤ (1 + η) * (ρ * I) * (tLo : ℝ) := by
      rw [hEω_tLo]
      have hdiv := (div_le_iff₀ (Nat.cast_pos.mpr htlo_pos)).mp hgood_lo.2.2.le
      linarith
    have hlog_hi : (1 - η) * (ρ * I) * (tHi : ℝ) ≤ Real.log (Eω tHi) := by
      rw [hEω_tHi]
      have hdiv := (le_div_iff₀ (Nat.cast_pos.mpr hthi_pos)).mp hgood_hi.2.1.le
      linarith
    obtain ⟨hfinE, h1E, h2E⟩ := thresholdRejectionTime_sandwich_at_indices (E := fun t _ ↦ Eω t)
      (ω := ω) hEω_mono hρI hη0 hη1 hα hb_ge (hEω_tLo ▸ hgood_lo.1) (hEω_tHi ▸ hgood_hi.1)
      hlog_lo hlog_hi
    have hle_hi : thresholdRejectionTime (fun t _ ↦ Eω t) α ω ≤ (tHi : WithTop ℕ) := by
      refine thresholdRejectionTime_le_iff.mpr ⟨tHi, le_rfl, ?_⟩
      have h1α_pos : 0 < 1 / α := one_div_pos.mpr hα.1
      have hceil : Real.log (1 / α) / ((1 - η) * (ρ * I)) ≤ (tHi : ℝ) := Nat.le_ceil _
      have hden_sub : 0 < (1 - η) * (ρ * I) := mul_pos (sub_pos.mpr hη1) hρI
      have hb_le : Real.log (1 / α) ≤ Real.log (Eω tHi) := by
        calc Real.log (1 / α)
            = ((1 - η) * (ρ * I)) * (Real.log (1 / α) / ((1 - η) * (ρ * I))) :=
                (mul_div_cancel₀ _ hden_sub.ne').symm
          _ ≤ (1 - η) * (ρ * I) * (tHi : ℝ) := mul_le_mul_of_nonneg_left hceil hden_sub.le
          _ ≤ Real.log (Eω tHi) := hlog_hi
      exact (Real.log_le_log_iff h1α_pos (hEω_tHi ▸ hgood_hi.1)).mp hb_le
    have hT_eq : thresholdRejectionTime (waitRealProcess w τ) α ω =
        thresholdRejectionTime (fun t _ ↦ Eω t) α ω := by
      have hle_orig : thresholdRejectionTime (waitRealProcess w τ) α ω ≤ (tHi : WithTop ℕ) := by
        obtain ⟨s, hst, hs⟩ := thresholdRejectionTime_le_iff.mp hle_hi
        refine thresholdRejectionTime_le_iff.mpr ⟨s, hst, ?_⟩
        simpa only [Eω, hst, ↓reduceIte] using hs
      refine le_antisymm ?_ ?_
      · cases hE : thresholdRejectionTime (fun t _ ↦ Eω t) α ω with
        | top => exact absurd hE hfinE.ne
        | coe u =>
          rw [hE] at hle_hi
          have hu_le_hi : u ≤ tHi := ENat.natCast_le_natCast.mp hle_hi
          obtain ⟨s, hsu, hs⟩ := thresholdRejectionTime_le_iff.mp hE.le
          refine thresholdRejectionTime_le_iff.mpr ⟨s, hsu, ?_⟩
          have hs_hi : s ≤ tHi := hsu.trans hu_le_hi
          simpa only [Eω, hs_hi, ↓reduceIte] using hs
      · cases hW : thresholdRejectionTime (waitRealProcess w τ) α ω with
        | top => exact le_top
        | coe v =>
          rw [hW] at hle_orig
          have hv_le_hi : v ≤ tHi := ENat.natCast_le_natCast.mp hle_orig
          obtain ⟨s, hsv, hs⟩ := thresholdRejectionTime_le_iff.mp hW.le
          refine thresholdRejectionTime_le_iff.mpr ⟨s, hsv, ?_⟩
          have hs_hi : s ≤ tHi := hsv.trans hv_le_hi
          simpa only [Eω, hs_hi, ↓reduceIte] using hs
    rw [Set.mem_ofPred_eq, hT_eq] at hω
    have h1' : 1 / (ρ * I) - ε <
        (((thresholdRejectionTime (fun t _ ↦ Eω t) α ω).untopD 0 : ℕ) : ℝ) / Real.log (1 / α) := by
      have := min_le_left (1 / ((1 + η) * (ρ * I)) - (1 / (ρ * I) - ε))
        ((1 / (ρ * I) + ε) - 1 / ((1 - η) * (ρ * I)))
      linarith
    have h2' :
        (((thresholdRejectionTime (fun t _ ↦ Eω t) α ω).untopD 0 : ℕ) : ℝ) / Real.log (1 / α) <
          1 / (ρ * I) + ε := by
      have := min_le_right (1 / ((1 + η) * (ρ * I)) - (1 / (ρ * I) - ε))
        ((1 / (ρ * I) + ε) - 1 / ((1 - η) * (ρ * I)))
      linarith
    exact hω ⟨hfinE, h1', h2'⟩
  exact (measure_mono hsub).trans (measure_union_le _ _)

end ThresholdRejectionTimes

/-! ### Nested sequential test families, in-probability aggregation, and corollaries -/

section NestedAndCorollaries

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A family of random times `τ : ℕ → Ω → WithTop ℕ` is *nested* if `τ j ω ≤ τ k ω` for all
`1 ≤ j ≤ k` and `ω : Ω`. -/
def IsNestedTestFamily {Ω : Type*} (τ : ℕ → Ω → WithTop ℕ) : Prop :=
  ∀ j k ω, 1 ≤ j → j ≤ k → τ j ω ≤ τ k ω

lemma isNestedTestFamily_def {Ω : Type*} (τ : ℕ → Ω → WithTop ℕ) :
    IsNestedTestFamily τ = (∀ j k ω, 1 ≤ j → j ≤ k → τ j ω ≤ τ k ω) := rfl

@[simp, grind =]
lemma isNestedTestFamily_iff {Ω : Type*} {τ : ℕ → Ω → WithTop ℕ} :
    IsNestedTestFamily τ ↔ ∀ j k ω, 1 ≤ j → j ≤ k → τ j ω ≤ τ k ω := Iff.rfl

/-- Nestedness of `τ` is equivalent to the rejection events `{ω | τ k ω ≤ t}` being antitone in
`k ≥ 1` for every deterministic time `t : ℕ`. -/
theorem isNestedTestFamily_iff_antitone_events {Ω : Type*} {τ : ℕ → Ω → WithTop ℕ} :
    IsNestedTestFamily τ ↔
      ∀ t : ℕ, AntitoneOn (fun k : ℕ ↦ {ω : Ω | τ k ω ≤ (t : WithTop ℕ)}) (Set.Ici 1) := by
  constructor
  · intro hnest t j hj k hk hjk ω hω
    exact (hnest j k ω hj hjk).trans hω
  · intro hanti j k ω hj hjk
    cases h : τ k ω with
    | top => exact le_top
    | coe t => exact hanti t hj (hj.trans hjk) hjk h.le

private noncomputable def nestedLowerIdx (b : ℕ → ℝ) (x : ℝ) : ℕ :=
  sSup {k : ℕ | 1 ≤ k ∧ b k ≤ x}

private noncomputable def nestedUpperIdx (b : ℕ → ℝ) (x : ℝ) : ℕ :=
  nestedLowerIdx b x + 1

private lemma nestedLowerIdx_bddAbove {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) (x : ℝ) :
    BddAbove {k : ℕ | 1 ≤ k ∧ b k ≤ x} := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hb.eventually_gt_atTop x)
  exact ⟨N, fun k hk ↦ not_lt.mp fun hgt ↦ (not_lt_of_ge hk.2) (hN k hgt.le)⟩

private lemma nestedLowerIdx_mem {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) {x : ℝ}
    (hx : b 1 ≤ x) : nestedLowerIdx b x ∈ {k : ℕ | 1 ≤ k ∧ b k ≤ x} :=
  Nat.sSup_mem ⟨1, le_rfl, hx⟩ (nestedLowerIdx_bddAbove hb x)

private lemma nestedUpperIdx_gt {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) {x : ℝ} :
    x < b (nestedUpperIdx b x) := by
  by_contra! hle
  have hmem : nestedUpperIdx b x ∈ {k : ℕ | 1 ≤ k ∧ b k ≤ x} :=
    ⟨Nat.le_add_left 1 _, hle⟩
  have hle_sup : nestedLowerIdx b x + 1 ≤ nestedLowerIdx b x :=
    le_csSup (nestedLowerIdx_bddAbove hb x) hmem
  exact Nat.not_succ_le_self _ hle_sup

private lemma tendsto_nestedLowerIdx {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) :
    Tendsto (nestedLowerIdx b) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  let N := max M 1
  let B := max (b 1) ((Finset.Icc 1 N).sup' ⟨1, Finset.left_mem_Icc.mpr (le_max_right M 1)⟩ b)
  filter_upwards [eventually_ge_atTop B] with x hx
  have hN_mem : N ∈ {k : ℕ | 1 ≤ k ∧ b k ≤ x} := by
    refine ⟨le_max_right M 1, ?_⟩
    have hle_sup : b N ≤
        (Finset.Icc 1 N).sup' ⟨1, Finset.left_mem_Icc.mpr (le_max_right M 1)⟩ b :=
      Finset.le_sup' b (Finset.right_mem_Icc.mpr (le_max_right M 1))
    exact hle_sup.trans ((le_max_right _ _).trans hx)
  exact (le_max_left M 1).trans (le_csSup (nestedLowerIdx_bddAbove hb x) hN_mem)

private lemma tendsto_nestedUpperIdx {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) :
    Tendsto (nestedUpperIdx b) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  filter_upwards [(tendsto_nestedLowerIdx hb).eventually_ge_atTop M] with x hx
  dsimp only [nestedUpperIdx]
  omega

/-- **In-probability WAIT aggregation for nested test families**: if `τ` is a pathwise nested
test family achieving `HasInProbRate Q (logLevel α) I τ` (`0 < I`), `logLevel α` is nondecreasing
on `{k | 1 ≤ k}` and diverges to `+∞`, and
`HasProfileExponent (weightProfileENNReal (logLevel α) w) ρ` holds with `ρ ∈ [0, 1]`, then
`HasLogGrowthInProb Q (waitProcess w τ) (ρ * I)`. -/
theorem waitProcess_hasLogGrowthInProb_of_nested {Q : Measure Ω}
    {α w : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ} {I ρ : ℝ}
    (hnest : IsNestedTestFamily τ) (hI : 0 < I)
    (hb_mono : MonotoneOn (logLevel α) (Set.Ici 1))
    (hb_top : Tendsto (logLevel α) atTop atTop)
    (hρ_mem : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hρ : HasProfileExponent (weightProfileENNReal (logLevel α) w) ρ)
    (hrate : HasInProbRate Q (logLevel α) I τ) :
    HasLogGrowthInProb Q (waitProcess w τ) (ρ * I) := by
  rw [hasLogGrowthInProb_iff_toReal]
  intro η hη
  have hρI_nn : 0 ≤ ρ * I := mul_nonneg hρ_mem.1 hI.le
  let ε : ℝ := min (1 / 2) (η / (6 * (ρ * I + 1)))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hη (by positivity))
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_le : ε ≤ η / (6 * (ρ * I + 1)) := min_le_right _ _
  have h12 : (1 : ℝ) / 2 ≤ 1 - ε := by linarith [min_le_left (1 / 2) (η / (6 * (ρ * I + 1)))]
  have hε_prod : ε * (ρ * I) ≤ η / 6 := by
    have hmul : ε * (6 * (ρ * I + 1)) ≤ η := (le_div_iff₀ (by positivity)).mp hε_le
    nlinarith [hε0.le]
  have hlo_gap : 0 < (ρ * I) / (1 + ε) - (ρ * I - η / 2) := by
    have hdiff : ρ * I - (ρ * I) / (1 + ε) ≤ η / 6 := by
      have h1 : ρ * I - (ρ * I) / (1 + ε) = ε * (ρ * I) / (1 + ε) := by
        field_simp [(show (0 : ℝ) < 1 + ε by linarith).ne']; ring
      rw [h1, div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg hε0.le hρI_nn]
    linarith
  have hhi_gap : 0 < (ρ * I + η / 2) - (ρ * I) / (1 - ε) := by
    have hdiff : (ρ * I) / (1 - ε) - ρ * I ≤ η / 3 := by
      have h1 : (ρ * I) / (1 - ε) - ρ * I = ε * (ρ * I) / (1 - ε) := by
        field_simp [(show (0 : ℝ) < 1 - ε by linarith).ne']; ring
      rw [h1, div_le_iff₀ (by linarith)]
      have hmul_rhs : η / 6 ≤ (η / 3) * (1 - ε) := by nlinarith [h12, hη.le]
      exact hε_prod.trans hmul_rhs
    linarith [hdiff, half_pos hη]
  let xMinus : ℕ → ℝ := fun t ↦ I * (t : ℝ) / (1 + ε)
  let xPlus : ℕ → ℝ := fun t ↦ I * (t : ℝ) / (1 - ε)
  have hxMinus_top : Tendsto xMinus atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hI).atTop_div_const (by linarith)
  have hxPlus_top : Tendsto xPlus atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hI).atTop_div_const (by linarith)
  let kMinus : ℕ → ℕ := fun t ↦ nestedLowerIdx (logLevel α) (xMinus t)
  let kPlus : ℕ → ℕ := fun t ↦ nestedUpperIdx (logLevel α) (xPlus t)
  have hkMinus_top : Tendsto kMinus atTop atTop :=
    (tendsto_nestedLowerIdx hb_top).comp hxMinus_top
  have hkPlus_top : Tendsto kPlus atTop atTop :=
    (tendsto_nestedUpperIdx hb_top).comp hxPlus_top
  let badTest : ℕ → Set Ω := fun k ↦ {ω | ¬ (τ k ω < ⊤ ∧
    (((τ k ω).untopD 0 : ℕ) : ℝ) / logLevel α k ∈ Set.Ioo (1 / I - ε / I) (1 / I + ε / I))}
  have hbad_lim : Tendsto (fun k : ℕ ↦ Q (badTest k)) atTop (𝓝 0) :=
    hrate (ε / I) (div_pos hε0 hI)
  have hsum_lim : Tendsto (fun t : ℕ ↦ Q (badTest (kMinus t)) + Q (badTest (kPlus t)))
      atTop (𝓝 0) := by
    have h00 : (0 : ℝ≥0∞) + 0 = 0 := add_zero 0
    rw [← h00]
    exact (hbad_lim.comp hkMinus_top).add (hbad_lim.comp hkPlus_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  obtain ⟨hW_pos, hW_lim⟩ := hasProfileExponent_iff_toReal.mp hρ
  have hW_scaled_lo : Tendsto (fun t : ℕ ↦
      Real.log (weightProfileENNReal (logLevel α) w (xMinus t)).toReal / (t : ℝ))
      atTop (𝓝 ((ρ * I) / (1 + ε))) := by
    have hmul := (hW_lim.comp hxMinus_top).const_mul (I / (1 + ε))
    have hval : (I / (1 + ε)) * ρ = (ρ * I) / (1 + ε) := by ring
    rw [hval] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
    simp only [Function.comp_apply, xMinus]
    field_simp [ht_pos.ne', hI.ne', (show (0 : ℝ) < 1 + ε by linarith).ne']
  have hW_scaled_hi : Tendsto (fun t : ℕ ↦
      Real.log (weightProfileENNReal (logLevel α) w (xPlus t)).toReal / (t : ℝ))
      atTop (𝓝 ((ρ * I) / (1 - ε))) := by
    have hmul := (hW_lim.comp hxPlus_top).const_mul (I / (1 - ε))
    have hval : (I / (1 - ε)) * ρ = (ρ * I) / (1 - ε) := by ring
    rw [hval] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
    simp only [Function.comp_apply, xPlus]
    field_simp [ht_pos.ne', hI.ne', (show (0 : ℝ) < 1 - ε by linarith).ne']
  have hfin_set (x : ℝ) : {k : ℕ | 1 ≤ k ∧ logLevel α k ≤ x}.Finite := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hb_top.eventually_gt_atTop x)
    exact (Set.finite_Iio N).subset fun k hk ↦ not_le.mp fun hkn ↦ (not_lt_of_ge hk.2) (hN k hkn)
  filter_upwards [eventually_gt_atTop 0,
    hxMinus_top.eventually_ge_atTop (logLevel α 1),
    hxPlus_top.eventually_ge_atTop (logLevel α 1),
    hxMinus_top.eventually hW_pos,
    hxPlus_top.eventually hW_pos,
    hW_scaled_lo.eventually (isOpen_Ioi.mem_nhds (by linarith : ρ * I - η / 2 < (ρ * I) / (1 + ε))),
    hW_scaled_hi.eventually (isOpen_Iio.mem_nhds (by linarith : (ρ * I) / (1 - ε) < ρ * I + η / 2)),
    hkMinus_top.eventually (hb_top.eventually_gt_atTop (0 : ℝ)),
    hkPlus_top.eventually (hb_top.eventually_gt_atTop (0 : ℝ))] with
      t ht hx1 hx2 hWlo_pos hWhi_pos hlog_lo hlog_hi hb1_pos hb2_pos
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hWPlus_lt_top : weightProfileENNReal (logLevel α) w (xPlus t) < ⊤ :=
    weightProfileENNReal_lt_top_of_finite (hfin_set (xPlus t))
  have hsub : {ω | ¬ (0 < (waitProcess w τ t ω).toReal ∧
      Real.log (waitProcess w τ t ω).toReal / (t : ℝ) ∈ Set.Ioo (ρ * I - η) (ρ * I + η))} ⊆
      badTest (kMinus t) ∪ badTest (kPlus t) := by
    intro ω hω
    by_contra hnot
    obtain ⟨hgood1, hgood2⟩ := not_or.mp hnot
    dsimp only [badTest] at hgood1 hgood2
    rw [Set.mem_ofPred_eq, not_not] at hgood1 hgood2
    have hmem1 := nestedLowerIdx_mem hb_top hx1
    have hmem2 := nestedLowerIdx_mem hb_top hx2
    have hτ1_le : τ (kMinus t) ω ≤ (t : WithTop ℕ) := by
      cases h1 : τ (kMinus t) ω with
      | top => exact absurd h1 hgood1.1.ne
      | coe n =>
        rw [h1, WithTop.untopD_coe] at hgood1
        have hhi1 : (n : ℝ) ≤ (1 + ε) / I * logLevel α (kMinus t) := by
          have := (div_lt_iff₀ hb1_pos).mp hgood1.2.2
          calc (n : ℝ) ≤ (1 / I + ε / I) * logLevel α (kMinus t) := this.le
            _ = (1 + ε) / I * logLevel α (kMinus t) := by ring
        have hnt_r : (n : ℝ) ≤ (t : ℝ) := by
          calc (n : ℝ) ≤ (1 + ε) / I * logLevel α (kMinus t) := hhi1
            _ ≤ (1 + ε) / I * xMinus t := mul_le_mul_of_nonneg_left hmem1.2 (by positivity)
            _ = (t : ℝ) := by
                dsimp only [xMinus]; field_simp [hI.ne', (show (0 : ℝ) < 1 + ε by linarith).ne']
        rw [ENat.some_eq_natCast, Nat.cast_le]
        exact Nat.cast_le.mp hnt_r
    have hτ2_not_le : ¬ (τ (kPlus t) ω ≤ (t : WithTop ℕ)) := by
      cases h2 : τ (kPlus t) ω with
      | top => simp
      | coe n =>
        rw [h2, WithTop.untopD_coe] at hgood2
        have hlo2 : (1 - ε) / I * logLevel α (kPlus t) < (n : ℝ) := by
          have := (lt_div_iff₀ hb2_pos).mp hgood2.2.1
          calc (1 - ε) / I * logLevel α (kPlus t)
              = (1 / I - ε / I) * logLevel α (kPlus t) := by ring
            _ < (n : ℝ) := this
        have hx2_lt : xPlus t < logLevel α (kPlus t) := nestedUpperIdx_gt hb_top
        have htn_r : (t : ℝ) < (n : ℝ) := by
          calc (t : ℝ) = (1 - ε) / I * xPlus t := by
                dsimp only [xPlus]; field_simp [hI.ne', (show (0 : ℝ) < 1 - ε by linarith).ne']
            _ < (1 - ε) / I * logLevel α (kPlus t) :=
                mul_lt_mul_of_pos_left hx2_lt (by positivity)
            _ < (n : ℝ) := hlo2
        rw [ENat.some_eq_natCast, Nat.cast_le, not_le]
        exact Nat.cast_lt.mp htn_r
    have hW_le_M : weightProfileENNReal (logLevel α) w (xMinus t) ≤ waitProcess w τ t ω :=
      weightProfileENNReal_le_waitProcess_of_nested (K := kMinus t)
        (fun k hk1 hbk ↦ le_csSup (nestedLowerIdx_bddAbove hb_top (xMinus t)) ⟨hk1, hbk⟩)
        (fun j hj1 hjk ↦ (hnest j (kMinus t) ω hj1 hjk).trans hτ1_le)
    have hM_le_W : waitProcess w τ t ω ≤ weightProfileENNReal (logLevel α) w (xPlus t) := by
      refine waitProcess_le_weightProfileENNReal_of_nested (K := kPlus t)
        (fun k hk hk1 hτk ↦ hτ2_not_le ((hnest (kPlus t) k ω (Nat.le_add_left 1 _) hk).trans hτk))
        (fun k hk1 hlt ↦ ?_)
      have hle_lo : k ≤ nestedLowerIdx (logLevel α) (xPlus t) := by
        dsimp only [kPlus, nestedUpperIdx] at hlt; omega
      exact (hb_mono hk1 hmem2.1 hle_lo).trans hmem2.2
    have hM_lt_top : waitProcess w τ t ω < ⊤ := hM_le_W.trans_lt hWPlus_lt_top
    have hWlo_lt_top : weightProfileENNReal (logLevel α) w (xMinus t) < ⊤ :=
      hW_le_M.trans_lt hM_lt_top
    have htoReal_lo : (weightProfileENNReal (logLevel α) w (xMinus t)).toReal ≤
        (waitProcess w τ t ω).toReal :=
      ENNReal.toReal_mono hM_lt_top.ne hW_le_M
    have htoReal_hi : (waitProcess w τ t ω).toReal ≤
        (weightProfileENNReal (logLevel α) w (xPlus t)).toReal :=
      ENNReal.toReal_mono hWPlus_lt_top.ne hM_le_W
    have hM_pos : 0 < (waitProcess w τ t ω).toReal := hWlo_pos.trans_le htoReal_lo
    have hlog_M_lo : ρ * I - η < Real.log (waitProcess w τ t ω).toReal / (t : ℝ) := by
      have h1 : Real.log (weightProfileENNReal (logLevel α) w (xMinus t)).toReal ≤
          Real.log (waitProcess w τ t ω).toReal := Real.log_le_log hWlo_pos htoReal_lo
      have h2 := div_le_div_of_nonneg_right h1 ht_pos.le
      linarith [hlog_lo, half_pos hη]
    have hlog_M_hi : Real.log (waitProcess w τ t ω).toReal / (t : ℝ) < ρ * I + η := by
      have h1 : Real.log (waitProcess w τ t ω).toReal ≤
          Real.log (weightProfileENNReal (logLevel α) w (xPlus t)).toReal :=
        Real.log_le_log hM_pos htoReal_hi
      have h2 := div_le_div_of_nonneg_right h1 ht_pos.le
      linarith [hlog_hi, half_pos hη]
    exact hω ⟨hM_pos, hlog_M_lo, hlog_M_hi⟩
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- **In-probability WAIT aggregation under `L¹(Q)`-optimality**: for a nested test family
satisfying `HasL1Rate Q (logLevel α) I τ`, `HasLogGrowthInProb Q (waitProcess w τ) (ρ * I)` holds.
-/
theorem waitProcess_hasLogGrowthInProb_of_nested_L1 {Q : Measure Ω} [IsFiniteMeasure Q]
    {α w : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ} {I ρ : ℝ}
    (hnest : IsNestedTestFamily τ) (hI : 0 < I)
    (hb_mono : MonotoneOn (logLevel α) (Set.Ici 1))
    (hb_top : Tendsto (logLevel α) atTop atTop)
    (hρ_mem : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hρ : HasProfileExponent (weightProfileENNReal (logLevel α) w) ρ)
    (hL1 : HasL1Rate Q (logLevel α) I τ) :
    HasLogGrowthInProb Q (waitProcess w τ) (ρ * I) :=
  waitProcess_hasLogGrowthInProb_of_nested hnest hI hb_mono hb_top hρ_mem hρ
    (hL1.hasInProbRate (hb_top.eventually_gt_atTop 0))

/-- **In-probability WAIT aggregation under expectation optimality and vanishing normalized
variance**: for a nested test family satisfying `HasExpectationRate Q (logLevel α) I τ` and
vanishing normalized variance, `HasLogGrowthInProb Q (waitProcess w τ) (ρ * I)` holds. -/
theorem waitProcess_hasLogGrowthInProb_of_nested_variance {Q : Measure Ω} [IsProbabilityMeasure Q]
    {α w : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ} {I ρ : ℝ}
    (hnest : IsNestedTestFamily τ) (hI : 0 < I)
    (hb_mono : MonotoneOn (logLevel α) (Set.Ici 1))
    (hb_top : Tendsto (logLevel α) atTop atTop)
    (hρ_mem : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hρ : HasProfileExponent (weightProfileENNReal (logLevel α) w) ρ)
    (hexp : HasExpectationRate Q (logLevel α) I τ)
    (hL2 : ∀ᶠ k in atTop, MemLp (fun ω ↦ (((τ k ω).untopD 0 : ℕ) : ℝ)) 2 Q)
    (hvar : Tendsto (fun k : ℕ ↦
      variance (fun ω ↦ (((τ k ω).untopD 0 : ℕ) : ℝ)) Q / (logLevel α k) ^ 2) atTop (𝓝 0)) :
    HasLogGrowthInProb Q (waitProcess w τ) (ρ * I) :=
  waitProcess_hasLogGrowthInProb_of_nested hnest hI hb_mono hb_top hρ_mem hρ
    (hasInProbRate_of_hasExpectationRate_variance hexp hL2 hvar (hb_top.eventually_gt_atTop 0))

/-- **Borel–Cantelli corollary for summable deviations**: if `0 < I`, `0 < b k` eventually, and
for every rational `ε ∈ (0, 1)` the tail deviation probabilities
`Q {ω | ¬ (τ k ω < ⊤ ∧ |(((τ k ω).untopD 0 : ℕ) : ℝ) / b k - 1 / I| ≤ (ε : ℝ) / I)}` are
summable over `k ≥ 1`, then `HasAlmostSureRate Q b I τ`. -/
theorem hasAlmostSureRate_of_summable_deviations {Q : Measure Ω} [IsFiniteMeasure Q]
    {b : ℕ → ℝ} {I : ℝ} {τ : ℕ → Ω → WithTop ℕ} (hI : 0 < I) (hb : ∀ᶠ k in atTop, 0 < b k)
    (hsum : ∀ ε : ℚ, (0 : ℝ) < ε → (ε : ℝ) < 1 →
      (∑' k : ℕ, if 1 ≤ k then
        Q {ω | ¬ (τ k ω < ⊤ ∧
          |(((τ k ω).untopD 0 : ℕ) : ℝ) / b k - 1 / I| ≤ (ε : ℝ) / I)} else 0) < ⊤) :
    HasAlmostSureRate Q b I τ := by
  rw [hasAlmostSureRate_iff_eventually_lt_top_tendsto hI hb]
  let S : Set ℚ := {ε : ℚ | (0 : ℝ) < ε ∧ (ε : ℝ) < 1}
  have hS_count : S.Countable := Set.to_countable S
  have hae_q (ε : ℚ) (hε : ε ∈ S) : ∀ᵐ ω ∂Q, ∀ᶠ k : ℕ in atTop,
      τ k ω < ⊤ ∧ |(((τ k ω).untopD 0 : ℕ) : ℝ) / b k - 1 / I| ≤ (ε : ℝ) / I := by
    let A : ℕ → Set Ω := fun k ↦
      {ω | ¬ (τ k ω < ⊤ ∧ |(((τ k ω).untopD 0 : ℕ) : ℝ) / b k - 1 / I| ≤ (ε : ℝ) / I)}
    have htsum_ne : (∑' k : ℕ, Q (A k)) ≠ ⊤ := by
      have hsplit : (∑' k : ℕ, Q (A k)) ≤
          Q (A 0) + ∑' k : ℕ, if 1 ≤ k then Q (A k) else 0 := by
        calc ∑' k : ℕ, Q (A k)
            ≤ ∑' k : ℕ, ((if k = 0 then Q (A 0) else 0) +
                if 1 ≤ k then Q (A k) else 0) := by
              refine tsum_le_tsum fun k ↦ ?_
              cases k with
              | zero => simp
              | succ n => simp
          _ = (∑' k : ℕ, if k = 0 then Q (A 0) else 0) +
                (∑' k : ℕ, if 1 ≤ k then Q (A k) else 0) := tsum_add
          _ = Q (A 0) + ∑' k : ℕ, if 1 ≤ k then Q (A k) else 0 := by rw [tsum_ite_eq]
      exact (hsplit.trans_lt (ENNReal.add_lt_top.mpr ⟨measure_lt_top Q _, hsum ε hε.1 hε.2⟩)).ne
    have hbc : Q (limsup A atTop) = 0 := measure_limsup_atTop_eq_zero htsum_ne
    rw [measure_eq_zero_iff_ae_notMem] at hbc
    filter_upwards [hbc] with ω hω
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
      exists_prop, not_forall, not_exists, not_and] at hω
    obtain ⟨N, hN⟩ := hω
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have hnot_mem : ω ∉ A k := hN k hk
    exact not_not.mp hnot_mem
  have hall_q : ∀ᵐ ω ∂Q, ∀ ε ∈ S, ∀ᶠ k : ℕ in atTop,
      τ k ω < ⊤ ∧ |(((τ k ω).untopD 0 : ℕ) : ℝ) / b k - 1 / I| ≤ (ε : ℝ) / I :=
    (ae_ball_iff hS_count).mpr hae_q
  filter_upwards [hall_q] with ω hω
  have h12_mem : ((1 / 2 : ℚ)) ∈ S := by simp [S]; norm_num
  refine ⟨(hω (1 / 2) h12_mem).mono fun _ h ↦ h.1, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn (lt_min (zero_lt_one (α := ℝ)) (mul_pos hη hI))
  have hqS : q ∈ S := ⟨by exact_mod_cast hq0,
    (by exact_mod_cast hq1 : (q : ℝ) < min 1 (η * I)).trans_le (min_le_left _ _)⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω q hqS)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
  have hq_lt : (q : ℝ) / I < η := by
    rw [div_lt_iff₀ hI]
    exact (by exact_mod_cast hq1 : (q : ℝ) < min 1 (η * I)).trans_le (min_le_right _ _)
  exact (hN k hk).2.trans_lt hq_lt

end NestedAndCorollaries

end Papers.arxiv_2605_12720
