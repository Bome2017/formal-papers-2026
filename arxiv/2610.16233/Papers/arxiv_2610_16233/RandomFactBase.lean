module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gengze Xu, Anxin Guo, Yifei Hu, Xiangyu Wu,
   Yong Liu, Ziqiao Wang, "Learning Rules, Memorizing Facts: An Information-Theoretic View of
   Hallucination", arXiv:2610.16233 (v1), https://arxiv.org/abs/2610.16233v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2610_16233.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Stirling
import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Threshold Classification, Set-Counting Formulas, and Finite Score-Information Bounds

This module formalizes threshold-based factuality classification (`acceptAtThreshold`), recall
(`factRecall`), false-positive hallucination rate (`falsePositiveRate`), accepted claim sets
(`acceptedSet`), accepted precision (`acceptedPrecision`), exact set-counting formulas and
perfect-recall containment, the zero-information indistinguishability remark, uniform-in-$N$
Stirling bounds, and the finite-$(N, n)$ score-information inequality for *Learning Rules,
Memorizing Facts: An Information-Theoretic View of Hallucination* (`arXiv:2610.16233v1`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16233.acceptAtThreshold`, `Papers.arxiv_2610_16233.factRecall`,
  `Papers.arxiv_2610_16233.falsePositiveRate`, `Papers.arxiv_2610_16233.acceptedSet`,
  `Papers.arxiv_2610_16233.acceptedPrecision`:
  threshold acceptance decision $A_\tau = \mathbf{1}\{T \ge \tau\}$, fact recall
  $\alpha_\tau = \mathbb P(T \ge \tau \mid U = 1)$, false-positive hallucination rate
  $\beta_\tau = \mathbb P(T \ge \tau \mid U = 0)$, accepted claim set
  $\widehat K_\tau = \{j : T_j \ge \tau\}$, and accepted precision
  $\mathbb P(U = 1 \mid T \ge \tau)$.
* `Papers.arxiv_2610_16233.factRecall_randomFact_eq_integral_card_inter`,
  `Papers.arxiv_2610_16233.falsePositiveRate_randomFact_eq_integral_card_sdiff`,
  `Papers.arxiv_2610_16233.subset_acceptedSet_ae_of_factRecall_eq_one`,
  `Papers.arxiv_2610_16233.integral_card_acceptedSet_eq_of_perfect_recall`:
  exact set-counting formulas for recall, false-positive rate, and perfect-recall containment
  $K \subseteq \widehat K_\tau$ a.s.
* `Papers.arxiv_2610_16233.factRecall_eq_falsePositiveRate_of_mutualInfoRV_eq_zero`:
  zero selector mutual information forces $\alpha_\tau = \beta_\tau$ for all thresholds $\tau$.
* `Papers.arxiv_2610_16233.mul_binEntropy_sub_log_choose_le`,
  `Papers.arxiv_2610_16233.tendsto_mul_binEntropy_sub_log_choose_div`:
  uniform-in-$N$ Stirling bound $N h(n/N) - \log\binom{N}{n} \le \frac{1}{2}\log n + 2$ and
  vanishing normalized correction $(N h(\rho) - \log\binom{N}{n}) / n \to 0$.
* `Papers.arxiv_2610_16233.sum_toReal_mutualInfoRV_coord_le_mutualInfoRV`,
  `Papers.arxiv_2610_16233.klDiv_bernoulliProb_le_randomFact_budget`:
  coordinate-sum entropy subadditivity and non-asymptotic score-information inequality.

## Source correspondence

* `CMI_framework.tex`: threshold recall/FPR and indistinguishability remark.
* `Appendix.tex` (Lines 354–441, 583–640): Stirling and
  subadditivity proof of Theorem 3.3 and perfect-recall set-counting lemmas.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology
open InformationTheory hiding condMutualInfoRVReal condMutualInfoRVReal_comm
  condMutualInfoRVReal_nonneg condMutualInfoRVReal_eq_zero_iff

namespace Papers.arxiv_2610_16233

/-! ### 1. Threshold acceptance, recall, false-positive rate, and accepted sets -/

section ThresholdClassification

/-- Threshold acceptance indicator $\mathbf{1}\{t \ge \tau\}$ as a `Bool`. -/
@[nolint defsWithUnderscore]
noncomputable def acceptAtThreshold (τ t : ℝ) : Bool := decide (τ ≤ t)

/-- Definitional unfolding of `acceptAtThreshold`. -/
theorem acceptAtThreshold_def (τ t : ℝ) : acceptAtThreshold τ t = decide (τ ≤ t) := by rfl

/-- Acceptance holds iff `τ ≤ t`. -/
@[simp, grind =]
theorem acceptAtThreshold_eq_true (τ t : ℝ) : acceptAtThreshold τ t = true ↔ τ ≤ t := by
  simp [acceptAtThreshold_def]

/-- Rejection holds iff `t < τ`. -/
@[simp, grind =]
theorem acceptAtThreshold_eq_false (τ t : ℝ) : acceptAtThreshold τ t = false ↔ t < τ := by
  simp [acceptAtThreshold_def]

/-- Measurability of `acceptAtThreshold τ : ℝ → Bool`. -/
@[fun_prop]
theorem measurable_acceptAtThreshold (τ : ℝ) : Measurable (acceptAtThreshold τ) := by
  refine measurable_to_bool ?_
  have hpre : acceptAtThreshold τ ⁻¹' {true} = Set.Ici τ := by ext t; simp
  rw [hpre]
  exact measurableSet_Ici

/-- Preimage of `{true}` under `acceptAtThreshold τ ∘ T` equals `{ω | τ ≤ T ω}`. -/
theorem preimage_acceptAtThreshold_true {Ω : Type*} (τ : ℝ) (T : Ω → ℝ) :
    (acceptAtThreshold τ ∘ T) ⁻¹' ({true} : Set Bool) = {ω | τ ≤ T ω} := by
  ext ω; simp

section RecallAndFPR

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional fact recall $\alpha_\tau = \mathbb P(T \ge \tau \mid U = \mathrm{true})$. -/
@[nolint defsWithUnderscore]
noncomputable def factRecall (U : Ω → Bool) (T : Ω → ℝ) (P : Measure Ω) (τ : ℝ) : ℝ :=
  (P[|U ⁻¹' {true}]).real {ω | τ ≤ T ω}

/-- Definitional unfolding of `factRecall`. -/
theorem factRecall_def (U : Ω → Bool) (T : Ω → ℝ) (P : Measure Ω) (τ : ℝ) :
    factRecall U T P τ = (P[|U ⁻¹' {true}]).real {ω | τ ≤ T ω} := by rfl

/-- Conditional false-positive hallucination rate
$\beta_\tau = \mathbb P(T \ge \tau \mid U = \mathrm{false})$. -/
@[nolint defsWithUnderscore]
noncomputable def falsePositiveRate (U : Ω → Bool) (T : Ω → ℝ) (P : Measure Ω) (τ : ℝ) : ℝ :=
  (P[|U ⁻¹' {false}]).real {ω | τ ≤ T ω}

/-- Definitional unfolding of `falsePositiveRate`. -/
theorem falsePositiveRate_def (U : Ω → Bool) (T : Ω → ℝ) (P : Measure Ω) (τ : ℝ) :
    falsePositiveRate U T P τ = (P[|U ⁻¹' {false}]).real {ω | τ ≤ T ω} := by rfl

/-- Conditional precision $\mathbb P(U = \mathrm{true} \mid T \ge \tau)$ of accepted claims. -/
@[nolint defsWithUnderscore]
noncomputable def acceptedPrecision (U : Ω → Bool) (T : Ω → ℝ) (P : Measure Ω) (τ : ℝ) : ℝ :=
  (P[|T ⁻¹' Set.Ici τ]).real (U ⁻¹' {true})

/-- Definitional unfolding of `acceptedPrecision`. -/
theorem acceptedPrecision_def (U : Ω → Bool) (T : Ω → ℝ) (P : Measure Ω) (τ : ℝ) :
    acceptedPrecision U T P τ = (P[|T ⁻¹' Set.Ici τ]).real (U ⁻¹' {true}) := by rfl

/-- `factRecall` lies in `[0, 1]` on any probability space. -/
theorem factRecall_mem_Icc {U : Ω → Bool} {T : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (τ : ℝ) : factRecall U T P τ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [factRecall_def]
  by_cases h0 : P (U ⁻¹' {true}) = 0
  · have hcond : P[|U ⁻¹' {true}] = 0 := by simp [ProbabilityTheory.cond, h0]
    simp [hcond]
  · have : IsProbabilityMeasure (P[|U ⁻¹' {true}]) := cond_isProbabilityMeasure h0
    exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- `falsePositiveRate` lies in `[0, 1]` on any probability space. -/
theorem falsePositiveRate_mem_Icc {U : Ω → Bool} {T : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (τ : ℝ) :
    falsePositiveRate U T P τ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [falsePositiveRate_def]
  by_cases h0 : P (U ⁻¹' {false}) = 0
  · have hcond : P[|U ⁻¹' {false}] = 0 := by simp [ProbabilityTheory.cond, h0]
    simp [hcond]
  · have : IsProbabilityMeasure (P[|U ⁻¹' {false}]) := cond_isProbabilityMeasure h0
    exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Ratio formula for `factRecall`. -/
theorem factRecall_eq_div {U : Ω → Bool} {T : Ω → ℝ} {P : Measure Ω}
    (hU : Measurable U) (τ : ℝ) :
    factRecall U T P τ =
      P.real (U ⁻¹' {true} ∩ {ω | τ ≤ T ω}) / P.real (U ⁻¹' {true}) := by
  rw [factRecall_def, Measure.real,
    cond_apply (hU (measurableSet_singleton true)) P {ω | τ ≤ T ω},
    ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm, ← div_eq_mul_inv]
  rfl

/-- Ratio formula for `falsePositiveRate`. -/
theorem falsePositiveRate_eq_div {U : Ω → Bool} {T : Ω → ℝ} {P : Measure Ω}
    (hU : Measurable U) (τ : ℝ) :
    falsePositiveRate U T P τ =
      P.real (U ⁻¹' {false} ∩ {ω | τ ≤ T ω}) / P.real (U ⁻¹' {false}) := by
  rw [falsePositiveRate_def, Measure.real,
    cond_apply (hU (measurableSet_singleton false)) P {ω | τ ≤ T ω},
    ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm, ← div_eq_mul_inv]
  rfl

/-- Ratio formula for `acceptedPrecision`. -/
theorem acceptedPrecision_eq_div {U : Ω → Bool} {T : Ω → ℝ} {P : Measure Ω}
    (hT : Measurable T) (τ : ℝ) :
    acceptedPrecision U T P τ =
      P.real (T ⁻¹' Set.Ici τ ∩ U ⁻¹' {true}) / P.real (T ⁻¹' Set.Ici τ) := by
  rw [acceptedPrecision_def, Measure.real,
    cond_apply (hT measurableSet_Ici) P (U ⁻¹' {true}),
    ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm, ← div_eq_mul_inv]
  rfl

lemma condDistrib_bool_eq_map_cond {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E]
    {V : Ω → E} {U : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hV : Measurable V) (hU : Measurable U) {b : Bool} (hb : P (U ⁻¹' {b}) ≠ 0) :
    condDistrib V U P b = (P[|U ⁻¹' {b}]).map V := by
  classical
  let fη : Bool → Measure E := fun i ↦
    if P (U ⁻¹' {i}) ≠ 0 then (P[|U ⁻¹' {i}]).map V else P.map V
  let η : Kernel Bool E := Kernel.ofFunOfCountable fη
  have hη_app (i : Bool) : η i = fη i := rfl
  have : IsMarkovKernel η := by
    refine ⟨fun i ↦ ?_⟩
    rw [hη_app]; dsimp only [fη]
    split_ifs with hi
    · have : IsProbabilityMeasure (P[|U ⁻¹' {i}]) := cond_isProbabilityMeasure hi
      exact (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
    · exact (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  have hcomp : P.map U ⊗ₘ η = P.map (fun ω ↦ (U ω, V ω)) := by
    ext s hs
    rw [Measure.compProd_apply hs, lintegral_fintype, Measure.map_apply (hU.prodMk hV) hs]
    have hpart : ((fun ω ↦ (U ω, V ω)) ⁻¹' s) =
        ⋃ i : Bool, (U ⁻¹' {i}) ∩ (V ⁻¹' (Prod.mk i ⁻¹' s)) := by
      ext ω; simp
    rw [hpart, measure_iUnion (fun i j hij ↦ Disjoint.mono inf_le_left inf_le_left
      (Disjoint.preimage U (disjoint_singleton.mpr hij)))
      (fun i ↦ (hU (measurableSet_singleton i)).inter (hV (measurable_prodMk_left hs))),
      tsum_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.map_apply hU (measurableSet_singleton i)]
    by_cases hi : P (U ⁻¹' {i}) = 0
    · have h0 : P (U ⁻¹' {i} ∩ V ⁻¹' (Prod.mk i ⁻¹' s)) = 0 :=
        measure_mono_null inter_subset_left hi
      rw [hi, mul_zero, h0]
    · rw [hη_app]; dsimp only [fη]; rw [ite_eq_left hi,
        Measure.map_apply hV (measurable_prodMk_left hs),
        cond_apply (hU (measurableSet_singleton i)),
        mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hi (measure_ne_top P _), one_mul]
  have hae := condDistrib_ae_eq_of_measure_eq_compProd hU.aemeasurable hV.aemeasurable hcomp.symm
  have hpos : (P.map U) {b} ≠ 0 := by rwa [Measure.map_apply hU (measurableSet_singleton b)]
  have hmem : condDistrib V U P b = η b := by
    by_contra hnot
    exact hpos (measure_mono_null (singleton_subset_iff.mpr hnot) hae)
  rw [hmem, hη_app]; dsimp only [fη]; exact ite_eq_left hb

/-- When `P (U ⁻¹' {true}) ≠ 0`, `factRecall U T P τ` equals
`(condDistrib T U P true).real (Set.Ici τ)`. -/
theorem factRecall_eq_condDistrib {U : Ω → Bool} {T : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : Measurable U) (hT : Measurable T)
    (hpos : P (U ⁻¹' {true}) ≠ 0) (τ : ℝ) :
    factRecall U T P τ = (condDistrib T U P true).real (Set.Ici τ) := by
  rw [factRecall_def, condDistrib_bool_eq_map_cond hT hU hpos,
    map_measureReal_apply hT measurableSet_Ici]
  rfl

/-- When `P (U ⁻¹' {false}) ≠ 0`, `falsePositiveRate U T P τ` equals
`(condDistrib T U P false).real (Set.Ici τ)`. -/
theorem falsePositiveRate_eq_condDistrib {U : Ω → Bool} {T : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : Measurable U) (hT : Measurable T)
    (hpos : P (U ⁻¹' {false}) ≠ 0) (τ : ℝ) :
    falsePositiveRate U T P τ = (condDistrib T U P false).real (Set.Ici τ) := by
  rw [falsePositiveRate_def, condDistrib_bool_eq_map_cond hT hU hpos,
    map_measureReal_apply hT measurableSet_Ici]
  rfl

/-- Conditional distribution of the thresholded decision `acceptAtThreshold τ ∘ T` given `U = true`
equals `bernoulliProb (factRecall U T P τ)` whenever `P (U ⁻¹' {true}) ≠ 0`. -/
theorem condDistrib_acceptAtThreshold_true {U : Ω → Bool} {T : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : Measurable U) (hT : Measurable T)
    (hpos : P (U ⁻¹' {true}) ≠ 0) (τ : ℝ) :
    condDistrib (acceptAtThreshold τ ∘ T) U P true = bernoulliProb (factRecall U T P τ) := by
  have : IsProbabilityMeasure (P[|U ⁻¹' {true}]) := cond_isProbabilityMeasure hpos
  have ha : Measurable (acceptAtThreshold τ ∘ T) := (measurable_acceptAtThreshold τ).comp hT
  have : IsProbabilityMeasure ((P[|U ⁻¹' {true}]).map (acceptAtThreshold τ ∘ T)) :=
    (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).mpr inferInstance
  rw [condDistrib_bool_eq_map_cond ha hU hpos,
    measure_bool_eq_bernoulliProb ((P[|U ⁻¹' {true}]).map (acceptAtThreshold τ ∘ T)),
    map_measureReal_apply ha (measurableSet_singleton true),
    preimage_acceptAtThreshold_true, factRecall_def]

/-- Conditional distribution of the thresholded decision `acceptAtThreshold τ ∘ T` given
`U = false` equals `bernoulliProb (falsePositiveRate U T P τ)` whenever `P (U ⁻¹' {false}) ≠ 0`. -/
theorem condDistrib_acceptAtThreshold_false {U : Ω → Bool} {T : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : Measurable U) (hT : Measurable T)
    (hpos : P (U ⁻¹' {false}) ≠ 0) (τ : ℝ) :
    condDistrib (acceptAtThreshold τ ∘ T) U P false =
      bernoulliProb (falsePositiveRate U T P τ) := by
  have : IsProbabilityMeasure (P[|U ⁻¹' {false}]) := cond_isProbabilityMeasure hpos
  have ha : Measurable (acceptAtThreshold τ ∘ T) := (measurable_acceptAtThreshold τ).comp hT
  have : IsProbabilityMeasure ((P[|U ⁻¹' {false}]).map (acceptAtThreshold τ ∘ T)) :=
    (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).mpr inferInstance
  rw [condDistrib_bool_eq_map_cond ha hU hpos,
    measure_bool_eq_bernoulliProb ((P[|U ⁻¹' {false}]).map (acceptAtThreshold τ ∘ T)),
    map_measureReal_apply ha (measurableSet_singleton true),
    preimage_acceptAtThreshold_true, falsePositiveRate_def]

/-- Total-probability decomposition: when `P.map U = bernoulliProb ρ` with `ρ ∈ Set.Icc 0 1`,
`P.real (T ⁻¹' Set.Ici τ) = ρ * factRecall U T P τ + (1 - ρ) * falsePositiveRate U T P τ`. -/
theorem measureReal_preimage_Ici_eq_mix {U : Ω → Bool} {T : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hU : Measurable U)
    (hT : Measurable T) (hlaw : P.map U = bernoulliProb ρ) (τ : ℝ) :
    P.real (T ⁻¹' Set.Ici τ) =
      ρ * factRecall U T P τ + (1 - ρ) * falsePositiveRate U T P τ := by
  have hPU_true : P.real (U ⁻¹' {true}) = ρ := by
    rw [← map_measureReal_apply hU (measurableSet_singleton true), hlaw,
      bernoulliProb_real_true hρ]
  have hPU_false : P.real (U ⁻¹' {false}) = 1 - ρ := by
    rw [← map_measureReal_apply hU (measurableSet_singleton false), hlaw,
      bernoulliProb_real_false hρ]
  have hdisj : Disjoint (T ⁻¹' Set.Ici τ ∩ U ⁻¹' {true}) (T ⁻¹' Set.Ici τ ∩ U ⁻¹' {false}) :=
    Disjoint.mono inter_subset_right inter_subset_right (Disjoint.preimage U (by simp))
  have hunion : T ⁻¹' Set.Ici τ =
      (T ⁻¹' Set.Ici τ ∩ U ⁻¹' {true}) ∪ (T ⁻¹' Set.Ici τ ∩ U ⁻¹' {false}) := by
    ext ω; cases h : U ω <;> simp [h]
  have hm2 : MeasurableSet (T ⁻¹' Set.Ici τ ∩ U ⁻¹' {false}) :=
    (hT measurableSet_Ici).inter (hU (measurableSet_singleton false))
  rw [hunion, measureReal_union hdisj hm2,
    inter_comm (T ⁻¹' Set.Ici τ) (U ⁻¹' {true}),
    inter_comm (T ⁻¹' Set.Ici τ) (U ⁻¹' {false})]
  have h1 : P.real (U ⁻¹' {true} ∩ T ⁻¹' Set.Ici τ) = ρ * factRecall U T P τ := by
    rcases hρ.1.eq_or_lt with rfl | hρ0
    · simp only [zero_mul]
      exact le_antisymm (hPU_true ▸ measureReal_mono inter_subset_left) measureReal_nonneg
    · rw [factRecall_eq_div hU, hPU_true]
      change P.real (U ⁻¹' {true} ∩ T ⁻¹' Set.Ici τ) =
        ρ * (P.real (U ⁻¹' {true} ∩ T ⁻¹' Set.Ici τ) / ρ)
      rw [mul_div_cancel₀ _ hρ0.ne']
  have h2 : P.real (U ⁻¹' {false} ∩ T ⁻¹' Set.Ici τ) = (1 - ρ) * falsePositiveRate U T P τ := by
    rcases hρ.2.eq_or_lt with rfl | hρ1
    · simp only [sub_self, zero_mul]
      have h0 : P.real (U ⁻¹' {false}) = 0 := by simpa using hPU_false
      exact le_antisymm (h0 ▸ measureReal_mono inter_subset_left) measureReal_nonneg
    · rw [falsePositiveRate_eq_div hU, hPU_false]
      change P.real (U ⁻¹' {false} ∩ T ⁻¹' Set.Ici τ) =
        (1 - ρ) * (P.real (U ⁻¹' {false} ∩ T ⁻¹' Set.Ici τ) / (1 - ρ))
      rw [mul_div_cancel₀ _ (sub_pos.mpr hρ1).ne']
  rw [h1, h2]

end RecallAndFPR

section AcceptedSets

/-- Set of accepted coordinates $\widehat K_\tau = \{j \in \mathrm{Fin}\,N : t_j \ge \tau\}$. -/
@[nolint defsWithUnderscore]
noncomputable def acceptedSet {N : ℕ} (τ : ℝ) (t : Fin N → ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun j ↦ τ ≤ t j

/-- Definitional unfolding of `acceptedSet`. -/
theorem acceptedSet_def {N : ℕ} (τ : ℝ) (t : Fin N → ℝ) :
    acceptedSet τ t = Finset.univ.filter fun j ↦ τ ≤ t j := by rfl

/-- Membership characterization for `acceptedSet`. -/
@[simp, grind =]
theorem mem_acceptedSet {N : ℕ} (τ : ℝ) (t : Fin N → ℝ) (j : Fin N) :
    j ∈ acceptedSet τ t ↔ τ ≤ t j := by
  simp [acceptedSet_def]

/-- Measurability of `t ↦ acceptedSet τ t`. -/
@[fun_prop]
theorem measurable_acceptedSet {N : ℕ} (τ : ℝ) : Measurable (acceptedSet (N := N) τ) := by
  classical
  refine measurable_to_countable' fun s ↦ ?_
  have hpre : acceptedSet (N := N) τ ⁻¹' {s} =
      ⋂ j : Fin N, if j ∈ s then {t : Fin N → ℝ | τ ≤ t j} else {t : Fin N → ℝ | t j < τ} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Finset.ext_iff,
      mem_acceptedSet]
    refine forall_congr' fun j ↦ ?_
    by_cases hj : j ∈ s <;> simp [hj]
  rw [hpre]
  refine MeasurableSet.iInter fun j ↦ ?_
  split_ifs
  · exact (measurable_pi_apply j) measurableSet_Ici
  · exact (measurable_pi_apply j) measurableSet_Iio

/-- Exact identity `|(K : Finset (Fin N)) \ acceptedSet τ t| + |K ∩ acceptedSet τ t| = n` for
`K : Selector N n`. -/
theorem card_sdiff_acceptedSet_add_card_inter {N n : ℕ} (K : Selector N n) (τ : ℝ)
    (t : Fin N → ℝ) :
    ((K : Finset (Fin N)) \ acceptedSet τ t).card +
      ((K : Finset (Fin N)) ∩ acceptedSet τ t).card = n := by
  rw [Finset.card_sdiff_add_card_inter, K.card_val]

/-- When `(K : Finset (Fin N)) ⊆ acceptedSet τ t`,
`|(acceptedSet τ t)| = n + |acceptedSet τ t \ K|`. -/
theorem card_acceptedSet_eq_add_card_sdiff_of_subset {N n : ℕ} {K : Selector N n} {τ : ℝ}
    {t : Fin N → ℝ} (hsub : (K : Finset (Fin N)) ⊆ acceptedSet τ t) :
    (acceptedSet τ t).card = n + (acceptedSet τ t \ (K : Finset (Fin N))).card := by
  have h := Finset.card_sdiff_add_card_inter (acceptedSet τ t) (K : Finset (Fin N))
  rw [Finset.inter_eq_right.mpr hsub, K.card_val, add_comm] at h
  exact h.symm

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_card_finset_le (P : Measure Ω) [IsProbabilityMeasure P] {M : ℕ}
    (g : Ω → Finset (Fin M)) (hg : Measurable g) :
    Integrable (fun ω ↦ ((g ω).card : ℝ)) P := by
  have hm : Measurable (fun ω ↦ ((g ω).card : ℝ)) :=
    (measurable_of_countable (fun s : Finset (Fin M) ↦ (s.card : ℝ))).comp hg
  refine Integrable.of_mem_Icc 0 (M : ℝ) hm.aemeasurable (Eventually.of_forall fun ω ↦ ?_)
  refine ⟨Nat.cast_nonneg _, ?_⟩
  exact_mod_cast (g ω).card_le_univ.trans_eq (Fintype.card_fin M)

/-- If `∫ ω, ((K ω : Finset (Fin N)) ∩ acceptedSet τ (T_vec ω)).card / n = 1` (`1 ≤ n`), then
`(K ω : Finset (Fin N)) ⊆ acceptedSet τ (T_vec ω)` almost surely under `P`. -/
theorem subset_acceptedSet_ae_of_integral_card_inter_eq {N n : ℕ} (hn : 1 ≤ n)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Ω → Selector N n} {T_vec : Ω → (Fin N → ℝ)} (hK : Measurable K) (hT : Measurable T_vec)
    (τ : ℝ)
    (hrec : (∫ ω, (((K ω : Finset (Fin N)) ∩ acceptedSet τ (T_vec ω)).card : ℝ) ∂P) /
      (n : ℝ) = 1) :
    ∀ᵐ ω ∂P, (K ω : Finset (Fin N)) ⊆ acceptedSet τ (T_vec ω) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hinter_eq :
      ∫ ω, (((K ω : Finset (Fin N)) ∩ acceptedSet τ (T_vec ω)).card : ℝ) ∂P = (n : ℝ) := by
    rwa [div_eq_one_iff_eq hn_pos.ne'] at hrec
  have hKval : Measurable (fun ω ↦ (K ω : Finset (Fin N))) := measurable_subtype_coe.comp hK
  have hA : Measurable (fun ω ↦ acceptedSet τ (T_vec ω)) := (measurable_acceptedSet τ).comp hT
  have hm_inter : Measurable (fun ω ↦ (K ω : Finset (Fin N)) ∩ acceptedSet τ (T_vec ω)) :=
    (measurable_of_countable (fun p : Finset (Fin N) × Finset (Fin N) ↦ p.1 ∩ p.2)).comp
      (hKval.prodMk hA)
  have hm_sdiff : Measurable (fun ω ↦ (K ω : Finset (Fin N)) \ acceptedSet τ (T_vec ω)) :=
    (measurable_of_countable (fun p : Finset (Fin N) × Finset (Fin N) ↦ p.1 \ p.2)).comp
      (hKval.prodMk hA)
  have hint_inter := integrable_card_finset_le P _ hm_inter
  have hint_sdiff := integrable_card_finset_le P _ hm_sdiff
  have hsum_fn : (fun ω ↦
      (((K ω : Finset (Fin N)) \ acceptedSet τ (T_vec ω)).card : ℝ) +
      (((K ω : Finset (Fin N)) ∩ acceptedSet τ (T_vec ω)).card : ℝ)) = fun _ ↦ (n : ℝ) := by
    ext ω
    exact_mod_cast card_sdiff_acceptedSet_add_card_inter (K ω) τ (T_vec ω)
  have hint_sum :
      ∫ ω, (((K ω : Finset (Fin N)) \ acceptedSet τ (T_vec ω)).card : ℝ) ∂P +
      ∫ ω, (((K ω : Finset (Fin N)) ∩ acceptedSet τ (T_vec ω)).card : ℝ) ∂P = (n : ℝ) := by
    rw [← integral_add hint_sdiff hint_inter, hsum_fn, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  have hsdiff_zero :
      ∫ ω, (((K ω : Finset (Fin N)) \ acceptedSet τ (T_vec ω)).card : ℝ) ∂P = 0 := by
    linarith
  have hae_zero : ∀ᵐ ω ∂P,
      (((K ω : Finset (Fin N)) \ acceptedSet τ (T_vec ω)).card : ℝ) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
      hint_sdiff).mp hsdiff_zero
  filter_upwards [hae_zero] with ω hω
  have hcard0 : ((K ω : Finset (Fin N)) \ acceptedSet τ (T_vec ω)).card = 0 := by
    exact_mod_cast hω
  rwa [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard0

/-- Under perfect atomic recall, the expected accepted-set cardinality satisfies
$\mathbb E[|\widehat K_\tau|] = n + \mathbb E[|\widehat K_\tau \setminus K|]$. -/
theorem integral_card_acceptedSet_eq_of_perfect_recall {N n : ℕ} (hn : 1 ≤ n)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Ω → Selector N n} {T_vec : Ω → (Fin N → ℝ)} (hK : Measurable K) (hT : Measurable T_vec)
    (τ : ℝ)
    (hrec : (∫ ω, (((K ω : Finset (Fin N)) ∩ acceptedSet τ (T_vec ω)).card : ℝ) ∂P) /
      (n : ℝ) = 1) :
    ∫ ω, ((acceptedSet τ (T_vec ω)).card : ℝ) ∂P =
      (n : ℝ) + ∫ ω, ((acceptedSet τ (T_vec ω) \ (K ω : Finset (Fin N))).card : ℝ) ∂P := by
  have hae := subset_acceptedSet_ae_of_integral_card_inter_eq hn hK hT τ hrec
  have hKval : Measurable (fun ω ↦ (K ω : Finset (Fin N))) := measurable_subtype_coe.comp hK
  have hA : Measurable (fun ω ↦ acceptedSet τ (T_vec ω)) := (measurable_acceptedSet τ).comp hT
  have hm_sdiff : Measurable (fun ω ↦ acceptedSet τ (T_vec ω) \ (K ω : Finset (Fin N))) :=
    (measurable_of_countable (fun p : Finset (Fin N) × Finset (Fin N) ↦ p.1 \ p.2)).comp
      (hA.prodMk hKval)
  have hint_sdiff := integrable_card_finset_le P _ hm_sdiff
  have hae_eq : (fun ω ↦ ((acceptedSet τ (T_vec ω)).card : ℝ)) =ᵐ[P]
      fun ω ↦ (n : ℝ) + ((acceptedSet τ (T_vec ω) \ (K ω : Finset (Fin N))).card : ℝ) := by
    filter_upwards [hae] with ω hω
    exact_mod_cast card_acceptedSet_eq_add_card_sdiff_of_subset hω
  rw [integral_congr_ae hae_eq, integral_add (integrable_const (n : ℝ)) hint_sdiff,
    integral_const, probReal_univ, smul_eq_mul, one_mul]

section RandomFactCoordinates

omit [MeasurableSpace Ω] in
private lemma nonempty_fin_of_prob {Ω' : Type*} [MeasurableSpace Ω'] {N : ℕ}
    (P : Measure Ω') [IsProbabilityMeasure P] {J : Ω' → Fin N} (hJ : Measurable J) :
    Nonempty (Fin N) := by
  rcases isEmpty_or_nonempty (Fin N) with hN0 | hNne
  · have hemp : P Set.univ = 0 := by
      have : (Set.univ : Set (Fin N)) = ∅ := Set.univ_eq_empty_iff.mpr hN0
      rw [show (Set.univ : Set Ω') = J ⁻¹' Set.univ by rfl,
        ← Measure.map_apply hJ MeasurableSet.univ, this, measure_empty]
    rw [measure_univ] at hemp
    exact False.elim (one_ne_zero hemp)
  · exact hNne

variable {N n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Joint distribution of `(J, membershipIndicator J K)` under independent uniform `J` and
uniform `n`-of-`N` selector `K`. -/
theorem map_membershipIndicator_comp_uniform (hnN : n ≤ N)
    {K : Ω → Selector N n} {J : Ω → Fin N} (hK : Measurable K) (hJ : Measurable J)
    (hK_law : P.map K = uniformSelectorMeasure N n)
    (hJ_law : P.map J = uniformOn (Set.univ : Set (Fin N)))
    (hind : J ⟂ᵢ[P] K) :
    P.map (fun ω ↦ (J ω, membershipIndicator (J ω) (K ω))) =
      (uniformOn (Set.univ : Set (Fin N))).prod (bernoulliProb (selectorDensity N n)) := by
  have : Nonempty (Fin N) := nonempty_fin_of_prob P hJ
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin N))) :=
    instIsProbabilityMeasure_uniformOn_univ
  have hJK : P.map (fun ω ↦ (J ω, K ω)) =
      (uniformOn (Set.univ : Set (Fin N))).prod (uniformSelectorMeasure N n) := by
    rw [hind.map_prod_eq_prod_map_map hJ.aemeasurable hK.aemeasurable, hJ_law, hK_law]
  have hU_meas : Measurable (fun p : Fin N × Selector N n ↦ (p.1, membershipIndicator p.1 p.2)) :=
    measurable_of_countable _
  have hmap_comp : P.map (fun ω ↦ (J ω, membershipIndicator (J ω) (K ω))) =
      (P.map (fun ω ↦ (J ω, K ω))).map
        (fun p : Fin N × Selector N n ↦ (p.1, membershipIndicator p.1 p.2)) := by
    rw [Measure.map_map hU_meas (hJ.prodMk hK)]; rfl
  rw [hmap_comp, hJK]
  ext s hs
  rw [Measure.map_apply hU_meas hs, Measure.prod_apply (hU_meas hs), Measure.prod_apply hs]
  refine lintegral_congr fun j ↦ ?_
  have hsec : Prod.mk j ⁻¹' ((fun p : Fin N × Selector N n ↦
      (p.1, membershipIndicator p.1 p.2)) ⁻¹' s) =
      membershipIndicator j ⁻¹' (Prod.mk j ⁻¹' s) := by
    ext k; simp
  rw [hsec, ← Measure.map_apply (measurable_membershipIndicator j) (measurable_prodMk_left hs),
    map_membershipIndicator_uniformSelectorMeasure hnN j]

/-- Marginal Bernoulli law and independence from `J` for `U ω = membershipIndicator (J ω) (K ω)`. -/
theorem map_membershipIndicator_comp_and_indepFun (hnN : n ≤ N)
    {K : Ω → Selector N n} {J : Ω → Fin N} (hK : Measurable K) (hJ : Measurable J)
    (hK_law : P.map K = uniformSelectorMeasure N n)
    (hJ_law : P.map J = uniformOn (Set.univ : Set (Fin N)))
    (hind : J ⟂ᵢ[P] K) :
    P.map (fun ω ↦ membershipIndicator (J ω) (K ω)) = bernoulliProb (selectorDensity N n) ∧
      (fun ω ↦ membershipIndicator (J ω) (K ω)) ⟂ᵢ[P] J := by
  have : Nonempty (Fin N) := nonempty_fin_of_prob P hJ
  have hprod := map_membershipIndicator_comp_uniform hnN hK hJ hK_law hJ_law hind
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin N))) :=
    instIsProbabilityMeasure_uniformOn_univ
  have hU_meas : Measurable (fun ω ↦ membershipIndicator (J ω) (K ω)) :=
    (measurable_of_countable (fun p : Fin N × Selector N n ↦
      membershipIndicator p.1 p.2)).comp (hJ.prodMk hK)
  have hlawU : P.map (fun ω ↦ membershipIndicator (J ω) (K ω)) =
      bernoulliProb (selectorDensity N n) := by
    have hsnd := congrArg Measure.snd hprod
    have h1 : (P.map fun ω ↦ (J ω, membershipIndicator (J ω) (K ω))).snd =
        P.map (fun ω ↦ membershipIndicator (J ω) (K ω)) := by
      rw [Measure.snd, Measure.map_map measurable_snd (hJ.prodMk hU_meas)]; rfl
    have h2 : ((uniformOn (Set.univ : Set (Fin N))).prod
        (bernoulliProb (selectorDensity N n))).snd = bernoulliProb (selectorDensity N n) := by
      simp [Measure.snd_prod]
    rwa [h1, h2] at hsnd
  refine ⟨hlawU, ?_⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map hU_meas.aemeasurable hJ.aemeasurable, hlawU, hJ_law]
  have hswap := congrArg (Measure.map Prod.swap) hprod
  rw [Measure.map_map measurable_swap (hJ.prodMk hU_meas), Measure.prod_swap] at hswap
  exact hswap

omit [IsProbabilityMeasure P] in
lemma prob_uniformOn_fin_eq {J : Ω → Fin N} (hJ : Measurable J)
    (hJ_law : P.map J = uniformOn (Set.univ : Set (Fin N))) (j : Fin N) :
    P (J ⁻¹' {j}) = (N : ℝ≥0∞)⁻¹ := by
  rw [← Measure.map_apply hJ (measurableSet_singleton j), hJ_law, uniformOn_univ,
    Measure.count_singleton, Fintype.card_fin, one_div]

private lemma probReal_uniform_coord_accept {K : Ω → Selector N n} {T_vec : Ω → (Fin N → ℝ)}
    {J : Ω → Fin N} (hK : Measurable K) (hT : Measurable T_vec) (hJ : Measurable J)
    (hJ_law : P.map J = uniformOn (Set.univ : Set (Fin N)))
    (hind : J ⟂ᵢ[P] (fun ω ↦ (K ω, T_vec ω))) (b : Bool) (τ : ℝ) :
    P.real {ω | membershipIndicator (J ω) (K ω) = b ∧ τ ≤ T_vec ω (J ω)} =
      (N : ℝ)⁻¹ * ∑ j : Fin N,
        P.real {ω | membershipIndicator j (K ω) = b ∧ τ ≤ T_vec ω j} := by
  have hpart : {ω | membershipIndicator (J ω) (K ω) = b ∧ τ ≤ T_vec ω (J ω)} =
      ⋃ j : Fin N, J ⁻¹' {j} ∩
        {ω | membershipIndicator j (K ω) = b ∧ τ ≤ T_vec ω j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨J ω, ⟨rfl, h1, h2⟩⟩, fun ⟨j, hj, h1, h2⟩ ↦ ⟨hj ▸ h1, hj ▸ h2⟩⟩
  have hdisj : Pairwise fun j₁ j₂ : Fin N ↦
      Disjoint (J ⁻¹' {j₁} ∩ {ω | membershipIndicator j₁ (K ω) = b ∧ τ ≤ T_vec ω j₁})
        (J ⁻¹' {j₂} ∩ {ω | membershipIndicator j₂ (K ω) = b ∧ τ ≤ T_vec ω j₂}) := by
    intro j₁ j₂ hj
    exact Disjoint.mono inter_subset_left inter_subset_left
      (Disjoint.preimage J (disjoint_singleton.mpr hj))
  have hm_fib (j : Fin N) :
      MeasurableSet {ω | membershipIndicator j (K ω) = b ∧ τ ≤ T_vec ω j} :=
    ((measurable_membershipIndicator j).comp hK (measurableSet_singleton b)).inter
      (((measurable_pi_apply j).comp hT) measurableSet_Ici)
  have hpre_fib (j : Fin N) :
      {ω | membershipIndicator j (K ω) = b ∧ τ ≤ T_vec ω j} =
        (fun ω ↦ (K ω, T_vec ω)) ⁻¹'
          {q : Selector N n × (Fin N → ℝ) | membershipIndicator j q.1 = b ∧ τ ≤ q.2 j} := rfl
  have hm_set (j : Fin N) :
      MeasurableSet {q : Selector N n × (Fin N → ℝ) |
        membershipIndicator j q.1 = b ∧ τ ≤ q.2 j} :=
    ((measurable_membershipIndicator j).comp measurable_fst (measurableSet_singleton b)).inter
      (((measurable_pi_apply j).comp measurable_snd) measurableSet_Ici)
  rw [Measure.real, hpart,
    measure_iUnion hdisj fun j ↦ (hJ (measurableSet_singleton j)).inter (hm_fib j),
    tsum_fintype, ENNReal.toReal_sum (fun j _ ↦ measure_ne_top P _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hpre_fib j,
    hind.measure_inter_preimage_eq_mul {j} _ (measurableSet_singleton j) (hm_set j),
    prob_uniformOn_fin_eq hJ hJ_law j, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Measure.real]

private lemma sum_indicator_accept_eq {K : Ω → Selector N n} {T_vec : Ω → (Fin N → ℝ)}
    (hK : Measurable K) (hT : Measurable T_vec) (b : Bool) (τ : ℝ) (f : Ω → ℝ)
    (hcard : ∀ ω, f ω =
      ∑ j : Fin N, if membershipIndicator j (K ω) = b ∧ τ ≤ T_vec ω j then (1 : ℝ) else 0) :
    ∑ j : Fin N, P.real {ω | membershipIndicator j (K ω) = b ∧ τ ≤ T_vec ω j} =
      ∫ ω, f ω ∂P := by
  have hm_ind (j : Fin N) : Measurable (fun ω ↦
      if membershipIndicator j (K ω) = b ∧ τ ≤ T_vec ω j then (1 : ℝ) else 0) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact ((measurable_membershipIndicator j).comp hK (measurableSet_singleton b)).inter
      (((measurable_pi_apply j).comp hT) measurableSet_Ici)
  have hint_ind (j : Fin N) : Integrable (fun ω ↦
      if membershipIndicator j (K ω) = b ∧ τ ≤ T_vec ω j then (1 : ℝ) else 0) P :=
    Integrable.of_mem_Icc 0 1 (hm_ind j).aemeasurable
      (Eventually.of_forall fun ω ↦ by split_ifs <;> norm_num)
  have hfun : f = fun ω ↦ ∑ j : Fin N,
      if membershipIndicator j (K ω) = b ∧ τ ≤ T_vec ω j then (1 : ℝ) else 0 := funext hcard
  rw [hfun, integral_finsetSum Finset.univ (fun j _ ↦ hint_ind j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hm_ev : MeasurableSet {ω | membershipIndicator j (K ω) = b ∧ τ ≤ T_vec ω j} :=
    ((measurable_membershipIndicator j).comp hK (measurableSet_singleton b)).inter
      (((measurable_pi_apply j).comp hT) measurableSet_Ici)
  have hind_eq : (fun ω ↦ if membershipIndicator j (K ω) = b ∧ τ ≤ T_vec ω j
      then (1 : ℝ) else 0) =
      {ω | membershipIndicator j (K ω) = b ∧ τ ≤ T_vec ω j}.indicator 1 := by
    ext ω; simp [Set.indicator]
  rw [hind_eq, integral_indicator_one hm_ev]

private lemma card_filter_eq_sum_ite {M : ℕ} (p : Fin M → Bool) :
    ((Finset.univ.filter fun j ↦ p j = true).card : ℝ) =
      ∑ j : Fin M, if p j = true then (1 : ℝ) else 0 := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases p j <;> simp

/-- Set-counting formula for fact recall in the random-fact setting:
$\alpha_\tau = \frac{1}{n} \mathbb E[|K \cap \widehat K_\tau|]$. -/
theorem factRecall_randomFact_eq_integral_card_inter (hn : 1 ≤ n) (hnN : n ≤ N)
    {K : Ω → Selector N n} {T_vec : Ω → (Fin N → ℝ)} {J : Ω → Fin N}
    (hK : Measurable K) (hT : Measurable T_vec) (hJ : Measurable J)
    (hK_law : P.map K = uniformSelectorMeasure N n)
    (hJ_law : P.map J = uniformOn (Set.univ : Set (Fin N)))
    (hind : J ⟂ᵢ[P] (fun ω ↦ (K ω, T_vec ω))) (τ : ℝ) :
    factRecall (fun ω ↦ membershipIndicator (J ω) (K ω)) (fun ω ↦ T_vec ω (J ω)) P τ =
      (∫ ω, (((K ω : Finset (Fin N)) ∩ acceptedSet τ (T_vec ω)).card : ℝ) ∂P) / (n : ℝ) := by
  have hN_pos : 0 < N := by omega
  have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  have hU_meas : Measurable (fun ω ↦ membershipIndicator (J ω) (K ω)) :=
    (measurable_of_countable (fun p : Fin N × Selector N n ↦
      membershipIndicator p.1 p.2)).comp (hJ.prodMk hK)
  have hJK_ind : J ⟂ᵢ[P] K := hind.comp measurable_id measurable_fst
  have hlawU := (map_membershipIndicator_comp_and_indepFun hnN hK hJ hK_law hJ_law hJK_ind).1
  have hPU_true : P.real ((fun ω ↦ membershipIndicator (J ω) (K ω)) ⁻¹' {true}) =
      selectorDensity N n := by
    rw [← map_measureReal_apply hU_meas (measurableSet_singleton true), hlawU,
      bernoulliProb_real_true (selectorDensity_mem_Icc hnN)]
  have hnum := probReal_uniform_coord_accept hK hT hJ hJ_law hind true τ
  have hsum_int :
      ∑ j : Fin N, P.real {ω | membershipIndicator j (K ω) = true ∧ τ ≤ T_vec ω j} =
        ∫ ω, (((K ω : Finset (Fin N)) ∩ acceptedSet τ (T_vec ω)).card : ℝ) ∂P := by
    classical
    refine sum_indicator_accept_eq hK hT true τ _ fun ω ↦ ?_
    have hfilt : (K ω : Finset (Fin N)) ∩ acceptedSet τ (T_vec ω) =
        Finset.univ.filter (fun j : Fin N ↦
          (membershipIndicator j (K ω) && acceptAtThreshold τ (T_vec ω j)) = true) := by
      ext j
      simp [membershipIndicator_def, mem_acceptedSet, acceptAtThreshold_def]
    rw [hfilt, card_filter_eq_sum_ite]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [acceptAtThreshold_def]
  have hdiv :
      factRecall (fun ω ↦ membershipIndicator (J ω) (K ω)) (fun ω ↦ T_vec ω (J ω)) P τ =
        P.real {ω | membershipIndicator (J ω) (K ω) = true ∧ τ ≤ T_vec ω (J ω)} /
          ((n : ℝ) / (N : ℝ)) := by
    rw [factRecall_eq_div hU_meas, hPU_true, selectorDensity_def]
    rfl
  rw [hdiv, hnum, hsum_int]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  rw [div_div_eq_mul_div, mul_comm, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]

/-- Set-counting formula for false-positive hallucination rate in the random-fact setting:
$\beta_\tau = \frac{1}{N - n} \mathbb E[|\widehat K_\tau \setminus K|]$. -/
theorem falsePositiveRate_randomFact_eq_integral_card_sdiff (hnN : n < N)
    {K : Ω → Selector N n} {T_vec : Ω → (Fin N → ℝ)} {J : Ω → Fin N}
    (hK : Measurable K) (hT : Measurable T_vec) (hJ : Measurable J)
    (hK_law : P.map K = uniformSelectorMeasure N n)
    (hJ_law : P.map J = uniformOn (Set.univ : Set (Fin N)))
    (hind : J ⟂ᵢ[P] (fun ω ↦ (K ω, T_vec ω))) (τ : ℝ) :
    falsePositiveRate (fun ω ↦ membershipIndicator (J ω) (K ω))
        (fun ω ↦ T_vec ω (J ω)) P τ =
      (∫ ω, ((acceptedSet τ (T_vec ω) \ (K ω : Finset (Fin N))).card : ℝ) ∂P) /
        ((N - n : ℕ) : ℝ) := by
  have hN_pos : 0 < N := by omega
  have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  have hU_meas : Measurable (fun ω ↦ membershipIndicator (J ω) (K ω)) :=
    (measurable_of_countable (fun p : Fin N × Selector N n ↦
      membershipIndicator p.1 p.2)).comp (hJ.prodMk hK)
  have hJK_ind : J ⟂ᵢ[P] K := hind.comp measurable_id measurable_fst
  have hlawU := (map_membershipIndicator_comp_and_indepFun hnN.le hK hJ hK_law hJ_law hJK_ind).1
  have hPU_false : P.real ((fun ω ↦ membershipIndicator (J ω) (K ω)) ⁻¹' {false}) =
      1 - selectorDensity N n := by
    rw [← map_measureReal_apply hU_meas (measurableSet_singleton false), hlawU,
      bernoulliProb_real_false (selectorDensity_mem_Icc hnN.le)]
  have hnum := probReal_uniform_coord_accept hK hT hJ hJ_law hind false τ
  have hsum_int :
      ∑ j : Fin N, P.real {ω | membershipIndicator j (K ω) = false ∧ τ ≤ T_vec ω j} =
        ∫ ω, ((acceptedSet τ (T_vec ω) \ (K ω : Finset (Fin N))).card : ℝ) ∂P := by
    classical
    refine sum_indicator_accept_eq hK hT false τ _ fun ω ↦ ?_
    have hfilt : acceptedSet τ (T_vec ω) \ (K ω : Finset (Fin N)) =
        Finset.univ.filter (fun j : Fin N ↦
          (!(membershipIndicator j (K ω)) && acceptAtThreshold τ (T_vec ω j)) = true) := by
      ext j
      simp [membershipIndicator_def, mem_acceptedSet, acceptAtThreshold_def, and_comm]
    rw [hfilt, card_filter_eq_sum_ite]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [acceptAtThreshold_def]
  have hdiv :
      falsePositiveRate (fun ω ↦ membershipIndicator (J ω) (K ω))
          (fun ω ↦ T_vec ω (J ω)) P τ =
        P.real {ω | membershipIndicator (J ω) (K ω) = false ∧ τ ≤ T_vec ω (J ω)} /
          (1 - (n : ℝ) / (N : ℝ)) := by
    rw [falsePositiveRate_eq_div hU_meas, hPU_false, selectorDensity_def]
    rfl
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have h1p : (1 : ℝ) - (n : ℝ) / (N : ℝ) = ((N - n : ℕ) : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub hnN.le, one_sub_div hN_ne]
  rw [hdiv, hnum, hsum_int, h1p, div_div_eq_mul_div, mul_comm, ← mul_assoc,
    mul_inv_cancel₀ hN_ne, one_mul]

/-- Under perfect recall `factRecall = 1` in the random-fact setting, `(K ω : Finset (Fin N)) ⊆
acceptedSet τ (T_vec ω)` almost surely. -/
theorem subset_acceptedSet_ae_of_factRecall_eq_one (hn : 1 ≤ n) (hnN : n ≤ N)
    {K : Ω → Selector N n} {T_vec : Ω → (Fin N → ℝ)} {J : Ω → Fin N}
    (hK : Measurable K) (hT : Measurable T_vec) (hJ : Measurable J)
    (hK_law : P.map K = uniformSelectorMeasure N n)
    (hJ_law : P.map J = uniformOn (Set.univ : Set (Fin N)))
    (hind : J ⟂ᵢ[P] (fun ω ↦ (K ω, T_vec ω))) (τ : ℝ)
    (hrec : factRecall (fun ω ↦ membershipIndicator (J ω) (K ω))
      (fun ω ↦ T_vec ω (J ω)) P τ = 1) :
    ∀ᵐ ω ∂P, (K ω : Finset (Fin N)) ⊆ acceptedSet τ (T_vec ω) := by
  rw [factRecall_randomFact_eq_integral_card_inter hn hnN hK hT hJ hK_law hJ_law hind τ] at hrec
  exact subset_acceptedSet_ae_of_integral_card_inter_eq hn hK hT τ hrec

end RandomFactCoordinates

end AcceptedSets

end ThresholdClassification

/-! ### 2. Zero selector information implies threshold indistinguishability -/

section ZeroInformationRemark

variable {Ω : Type*} [MeasurableSpace Ω]

/-- If the conditional score laws given `U = true` and `U = false` coincide, then
`factRecall U T P τ = falsePositiveRate U T P τ` for every threshold `τ : ℝ`. -/
theorem factRecall_eq_falsePositiveRate_of_condDistrib_eq
    {U : Ω → Bool} {T : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hT : Measurable T)
    (hpos_true : P (U ⁻¹' {true}) ≠ 0) (hpos_false : P (U ⁻¹' {false}) ≠ 0)
    (heq : condDistrib T U P true = condDistrib T U P false) (τ : ℝ) :
    factRecall U T P τ = falsePositiveRate U T P τ := by
  rw [factRecall_eq_condDistrib hU hT hpos_true τ,
    falsePositiveRate_eq_condDistrib hU hT hpos_false τ, heq]

/-- Zero membership mutual information $I_P(U; T) = 0$ (at $0 < \rho < 1$) forces
$P_{T \mid U = 1} = P_{T \mid U = 0}$ and hence $\alpha_\tau = \beta_\tau$ for every threshold
$\tau \in \mathbb R$. -/
theorem factRecall_eq_falsePositiveRate_of_mutualInfoRV_eq_zero
    {U : Ω → Bool} {T : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hU : Measurable U) (hT : Measurable T)
    (hlawU : P.map U = bernoulliProb ρ)
    (hmi : mutualInfoRV U T P = 0) :
    condDistrib T U P true = condDistrib T U P false ∧
      ∀ τ : ℝ, factRecall U T P τ = falsePositiveRate U T P τ := by
  have hρ_cc : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ0.le, hρ1.le⟩
  have hjs : weightedJSDiv ρ (condDistrib T U P true) (condDistrib T U P false) = 0 := by
    rw [← mutualInfoRV_membership_eq_weightedJSDiv hρ_cc hT.aemeasurable hU.aemeasurable hlawU,
      mutualInfoRV_comm hT.aemeasurable hU.aemeasurable, hmi]
  have hcond_eq : condDistrib T U P true = condDistrib T U P false :=
    (weightedJSDiv_eq_zero_iff ⟨hρ0, hρ1⟩).mp hjs
  have hpos_true : P (U ⁻¹' {true}) ≠ 0 := by
    rw [← Measure.map_apply hU (measurableSet_singleton true), hlawU,
      bernoulliProb_apply_true hρ_cc]
    exact (ENNReal.ofReal_pos.mpr hρ0).ne'
  have hpos_false : P (U ⁻¹' {false}) ≠ 0 := by
    rw [← Measure.map_apply hU (measurableSet_singleton false), hlawU,
      bernoulliProb_apply_false hρ_cc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hρ1)).ne'
  exact ⟨hcond_eq, fun τ ↦
    factRecall_eq_falsePositiveRate_of_condDistrib_eq hU hT hpos_true hpos_false hcond_eq τ⟩

end ZeroInformationRemark

/-! ### 3. Uniform-in-N Stirling correction bound -/

section StirlingBound

private lemma log_factorial_le_stirling_plus_one {k : ℕ} (hk : 1 ≤ k) :
    Real.log (Nat.factorial k : ℝ) ≤ (k : ℝ) * Real.log k - k + Real.log k / 2 + 1 := by
  have hmono : Real.log (Stirling.stirlingSeq k) ≤ Real.log (Stirling.stirlingSeq 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact Stirling.log_stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.log_stirlingSeq_formula k, Stirling.stirlingSeq_one,
    Real.log_div (Real.exp_pos 1).ne' (Real.sqrt_ne_zero'.mpr two_pos),
    Real.log_exp, Real.log_sqrt two_pos.le] at hmono
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlog2 : Real.log (2 * (k : ℝ)) = Real.log 2 + Real.log k :=
    Real.log_mul two_ne_zero hk_pos.ne'
  have hloge : Real.log ((k : ℝ) / Real.exp 1) = Real.log k - 1 := by
    rw [Real.log_div hk_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  rw [hlog2, hloge] at hmono
  linarith

/-- Nonnegativity of $N h(n/N) - \log\binom{N}{n}$ for $1 \le n < N$. -/
theorem zero_le_mul_binEntropy_sub_log_choose {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) :
    0 ≤ (N : ℝ) * Real.binEntropy ((n : ℝ) / N) - Real.log (N.choose n : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmn_pos : (0 : ℝ) < ((N - n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1p : (1 : ℝ) - (n : ℝ) / N = ((N - n : ℕ) : ℝ) / N := by
    rw [Nat.cast_sub hnN.le]; field_simp [hN_pos.ne']
  have hexp_eq :
      Real.exp (-((N : ℝ) * Real.binEntropy ((n : ℝ) / N))) =
        ((n : ℝ) / N) ^ n * (1 - (n : ℝ) / N) ^ (N - n) := by
    have hbin : -((N : ℝ) * Real.binEntropy ((n : ℝ) / N)) =
        (n : ℝ) * Real.log ((n : ℝ) / N) + ((N - n : ℕ) : ℝ) * Real.log (1 - (n : ℝ) / N) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
        Nat.cast_sub hnN.le]
      field_simp [hN_pos.ne']
      ring
    rw [hbin, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (div_pos hn_pos hN_pos),
      Real.exp_log (by rw [h1p]; exact div_pos hmn_pos hN_pos)]
  have hterm_le_one :
      (N.choose n : ℝ) * (((n : ℝ) / N) ^ n * (1 - (n : ℝ) / N) ^ (N - n)) ≤ 1 := by
    have hnn : ∀ j ∈ Finset.range (N + 1),
        (0 : ℝ) ≤ ((n : ℝ) / N) ^ j * (1 - (n : ℝ) / N) ^ (N - j) * (N.choose j : ℝ) :=
      fun j _ ↦ by
        have h1m : 0 ≤ 1 - (n : ℝ) / N :=
          sub_nonneg.mpr ((div_le_one hN_pos).mpr (Nat.cast_le.mpr hnN.le))
        positivity
    calc (N.choose n : ℝ) * (((n : ℝ) / N) ^ n * (1 - (n : ℝ) / N) ^ (N - n))
        = ((n : ℝ) / N) ^ n * (1 - (n : ℝ) / N) ^ (N - n) * (N.choose n : ℝ) := by ring
      _ ≤ ∑ j ∈ Finset.range (N + 1),
            ((n : ℝ) / N) ^ j * (1 - (n : ℝ) / N) ^ (N - j) * (N.choose j : ℝ) :=
          Finset.single_le_sum hnn (Finset.mem_range.mpr (Nat.lt_succ_of_le hnN.le))
      _ = ((n : ℝ) / N + (1 - (n : ℝ) / N)) ^ N := (add_pow _ _ N).symm
      _ = 1 := by simp
  rw [← hexp_eq, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hterm_le_one
  have hch_pos : (0 : ℝ) < (N.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnN.le)
  have hlog := Real.log_le_log hch_pos hterm_le_one
  rw [Real.log_exp] at hlog
  linarith

/-- Uniform-in-$N$ Stirling upper bound on the finite-cardinality correction for $1 \le n < N$:
$N h(n/N) - \log\binom{N}{n} \le \frac{1}{2}\log n + 2$. -/
theorem mul_binEntropy_sub_log_choose_le {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) :
    (N : ℝ) * Real.binEntropy ((n : ℝ) / N) - Real.log (N.choose n : ℝ) ≤ Real.log n / 2 + 2 := by
  have hN_ne : N ≠ 0 := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmn_pos : (0 : ℝ) < ((N - n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfacN := Stirling.le_log_factorial_stirling hN_ne
  have hfacn := log_factorial_le_stirling_plus_one hn
  have hfacm := log_factorial_le_stirling_plus_one (k := N - n) (by omega)
  have hch_eq : Real.log (N.choose n : ℝ) =
      Real.log (Nat.factorial N : ℝ) - Real.log (Nat.factorial n : ℝ) -
        Real.log (Nat.factorial (N - n) : ℝ) := by
    have hnat : N.choose n * (Nat.factorial n * Nat.factorial (N - n)) = Nat.factorial N := by
      rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hnN.le
    have hcast : (N.choose n : ℝ) =
        (Nat.factorial N : ℝ) / ((Nat.factorial n : ℝ) * (Nat.factorial (N - n) : ℝ)) := by
      rw [eq_div_iff (by positivity)]
      exact_mod_cast hnat
    rw [hcast, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    ring
  have hbin_eq : (N : ℝ) * Real.binEntropy ((n : ℝ) / N) =
      (N : ℝ) * Real.log N - (n : ℝ) * Real.log n -
        ((N - n : ℕ) : ℝ) * Real.log (N - n : ℕ) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    have h1p : (1 : ℝ) - (n : ℝ) / N = ((N - n : ℕ) : ℝ) / N := by
      rw [Nat.cast_sub hnN.le]; field_simp [hN_pos.ne']
    rw [h1p, Real.log_div hn_pos.ne' hN_pos.ne', Real.log_div hmn_pos.ne' hN_pos.ne',
      Nat.cast_sub hnN.le]
    field_simp [hN_pos.ne']
    ring
  have hlog_mono : Real.log ((N - n : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hmn_pos (by exact_mod_cast Nat.sub_le N n)
  have h2pi_nonneg : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by nlinarith [Real.two_le_pi])
  have hcast_sub : ((N - n : ℕ) : ℝ) = (N : ℝ) - (n : ℝ) := Nat.cast_sub hnN.le
  rw [hch_eq, hbin_eq, hcast_sub]
  rw [hcast_sub] at hfacm hlog_mono
  linarith

/-- Vanishing normalized Stirling correction: whenever $1 \le n_t < N_t$ eventually and
$n_t \to \infty$, $(N_t h(n_t / N_t) - \log\binom{N_t}{n_t}) / n_t \to 0$ (uniformly in $N_t$). -/
theorem tendsto_mul_binEntropy_sub_log_choose_div {N n : ℕ → ℕ}
    (hn_pos : ∀ᶠ t in atTop, 1 ≤ n t ∧ n t < N t) (hn_top : Tendsto n atTop atTop) :
    Tendsto (fun t ↦ ((N t : ℝ) * Real.binEntropy ((n t : ℝ) / N t) -
        Real.log ((N t).choose (n t) : ℝ)) / n t) atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun t ↦ (Real.log (n t : ℝ) / 2 + 2) / (n t : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ Real.log (n t : ℝ) / (n t : ℝ)) atTop (𝓝 0) :=
      (Real.isLittleO_log_id_atTop.comp_tendsto
        (tendsto_natCast_atTop_atTop.comp hn_top)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun t ↦ (2 : ℝ) / (n t : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn_top)
    have hsum : Tendsto (fun t ↦ (1 / 2 : ℝ) * (Real.log (n t : ℝ) / (n t : ℝ)) +
        (2 : ℝ) / (n t : ℝ)) atTop (𝓝 ((1 / 2 : ℝ) * 0 + 0)) :=
      (h1.const_mul (1 / 2)).add h2
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr (fun t ↦ by ring)
  refine squeeze_zero' ?_ ?_ hlog_div
  · filter_upwards [hn_pos] with t ⟨ht1, htN⟩
    exact div_nonneg (zero_le_mul_binEntropy_sub_log_choose ht1 htN) (Nat.cast_nonneg _)
  · filter_upwards [hn_pos] with t ⟨ht1, htN⟩
    exact div_le_div_of_nonneg_right (mul_binEntropy_sub_log_choose_le ht1 htN)
      (Nat.cast_nonneg _)

end StirlingBound

/-! ### 4. Finite-(N, n) score-information inequality -/

section FiniteScoreInfoBound

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma condDistrib_comp_left_ae_eq {α γ δ : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    [MeasurableSpace δ]
    {K : Ω → α} {T : Ω → δ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : α → γ} (hf : Measurable f) (hK : AEMeasurable K P) (hT : AEMeasurable T P) :
    condDistrib (f ∘ K) T P =ᵐ[P.map T] (condDistrib K T P).map f := by
  have : IsProbabilityMeasure (P.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT).mpr inferInstance
  refine condDistrib_ae_eq_of_measure_eq_compProd hT (hf.comp_aemeasurable hK) ?_
  have h1 := Measure.compProd_map (μ := P.map T) (κ := condDistrib K T P) hf
  rw [compProd_map_condDistrib hT hK,
    AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap hf).aemeasurable
      (hT.prodMk hK)] at h1
  exact h1.symm

private lemma toReal_mutualInfoRV_uniform_eq_log_card_sub_integral {α δ : Type*}
    [MeasurableSpace α] [Fintype α] [Nonempty α] [MeasurableSingletonClass α]
    [StandardBorelSpace α] [MeasurableSpace δ]
    {K : Ω → α} {T : Ω → δ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hK : AEMeasurable K P) (hT : AEMeasurable T P)
    (hlawK : P.map K = uniformOn (Set.univ : Set α)) :
    (mutualInfoRV K T P).toReal =
      Real.log (Fintype.card α) -
        ∫ t, InformationTheory.shannonEntropyReal (condDistrib K T P t) ∂(P.map T) := by
  have : IsProbabilityMeasure (P.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT).mpr inferInstance
  have : IsProbabilityMeasure (P.map K) :=
    (Measure.isProbabilityMeasure_map_iff hK).mpr inferInstance
  have hmi_eq : mutualInfoRV K T P =
      ∫⁻ t, klDiv (condDistrib K T P t) (uniformOn (Set.univ : Set α)) ∂(P.map T) := by
    rw [mutualInfoRV_comm hK hT, mutualInfoRV_def, mutualInfo_def,
      Measure.fst_map_prodMk₀ hT hK, Measure.snd_map_prodMk₀ hT hK,
      ← compProd_map_condDistrib hT hK, ← Measure.compProd_const,
      TauCeti.klDiv_compProd_right, hlawK]
    exact lintegral_congr fun t ↦ by rw [Kernel.const_apply]
  have hu_pos : ∀ k : α, (uniformOn (Set.univ : Set α)) {k} ≠ 0 := fun k ↦ by
    rw [uniformOn_univ, Measure.count_singleton, one_div]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hu_real (k : α) : (uniformOn (Set.univ : Set α)).real {k} = (Fintype.card α : ℝ)⁻¹ := by
    rw [Measure.real, uniformOn_univ, Measure.count_singleton, one_div,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hkl_fn (t : δ) :
      klDiv (condDistrib K T P t) (uniformOn (Set.univ : Set α)) =
        ENNReal.ofReal (Real.log (Fintype.card α) -
          InformationTheory.shannonEntropyReal (condDistrib K T P t)) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hu_pos]
    have hm1 : (uniformOn (Set.univ : Set α)).real Set.univ = 1 := probReal_univ
    have hm2 : (condDistrib K T P t).real Set.univ = 1 := probReal_univ
    rw [hm1, hm2, add_sub_cancel_right]
    congr 1
    rw [InformationTheory.shannonEntropyReal_def]
    have hlog_card : Real.log (Fintype.card α) =
        ∑ k : α, (condDistrib K T P t).real {k} * Real.log (Fintype.card α) := by
      rw [← Finset.sum_mul, sum_measureReal_singleton (s := Finset.univ)]
      simp [probReal_univ]
    have hsplit :
        ∑ k : α, (condDistrib K T P t).real {k} *
            Real.log ((condDistrib K T P t).real {k} / (uniformOn (Set.univ : Set α)).real {k}) =
          ∑ k : α, ((condDistrib K T P t).real {k} * Real.log (Fintype.card α) -
            Real.negMulLog ((condDistrib K T P t).real {k})) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hu_real k, Real.negMulLog]
      by_cases hk0 : (condDistrib K T P t).real {k} = 0
      · simp [hk0]
      · have hk_pos : 0 < (condDistrib K T P t).real {k} :=
          lt_of_le_of_ne measureReal_nonneg (Ne.symm hk0)
        rw [div_eq_mul_inv, inv_inv, Real.log_mul hk_pos.ne' hcard_pos.ne']
        ring
    rw [hsplit, Finset.sum_sub_distrib, ← hlog_card]
  let sh_fn : δ → ℝ := fun t ↦ InformationTheory.shannonEntropyReal (condDistrib K T P t)
  have hsh_meas : Measurable sh_fn := by
    dsimp only [sh_fn]
    simp_rw [InformationTheory.shannonEntropyReal_def]
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    exact Real.continuous_negMulLog.measurable.comp
      ((Kernel.measurable_coe _ (measurableSet_singleton k)).ennreal_toReal)
  have hsh_mem (t : δ) : sh_fn t ∈ Set.Icc (0 : ℝ) (Real.log (Fintype.card α)) :=
    ⟨InformationTheory.shannonEntropyReal_nonneg _,
      InformationTheory.shannonEntropyReal_le_log_card _⟩
  have hsh_int : Integrable sh_fn (P.map T) :=
    Integrable.of_mem_Icc 0 (Real.log (Fintype.card α)) hsh_meas.aemeasurable
      (Eventually.of_forall hsh_mem)
  have hdiff_int : Integrable (fun t ↦ Real.log (Fintype.card α) - sh_fn t) (P.map T) :=
    (integrable_const _).sub hsh_int
  have hdiff_nn (t : δ) : 0 ≤ Real.log (Fintype.card α) - sh_fn t :=
    sub_nonneg.mpr (hsh_mem t).2
  rw [hmi_eq, show (∫⁻ t, klDiv (condDistrib K T P t) (uniformOn (Set.univ : Set α)) ∂(P.map T)) =
    ∫⁻ t, ENNReal.ofReal (Real.log (Fintype.card α) - sh_fn t) ∂(P.map T)
      from lintegral_congr hkl_fn,
    ← ofReal_integral_eq_lintegral_ofReal hdiff_int (Eventually.of_forall hdiff_nn),
    ENNReal.toReal_ofReal (integral_nonneg hdiff_nn),
    integral_sub (integrable_const _) hsh_int, integral_const, probReal_univ, smul_eq_mul,
    one_mul]

private lemma shannonEntropyReal_bool_eq_binEntropy (μ : Measure Bool) [IsProbabilityMeasure μ] :
    InformationTheory.shannonEntropyReal μ = Real.binEntropy (μ.real {true}) := by
  have hcompl : ({true}ᶜ : Set Bool) = {false} := by ext b; cases b <;> simp
  have hsum : μ.real {true} + μ.real {false} = 1 := by
    have h := prob_add_prob_compl (μ := μ) (measurableSet_singleton true)
    rw [hcompl] at h
    have hr := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), ENNReal.toReal_one] at hr
    exact hr
  have hfalse : μ.real {false} = 1 - μ.real {true} := by linarith
  rw [InformationTheory.shannonEntropyReal_def, Fintype.sum_bool, hfalse,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

private lemma shannonEntropyReal_selector_le_sum {N n : ℕ}
    (ν : Measure (Selector N n)) [IsProbabilityMeasure ν] :
    InformationTheory.shannonEntropyReal ν ≤
      ∑ i : Fin N, Real.binEntropy ((ν.map (membershipIndicator i)).real {true}) := by
  let φ : Selector N n → (Fin N → Bool) := fun k i ↦ membershipIndicator i k
  have hφ_inj : Function.Injective φ := by
    intro k₁ k₂ h
    ext i
    have hi := congrFun h i
    simpa [φ, membershipIndicator_def] using hi
  have hpmf_eq : InformationTheory.shannonEntropyReal ν =
      InformationTheory.shannonEntropyReal (ν.map φ) := by
    have h1 : InformationTheory.shannonEntropyReal ν =
        InformationTheory.pmfShannonEntropyReal ν.toPMF := by
      conv_lhs => rw [← ν.toPMF_toMeasure]
      rw [InformationTheory.shannonEntropyReal_toMeasure]
    have h2 : InformationTheory.shannonEntropyReal (ν.map φ) =
        InformationTheory.pmfShannonEntropyReal (ν.toPMF.map φ) := by
      have hmap_to : ν.map φ = (ν.toPMF.map φ).toMeasure := by
        rw [← PMF.toMeasure_map (f := φ) ν.toPMF (measurable_of_countable _), ν.toPMF_toMeasure]
      rw [hmap_to, InformationTheory.shannonEntropyReal_toMeasure]
    rw [h1, h2, InformationTheory.pmfShannonEntropyReal_map_of_injective ν.toPMF hφ_inj]
  have hpi : InformationTheory.shannonEntropyReal (ν.map φ) =
      ∑ i : Fin N, InformationTheory.condEntropyRVReal (fun f : Fin N → Bool ↦ f i)
        (fun f (j : Fin i.val) ↦ f ⟨j.val, j.isLt.trans i.isLt⟩) (ν.map φ) := by
    have hid : InformationTheory.shannonEntropyReal (ν.map φ) =
        InformationTheory.shannonEntropyRVReal (fun (f : Fin N → Bool) (i : Fin N) ↦ f i)
          (ν.map φ) := by
      rw [InformationTheory.shannonEntropyRVReal_def, show (fun (f : Fin N → Bool) (i : Fin N) ↦
        f i) = id from rfl, Measure.map_id]
    rw [hid]
    exact InformationTheory.shannonEntropyRVReal_pi_fin (P := ν.map φ)
      fun i ↦ (measurable_pi_apply i).aemeasurable
  rw [hpmf_eq, hpi]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle := InformationTheory.condEntropyRVReal_le_shannonEntropyRVReal
    (U := fun f : Fin N → Bool ↦ f i)
    (V := fun f (j : Fin i.val) ↦ f ⟨j.val, j.isLt.trans i.isLt⟩)
    (P := ν.map φ) (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aemeasurable
  refine hle.trans_eq ?_
  rw [InformationTheory.shannonEntropyRVReal_def,
    Measure.map_map (measurable_pi_apply i) (measurable_of_countable _)]
  have hcomp : (fun f : Fin N → Bool ↦ f i) ∘ φ = membershipIndicator i := rfl
  rw [hcomp]
  have : IsProbabilityMeasure (ν.map (membershipIndicator i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_membershipIndicator i).aemeasurable).mpr
      inferInstance
  exact shannonEntropyReal_bool_eq_binEntropy _

/-- **Coordinate-sum versus full-vector mutual information bound**, valid for arbitrary real-valued
score vectors $T^N : \Omega \to (\mathrm{Fin}\,N \to \mathbb R)$:
$\sum_{i} I_P(U_i; T_i) \le I_P(T^N; K) + N h(\rho) - \log\binom{N}{n}$. -/
theorem sum_toReal_mutualInfoRV_coord_le_mutualInfoRV {N n : ℕ} (hnN : n ≤ N)
    {K : Ω → Selector N n} {T_vec : Ω → (Fin N → ℝ)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hK : Measurable K) (hT : Measurable T_vec)
    (hK_law : P.map K = uniformSelectorMeasure N n) :
    ∑ i : Fin N, (mutualInfoRV (fun ω ↦ membershipIndicator i (K ω))
        (fun ω ↦ T_vec ω i) P).toReal ≤
      (mutualInfoRV T_vec K P).toReal + (N : ℝ) * Real.binEntropy (selectorDensity N n) -
        Real.log (Nat.choose N n : ℝ) := by
  have : Nonempty (Selector N n) := Selector.nonempty_of_le hnN
  have : IsProbabilityMeasure (P.map T_vec) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hρ : selectorDensity N n ∈ Set.Icc (0 : ℝ) 1 := selectorDensity_mem_Icc hnN
  have hK_unif : P.map K = uniformOn (Set.univ : Set (Selector N n)) := by
    rw [hK_law, uniformSelectorMeasure_def]
  have hfull :
      (mutualInfoRV T_vec K P).toReal =
        Real.log (Nat.choose N n : ℝ) -
          ∫ t, InformationTheory.shannonEntropyReal (condDistrib K T_vec P t) ∂(P.map T_vec) := by
    rw [mutualInfoRV_comm hT.aemeasurable hK.aemeasurable,
      toReal_mutualInfoRV_uniform_eq_log_card_sub_integral hK.aemeasurable hT.aemeasurable hK_unif,
      Selector.card N n]
  have hcoord (i : Fin N) :
      (mutualInfoRV (fun ω ↦ membershipIndicator i (K ω)) (fun ω ↦ T_vec ω i) P).toReal =
        Real.binEntropy (selectorDensity N n) -
          ∫ t_i, Real.binEntropy ((condDistrib (fun ω ↦ membershipIndicator i (K ω))
            (fun ω ↦ T_vec ω i) P t_i).real {true}) ∂(P.map fun ω ↦ T_vec ω i) := by
    have : IsProbabilityMeasure (P.map fun ω ↦ T_vec ω i) :=
      (Measure.isProbabilityMeasure_map_iff ((measurable_pi_apply i).comp hT).aemeasurable).mpr
        inferInstance
    have hUi_law : P.map (fun ω ↦ membershipIndicator i (K ω)) =
        bernoulliProb (selectorDensity N n) := by
      change P.map (membershipIndicator i ∘ K) = _
      rw [← Measure.map_map (measurable_membershipIndicator i) hK, hK_law,
        map_membershipIndicator_uniformSelectorMeasure hnN i]
    have hcomm := mutualInfoRV_comm
      ((measurable_membershipIndicator i).comp hK).aemeasurable
      ((measurable_pi_apply i).comp hT).aemeasurable (P := P)
    have hmem := mutualInfoRV_membership_toReal_eq_binEntropy_sub (P := P) hρ
      ((measurable_pi_apply i).comp hT).aemeasurable
      ((measurable_membershipIndicator i).comp hK).aemeasurable hUi_law
    simpa only [Function.comp_def] using (congrArg ENNReal.toReal hcomm).trans hmem
  have hvec (i : Fin N) :
      (mutualInfoRV (fun ω ↦ membershipIndicator i (K ω)) T_vec P).toReal =
        Real.binEntropy (selectorDensity N n) -
          ∫ t, Real.binEntropy ((condDistrib (fun ω ↦ membershipIndicator i (K ω))
            T_vec P t).real {true}) ∂(P.map T_vec) := by
    have hUi_law : P.map (fun ω ↦ membershipIndicator i (K ω)) =
        bernoulliProb (selectorDensity N n) := by
      change P.map (membershipIndicator i ∘ K) = _
      rw [← Measure.map_map (measurable_membershipIndicator i) hK, hK_law,
        map_membershipIndicator_uniformSelectorMeasure hnN i]
    have hcomm := mutualInfoRV_comm ((measurable_membershipIndicator i).comp hK).aemeasurable
      hT.aemeasurable (P := P)
    have hmem := mutualInfoRV_membership_toReal_eq_binEntropy_sub (P := P) hρ hT.aemeasurable
      ((measurable_membershipIndicator i).comp hK).aemeasurable hUi_law
    simpa only [Function.comp_def] using (congrArg ENNReal.toReal hcomm).trans hmem
  have hdp (i : Fin N) :
      ∫ t, Real.binEntropy ((condDistrib (fun ω ↦ membershipIndicator i (K ω))
          T_vec P t).real {true}) ∂(P.map T_vec) ≤
        ∫ t_i, Real.binEntropy ((condDistrib (fun ω ↦ membershipIndicator i (K ω))
          (fun ω ↦ T_vec ω i) P t_i).real {true}) ∂(P.map fun ω ↦ T_vec ω i) := by
    have hmi_le : mutualInfoRV (fun ω ↦ membershipIndicator i (K ω)) (fun ω ↦ T_vec ω i) P ≤
        mutualInfoRV (fun ω ↦ membershipIndicator i (K ω)) T_vec P := by
      change mutualInfoRV _ ((fun t : Fin N → ℝ ↦ t i) ∘ T_vec) P ≤ _
      exact mutualInfoRV_comp_right_le (measurable_pi_apply i)
        ((measurable_membershipIndicator i).comp hK).aemeasurable hT.aemeasurable
    have hfin : mutualInfoRV (fun ω ↦ membershipIndicator i (K ω)) T_vec P ≠ ∞ := by
      have hcard := mutualInfoRV_fintype_le_log_card (P := P)
        ((measurable_membershipIndicator i).comp hK).aemeasurable hT.aemeasurable
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcard
    have htoReal := ENNReal.toReal_mono hfin hmi_le
    rw [hcoord i, hvec i] at htoReal
    linarith
  have hsub_fiber (t : Fin N → ℝ) :
      InformationTheory.shannonEntropyReal (condDistrib K T_vec P t) ≤
        ∑ i : Fin N, Real.binEntropy (((condDistrib K T_vec P t).map
          (membershipIndicator i)).real {true}) :=
    shannonEntropyReal_selector_le_sum (condDistrib K T_vec P t)
  have hae_coord (i : Fin N) :
      (fun t ↦ Real.binEntropy (((condDistrib K T_vec P t).map
          (membershipIndicator i)).real {true})) =ᵐ[P.map T_vec]
        fun t ↦ Real.binEntropy ((condDistrib (fun ω ↦ membershipIndicator i (K ω))
          T_vec P t).real {true}) := by
    have hcd := condDistrib_comp_left_ae_eq (P := P) (f := membershipIndicator i)
      (measurable_membershipIndicator i) hK.aemeasurable hT.aemeasurable
    filter_upwards [hcd] with t ht
    change Real.binEntropy (((condDistrib K T_vec P t).map (membershipIndicator i)).real {true}) =
      Real.binEntropy ((condDistrib (membershipIndicator i ∘ K) T_vec P t).real {true})
    rw [ht, Kernel.map_apply _ (measurable_membershipIndicator i)]
  have hint_sh :
      Integrable (fun t ↦ InformationTheory.shannonEntropyReal (condDistrib K T_vec P t))
        (P.map T_vec) := by
    have hm :
        Measurable (fun t ↦ InformationTheory.shannonEntropyReal (condDistrib K T_vec P t)) := by
      simp_rw [InformationTheory.shannonEntropyReal_def]
      exact Finset.measurable_sum Finset.univ fun k _ ↦ Real.continuous_negMulLog.measurable.comp
        ((Kernel.measurable_coe _ (measurableSet_singleton k)).ennreal_toReal)
    exact Integrable.of_mem_Icc 0 (Real.log (Fintype.card (Selector N n))) hm.aemeasurable
      (Eventually.of_forall fun t ↦ ⟨InformationTheory.shannonEntropyReal_nonneg _,
        InformationTheory.shannonEntropyReal_le_log_card _⟩)
  have hint_bin (i : Fin N) :
      Integrable (fun t ↦ Real.binEntropy ((condDistrib (fun ω ↦ membershipIndicator i (K ω))
        T_vec P t).real {true})) (P.map T_vec) := by
    have hm : Measurable (fun t ↦ Real.binEntropy ((condDistrib
        (fun ω ↦ membershipIndicator i (K ω)) T_vec P t).real {true})) :=
      Real.binEntropy_continuous.measurable.comp
        ((Kernel.measurable_coe _ (measurableSet_singleton true)).ennreal_toReal)
    exact Integrable.of_mem_Icc 0 (Real.log 2) hm.aemeasurable
      (Eventually.of_forall fun t ↦
        ⟨Real.binEntropy_nonneg measureReal_nonneg measureReal_le_one, Real.binEntropy_le_log_two⟩)
  have hint_map_bin (i : Fin N) :
      Integrable (fun t ↦ Real.binEntropy (((condDistrib K T_vec P t).map
        (membershipIndicator i)).real {true})) (P.map T_vec) :=
    (hint_bin i).congr (hae_coord i).symm
  have hsum_ent :
      ∫ t, InformationTheory.shannonEntropyReal (condDistrib K T_vec P t) ∂(P.map T_vec) ≤
        ∑ i : Fin N, ∫ t_i, Real.binEntropy ((condDistrib
          (fun ω ↦ membershipIndicator i (K ω)) (fun ω ↦ T_vec ω i) P t_i).real {true})
          ∂(P.map fun ω ↦ T_vec ω i) := by
    calc ∫ t, InformationTheory.shannonEntropyReal (condDistrib K T_vec P t) ∂(P.map T_vec)
        ≤ ∫ t, ∑ i : Fin N, Real.binEntropy (((condDistrib K T_vec P t).map
            (membershipIndicator i)).real {true}) ∂(P.map T_vec) :=
          integral_mono hint_sh (integrable_finsetSum Finset.univ fun i _ ↦ hint_map_bin i)
            hsub_fiber
      _ = ∑ i : Fin N, ∫ t, Real.binEntropy (((condDistrib K T_vec P t).map
            (membershipIndicator i)).real {true}) ∂(P.map T_vec) :=
          integral_finsetSum Finset.univ fun i _ ↦ hint_map_bin i
      _ = ∑ i : Fin N, ∫ t, Real.binEntropy ((condDistrib
            (fun ω ↦ membershipIndicator i (K ω)) T_vec P t).real {true}) ∂(P.map T_vec) := by
          refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (hae_coord i)
      _ ≤ ∑ i : Fin N, ∫ t_i, Real.binEntropy ((condDistrib
            (fun ω ↦ membershipIndicator i (K ω)) (fun ω ↦ T_vec ω i) P t_i).real {true})
            ∂(P.map fun ω ↦ T_vec ω i) :=
          Finset.sum_le_sum fun i _ ↦ hdp i
  simp_rw [hcoord, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  linarith [hfull, hsum_ent]

private lemma measurable_coord_eval {N : ℕ} {T_vec : Ω → (Fin N → ℝ)} {J : Ω → Fin N}
    (hT : Measurable T_vec) (hJ : Measurable J) : Measurable (fun ω ↦ T_vec ω (J ω)) := by
  intro s hs
  have hpre : (fun ω ↦ T_vec ω (J ω)) ⁻¹' s =
      ⋃ j : Fin N, J ⁻¹' {j} ∩ (fun ω ↦ T_vec ω j) ⁻¹' s := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨J ω, rfl, h⟩, fun ⟨j, hj, h⟩ ↦ hj ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun j ↦
    (hJ (measurableSet_singleton j)).inter (((measurable_pi_apply j).comp hT) hs)

/-- **Non-asymptotic normalized score-information inequality**: in the random-fact model with
`1 ≤ n < N` and `ρ = n / N`,
`klDiv (bernoulliProb α) (bernoulliProb (ρ * α + (1 - ρ) * β))` and
`weightedJSDivReal ρ P Q / ρ` are bounded by `(I(T^N; K) + N h(ρ) - log(N.choose n)) / n`. -/
theorem klDiv_bernoulliProb_le_randomFact_budget {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N)
    {K : Ω → Selector N n} {T_vec : Ω → (Fin N → ℝ)} {J : Ω → Fin N}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hK : Measurable K) (hT : Measurable T_vec) (hJ : Measurable J)
    (hK_law : P.map K = uniformSelectorMeasure N n)
    (hJ_law : P.map J = uniformOn (Set.univ : Set (Fin N)))
    (hind : J ⟂ᵢ[P] (fun ω ↦ (K ω, T_vec ω))) (τ : ℝ) :
    let U : Ω → Bool := fun ω ↦ membershipIndicator (J ω) (K ω)
    let T : Ω → ℝ := fun ω ↦ T_vec ω (J ω)
    let ρ : ℝ := selectorDensity N n
    let α : ℝ := factRecall U T P τ
    let β : ℝ := falsePositiveRate U T P τ
    weightedJSDivReal ρ (condDistrib T U P true) (condDistrib T U P false) / ρ ≤
        (mutualInfoRV T_vec K P).toReal / (n : ℝ) +
          ((N : ℝ) * Real.binEntropy ρ - Real.log (Nat.choose N n : ℝ)) / (n : ℝ) ∧
      klDiv (bernoulliProb α) (bernoulliProb (ρ * α + (1 - ρ) * β)) ≤
        ENNReal.ofReal ((mutualInfoRV T_vec K P).toReal / (n : ℝ) +
          ((N : ℝ) * Real.binEntropy ρ - Real.log (Nat.choose N n : ℝ)) / (n : ℝ)) := by
  intro U T ρ α β
  have hN_pos : 0 < N := by omega
  have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  have hρ_ioo : ρ ∈ Set.Ioo (0 : ℝ) 1 := selectorDensity_mem_Ioo hn hnN
  have hρ_cc : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ_ioo.1.le, hρ_ioo.2.le⟩
  have hJK_ind : J ⟂ᵢ[P] K := hind.comp measurable_id measurable_fst
  have ⟨hlawU, hUJ_ind⟩ :=
    map_membershipIndicator_comp_and_indepFun hnN.le hK hJ hK_law hJ_law hJK_ind
  have hU_meas : Measurable U :=
    (measurable_of_countable (fun p : Fin N × Selector N n ↦
      membershipIndicator p.1 p.2)).comp (hJ.prodMk hK)
  have hT_meas : Measurable T := measurable_coord_eval hT hJ
  have hjs_eq_mi :
      weightedJSDiv ρ (condDistrib T U P true) (condDistrib T U P false) = mutualInfoRV T U P :=
    (mutualInfoRV_membership_eq_weightedJSDiv hρ_cc hT_meas.aemeasurable hU_meas.aemeasurable
      hlawU).symm
  have hmi_TJ : mutualInfoRV U T P ≤ condMutualInfoRV U T J P := by
    have h1 : mutualInfoRV U T P ≤ mutualInfoRV U (fun ω ↦ (J ω, T ω)) P :=
      mutualInfoRV_comp_right_le measurable_snd hU_meas.aemeasurable
        (hJ.prodMk hT_meas).aemeasurable
    have h2 : mutualInfoRV U (fun ω ↦ (J ω, T ω)) P =
        mutualInfoRV U J P + condMutualInfoRV U T J P :=
      mutualInfoRV_prod_right_eq_add_condMutualInfoRV hU_meas.aemeasurable hT_meas.aemeasurable
        hJ.aemeasurable
    have h0 : mutualInfoRV U J P = 0 :=
      (mutualInfoRV_eq_zero_iff_indepFun hU_meas.aemeasurable hJ.aemeasurable).mpr hUJ_ind
    rw [h2, h0, zero_add] at h1
    exact h1
  let fx : (Selector N n × (Fin N → ℝ)) × Fin N → Bool := fun q ↦ membershipIndicator q.2 q.1.1
  let fy : (Selector N n × (Fin N → ℝ)) × Fin N → ℝ := fun q ↦ q.1.2 q.2
  have hfx : Measurable fx := (measurable_of_countable (fun p : Fin N × Selector N n ↦
    membershipIndicator p.1 p.2)).comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  have hfy : Measurable fy := by
    intro s hs
    have hpre : fy ⁻¹' s = ⋃ j : Fin N,
        ((fun q : (Selector N n × (Fin N → ℝ)) × Fin N ↦ q.2) ⁻¹' {j}) ∩
          ((fun q : (Selector N n × (Fin N → ℝ)) × Fin N ↦ q.1.2 j) ⁻¹' s) := by
      ext ⟨⟨k, t⟩, j⟩
      simp only [fy, Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨j, rfl, h⟩, fun ⟨j', hj, h⟩ ↦ hj ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun j ↦
      (measurable_snd (measurableSet_singleton j)).inter
        (((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)) hs)
  have hcmi_sum :
      condMutualInfoRV U T J P =
        (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
          mutualInfoRV (fun ω ↦ membershipIndicator i (K ω)) (fun ω ↦ T_vec ω i) P := by
    have hunif : ∀ j : Fin N, P (J ⁻¹' {j}) = (Fintype.card (Fin N) : ℝ≥0∞)⁻¹ := fun j ↦ by
      rw [Fintype.card_fin]; exact prob_uniformOn_fin_eq hJ hJ_law j
    have h := condMutualInfoRV_uniform_fintype_eq_sum (hK.prodMk hT) hJ hfx hfy hind.symm hunif
    simpa only [Fintype.card_fin, fx, fy] using h
  have hmi_le_sum_enn :
      weightedJSDiv ρ (condDistrib T U P true) (condDistrib T U P false) ≤
        (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
          mutualInfoRV (fun ω ↦ membershipIndicator i (K ω)) (fun ω ↦ T_vec ω i) P := by
    rw [hjs_eq_mi, mutualInfoRV_comm hT_meas.aemeasurable hU_meas.aemeasurable, ← hcmi_sum]
    exact hmi_TJ
  have hmi_fin (i : Fin N) :
      mutualInfoRV (fun ω ↦ membershipIndicator i (K ω)) (fun ω ↦ T_vec ω i) P ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (mutualInfoRV_fintype_le_log_card ((measurable_membershipIndicator i).comp hK).aemeasurable
        ((measurable_pi_apply i).comp hT).aemeasurable)
  have hsum_ne_top :
      (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
        mutualInfoRV (fun ω ↦ membershipIndicator i (K ω)) (fun ω ↦ T_vec ω i) P ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hN_pos.ne'))
      (ENNReal.sum_ne_top.mpr fun i _ ↦ hmi_fin i)
  have hjs_real_le :
      weightedJSDivReal ρ (condDistrib T U P true) (condDistrib T U P false) ≤
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          (mutualInfoRV (fun ω ↦ membershipIndicator i (K ω)) (fun ω ↦ T_vec ω i) P).toReal := by
    have hto := ENNReal.toReal_mono hsum_ne_top hmi_le_sum_enn
    rwa [← weightedJSDivReal_def, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_sum (fun i _ ↦ hmi_fin i)] at hto
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_bound := sum_toReal_mutualInfoRV_coord_le_mutualInfoRV hnN.le hK hT hK_law
  have hjs_div_le :
      weightedJSDivReal ρ (condDistrib T U P true) (condDistrib T U P false) / ρ ≤
        (mutualInfoRV T_vec K P).toReal / (n : ℝ) +
          ((N : ℝ) * Real.binEntropy ρ - Real.log (Nat.choose N n : ℝ)) / (n : ℝ) := by
    calc weightedJSDivReal ρ (condDistrib T U P true) (condDistrib T U P false) / ρ
        ≤ ((N : ℝ)⁻¹ * ∑ i : Fin N,
            (mutualInfoRV (fun ω ↦ membershipIndicator i (K ω))
              (fun ω ↦ T_vec ω i) P).toReal) / ((n : ℝ) / (N : ℝ)) := by
            rw [← selectorDensity_def]
            exact div_le_div_of_nonneg_right hjs_real_le hρ_ioo.1.le
      _ = (∑ i : Fin N, (mutualInfoRV (fun ω ↦ membershipIndicator i (K ω))
            (fun ω ↦ T_vec ω i) P).toReal) / (n : ℝ) := by
            field_simp [hN_ne, hn_pos.ne']
      _ ≤ ((mutualInfoRV T_vec K P).toReal + (N : ℝ) * Real.binEntropy ρ -
            Real.log (Nat.choose N n : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right hsum_bound hn_pos.le
      _ = (mutualInfoRV T_vec K P).toReal / (n : ℝ) +
            ((N : ℝ) * Real.binEntropy ρ - Real.log (Nat.choose N n : ℝ)) / (n : ℝ) := by ring
  refine ⟨hjs_div_le, ?_⟩
  have hpos_true : P (U ⁻¹' {true}) ≠ 0 := by
    rw [← Measure.map_apply hU_meas (measurableSet_singleton true), hlawU,
      bernoulliProb_apply_true hρ_cc]
    exact (ENNReal.ofReal_pos.mpr hρ_ioo.1).ne'
  have hpos_false : P (U ⁻¹' {false}) ≠ 0 := by
    rw [← Measure.map_apply hU_meas (measurableSet_singleton false), hlawU,
      bernoulliProb_apply_false hρ_cc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hρ_ioo.2)).ne'
  have hdp_thresh :
      binaryWeightedJSDiv ρ α β ≤
        weightedJSDivReal ρ (condDistrib T U P true) (condDistrib T U P false) := by
    rw [binaryWeightedJSDiv_def,
      ← condDistrib_acceptAtThreshold_true hU_meas hT_meas hpos_true τ,
      ← condDistrib_acceptAtThreshold_false hU_meas hT_meas hpos_false τ,
      condDistrib_bool_eq_map_cond ((measurable_acceptAtThreshold τ).comp hT_meas) hU_meas
        hpos_true,
      condDistrib_bool_eq_map_cond ((measurable_acceptAtThreshold τ).comp hT_meas) hU_meas
        hpos_false,
      condDistrib_bool_eq_map_cond hT_meas hU_meas hpos_true,
      condDistrib_bool_eq_map_cond hT_meas hU_meas hpos_false,
      ← Measure.map_map (measurable_acceptAtThreshold τ) hT_meas,
      ← Measure.map_map (measurable_acceptAtThreshold τ) hT_meas]
    have : IsProbabilityMeasure ((P[|U ⁻¹' {true}]).map T) := by
      have : IsProbabilityMeasure (P[|U ⁻¹' {true}]) := cond_isProbabilityMeasure hpos_true
      exact (Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure ((P[|U ⁻¹' {false}]).map T) := by
      have : IsProbabilityMeasure (P[|U ⁻¹' {false}]) := cond_isProbabilityMeasure hpos_false
      exact (Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable).mpr inferInstance
    exact weightedJSDivReal_map_le hρ_cc _ _ (measurable_acceptAtThreshold τ)
  have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := factRecall_mem_Icc τ
  have hβ_mem : β ∈ Set.Icc (0 : ℝ) 1 := falsePositiveRate_mem_Icc τ
  have hm_mem : ρ * α + (1 - ρ) * β ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨add_nonneg (mul_nonneg hρ_cc.1 hα_mem.1) (mul_nonneg (sub_nonneg.mpr hρ_cc.2) hβ_mem.1),
      by nlinarith [hρ_cc.1, hρ_cc.2, hα_mem.2, hβ_mem.2]⟩
  have hkl_ne_top : klDiv (bernoulliProb α) (bernoulliProb (ρ * α + (1 - ρ) * β)) ≠ ∞ := by
    rcases hm_mem.1.eq_or_lt with hm0 | hm_pos
    · have hα0 : α = 0 := by nlinarith [hα_mem.1, hβ_mem.1, hρ_ioo.1, hρ_ioo.2]
      have harg1 : bernoulliProb α = bernoulliProb 0 := by rw [hα0]
      have harg2 : bernoulliProb (ρ * α + (1 - ρ) * β) = bernoulliProb 0 := by rw [← hm0]
      rw [harg1, harg2, klDiv_self]; simp
    · rcases hm_mem.2.eq_or_lt with hm1 | hm_lt1
      · have hα1 : α = 1 := by nlinarith [hα_mem.2, hβ_mem.2, hρ_ioo.1, hρ_ioo.2]
        have harg1 : bernoulliProb α = bernoulliProb 1 := by rw [hα1]
        have harg2 : bernoulliProb (ρ * α + (1 - ρ) * β) = bernoulliProb 1 := by rw [hm1]
        rw [harg1, harg2, klDiv_self]; simp
      · rw [klDiv_bernoulliProb_of_mem_Ioo hα_mem ⟨hm_pos, hm_lt1⟩]
        exact ENNReal.ofReal_ne_top
  have hkl_toReal_le :
      (klDiv (bernoulliProb α) (bernoulliProb (ρ * α + (1 - ρ) * β))).toReal ≤
        (mutualInfoRV T_vec K P).toReal / (n : ℝ) +
          ((N : ℝ) * Real.binEntropy ρ - Real.log (Nat.choose N n : ℝ)) / (n : ℝ) := by
    calc (klDiv (bernoulliProb α) (bernoulliProb (ρ * α + (1 - ρ) * β))).toReal
        ≤ binaryWeightedJSDiv ρ α β / ρ :=
          (le_div_iff₀' hρ_ioo.1).mpr
            (mul_klDiv_bernoulliProb_le_binaryWeightedJSDiv hρ_cc hα_mem hβ_mem)
      _ ≤ weightedJSDivReal ρ (condDistrib T U P true) (condDistrib T U P false) / ρ :=
          div_le_div_of_nonneg_right hdp_thresh hρ_ioo.1.le
      _ ≤ _ := hjs_div_le
  rw [← ENNReal.ofReal_toReal hkl_ne_top]
  exact ENNReal.ofReal_le_ofReal hkl_toReal_le

end FiniteScoreInfoBound

end Papers.arxiv_2610_16233
