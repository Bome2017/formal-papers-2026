module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongju Park, Zhenyao Ye, Shuo Chen, "A Fast
   Screening Approach for High-dimensional Outcomes and High-dimensional Predictors",
   arXiv:2606.03018 (v1), https://arxiv.org/abs/2606.03018. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-!
# Bipartite Graph Structure, Outcome-Wise Screening Bounds, and $\lambda$-Density

This module formalizes the outcome-wise union screening bounds, bipartite quasi-biclique subgraph
models, $\lambda$-density optimization theory, variable-screening evaluation metrics,
hard-thresholding signal-to-noise ratio (SNR) cutoff derivations, binary edge $F_1$ cutoffs,
Fisher's $Z$-transformation, and block-Bernoulli Kullback-Leibler (KL) divergence from Sections 1,
2.1, 2.2, 3, and 6.1–6.5 of Park, Ye, and Chen (arXiv:2606.03018v1) under standard Lean axioms.

## Main declarations

* `trueModel`, `outcomeTrueModel`, `rectTrueModel`, `screenedUnion`,
  `le_prob_mem_outcome_screened`, `prob_not_mem_screenedUnion_le`,
  `one_sub_le_prob_mem_screenedUnion`, `prop_one_product_lower_bound`,
  `prop_one_union_screening_lower_bound`, `prop_one_union_screening_nonvacuous`:
  outcome-wise independent screening and union bounds with a non-degenerate witness.
* `QuasiBicliqueSubgraph`, `PairwiseDisjointSubgraphs`, `trueSubmodel`, `assocPredictors`,
  `assocResponses`, `subgraphBlocks`, `latentEdgeProb`, `singleSubgraph_marginal_prob_iff`:
  quasi-biclique subgraphs, disjoint block cardinality bounds, and latent edge probabilities.
* `truncCorr`, `rectWeight`, `rectArea`, `lambdaDensity`, `neg_log_lambdaDensity`,
  `lambdaOptimalitySet`, `IsLambdaDensityMaximizer`, `prop_two_lambda_density_maximizer`,
  `prop_two_exists_maximizer_iff_nonempty`, `prop_two_lambdaOptimalitySet_characterization`,
  `homogeneousBlock_lambdaOptimalitySet_eq_Ico`: $\lambda$-density optimality locus $\Lambda(B_0)$.
* `screeningSensitivity`, `screeningPrecision`, `screeningF1Score`, `screeningF1Score_eq_one_iff`:
  joint predictor-response screening sensitivity, precision, and $F_1$-score.
* `hardThresholdDelta`, `hardThresholdRawSNR`, `hardThresholdObjective`,
  `hardThresholdObjectiveRepaired`, `hardThreshold_signal_var_coeff`,
  `hardThreshold_noise_var_coeff`, `hardThreshold_noise_var_coeff_erratum_counterexample`,
  `binaryEdgePrecision`, `binaryEdgeF1`, `fisherZ`, `binaryBernoulliKL`, `bernoulliEntropy`,
  `blockBernoulliKL`, `blockBernoulliEntropy`: cutoff derivations, Fisher's $Z$, and
  block-Bernoulli KL divergence reusing `InformationTheory.binaryKLDiv`.

## Source correspondence

* Sections 1 & 6.1, Proposition 1 (`\label{prop:1}`, lines 178–190, 1005–1007):
  `prop_one_product_lower_bound`, `prop_one_union_screening_lower_bound`.
* Section 2.1 (`\label{subsec:21}`, lines 234–273, 1155):
  `QuasiBicliqueSubgraph`, `trueSubmodel`, `singleSubgraph_marginal_prob_iff`.
* Sections 2.2 & 6.2 (`\label{eq:den}`, lines 307–360, 1009–1032):
  `lambdaDensity`, `neg_log_lambdaDensity`, `prop_two_lambda_density_maximizer`,
  `prop_two_lambdaOptimalitySet_characterization`, `homogeneousBlock_lambdaOptimalitySet_eq_Ico`.
* Section 3 (`\label{sec:4}`, lines 608–618) & Sections 6.3–6.5:
  `screeningF1Score_eq_one_iff`, `hardThresholdRawSNR_sq_eq`, `binaryEdgeF1_eq`,
  `fisherZ_strictMonoOn`, `blockBernoulliKL_nonneg`.

## Formalization Notes

* Section 6.3 (`\label{eq:ep1}`, `main.tex` lines 1068 and 1157, `arXiv:2606.03018v1`): the noise
  variance weight in the denominator of the hard-thresholding SNR objective is displayed as
  $1 + 2(1 - \delta_2)/\delta$ instead of the exact algebraic reduction
  $-1 + 2(1 - \delta_2)/\delta$ from line 1140. See `hardThreshold_noise_var_coeff`,
  `hardThresholdRawSNR_sq_eq`, `hardThreshold_noise_var_coeff_erratum_counterexample`, and
  `Papers/arxiv_2606_03018/README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace Papers.arxiv_2606_03018
noncomputable section

/-! ### Section 1 & Section 6.1: Outcome-Wise Independent Screening and Union Bound -/

/-- Joint active set $\mathcal{M} = \{(i, j) : \beta_{ij} \neq 0\}$ of nonzero coefficients. -/
def trueModel {p q : ℕ} (β : Fin p → Fin q → ℝ) : Finset (Fin p × Fin q) :=
  Finset.univ.filter (fun ij ↦ β ij.1 ij.2 ≠ 0)
@[simp] theorem mem_trueModel {p q : ℕ} (β : Fin p → Fin q → ℝ) (ij : Fin p × Fin q) :
    ij ∈ trueModel β ↔ β ij.1 ij.2 ≠ 0 := by simp [trueModel]
/-- Outcome-specific active predictor set $\mathcal{M}_j = \{i : (i, j) \in \mathcal{M}\}$. -/
def outcomeTrueModel {p q : ℕ} (β : Fin p → Fin q → ℝ) (j : Fin q) : Finset (Fin p) :=
  Finset.univ.filter (fun i ↦ β i j ≠ 0)
@[simp] theorem mem_outcomeTrueModel {p q : ℕ} (β : Fin p → Fin q → ℝ) (j : Fin q) (i : Fin p) :
    i ∈ outcomeTrueModel β j ↔ β i j ≠ 0 := by simp [outcomeTrueModel]
/-- Equivalence between membership in $\mathcal{M}_j$ and membership in $\mathcal{M}$. -/
theorem mem_outcomeTrueModel_iff_mem_trueModel {p q : ℕ} (β : Fin p → Fin q → ℝ)
    (i : Fin p) (j : Fin q) : i ∈ outcomeTrueModel β j ↔ (i, j) ∈ trueModel β := by simp
/-- Upper-left rectangular active model $\{(i, j) : i < p_0 \text{ and } j < q_0\}$. -/
def rectTrueModel (p q p₀ q₀ : ℕ) : Finset (Fin p × Fin q) :=
  Finset.univ.filter (fun ij ↦ ij.1.val < p₀ ∧ ij.2.val < q₀)
@[simp] theorem mem_rectTrueModel {p q p₀ q₀ : ℕ} (ij : Fin p × Fin q) :
    ij ∈ rectTrueModel p q p₀ q₀ ↔ ij.1.val < p₀ ∧ ij.2.val < q₀ := by simp [rectTrueModel]
/-- Union $\widehat{\mathcal{M}} = \bigcup_{j=1}^q \widehat{\mathcal{M}}_j$ of screened sets. -/
def screenedUnion {Ω : Type*} {p q : ℕ} (Mhat : Ω → Fin q → Finset (Fin p)) (ω : Ω) :
    Finset (Fin p) := Finset.univ.biUnion (fun j ↦ Mhat ω j)
@[simp] theorem mem_screenedUnion {Ω : Type*} {p q : ℕ} (Mhat : Ω → Fin q → Finset (Fin p))
    (ω : Ω) (i : Fin p) : i ∈ screenedUnion Mhat ω ↔ ∃ j : Fin q, i ∈ Mhat ω j := by
  simp [screenedUnion]
/-- Exclusion from the screened union is the intersection of outcome-wise exclusion events. -/
theorem setOf_not_mem_screenedUnion {Ω : Type*} {p q : ℕ}
    (Mhat : Ω → Fin q → Finset (Fin p)) (i : Fin p) :
    {ω | i ∉ screenedUnion Mhat ω} = ⋂ j : Fin q, {ω | i ∈ Mhat ω j}ᶜ := by
  ext ω; simp
/-- The screened union has cardinality $p$ if and only if it equals `Finset.univ`. -/
theorem screenedUnion_card_eq_iff_eq_univ {Ω : Type*} {p q : ℕ}
    (Mhat : Ω → Fin q → Finset (Fin p)) (ω : Ω) :
    (screenedUnion Mhat ω).card = p ↔ screenedUnion Mhat ω = Finset.univ := by
  simpa using Finset.card_eq_iff_eq_univ (screenedUnion Mhat ω)
/-- Full cardinality of the screened union is the intersection of predictor inclusion events. -/
theorem setOf_screenedUnion_card_eq {Ω : Type*} {p q : ℕ} (Mhat : Ω → Fin q → Finset (Fin p)) :
    {ω | (screenedUnion Mhat ω).card = p} = ⋂ i : Fin p, {ω | i ∈ screenedUnion Mhat ω} := by
  ext ω; simp [screenedUnion_card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
/-- The complement of the full-cardinality event is the union of predictor exclusion events. -/
theorem compl_setOf_screenedUnion_card_eq {Ω : Type*} {p q : ℕ}
    (Mhat : Ω → Fin q → Finset (Fin p)) :
    {ω | (screenedUnion Mhat ω).card = p}ᶜ = ⋃ i : Fin p, {ω | i ∉ screenedUnion Mhat ω} := by
  rw [setOf_screenedUnion_card_eq, compl_iInter]; rfl
/-- Lower bound on outcome-wise screening selection probability. -/
theorem le_prob_mem_outcome_screened {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p q : ℕ} (β : Fin p → Fin q → ℝ) (Mhat : Ω → Fin q → Finset (Fin p))
    {ξ₁ ξ₂ : ℝ} (hξ : ξ₂ ≤ 1 - ξ₁) (i : Fin p) (j : Fin q)
    (hprob : P.real {ω | i ∈ Mhat ω j} = if i ∈ outcomeTrueModel β j then 1 - ξ₁ else ξ₂) :
    ξ₂ ≤ P.real {ω | i ∈ Mhat ω j} := by
  rw [hprob]; split_ifs <;> [exact hξ; exact le_rfl]
/-- Exclusion bound $\mathbb{P}(i \notin \widehat{\mathcal{M}}) \leq (1 - \xi_2)^q$. -/
theorem prob_not_mem_screenedUnion_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p q : ℕ} (Mhat : Ω → Fin q → Finset (Fin p)) {ξ₂ : ℝ} (i : Fin p)
    (hindep : iIndepSet (fun j : Fin q ↦ {ω | i ∈ Mhat ω j}) P)
    (hmeas : ∀ j : Fin q, MeasurableSet {ω | i ∈ Mhat ω j})
    (hle : ∀ j : Fin q, ξ₂ ≤ P.real {ω | i ∈ Mhat ω j}) :
    P.real {ω | i ∉ screenedUnion Mhat ω} ≤ (1 - ξ₂) ^ q := by
  rw [setOf_not_mem_screenedUnion]
  have h_ind : iIndep (fun j : Fin q ↦ MeasurableSpace.generateFrom {{ω | i ∈ Mhat ω j}}) P :=
    (iIndepSet_iff_iIndep _ _).1 hindep
  have h_inter : P (⋂ j : Fin q, {ω | i ∈ Mhat ω j}ᶜ) = ∏ j : Fin q, P ({ω | i ∈ Mhat ω j}ᶜ) :=
    h_ind.meas_iInter (fun _ ↦
      (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)).compl)
  have h_real : P.real (⋂ j : Fin q, {ω | i ∈ Mhat ω j}ᶜ) =
      ∏ j : Fin q, P.real ({ω | i ∈ Mhat ω j}ᶜ) := by
    simp only [Measure.real, h_inter, ENNReal.toReal_prod]
  rw [h_real]
  have h_bound : ∏ j : Fin q, P.real ({ω | i ∈ Mhat ω j}ᶜ) ≤ ∏ _j : Fin q, (1 - ξ₂) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) (fun j _ ↦ ?_)
    linarith [probReal_add_probReal_compl (μ := P) (hmeas j), hle j]
  simpa using h_bound
/-- Inclusion bound $\mathbb{P}(i \in \widehat{\mathcal{M}}) \geq 1 - (1 - \xi_2)^q$. -/
theorem one_sub_le_prob_mem_screenedUnion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p q : ℕ} (Mhat : Ω → Fin q → Finset (Fin p)) {ξ₂ : ℝ} (i : Fin p)
    (hindep : iIndepSet (fun j : Fin q ↦ {ω | i ∈ Mhat ω j}) P)
    (hmeas : ∀ j : Fin q, MeasurableSet {ω | i ∈ Mhat ω j})
    (hle : ∀ j : Fin q, ξ₂ ≤ P.real {ω | i ∈ Mhat ω j}) :
    1 - (1 - ξ₂) ^ q ≤ P.real {ω | i ∈ screenedUnion Mhat ω} := by
  have hmeas_union : MeasurableSet {ω | i ∈ screenedUnion Mhat ω} := by
    have heq : {ω | i ∈ screenedUnion Mhat ω} = ⋃ j : Fin q, {ω | i ∈ Mhat ω j} := by ext ω; simp
    rw [heq]; exact MeasurableSet.iUnion hmeas
  have hcompl := probReal_add_probReal_compl (μ := P) hmeas_union
  have hnot : {ω | i ∈ screenedUnion Mhat ω}ᶜ = {ω | i ∉ screenedUnion Mhat ω} := rfl
  rw [hnot] at hcompl
  linarith [prob_not_mem_screenedUnion_le P Mhat i hindep hmeas hle]
/-- Bernoulli's inequality in the form $(1 - x)^p \geq 1 - p x$ for $x \leq 1$. -/
theorem one_sub_mul_le_one_sub_pow {x : ℝ} (hx1 : x ≤ 1) (p : ℕ) :
    1 - (p : ℝ) * x ≤ (1 - x) ^ p := by
  have hge : (-2 : ℝ) ≤ -x := by linarith
  calc 1 - (p : ℝ) * x = 1 + (p : ℝ) * (-x) := by ring
    _ ≤ (1 + -x) ^ p := one_add_mul_le_pow hge p
    _ = (1 - x) ^ p := by ring
/-- Product lower bound $\mathbb{P}(|\widehat{\mathcal{M}}| = p) \geq (1 - (1 - \xi_2)^q)^p$. -/
theorem prop_one_product_lower_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p q : ℕ} (Mhat : Ω → Fin q → Finset (Fin p))
    {ξ₂ : ℝ} (hξ₂_nonneg : 0 ≤ ξ₂) (hξ₂_le : ξ₂ ≤ 1)
    (hindep_out : ∀ i : Fin p, iIndepSet (fun j : Fin q ↦ {ω | i ∈ Mhat ω j}) P)
    (hindep_pred : iIndepSet (fun i : Fin p ↦ {ω | i ∈ screenedUnion Mhat ω}) P)
    (hmeas : ∀ (i : Fin p) (j : Fin q), MeasurableSet {ω | i ∈ Mhat ω j})
    (hle : ∀ (i : Fin p) (j : Fin q), ξ₂ ≤ P.real {ω | i ∈ Mhat ω j}) :
    (1 - (1 - ξ₂) ^ q) ^ p ≤ P.real {ω | (screenedUnion Mhat ω).card = p} := by
  rw [setOf_screenedUnion_card_eq]
  have h_ind : iIndep
      (fun i : Fin p ↦ MeasurableSpace.generateFrom {{ω | i ∈ screenedUnion Mhat ω}}) P :=
    (iIndepSet_iff_iIndep _ _).1 hindep_pred
  have h_inter : P (⋂ i : Fin p, {ω | i ∈ screenedUnion Mhat ω}) =
      ∏ i : Fin p, P {ω | i ∈ screenedUnion Mhat ω} :=
    h_ind.meas_iInter (fun _ ↦ MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _))
  have h_real : P.real (⋂ i : Fin p, {ω | i ∈ screenedUnion Mhat ω}) =
      ∏ i : Fin p, P.real {ω | i ∈ screenedUnion Mhat ω} := by
    simp only [Measure.real, h_inter, ENNReal.toReal_prod]
  rw [h_real]
  have hbase_nonneg : 0 ≤ 1 - (1 - ξ₂) ^ q := by
    linarith [pow_le_one₀ (by linarith : 0 ≤ 1 - ξ₂) (by linarith : 1 - ξ₂ ≤ 1) (n := q)]
  have h_prod : ∏ _i : Fin p, (1 - (1 - ξ₂) ^ q) ≤
      ∏ i : Fin p, P.real {ω | i ∈ screenedUnion Mhat ω} :=
    Finset.prod_le_prod₀ (fun _ _ ↦ hbase_nonneg) (fun i _ ↦
      one_sub_le_prob_mem_screenedUnion P Mhat i (hindep_out i) (hmeas i) (hle i))
  simpa using h_prod
/-- Union screening bound $\mathbb{P}(|\widehat{\mathcal{M}}| = p) \geq 1 - p (1 - \xi_2)^q$. -/
theorem prop_one_union_screening_lower_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p q : ℕ} (β : Fin p → Fin q → ℝ)
    (Mhat : Ω → Fin q → Finset (Fin p)) {ξ₁ ξ₂ : ℝ} (hξ : ξ₂ ≤ 1 - ξ₁)
    (hindep : ∀ i : Fin p, iIndepSet (fun j : Fin q ↦ {ω | i ∈ Mhat ω j}) P)
    (hmeas : ∀ (i : Fin p) (j : Fin q), MeasurableSet {ω | i ∈ Mhat ω j})
    (hprob : ∀ (i : Fin p) (j : Fin q),
      P.real {ω | i ∈ Mhat ω j} = if i ∈ outcomeTrueModel β j then 1 - ξ₁ else ξ₂) :
    1 - (p : ℝ) * (1 - ξ₂) ^ q ≤ P.real {ω | (screenedUnion Mhat ω).card = p} := by
  have hmeas_card : MeasurableSet {ω | (screenedUnion Mhat ω).card = p} := by
    rw [setOf_screenedUnion_card_eq]
    refine MeasurableSet.iInter (fun i ↦ ?_)
    have heq : {ω | i ∈ screenedUnion Mhat ω} = ⋃ j : Fin q, {ω | i ∈ Mhat ω j} := by ext ω; simp
    rw [heq]; exact MeasurableSet.iUnion (hmeas i)
  have hcompl := probReal_add_probReal_compl (μ := P) hmeas_card
  rw [compl_setOf_screenedUnion_card_eq] at hcompl
  have hunion : P.real (⋃ i : Fin p, {ω | i ∉ screenedUnion Mhat ω}) ≤
      ∑ i : Fin p, P.real {ω | i ∉ screenedUnion Mhat ω} :=
    measureReal_iUnion_fintype_le (fun i : Fin p ↦ {ω | i ∉ screenedUnion Mhat ω})
  have hsum : ∑ i : Fin p, P.real {ω | i ∉ screenedUnion Mhat ω} ≤ ∑ _i : Fin p, (1 - ξ₂) ^ q :=
    Finset.sum_le_sum (fun i _ ↦ prob_not_mem_screenedUnion_le P Mhat i (hindep i) (hmeas i)
      (fun j ↦ le_prob_mem_outcome_screened P β Mhat hξ i j (hprob i j)))
  have hsum_eq : (∑ _i : Fin p, (1 - ξ₂) ^ q) = (p : ℝ) * (1 - ξ₂) ^ q := by simp
  linarith
/-- Non-degenerate non-vacuity witness for `prop_one_union_screening_lower_bound` on a product
Bernoulli probability space with $p = q = 2$, $\xi_1 = 1/4$, $\xi_2 = 1/2$, and active entry
$(0, 0)$ (so $0 < \xi_2 < 1 - \xi_1 < 1$). -/
theorem prop_one_union_screening_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (β : Fin 2 → Fin 2 → ℝ) (Mhat : Ω → Fin 2 → Finset (Fin 2)) (ξ₁ ξ₂ : ℝ),
      (∃ i j, β i j ≠ 0) ∧ (∃ i j, β i j = 0) ∧
      0 < ξ₂ ∧ ξ₂ < 1 - ξ₁ ∧ 1 - ξ₁ < 1 ∧
      (∀ i : Fin 2, iIndepSet (fun j : Fin 2 ↦ {ω | i ∈ Mhat ω j}) P) ∧
      (∀ (i j : Fin 2), MeasurableSet {ω | i ∈ Mhat ω j}) ∧
      (∀ (i j : Fin 2),
        P.real {ω | i ∈ Mhat ω j} = if i ∈ outcomeTrueModel β j then 1 - ξ₁ else ξ₂) ∧
      1 - (2 : ℝ) * (1 - ξ₂) ^ 2 ≤ P.real {ω | (screenedUnion Mhat ω).card = 2} := by
  let β : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let p_ij : Fin 2 × Fin 2 → ENNReal := fun ij ↦
    if ij.1 = 0 ∧ ij.2 = 0 then ENNReal.ofReal (3 / 4) else ENNReal.ofReal (1 / 2)
  let q_ij : Fin 2 × Fin 2 → ENNReal := fun ij ↦
    if ij.1 = 0 ∧ ij.2 = 0 then ENNReal.ofReal (1 / 4) else ENNReal.ofReal (1 / 2)
  let μ : Fin 2 × Fin 2 → Measure Bool := fun ij ↦
    p_ij ij • Measure.dirac true + q_ij ij • Measure.dirac false
  have hprob_μ : ∀ ij, IsProbabilityMeasure (μ ij) := fun ij ↦ by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, p_ij, q_ij]
    split_ifs <;> rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;> norm_num
  let P : Measure (Fin 2 × Fin 2 → Bool) := Measure.pi μ
  let Mhat : (Fin 2 × Fin 2 → Bool) → Fin 2 → Finset (Fin 2) :=
    fun ω j ↦ Finset.univ.filter (fun i ↦ ω (i, j) = true)
  have hmeas_set : ∀ (i j : Fin 2), MeasurableSet {ω : Fin 2 × Fin 2 → Bool | i ∈ Mhat ω j} :=
    fun i j ↦ by
      have : {ω : Fin 2 × Fin 2 → Bool | i ∈ Mhat ω j} = (fun ω ↦ ω (i, j)) ⁻¹' {true} := by
        ext ω; simp [Mhat]
      rw [this]; exact (measurable_pi_apply (i, j)) (measurableSet_singleton true)
  have hindep_all : iIndepFun (fun (ij : Fin 2 × Fin 2) (ω : Fin 2 × Fin 2 → Bool) ↦ ω ij) P :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hindep_out : ∀ i : Fin 2, iIndepSet (fun j : Fin 2 ↦ {ω | i ∈ Mhat ω j}) P := by
    intro i
    have hcomp : iIndepFun (fun (j : Fin 2) (ω : Fin 2 × Fin 2 → Bool) ↦ ω (i, j)) P :=
      hindep_all.precomp (fun j₁ j₂ h ↦ by simpa using congrArg Prod.snd h)
    rw [iIndepSet_iff_meas_biInter (hmeas_set i)]
    intro s
    have h_eq : ∀ j : Fin 2, {ω : Fin 2 × Fin 2 → Bool | i ∈ Mhat ω j} =
        (fun ω ↦ ω (i, j)) ⁻¹' {true} := fun j ↦ by ext ω; simp [Mhat]
    simp_rw [h_eq]
    exact hcomp.meas_biInter (S := s) (fun _ _ ↦ ⟨{true}, measurableSet_singleton true, rfl⟩)
  have hprob : ∀ (i j : Fin 2),
      P.real {ω | i ∈ Mhat ω j} = if i ∈ outcomeTrueModel β j then 1 - (1 / 4 : ℝ) else 1 / 2 := by
    intro i j
    have heq : {ω : Fin 2 × Fin 2 → Bool | i ∈ Mhat ω j} = (fun ω ↦ ω (i, j)) ⁻¹' {true} := by
      ext ω; simp [Mhat]
    rw [heq, Measure.real, ← Measure.map_apply (measurable_pi_apply (i, j))
      (measurableSet_singleton true), (MeasureTheory.measurePreserving_eval μ (i, j)).map_eq]
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton true), Set.indicator_of_mem
        (Set.mem_singleton true), Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)),
      smul_eq_mul, mul_zero, add_zero, outcomeTrueModel, Finset.mem_filter,
      Finset.mem_univ, true_and, β, p_ij]
    by_cases h0 : i = 0 ∧ j = 0
    · simp [h0]; norm_num
    · simp [h0]
  refine ⟨Fin 2 × Fin 2 → Bool, inferInstance, P, inferInstance, β, Mhat, 1 / 4, 1 / 2,
    ⟨0, 0, by simp [β]⟩, ⟨0, 1, by simp [β]⟩,
    by norm_num, by norm_num, by norm_num, hindep_out, hmeas_set, hprob, ?_⟩
  exact prop_one_union_screening_lower_bound P β Mhat (by norm_num) hindep_out hmeas_set hprob

/-! ### Section 2.1: Bipartite Graph Structure and Quasi-Biclique Submodels -/

/-- Quasi-biclique subgraph $B_c = (U_c, V_c; E_c)$ with $E_c \subseteq U_c \times V_c$. -/
structure QuasiBicliqueSubgraph (U V : Type*) [DecidableEq U] [DecidableEq V] where
  /-- Predictor vertex subset $U_c \subseteq U$. -/
  U_c : Finset U
  /-- Response vertex subset $V_c \subseteq V$. -/
  V_c : Finset V
  /-- Binary edge subset $E_c \subseteq U_c \times V_c$. -/
  E_c : Finset (U × V)
  /-- Every edge in $E_c$ lies in the Cartesian block $U_c \times V_c$. -/
  edges_subset : E_c ⊆ U_c ×ˢ V_c
/-- Pairwise disjointness of the vertex sets $\{U_c\}_{c=1}^C$ and $\{V_c\}_{c=1}^C$. -/
def PairwiseDisjointSubgraphs {U V : Type*} [DecidableEq U] [DecidableEq V] {C : ℕ}
    (B : Fin C → QuasiBicliqueSubgraph U V) : Prop :=
  Pairwise (fun c₁ c₂ ↦ Disjoint (B c₁).U_c (B c₂).U_c ∧ Disjoint (B c₁).V_c (B c₂).V_c)

theorem pairwiseDisjointSubgraphs_iff {U V : Type*} [DecidableEq U] [DecidableEq V] {C : ℕ}
    (B : Fin C → QuasiBicliqueSubgraph U V) :
    PairwiseDisjointSubgraphs B ↔
      Pairwise (fun c₁ c₂ ↦ Disjoint (B c₁).U_c (B c₂).U_c ∧ Disjoint (B c₁).V_c (B c₂).V_c) :=
  Iff.rfl
/-- True submodel $\mathcal{M}_\star = \bigcup_{c=1}^C E_c$ across all $C$ subgraphs. -/
def trueSubmodel {U V : Type*} [DecidableEq U] [DecidableEq V] {C : ℕ}
    (B : Fin C → QuasiBicliqueSubgraph U V) : Finset (U × V) :=
  Finset.univ.biUnion (fun c ↦ (B c).E_c)
/-- The union of Cartesian subgraph blocks $\bigcup_{c=1}^C (U_c \times V_c)$. -/
def subgraphBlocks {U V : Type*} [DecidableEq U] [DecidableEq V] {C : ℕ}
    (B : Fin C → QuasiBicliqueSubgraph U V) : Finset (U × V) :=
  Finset.univ.biUnion (fun c ↦ (B c).U_c ×ˢ (B c).V_c)
/-- The true positive predictor set $I_X = \bigcup_{c=1}^C U_c$. -/
def assocPredictors {U V : Type*} [DecidableEq U] [DecidableEq V] {C : ℕ}
    (B : Fin C → QuasiBicliqueSubgraph U V) : Finset U := Finset.univ.biUnion (fun c ↦ (B c).U_c)
/-- The true positive response set $I_Y = \bigcup_{c=1}^C V_c$. -/
def assocResponses {U V : Type*} [DecidableEq U] [DecidableEq V] {C : ℕ}
    (B : Fin C → QuasiBicliqueSubgraph U V) : Finset V := Finset.univ.biUnion (fun c ↦ (B c).V_c)
@[simp] theorem mem_trueSubmodel {U V : Type*} [DecidableEq U] [DecidableEq V] {C : ℕ}
    (B : Fin C → QuasiBicliqueSubgraph U V) (ij : U × V) :
    ij ∈ trueSubmodel B ↔ ∃ c : Fin C, ij ∈ (B c).E_c := by simp [trueSubmodel]
@[simp] theorem mem_subgraphBlocks {U V : Type*} [DecidableEq U] [DecidableEq V] {C : ℕ}
    (B : Fin C → QuasiBicliqueSubgraph U V) (ij : U × V) :
    ij ∈ subgraphBlocks B ↔ ∃ c : Fin C, ij.1 ∈ (B c).U_c ∧ ij.2 ∈ (B c).V_c := by
  simp [subgraphBlocks]
@[simp] theorem mem_assocPredictors {U V : Type*} [DecidableEq U] [DecidableEq V] {C : ℕ}
    (B : Fin C → QuasiBicliqueSubgraph U V) (i : U) :
    i ∈ assocPredictors B ↔ ∃ c : Fin C, i ∈ (B c).U_c := by simp [assocPredictors]
@[simp] theorem mem_assocResponses {U V : Type*} [DecidableEq U] [DecidableEq V] {C : ℕ}
    (B : Fin C → QuasiBicliqueSubgraph U V) (j : V) :
    j ∈ assocResponses B ↔ ∃ c : Fin C, j ∈ (B c).V_c := by simp [assocResponses]
/-- Every edge in $\mathcal{M}_\star$ belongs to $\bigcup_{c=1}^C (U_c \times V_c)$. -/
theorem trueSubmodel_subset_subgraphBlocks {U V : Type*} [DecidableEq U] [DecidableEq V] {C : ℕ}
    (B : Fin C → QuasiBicliqueSubgraph U V) : trueSubmodel B ⊆ subgraphBlocks B := by
  intro ij hij
  rcases (mem_trueSubmodel B ij).1 hij with ⟨c, hc⟩
  exact (mem_subgraphBlocks B ij).2 ⟨c, Finset.mem_product.1 ((B c).edges_subset hc)⟩
/-- The union of Cartesian subgraph blocks is contained in $I_X \times I_Y$. -/
theorem subgraphBlocks_subset_product {U V : Type*} [DecidableEq U] [DecidableEq V] {C : ℕ}
    (B : Fin C → QuasiBicliqueSubgraph U V) :
    subgraphBlocks B ⊆ assocPredictors B ×ˢ assocResponses B := by
  intro ij hij
  rcases (mem_subgraphBlocks B ij).1 hij with ⟨c, hi, hj⟩
  rw [Finset.mem_product, mem_assocPredictors, mem_assocResponses]
  exact ⟨⟨c, hi⟩, ⟨c, hj⟩⟩
/-- The true submodel $\mathcal{M}_\star$ is contained in $I_X \times I_Y$. -/
theorem trueSubmodel_subset_product {U V : Type*} [DecidableEq U] [DecidableEq V] {C : ℕ}
    (B : Fin C → QuasiBicliqueSubgraph U V) :
    trueSubmodel B ⊆ assocPredictors B ×ˢ assocResponses B :=
  (trueSubmodel_subset_subgraphBlocks B).trans (subgraphBlocks_subset_product B)
/-- When the quasi-biclique subgraphs are pairwise disjoint, $|I_X| = \sum_{c=1}^C |U_c|$. -/
theorem card_assocPredictors_eq_sum {U V : Type*} [DecidableEq U] [DecidableEq V] {C : ℕ}
    {B : Fin C → QuasiBicliqueSubgraph U V} (hdisj : PairwiseDisjointSubgraphs B) :
    (assocPredictors B).card = ∑ c : Fin C, (B c).U_c.card :=
  Finset.card_biUnion (fun _ _ _ _ hne ↦ (hdisj hne).1)
/-- When the quasi-biclique subgraphs are pairwise disjoint, $|I_Y| = \sum_{c=1}^C |V_c|$. -/
theorem card_assocResponses_eq_sum {U V : Type*} [DecidableEq U] [DecidableEq V] {C : ℕ}
    {B : Fin C → QuasiBicliqueSubgraph U V} (hdisj : PairwiseDisjointSubgraphs B) :
    (assocResponses B).card = ∑ c : Fin C, (B c).V_c.card :=
  Finset.card_biUnion (fun _ _ _ _ hne ↦ (hdisj hne).2)
/-- For pairwise disjoint subgraphs on a finite node set $U$, $\sum_{c=1}^C |U_c| \leq |U|$. -/
theorem sum_card_U_le_fintype_card {U V : Type*} [DecidableEq U] [DecidableEq V] [Fintype U]
    {C : ℕ} {B : Fin C → QuasiBicliqueSubgraph U V} (hdisj : PairwiseDisjointSubgraphs B) :
    ∑ c : Fin C, (B c).U_c.card ≤ Fintype.card U := by
  rw [← card_assocPredictors_eq_sum hdisj]
  exact Finset.card_le_univ (assocPredictors B)
/-- For pairwise disjoint subgraphs on a finite node set $V$, $\sum_{c=1}^C |V_c| \leq |V|$. -/
theorem sum_card_V_le_fintype_card {U V : Type*} [DecidableEq U] [DecidableEq V] [Fintype V]
    {C : ℕ} {B : Fin C → QuasiBicliqueSubgraph U V} (hdisj : PairwiseDisjointSubgraphs B) :
    ∑ c : Fin C, (B c).V_c.card ≤ Fintype.card V := by
  rw [← card_assocResponses_eq_sum hdisj]
  exact Finset.card_le_univ (assocResponses B)
/-- Total block cardinality $|\bigcup_{c=1}^C (U_c \times V_c)| = \sum_{c=1}^C |U_c||V_c|$. -/
theorem card_subgraphBlocks_eq_sum {U V : Type*} [DecidableEq U] [DecidableEq V] {C : ℕ}
    {B : Fin C → QuasiBicliqueSubgraph U V} (hdisj : PairwiseDisjointSubgraphs B) :
    (subgraphBlocks B).card = ∑ c : Fin C, (B c).U_c.card * (B c).V_c.card := by
  unfold subgraphBlocks
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun c _ ↦ Finset.card_product (B c).U_c (B c).V_c)
  · intro c₁ _ c₂ _ hne
    change Disjoint ((B c₁).U_c ×ˢ (B c₁).V_c) ((B c₂).U_c ×ˢ (B c₂).V_c)
    rw [Finset.disjoint_iff_ne]
    rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ ⟨rfl, rfl⟩
    rw [Finset.mem_product] at h₁ h₂
    exact Finset.disjoint_left.1 (hdisj hne).1 h₁.1 h₂.1
/-- The conditional probability $\mathbb{P}(Z_{ij} = 1)$ of a latent edge indicator in the
quasi-biclique mixture model: $1 - \delta_1$ inside $\bigcup_{c=1}^C (U_c \times V_c)$ and
$\delta_2$ outside. -/
def latentEdgeProb {U V : Type*} [DecidableEq U] [DecidableEq V] {C : ℕ}
    (B : Fin C → QuasiBicliqueSubgraph U V) (δ₁ δ₂ : ℝ) (ij : U × V) : ℝ :=
  if ij ∈ subgraphBlocks B then 1 - δ₁ else δ₂
/-- Single-block marginal edge probability relation for $p_0$ and $\pi_1$. -/
theorem singleSubgraph_marginal_prob_iff {p₀ d π₁ δ₁ δ₂ : ℝ}
    (hp₀ : 0 ≤ p₀) (hd : 0 < d) (hδ : 0 < 1 - δ₁ - δ₂) (hπ : δ₂ ≤ π₁) :
    π₁ = p₀ ^ 2 / d ^ 2 * (1 - δ₁ - δ₂) + δ₂ ↔ p₀ = d * Real.sqrt ((π₁ - δ₂) / (1 - δ₁ - δ₂)) := by
  have hd_ne : d ≠ 0 := hd.ne'
  have hδ_ne : 1 - δ₁ - δ₂ ≠ 0 := hδ.ne'
  have hquot_nonneg : 0 ≤ (π₁ - δ₂) / (1 - δ₁ - δ₂) := div_nonneg (sub_nonneg.2 hπ) hδ.le
  constructor
  · intro h
    have hsq : (p₀ / d) ^ 2 = (π₁ - δ₂) / (1 - δ₁ - δ₂) := by
      rw [div_pow]
      have h1 : π₁ - δ₂ = p₀ ^ 2 / d ^ 2 * (1 - δ₁ - δ₂) := by linarith
      rw [h1, mul_div_cancel_right₀ _ hδ_ne]
    have hsqrt : Real.sqrt ((π₁ - δ₂) / (1 - δ₁ - δ₂)) = p₀ / d := by
      rw [← hsq, Real.sqrt_sq (div_nonneg hp₀ hd.le)]
    rw [hsqrt, mul_div_cancel₀ _ hd_ne]
  · intro h
    have hsq : p₀ ^ 2 = d ^ 2 * ((π₁ - δ₂) / (1 - δ₁ - δ₂)) := by
      calc p₀ ^ 2 = (d * Real.sqrt ((π₁ - δ₂) / (1 - δ₁ - δ₂))) ^ 2 := by rw [h]
        _ = d ^ 2 * (Real.sqrt ((π₁ - δ₂) / (1 - δ₁ - δ₂))) ^ 2 := by ring
        _ = d ^ 2 * ((π₁ - δ₂) / (1 - δ₁ - δ₂)) := by rw [Real.sq_sqrt hquot_nonneg]
    rw [hsq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hd_ne), div_mul_cancel₀ _ hδ_ne]
    ring

/-! ### Section 2.2 & Section 6.2: $\lambda$-Density and Optimality Locus $\Lambda(B_0)$ -/

/-- Hard-thresholded absolute correlation $|R_{ij}^\varepsilon| = |R_{ij}| I(|R_{ij}| >
\varepsilon)$ at cutoff $\varepsilon$. -/
def truncCorr (ε r : ℝ) : ℝ := if ε < |r| then |r| else 0
theorem truncCorr_def (ε r : ℝ) : truncCorr ε r = if ε < |r| then |r| else 0 := by rfl
@[simp] theorem truncCorr_of_gt {ε r : ℝ} (h : ε < |r|) : truncCorr ε r = |r| := by
  simp [truncCorr, h]
@[simp] theorem truncCorr_of_le {ε r : ℝ} (h : |r| ≤ ε) : truncCorr ε r = 0 := by
  simp [truncCorr, not_lt.mpr h]
theorem truncCorr_nonneg (ε r : ℝ) : 0 ≤ truncCorr ε r := by
  unfold truncCorr; split_ifs <;> [exact abs_nonneg r; exact le_rfl]
theorem truncCorr_le_abs (ε r : ℝ) : truncCorr ε r ≤ |r| := by
  unfold truncCorr; split_ifs <;> [exact le_rfl; exact abs_nonneg r]
theorem truncCorr_le_one (ε : ℝ) {r : ℝ} (hr : |r| ≤ 1) : truncCorr ε r ≤ 1 :=
  (truncCorr_le_abs ε r).trans hr
theorem measurable_truncCorr {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) {f : Ω → ℝ}
    (hf : Measurable f) : Measurable (fun ω ↦ truncCorr ε (f ω)) := by
  unfold truncCorr
  exact Measurable.ite
    (measurableSet_lt measurable_const (_root_.continuous_abs.measurable.comp hf))
    (_root_.continuous_abs.measurable.comp hf) measurable_const
/-- Cumulative rectangle weight $W(S, T) = \sum_{i \in S, j \in T} w_{ij}$. -/
def rectWeight {U V : Type*} (w : U → V → ℝ) (S : Finset U) (T : Finset V) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ T, w i j
theorem rectWeight_def {U V : Type*} (w : U → V → ℝ) (S : Finset U) (T : Finset V) :
    rectWeight w S T = ∑ i ∈ S, ∑ j ∈ T, w i j := by rfl
/-- The area (edge-slot count) $m(S, T) = |S| |T|$ of a candidate bipartite rectangle $(S, T)$. -/
def rectArea {U V : Type*} (S : Finset U) (T : Finset V) : ℕ := S.card * T.card
theorem rectArea_def {U V : Type*} (S : Finset U) (T : Finset V) :
    rectArea S T = S.card * T.card := by rfl
theorem rectArea_pos {U V : Type*} {S : Finset U} {T : Finset V}
    (hS : S.Nonempty) (hT : T.Nonempty) : 0 < rectArea S T := Nat.mul_pos hS.card_pos hT.card_pos
theorem rectArea_cast_pos {U V : Type*} {S : Finset U} {T : Finset V}
    (hS : S.Nonempty) (hT : T.Nonempty) : 0 < (rectArea S T : ℝ) :=
  Nat.cast_pos.2 (rectArea_pos hS hT)
/-- Bipartite $\lambda$-density $\mathrm{den}_\lambda(S, T) = W(S, T) / (|S||T|)^\lambda$. -/
def lambdaDensity {U V : Type*} (w : U → V → ℝ) (lam : ℝ) (S : Finset U) (T : Finset V) : ℝ :=
  rectWeight w S T / ((rectArea S T : ℝ) ^ lam)
theorem lambdaDensity_def {U V : Type*} (w : U → V → ℝ) (lam : ℝ) (S : Finset U) (T : Finset V) :
    lambdaDensity w lam S T = rectWeight w S T / ((rectArea S T : ℝ) ^ lam) := by rfl
@[simp] theorem lambdaDensity_zero {U V : Type*} (w : U → V → ℝ) (S : Finset U) (T : Finset V) :
    lambdaDensity w 0 S T = rectWeight w S T := by simp [lambdaDensity]
@[simp] theorem lambdaDensity_one {U V : Type*} (w : U → V → ℝ) (S : Finset U) (T : Finset V) :
    lambdaDensity w 1 S T = rectWeight w S T / (rectArea S T : ℝ) := by simp [lambdaDensity]
theorem lambdaDensity_nonneg {U V : Type*} {w : U → V → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (lam : ℝ) (S : Finset U) (T : Finset V) : 0 ≤ lambdaDensity w lam S T :=
  div_nonneg (Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ hw i j)))
    (Real.rpow_nonneg (Nat.cast_nonneg _) lam)
/-- Penalized negative log-density decomposition: for any nonempty rectangle $(S, T)$ with positive
cumulative weight $W(S, T) > 0$, $-\log \mathrm{den}_\lambda(S, T) = -\log W(S, T) + \lambda \log
(|S||T|)$. -/
theorem neg_log_lambdaDensity {U V : Type*} (w : U → V → ℝ) (lam : ℝ)
    {S : Finset U} {T : Finset V} (hS : S.Nonempty) (hT : T.Nonempty) (hW : 0 < rectWeight w S T) :
    -Real.log (lambdaDensity w lam S T) =
      -Real.log (rectWeight w S T) + lam * Real.log ((S.card : ℝ) * (T.card : ℝ)) := by
  have hm : 0 < (rectArea S T : ℝ) := rectArea_cast_pos hS hT
  have hpow : 0 < (rectArea S T : ℝ) ^ lam := Real.rpow_pos_of_pos hm lam
  unfold lambdaDensity
  rw [Real.log_div hW.ne' hpow.ne', Real.log_rpow hm]
  simp only [rectArea, Nat.cast_mul]; ring
/-- Predicate stating that $(U_0, V_0)$ maximizes $\lambda$-density over all nonempty rectangles. -/
def IsLambdaDensityMaximizer {U V : Type*} (w : U → V → ℝ) (lam : ℝ)
    (U₀ : Finset U) (V₀ : Finset V) : Prop :=
  ∀ (S : Finset U) (T : Finset V), S.Nonempty → T.Nonempty →
    lambdaDensity w lam S T ≤ lambdaDensity w lam U₀ V₀
/-- The optimality parameter locus $\Lambda(B_0) \subseteq [1/2, 1)$ consisting of all tuning
parameters $\lambda \in [1/2, 1)$ for which $B_0 = (U_0, V_0)$ has $\lambda$-density at least as
large as every competing nonempty rectangle $A = (S, T) \neq B_0$. -/
def lambdaOptimalitySet {U V : Type*} (w : U → V → ℝ) (U₀ : Finset U) (V₀ : Finset V) : Set ℝ :=
  {lam ∈ Set.Ico (1 / 2 : ℝ) 1 |
    ∀ (S : Finset U) (T : Finset V), S.Nonempty → T.Nonempty → (S, T) ≠ (U₀, V₀) →
      lambdaDensity w lam S T ≤ lambdaDensity w lam U₀ V₀}
/-- A parameter $\lambda$ belongs to $\Lambda(B_0)$ if and only if $\lambda \in [1/2, 1)$ and $B_0 =
(U_0, V_0)$ maximizes $\lambda$-density over all nonempty rectangles. -/
theorem mem_lambdaOptimalitySet_iff_isLambdaDensityMaximizer {U V : Type*}
    (w : U → V → ℝ) (U₀ : Finset U) (V₀ : Finset V) (lam : ℝ) : lam ∈ lambdaOptimalitySet w U₀ V₀ ↔
      lam ∈ Set.Ico (1 / 2 : ℝ) 1 ∧ IsLambdaDensityMaximizer w lam U₀ V₀ := by
  constructor
  · rintro ⟨hlam, hopt⟩
    refine ⟨hlam, fun S T hS hT ↦ ?_⟩
    by_cases hne : (S, T) = (U₀, V₀)
    · rcases Prod.mk.injEq S T U₀ V₀ ▸ hne with ⟨rfl, rfl⟩; exact le_rfl
    · exact hopt S T hS hT hne
  · rintro ⟨hlam, hmax⟩
    exact ⟨hlam, fun S T hS hT _ ↦ hmax S T hS hT⟩
/-- Global $\lambda$-density optimality of $B_0$ for $\lambda \in \Lambda(B_0)$. -/
theorem prop_two_lambda_density_maximizer {U V : Type*}
    (w : U → V → ℝ) (U₀ : Finset U) (V₀ : Finset V) :
    (∀ lam ∈ lambdaOptimalitySet w U₀ V₀, IsLambdaDensityMaximizer w lam U₀ V₀) ∧
      ((∃ lam ∈ Set.Ico (1 / 2 : ℝ) 1, IsLambdaDensityMaximizer w lam U₀ V₀) ↔
        (lambdaOptimalitySet w U₀ V₀).Nonempty) := by
  refine ⟨fun lam hlam ↦
    (mem_lambdaOptimalitySet_iff_isLambdaDensityMaximizer w U₀ V₀ lam).1 hlam |>.2, ?_⟩
  constructor
  · rintro ⟨lam, hIco, hmax⟩
    exact ⟨lam, (mem_lambdaOptimalitySet_iff_isLambdaDensityMaximizer w U₀ V₀ lam).2 ⟨hIco, hmax⟩⟩
  · rintro ⟨lam, hlam⟩
    obtain ⟨hIco, hmax⟩ := (mem_lambdaOptimalitySet_iff_isLambdaDensityMaximizer w U₀ V₀ lam).1 hlam
    exact ⟨lam, hIco, hmax⟩
/-- Existence of an admissible $\lambda \in [1/2, 1)$ at which $B_0 = (U_0, V_0)$ maximizes the
$\lambda$-density is equivalent to nonemptiness of $\Lambda(B_0)$. -/
theorem prop_two_exists_maximizer_iff_nonempty {U V : Type*}
    (w : U → V → ℝ) (U₀ : Finset U) (V₀ : Finset V) :
    (∃ lam ∈ Set.Ico (1 / 2 : ℝ) 1, IsLambdaDensityMaximizer w lam U₀ V₀) ↔
      (lambdaOptimalitySet w U₀ V₀).Nonempty := (prop_two_lambda_density_maximizer w U₀ V₀).2
/-- Logarithmic form of $\mathrm{den}_\lambda(S, T) \leq \mathrm{den}_\lambda(U_0, V_0)$. -/
theorem lambdaDensity_le_iff_mul_log_le_log {U V : Type*} (w : U → V → ℝ) (lam : ℝ)
    {U₀ S : Finset U} {V₀ T : Finset V}
    (hU₀ : U₀.Nonempty) (hV₀ : V₀.Nonempty) (hS : S.Nonempty) (hT : T.Nonempty)
    (hW₀ : 0 < rectWeight w U₀ V₀) (hWA : 0 < rectWeight w S T) :
    lambdaDensity w lam S T ≤ lambdaDensity w lam U₀ V₀ ↔
      lam * Real.log ((rectArea U₀ V₀ : ℝ) / (rectArea S T : ℝ)) ≤
        Real.log (rectWeight w U₀ V₀ / rectWeight w S T) := by
  have hm₀ : 0 < (rectArea U₀ V₀ : ℝ) := rectArea_cast_pos hU₀ hV₀
  have hmA : 0 < (rectArea S T : ℝ) := rectArea_cast_pos hS hT
  have hpow₀ : 0 < (rectArea U₀ V₀ : ℝ) ^ lam := Real.rpow_pos_of_pos hm₀ lam
  have hpowA : 0 < (rectArea S T : ℝ) ^ lam := Real.rpow_pos_of_pos hmA lam
  unfold lambdaDensity
  rw [← Real.log_le_log_iff (div_pos hWA hpowA) (div_pos hW₀ hpow₀)]
  rw [Real.log_div hWA.ne' hpowA.ne', Real.log_div hW₀.ne' hpow₀.ne',
    Real.log_rpow hmA, Real.log_rpow hm₀,
    Real.log_div hm₀.ne' hmA.ne', Real.log_div hW₀.ne' hWA.ne']
  constructor <;> intro h <;> linarith
/-- Pairwise logarithmic threshold bounds for $\lambda$-density dominance. -/
theorem prop_two_pairwise_density_le_iff_log_bound {U V : Type*} (w : U → V → ℝ) (lam : ℝ)
    {U₀ S : Finset U} {V₀ T : Finset V}
    (hU₀ : U₀.Nonempty) (hV₀ : V₀.Nonempty) (hS : S.Nonempty) (hT : T.Nonempty)
    (hW₀ : 0 < rectWeight w U₀ V₀) (hWA : 0 < rectWeight w S T) : (rectArea S T = rectArea U₀ V₀ →
      (lambdaDensity w lam S T ≤ lambdaDensity w lam U₀ V₀ ↔
        rectWeight w S T ≤ rectWeight w U₀ V₀)) ∧ (rectArea S T < rectArea U₀ V₀ →
      (lambdaDensity w lam S T ≤ lambdaDensity w lam U₀ V₀ ↔
        lam ≤ Real.log (rectWeight w U₀ V₀ / rectWeight w S T) /
          Real.log ((rectArea U₀ V₀ : ℝ) / (rectArea S T : ℝ)))) ∧ (rectArea U₀ V₀ < rectArea S T →
      (lambdaDensity w lam S T ≤ lambdaDensity w lam U₀ V₀ ↔
        Real.log (rectWeight w U₀ V₀ / rectWeight w S T) /
          Real.log ((rectArea U₀ V₀ : ℝ) / (rectArea S T : ℝ)) ≤ lam)) := by
  have hm₀ : 0 < (rectArea U₀ V₀ : ℝ) := rectArea_cast_pos hU₀ hV₀
  have hmA : 0 < (rectArea S T : ℝ) := rectArea_cast_pos hS hT
  refine ⟨?_, ?_, ?_⟩
  · intro hEq
    unfold lambdaDensity
    rw [hEq, div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos hm₀ lam)]
  · intro hlt
    rw [lambdaDensity_le_iff_mul_log_le_log w lam hU₀ hV₀ hS hT hW₀ hWA]
    have hlog_pos : 0 < Real.log ((rectArea U₀ V₀ : ℝ) / (rectArea S T : ℝ)) :=
      Real.log_pos ((one_lt_div hmA).2 (Nat.cast_lt.2 hlt))
    exact (le_div_iff₀ hlog_pos).symm
  · intro hgt
    rw [lambdaDensity_le_iff_mul_log_le_log w lam hU₀ hV₀ hS hT hW₀ hWA]
    have hlog_neg : Real.log ((rectArea U₀ V₀ : ℝ) / (rectArea S T : ℝ)) < 0 :=
      Real.log_neg (div_pos hm₀ hmA) ((div_lt_one hmA).2 (Nat.cast_lt.2 hgt))
    exact (div_le_iff_of_neg hlog_neg).symm
/-- Logarithmic interval characterization of $\Lambda(B_0)$ over all nonempty rectangles. -/
theorem prop_two_lambdaOptimalitySet_characterization {U V : Type*}
    (w : U → V → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    {U₀ : Finset U} {V₀ : Finset V} (hU₀ : U₀.Nonempty) (hV₀ : V₀.Nonempty)
    (hW₀ : 0 < rectWeight w U₀ V₀) (lam : ℝ) : lam ∈ lambdaOptimalitySet w U₀ V₀ ↔
      lam ∈ Set.Ico (1 / 2 : ℝ) 1 ∧
      ∀ (S : Finset U) (T : Finset V), S.Nonempty → T.Nonempty → (S, T) ≠ (U₀, V₀) →
        (rectArea S T = rectArea U₀ V₀ → rectWeight w S T ≤ rectWeight w U₀ V₀) ∧
        (rectArea S T < rectArea U₀ V₀ → 0 < rectWeight w S T →
          lam ≤ Real.log (rectWeight w U₀ V₀ / rectWeight w S T) /
            Real.log ((rectArea U₀ V₀ : ℝ) / (rectArea S T : ℝ))) ∧
        (rectArea U₀ V₀ < rectArea S T → 0 < rectWeight w S T →
          Real.log (rectWeight w U₀ V₀ / rectWeight w S T) /
            Real.log ((rectArea U₀ V₀ : ℝ) / (rectArea S T : ℝ)) ≤ lam) := by
  constructor
  · rintro ⟨hlam, hopt⟩
    refine ⟨hlam, fun S T hS hT hne ↦ ?_⟩
    have hle := hopt S T hS hT hne
    refine ⟨fun hEq ↦ ?_, fun hlt hWA ↦ ?_, fun hgt hWA ↦ ?_⟩
    · have hpow := Real.rpow_pos_of_pos (rectArea_cast_pos hU₀ hV₀) lam
      unfold lambdaDensity at hle
      exact (div_le_div_iff_of_pos_right hpow).1 (hEq ▸ hle)
    · exact ((prop_two_pairwise_density_le_iff_log_bound w lam hU₀ hV₀ hS hT hW₀ hWA).2.1 hlt).1 hle
    · exact ((prop_two_pairwise_density_le_iff_log_bound w lam hU₀ hV₀ hS hT hW₀ hWA).2.2 hgt).1 hle
  · rintro ⟨hlam, hcond⟩
    refine ⟨hlam, fun S T hS hT hne ↦ ?_⟩
    have hWA_nonneg : 0 ≤ rectWeight w S T :=
      Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ hw i j))
    rcases eq_or_lt_of_le hWA_nonneg with hWA_zero | hWA_pos
    · have hzero : lambdaDensity w lam S T = 0 := by simp [lambdaDensity, ← hWA_zero]
      rw [hzero]; exact lambdaDensity_nonneg hw lam U₀ V₀
    · obtain ⟨hEq_case, hlt_case, hgt_case⟩ := hcond S T hS hT hne
      rcases lt_trichotomy (rectArea S T) (rectArea U₀ V₀) with hlt | hEq | hgt
      · exact ((prop_two_pairwise_density_le_iff_log_bound w lam hU₀ hV₀ hS hT hW₀ hWA_pos).2.1
          hlt).2 (hlt_case hlt hWA_pos)
      · exact ((prop_two_pairwise_density_le_iff_log_bound w lam hU₀ hV₀ hS hT hW₀ hWA_pos).1
          hEq).2 (hEq_case hEq)
      · exact ((prop_two_pairwise_density_le_iff_log_bound w lam hU₀ hV₀ hS hT hW₀ hWA_pos).2.2
          hgt).2 (hgt_case hgt hWA_pos)
/-- Homogeneous block weight matrix equal to $\rho$ on $U_0 \times V_0$ and $0$ outside. -/
def homogeneousBlockWeight {U V : Type*} [DecidableEq U] [DecidableEq V]
    (U₀ : Finset U) (V₀ : Finset V) (ρ : ℝ) (i : U) (j : V) : ℝ := if i ∈ U₀ ∧ j ∈ V₀ then ρ else 0
theorem rectWeight_homogeneousBlockWeight {U V : Type*} [DecidableEq U] [DecidableEq V]
    (U₀ S : Finset U) (V₀ T : Finset V) (ρ : ℝ) : rectWeight (homogeneousBlockWeight U₀ V₀ ρ) S T =
      (rectArea (S ∩ U₀) (T ∩ V₀) : ℝ) * ρ := by
  unfold rectWeight homogeneousBlockWeight rectArea
  have hinner : ∀ i ∈ S, (∑ j ∈ T, if i ∈ U₀ ∧ j ∈ V₀ then ρ else 0) =
        if i ∈ U₀ then ((T ∩ V₀).card : ℝ) * ρ else 0 := by
    intro i _
    by_cases hi : i ∈ U₀
    · simp only [hi, true_and, ↓reduceIte]
      rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    · simp [hi]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  push_cast; ring
/-- For a homogeneous signal block with $\rho > 0$, $\Lambda(B_0) = [1/2, 1)$ is nonempty. -/
theorem homogeneousBlock_lambdaOptimalitySet_eq_Ico {U V : Type*} [DecidableEq U] [DecidableEq V]
    {U₀ : Finset U} {V₀ : Finset V} (hU₀ : U₀.Nonempty) (hV₀ : V₀.Nonempty) {ρ : ℝ} (hρ : 0 < ρ) :
    lambdaOptimalitySet (homogeneousBlockWeight U₀ V₀ ρ) U₀ V₀ = Set.Ico (1 / 2 : ℝ) 1 ∧
      (lambdaOptimalitySet (homogeneousBlockWeight U₀ V₀ ρ) U₀ V₀).Nonempty := by
  have hEq :
      lambdaOptimalitySet (homogeneousBlockWeight U₀ V₀ ρ) U₀ V₀ = Set.Ico (1 / 2 : ℝ) 1 := by
    ext lam
    simp only [lambdaOptimalitySet, Set.mem_sep_iff, and_iff_left_iff_imp]
    rintro ⟨hlam_lo, hlam_hi⟩ S T hS hT _
    have hlam0 : 0 ≤ lam := by linarith
    have hlam1 : lam ≤ 1 := hlam_hi.le
    unfold lambdaDensity
    rw [rectWeight_homogeneousBlockWeight, rectWeight_homogeneousBlockWeight,
      Finset.inter_self, Finset.inter_self]
    by_cases hInt : (S ∩ U₀).Nonempty ∧ (T ∩ V₀).Nonempty
    · have hmI_nat : rectArea (S ∩ U₀) (T ∩ V₀) ≤ rectArea S T :=
        Nat.mul_le_mul (Finset.card_le_card Finset.inter_subset_left)
          (Finset.card_le_card Finset.inter_subset_left)
      have hm0_nat : rectArea (S ∩ U₀) (T ∩ V₀) ≤ rectArea U₀ V₀ :=
        Nat.mul_le_mul (Finset.card_le_card Finset.inter_subset_right)
          (Finset.card_le_card Finset.inter_subset_right)
      have hmI_pos : 0 < (rectArea (S ∩ U₀) (T ∩ V₀) : ℝ) := rectArea_cast_pos hInt.1 hInt.2
      have hm0_pos : 0 < (rectArea U₀ V₀ : ℝ) := rectArea_cast_pos hU₀ hV₀
      have h1 : (rectArea (S ∩ U₀) (T ∩ V₀) : ℝ) ^ lam ≤ (rectArea S T : ℝ) ^ lam :=
        Real.rpow_le_rpow hmI_pos.le (Nat.cast_le.2 hmI_nat) hlam0
      have h2 : (rectArea (S ∩ U₀) (T ∩ V₀) : ℝ) / ((rectArea S T : ℝ) ^ lam) ≤
          (rectArea (S ∩ U₀) (T ∩ V₀) : ℝ) / ((rectArea (S ∩ U₀) (T ∩ V₀) : ℝ) ^ lam) :=
        div_le_div_of_nonneg_left hmI_pos.le (Real.rpow_pos_of_pos hmI_pos lam) h1
      have h3 : (rectArea (S ∩ U₀) (T ∩ V₀) : ℝ) / ((rectArea (S ∩ U₀) (T ∩ V₀) : ℝ) ^ lam) =
          (rectArea (S ∩ U₀) (T ∩ V₀) : ℝ) ^ (1 - lam) := by
        rw [Real.rpow_sub hmI_pos, Real.rpow_one]
      have h4 : (rectArea U₀ V₀ : ℝ) / ((rectArea U₀ V₀ : ℝ) ^ lam) =
          (rectArea U₀ V₀ : ℝ) ^ (1 - lam) := by
        rw [Real.rpow_sub hm0_pos, Real.rpow_one]
      have h5 : (rectArea (S ∩ U₀) (T ∩ V₀) : ℝ) ^ (1 - lam) ≤ (rectArea U₀ V₀ : ℝ) ^ (1 - lam) :=
        Real.rpow_le_rpow hmI_pos.le (Nat.cast_le.2 hm0_nat) (by linarith)
      have h6 : (rectArea (S ∩ U₀) (T ∩ V₀) : ℝ) / ((rectArea S T : ℝ) ^ lam) ≤
          (rectArea U₀ V₀ : ℝ) / ((rectArea U₀ V₀ : ℝ) ^ lam) := by linarith [h2, h3, h4, h5]
      calc (rectArea (S ∩ U₀) (T ∩ V₀) : ℝ) * ρ / (rectArea S T : ℝ) ^ lam =
            ((rectArea (S ∩ U₀) (T ∩ V₀) : ℝ) / (rectArea S T : ℝ) ^ lam) * ρ := by ring
        _ ≤ ((rectArea U₀ V₀ : ℝ) / (rectArea U₀ V₀ : ℝ) ^ lam) * ρ :=
            mul_le_mul_of_nonneg_right h6 hρ.le
        _ = (rectArea U₀ V₀ : ℝ) * ρ / (rectArea U₀ V₀ : ℝ) ^ lam := by ring
    · have hzero : rectArea (S ∩ U₀) (T ∩ V₀) = 0 := by
        unfold rectArea
        rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hInt
        rcases hInt with hU | hV <;> [simp [hU]; simp [hV]]
      simp only [hzero, Nat.cast_zero, zero_mul, zero_div]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hρ.le)
        (Real.rpow_nonneg (Nat.cast_nonneg _) lam)
  exact ⟨hEq, hEq.symm ▸ ⟨1 / 2, by norm_num⟩⟩

/-! ### Section 3: Variable-Screening Sensitivity, Precision, and $F_1$-Score -/

/-- Joint variable-screening sensitivity across predictor and response sets. -/
def screeningSensitivity {U V : Type*} [DecidableEq U] [DecidableEq V]
    (IhatX IX : Finset U) (IhatY IY : Finset V) : ℝ :=
  (((IhatX ∩ IX).card + (IhatY ∩ IY).card : ℕ) : ℝ) / ((((IhatX ∩ IX).card + (IhatY ∩ IY).card) +
      ((IX \ IhatX).card + (IY \ IhatY).card) : ℕ) : ℝ)
/-- Joint variable-screening precision across predictor and response sets. -/
def screeningPrecision {U V : Type*} [DecidableEq U] [DecidableEq V]
    (IhatX IX : Finset U) (IhatY IY : Finset V) : ℝ :=
  (((IhatX ∩ IX).card + (IhatY ∩ IY).card : ℕ) : ℝ) / ((((IhatX ∩ IX).card + (IhatY ∩ IY).card) +
      ((IhatX \ IX).card + (IhatY \ IY).card) : ℕ) : ℝ)
/-- Variable-screening $F_1$-score, the harmonic mean of precision and sensitivity. -/
def screeningF1Score {U V : Type*} [DecidableEq U] [DecidableEq V]
    (IhatX IX : Finset U) (IhatY IY : Finset V) : ℝ :=
  2 * screeningPrecision IhatX IX IhatY IY * screeningSensitivity IhatX IX IhatY IY /
    (screeningSensitivity IhatX IX IhatY IY + screeningPrecision IhatX IX IhatY IY)
/-- Algebraic simplification of `screeningSensitivity` to $(|\widehat{I}_X \cap I_X| +
|\widehat{I}_Y \cap I_Y|) / (|I_X| + |I_Y|)$. -/
theorem screeningSensitivity_eq {U V : Type*} [DecidableEq U] [DecidableEq V]
    (IhatX IX : Finset U) (IhatY IY : Finset V) : screeningSensitivity IhatX IX IhatY IY =
      (((IhatX ∩ IX).card + (IhatY ∩ IY).card : ℕ) : ℝ) / ((IX.card + IY.card : ℕ) : ℝ) := by
  unfold screeningSensitivity; congr 2
  have hX : (IhatX ∩ IX).card + (IX \ IhatX).card = IX.card := by
    rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff]
  have hY : (IhatY ∩ IY).card + (IY \ IhatY).card = IY.card := by
    rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff]
  omega
/-- Algebraic simplification of `screeningPrecision` to $(|\widehat{I}_X \cap I_X| + |\widehat{I}_Y
\cap I_Y|) / (|\widehat{I}_X| + |\widehat{I}_Y|)$. -/
theorem screeningPrecision_eq {U V : Type*} [DecidableEq U] [DecidableEq V]
    (IhatX IX : Finset U) (IhatY IY : Finset V) : screeningPrecision IhatX IX IhatY IY =
      (((IhatX ∩ IX).card + (IhatY ∩ IY).card : ℕ) : ℝ) / ((IhatX.card + IhatY.card : ℕ) : ℝ) := by
  unfold screeningPrecision; congr 2
  have hX := Finset.card_inter_add_card_sdiff IhatX IX
  have hY := Finset.card_inter_add_card_sdiff IhatY IY
  omega
theorem screeningSensitivity_nonneg {U V : Type*} [DecidableEq U] [DecidableEq V]
    (IhatX IX : Finset U) (IhatY IY : Finset V) : 0 ≤ screeningSensitivity IhatX IX IhatY IY :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
theorem screeningSensitivity_le_one {U V : Type*} [DecidableEq U] [DecidableEq V]
    (IhatX IX : Finset U) (IhatY IY : Finset V) : screeningSensitivity IhatX IX IhatY IY ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.2 (Nat.le_add_right _ _)) (Nat.cast_nonneg _)
theorem screeningPrecision_nonneg {U V : Type*} [DecidableEq U] [DecidableEq V]
    (IhatX IX : Finset U) (IhatY IY : Finset V) : 0 ≤ screeningPrecision IhatX IX IhatY IY :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
theorem screeningPrecision_le_one {U V : Type*} [DecidableEq U] [DecidableEq V]
    (IhatX IX : Finset U) (IhatY IY : Finset V) : screeningPrecision IhatX IX IhatY IY ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.2 (Nat.le_add_right _ _)) (Nat.cast_nonneg _)
theorem screeningF1Score_nonneg {U V : Type*} [DecidableEq U] [DecidableEq V]
    (IhatX IX : Finset U) (IhatY IY : Finset V) : 0 ≤ screeningF1Score IhatX IX IhatY IY := by
  have hs := screeningSensitivity_nonneg IhatX IX IhatY IY
  have hp := screeningPrecision_nonneg IhatX IX IhatY IY
  exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two hp) hs) (add_nonneg hs hp)
theorem screeningF1Score_le_one {U V : Type*} [DecidableEq U] [DecidableEq V]
    (IhatX IX : Finset U) (IhatY IY : Finset V) : screeningF1Score IhatX IX IhatY IY ≤ 1 := by
  have hs0 := screeningSensitivity_nonneg IhatX IX IhatY IY
  have hp0 := screeningPrecision_nonneg IhatX IX IhatY IY
  have hs1 := screeningSensitivity_le_one IhatX IX IhatY IY
  have hp1 := screeningPrecision_le_one IhatX IX IhatY IY
  refine div_le_one_of_le₀ ?_ (add_nonneg hs0 hp0)
  nlinarith
/-- Joint screening $F_1 = 1$ if and only if $(\widehat{I}_X, \widehat{I}_Y) = (I_X, I_Y)$. -/
theorem screeningF1Score_eq_one_iff {U V : Type*} [DecidableEq U] [DecidableEq V]
    (IhatX IX : Finset U) (IhatY IY : Finset V) (hne : IX.Nonempty ∨ IY.Nonempty) :
    screeningF1Score IhatX IX IhatY IY = 1 ↔ IhatX = IX ∧ IhatY = IY := by
  constructor
  · intro hF1
    have hs0 := screeningSensitivity_nonneg IhatX IX IhatY IY
    have hp0 := screeningPrecision_nonneg IhatX IX IhatY IY
    have hs1 := screeningSensitivity_le_one IhatX IX IhatY IY
    have hp1 := screeningPrecision_le_one IhatX IX IhatY IY
    unfold screeningF1Score at hF1
    have hsum_ne : screeningSensitivity IhatX IX IhatY IY +
        screeningPrecision IhatX IX IhatY IY ≠ 0 := by
      intro hzero; rw [hzero, div_zero] at hF1; norm_num at hF1
    have hmul := (div_eq_one_iff_eq hsum_ne).1 hF1
    have hps_le_p := mul_le_of_le_one_right hp0 hs1
    have hps_le_s := mul_le_of_le_one_left hs0 hp1
    have hp_pos : 0 < screeningPrecision IhatX IX IhatY IY := by
      by_contra hle
      have hp_zero : screeningPrecision IhatX IX IhatY IY = 0 := le_antisymm (not_lt.1 hle) hp0
      have hs_zero : screeningSensitivity IhatX IX IhatY IY = 0 := by linarith
      exact hsum_ne (by linarith)
    have hs_eq_one : screeningSensitivity IhatX IX IhatY IY = 1 :=
      mul_left_cancel₀ hp_pos.ne' (by linarith)
    have hp_eq_one : screeningPrecision IhatX IX IhatY IY = 1 := by linarith
    have htp_pos : 0 < (IhatX ∩ IX).card + (IhatY ∩ IY).card := by
      rw [screeningSensitivity_eq] at hs_eq_one; by_contra hzero
      rw [Nat.eq_zero_of_not_pos hzero, Nat.cast_zero, zero_div] at hs_eq_one; norm_num at hs_eq_one
    unfold screeningSensitivity at hs_eq_one
    unfold screeningPrecision at hp_eq_one
    have hden_s_ne : ((((IhatX ∩ IX).card + (IhatY ∩ IY).card) +
        ((IX \ IhatX).card + (IY \ IhatY).card) : ℕ) : ℝ) ≠ 0 := by positivity
    have hden_p_ne : ((((IhatX ∩ IX).card + (IhatY ∩ IY).card) +
        ((IhatX \ IX).card + (IhatY \ IY).card) : ℕ) : ℝ) ≠ 0 := by positivity
    have h1Nat := Nat.cast_injective ((div_eq_one_iff_eq hden_s_ne).1 hs_eq_one)
    have h2Nat := Nat.cast_injective ((div_eq_one_iff_eq hden_p_ne).1 hp_eq_one)
    have hX_sub1 : IX ⊆ IhatX :=
      Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 (by omega))
    have hY_sub1 : IY ⊆ IhatY :=
      Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 (by omega))
    have hX_sub2 : IhatX ⊆ IX :=
      Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 (by omega))
    have hY_sub2 : IhatY ⊆ IY :=
      Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 (by omega))
    exact ⟨Finset.Subset.antisymm hX_sub2 hX_sub1, Finset.Subset.antisymm hY_sub2 hY_sub1⟩
  · rintro ⟨hX, hY⟩
    rw [hX, hY]
    have hcard_pos : 0 < ((IX.card + IY.card : ℕ) : ℝ) := by
      rcases hne with hX' | hY'
      · exact Nat.cast_pos.2 (Nat.add_pos_left hX'.card_pos _)
      · exact Nat.cast_pos.2 (Nat.add_pos_right _ hY'.card_pos)
    have hs : screeningSensitivity IX IX IY IY = 1 := by
      rw [screeningSensitivity_eq, Finset.inter_self, Finset.inter_self, div_self hcard_pos.ne']
    have hp : screeningPrecision IX IX IY IY = 1 := by
      rw [screeningPrecision_eq, Finset.inter_self, Finset.inter_self, div_self hcard_pos.ne']
    unfold screeningF1Score; rw [hs, hp]; norm_num

/-! ### Sections 6.3–6.5: Hard-Thresholding Cutoff, Binary $F_1$ Cutoff, Fisher's $Z$, Block KL -/

/-- Effective density contrast $\delta = \sqrt{(\pi_1 - \delta_2)(1 - \delta_1 - \delta_2)}$. -/
def hardThresholdDelta (π₁ δ₁ δ₂ : ℝ) : ℝ := Real.sqrt ((π₁ - δ₂) * (1 - δ₁ - δ₂))
/-- Single-block identity $p_0 (1 - \delta_1 - \delta_2) = d \delta$. -/
theorem singleSubgraph_p0_mul_eq_d_mul_delta {p₀ d π₁ δ₁ δ₂ : ℝ}
    (hδ : 0 < 1 - δ₁ - δ₂) (hπ : δ₂ ≤ π₁) (hp₀ : p₀ = d * Real.sqrt ((π₁ - δ₂) / (1 - δ₁ - δ₂))) :
    p₀ * (1 - δ₁ - δ₂) = d * hardThresholdDelta π₁ δ₁ δ₂ := by
  rw [hp₀, hardThresholdDelta, mul_assoc]; congr 1
  calc
    Real.sqrt ((π₁ - δ₂) / (1 - δ₁ - δ₂)) * (1 - δ₁ - δ₂) =
        Real.sqrt ((π₁ - δ₂) / (1 - δ₁ - δ₂)) * Real.sqrt ((1 - δ₁ - δ₂) ^ 2) := by
      rw [Real.sqrt_sq hδ.le]
    _ = Real.sqrt (((π₁ - δ₂) / (1 - δ₁ - δ₂)) * (1 - δ₁ - δ₂) ^ 2) := by
      rw [← Real.sqrt_mul (div_nonneg (sub_nonneg.2 hπ) hδ.le)]
    _ = Real.sqrt ((π₁ - δ₂) * (1 - δ₁ - δ₂)) := by congr 1; field_simp [hδ.ne']
/-- Expected standardized row-sum difference between true-positive and true-negative predictors. -/
def hardThresholdRawSNR (p₀ d δ₁ δ₂ S₁ μ₁ σ₁ S₀ μ₀ σ₀ : ℝ) : ℝ :=
  (p₀ * (1 - δ₁ - δ₂) * S₁ * μ₁ - p₀ * (1 - δ₁ - δ₂) * S₀ * μ₀) /
    Real.sqrt ((p₀ * (1 - δ₁) + (2 * d - p₀) * δ₂) * σ₁ ^ 2 * S₁ +
      (p₀ * δ₁ + (2 * d - p₀) * (1 - δ₂)) * σ₀ ^ 2 * S₀)
/-- Paper-displayed hard-thresholding SNR objective function (`\eqref{eq:ep1}`, `main.tex` L1068,
L1157), which displays $+1 + 2(1 - \delta_2)/\delta$ in the noise-variance term. -/
def hardThresholdObjective (δ₂ δ S₁ μ₁ σ₁ S₀ μ₀ σ₀ : ℝ) : ℝ := (S₁ * μ₁ - S₀ * μ₀) ^ 2 /
    ((1 + 2 * δ₂ / δ) * σ₁ ^ 2 * S₁ + (1 + 2 * (1 - δ₂) / δ) * σ₀ ^ 2 * S₀)
/-- Repaired closed-form hard-thresholding SNR objective matching the exact algebraic reduction
of `hardThresholdRawSNR ^ 2` with noise-variance weight $-1 + 2(1 - \delta_2)/\delta$. -/
def hardThresholdObjectiveRepaired (δ₂ δ S₁ μ₁ σ₁ S₀ μ₀ σ₀ : ℝ) : ℝ :=
  (S₁ * μ₁ - S₀ * μ₀) ^ 2 /
    ((1 + 2 * δ₂ / δ) * σ₁ ^ 2 * S₁ + (-1 + 2 * (1 - δ₂) / δ) * σ₀ ^ 2 * S₀)
/-- Signal variance weight reduction to $1 + 2\delta_2/\delta$. -/
theorem hardThreshold_signal_var_coeff {p₀ d δ₁ δ₂ δ : ℝ}
    (hd : d ≠ 0) (hδ : δ ≠ 0) (hrel : p₀ * (1 - δ₁ - δ₂) = d * δ) :
    (p₀ * (1 - δ₁) + (2 * d - p₀) * δ₂) / (d * δ) = 1 + 2 * δ₂ / δ := by
  have hnum : p₀ * (1 - δ₁) + (2 * d - p₀) * δ₂ = p₀ * (1 - δ₁ - δ₂) + 2 * d * δ₂ := by ring
  rw [hnum, hrel]; field_simp [hd, hδ]
/-- Noise variance weight reduction to $-1 + 2(1 - \delta_2)/\delta$. -/
theorem hardThreshold_noise_var_coeff {p₀ d δ₁ δ₂ δ : ℝ}
    (hd : d ≠ 0) (hδ : δ ≠ 0) (hrel : p₀ * (1 - δ₁ - δ₂) = d * δ) :
    (p₀ * δ₁ + (2 * d - p₀) * (1 - δ₂)) / (d * δ) = -1 + 2 * (1 - δ₂) / δ := by
  have hnum : p₀ * δ₁ + (2 * d - p₀) * (1 - δ₂) = 2 * d * (1 - δ₂) - p₀ * (1 - δ₁ - δ₂) := by ring
  rw [hnum, hrel]; field_simp [hd, hδ]; ring
/-- Squared raw SNR objective identity under $p_0(1 - \delta_1 - \delta_2) = d\delta$. -/
theorem hardThresholdRawSNR_sq_eq {p₀ d δ₁ δ₂ δ S₁ μ₁ σ₁ S₀ μ₀ σ₀ : ℝ}
    (hd : d ≠ 0) (hδ : δ ≠ 0) (hrel : p₀ * (1 - δ₁ - δ₂) = d * δ)
    (hvar : 0 ≤ (p₀ * (1 - δ₁) + (2 * d - p₀) * δ₂) * σ₁ ^ 2 * S₁ +
      (p₀ * δ₁ + (2 * d - p₀) * (1 - δ₂)) * σ₀ ^ 2 * S₀) :
    (hardThresholdRawSNR p₀ d δ₁ δ₂ S₁ μ₁ σ₁ S₀ μ₀ σ₀) ^ 2 =
      (d * δ) * hardThresholdObjectiveRepaired δ₂ δ S₁ μ₁ σ₁ S₀ μ₀ σ₀ := by
  unfold hardThresholdRawSNR hardThresholdObjectiveRepaired
  rw [div_pow, Real.sq_sqrt hvar]
  have hnum : (p₀ * (1 - δ₁ - δ₂) * S₁ * μ₁ - p₀ * (1 - δ₁ - δ₂) * S₀ * μ₀) ^ 2 =
      (d * δ) ^ 2 * (S₁ * μ₁ - S₀ * μ₀) ^ 2 := by
    calc (p₀ * (1 - δ₁ - δ₂) * S₁ * μ₁ - p₀ * (1 - δ₁ - δ₂) * S₀ * μ₀) ^ 2 =
          (p₀ * (1 - δ₁ - δ₂)) ^ 2 * (S₁ * μ₁ - S₀ * μ₀) ^ 2 := by ring
      _ = (d * δ) ^ 2 * (S₁ * μ₁ - S₀ * μ₀) ^ 2 := by rw [hrel]
  have hdδ : d * δ ≠ 0 := mul_ne_zero hd hδ
  have hden : (p₀ * (1 - δ₁) + (2 * d - p₀) * δ₂) * σ₁ ^ 2 * S₁ +
      (p₀ * δ₁ + (2 * d - p₀) * (1 - δ₂)) * σ₀ ^ 2 * S₀ =
      (d * δ) * ((1 + 2 * δ₂ / δ) * σ₁ ^ 2 * S₁ + (-1 + 2 * (1 - δ₂) / δ) * σ₀ ^ 2 * S₀) := by
    have h1' : p₀ * (1 - δ₁) + (2 * d - p₀) * δ₂ = (d * δ) * (1 + 2 * δ₂ / δ) := by
      rw [← hardThreshold_signal_var_coeff hd hδ hrel, mul_div_cancel₀ _ hdδ]
    have h2' : p₀ * δ₁ + (2 * d - p₀) * (1 - δ₂) = (d * δ) * (-1 + 2 * (1 - δ₂) / δ) := by
      rw [← hardThreshold_noise_var_coeff hd hδ hrel, mul_div_cancel₀ _ hdδ]
    rw [h1', h2']; ring
  rw [hnum, hden, sq, mul_assoc (d * δ), mul_div_mul_left _ _ hdδ, mul_div_assoc]
/-- Counterexample witnessing the sign discrepancy in `\eqref{eq:ep1}` (`main.tex` L1068, L1157):
under valid open-domain single-block parameters ($d = 4$, $p_0 = 2$, $\delta_1 = \delta_2 = 1/10$,
$\pi_1 = 3/10$, $\delta = 2/5$, $S_1 = S_0 = 1/2$, $\sigma_1 = \sigma_0 = 1/4$, $\mu_1 = 3/4$,
$\mu_0 = 1/4$), the paper-displayed `hardThresholdObjective` with $+1 + 2(1 - \delta_2)/\delta$
differs strictly from the exact reduced objective
$(d \delta)^{-1} \cdot \mathrm{hardThresholdRawSNR}^2$. -/
theorem hardThreshold_noise_var_coeff_erratum_counterexample :
    ∃ p₀ d π₁ δ₁ δ₂ δ S₁ μ₁ σ₁ S₀ μ₀ σ₀ : ℝ,
      0 < p₀ ∧ p₀ < d ∧ 0 < δ₁ ∧ 0 < δ₂ ∧ 0 < 1 - δ₁ - δ₂ ∧ δ₂ < π₁ ∧ π₁ < 1 ∧
      0 < S₁ ∧ S₁ ≤ 1 ∧ 0 < S₀ ∧ S₀ ≤ 1 ∧ 0 < σ₁ ∧ 0 < σ₀ ∧ 0 < μ₀ ∧ μ₀ < μ₁ ∧ μ₁ ≤ 1 ∧
      0 < (p₀ * (1 - δ₁) + (2 * d - p₀) * δ₂) * σ₁ ^ 2 * S₁ +
          (p₀ * δ₁ + (2 * d - p₀) * (1 - δ₂)) * σ₀ ^ 2 * S₀ ∧
      p₀ = d * Real.sqrt ((π₁ - δ₂) / (1 - δ₁ - δ₂)) ∧
      δ = hardThresholdDelta π₁ δ₁ δ₂ ∧
      p₀ * (1 - δ₁ - δ₂) = d * δ ∧
      (hardThresholdRawSNR p₀ d δ₁ δ₂ S₁ μ₁ σ₁ S₀ μ₀ σ₀) ^ 2 =
        (d * δ) * hardThresholdObjectiveRepaired δ₂ δ S₁ μ₁ σ₁ S₀ μ₀ σ₀ ∧
      (hardThresholdRawSNR p₀ d δ₁ δ₂ S₁ μ₁ σ₁ S₀ μ₀ σ₀) ^ 2 ≠
        (d * δ) * hardThresholdObjective δ₂ δ S₁ μ₁ σ₁ S₀ μ₀ σ₀ := by
  refine ⟨2, 4, 3 / 10, 1 / 10, 1 / 10, 2 / 5, 1 / 2, 3 / 4, 1 / 4, 1 / 2, 1 / 4, 1 / 4,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num, ?_, ?_⟩
  · norm_num [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
  · unfold hardThresholdDelta; norm_num [show (4 / 25 : ℝ) = (2 / 5) ^ 2 by norm_num]
  · exact hardThresholdRawSNR_sq_eq (δ := 2 / 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · rw [hardThresholdRawSNR_sq_eq (δ := 2 / 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    unfold hardThresholdObjectiveRepaired hardThresholdObjective
    norm_num
/-- Binary edge classification precision $\pi_1 S_1 / (\pi_0 S_0 + \pi_1 S_1)$. -/
def binaryEdgePrecision (π₀ π₁ S₀ S₁ : ℝ) : ℝ := π₁ * S₁ / (π₀ * S₀ + π₁ * S₁)
/-- Binary edge classification $F_1$-score objective at survival rates $(S_0, S_1)$. -/
def binaryEdgeF1 (π₀ π₁ S₀ S₁ : ℝ) : ℝ :=
  2 * binaryEdgePrecision π₀ π₁ S₀ S₁ * S₁ / (S₁ + binaryEdgePrecision π₀ π₁ S₀ S₁)
/-- Closed-form rational simplification of the binary edge $F_1$-score objective. -/
theorem binaryEdgeF1_eq {π₀ π₁ S₀ S₁ : ℝ} (hS₁ : S₁ ≠ 0) (hden : π₀ * S₀ + π₁ * S₁ ≠ 0) :
    binaryEdgeF1 π₀ π₁ S₀ S₁ = 2 * π₁ * S₁ / (π₀ * S₀ + π₁ * S₁ + π₁) := by
  unfold binaryEdgeF1 binaryEdgePrecision
  have hnum : 2 * (π₁ * S₁ / (π₀ * S₀ + π₁ * S₁)) * S₁ =
      S₁ * (2 * π₁ * S₁) / (π₀ * S₀ + π₁ * S₁) := by ring
  have hsum : S₁ + π₁ * S₁ / (π₀ * S₀ + π₁ * S₁) =
      S₁ * (π₀ * S₀ + π₁ * S₁ + π₁) / (π₀ * S₀ + π₁ * S₁) := by
    rw [add_div' _ _ _ hden]; ring
  rw [hnum, hsum, div_div_div_cancel_right₀ hden, mul_div_mul_left _ _ hS₁]
/-- Fisher's $Z$-transformation $r \mapsto \frac{1}{2} \log((1 + r)/(1 - r))$. -/
def fisherZ (r : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r))
@[simp] theorem fisherZ_zero : fisherZ 0 = 0 := by simp [fisherZ]
theorem fisherZ_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : 0 ≤ fisherZ r := by
  refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
  rw [one_le_div (by linarith)]; linarith
/-- Strict monotonicity of Fisher's $Z$-transformation on $(-1, 1)$. -/
theorem fisherZ_strictMonoOn : StrictMonoOn fisherZ (Set.Ioo (-1 : ℝ) 1) := by
  rintro x ⟨hx_lo, hx_hi⟩ y ⟨hy_lo, hy_hi⟩ hxy
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  refine Real.log_lt_log (div_pos (by linarith) (by linarith)) ?_
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
/-- Binary Bernoulli KL divergence $D(a \| b) = a \log(a / b) + (1 - a) \log((1 - a) / (1 - b))$,
reusing the canonical `InformationTheory.binaryKLDiv`. -/
abbrev binaryBernoulliKL (a b : ℝ) : ℝ := InformationTheory.binaryKLDiv a b
/-- Binary Bernoulli Shannon entropy $H(a) = a \log(1 / a) + (1 - a) \log(1 / (1 - a))$. -/
def bernoulliEntropy (a : ℝ) : ℝ := a * Real.log (1 / a) + (1 - a) * Real.log (1 / (1 - a))
/-- Binary Bernoulli KL divergence vanishes when both arguments coincide. -/
theorem binaryBernoulliKL_self (a : ℝ) : binaryBernoulliKL a a = 0 :=
  InformationTheory.binaryKLDiv_self a
/-- Gibbs' inequality for binary Bernoulli distributions: $D(a \| b) \geq 0$ on $(0, 1)$. -/
theorem binaryBernoulliKL_nonneg {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) : 0 ≤ binaryBernoulliKL a b :=
  InformationTheory.binaryKLDiv_nonneg ⟨ha0.le, ha1.le⟩ ⟨hb0, hb1⟩
theorem bernoulliEntropy_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 0 < bernoulliEntropy a := by
  unfold bernoulliEntropy
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  have hlog1 : 0 < Real.log (1 / a) := Real.log_pos ((one_lt_div ha0).2 ha1)
  have hlog2 : 0 < Real.log (1 / (1 - a)) := Real.log_pos ((one_lt_div h1a).2 (by linarith))
  positivity
/-- The block-Bernoulli Kullback-Leibler divergence $D_{\mathrm{KL}}(P_{\lambda, \varepsilon} \|
Q_\varepsilon)$ summing binary KL divergences over pairs inside and outside the extracted subgraph
blocks $\bigcup_{c=1}^C (U_c \times V_c)$. -/
def blockBernoulliKL {U V : Type*} [DecidableEq U] [DecidableEq V] [Fintype U] [Fintype V]
    {C : ℕ} (B : Fin C → QuasiBicliqueSubgraph U V) (π₁ π₀ π : ℝ) : ℝ :=
  (∑ _ij ∈ subgraphBlocks B, binaryBernoulliKL π₁ π) +
    (∑ _ij ∈ (subgraphBlocks B)ᶜ, binaryBernoulliKL π₀ π)
/-- Block-Bernoulli Shannon entropy $H(P_{\lambda, \varepsilon})$ across subgraph blocks. -/
def blockBernoulliEntropy {U V : Type*} [DecidableEq U] [DecidableEq V] [Fintype U] [Fintype V]
    {C : ℕ} (B : Fin C → QuasiBicliqueSubgraph U V) (π₁ π₀ : ℝ) : ℝ :=
  (∑ _ij ∈ subgraphBlocks B, bernoulliEntropy π₁) +
    (∑ _ij ∈ (subgraphBlocks B)ᶜ, bernoulliEntropy π₀)
/-- Cardinality decomposition of `blockBernoulliKL`. -/
theorem blockBernoulliKL_eq {U V : Type*} [DecidableEq U] [DecidableEq V] [Fintype U] [Fintype V]
    {C : ℕ} (B : Fin C → QuasiBicliqueSubgraph U V) (π₁ π₀ π : ℝ) : blockBernoulliKL B π₁ π₀ π =
      ((subgraphBlocks B).card : ℝ) * binaryBernoulliKL π₁ π +
        (((subgraphBlocks B)ᶜ.card : ℕ) : ℝ) * binaryBernoulliKL π₀ π := by
  unfold blockBernoulliKL; simp
/-- Nonnegativity of `blockBernoulliKL` for all $\pi_1, \pi_0, \pi \in (0, 1)$. -/
theorem blockBernoulliKL_nonneg {U V : Type*} [DecidableEq U] [DecidableEq V]
    [Fintype U] [Fintype V] {C : ℕ} (B : Fin C → QuasiBicliqueSubgraph U V)
    {π₁ π₀ π : ℝ} (hπ₁0 : 0 < π₁) (hπ₁1 : π₁ < 1)
    (hπ₀0 : 0 < π₀) (hπ₀1 : π₀ < 1) (hπ0 : 0 < π) (hπ1 : π < 1) :
    0 ≤ blockBernoulliKL B π₁ π₀ π := by
  rw [blockBernoulliKL_eq]
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (binaryBernoulliKL_nonneg hπ₁0 hπ₁1 hπ0 hπ1))
    (mul_nonneg (Nat.cast_nonneg _) (binaryBernoulliKL_nonneg hπ₀0 hπ₀1 hπ0 hπ1))

/-- Normalized block-Bernoulli Kullback-Leibler divergence
$D_{\mathrm{KL}}(P_{\lambda, \varepsilon} \| Q_\varepsilon) / H(P_{\lambda, \varepsilon})$
(`main.tex` line 1177). -/
def normalizedBlockBernoulliKL {U V : Type*} [DecidableEq U] [DecidableEq V]
    [Fintype U] [Fintype V] {C : ℕ} (B : Fin C → QuasiBicliqueSubgraph U V)
    (π₁ π₀ π : ℝ) : ℝ :=
  blockBernoulliKL B π₁ π₀ π / blockBernoulliEntropy B π₁ π₀

/-- Nonnegativity of `normalizedBlockBernoulliKL` for all $\pi_1, \pi_0, \pi \in (0, 1)$. -/
theorem normalizedBlockBernoulliKL_nonneg {U V : Type*} [DecidableEq U] [DecidableEq V]
    [Fintype U] [Fintype V] {C : ℕ} (B : Fin C → QuasiBicliqueSubgraph U V)
    {π₁ π₀ π : ℝ} (hπ₁0 : 0 < π₁) (hπ₁1 : π₁ < 1)
    (hπ₀0 : 0 < π₀) (hπ₀1 : π₀ < 1) (hπ0 : 0 < π) (hπ1 : π < 1) :
    0 ≤ normalizedBlockBernoulliKL B π₁ π₀ π := by
  refine div_nonneg (blockBernoulliKL_nonneg B hπ₁0 hπ₁1 hπ₀0 hπ₀1 hπ0 hπ1) ?_
  exact add_nonneg
    (Finset.sum_nonneg (fun _ _ ↦ (bernoulliEntropy_pos hπ₁0 hπ₁1).le))
    (Finset.sum_nonneg (fun _ _ ↦ (bernoulliEntropy_pos hπ₀0 hπ₀1).le))

end

end Papers.arxiv_2606_03018
