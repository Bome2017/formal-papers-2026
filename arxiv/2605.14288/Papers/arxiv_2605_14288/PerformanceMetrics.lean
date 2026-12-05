module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelica Babei, Ujjawal Shah, Malick Kebe,
   "How Twist Class Redundancy Drives the Prediction of Traces of Frobenius of Elliptic Curves",
   arXiv:2605.14288, https://arxiv.org/abs/2605.14288. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.KMeans
public import PaperLib.Statistics.DecisionTheory.ErrorMetrics.Basic

/-!
# Comparison and Performance Metrics for Frobenius Trace Prediction

This module formalizes the predictive comparison metrics, binary and multiclass Matthews
correlation coefficients, four-cell model-agreement contingency decompositions, and empirical
proxy-proximity tables used to evaluate Frobenius trace predictors on elliptic curve datasets:

1. **Comparison metrics (`testMAE`, `testRMSE`, `modelDisagreement`)**: finite-sample Mean
   Absolute Error, Root Mean Squared Error, and pairwise model disagreement rate, with bridges to
   `Statistics.sampleMAEOn`, `Statistics.sampleMSE`, `ProbabilityTheory.sampleRMSE`, and
   `ProbabilityTheory.classificationErrorRate`, Cauchy--Schwarz `testMAE ≤ testRMSE`, nonempty
   zero characterizations, and the pseudometric triangle inequality for `modelDisagreement`.
2. **Four-cell contingency decomposition**: exact partition into `bothCorrectCount`,
   `firstCorrectSecondWrongCount`, `secondCorrectFirstWrongCount`, and `bothWrongCount`, marginal
   recovery of `correctCount`, decomposition of `modelDisagreement` via `bothWrongDistinctCount`,
   and sharp equality characterization (unconditional for `Bool` and sign-opposite predictions).
3. **Binary Matthews correlation coefficient (`binaryMCC`)**: polynomial difference-of-squares
   identity, `[-1, 1]` range bound on nonnegative counts, characterizations of `+1`, `-1`, and `0`,
   and sign/invariance symmetries under prediction inversion and class swapping.
4. **Gorodkin's multiclass MCC (`multiclassMCC`)**: triple-sum and trace-marginal formulations,
   exact `K = 2` reduction to `binaryMCC`, universal Cauchy--Schwarz `[-1, 1]` range bound,
   diagonal perfect-prediction theorem, and empirical confusion matrices `confusionMatrixOf`.
5. **Empirical tables**: exact rational verification of the 25-prime twist-hash and `k = 8` proxy
   MCC vectors, mean/max/MAE bounds, unique strict MAE optimality of `k = 8` across `k ∈ [7, 16]`,
   and 25-prime four-cell contingency identities.

## Main declarations

- `Papers.arxiv_2605_14288.testMAE`, `Papers.arxiv_2605_14288.testRMSE`,
  `Papers.arxiv_2605_14288.testMAE_eq_sampleMAEOn`,
  `Papers.arxiv_2605_14288.testRMSE_eq_sampleRMSE`,
  `Papers.arxiv_2605_14288.testMAE_le_testRMSE`: finite-sample MAE and RMSE.
- `Papers.arxiv_2605_14288.modelDisagreement`,
  `Papers.arxiv_2605_14288.modelDisagreement_eq_classificationErrorRate`,
  `Papers.arxiv_2605_14288.modelDisagreement_triangle`: pairwise disagreement pseudometric.
- `Papers.arxiv_2605_14288.correctCount`, `Papers.arxiv_2605_14288.bothCorrectCount`,
  `Papers.arxiv_2605_14288.firstCorrectSecondWrongCount`,
  `Papers.arxiv_2605_14288.secondCorrectFirstWrongCount`,
  `Papers.arxiv_2605_14288.bothWrongCount`, `Papers.arxiv_2605_14288.bothWrongDistinctCount`,
  `Papers.arxiv_2605_14288.four_cell_count_sum`,
  `Papers.arxiv_2605_14288.modelDisagreement_eq_contingency_counts`,
  `Papers.arxiv_2605_14288.contingency_offDiag_div_eq_modelDisagreement_iff`: contingency counts.
- `Papers.arxiv_2605_14288.binaryMCC`, `Papers.arxiv_2605_14288.binaryMCC_denom_sub_num_sq`,
  `Papers.arxiv_2605_14288.binaryMCC_mem_Icc`, `Papers.arxiv_2605_14288.binaryMCC_eq_one_iff`,
  `Papers.arxiv_2605_14288.binaryMCC_eq_neg_one_iff`,
  `Papers.arxiv_2605_14288.binaryMCC_eq_zero_iff`: binary Matthews correlation coefficient.
- `Papers.arxiv_2605_14288.multiclassMCC`,
  `Papers.arxiv_2605_14288.multiclassMCC_eq_trace_marginal`,
  `Papers.arxiv_2605_14288.multiclassMCC_fin_two_eq_binaryMCC`,
  `Papers.arxiv_2605_14288.multiclassMCC_mem_Icc`,
  `Papers.arxiv_2605_14288.multiclassMCC_eq_one_of_diag`,
  `Papers.arxiv_2605_14288.confusionMatrixOf`,
  `Papers.arxiv_2605_14288.multiclassMCC_confusionMatrixOf_self`: Gorodkin's multiclass MCC.
- `Papers.arxiv_2605_14288.twistHashReportedMCC`, `Papers.arxiv_2605_14288.proxyK8ReportedMCC`,
  `Papers.arxiv_2605_14288.proxyReportedMAE`,
  `Papers.arxiv_2605_14288.proxyK8_reported_mcc_proximity`,
  `Papers.arxiv_2605_14288.proxyReportedMAE_strict_min_at_k8`: empirical table verifications.

## Source correspondence

From `twists.tex`:
- `\label{subsec: comparison}` (lines 308--316): `testMAE`, `testRMSE`, `modelDisagreement`.
- `\label{s: mcc}` (lines 317--332): `binaryMCC`, `multiclassMCC`, `confusionMatrixOf`.
- `\label{tab:proxy_proximity}` (lines 550--587): `proxyReportedMAE`,
  `proxyReportedMAE_strict_min_at_k8`, `proxyK8_reported_mcc_proximity`.
- `\label{tab:merged_metrics}` (lines 644--697): `twistHashReportedMCC`, `proxyK8ReportedMCC`,
  `twistHashReportedCorrect`, `proxyK8ReportedCorrect`.
- `\label{tab:disagreement_k8}`, `\label{tab:disagreement_updated}` (lines 700--776):
  four-cell contingency definitions, `k8_contingency_table_verified`,
  `k7_contingency_table_verified`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2605_14288

/-! ### 1. Comparison Metrics: MAE, RMSE, and Model Disagreement -/

section ComparisonMetrics
variable {ι β : Type*}

/-- Finite-sample Mean Absolute Error $\frac{1}{|S|} \sum_{i \in S} |y_i - \hat{y}_i|$ between
true values `y` and predictions `yHat` over a finite test set `S`. -/
noncomputable def testMAE (S : Finset ι) (y yHat : ι → ℝ) : ℝ :=
  (1 / (S.card : ℝ)) * ∑ i ∈ S, |y i - yHat i|
lemma testMAE_def (S : Finset ι) (y yHat : ι → ℝ) :
    testMAE S y yHat = (1 / (S.card : ℝ)) * ∑ i ∈ S, |y i - yHat i| := rfl
@[simp, grind =] lemma testMAE_apply (S : Finset ι) (y yHat : ι → ℝ) :
    testMAE S y yHat = (1 / (S.card : ℝ)) * ∑ i ∈ S, |y i - yHat i| := rfl

/-- Exact bridge from `testMAE` to `Statistics.sampleMAEOn`. -/
theorem testMAE_eq_sampleMAEOn (S : Finset ι) (y yHat : ι → ℝ) :
    testMAE S y yHat = Statistics.sampleMAEOn S yHat y := by
  rw [testMAE_apply, Statistics.sampleMAEOn_apply, one_div_mul_eq_div]
  exact congrArg (· / (S.card : ℝ)) (Finset.sum_congr rfl fun i _ ↦ abs_sub_comm (y i) (yHat i))

/-- Over `Finset.univ`, `testMAE` agrees identically with `ProbabilityTheory.sampleMAE`. -/
theorem testMAE_univ_eq_sampleMAE [Fintype ι] (y yHat : ι → ℝ) :
    testMAE Finset.univ y yHat = ProbabilityTheory.sampleMAE y yHat := by
  rw [testMAE_eq_sampleMAEOn, Statistics.sampleMAEOn_symm, Statistics.sampleMAEOn_univ_eq_sampleMAE]

lemma testMAE_empty (y yHat : ι → ℝ) : testMAE (∅ : Finset ι) y yHat = 0 := by simp
/-- Self-vanishing of `testMAE`. -/
theorem testMAE_self (S : Finset ι) (y : ι → ℝ) : testMAE S y y = 0 := by simp
/-- Nonnegativity of `testMAE`. -/
theorem testMAE_nonneg (S : Finset ι) (y yHat : ι → ℝ) : 0 ≤ testMAE S y yHat := by
  rw [testMAE_eq_sampleMAEOn]; exact Statistics.sampleMAEOn_nonneg S yHat y
/-- Symmetry of `testMAE` in true and predicted vectors. -/
theorem testMAE_symm (S : Finset ι) (y yHat : ι → ℝ) : testMAE S y yHat = testMAE S yHat y := by
  rw [testMAE_eq_sampleMAEOn, testMAE_eq_sampleMAEOn, Statistics.sampleMAEOn_symm]
/-- On a nonempty test set `S`, `testMAE S y yHat = 0` iff `y` and `yHat` agree on `S`. -/
theorem testMAE_eq_zero_iff {S : Finset ι} (hS : S.Nonempty) (y yHat : ι → ℝ) :
    testMAE S y yHat = 0 ↔ ∀ i ∈ S, y i = yHat i := by
  rw [testMAE_eq_sampleMAEOn, Statistics.sampleMAEOn_symm, Statistics.sampleMAEOn_eq_zero_iff hS]
/-- Triangle inequality for `testMAE` on any finite test set `S`. -/
theorem testMAE_triangle (S : Finset ι) (f g h : ι → ℝ) :
    testMAE S f h ≤ testMAE S f g + testMAE S g h := by
  simp only [testMAE_apply, ← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ abs_sub_le (f i) (g i) (h i))
    (by positivity)

/-- Finite-sample Root Mean Squared Error $\sqrt{\frac{1}{|S|} \sum_{i \in S} (y_i - \hat{y}_i)^2}$
between true values `y` and predictions `yHat` over a finite test set `S`. -/
noncomputable def testRMSE (S : Finset ι) (y yHat : ι → ℝ) : ℝ :=
  Real.sqrt ((1 / (S.card : ℝ)) * ∑ i ∈ S, (y i - yHat i) ^ 2)
lemma testRMSE_def (S : Finset ι) (y yHat : ι → ℝ) :
    testRMSE S y yHat = Real.sqrt ((1 / (S.card : ℝ)) * ∑ i ∈ S, (y i - yHat i) ^ 2) := rfl
@[simp, grind =] lemma testRMSE_apply (S : Finset ι) (y yHat : ι → ℝ) :
    testRMSE S y yHat = Real.sqrt ((1 / (S.card : ℝ)) * ∑ i ∈ S, (y i - yHat i) ^ 2) := rfl

/-- Exact bridge from `testRMSE` to `ProbabilityTheory.sampleRMSE` on any finite test set `S`. -/
theorem testRMSE_eq_sampleRMSE (S : Finset ι) (y yHat : ι → ℝ) :
    testRMSE S y yHat = Statistics.sampleRMSE S (fun i ↦ yHat i - y i) := by
  rw [testRMSE_apply, Statistics.sampleRMSE_apply, one_div_mul_eq_div]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ sub_sq_comm (y i) (yHat i)

/-- Exact `Fin N` bridge from `testRMSE Finset.univ` to `ProbabilityTheory.sampleRMSE`. -/
theorem testRMSE_univ_fin_eq_sampleRMSE {N : ℕ} (y yHat : Fin N → ℝ) :
    testRMSE Finset.univ y yHat =
      Statistics.sampleRMSE Finset.univ (fun i ↦ yHat i - y i) :=
  testRMSE_eq_sampleRMSE Finset.univ y yHat

/-- Exact bridge from `testRMSE` to the square root of `Statistics.sampleMSE`. -/
theorem testRMSE_eq_sqrt_sampleMSE (S : Finset ι) (y yHat : ι → ℝ) :
    testRMSE S y yHat = Real.sqrt (Statistics.sampleMSE S yHat y) := by
  rw [testRMSE_eq_sampleRMSE, Statistics.sampleMSE_eq_sampleRMSE_sq,
    Real.sqrt_sq (Statistics.sampleRMSE_nonneg _ _)]

/-- Squared `testRMSE` equals `Statistics.sampleMSE`. -/
theorem testRMSE_sq (S : Finset ι) (y yHat : ι → ℝ) :
    testRMSE S y yHat ^ 2 = Statistics.sampleMSE S yHat y := by
  rw [testRMSE_eq_sampleRMSE, ← Statistics.sampleMSE_eq_sampleRMSE_sq]

lemma testRMSE_empty (y yHat : ι → ℝ) : testRMSE (∅ : Finset ι) y yHat = 0 := by simp
/-- Self-vanishing of `testRMSE`. -/
theorem testRMSE_self (S : Finset ι) (y : ι → ℝ) : testRMSE S y y = 0 := by simp
/-- Nonnegativity of `testRMSE`. -/
theorem testRMSE_nonneg (S : Finset ι) (y yHat : ι → ℝ) : 0 ≤ testRMSE S y yHat :=
  Real.sqrt_nonneg _
/-- Symmetry of `testRMSE` in true and predicted vectors. -/
theorem testRMSE_symm (S : Finset ι) (y yHat : ι → ℝ) :
    testRMSE S y yHat = testRMSE S yHat y := by
  rw [testRMSE_eq_sqrt_sampleMSE, testRMSE_eq_sqrt_sampleMSE, Statistics.sampleMSE_symm]
/-- Cauchy--Schwarz inequality: `testMAE` never exceeds `testRMSE` on any finite test set `S`. -/
theorem testMAE_le_testRMSE (S : Finset ι) (y yHat : ι → ℝ) :
    testMAE S y yHat ≤ testRMSE S y yHat := by
  rw [testMAE_eq_sampleMAEOn, testRMSE_eq_sampleRMSE]
  exact Statistics.sampleMAEOn_le_sampleRMSE S yHat y
/-- On a nonempty test set `S`, `testRMSE S y yHat = 0` iff `y` and `yHat` agree on `S`. -/
theorem testRMSE_eq_zero_iff {S : Finset ι} (hS : S.Nonempty) (y yHat : ι → ℝ) :
    testRMSE S y yHat = 0 ↔ ∀ i ∈ S, y i = yHat i := by
  rw [testRMSE_eq_sqrt_sampleMSE, Real.sqrt_eq_zero (Statistics.sampleMSE_nonneg S yHat y),
    Statistics.sampleMSE_symm, Statistics.sampleMSE_eq_zero_iff hS]

/-- Pairwise model disagreement $\frac{1}{|S|} \sum_{i \in S} \mathbf{1}(\hat{y}_i^{(A)} \ne
\hat{y}_i^{(B)})$ measuring the fraction of mismatched predictions on `S`. -/
noncomputable def modelDisagreement (S : Finset ι) [DecidableEq β] (yHatA yHatB : ι → β) : ℝ :=
  (1 / (S.card : ℝ)) * ∑ i ∈ S, if yHatA i ≠ yHatB i then (1 : ℝ) else 0
lemma modelDisagreement_def (S : Finset ι) [DecidableEq β] (yHatA yHatB : ι → β) :
    modelDisagreement S yHatA yHatB =
      (1 / (S.card : ℝ)) * ∑ i ∈ S, if yHatA i ≠ yHatB i then (1 : ℝ) else 0 := rfl
@[simp, grind =] lemma modelDisagreement_apply (S : Finset ι) [DecidableEq β]
    (yHatA yHatB : ι → β) :
    modelDisagreement S yHatA yHatB =
      (1 / (S.card : ℝ)) * ∑ i ∈ S, if yHatA i ≠ yHatB i then (1 : ℝ) else 0 := rfl

/-- Exact bridge from `modelDisagreement` to `ProbabilityTheory.classificationErrorRate`. -/
theorem modelDisagreement_eq_classificationErrorRate (S : Finset ι) [DecidableEq β]
    (yHatA yHatB : ι → β) :
    modelDisagreement S yHatA yHatB =
      ProbabilityTheory.classificationErrorRate S yHatA yHatB := by
  rw [modelDisagreement_apply, ProbabilityTheory.classificationErrorRate_apply,
    Finset.sum_boole, one_div_mul_eq_div]

lemma modelDisagreement_empty [DecidableEq β] (yHatA yHatB : ι → β) :
    modelDisagreement (∅ : Finset ι) yHatA yHatB = 0 := by simp
/-- Self-vanishing of `modelDisagreement`. -/
theorem modelDisagreement_self (S : Finset ι) [DecidableEq β] (yHat : ι → β) :
    modelDisagreement S yHat yHat = 0 := by simp
/-- Nonnegativity of `modelDisagreement`. -/
theorem modelDisagreement_nonneg (S : Finset ι) [DecidableEq β] (yHatA yHatB : ι → β) :
    0 ≤ modelDisagreement S yHatA yHatB := by
  rw [modelDisagreement_eq_classificationErrorRate]
  exact ProbabilityTheory.classificationErrorRate_nonneg S yHatA yHatB
/-- Upper bound `modelDisagreement S yHatA yHatB ≤ 1`. -/
theorem modelDisagreement_le_one (S : Finset ι) [DecidableEq β] (yHatA yHatB : ι → β) :
    modelDisagreement S yHatA yHatB ≤ 1 := by
  rw [modelDisagreement_eq_classificationErrorRate]
  exact ProbabilityTheory.classificationErrorRate_le_one S yHatA yHatB
/-- Range membership `modelDisagreement S yHatA yHatB ∈ Set.Icc 0 1`. -/
theorem modelDisagreement_mem_Icc (S : Finset ι) [DecidableEq β] (yHatA yHatB : ι → β) :
    modelDisagreement S yHatA yHatB ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨modelDisagreement_nonneg S yHatA yHatB, modelDisagreement_le_one S yHatA yHatB⟩
/-- Symmetry of `modelDisagreement`. -/
theorem modelDisagreement_symm (S : Finset ι) [DecidableEq β] (yHatA yHatB : ι → β) :
    modelDisagreement S yHatA yHatB = modelDisagreement S yHatB yHatA := by
  simp only [modelDisagreement_apply]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by simp [ne_comm])
/-- On a nonempty test set `S`, `modelDisagreement = 0` iff the two models agree on all of `S`. -/
theorem modelDisagreement_eq_zero_iff {S : Finset ι} (hS : S.Nonempty) [DecidableEq β]
    (yHatA yHatB : ι → β) :
    modelDisagreement S yHatA yHatB = 0 ↔ ∀ i ∈ S, yHatA i = yHatB i := by
  rw [modelDisagreement_eq_classificationErrorRate]
  exact ProbabilityTheory.classificationErrorRate_eq_zero_iff hS yHatA yHatB
/-- Pseudometric triangle inequality for `modelDisagreement` across any three predictors. -/
theorem modelDisagreement_triangle (S : Finset ι) [DecidableEq β] (f g h : ι → β) :
    modelDisagreement S f h ≤ modelDisagreement S f g + modelDisagreement S g h := by
  simp only [modelDisagreement_apply, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  split_ifs with hfh hfg hgh <;> simp_all

end ComparisonMetrics

/-! ### 2. Four-Cell Agreement and Disagreement Contingency Decomposition -/

section ContingencyDecomposition
variable {ι β : Type*} [DecidableEq β]

/-- Number of test instances in `S` on which predictor `yHat` matches the true label `y`. -/
def correctCount (S : Finset ι) (y yHat : ι → β) : ℕ := (S.filter fun i ↦ yHat i = y i).card
lemma correctCount_def (S : Finset ι) (y yHat : ι → β) :
    correctCount S y yHat = (S.filter fun i ↦ yHat i = y i).card := rfl
@[simp, grind =] lemma correctCount_apply (S : Finset ι) (y yHat : ι → β) :
    correctCount S y yHat = (S.filter fun i ↦ yHat i = y i).card := rfl

/-- Normalized `correctCount` equals `ProbabilityTheory.classificationAccuracy`. -/
theorem correctCount_div_card_eq_classificationAccuracy (S : Finset ι) (y yHat : ι → β) :
    (correctCount S y yHat : ℝ) / (S.card : ℝ) =
      ProbabilityTheory.classificationAccuracy S yHat y := rfl

/-- Count of test instances in `S` where both models `yHatA` and `yHatB` predict `y` correctly. -/
def bothCorrectCount (S : Finset ι) (y yHatA yHatB : ι → β) : ℕ :=
  (S.filter fun i ↦ yHatA i = y i ∧ yHatB i = y i).card
lemma bothCorrectCount_def (S : Finset ι) (y yHatA yHatB : ι → β) :
    bothCorrectCount S y yHatA yHatB = (S.filter fun i ↦ yHatA i = y i ∧ yHatB i = y i).card := rfl
@[simp, grind =] lemma bothCorrectCount_apply (S : Finset ι) (y yHatA yHatB : ι → β) :
    bothCorrectCount S y yHatA yHatB = (S.filter fun i ↦ yHatA i = y i ∧ yHatB i = y i).card := rfl

/-- Count of test instances in `S` where `yHatA` is correct and `yHatB` is wrong. -/
def firstCorrectSecondWrongCount (S : Finset ι) (y yHatA yHatB : ι → β) : ℕ :=
  (S.filter fun i ↦ yHatA i = y i ∧ yHatB i ≠ y i).card
lemma firstCorrectSecondWrongCount_def (S : Finset ι) (y yHatA yHatB : ι → β) :
    firstCorrectSecondWrongCount S y yHatA yHatB =
      (S.filter fun i ↦ yHatA i = y i ∧ yHatB i ≠ y i).card := rfl
@[simp, grind =] lemma firstCorrectSecondWrongCount_apply (S : Finset ι) (y yHatA yHatB : ι → β) :
    firstCorrectSecondWrongCount S y yHatA yHatB =
      (S.filter fun i ↦ yHatA i = y i ∧ yHatB i ≠ y i).card := rfl

/-- Count of test instances in `S` where `yHatB` is correct and `yHatA` is wrong. -/
def secondCorrectFirstWrongCount (S : Finset ι) (y yHatA yHatB : ι → β) : ℕ :=
  (S.filter fun i ↦ yHatA i ≠ y i ∧ yHatB i = y i).card
lemma secondCorrectFirstWrongCount_def (S : Finset ι) (y yHatA yHatB : ι → β) :
    secondCorrectFirstWrongCount S y yHatA yHatB =
      (S.filter fun i ↦ yHatA i ≠ y i ∧ yHatB i = y i).card := rfl
@[simp, grind =] lemma secondCorrectFirstWrongCount_apply (S : Finset ι) (y yHatA yHatB : ι → β) :
    secondCorrectFirstWrongCount S y yHatA yHatB =
      (S.filter fun i ↦ yHatA i ≠ y i ∧ yHatB i = y i).card := rfl

/-- Count of test instances in `S` where both `yHatA` and `yHatB` predict `y` incorrectly. -/
def bothWrongCount (S : Finset ι) (y yHatA yHatB : ι → β) : ℕ :=
  (S.filter fun i ↦ yHatA i ≠ y i ∧ yHatB i ≠ y i).card
lemma bothWrongCount_def (S : Finset ι) (y yHatA yHatB : ι → β) :
    bothWrongCount S y yHatA yHatB = (S.filter fun i ↦ yHatA i ≠ y i ∧ yHatB i ≠ y i).card := rfl
@[simp, grind =] lemma bothWrongCount_apply (S : Finset ι) (y yHatA yHatB : ι → β) :
    bothWrongCount S y yHatA yHatB = (S.filter fun i ↦ yHatA i ≠ y i ∧ yHatB i ≠ y i).card := rfl

/-- Count of test instances in `S` where both models are wrong with distinct wrong predictions. -/
def bothWrongDistinctCount (S : Finset ι) (y yHatA yHatB : ι → β) : ℕ :=
  (S.filter fun i ↦ yHatA i ≠ y i ∧ yHatB i ≠ y i ∧ yHatA i ≠ yHatB i).card
lemma bothWrongDistinctCount_def (S : Finset ι) (y yHatA yHatB : ι → β) :
    bothWrongDistinctCount S y yHatA yHatB =
      (S.filter fun i ↦ yHatA i ≠ y i ∧ yHatB i ≠ y i ∧ yHatA i ≠ yHatB i).card := rfl
@[simp, grind =] lemma bothWrongDistinctCount_apply (S : Finset ι) (y yHatA yHatB : ι → β) :
    bothWrongDistinctCount S y yHatA yHatB =
      (S.filter fun i ↦ yHatA i ≠ y i ∧ yHatB i ≠ y i ∧ yHatA i ≠ yHatB i).card := rfl

/-- `bothWrongDistinctCount` never exceeds `bothWrongCount`. -/
theorem bothWrongDistinctCount_le_bothWrongCount (S : Finset ι) (y yHatA yHatB : ι → β) :
    bothWrongDistinctCount S y yHatA yHatB ≤ bothWrongCount S y yHatA yHatB :=
  Finset.card_le_card fun _ hi ↦ by
    simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1, hi.2.2.1⟩

/-- First-model marginal identity: `correctCount S y yHatA` splits into `bothCorrectCount` plus
`firstCorrectSecondWrongCount`. -/
theorem correctCount_first_eq (S : Finset ι) (y yHatA yHatB : ι → β) :
    correctCount S y yHatA =
      bothCorrectCount S y yHatA yHatB + firstCorrectSecondWrongCount S y yHatA yHatB := by
  simp only [correctCount_apply, bothCorrectCount_apply, firstCorrectSecondWrongCount_apply,
    ← Finset.filter_filter]
  exact (Finset.card_filter_add_card_filter_not (fun i ↦ yHatB i = y i)).symm

/-- Second-model marginal identity: `correctCount S y yHatB` splits into `bothCorrectCount` plus
`secondCorrectFirstWrongCount`. -/
theorem correctCount_second_eq (S : Finset ι) (y yHatA yHatB : ι → β) :
    correctCount S y yHatB =
      bothCorrectCount S y yHatA yHatB + secondCorrectFirstWrongCount S y yHatA yHatB := by
  have hcomm : bothCorrectCount S y yHatA yHatB = bothCorrectCount S y yHatB yHatA := by
    simp only [bothCorrectCount_apply]; congr 1; ext i; simp [and_comm]
  have hoff : secondCorrectFirstWrongCount S y yHatA yHatB =
      firstCorrectSecondWrongCount S y yHatB yHatA := by
    simp only [secondCorrectFirstWrongCount_apply, firstCorrectSecondWrongCount_apply]
    congr 1; ext i; simp [and_comm]
  rw [hcomm, hoff, ← correctCount_first_eq]

/-- Four-cell contingency partition identity: the four accuracy/error cells sum to `S.card`. -/
theorem four_cell_count_sum (S : Finset ι) (y yHatA yHatB : ι → β) :
    bothCorrectCount S y yHatA yHatB + firstCorrectSecondWrongCount S y yHatA yHatB +
      secondCorrectFirstWrongCount S y yHatA yHatB + bothWrongCount S y yHatA yHatB = S.card := by
  have h1 := (correctCount_first_eq S y yHatA yHatB).symm
  have h2 : secondCorrectFirstWrongCount S y yHatA yHatB + bothWrongCount S y yHatA yHatB =
      (S.filter fun i ↦ yHatA i ≠ y i).card := by
    simp only [secondCorrectFirstWrongCount_apply, bothWrongCount_apply, ← Finset.filter_filter]
    exact Finset.card_filter_add_card_filter_not (fun i ↦ yHatB i = y i)
  rw [add_assoc, h2, h1, correctCount_apply]
  exact Finset.card_filter_add_card_filter_not (fun i ↦ yHatA i = y i)

/-- Raw disagreement count equals the sum of the two off-diagonal correctness cells and
`bothWrongDistinctCount`. -/
theorem disagreement_card_eq_contingency_counts (S : Finset ι) (y yHatA yHatB : ι → β) :
    (S.filter fun i ↦ yHatA i ≠ yHatB i).card =
      firstCorrectSecondWrongCount S y yHatA yHatB +
        secondCorrectFirstWrongCount S y yHatA yHatB +
        bothWrongDistinctCount S y yHatA yHatB := by
  classical
  let A := S.filter fun i ↦ yHatA i = y i ∧ yHatB i ≠ y i
  let B := S.filter fun i ↦ yHatA i ≠ y i ∧ yHatB i = y i
  let C := S.filter fun i ↦ yHatA i ≠ y i ∧ yHatB i ≠ y i ∧ yHatA i ≠ yHatB i
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB ↦
    (Finset.mem_filter.mp hiB).2.1 (Finset.mem_filter.mp hiA).2.1
  have hAC : Disjoint A C := Finset.disjoint_left.mpr fun i hiA hiC ↦
    (Finset.mem_filter.mp hiC).2.1 (Finset.mem_filter.mp hiA).2.1
  have hBC : Disjoint B C := Finset.disjoint_left.mpr fun i hiB hiC ↦
    (Finset.mem_filter.mp hiC).2.2.1 (Finset.mem_filter.mp hiB).2.2
  have hunion : (S.filter fun i ↦ yHatA i ≠ yHatB i) = A ∪ B ∪ C := by
    ext i; simp only [A, B, C, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun ⟨hiS, hne⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hA : yHatA i = y i
      · exact Or.inl (Or.inl ⟨hiS, hA, fun hB ↦ hne (hA.trans hB.symm)⟩)
      · by_cases hB : yHatB i = y i
        · exact Or.inl (Or.inr ⟨hiS, hA, hB⟩)
        · exact Or.inr ⟨hiS, hA, hB, hne⟩
    · rcases h with ((⟨hiS, hA, hB⟩ | ⟨hiS, hA, hB⟩) | ⟨hiS, _, _, hne⟩)
      · exact ⟨hiS, fun heq ↦ hB (heq.symm.trans hA)⟩
      · exact ⟨hiS, fun heq ↦ hA (heq.trans hB)⟩
      · exact ⟨hiS, hne⟩
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
    Finset.card_union_of_disjoint hAB]
  rfl

/-- Exact contingency decomposition of `modelDisagreement` into the two one-correct/one-wrong
cells plus `bothWrongDistinctCount`. -/
theorem modelDisagreement_eq_contingency_counts (S : Finset ι) (y yHatA yHatB : ι → β) :
    modelDisagreement S yHatA yHatB =
      ((firstCorrectSecondWrongCount S y yHatA yHatB +
        secondCorrectFirstWrongCount S y yHatA yHatB +
        bothWrongDistinctCount S y yHatA yHatB : ℕ) : ℝ) / (S.card : ℝ) := by
  rw [modelDisagreement_eq_classificationErrorRate,
    ProbabilityTheory.classificationErrorRate_apply,
    disagreement_card_eq_contingency_counts S y yHatA yHatB]

/-- Lower bound on `modelDisagreement` from the off-diagonal correctness counts alone. -/
theorem contingency_offDiag_div_le_modelDisagreement (S : Finset ι) (y yHatA yHatB : ι → β) :
    ((firstCorrectSecondWrongCount S y yHatA yHatB +
      secondCorrectFirstWrongCount S y yHatA yHatB : ℕ) : ℝ) / (S.card : ℝ) ≤
      modelDisagreement S yHatA yHatB := by
  rw [modelDisagreement_eq_contingency_counts S y yHatA yHatB]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right _ _) (Nat.cast_nonneg _)

/-- On a nonempty test set `S`, the off-diagonal correctness fraction equals `modelDisagreement`
iff whenever both models err on `i ∈ S`, they make the same wrong prediction. -/
theorem contingency_offDiag_div_eq_modelDisagreement_iff {S : Finset ι} (hS : S.Nonempty)
    (y yHatA yHatB : ι → β) :
    ((firstCorrectSecondWrongCount S y yHatA yHatB +
      secondCorrectFirstWrongCount S y yHatA yHatB : ℕ) : ℝ) / (S.card : ℝ) =
      modelDisagreement S yHatA yHatB ↔
      ∀ i ∈ S, yHatA i ≠ y i → yHatB i ≠ y i → yHatA i = yHatB i := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  rw [modelDisagreement_eq_contingency_counts S y yHatA yHatB, div_left_inj₀ hcard,
    Nat.cast_inj, left_eq_add, bothWrongDistinctCount_apply, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  exact ⟨fun h i hi hA hB ↦ by_contra fun hne ↦ h hi ⟨hA, hB, hne⟩,
    fun h i hi ⟨hA, hB, hne⟩ ↦ hne (h i hi hA hB)⟩

/-- For binary (`Bool`) labels, off-diagonal correctness counts unconditionally determine
`modelDisagreement`. -/
theorem contingency_offDiag_div_eq_modelDisagreement_bool (S : Finset ι)
    (y yHatA yHatB : ι → Bool) :
    ((firstCorrectSecondWrongCount S y yHatA yHatB +
      secondCorrectFirstWrongCount S y yHatA yHatB : ℕ) : ℝ) / (S.card : ℝ) =
      modelDisagreement S yHatA yHatB := by
  have hzero : bothWrongDistinctCount S y yHatA yHatB = 0 := by
    rw [bothWrongDistinctCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ ⟨hA, hB, hne⟩; revert hA hB hne
    cases y i <;> cases yHatA i <;> cases yHatB i <;> decide
  rw [modelDisagreement_eq_contingency_counts S y yHatA yHatB, hzero, add_zero]

/-- For integer-valued sign-matching predictions where each model predicts `y i` or `-y i` on
every `i ∈ S`, off-diagonal correctness counts determine `modelDisagreement` exactly. -/
theorem contingency_offDiag_div_eq_modelDisagreement_of_pm (S : Finset ι)
    (y yHatA yHatB : ι → ℤ) (hA : ∀ i ∈ S, yHatA i = y i ∨ yHatA i = -y i)
    (hB : ∀ i ∈ S, yHatB i = y i ∨ yHatB i = -y i) :
    ((firstCorrectSecondWrongCount S y yHatA yHatB +
      secondCorrectFirstWrongCount S y yHatA yHatB : ℕ) : ℝ) / (S.card : ℝ) =
      modelDisagreement S yHatA yHatB := by
  by_cases hS : S.Nonempty
  · rw [contingency_offDiag_div_eq_modelDisagreement_iff hS]
    exact fun i hi hAi hBi ↦ ((hA i hi).resolve_left hAi).trans ((hB i hi).resolve_left hBi).symm
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp

end ContingencyDecomposition

/-! ### 3. Binary Matthews Correlation Coefficient -/

section BinaryMCC

/-- Binary Matthews correlation coefficient
$\mathrm{MCC} = (\mathrm{TP}\cdot\mathrm{TN} - \mathrm{FP}\cdot\mathrm{FN}) /
\sqrt{(\mathrm{TP}+\mathrm{FP})(\mathrm{TP}+\mathrm{FN})(\mathrm{TN}+\mathrm{FP})
(\mathrm{TN}+\mathrm{FN})}$. -/
noncomputable def binaryMCC (tp fp tn fn : ℝ) : ℝ :=
  (tp * tn - fp * fn) / Real.sqrt ((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn))
lemma binaryMCC_def (tp fp tn fn : ℝ) :
    binaryMCC tp fp tn fn =
      (tp * tn - fp * fn) / Real.sqrt ((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn)) := rfl
@[simp, grind =] lemma binaryMCC_apply (tp fp tn fn : ℝ) :
    binaryMCC tp fp tn fn =
      (tp * tn - fp * fn) / Real.sqrt ((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn)) := rfl

/-- Exact polynomial decomposition of the squared denominator minus squared numerator of
`binaryMCC` as a sum of manifestly nonnegative products on nonnegative confusion counts. -/
theorem binaryMCC_denom_sub_num_sq (tp fp tn fn : ℝ) :
    (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn) - (tp * tn - fp * fn) ^ 2 =
      (tp * tn + fp * fn) * (tp + tn) * (fp + fn) +
        fp * fn * (tp + tn) ^ 2 + tp * tn * (fp + fn) ^ 2 := by ring

/-- Inverting all binary predictions (`tp ↔ fn`, `fp ↔ tn`) negates `binaryMCC`. -/
theorem binaryMCC_flip_predictions (tp fp tn fn : ℝ) :
    binaryMCC fn tn fp tp = -binaryMCC tp fp tn fn := by
  simp only [binaryMCC_apply]
  have hrad : (fn + tn) * (fn + tp) * (fp + tn) * (fp + tp) =
      (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn) := by ring
  have hnum : fn * fp - tn * tp = -(tp * tn - fp * fn) := by ring
  rw [hrad, hnum, neg_div]

/-- Swapping positive and negative class labels (`tp ↔ tn`, `fp ↔ fn`) preserves `binaryMCC`. -/
theorem binaryMCC_swap_classes (tp fp tn fn : ℝ) :
    binaryMCC tn fn tp fp = binaryMCC tp fp tn fn := by
  simp only [binaryMCC_apply]
  have hrad : (tn + fn) * (tn + fp) * (tp + fn) * (tp + fp) =
      (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn) := by ring
  have hnum : tn * tp - fn * fp = tp * tn - fp * fn := by ring
  rw [hrad, hnum]

/-- Unconditional magnitude bound `|binaryMCC tp fp tn fn| ≤ 1` for nonnegative confusion counts. -/
theorem binaryMCC_abs_le_one {tp fp tn fn : ℝ} (htp : 0 ≤ tp) (hfp : 0 ≤ fp) (htn : 0 ≤ tn)
    (hfn : 0 ≤ fn) : |binaryMCC tp fp tn fn| ≤ 1 := by
  rw [binaryMCC_apply]
  set D := (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn)
  have hD_nn : 0 ≤ D := by positivity
  by_cases hD0 : D = 0
  · simp [hD0]
  · have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr (lt_of_le_of_ne hD_nn (Ne.symm hD0))
    rw [abs_div, abs_of_pos hsqrt_pos, div_le_one hsqrt_pos]
    have hdiff : 0 ≤ D - (tp * tn - fp * fn) ^ 2 := by
      rw [binaryMCC_denom_sub_num_sq]; positivity
    have hsq : |tp * tn - fp * fn| ^ 2 ≤ Real.sqrt D ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hD_nn]; linarith
    exact le_of_sq_le_sq hsq hsqrt_pos.le

/-- Unconditional range bound `binaryMCC tp fp tn fn ∈ Set.Icc (-1) 1` for nonnegative counts. -/
theorem binaryMCC_mem_Icc {tp fp tn fn : ℝ} (htp : 0 ≤ tp) (hfp : 0 ≤ fp) (htn : 0 ≤ tn)
    (hfn : 0 ≤ fn) : binaryMCC tp fp tn fn ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (binaryMCC_abs_le_one htp hfp htn hfn)

/-- On nondegenerate binary marginals, `binaryMCC tp fp tn fn = 1` holds iff `fp = 0 ∧ fn = 0`
(perfect prediction). -/
theorem binaryMCC_eq_one_iff {tp fp tn fn : ℝ} (htp : 0 ≤ tp) (hfp : 0 ≤ fp) (htn : 0 ≤ tn)
    (hfn : 0 ≤ fn) (hD : 0 < (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn)) :
    binaryMCC tp fp tn fn = 1 ↔ fp = 0 ∧ fn = 0 := by
  set D := (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn)
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  rw [binaryMCC_apply, div_eq_one_iff_eq hsqrt_pos.ne']
  constructor
  · intro heq
    have htptn_pos : 0 < tp * tn := by nlinarith [mul_nonneg hfp hfn]
    have hsq : D - (tp * tn - fp * fn) ^ 2 = 0 := by rw [heq, Real.sq_sqrt hD.le, sub_self]
    rw [binaryMCC_denom_sub_num_sq] at hsq
    have ht1 : 0 ≤ (tp * tn + fp * fn) * (tp + tn) * (fp + fn) := by positivity
    have ht2 : 0 ≤ fp * fn * (tp + tn) ^ 2 := by positivity
    have hsum_sq : (fp + fn) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) htptn_pos
    have hsum_zero : fp + fn = 0 := sq_eq_zero_iff.mp (le_antisymm hsum_sq (sq_nonneg _))
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    have hD_eq : D = (tp * tn) ^ 2 := by simp [D]; ring
    rw [hD_eq, Real.sqrt_sq (mul_nonneg htp htn)]; ring

/-- On nondegenerate binary marginals, `binaryMCC tp fp tn fn = -1` holds iff `tp = 0 ∧ tn = 0`
(perfectly wrong classification). -/
theorem binaryMCC_eq_neg_one_iff {tp fp tn fn : ℝ} (htp : 0 ≤ tp) (hfp : 0 ≤ fp) (htn : 0 ≤ tn)
    (hfn : 0 ≤ fn) (hD : 0 < (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn)) :
    binaryMCC tp fp tn fn = -1 ↔ tp = 0 ∧ tn = 0 := by
  have hD' : 0 < (fn + tn) * (fn + tp) * (fp + tn) * (fp + tp) := by convert hD using 1; ring
  have hflip : binaryMCC tp fp tn fn = -1 ↔ binaryMCC fn tn fp tp = 1 := by
    rw [binaryMCC_flip_predictions]; constructor <;> intro h <;> linarith
  rw [hflip, binaryMCC_eq_one_iff hfn htn hfp htp hD', and_comm]

/-- On nondegenerate binary marginals, `binaryMCC tp fp tn fn = 0` holds iff `tp * tn = fp * fn`
(zero correlation between predictions and true labels). -/
theorem binaryMCC_eq_zero_iff {tp fp tn fn : ℝ}
    (hD : 0 < (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn)) :
    binaryMCC tp fp tn fn = 0 ↔ tp * tn = fp * fn := by
  rw [binaryMCC_apply, div_eq_zero_iff, or_iff_left (Real.sqrt_pos.mpr hD).ne', sub_eq_zero]

end BinaryMCC

/-! ### 4. Gorodkin's Multiclass Matthews Correlation Coefficient -/

section MulticlassMCC
variable {ι κ : Type*}

/-- Total sample count $N = \sum_i \sum_j C_{ij}$ of a confusion matrix `C`. -/
def confusionTotal [Fintype κ] (C : Matrix κ κ ℝ) : ℝ := ∑ i, ∑ j, C i j
lemma confusionTotal_def [Fintype κ] (C : Matrix κ κ ℝ) :
    confusionTotal C = ∑ i, ∑ j, C i j := rfl
@[simp, grind =] lemma confusionTotal_apply [Fintype κ] (C : Matrix κ κ ℝ) :
    confusionTotal C = ∑ i, ∑ j, C i j := rfl

/-- Total diagonal (correctly classified) count $c = \sum_k C_{kk}$ of a confusion matrix `C`. -/
def confusionCorrect [Fintype κ] (C : Matrix κ κ ℝ) : ℝ := ∑ k, C k k
lemma confusionCorrect_def [Fintype κ] (C : Matrix κ κ ℝ) :
    confusionCorrect C = ∑ k, C k k := rfl
@[simp, grind =] lemma confusionCorrect_apply [Fintype κ] (C : Matrix κ κ ℝ) :
    confusionCorrect C = ∑ k, C k k := rfl

/-- Row marginal $r_k = \sum_l C_{kl}$ of a confusion matrix `C` at class `k`. -/
def confusionRowSum [Fintype κ] (C : Matrix κ κ ℝ) (k : κ) : ℝ := ∑ l, C k l
lemma confusionRowSum_def [Fintype κ] (C : Matrix κ κ ℝ) (k : κ) :
    confusionRowSum C k = ∑ l, C k l := rfl
@[simp, grind =] lemma confusionRowSum_apply [Fintype κ] (C : Matrix κ κ ℝ) (k : κ) :
    confusionRowSum C k = ∑ l, C k l := rfl

/-- Column marginal $s_k = \sum_l C_{lk}$ of a confusion matrix `C` at class `k`. -/
def confusionColSum [Fintype κ] (C : Matrix κ κ ℝ) (k : κ) : ℝ := ∑ l, C l k
lemma confusionColSum_def [Fintype κ] (C : Matrix κ κ ℝ) (k : κ) :
    confusionColSum C k = ∑ l, C l k := rfl
@[simp, grind =] lemma confusionColSum_apply [Fintype κ] (C : Matrix κ κ ℝ) (k : κ) :
    confusionColSum C k = ∑ l, C l k := rfl

lemma sum_confusionRowSum [Fintype κ] (C : Matrix κ κ ℝ) :
    ∑ k, confusionRowSum C k = confusionTotal C := rfl
lemma sum_confusionColSum [Fintype κ] (C : Matrix κ κ ℝ) :
    ∑ k, confusionColSum C k = confusionTotal C := by
  simp only [confusionColSum_apply, confusionTotal_apply]; exact Finset.sum_comm

/-- Gorodkin's multiclass Matthews correlation coefficient for a confusion matrix `C`. -/
noncomputable def multiclassMCC [Fintype κ] [DecidableEq κ] (C : Matrix κ κ ℝ) : ℝ :=
  (∑ k, ∑ l, ∑ m, (C k k * C l m - C k l * C m k)) /
    (Real.sqrt (∑ k, (∑ l, C k l) * (∑ k' ∈ Finset.univ.erase k, ∑ l', C k' l')) *
      Real.sqrt (∑ k, (∑ l, C l k) * (∑ k' ∈ Finset.univ.erase k, ∑ l', C l' k')))
lemma multiclassMCC_def [Fintype κ] [DecidableEq κ] (C : Matrix κ κ ℝ) :
    multiclassMCC C =
      (∑ k, ∑ l, ∑ m, (C k k * C l m - C k l * C m k)) /
        (Real.sqrt (∑ k, (∑ l, C k l) * (∑ k' ∈ Finset.univ.erase k, ∑ l', C k' l')) *
          Real.sqrt (∑ k, (∑ l, C l k) * (∑ k' ∈ Finset.univ.erase k, ∑ l', C l' k'))) := rfl
@[simp, grind =] lemma multiclassMCC_apply [Fintype κ] [DecidableEq κ] (C : Matrix κ κ ℝ) :
    multiclassMCC C =
      (∑ k, ∑ l, ∑ m, (C k k * C l m - C k l * C m k)) /
        (Real.sqrt (∑ k, (∑ l, C k l) * (∑ k' ∈ Finset.univ.erase k, ∑ l', C k' l')) *
          Real.sqrt (∑ k, (∑ l, C l k) * (∑ k' ∈ Finset.univ.erase k, ∑ l', C l' k'))) := rfl

/-- Algebraic simplification of Gorodkin's triple-sum numerator to $c \cdot N - \sum_k r_k s_k$. -/
theorem multiclassMCC_num_eq [Fintype κ] (C : Matrix κ κ ℝ) :
    (∑ k, ∑ l, ∑ m, (C k k * C l m - C k l * C m k)) =
      confusionCorrect C * confusionTotal C -
        ∑ k, confusionRowSum C k * confusionColSum C k := by
  have h1 : ∀ k, (∑ l, ∑ m, (C k k * C l m - C k l * C m k)) =
      C k k * confusionTotal C - confusionRowSum C k * confusionColSum C k := fun k ↦ by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      confusionTotal_apply, confusionRowSum_apply, confusionColSum_apply]
  rw [Finset.sum_congr rfl fun k _ ↦ h1 k, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← confusionCorrect_apply]

/-- Algebraic simplification of the row-marginal variance factor in Gorodkin's denominator. -/
theorem multiclassMCC_row_radicand_eq [Fintype κ] [DecidableEq κ] (C : Matrix κ κ ℝ) :
    (∑ k, (∑ l, C k l) * (∑ k' ∈ Finset.univ.erase k, ∑ l', C k' l')) =
      confusionTotal C ^ 2 - ∑ k, confusionRowSum C k ^ 2 := by
  have herase : ∀ k : κ, (∑ k' ∈ Finset.univ.erase k, ∑ l', C k' l') =
      confusionTotal C - confusionRowSum C k := fun k ↦ by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k)]; rfl
  rw [Finset.sum_congr rfl fun k _ ↦ by rw [herase k, ← confusionRowSum_apply, mul_sub, ← sq],
    Finset.sum_sub_distrib, ← Finset.sum_mul, sum_confusionRowSum, ← sq]

/-- Algebraic simplification of the column-marginal variance factor in Gorodkin's denominator. -/
theorem multiclassMCC_col_radicand_eq [Fintype κ] [DecidableEq κ] (C : Matrix κ κ ℝ) :
    (∑ k, (∑ l, C l k) * (∑ k' ∈ Finset.univ.erase k, ∑ l', C l' k')) =
      confusionTotal C ^ 2 - ∑ k, confusionColSum C k ^ 2 := by
  have herase : ∀ k : κ, (∑ k' ∈ Finset.univ.erase k, ∑ l', C l' k') =
      confusionTotal C - confusionColSum C k := fun k ↦ by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), Finset.sum_comm]; rfl
  rw [Finset.sum_congr rfl fun k _ ↦ by rw [herase k, ← confusionColSum_apply, mul_sub, ← sq],
    Finset.sum_sub_distrib, ← Finset.sum_mul, sum_confusionColSum, ← sq]

/-- Simplified trace-marginal representation of Gorodkin's `multiclassMCC`:
$\mathrm{MCC}(C) = (c N - \sum_k r_k s_k) /
(\sqrt{N^2 - \sum_k r_k^2}\sqrt{N^2 - \sum_k s_k^2})$. -/
theorem multiclassMCC_eq_trace_marginal [Fintype κ] [DecidableEq κ] (C : Matrix κ κ ℝ) :
    multiclassMCC C =
      (confusionCorrect C * confusionTotal C -
          ∑ k, confusionRowSum C k * confusionColSum C k) /
        (Real.sqrt (confusionTotal C ^ 2 - ∑ k, confusionRowSum C k ^ 2) *
          Real.sqrt (confusionTotal C ^ 2 - ∑ k, confusionColSum C k ^ 2)) := by
  rw [multiclassMCC_apply, multiclassMCC_num_eq, multiclassMCC_row_radicand_eq,
    multiclassMCC_col_radicand_eq]

/-- Transpose symmetry: swapping true and predicted axes preserves `multiclassMCC`. -/
theorem multiclassMCC_transpose [Fintype κ] [DecidableEq κ] (C : Matrix κ κ ℝ) :
    multiclassMCC Cᵀ = multiclassMCC C := by
  have htot : confusionTotal Cᵀ = confusionTotal C := by
    simp only [confusionTotal_apply, Matrix.transpose_apply]; exact Finset.sum_comm
  rw [multiclassMCC_eq_trace_marginal, multiclassMCC_eq_trace_marginal, htot]
  have hsum : (∑ k, confusionColSum C k * confusionRowSum C k) =
      ∑ k, confusionRowSum C k * confusionColSum C k :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  change (confusionCorrect C * confusionTotal C - ∑ k, confusionColSum C k * confusionRowSum C k) /
      (Real.sqrt (confusionTotal C ^ 2 - ∑ k, confusionColSum C k ^ 2) *
        Real.sqrt (confusionTotal C ^ 2 - ∑ k, confusionRowSum C k ^ 2)) = _
  rw [hsum, mul_comm (Real.sqrt _) (Real.sqrt _)]

/-- Exact `K = 2` reduction: for the binary confusion matrix `C` with `C 0 0 = tp`, `C 0 1 = fn`,
`C 1 0 = fp`, and `C 1 1 = tn` on nonnegative counts, `multiclassMCC C = binaryMCC tp fp tn fn`. -/
theorem multiclassMCC_fin_two_eq_binaryMCC {tp fp tn fn : ℝ} (htp : 0 ≤ tp) (hfp : 0 ≤ fp)
    (htn : 0 ≤ tn) (hfn : 0 ≤ fn) :
    multiclassMCC
        (Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then tp else fn) else (if j = 0 then fp else tn)) =
      binaryMCC tp fp tn fn := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then tp else fn) else (if j = 0 then fp else tn)
  change multiclassMCC C = binaryMCC tp fp tn fn
  rw [multiclassMCC_eq_trace_marginal, binaryMCC_apply]
  have htot : confusionTotal C = tp + fn + fp + tn := by
    simp only [confusionTotal_apply, Fin.sum_univ_two, C, Matrix.of_apply]; norm_num; ring
  have hcor : confusionCorrect C = tp + tn := by
    simp only [confusionCorrect_apply, Fin.sum_univ_two, C, Matrix.of_apply]; norm_num
  have hr0 : confusionRowSum C 0 = tp + fn := by
    simp only [confusionRowSum_apply, Fin.sum_univ_two, C, Matrix.of_apply]; norm_num
  have hr1 : confusionRowSum C 1 = fp + tn := by
    simp only [confusionRowSum_apply, Fin.sum_univ_two, C, Matrix.of_apply]; norm_num
  have hc0 : confusionColSum C 0 = tp + fp := by
    simp only [confusionColSum_apply, Fin.sum_univ_two, C, Matrix.of_apply]; norm_num
  have hc1 : confusionColSum C 1 = fn + tn := by
    simp only [confusionColSum_apply, Fin.sum_univ_two, C, Matrix.of_apply]; norm_num
  have hnum : confusionCorrect C * confusionTotal C -
      ∑ k : Fin 2, confusionRowSum C k * confusionColSum C k = 2 * (tp * tn - fp * fn) := by
    rw [Fin.sum_univ_two, hcor, htot, hr0, hr1, hc0, hc1]; ring
  have hrv : confusionTotal C ^ 2 - ∑ k : Fin 2, confusionRowSum C k ^ 2 =
      2 * (tp + fn) * (fp + tn) := by rw [Fin.sum_univ_two, htot, hr0, hr1]; ring
  have hcv : confusionTotal C ^ 2 - ∑ k : Fin 2, confusionColSum C k ^ 2 =
      2 * (tp + fp) * (fn + tn) := by rw [Fin.sum_univ_two, htot, hc0, hc1]; ring
  have hprod : (2 * (tp + fn) * (fp + tn)) * (2 * (tp + fp) * (fn + tn)) =
      2 ^ 2 * ((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn)) := by ring
  rw [hnum, hrv, hcv, ← Real.sqrt_mul (by positivity), hprod,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ 2),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma sum_prod_three {α : Type*} [Fintype α] (φ : α × α × α → ℝ) :
    (∑ x : α × α × α, φ x) = ∑ k : α, ∑ i : α, ∑ j : α, φ (k, i, j) := by
  rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

private lemma centered_inner_sum [Fintype κ] [DecidableEq κ] (C : Matrix κ κ ℝ)
    (hC : ∀ i j, 0 ≤ C i j) {N : ℝ} (hN : N = confusionTotal C) (hN_pos : 0 < N) :
    (∑ x : κ × κ × κ,
        (Real.sqrt (C x.2.1 x.2.2) * ((if x.2.1 = x.1 then (1 : ℝ) else 0) -
          confusionRowSum C x.1 / N)) *
        (Real.sqrt (C x.2.1 x.2.2) * ((if x.2.2 = x.1 then (1 : ℝ) else 0) -
          confusionColSum C x.1 / N))) =
      (confusionCorrect C * N - ∑ k, confusionRowSum C k * confusionColSum C k) / N := by
  have hN_ne : N ≠ 0 := hN_pos.ne'
  rw [sum_prod_three]
  have hstep : ∀ k : κ,
      (∑ i, ∑ j,
        (Real.sqrt (C i j) * ((if i = k then (1 : ℝ) else 0) - confusionRowSum C k / N)) *
        (Real.sqrt (C i j) * ((if j = k then (1 : ℝ) else 0) - confusionColSum C k / N))) =
      C k k - confusionRowSum C k * confusionColSum C k / N := fun k ↦ by
    have hmul : ∀ i j : κ,
        (Real.sqrt (C i j) * ((if i = k then (1 : ℝ) else 0) - confusionRowSum C k / N)) *
        (Real.sqrt (C i j) * ((if j = k then (1 : ℝ) else 0) - confusionColSum C k / N)) =
        C i j * (if i = k then 1 else 0) * (if j = k then 1 else 0) -
        (confusionColSum C k / N) * (C i j * (if i = k then 1 else 0)) -
        (confusionRowSum C k / N) * (C i j * (if j = k then 1 else 0)) +
        (confusionRowSum C k * confusionColSum C k / N ^ 2) * C i j := fun i j ↦ by
      have hsq := Real.mul_self_sqrt (hC i j)
      have hprod : (Real.sqrt (C i j) * ((if i = k then (1 : ℝ) else 0) -
            confusionRowSum C k / N)) *
          (Real.sqrt (C i j) * ((if j = k then (1 : ℝ) else 0) - confusionColSum C k / N)) =
          (Real.sqrt (C i j) * Real.sqrt (C i j)) *
            (((if i = k then (1 : ℝ) else 0) - confusionRowSum C k / N) *
              ((if j = k then (1 : ℝ) else 0) - confusionColSum C k / N)) := by ring
      rw [hprod, hsq]; field_simp [hN_ne]; ring
    simp only [hmul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hs1 : (∑ i, ∑ j, C i j * (if i = k then 1 else 0) * (if j = k then 1 else 0)) =
        C k k := by simp [mul_ite]
    have hs2 : (∑ i, ∑ j, C i j * (if i = k then (1 : ℝ) else 0)) = confusionRowSum C k := by
      simp [mul_ite, confusionRowSum_apply]
    have hs3 : (∑ i, ∑ j, C i j * (if j = k then (1 : ℝ) else 0)) = confusionColSum C k := by
      simp [mul_ite, confusionColSum_apply]
    rw [hs1, hs2, hs3, ← confusionTotal_apply, ← hN]; field_simp [hN_ne]; ring
  simp only [hstep, Finset.sum_sub_distrib, ← Finset.sum_div, ← confusionCorrect_apply]
  field_simp [hN_ne]

private lemma centered_row_norm_sq [Fintype κ] [DecidableEq κ] (C : Matrix κ κ ℝ)
    (hC : ∀ i j, 0 ≤ C i j) {N : ℝ} (hN : N = confusionTotal C) (hN_pos : 0 < N) :
    (∑ x : κ × κ × κ,
        (Real.sqrt (C x.2.1 x.2.2) * ((if x.2.1 = x.1 then (1 : ℝ) else 0) -
          confusionRowSum C x.1 / N)) ^ 2) =
      (N ^ 2 - ∑ k, confusionRowSum C k ^ 2) / N := by
  have hN_ne : N ≠ 0 := hN_pos.ne'
  rw [sum_prod_three]
  have hstep : ∀ k : κ,
      (∑ i, ∑ j, (Real.sqrt (C i j) * ((if i = k then (1 : ℝ) else 0) -
        confusionRowSum C k / N)) ^ 2) =
      confusionRowSum C k - confusionRowSum C k ^ 2 / N := fun k ↦ by
    have hij : ∀ i : κ,
        (∑ j, (Real.sqrt (C i j) * ((if i = k then (1 : ℝ) else 0) -
          confusionRowSum C k / N)) ^ 2) =
        confusionRowSum C i * ((if i = k then (1 : ℝ) else 0) - confusionRowSum C k / N) ^ 2 :=
      fun i ↦ by
        rw [Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hC i j)],
          ← Finset.sum_mul, ← confusionRowSum_apply]
    have hexp : ∀ i : κ,
        confusionRowSum C i * ((if i = k then (1 : ℝ) else 0) - confusionRowSum C k / N) ^ 2 =
        confusionRowSum C i * (if i = k then 1 else 0) -
        (2 * confusionRowSum C k / N) * (confusionRowSum C i * (if i = k then 1 else 0)) +
        (confusionRowSum C k ^ 2 / N ^ 2) * confusionRowSum C i := fun i ↦ by
      have hidem : (if i = k then (1 : ℝ) else 0) ^ 2 = (if i = k then 1 else 0) := by
        split_ifs <;> norm_num
      have hring : confusionRowSum C i *
          ((if i = k then (1 : ℝ) else 0) - confusionRowSum C k / N) ^ 2 =
          confusionRowSum C i * ((if i = k then (1 : ℝ) else 0) ^ 2 -
            2 * (if i = k then 1 else 0) * (confusionRowSum C k / N) +
            (confusionRowSum C k / N) ^ 2) := by ring
      rw [hring, hidem]; field_simp [hN_ne]
    simp only [hij, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsingle : (∑ i, confusionRowSum C i * (if i = k then (1 : ℝ) else 0)) =
        confusionRowSum C k := by simp [mul_ite]
    rw [hsingle, sum_confusionRowSum, ← hN]; field_simp [hN_ne]; ring
  simp only [hstep, Finset.sum_sub_distrib, ← Finset.sum_div, sum_confusionRowSum, ← hN]
  field_simp [hN_ne]

private lemma centered_col_norm_sq [Fintype κ] [DecidableEq κ] (C : Matrix κ κ ℝ)
    (hC : ∀ i j, 0 ≤ C i j) {N : ℝ} (hN : N = confusionTotal C) (hN_pos : 0 < N) :
    (∑ x : κ × κ × κ,
        (Real.sqrt (C x.2.1 x.2.2) * ((if x.2.2 = x.1 then (1 : ℝ) else 0) -
          confusionColSum C x.1 / N)) ^ 2) =
      (N ^ 2 - ∑ k, confusionColSum C k ^ 2) / N := by
  have hNT : N = confusionTotal Cᵀ := by
    rw [hN, confusionTotal_apply, confusionTotal_apply]; exact Finset.sum_comm
  have hrowT := centered_row_norm_sq Cᵀ (fun i j ↦ hC j i) hNT hN_pos
  have hswap : (∑ x : κ × κ × κ,
      (Real.sqrt (C x.2.1 x.2.2) * ((if x.2.2 = x.1 then (1 : ℝ) else 0) -
        confusionColSum C x.1 / N)) ^ 2) =
      ∑ x : κ × κ × κ,
      (Real.sqrt (Cᵀ x.2.1 x.2.2) * ((if x.2.1 = x.1 then (1 : ℝ) else 0) -
        confusionRowSum Cᵀ x.1 / N)) ^ 2 := by
    rw [sum_prod_three, sum_prod_three]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap, hrowT]; rfl

/-- Cauchy--Schwarz covariance-variance inequality for any entrywise nonnegative confusion matrix:
$(c N - \sum_k r_k s_k)^2 \le (N^2 - \sum_k r_k^2)(N^2 - \sum_k s_k^2)$. -/
theorem multiclassMCC_num_sq_le_denom_sq [Fintype κ] (C : Matrix κ κ ℝ)
    (hC : ∀ i j, 0 ≤ C i j) :
    (confusionCorrect C * confusionTotal C -
        ∑ k, confusionRowSum C k * confusionColSum C k) ^ 2 ≤
      (confusionTotal C ^ 2 - ∑ k, confusionRowSum C k ^ 2) *
        (confusionTotal C ^ 2 - ∑ k, confusionColSum C k ^ 2) := by
  classical
  set N := confusionTotal C with hN_def
  have hN_nn : 0 ≤ N := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC i j
  by_cases hN0 : N = 0
  · have hC0 : ∀ i j, C i j = 0 := fun i j ↦ by
      have hi0 : (∑ l, C i l) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ hC a b).mp hN0 i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hC i b).mp hi0 j (Finset.mem_univ j)
    simp [N, confusionTotal_apply, confusionCorrect_apply, confusionRowSum_apply,
      confusionColSum_apply, hC0]
  · have hN_pos : 0 < N := lt_of_le_of_ne hN_nn (Ne.symm hN0)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x : κ × κ × κ ↦ Real.sqrt (C x.2.1 x.2.2) *
        ((if x.2.1 = x.1 then (1 : ℝ) else 0) - confusionRowSum C x.1 / N))
      (fun x : κ × κ × κ ↦ Real.sqrt (C x.2.1 x.2.2) *
        ((if x.2.2 = x.1 then (1 : ℝ) else 0) - confusionColSum C x.1 / N))
    rw [centered_inner_sum C hC hN_def hN_pos, centered_row_norm_sq C hC hN_def hN_pos,
      centered_col_norm_sq C hC hN_def hN_pos, div_pow, div_mul_div_comm, ← sq N] at hcs
    exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hN_pos)).mp hcs

/-- Universal Cauchy--Schwarz magnitude bound `|multiclassMCC C| ≤ 1` for every entrywise
nonnegative confusion matrix `C` over any finite label type `κ`. -/
theorem multiclassMCC_abs_le_one [Fintype κ] [DecidableEq κ] (C : Matrix κ κ ℝ)
    (hC : ∀ i j, 0 ≤ C i j) : |multiclassMCC C| ≤ 1 := by
  rw [multiclassMCC_eq_trace_marginal]
  have hrow_nn : 0 ≤ confusionTotal C ^ 2 - ∑ k, confusionRowSum C k ^ 2 := by
    rw [← multiclassMCC_row_radicand_eq]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (Finset.sum_nonneg fun l _ ↦ hC k l)
      (Finset.sum_nonneg fun k' _ ↦ Finset.sum_nonneg fun l' _ ↦ hC k' l')
  have hcol_nn : 0 ≤ confusionTotal C ^ 2 - ∑ k, confusionColSum C k ^ 2 := by
    rw [← multiclassMCC_col_radicand_eq]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (Finset.sum_nonneg fun l _ ↦ hC l k)
      (Finset.sum_nonneg fun k' _ ↦ Finset.sum_nonneg fun l' _ ↦ hC l' k')
  set D := Real.sqrt (confusionTotal C ^ 2 - ∑ k, confusionRowSum C k ^ 2) *
    Real.sqrt (confusionTotal C ^ 2 - ∑ k, confusionColSum C k ^ 2)
  have hD_nn : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  by_cases hD0 : D = 0
  · simp [hD0]
  · have hD_pos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
    rw [abs_div, abs_of_pos hD_pos, div_le_one hD_pos]
    have hsq : |confusionCorrect C * confusionTotal C -
        ∑ k, confusionRowSum C k * confusionColSum C k| ^ 2 ≤ D ^ 2 := by
      rw [sq_abs]
      refine (multiclassMCC_num_sq_le_denom_sq C hC).trans_eq ?_
      dsimp only [D]; rw [mul_pow, Real.sq_sqrt hrow_nn, Real.sq_sqrt hcol_nn]
    exact le_of_sq_le_sq hsq hD_pos.le

/-- Universal range bound `multiclassMCC C ∈ Set.Icc (-1) 1` for any entrywise nonnegative
confusion matrix `C`. -/
theorem multiclassMCC_mem_Icc [Fintype κ] [DecidableEq κ] (C : Matrix κ κ ℝ)
    (hC : ∀ i j, 0 ≤ C i j) : multiclassMCC C ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (multiclassMCC_abs_le_one C hC)

/-- Diagonal perfect-prediction theorem: any nonnegative diagonal confusion matrix with positive
support on at least two distinct classes achieves `multiclassMCC C = 1`. -/
theorem multiclassMCC_eq_one_of_diag [Fintype κ] [DecidableEq κ] (C : Matrix κ κ ℝ)
    (hC : ∀ i j, 0 ≤ C i j) (hdiag : ∀ i j, i ≠ j → C i j = 0)
    (hpos : ∃ i j, i ≠ j ∧ 0 < C i i ∧ 0 < C j j) :
    multiclassMCC C = 1 := by
  have hrow : ∀ k, confusionRowSum C k = C k k := fun k ↦ by
    rw [confusionRowSum_apply, Finset.sum_eq_single k (fun l _ hlk ↦ hdiag k l hlk.symm)
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  have hcol : ∀ k, confusionColSum C k = C k k := fun k ↦ by
    rw [confusionColSum_apply, Finset.sum_eq_single k (fun l _ hlk ↦ hdiag l k hlk)
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  have htot : confusionTotal C = confusionCorrect C := by
    rw [← sum_confusionRowSum, confusionCorrect_apply]; exact Finset.sum_congr rfl fun k _ ↦ hrow k
  obtain ⟨i₀, j₀, hij, hi₀, hj₀⟩ := hpos
  have hvar_pos : 0 < confusionTotal C ^ 2 - ∑ k, confusionRowSum C k ^ 2 := by
    rw [← multiclassMCC_row_radicand_eq]
    have hl : 0 < ∑ l, C i₀ l := by rw [← confusionRowSum_apply, hrow i₀]; exact hi₀
    have hj_mem : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩
    have hj_le : (∑ l', C j₀ l') ≤ ∑ k' ∈ Finset.univ.erase i₀, ∑ l', C k' l' :=
      Finset.single_le_sum (fun k' _ ↦ Finset.sum_nonneg fun l' _ ↦ hC k' l') hj_mem
    have hj_sum : (∑ l', C j₀ l') = C j₀ j₀ := hrow j₀
    exact lt_of_lt_of_le (mul_pos hl (by linarith))
      (Finset.single_le_sum (fun k _ ↦ mul_nonneg (Finset.sum_nonneg fun l _ ↦ hC k l)
        (Finset.sum_nonneg fun k' _ ↦ Finset.sum_nonneg fun l' _ ↦ hC k' l'))
        (Finset.mem_univ i₀))
  rw [multiclassMCC_eq_trace_marginal]
  have hcol_eq_row : (∑ k, confusionColSum C k ^ 2) = ∑ k, confusionRowSum C k ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hcol k, hrow k]
  have hprod_eq : (∑ k, confusionRowSum C k * confusionColSum C k) =
      ∑ k, confusionRowSum C k ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hcol k, hrow k, sq]
  rw [hcol_eq_row, hprod_eq, ← htot, ← sq (confusionTotal C), Real.mul_self_sqrt hvar_pos.le]
  exact div_self hvar_pos.ne'

/-- Empirical multiclass confusion matrix of true labels `y` and predictions `yHat` over `S`. -/
def confusionMatrixOf [DecidableEq κ] (S : Finset ι) (y yHat : ι → κ) : Matrix κ κ ℝ :=
  Matrix.of fun k l ↦ ((S.filter fun i ↦ y i = k ∧ yHat i = l).card : ℝ)
lemma confusionMatrixOf_def [DecidableEq κ] (S : Finset ι) (y yHat : ι → κ) :
    confusionMatrixOf S y yHat =
      Matrix.of fun k l ↦ ((S.filter fun i ↦ y i = k ∧ yHat i = l).card : ℝ) := rfl
@[simp, grind =] lemma confusionMatrixOf_apply [DecidableEq κ] (S : Finset ι) (y yHat : ι → κ)
    (k l : κ) :
    confusionMatrixOf S y yHat k l = ((S.filter fun i ↦ y i = k ∧ yHat i = l).card : ℝ) := rfl

lemma confusionMatrixOf_entry_nonneg [DecidableEq κ] (S : Finset ι) (y yHat : ι → κ) (k l : κ) :
    0 ≤ confusionMatrixOf S y yHat k l := by rw [confusionMatrixOf_apply]; positivity

/-- Row sums of `confusionMatrixOf S y yHat` count occurrences of each true class in `S`. -/
theorem confusionRowSum_confusionMatrixOf [Fintype κ] [DecidableEq κ] (S : Finset ι)
    (y yHat : ι → κ) (k : κ) :
    confusionRowSum (confusionMatrixOf S y yHat) k = ((S.filter fun i ↦ y i = k).card : ℝ) := by
  classical
  simp only [confusionRowSum_apply, confusionMatrixOf_apply, ← Nat.cast_sum]; congr 1
  have hpart := ProbabilityTheory.isClusterPartition_voronoiCluster
    (S := S.filter fun i ↦ y i = k) (C := Finset.univ) (assign := yHat)
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← hpart.card_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [ProbabilityTheory.voronoiCluster_apply, Finset.filter_filter]

/-- Total sum of `confusionMatrixOf S y yHat` equals `S.card`. -/
theorem confusionTotal_confusionMatrixOf [Fintype κ] [DecidableEq κ] (S : Finset ι)
    (y yHat : ι → κ) :
    confusionTotal (confusionMatrixOf S y yHat) = (S.card : ℝ) := by
  classical
  rw [← sum_confusionRowSum]; simp only [confusionRowSum_confusionMatrixOf, ← Nat.cast_sum]; congr 1
  have hpart := ProbabilityTheory.isClusterPartition_voronoiCluster
    (S := S) (C := Finset.univ) (assign := y) (fun _ _ ↦ Finset.mem_univ _)
  simpa only [ProbabilityTheory.voronoiCluster_apply] using hpart.card_sum

/-- Trace of `confusionMatrixOf S y yHat` equals `(correctCount S y yHat : ℝ)`. -/
theorem confusionCorrect_confusionMatrixOf [Fintype κ] [DecidableEq κ] (S : Finset ι)
    (y yHat : ι → κ) :
    confusionCorrect (confusionMatrixOf S y yHat) = (correctCount S y yHat : ℝ) := by
  classical
  simp only [confusionCorrect_apply, confusionMatrixOf_apply, correctCount_apply, ← Nat.cast_sum]
  congr 1
  have hpart := ProbabilityTheory.isClusterPartition_voronoiCluster
    (S := S.filter fun i ↦ yHat i = y i) (C := Finset.univ) (assign := y)
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← hpart.card_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ProbabilityTheory.voronoiCluster_apply, Finset.filter_filter]
  congr 1; ext i; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hiS, hyk, hyhatk⟩ ↦ ⟨hiS, hyhatk.trans hyk.symm, hyk⟩,
    fun ⟨hiS, hyhaty, hyk⟩ ↦ ⟨hiS, hyk, hyhaty.trans hyk⟩⟩

/-- Gorodkin's `multiclassMCC` on any empirical confusion matrix lies in `[-1, 1]`. -/
theorem multiclassMCC_confusionMatrixOf_mem_Icc [Fintype κ] [DecidableEq κ] (S : Finset ι)
    (y yHat : ι → κ) :
    multiclassMCC (confusionMatrixOf S y yHat) ∈ Set.Icc (-1 : ℝ) 1 :=
  multiclassMCC_mem_Icc _ (confusionMatrixOf_entry_nonneg S y yHat)

/-- Perfect empirical multiclass predictions (`yHat = y`) attain `multiclassMCC = 1` whenever `S`
contains at least two elements with distinct labels. -/
theorem multiclassMCC_confusionMatrixOf_self [Fintype κ] [DecidableEq κ] {S : Finset ι}
    {y : ι → κ} (hdistinct : ∃ i ∈ S, ∃ j ∈ S, y i ≠ y j) :
    multiclassMCC (confusionMatrixOf S y y) = 1 := by
  obtain ⟨i, hiS, j, hjS, hij⟩ := hdistinct
  refine multiclassMCC_eq_one_of_diag (confusionMatrixOf S y y)
    (confusionMatrixOf_entry_nonneg S y y) ?_ ⟨y i, y j, hij, ?_, ?_⟩
  · intro k l hkl
    rw [confusionMatrixOf_apply, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun _ _ ⟨hxk, hxl⟩ ↦ hkl (hxk.symm.trans hxl)
  · rw [confusionMatrixOf_apply, Nat.cast_pos, Finset.card_pos]
    exact ⟨i, Finset.mem_filter.mpr ⟨hiS, rfl, rfl⟩⟩
  · rw [confusionMatrixOf_apply, Nat.cast_pos, Finset.card_pos]
    exact ⟨j, Finset.mem_filter.mpr ⟨hjS, rfl, rfl⟩⟩

end MulticlassMCC

/-! ### 5. Empirical Proxy-Proximity and Disagreement Table Verification -/

section EmpiricalTables

/-- The 25 primes $p \in [2, 97]$ indexing the empirical evaluation tables. -/
def primesBelow100 : Fin 25 → ℕ :=
  ![2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

/-- Reported overall MCC values of the twist-hash model across the 25 primes $p \in [2, 97]$. -/
def twistHashReportedMCC : Fin 25 → ℚ :=
  ![6744 / 10000, 6483 / 10000, 7414 / 10000, 7650 / 10000, 7819 / 10000,
    7889 / 10000, 7875 / 10000, 7862 / 10000, 7889 / 10000, 7901 / 10000,
    7875 / 10000, 7891 / 10000, 7881 / 10000, 7872 / 10000, 7885 / 10000,
    7928 / 10000, 7897 / 10000, 7908 / 10000, 7872 / 10000, 7897 / 10000,
    7921 / 10000, 7924 / 10000, 7888 / 10000, 7891 / 10000, 7905 / 10000]

/-- Reported overall MCC values of the $k = 8$ proxy model across the 25 primes $p \in [2, 97]$. -/
def proxyK8ReportedMCC : Fin 25 → ℚ :=
  ![6762 / 10000, 6458 / 10000, 7426 / 10000, 7646 / 10000, 7811 / 10000,
    7884 / 10000, 7864 / 10000, 7853 / 10000, 7882 / 10000, 7862 / 10000,
    7895 / 10000, 7880 / 10000, 7856 / 10000, 7891 / 10000, 7877 / 10000,
    7872 / 10000, 7859 / 10000, 7900 / 10000, 7883 / 10000, 7876 / 10000,
    7884 / 10000, 7885 / 10000, 7863 / 10000, 7869 / 10000, 7896 / 10000]

/-- Reported per-prime MAE between the $k$-prime proxy model and the twist-hash model for
$k = 7, \dots, 16$ (indexed by `i : Fin 10` corresponding to $k = 7 + i$). -/
def proxyReportedMAE : Fin 10 → ℚ :=
  ![20 / 10000, 19 / 10000, 22 / 10000, 23 / 10000, 25 / 10000,
    32 / 10000, 32 / 10000, 41 / 10000, 47 / 10000, 71 / 10000]

/-- Reported overall correct counts (out of $10{,}000$) of the twist-hash model for $p \le 97$. -/
def twistHashReportedCorrect : Fin 25 → ℕ :=
  ![7466, 7079, 7754, 7911, 8035, 8073, 8050, 8021, 8049, 8044, 8007, 8017, 8009, 7992, 8003,
    8038, 8006, 8006, 7974, 7999, 8011, 8013, 7983, 7983, 7987]

/-- Reported overall correct counts (out of $10{,}000$) of the $k = 8$ proxy model for $p \le 97$.
-/
def proxyK8ReportedCorrect : Fin 25 → ℕ :=
  ![7481, 7058, 7765, 7909, 8027, 8069, 8040, 8014, 8043, 8008, 8026, 8007, 7986, 8009, 7995,
    7985, 7970, 7999, 7985, 7979, 7976, 7975, 7960, 7962, 7978]

/-- Four-cell contingency rows `(bothCorrect, twistOnly, proxyOnly, bothWrong, disagreeBp)` between
the twist-hash model and the $k = 8$ proxy model across the 25 primes $p \in [2, 97]$. -/
def k8ContingencyRow : Fin 25 → ℕ × ℕ × ℕ × ℕ × ℕ :=
  ![(6944, 522, 537, 1997, 1059), (6584, 495, 474, 2447, 969), (7460, 294, 305, 1941, 599),
    (7670, 241, 239, 1850, 480), (7836, 199, 191, 1774, 390), (7875, 198, 194, 1733, 392),
    (7843, 207, 197, 1753, 404), (7860, 161, 154, 1825, 315), (7886, 163, 157, 1794, 320),
    (7887, 157, 121, 1835, 278), (7880, 127, 146, 1847, 273), (7885, 132, 122, 1861, 254),
    (7869, 140, 117, 1874, 257), (7878, 114, 131, 1877, 245), (7867, 136, 128, 1869, 264),
    (7891, 147, 94, 1868, 241), (7875, 131, 95, 1899, 226), (7902, 104, 97, 1897, 201),
    (7864, 110, 121, 1905, 231), (7885, 114, 94, 1907, 208), (7889, 122, 87, 1902, 209),
    (7882, 131, 93, 1894, 224), (7859, 124, 101, 1916, 225), (7878, 105, 84, 1933, 189),
    (7881, 106, 97, 1916, 203)]

/-- Four-cell contingency rows `(bothCorrect, twistOnly, proxyOnly, bothWrong, disagreeBp)` between
the twist-hash model and the $k = 7$ proxy model across the 25 primes $p \in [2, 97]$. -/
def k7ContingencyRow : Fin 25 → ℕ × ℕ × ℕ × ℕ × ℕ :=
  ![(6949, 517, 525, 2009, 1042), (6613, 466, 487, 2434, 953), (7447, 307, 289, 1957, 596),
    (7682, 229, 242, 1847, 471), (7837, 198, 195, 1770, 393), (7877, 196, 178, 1749, 374),
    (7834, 216, 178, 1772, 394), (7864, 157, 165, 1814, 322), (7883, 166, 191, 1760, 357),
    (7884, 160, 143, 1813, 303), (7870, 137, 152, 1841, 289), (7883, 134, 130, 1853, 264),
    (7863, 146, 163, 1828, 309), (7872, 120, 127, 1881, 247), (7863, 140, 142, 1855, 282),
    (7894, 144, 98, 1864, 242), (7877, 129, 125, 1869, 254), (7897, 109, 97, 1897, 206),
    (7863, 111, 114, 1912, 225), (7876, 123, 101, 1900, 224), (7887, 124, 94, 1895, 218),
    (7880, 133, 83, 1904, 216), (7848, 135, 97, 1920, 232), (7869, 114, 82, 1935, 196),
    (7868, 119, 105, 1908, 224)]

/-- Exact verification of the $k = 8$ vs. twist-hash 25-prime MCC discrepancy statistics: mean
difference $-327 / 250000$ (within $5 / 100000$ of $-0.0013$), max absolute difference $56 / 10000$
(attained at $p = 53$), and exact rational MAE $487 / 250000 \in (185 / 100000, 195 / 100000)$. -/
theorem proxyK8_reported_mcc_proximity :
    (1 / 25 : ℚ) * (∑ i : Fin 25, (proxyK8ReportedMCC i - twistHashReportedMCC i)) =
        -327 / 250000 ∧
      |(1 / 25 : ℚ) * (∑ i : Fin 25, (proxyK8ReportedMCC i - twistHashReportedMCC i)) -
          (-13 / 10000)| < 5 / 100000 ∧
      (∀ i : Fin 25, |proxyK8ReportedMCC i - twistHashReportedMCC i| ≤ 56 / 10000) ∧
      (∃ i : Fin 25, primesBelow100 i = 53 ∧
        |proxyK8ReportedMCC i - twistHashReportedMCC i| = 56 / 10000) ∧
      (1 / 25 : ℚ) * (∑ i : Fin 25, |proxyK8ReportedMCC i - twistHashReportedMCC i|) =
        487 / 250000 ∧
      185 / 100000 <
        (1 / 25 : ℚ) * (∑ i : Fin 25, |proxyK8ReportedMCC i - twistHashReportedMCC i|) ∧
      (1 / 25 : ℚ) * (∑ i : Fin 25, |proxyK8ReportedMCC i - twistHashReportedMCC i|) <
        195 / 100000 := by
  have hmean : (1 / 25 : ℚ) * (∑ i : Fin 25, (proxyK8ReportedMCC i - twistHashReportedMCC i)) =
      -327 / 250000 := by
    simp only [proxyK8ReportedMCC, twistHashReportedMCC, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  have hmae : (1 / 25 : ℚ) * (∑ i : Fin 25, |proxyK8ReportedMCC i - twistHashReportedMCC i|) =
      487 / 250000 := by
    simp only [proxyK8ReportedMCC, twistHashReportedMCC, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  have hmax_le : ∀ i : Fin 25, |proxyK8ReportedMCC i - twistHashReportedMCC i| ≤ 56 / 10000 := by
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, proxyK8ReportedMCC, twistHashReportedMCC,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  have hmax_att : ∃ i : Fin 25, primesBelow100 i = 53 ∧
      |proxyK8ReportedMCC i - twistHashReportedMCC i| = 56 / 10000 := by
    simp only [Fin.exists_fin_succ, IsEmpty.exists_iff, primesBelow100, proxyK8ReportedMCC,
      twistHashReportedMCC, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  rw [hmean, hmae]
  exact ⟨rfl, by norm_num, hmax_le, hmax_att, rfl, by norm_num, by norm_num⟩

/-- Bridge connecting `testMAE` over `ℝ` on the 25-prime MCC vectors to $487 / 250000$. -/
theorem testMAE_reported_mcc_k8 :
    testMAE Finset.univ (fun i : Fin 25 ↦ (twistHashReportedMCC i : ℝ))
        (fun i : Fin 25 ↦ (proxyK8ReportedMCC i : ℝ)) = 487 / 250000 ∧
      testMAE Finset.univ (fun i : Fin 25 ↦ (twistHashReportedMCC i : ℝ))
        (fun i : Fin 25 ↦ (proxyK8ReportedMCC i : ℝ)) < 195 / 100000 := by
  have hrat := proxyK8_reported_mcc_proximity.2.2.2.2.1
  have hcast : testMAE Finset.univ (fun i : Fin 25 ↦ (twistHashReportedMCC i : ℝ))
      (fun i : Fin 25 ↦ (proxyK8ReportedMCC i : ℝ)) =
      (((1 / 25 : ℚ) * ∑ i : Fin 25, |proxyK8ReportedMCC i - twistHashReportedMCC i| : ℚ) : ℝ) := by
    rw [testMAE_symm, testMAE_apply, Finset.card_univ, Fintype.card_fin]; push_cast; rfl
  rw [hcast, hrat]; constructor <;> norm_num

/-- Proxy parameter $k = 8$ (index `1 : Fin 10`) achieves `proxyReportedMAE 1 = 19 / 10000` and is
the unique strict minimizer of `proxyReportedMAE` across all $k \in [7, 16]$. -/
theorem proxyReportedMAE_strict_min_at_k8 :
    proxyReportedMAE 1 = 19 / 10000 ∧
      (∀ j : Fin 10, j ≠ 1 → proxyReportedMAE 1 < proxyReportedMAE j) ∧
      (∀ j : Fin 10, proxyReportedMAE j ≤ proxyReportedMAE 1 ↔ j = 1) := by
  have h1 : proxyReportedMAE 1 = 19 / 10000 := by simp [proxyReportedMAE]
  rw [h1]; refine ⟨rfl, ?_, ?_⟩ <;>
    · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, proxyReportedMAE, Matrix.cons_val_zero,
        Matrix.cons_val_succ]
      norm_num

/-- Exact verification of all 25 rows of the $k = 8$ four-cell contingency table against the
10,000-sample total, per-model overall correct counts, off-diagonal disagreement counts, and the
empirical threshold properties ($> 10\%$ at $p = 2$ and $< 3\%$ for all $p \ge 29$). -/
theorem k8_contingency_table_verified :
    (∀ i : Fin 25, let r := k8ContingencyRow i
      r.1 + r.2.1 + r.2.2.1 + r.2.2.2.1 = 10000 ∧
      r.1 + r.2.1 = twistHashReportedCorrect i ∧
      r.1 + r.2.2.1 = proxyK8ReportedCorrect i ∧
      r.2.1 + r.2.2.1 = r.2.2.2.2) ∧
    1000 < (k8ContingencyRow 0).2.2.2.2 ∧
    (∀ i : Fin 25, 29 ≤ primesBelow100 i → (k8ContingencyRow i).2.2.2.2 < 300) := by decide

/-- Exact verification of all 25 rows of the $k = 7$ four-cell contingency table against the
10,000-sample total, twist-hash overall correct counts, and off-diagonal disagreement counts. -/
theorem k7_contingency_table_verified :
    ∀ i : Fin 25, let r := k7ContingencyRow i
      r.1 + r.2.1 + r.2.2.1 + r.2.2.2.1 = 10000 ∧
      r.1 + r.2.1 = twistHashReportedCorrect i ∧
      r.2.1 + r.2.2.1 = r.2.2.2.2 := by decide

end EmpiricalTables

/-! ### 6. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section SharpnessWitnesses

/-- Non-degenerate witness on `Fin 2` demonstrating strict inequality `testMAE < testRMSE`
(`testMAE = 1 < √2 = testRMSE`). -/
theorem exists_strict_testMAE_lt_testRMSE :
    ∃ (S : Finset (Fin 2)) (y yHat : Fin 2 → ℝ),
      S.Nonempty ∧ testMAE S y yHat < testRMSE S y yHat := by
  refine ⟨Finset.univ, ![0, 2], ![0, 0], Finset.univ_nonempty, ?_⟩
  have hmae : testMAE Finset.univ (![0, 2] : Fin 2 → ℝ) ![0, 0] = 1 := by
    rw [testMAE_apply, Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin]; norm_num
  have hrmse : testRMSE Finset.univ (![0, 2] : Fin 2 → ℝ) ![0, 0] = Real.sqrt 2 := by
    rw [testRMSE_apply, Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin]; norm_num
  rw [hmae, hrmse]; exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

/-- Sharpness of the common-wrong-prediction condition in
`contingency_offDiag_div_eq_modelDisagreement_iff` on ternary (`Fin 3`) labels. -/
theorem exists_ternary_strict_offDiag_lt_modelDisagreement :
    ∃ (S : Finset (Fin 1)) (y yHatA yHatB : Fin 1 → Fin 3),
      S.Nonempty ∧
      ((firstCorrectSecondWrongCount S y yHatA yHatB +
        secondCorrectFirstWrongCount S y yHatA yHatB : ℕ) : ℝ) / (S.card : ℝ) <
        modelDisagreement S yHatA yHatB := by
  refine ⟨Finset.univ, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2, Finset.univ_nonempty, ?_⟩
  have hc1 : firstCorrectSecondWrongCount Finset.univ
      (fun _ : Fin 1 ↦ (0 : Fin 3)) (fun _ ↦ 1) (fun _ ↦ 2) = 0 := by decide
  have hc2 : secondCorrectFirstWrongCount Finset.univ
      (fun _ : Fin 1 ↦ (0 : Fin 3)) (fun _ ↦ 1) (fun _ ↦ 2) = 0 := by decide
  have hd : modelDisagreement Finset.univ (fun _ : Fin 1 ↦ (1 : Fin 3)) (fun _ ↦ 2) = 1 := by
    rw [modelDisagreement_apply, Fin.sum_univ_one, Finset.card_univ, Fintype.card_fin]; norm_num
  rw [hc1, hc2, hd]; norm_num

/-- Non-vacuity witness showing `binaryMCC` attains `1`, `0`, `-1`, and `1 / 2` on positive
marginals. -/
theorem binaryMCC_benchmark_values :
    binaryMCC 5 0 7 0 = 1 ∧ binaryMCC 4 2 1 2 = 0 ∧
      binaryMCC 0 5 0 7 = -1 ∧ binaryMCC 3 1 3 1 = 1 / 2 := by
  refine ⟨(binaryMCC_eq_one_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).mpr ⟨rfl, rfl⟩,
    (binaryMCC_eq_zero_iff (by norm_num)).mpr (by norm_num),
    (binaryMCC_eq_neg_one_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).mpr ⟨rfl, rfl⟩, ?_⟩
  rw [binaryMCC_apply]
  have h16 : (3 + 1) * (3 + 1) * (3 + 1) * (3 + (1 : ℝ)) = 16 ^ 2 := by norm_num
  rw [h16, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]; norm_num

end SharpnessWitnesses

end Papers.arxiv_2605_14288
