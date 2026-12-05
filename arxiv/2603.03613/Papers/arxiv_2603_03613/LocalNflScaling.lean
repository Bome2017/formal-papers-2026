module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Sroka, "Empirical Evaluation of No
   Free Lunch Violations in Permutation-Based Optimization", arXiv:2603.03613 (v1),
   https://arxiv.org/abs/2603.03613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03613.CorrelationClustering
public import Papers.arxiv_2603_03613.TransformationsAnova

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boxplot Dispersion, Local NFL Violations, and Higher-Dimensional Budget Scaling

Formalization of Sections 8.3 and 8.4 (Figure 11, Theorem 1, Corollary 1, Observation 1,
Implication 1, and $m = 4$ Monte Carlo scaling across $n \in \{10, 30, 50, 100\}$) of Grzegorz
Sroka, *Empirical Evaluation of No Free Lunch Violations in Permutation-Based Optimization*
(`arXiv:2603.03613v1`):

- **Section 8.3 Boxplot Dispersion (`boxplot_quartiles_and_outliers`)**: exact value distributions,
  order-statistic quartiles (`Q1`, median, `Q3`), interquartile ranges, Tukey fences, outlier
  counts (`24` lower outliers in `Data1`, `0` in `Data2` and `Data3`), and pooled sample variances
  across the 336 cells of `Data1`, `Data2`, and `Data3` (Figure 11).
- **Section 8.3 Formal Statements (`theorem1_global_nfl_and_recombination_bias`,
  `corollary1_local_nfl_violation`, `observation1_pair_representation_not_cup`,
  `implication1_transformed_dataset_nfl_violation`)**:
  - Global permutation closure (`IsCUP`) and uniform column-sum invariance (`31 / 3`) on
    `data1FunSet` vs. non-uniform algorithm biases under step-level algebraic recombination;
  - Local NFL breakdown on non-`IsCUP` subsets (`data1FunSet \ {prepFun 1}`) and on `Data2`/`Data3`;
  - Pointwise collapse vs. $S_4$-non-closure of the 14-pair representations `data2PairSet` and
    `data3PairSet` under the diagonal action `pairOpAct` (Observation 1 and Implication 1).
- **Section 8.4 Higher-Dimensional $m = 4$ Budget Scaling
  (`section8_4_higher_dim_budget_scaling`)**:
  for $n \in \{10, 30, 50, 100\}$ ($n = 2k$ with $k \in \{5, 15, 25, 50\}$) and query budget
  $m = 4$, exact policy-invariant hypergeometric `budgetHitCount` laws across the full balanced
  (`weightSlice (Fin n) (n / 2)`), $\ge 91\%$ strongly unbalanced (`unbalanced91Class n` and
  `weightSlice (Fin n) 1`), and Hamming-weight-symmetric (`weightSymmetricClass (Fin n) P`)
  classes, contrasted with strict $0$-vs.-$1$ `budgetHitCount` separation between permutation
  policies on non-`IsCUP` finite Monte Carlo subsamples.

## Main declarations

- `Papers.arxiv_2603_03613.datasetCountVal`, `Papers.arxiv_2603_03613.sortedDatasetNum`,
  `Papers.arxiv_2603_03613.boxplot_quartiles_and_outliers`
- `Papers.arxiv_2603_03613.data1FunSet`, `Papers.arxiv_2603_03613.data2PairSet`,
  `Papers.arxiv_2603_03613.data3PairSet`, `Papers.arxiv_2603_03613.pairOpAct`
- `Papers.arxiv_2603_03613.theorem1_global_nfl_and_recombination_bias`,
  `Papers.arxiv_2603_03613.corollary1_local_nfl_violation`,
  `Papers.arxiv_2603_03613.observation1_pair_representation_not_cup`,
  `Papers.arxiv_2603_03613.implication1_transformed_dataset_nfl_violation`
- `Papers.arxiv_2603_03613.unbalanced91Class`, `Papers.arxiv_2603_03613.prefixZeroBalanced`,
  `Papers.arxiv_2603_03613.section8_4_higher_dim_budget_scaling`

## Source correspondence

Anchored to `NFLTG.Sroka_03.03.2026r..tex`: Section 8.3 (`fig:11`,
Theorem 1, Corollary 1, Observation 1, Implication 1) and Section 8.4 ($n \in \{10, 30, 50, 100\}$,
$m = 4$ Monte Carlo study).

## Formalization Notes

In Section 8.3 (`arXiv:2603.03613v1`), Observation 1 states that a c.u.p. closure transformed by
the Section 8.1 additions and subtractions is no longer a c.u.p. closure. Under pointwise function
evaluation on $\{0, 1, 2, 3\}$, the 14 transformed functions of `Data2` and `Data3` coincide with
`data1FunSet` (`data2_pointwise_eq_data1`, `data3_pointwise_eq_data1`), which remains `IsCUP`;
however, the 14 ordered pair-operation representations `data2PairSet` and `data3PairSet` driving
step-level recombination are NOT invariant under the diagonal $S_4$ action
(`observation1_pair_representation_not_cup`), breaking NFL on `Data2` and `Data3`
(`implication1_transformed_dataset_nfl_violation`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2603_03613

/-! ### Section 8.3: Boxplot Quartiles, Outliers, and Local NFL Violations -/

section BoxplotAndLocalNfl

/-- Frequency count of scaled integer score `v ∈ {0, 1, 2, 3}` across all 336 cells of dataset
`g : Fin 3` (`0 ↦ Data1`, `1 ↦ Data2`, `2 ↦ Data3`). -/
@[expose] def datasetCountVal (g : Fin 3) (v : ℤ) : ℕ :=
  (Finset.univ.filter fun p : Fin 14 × Fin 24 ↦ dataMatrixNum g p.1 p.2 = v).card

/-- Unfolding of `datasetCountVal`. -/
theorem datasetCountVal_def (g : Fin 3) (v : ℤ) :
    datasetCountVal g v =
      (Finset.univ.filter fun p : Fin 14 × Fin 24 ↦ dataMatrixNum g p.1 p.2 = v).card := rfl

/-- Evaluation equation for `datasetCountVal`. -/
@[simp, grind =]
theorem datasetCountVal_apply (g : Fin 3) (v : ℤ) :
    datasetCountVal g v =
      (Finset.univ.filter fun p : Fin 14 × Fin 24 ↦ dataMatrixNum g p.1 p.2 = v).card := rfl

private lemma datasetCountVal_eq_sum (g : Fin 3) (v : ℤ) :
    datasetCountVal g v =
      ∑ r : Fin 14, ∑ i : Fin 24, if dataMatrixNum g r i = v then 1 else 0 := by
  rw [datasetCountVal_def, Finset.card_filter, Fintype.sum_prod_type]

/-- Sorted 336-element list of scaled integer scores `3 * X_{r, i}` for dataset `g : Fin 3`. -/
@[expose] def sortedDatasetNum (g : Fin 3) : List ℤ :=
  ((List.finRange 14).flatMap fun r ↦
    (List.finRange 24).map fun i ↦ dataMatrixNum g r i).mergeSort (· ≤ ·)

/-- Unfolding of `sortedDatasetNum`. -/
theorem sortedDatasetNum_def (g : Fin 3) :
    sortedDatasetNum g =
      ((List.finRange 14).flatMap fun r ↦
        (List.finRange 24).map fun i ↦ dataMatrixNum g r i).mergeSort (· ≤ ·) := rfl

private lemma list_count_eq_sum_ite (a : ℤ) :
    ∀ l : List ℤ, l.count a = (l.map fun x ↦ if x = a then 1 else 0).sum
  | [] => rfl
  | x :: xs => by
    rw [List.count_cons, List.map_cons, List.sum_cons, list_count_eq_sum_ite a xs]
    by_cases h : x = a <;> simp [h, Nat.add_comm]

private lemma replicate4_pairwise (c0 c1 c2 c3 : ℕ) :
    List.Pairwise (· ≤ ·)
      (List.replicate c0 (0 : ℤ) ++ List.replicate c1 1 ++
        List.replicate c2 2 ++ List.replicate c3 3) := by
  simp only [List.pairwise_append, List.pairwise_replicate, List.mem_append, List.mem_replicate]
  refine ⟨⟨⟨Or.inr (by decide), Or.inr (by decide), ?_⟩, Or.inr (by decide), ?_⟩,
    Or.inr (by decide), ?_⟩
  · rintro a ⟨_, rfl⟩ b ⟨_, rfl⟩; decide
  · rintro a (⟨_, rfl⟩ | ⟨_, rfl⟩) b ⟨_, rfl⟩ <;> decide
  · rintro a ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) b ⟨_, rfl⟩ <;> decide

private lemma replicate4_count (c0 c1 c2 c3 : ℕ) (v : ℤ) :
    List.count v (List.replicate c0 (0 : ℤ) ++ List.replicate c1 1 ++
      List.replicate c2 2 ++ List.replicate c3 3) =
      if v = 0 then c0
      else if v = 1 then c1
      else if v = 2 then c2
      else if v = 3 then c3
      else 0 := by
  simp only [List.count_append, List.count_replicate, beq_iff_eq]
  split_ifs <;> omega

private lemma replicate4_getElem! (c0 c1 c2 c3 i : ℕ) :
    (List.replicate c0 (0 : ℤ) ++ List.replicate c1 1 ++
      List.replicate c2 2 ++ List.replicate c3 3)[i]! =
      if i < c0 then 0
      else if i < c0 + c1 then 1
      else if i < c0 + c1 + c2 then 2
      else if i < c0 + c1 + c2 + c3 then 3
      else 0 := by
  rw [List.getElem!_eq_getElem?_getD]
  simp only [List.getElem?_append, List.length_append, List.length_replicate,
    List.getElem?_replicate]
  split_ifs <;> simp_all <;> omega

/-- Explicit run-length form of `sortedDatasetNum g` in terms of `datasetCountVal g v` across
`v ∈ {0, 1, 2, 3}`. -/
theorem sortedDatasetNum_eq_replicate (g : Fin 3) :
    sortedDatasetNum g =
      List.replicate (datasetCountVal g 0) 0 ++
        List.replicate (datasetCountVal g 1) 1 ++
        List.replicate (datasetCountVal g 2) 2 ++
        List.replicate (datasetCountVal g 3) 3 := by
  have hpw_lhs : List.Pairwise (· ≤ ·) (sortedDatasetNum g) := by
    rw [sortedDatasetNum_def]
    have hpw := List.pairwise_mergeSort (le := fun a b : ℤ ↦ decide (a ≤ b))
      (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      ((List.finRange 14).flatMap fun r ↦ (List.finRange 24).map fun i ↦ dataMatrixNum g r i)
    exact hpw.imp fun h ↦ of_decide_eq_true h
  have hpw_rhs := replicate4_pairwise (datasetCountVal g 0) (datasetCountVal g 1)
    (datasetCountVal g 2) (datasetCountVal g 3)
  have hperm : (sortedDatasetNum g).Perm
      (List.replicate (datasetCountVal g 0) 0 ++
        List.replicate (datasetCountVal g 1) 1 ++
        List.replicate (datasetCountVal g 2) 2 ++
        List.replicate (datasetCountVal g 3) 3) := by
    rw [sortedDatasetNum_def]
    refine (List.mergeSort_perm _ _).trans (List.perm_iff_count.mpr fun v ↦ ?_)
    have hrow : ∀ r : Fin 14,
        List.count v ((List.finRange 24).map fun i ↦ dataMatrixNum g r i) =
          ∑ i : Fin 24, if dataMatrixNum g r i = v then 1 else 0 := fun r ↦ by
      rw [list_count_eq_sum_ite, List.map_map, Fin.sum_univ_def]; rfl
    have hraw : List.count v ((List.finRange 14).flatMap fun r ↦
        (List.finRange 24).map fun i ↦ dataMatrixNum g r i) = datasetCountVal g v := by
      rw [List.count_flatMap, datasetCountVal_eq_sum, Fin.sum_univ_def]
      exact congrArg List.sum (List.map_congr_left fun r _ ↦ hrow r)
    rw [hraw, replicate4_count]
    split_ifs with h0 h1 h2 h3
    · subst h0; rfl
    · subst h1; rfl
    · subst h2; rfl
    · subst h3; rfl
    · rw [datasetCountVal_eq_sum]
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      obtain ⟨hb0, hb1⟩ := dataMatrixNum_spec.1 g r i
      exact ite_eq_right_iff.mpr fun heq ↦ absurd heq (by omega)
  exact hperm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ le_antisymm hab hba) hpw_lhs hpw_rhs

private def localGroupIntSum (g : Fin 3) : ℤ :=
  ∑ r : Fin 14, ∑ i : Fin 24, dataMatrixNum g r i

private def localGroupIntSqSum (g : Fin 3) : ℤ :=
  ∑ r : Fin 14, ∑ i : Fin 24, dataMatrixNum g r i ^ 2

/-- Boxplot quartiles, interquartile ranges, outlier counts, and pooled dispersion across `Data1`,
`Data2`, and `Data3` (Figure 11):
- `Data1`: value counts `(24, 48, 96, 168)` for `(0, 1/3, 2/3, 1)`, `Q1 = 2/3`, `median = 5/6`,
  `Q3 = 1`, `IQR = 1/3`, lower Tukey fence `1/6`, and `24` lower outliers (`= 0`) with lower
  non-outlier whisker `1/3` and upper whisker `1`.
- `Data2`: value counts `(81, 124, 102, 29)`, `Q1 = 1/3`, `median = 1/3`, `Q3 = 2/3`,
  `IQR = 1/3`, fences `[-1/6, 7/6]`, and `0` outliers across `[0, 1]`.
- `Data3`: value counts `(123, 82, 69, 62)`, `Q1 = 0`, `median = 1/3`, `Q3 = 2/3`, `IQR = 2/3`,
  fences `[-1, 5/3]`, and `0` outliers across `[0, 1]`, with pooled sample variance strictly
  exceeding both `Data1` and `Data2`. -/
theorem boxplot_quartiles_and_outliers :
    (datasetCountVal 0 0 = 24 ∧ datasetCountVal 0 1 = 48 ∧
     datasetCountVal 0 2 = 96 ∧ datasetCountVal 0 3 = 168) ∧
    (datasetCountVal 1 0 = 81 ∧ datasetCountVal 1 1 = 124 ∧
     datasetCountVal 1 2 = 102 ∧ datasetCountVal 1 3 = 29) ∧
    (datasetCountVal 2 0 = 123 ∧ datasetCountVal 2 1 = 82 ∧
     datasetCountVal 2 2 = 69 ∧ datasetCountVal 2 3 = 62) ∧
    ((sortedDatasetNum 0).length = 336 ∧
     ((sortedDatasetNum 0)[83]! : ℝ) / 3 = 2 / 3 ∧
     (((sortedDatasetNum 0)[167]! : ℝ) / 3 + ((sortedDatasetNum 0)[168]! : ℝ) / 3) / 2 = 5 / 6 ∧
     ((sortedDatasetNum 0)[251]! : ℝ) / 3 = 1 ∧
     (∀ r i, data1Matrix r i < (2 / 3 : ℝ) - (3 / 2) * (1 - 2 / 3) ↔ data1Matrix r i = 0) ∧
     (∀ r i, data1Matrix r i ≠ 0 → (1 / 3 : ℝ) ≤ data1Matrix r i ∧ data1Matrix r i ≤ 1)) ∧
    ((sortedDatasetNum 1).length = 336 ∧
     ((sortedDatasetNum 1)[83]! : ℝ) / 3 = 1 / 3 ∧
     (((sortedDatasetNum 1)[167]! : ℝ) / 3 + ((sortedDatasetNum 1)[168]! : ℝ) / 3) / 2 = 1 / 3 ∧
     ((sortedDatasetNum 1)[251]! : ℝ) / 3 = 2 / 3 ∧
     (∀ r i, (-1 / 6 : ℝ) ≤ data2Matrix r i ∧ data2Matrix r i ≤ 7 / 6)) ∧
    ((sortedDatasetNum 2).length = 336 ∧
     ((sortedDatasetNum 2)[83]! : ℝ) / 3 = 0 ∧
     (((sortedDatasetNum 2)[167]! : ℝ) / 3 + ((sortedDatasetNum 2)[168]! : ℝ) / 3) / 2 = 1 / 3 ∧
     ((sortedDatasetNum 2)[251]! : ℝ) / 3 = 2 / 3 ∧
     (∀ r i, (-1 : ℝ) ≤ data3Matrix r i ∧ data3Matrix r i ≤ 5 / 3)) ∧
    (ProbabilityTheory.sampleVariance (fun p : Fin 14 × Fin 24 ↦ data1Matrix p.1 p.2) =
       173 / 1764 ∧
     ProbabilityTheory.sampleVariance (fun p : Fin 14 × Fin 24 ↦ data2Matrix p.1 p.2) =
       94223 / 1016064 ∧
     ProbabilityTheory.sampleVariance (fun p : Fin 14 × Fin 24 ↦ data3Matrix p.1 p.2) =
       5105 / 36288) := by
  have hcnt0 : datasetCountVal 0 0 = 24 ∧ datasetCountVal 0 1 = 48 ∧
      datasetCountVal 0 2 = 96 ∧ datasetCountVal 0 3 = 168 := by
    simp only [datasetCountVal_eq_sum]; decide
  have hcnt1 : datasetCountVal 1 0 = 81 ∧ datasetCountVal 1 1 = 124 ∧
      datasetCountVal 1 2 = 102 ∧ datasetCountVal 1 3 = 29 := by
    simp only [datasetCountVal_eq_sum]; decide
  have hcnt2 : datasetCountVal 2 0 = 123 ∧ datasetCountVal 2 1 = 82 ∧
      datasetCountVal 2 2 = 69 ∧ datasetCountVal 2 3 = 62 := by
    simp only [datasetCountVal_eq_sum]; decide
  have hord0 : (sortedDatasetNum 0).length = 336 ∧ (sortedDatasetNum 0)[83]! = 2 ∧
      (sortedDatasetNum 0)[167]! = 2 ∧ (sortedDatasetNum 0)[168]! = 3 ∧
      (sortedDatasetNum 0)[251]! = 3 := by
    rw [sortedDatasetNum_eq_replicate 0, hcnt0.1, hcnt0.2.1, hcnt0.2.2.1, hcnt0.2.2.2]
    simp only [List.length_append, List.length_replicate, replicate4_getElem!]
    decide
  have hord1 : (sortedDatasetNum 1).length = 336 ∧ (sortedDatasetNum 1)[83]! = 1 ∧
      (sortedDatasetNum 1)[167]! = 1 ∧ (sortedDatasetNum 1)[168]! = 1 ∧
      (sortedDatasetNum 1)[251]! = 2 := by
    rw [sortedDatasetNum_eq_replicate 1, hcnt1.1, hcnt1.2.1, hcnt1.2.2.1, hcnt1.2.2.2]
    simp only [List.length_append, List.length_replicate, replicate4_getElem!]
    decide
  have hord2 : (sortedDatasetNum 2).length = 336 ∧ (sortedDatasetNum 2)[83]! = 0 ∧
      (sortedDatasetNum 2)[167]! = 1 ∧ (sortedDatasetNum 2)[168]! = 1 ∧
      (sortedDatasetNum 2)[251]! = 2 := by
    rw [sortedDatasetNum_eq_replicate 2, hcnt2.1, hcnt2.2.1, hcnt2.2.2.1, hcnt2.2.2.2]
    simp only [List.length_append, List.length_replicate, replicate4_getElem!]
    decide
  have hsums : localGroupIntSum 0 = 744 ∧ localGroupIntSum 1 = 415 ∧ localGroupIntSum 2 = 406 ∧
      localGroupIntSqSum 0 = 1944 ∧ localGroupIntSqSum 1 = 793 ∧
      localGroupIntSqSum 2 = 916 := by decide
  have hvar : ∀ (g : Fin 3) (X : Fin 14 × Fin 24 → ℝ),
      (∀ p, X p = (dataMatrixNum g p.1 p.2 : ℝ) / 3) →
      ProbabilityTheory.sampleVariance X =
        (336 * (localGroupIntSqSum g : ℝ) - (localGroupIntSum g : ℝ) ^ 2) / 1016064 := by
    intro g X hX
    have hcard : (Fintype.card (Fin 14 × Fin 24) : ℝ) = 336 := by simp
    have hsumX : ∑ p : Fin 14 × Fin 24, X p = (localGroupIntSum g : ℝ) / 3 := by
      simp_rw [hX, ← Finset.sum_div, Fintype.sum_prod_type]
      push_cast [localGroupIntSum]
      rfl
    have hmean : ProbabilityTheory.sampleMean X = (localGroupIntSum g : ℝ) / 1008 := by
      rw [ProbabilityTheory.sampleMean_apply, hsumX, hcard]
      ring
    have hsq : ∑ p : Fin 14 × Fin 24, X p ^ 2 = (localGroupIntSqSum g : ℝ) / 9 := by
      have hp : ∀ p : Fin 14 × Fin 24,
          X p ^ 2 = ((dataMatrixNum g p.1 p.2 ^ 2 : ℤ) : ℝ) / 9 :=
        fun p ↦ by rw [hX]; push_cast; ring
      simp_rw [hp, ← Finset.sum_div, Fintype.sum_prod_type]
      push_cast [localGroupIntSqSum]
      rfl
    have hexpand : ∑ p : Fin 14 × Fin 24, (X p - ProbabilityTheory.sampleMean X) ^ 2 =
        (∑ p : Fin 14 × Fin 24, X p ^ 2) -
          2 * ProbabilityTheory.sampleMean X * (∑ p : Fin 14 × Fin 24, X p) +
          (Fintype.card (Fin 14 × Fin 24) : ℝ) * ProbabilityTheory.sampleMean X ^ 2 := by
      have hterm : ∀ p : Fin 14 × Fin 24,
          (X p - ProbabilityTheory.sampleMean X) ^ 2 =
            X p ^ 2 - 2 * ProbabilityTheory.sampleMean X * X p +
              ProbabilityTheory.sampleMean X ^ 2 := fun _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def,
      hexpand, hsq, hmean, hsumX, hcard]
    ring
  refine ⟨hcnt0, hcnt1, hcnt2, ?_, ?_, ?_, ?_⟩
  · refine ⟨hord0.1, ?_, ?_, ?_, fun r i ↦ ?_, fun r i hne ↦ ?_⟩
    · rw [hord0.2.1]; norm_num
    · rw [hord0.2.2.1, hord0.2.2.2.1]; norm_num
    · rw [hord0.2.2.2.2]; norm_num
    · obtain ⟨hb0, hb1⟩ := dataMatrixNum_spec.1 0 r i
      rw [dataMatrixNum_spec.2.1]
      constructor
      · intro hlt
        have hlt1 : dataMatrixNum 0 r i < 1 := by
          exact_mod_cast (by linarith : (dataMatrixNum 0 r i : ℝ) < 1)
        have h0 : dataMatrixNum 0 r i = 0 := by omega
        rw [h0]; norm_num
      · intro h0; rw [h0]; norm_num
    · obtain ⟨hb0, hb1⟩ := dataMatrixNum_spec.1 0 r i
      rw [dataMatrixNum_spec.2.1] at hne ⊢
      have hne0 : dataMatrixNum 0 r i ≠ 0 := fun h ↦ hne (by rw [h]; norm_num)
      have hge1 : (1 : ℝ) ≤ (dataMatrixNum 0 r i : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ dataMatrixNum 0 r i)
      have hle3 : (dataMatrixNum 0 r i : ℝ) ≤ 3 := by exact_mod_cast hb1
      exact ⟨by linarith, by linarith⟩
  · refine ⟨hord1.1, ?_, ?_, ?_, fun r i ↦ ?_⟩
    · rw [hord1.2.1]; norm_num
    · rw [hord1.2.2.1, hord1.2.2.2.1]; norm_num
    · rw [hord1.2.2.2.2]; norm_num
    · obtain ⟨hb0, hb1⟩ := dataMatrixNum_spec.1 1 r i
      rw [dataMatrixNum_spec.2.2.1]
      have hge0 : (0 : ℝ) ≤ (dataMatrixNum 1 r i : ℝ) := by exact_mod_cast hb0
      have hle3 : (dataMatrixNum 1 r i : ℝ) ≤ 3 := by exact_mod_cast hb1
      exact ⟨by linarith, by linarith⟩
  · refine ⟨hord2.1, ?_, ?_, ?_, fun r i ↦ ?_⟩
    · rw [hord2.2.1]; norm_num
    · rw [hord2.2.2.1, hord2.2.2.2.1]; norm_num
    · rw [hord2.2.2.2.2]; norm_num
    · obtain ⟨hb0, hb1⟩ := dataMatrixNum_spec.1 2 r i
      rw [dataMatrixNum_spec.2.2.2]
      have hge0 : (0 : ℝ) ≤ (dataMatrixNum 2 r i : ℝ) := by exact_mod_cast hb0
      have hle3 : (dataMatrixNum 2 r i : ℝ) ≤ 3 := by exact_mod_cast hb1
      exact ⟨by linarith, by linarith⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [hvar 0 _ (fun p ↦ dataMatrixNum_spec.2.1 p.1 p.2), hsums.2.2.2.1, hsums.1]
      norm_num
    · rw [hvar 1 _ (fun p ↦ dataMatrixNum_spec.2.2.1 p.1 p.2), hsums.2.2.2.2.1, hsums.2.1]
      norm_num
    · rw [hvar 2 _ (fun p ↦ dataMatrixNum_spec.2.2.2 p.1 p.2), hsums.2.2.2.2.2, hsums.2.2.1]
      norm_num

/-- The 14-function non-constant binary benchmark class $\{f_2, \dots, f_{15}\} \subseteq
\{0, 1\}^{\mathrm{Fin}\,4}$ underlying `Data1`. -/
@[expose] def data1FunSet : Set (Fin 4 → Fin 2) :=
  {f | ∃ r : Fin 14, prepFun r.succ.castSucc = f}

/-- Unfolding of `data1FunSet`. -/
theorem data1FunSet_def :
    data1FunSet = {f : Fin 4 → Fin 2 | ∃ r : Fin 14, prepFun r.succ.castSucc = f} := rfl

/-- Membership characterization for `data1FunSet`. -/
@[simp, grind =]
theorem mem_data1FunSet_iff (f : Fin 4 → Fin 2) :
    f ∈ data1FunSet ↔ ∃ r : Fin 14, prepFun r.succ.castSucc = f := Iff.rfl

/-- Decidability of membership in `data1FunSet`. -/
instance instDecidableMemData1FunSet : DecidablePred (· ∈ data1FunSet) :=
  fun f ↦ inferInstanceAs (Decidable (∃ r : Fin 14, prepFun r.succ.castSucc = f))

/-- Finite set of the 14 ordered pair-recombination rules `(p, q, isDiff)` defining `Data2`. -/
@[expose] def data2PairSet : Finset (Fin 16 × Fin 16 × Bool) :=
  Finset.univ.image data2PairOp

/-- Unfolding of `data2PairSet`. -/
theorem data2PairSet_def : data2PairSet = Finset.univ.image data2PairOp := rfl

/-- Finite set of the 14 ordered pair-recombination rules `(p, q, isDiff)` defining `Data3`. -/
@[expose] def data3PairSet : Finset (Fin 16 × Fin 16 × Bool) :=
  Finset.univ.image data3PairOp

/-- Unfolding of `data3PairSet`. -/
theorem data3PairSet_def : data3PairSet = Finset.univ.image data3PairOp := rfl

/-- Diagonal coordinate-permutation action of `π : Equiv.Perm (Fin 4)` on an ordered
recombination rule `(p, q, isDiff) : Fin 16 × Fin 16 × Bool`. -/
@[expose] def pairOpAct (π : Equiv.Perm (Fin 4)) (op : Fin 16 × Fin 16 × Bool) :
    Fin 16 × Fin 16 × Bool :=
  (prepAct π op.1, prepAct π op.2.1, op.2.2)

/-- Evaluation of `pairOpAct`. -/
@[simp, grind =]
theorem pairOpAct_apply (π : Equiv.Perm (Fin 4)) (op : Fin 16 × Fin 16 × Bool) :
    pairOpAct π op = (prepAct π op.1, prepAct π op.2.1, op.2.2) := rfl

/-- `data1FunSet` coincides with the Hamming-weight-symmetric class `{f | 1 ≤ w(f) ≤ 3}` and is
closed under permutation (`Optimization.IsCUP`). -/
theorem isCUP_data1FunSet :
    data1FunSet = Optimization.weightSymmetricClass (Fin 4) (fun w ↦ 1 ≤ w ∧ w ≤ 3) ∧
    Optimization.IsCUP data1FunSet := by
  have hset : data1FunSet = Optimization.weightSymmetricClass (Fin 4) (fun w ↦ 1 ≤ w ∧ w ≤ 3) := by
    ext f
    rw [mem_data1FunSet_iff, Optimization.mem_weightSymmetricClass_iff]
    constructor
    · rintro ⟨r, rfl⟩
      have hhw : ∀ q : Fin 14,
          1 ≤ Optimization.hammingWeight (prepFun q.succ.castSucc) ∧
          Optimization.hammingWeight (prepFun q.succ.castSucc) ≤ 3 := by decide
      exact hhw r
    · intro ⟨h1, h3⟩
      let j := prepFunEquiv.symm f
      have hf : prepFun j = f := prepFunEquiv.apply_symm_apply f
      have hj0 : j ≠ 0 := by
        intro hj
        rw [hj] at hf
        subst hf
        have : Optimization.hammingWeight (prepFun 0) = 0 := by decide
        omega
      have hj15 : j ≠ 15 := by
        intro hj
        rw [hj] at hf
        subst hf
        have : Optimization.hammingWeight (prepFun 15) = 4 := by decide
        omega
      refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
      have hcast : (⟨(⟨j.1 - 1, by omega⟩ : Fin 14).1 + 1, by omega⟩ : Fin 16) = j := by
        ext; simp; omega
      simpa [hcast] using hf
  refine ⟨hset, ?_⟩
  rw [hset]
  exact Optimization.isCUP_weightSymmetricClass (Fin 4) (fun w ↦ 1 ≤ w ∧ w ≤ 3)

/-- **Section 8.3, Theorem 1**: No Free Lunch holds globally on the permutation-closed benchmark
`data1FunSet` under uniform sampling across all non-repeating policies (and yields identical column
sum `31 / 3` across all 24 permutation algorithms in `Data1`), whereas step-recombined algebraic
modifications (`pureData2Matrix`, `pureData3Matrix`, `data2Matrix`, `data3Matrix`) induce structural
biases separating algorithm efficiencies (`a₁` vs. `a₁₉`). -/
theorem theorem1_global_nfl_and_recombination_bias :
    Optimization.IsCUP data1FunSet ∧
    (∀ (s₁ s₂ : Optimization.SamplingPolicy (Fin 4) (Fin 2)),
      Optimization.IsNonRepeatingPolicy s₁ → Optimization.IsNonRepeatingPolicy s₂ →
      ∀ Φ : (Fin (Fintype.card (Fin 4)) → Fin 2) → ℝ,
        ∑ f ∈ Finset.univ.filter (· ∈ data1FunSet), Φ (Optimization.obsValueSeq s₁ f) =
        ∑ f ∈ Finset.univ.filter (· ∈ data1FunSet), Φ (Optimization.obsValueSeq s₂ f)) ∧
    (∀ i : Fin 24, ∑ r : Fin 14, data1Matrix r i = 31 / 3) ∧
    (∑ r : Fin 14, pureData2Matrix r 0 = 19 / 3 ∧
     ∑ r : Fin 14, pureData2Matrix r 18 = 16 / 3 ∧
     ∑ r : Fin 14, data2Matrix r 0 = 19 / 3 ∧
     ∑ r : Fin 14, data2Matrix r 18 = 16 / 3) ∧
    (∑ r : Fin 14, pureData3Matrix r 0 = 5 ∧
     ∑ r : Fin 14, pureData3Matrix r 18 = 16 / 3 ∧
     ∑ r : Fin 14, data3Matrix r 0 = 5 ∧
     ∑ r : Fin 14, data3Matrix r 18 = 16 / 3) := by
  have hcol1 : ∀ i : Fin 24, ∑ r : Fin 14, data1Matrix r i = 31 / 3 := by
    intro i
    have hsum_num : ∀ k : Fin 24, (∑ r : Fin 14, dataMatrixNum 0 r k) = 31 := by decide
    simp_rw [dataMatrixNum_spec.2.1, ← Finset.sum_div]
    rw [← Int.cast_sum, hsum_num i]; norm_num
  have hcol2 : ∑ r : Fin 14, data2Matrix r 0 = 19 / 3 ∧
      ∑ r : Fin 14, data2Matrix r 18 = 16 / 3 := by
    have hs : (∑ r : Fin 14, dataMatrixNum 1 r 0) = 19 ∧
        (∑ r : Fin 14, dataMatrixNum 1 r 18) = 16 := by decide
    simp_rw [dataMatrixNum_spec.2.2.1, ← Finset.sum_div]
    rw [← Int.cast_sum, ← Int.cast_sum, hs.1, hs.2]; exact ⟨by norm_num, by norm_num⟩
  have hcol3 : ∑ r : Fin 14, data3Matrix r 0 = 5 ∧
      ∑ r : Fin 14, data3Matrix r 18 = 16 / 3 := by
    have hs : (∑ r : Fin 14, dataMatrixNum 2 r 0) = 15 ∧
        (∑ r : Fin 14, dataMatrixNum 2 r 18) = 16 := by decide
    simp_rw [dataMatrixNum_spec.2.2.2, ← Finset.sum_div]
    rw [← Int.cast_sum, ← Int.cast_sum, hs.1, hs.2]; exact ⟨by norm_num, by norm_num⟩
  have hp20 : ∑ r : Fin 14, pureData2Matrix r 0 = ∑ r : Fin 14, data2Matrix r 0 :=
    Finset.sum_congr rfl fun r _ ↦ (pure_vs_fig9_recomb_agreement.2.2 r).1
  have hp218 : ∑ r : Fin 14, pureData2Matrix r 18 = ∑ r : Fin 14, data2Matrix r 18 :=
    Finset.sum_congr rfl fun r _ ↦ (pure_vs_fig9_recomb_agreement.2.2 r).2.1
  have hp30 : ∑ r : Fin 14, pureData3Matrix r 0 = ∑ r : Fin 14, data3Matrix r 0 :=
    Finset.sum_congr rfl fun r _ ↦ (pure_vs_fig9_recomb_agreement.2.2 r).2.2.1
  have hp318 : ∑ r : Fin 14, pureData3Matrix r 18 = ∑ r : Fin 14, data3Matrix r 18 :=
    Finset.sum_congr rfl fun r _ ↦ (pure_vs_fig9_recomb_agreement.2.2 r).2.2.2
  refine ⟨isCUP_data1FunSet.2,
    fun s₁ s₂ hs₁ hs₂ Φ ↦ Optimization.sum_obsPhi_eq_of_isCUP data1FunSet isCUP_data1FunSet.2
      s₁ s₂ hs₁ hs₂ Φ,
    hcol1,
    ⟨hp20.trans hcol2.1, hp218.trans hcol2.2, hcol2.1, hcol2.2⟩,
    ⟨hp30.trans hcol3.1, hp318.trans hcol3.2, hcol3.1, hcol3.2⟩⟩

/-- **Section 8.3, Corollary 1**: No Free Lunch fails locally both on asymmetric sub-benchmarks of
`data1FunSet` (`data1FunSet \ {prepFun 1}`) and on the algebraically modified benchmarks `Data2` and
`Data3`. -/
theorem corollary1_local_nfl_violation :
    ¬ Optimization.IsCUP (data1FunSet \ {prepFun 1}) ∧
    (∃ s₁ s₂ : Optimization.SamplingPolicy (Fin 4) (Fin 2),
      Optimization.IsNonRepeatingPolicy s₁ ∧ Optimization.IsNonRepeatingPolicy s₂ ∧
      ∃ Φ : (Fin (Fintype.card (Fin 4)) → Fin 2) → ℝ,
        ∑ f ∈ Finset.univ.filter (· ∈ data1FunSet \ {prepFun 1}),
          Φ (Optimization.obsValueSeq s₁ f) ≠
        ∑ f ∈ Finset.univ.filter (· ∈ data1FunSet \ {prepFun 1}),
          Φ (Optimization.obsValueSeq s₂ f)) ∧
    (∑ r : Fin 14, data2Matrix r 0 ≠ ∑ r : Fin 14, data2Matrix r 18) ∧
    (∑ r : Fin 14, data3Matrix r 0 ≠ ∑ r : Fin 14, data3Matrix r 18) := by
  have hnot_cup : ¬ Optimization.IsCUP (data1FunSet \ {prepFun 1}) := by
    intro h
    have hmem : prepFun 1 ∈ data1FunSet \ {prepFun 1} := by
      have hmem2 : prepFun 2 ∈ data1FunSet \ {prepFun 1} := ⟨⟨1, rfl⟩, by decide⟩
      have hact :
          Optimization.domainPermAct (Equiv.swap (0 : Fin 4) 1) (prepFun 2) = prepFun 1 := by
        ext x; fin_cases x <;> decide
      exact hact ▸ h (prepFun 2) hmem2 (Equiv.swap 0 1)
    exact hmem.2 rfl
  obtain ⟨_, _, _, ⟨_, _, hd20, hd218⟩, ⟨_, _, hd30, hd318⟩⟩ :=
    theorem1_global_nfl_and_recombination_bias
  exact ⟨hnot_cup,
    Optimization.exists_sum_ne_of_not_isCUP (data1FunSet \ {prepFun 1}) hnot_cup,
    by linarith, by linarith⟩

/-- **Section 8.3, Observation 1** (repaired statement + pointwise contrast): while pointwise
evaluation of the 14 formulas in `data2PairOp` and `data3PairOp` reproduces the `IsCUP` set
`data1FunSet` (`data2_pointwise_eq_data1`, `data3_pointwise_eq_data1`), unrestricted integer sums
and differences escape `{0, 1}`, and the 14-element pair-operation sets `data2PairSet` and
`data3PairSet` governing step-level recombination are NOT closed under the diagonal $S_4$ action
`pairOpAct` (witnessed by `Equiv.swap 0 3`). -/
theorem observation1_pair_representation_not_cup :
    Optimization.IsCUP data1FunSet ∧
    ((prepFun 3 1 : ℤ) + (prepFun 2 1 : ℤ) = 2 ∧
     (prepFun 2 0 : ℤ) - (prepFun 3 0 : ℤ) = -1) ∧
    (data2PairSet.card = 14 ∧ data3PairSet.card = 14) ∧
    (data2PairOp 4 ∈ data2PairSet ∧
     pairOpAct (Equiv.swap (0 : Fin 4) 3) (data2PairOp 4) ∉ data2PairSet) ∧
    (data3PairOp 0 ∈ data3PairSet ∧
     pairOpAct (Equiv.swap (0 : Fin 4) 3) (data3PairOp 0) ∉ data3PairSet) := by
  refine ⟨isCUP_data1FunSet.2, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ 4), by decide⟩,
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ 0), by decide⟩⟩

/-- **Section 8.3, Implication 1**: because `data2PairSet` and `data3PairSet` break $S_4$ symmetry,
No Free Lunch fails on both transformed datasets (`Data2` and `Data3` separate algorithm column
means under both pure step recombination and Figure 9, and significantly shift overall dataset
means in Table 5 / Table 6). -/
theorem implication1_transformed_dataset_nfl_violation :
    (∃ op ∈ data2PairSet, ∃ π : Equiv.Perm (Fin 4), pairOpAct π op ∉ data2PairSet) ∧
    (∃ op ∈ data3PairSet, ∃ π : Equiv.Perm (Fin 4), pairOpAct π op ∉ data3PairSet) ∧
    (∑ r : Fin 14, pureData2Matrix r 0 ≠ ∑ r : Fin 14, pureData2Matrix r 18 ∧
     ∑ r : Fin 14, data2Matrix r 0 ≠ ∑ r : Fin 14, data2Matrix r 18) ∧
    (∑ r : Fin 14, pureData3Matrix r 0 ≠ ∑ r : Fin 14, pureData3Matrix r 18 ∧
     ∑ r : Fin 14, data3Matrix r 0 ≠ ∑ r : Fin 14, data3Matrix r 18) ∧
    (ProbabilityTheory.groupMean obsGroup obsPerf 0 ≠
       ProbabilityTheory.groupMean obsGroup obsPerf 1 ∧
     ProbabilityTheory.groupMean obsGroup obsPerf 0 ≠
       ProbabilityTheory.groupMean obsGroup obsPerf 2) := by
  obtain ⟨_, _, _, ⟨hm2, hn2⟩, ⟨hm3, hn3⟩⟩ := observation1_pair_representation_not_cup
  obtain ⟨_, _, _, ⟨hp20, hp218, hd20, hd218⟩, ⟨hp30, hp318, hd30, hd318⟩⟩ :=
    theorem1_global_nfl_and_recombination_bias
  obtain ⟨_, ⟨hm0, hm1, hm2'⟩, _⟩ := table5_anova_exact
  exact ⟨⟨data2PairOp 4, hm2, Equiv.swap 0 3, hn2⟩,
    ⟨data3PairOp 0, hm3, Equiv.swap 0 3, hn3⟩,
    ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

end BoxplotAndLocalNfl

/-! ### Section 8.4: Higher-Dimensional Budgeted Scaling (`n ∈ {10, 30, 50, 100}`, `m = 4`) -/

section HigherDimMonteCarloScaling

/-- Strongly unbalanced binary function class on `Fin n` in which at least $91\%$ of domain points
share the same output value (`100 * w ≤ 9 * n` or `91 * n ≤ 100 * w`). -/
@[expose] def unbalanced91Class (n : ℕ) : Set (Fin n → Fin 2) :=
  Optimization.weightSymmetricClass (Fin n) (fun w ↦ 100 * w ≤ 9 * n ∨ 91 * n ≤ 100 * w)

/-- Unfolding of `unbalanced91Class`. -/
theorem unbalanced91Class_def (n : ℕ) :
    unbalanced91Class n =
      Optimization.weightSymmetricClass (Fin n)
        (fun w ↦ 100 * w ≤ 9 * n ∨ 91 * n ≤ 100 * w) := rfl

/-- Decidability of membership in `unbalanced91Class n`. -/
instance instDecidableMemUnbalanced91Class (n : ℕ) :
    DecidablePred (· ∈ unbalanced91Class n) :=
  fun f ↦ inferInstanceAs
    (Decidable (100 * Optimization.hammingWeight f ≤ 9 * n ∨
      91 * n ≤ 100 * Optimization.hammingWeight f))

/-- Canonical balanced binary function on `Fin (2 * k)` taking `0` on `{0, ..., k - 1}` and `1` on
`{k, ..., 2k - 1}` (Hamming weight `k`). -/
@[expose] def prefixZeroBalanced (k : ℕ) (x : Fin (2 * k)) : Fin 2 :=
  if x.1 < k then 0 else 1

/-- Pointwise evaluation of `prefixZeroBalanced`. -/
@[simp, grind =]
theorem prefixZeroBalanced_apply (k : ℕ) (x : Fin (2 * k)) :
    prefixZeroBalanced k x = if x.1 < k then 0 else 1 := rfl

private def revFinEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun x := ⟨n - 1 - x.1, by omega⟩
  invFun x := ⟨n - 1 - x.1, by omega⟩
  left_inv x := by ext; simp; omega
  right_inv x := by ext; simp; omega

private def upperHalfEmb (k : ℕ) : Fin k ↪ Fin (2 * k) where
  toFun i := ⟨k + i.1, by omega⟩
  inj' a b h := Fin.ext (by
    have hv : k + a.1 = k + b.1 := congrArg Fin.val h
    omega)

private lemma hammingWeight_prefixZeroBalanced (k : ℕ) :
    Optimization.hammingWeight (prefixZeroBalanced k) = k := by
  rw [Optimization.hammingWeight_apply]
  have hcoe : ∀ i : Fin k, (upperHalfEmb k i).1 = k + i.1 := fun _ ↦ rfl
  have hfilt : (Finset.univ.filter fun x : Fin (2 * k) ↦ prefixZeroBalanced k x = 1) =
      Finset.univ.map (upperHalfEmb k) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, prefixZeroBalanced_apply,
      Fin.isValue, ite_eq_right_iff, zero_ne_one, imp_false, not_lt, Finset.mem_map]
    refine ⟨fun hle ↦ ⟨⟨x.1 - k, by omega⟩, Fin.ext (by simp only [hcoe]; omega)⟩, ?_⟩
    rintro ⟨i, rfl⟩
    rw [hcoe]
    omega
  rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma budgetHitCount_singleton_eq {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {m : ℕ} (hm : m ≤ Fintype.card X)
    (s : Optimization.SamplingPolicy X Y) (f₀ : X → Y) (target : Y) :
    Optimization.budgetHitCount hm s ({f₀} : Set (X → Y)) target =
      if ∃ i : Fin m, Optimization.obsPrefix hm s f₀ i = target then 1 else 0 := by
  rw [Optimization.budgetHitCount_apply]
  by_cases hex : ∃ i : Fin m, Optimization.obsPrefix hm s f₀ i = target
  · have hfilt : (Finset.univ.filter fun f : X → Y ↦
        f ∈ ({f₀} : Set (X → Y)) ∧ ∃ i : Fin m, Optimization.obsPrefix hm s f i = target) =
        {f₀} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hex⟩⟩
    rw [hfilt, Finset.card_singleton]
    simp only [hex, ↓reduceIte]
  · have hfilt : (Finset.univ.filter fun f : X → Y ↦
        f ∈ ({f₀} : Set (X → Y)) ∧ ∃ i : Fin m, Optimization.obsPrefix hm s f i = target) =
        ∅ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff,
        Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      exact hex
    rw [hfilt, Finset.card_empty]
    simp only [hex, ↓reduceIte]

/-- **Section 8.4 — Higher-Dimensional $m = 4$ Budget Scaling (`n ∈ {10, 30, 50, 100}`)**:
For every even dimension $n = 2k$ with $k \ge 4$ (in particular $k \in \{5, 15, 25, 50\}$, i.e.
$n \in \{10, 30, 50, 100\}$) under non-repeating query budget $m = 4$:
1. Across the full balanced class `weightSlice (Fin (2 * k)) k`, the $\ge 91\%$ strongly unbalanced
   class `unbalanced91Class (2 * k)`, the singleton-support class `weightSlice (Fin (2 * k)) 1`,
   and any Hamming-weight-symmetric class `weightSymmetricClass (Fin (2 * k)) P`, `IsCUP` holds and
   `budgetHitCount` is strictly invariant across all non-repeating policies, with exact values
   `Nat.choose (2 * k) k - Nat.choose (2 * k - 4) k` on balanced functions (`246` of `252` at
   $n = 10$) and `4` on singleton-support functions.
2. Conversely, restricting to a non-$S_n$-closed finite Monte Carlo subsample such as the balanced
   singleton `{prefixZeroBalanced k}` violates `IsCUP` and separates two explicit permutation
   algorithms under budget $m = 4$ (`budgetHitCount = 1` vs. `0`). -/
theorem section8_4_higher_dim_budget_scaling (k : ℕ) (hk : 4 ≤ k) :
    let hm : 4 ≤ Fintype.card (Fin (2 * k)) := by rw [Fintype.card_fin]; omega
    (Optimization.IsCUP (Optimization.weightSlice (Fin (2 * k)) k) ∧
     Optimization.IsCUP (unbalanced91Class (2 * k)) ∧
     ∀ s : Optimization.SamplingPolicy (Fin (2 * k)) (Fin 2),
       Optimization.IsNonRepeatingPolicy s →
       Optimization.budgetHitCount hm s (Optimization.weightSlice (Fin (2 * k)) k) 0 =
         Nat.choose (2 * k) k - Nat.choose (2 * k - 4) k ∧
       Optimization.budgetHitCount hm s (Optimization.weightSlice (Fin (2 * k)) 1) 1 = 4 ∧
       Optimization.budgetHitCount hm s (unbalanced91Class (2 * k)) 1 =
         ∑ w ∈ (Finset.range (2 * k + 1)).filter
             (fun w ↦ 100 * w ≤ 9 * (2 * k) ∨ 91 * (2 * k) ≤ 100 * w),
           (Nat.choose (2 * k) w - Nat.choose (2 * k - 4) w)) ∧
    (Nat.choose 10 5 - Nat.choose 6 5 = 246 ∧ Nat.choose 10 5 = 252) ∧
    (prefixZeroBalanced k ∈ Optimization.weightSlice (Fin (2 * k)) k ∧
     ¬ Optimization.IsCUP ({prefixZeroBalanced k} : Set (Fin (2 * k) → Fin 2)) ∧
     ∃ s₁ s₂ : Optimization.SamplingPolicy (Fin (2 * k)) (Fin 2),
       Optimization.IsNonRepeatingPolicy s₁ ∧ Optimization.IsNonRepeatingPolicy s₂ ∧
       Optimization.budgetHitCount hm s₁ ({prefixZeroBalanced k} : Set (Fin (2 * k) → Fin 2)) 0 =
         1 ∧
       Optimization.budgetHitCount hm s₂ ({prefixZeroBalanced k} : Set (Fin (2 * k) → Fin 2)) 0 =
         0) := by
  intro hm
  have hcard : Fintype.card (Fin (2 * k)) = 2 * k := Fintype.card_fin (2 * k)
  refine ⟨⟨Optimization.isCUP_weightSlice (Fin (2 * k)) k,
    Optimization.isCUP_weightSymmetricClass (Fin (2 * k)) _, fun s hs ↦ ?_⟩,
    ⟨by decide, by decide⟩, ?_⟩
  · have hbal := Optimization.budgetHitCount_balanced_eq hcard hm s hs
    rw [show Fintype.card (Fin (2 * k)) / 2 = k by rw [hcard]; omega] at hbal
    have hsing := Optimization.budgetHitCount_singleton_weight_one hm s hs
    have hunb := Optimization.budgetHitCount_weightSymmetricClass_one
      (fun w ↦ 100 * w ≤ 9 * (2 * k) ∨ 91 * (2 * k) ≤ 100 * w) hm s hs
    rw [hcard] at hunb
    exact ⟨hbal, hsing, hunb⟩
  · have hmem : prefixZeroBalanced k ∈ Optimization.weightSlice (Fin (2 * k)) k := by
      rw [Optimization.mem_weightSlice_iff]
      exact hammingWeight_prefixZeroBalanced k
    have : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
    have hnot : ¬ Optimization.IsCUP ({prefixZeroBalanced k} : Set (Fin (2 * k) → Fin 2)) := by
      intro hcup
      let x₀ : Fin (2 * k) := ⟨0, by omega⟩
      let xₖ : Fin (2 * k) := ⟨k, by omega⟩
      have hact : Optimization.domainPermAct (Equiv.swap x₀ xₖ) (prefixZeroBalanced k) =
          prefixZeroBalanced k :=
        Set.mem_singleton_iff.mp (hcup _ (Set.mem_singleton _) (Equiv.swap x₀ xₖ))
      have hv := congrFun hact x₀
      rw [Optimization.domainPermAct_apply, Equiv.swap_apply_left] at hv
      have h1 : prefixZeroBalanced k xₖ = 1 := by simp [xₖ]
      have h0 : prefixZeroBalanced k x₀ = 0 := by simp [x₀]; omega
      rw [h1, h0] at hv
      exact absurd hv (by decide)
    let σ₁ : Fin (Fintype.card (Fin (2 * k))) ≃ Fin (2 * k) := finCongr hcard
    let σ₂ : Fin (Fintype.card (Fin (2 * k))) ≃ Fin (2 * k) := σ₁.trans (revFinEquiv (2 * k))
    refine ⟨hmem, hnot, Optimization.permPolicy σ₁, Optimization.permPolicy σ₂,
      Optimization.isNonRepeatingPolicy_permPolicy σ₁,
      Optimization.isNonRepeatingPolicy_permPolicy σ₂, ?_, ?_⟩
    · have hex : ∃ i : Fin 4,
          Optimization.obsPrefix hm (Optimization.permPolicy σ₁) (prefixZeroBalanced k) i = 0 := by
        refine ⟨⟨0, by decide⟩, ?_⟩
        rw [Optimization.obsPrefix_apply, Optimization.obsValueSeq_permPolicy]
        simp [σ₁, prefixZeroBalanced_apply]
        omega
      rw [budgetHitCount_singleton_eq]
      simp only [hex, ↓reduceIte]
    · have hnex : ¬ ∃ i : Fin 4,
          Optimization.obsPrefix hm (Optimization.permPolicy σ₂) (prefixZeroBalanced k) i = 0 := by
        rintro ⟨i, hi⟩
        rw [Optimization.obsPrefix_apply, Optimization.obsValueSeq_permPolicy] at hi
        have hge : ¬ (2 * k - 1 - i.1 < k) := by have := i.2; omega
        have hval : (prefixZeroBalanced k ∘ σ₂) (Fin.castLE hm i) = 1 := by
          simp [σ₂, σ₁, revFinEquiv, prefixZeroBalanced_apply, hge]
        rw [hval] at hi
        exact absurd hi (by decide)
      rw [budgetHitCount_singleton_eq]
      simp only [hnex, ↓reduceIte]

end HigherDimMonteCarloScaling

end Papers.arxiv_2603_03613
