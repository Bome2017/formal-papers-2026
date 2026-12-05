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

public import PaperLib.Statistics.Clustering.GeneralizedVoronoi
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# External Clustering Metrics, Singleton Atomization, and Tuple-Projection Monotonicity

Contingency tables, row and column marginals, the Hubert–Arabie Adjusted Rand Index (ARI),
empirical partition entropy, conditional partition entropy, homogeneity, completeness, and
V-measure for comparing finite cluster partitions built on `ProbabilityTheory.IsClusterPartition`
and `ProbabilityTheory.clusterFiber`, together with singleton-partition degeneration, the
multi-instance subset restriction, and monotonicity of homogeneity with respect to $k$-feature
prefix projections.

## Main declarations

- `Papers.arxiv_2605_14288.contingencyEntry`, `Papers.arxiv_2605_14288.rowMarginal`,
  `Papers.arxiv_2605_14288.colMarginal`, `Papers.arxiv_2605_14288.rowMarginal_eq_card`,
  `Papers.arxiv_2605_14288.colMarginal_eq_card`,
  `Papers.arxiv_2605_14288.sum_rowMarginal_eq_card`,
  `Papers.arxiv_2605_14288.sum_colMarginal_eq_card`,
  `Papers.arxiv_2605_14288.sum_contingencyEntry_eq_card`: contingency table entries, marginals,
  and partition cardinality identities.
- `Papers.arxiv_2605_14288.pairCount`, `Papers.arxiv_2605_14288.ariIndexSum`,
  `Papers.arxiv_2605_14288.ariExpectedIndex`, `Papers.arxiv_2605_14288.ariMaxIndex`,
  `Papers.arxiv_2605_14288.adjustedRandIndex`,
  `Papers.arxiv_2605_14288.adjustedRandIndex_comm`,
  `Papers.arxiv_2605_14288.sum_pairCount_card_le`,
  `Papers.arxiv_2605_14288.ariMaxIndex_sub_ariExpectedIndex_nonneg`,
  `Papers.arxiv_2605_14288.ariMaxIndex_sub_ariExpectedIndex_pos_iff`,
  `Papers.arxiv_2605_14288.adjustedRandIndex_le_one`,
  `Papers.arxiv_2605_14288.adjustedRandIndex_self`: Hubert–Arabie Adjusted Rand Index, symmetry,
  denominator positivity characterization, upper bound, and perfect self-agreement.
- `Papers.arxiv_2605_14288.adjustedRandIndex_eq_zero_of_card_le_one`,
  `Papers.arxiv_2605_14288.multiInstanceSubset`,
  `Papers.arxiv_2605_14288.isClusterPartition_multiInstanceSubset`: vanishing of ARI on fully
  atomized singleton partitions and restriction to the multi-instance subset of classes of size at
  least two.
- `Papers.arxiv_2605_14288.partitionEntropy`, `Papers.arxiv_2605_14288.condPartitionEntropy`,
  `Papers.arxiv_2605_14288.homogeneity`, `Papers.arxiv_2605_14288.completeness`,
  `Papers.arxiv_2605_14288.vMeasure`,
  `Papers.arxiv_2605_14288.condPartitionEntropy_le_partitionEntropy`,
  `Papers.arxiv_2605_14288.homogeneity_eq_one_iff`,
  `Papers.arxiv_2605_14288.vMeasure_eq_one_iff`: Rosenberg–Hirschberg entropy metrics,
  nonnegativity, conditioning bound, unit-interval bounds, and refinement characterizations.
- `Papers.arxiv_2605_14288.featurePrefix`,
  `Papers.arxiv_2605_14288.homogeneity_clusterFiber_comp_le`,
  `Papers.arxiv_2605_14288.monotone_homogeneity_clusterFiber_featurePrefix`,
  `Papers.arxiv_2605_14288.monotone_homogeneity_image_clusterFiber_featurePrefix`: fiber
  refinement under key projections and monotone growth of homogeneity in the tuple length $k$,
  together with exact 4-point benchmark evaluations.

## Source correspondence (`twists.tex`, `arXiv:2605.14288`)

- `\label{subsec: cluster}` (lines 216–306): `contingencyEntry`, `rowMarginal`, `colMarginal`,
  `pairCount`, `ariIndexSum`, `ariExpectedIndex`, `ariMaxIndex`, `adjustedRandIndex`,
  `partitionEntropy`, `condPartitionEntropy`, `homogeneity`, `completeness`, `vMeasure`, and their
  structural bounds, symmetries, and self-agreement properties.
- `\label{fig:last_first_k_primes}` and `\label{fig:all_stats_clustring}` (Section 3.2, lines
  515–539): `adjustedRandIndex_eq_zero_of_card_le_one`, `multiInstanceSubset`,
  `isClusterPartition_multiInstanceSubset`, `featurePrefix`, `homogeneity_clusterFiber_comp_le`,
  `monotone_homogeneity_clusterFiber_featurePrefix`, and
  `monotone_homogeneity_image_clusterFiber_featurePrefix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14288

/-! ### Section 1: Contingency Tables, Marginals, and Partition Restrictions -/

section ContingencyTable
variable {α ι κ : Type*} [DecidableEq α]

/-- Contingency table entry $n_{ij} = |C_i \cap K_j|$ counting observations shared by class $C_i$
and cluster $K_j$. -/
def contingencyEntry (C : ι → Finset α) (K : κ → Finset α) (i : ι) (j : κ) : ℕ :=
  (C i ∩ K j).card
lemma contingencyEntry_def (C : ι → Finset α) (K : κ → Finset α) :
    contingencyEntry C K = fun i j ↦ (C i ∩ K j).card := by rfl
@[simp, grind =]
lemma contingencyEntry_apply (C : ι → Finset α) (K : κ → Finset α) (i : ι) (j : κ) :
    contingencyEntry C K i j = (C i ∩ K j).card := by rfl

/-- Transpose symmetry $n_{ji}(K, C) = n_{ij}(C, K)$ of the contingency table. -/
theorem contingencyEntry_comm (C : ι → Finset α) (K : κ → Finset α) (i : ι) (j : κ) :
    contingencyEntry K C j i = contingencyEntry C K i j := by
  simp only [contingencyEntry_apply, Finset.inter_comm]

/-- Diagonal contingency entry of a family with itself equals the cluster cardinality. -/
lemma contingencyEntry_self (C : ι → Finset α) (i : ι) :
    contingencyEntry C C i i = (C i).card := by
  simp only [contingencyEntry_apply, Finset.inter_self]

/-- Disjoint clusters have zero contingency entry. -/
lemma contingencyEntry_eq_zero_of_disjoint {C : ι → Finset α} {K : κ → Finset α} {i : ι} {j : κ}
    (h : Disjoint (C i) (K j)) : contingencyEntry C K i j = 0 := by
  simp only [contingencyEntry_apply, Finset.disjoint_iff_inter_eq_empty.mp h, Finset.card_empty]

/-- Each contingency entry is bounded above by the row cluster cardinality. -/
lemma contingencyEntry_le_card_left (C : ι → Finset α) (K : κ → Finset α) (i : ι) (j : κ) :
    contingencyEntry C K i j ≤ (C i).card := Finset.card_le_card Finset.inter_subset_left

/-- Each contingency entry is bounded above by the column cluster cardinality. -/
lemma contingencyEntry_le_card_right (C : ι → Finset α) (K : κ → Finset α) (i : ι) (j : κ) :
    contingencyEntry C K i j ≤ (K j).card := Finset.card_le_card Finset.inter_subset_right

/-- Row marginal $a_i = \sum_{j \in J} n_{ij}$ of a contingency table across column indices $J$. -/
def rowMarginal (J : Finset κ) (C : ι → Finset α) (K : κ → Finset α) (i : ι) : ℕ :=
  ∑ j ∈ J, contingencyEntry C K i j
lemma rowMarginal_def (J : Finset κ) (C : ι → Finset α) (K : κ → Finset α) :
    rowMarginal J C K = fun i ↦ ∑ j ∈ J, contingencyEntry C K i j := by rfl
@[simp, grind =]
lemma rowMarginal_empty (C : ι → Finset α) (K : κ → Finset α) (i : ι) :
    rowMarginal (∅ : Finset κ) C K i = 0 := by simp only [rowMarginal_def, Finset.sum_empty]

/-- Column marginal $b_j = \sum_{i \in I} n_{ij}$ of a contingency table across row indices $I$. -/
def colMarginal (I : Finset ι) (C : ι → Finset α) (K : κ → Finset α) (j : κ) : ℕ :=
  ∑ i ∈ I, contingencyEntry C K i j
lemma colMarginal_def (I : Finset ι) (C : ι → Finset α) (K : κ → Finset α) :
    colMarginal I C K = fun j ↦ ∑ i ∈ I, contingencyEntry C K i j := by rfl
@[simp, grind =]
lemma colMarginal_empty (C : ι → Finset α) (K : κ → Finset α) (j : κ) :
    colMarginal (∅ : Finset ι) C K j = 0 := by simp only [colMarginal_def, Finset.sum_empty]

/-- Transpose identity identifying the column marginal of $(C, K)$ with the row marginal of
$(K, C)$. -/
theorem colMarginal_eq_rowMarginal (I : Finset ι) (C : ι → Finset α) (K : κ → Finset α) (j : κ) :
    colMarginal I C K j = rowMarginal I K C j :=
  Finset.sum_congr rfl fun i _ ↦ (contingencyEntry_comm C K i j).symm

/-- Every contingency entry in row $i$ and column $j \in J$ is bounded by `rowMarginal J C K i`. -/
lemma contingencyEntry_le_rowMarginal {J : Finset κ} (C : ι → Finset α) (K : κ → Finset α) (i : ι)
    {j : κ} (hj : j ∈ J) : contingencyEntry C K i j ≤ rowMarginal J C K i :=
  Finset.single_le_sum (f := fun j' ↦ contingencyEntry C K i j') (fun _ _ ↦ Nat.zero_le _) hj

/-- Every contingency entry in row $i \in I$ and column $j$ is bounded by `colMarginal I C K j`. -/
lemma contingencyEntry_le_colMarginal {I : Finset ι} (C : ι → Finset α) (K : κ → Finset α)
    {i : ι} (hi : i ∈ I) (j : κ) : contingencyEntry C K i j ≤ colMarginal I C K j :=
  Finset.single_le_sum (f := fun i' ↦ contingencyEntry C K i' j) (fun _ _ ↦ Nat.zero_le _) hi

private lemma sum_card_inter_eq_card {S A : Finset α} {J : Finset κ} {K : κ → Finset α}
    (hK : ProbabilityTheory.IsClusterPartition S J K) (hA : A ⊆ S) :
    ∑ j ∈ J, (A ∩ K j).card = A.card := by
  have hdisj : (J : Set κ).PairwiseDisjoint (fun j ↦ A ∩ K j) :=
    fun j₁ hj₁ j₂ hj₂ hne ↦ (hK.disjoint hj₁ hj₂ hne).mono inf_le_right inf_le_right
  rw [← Finset.card_biUnion hdisj, ← Finset.inter_biUnion, hK.biUnion_eq,
    Finset.inter_eq_left.mpr hA]

/-- Intersecting every cluster of a partition of $S$ with a subset $T \subseteq S$ yields a cluster
partition of $T$. -/
theorem isClusterPartition_inter_left {S T : Finset α} {J : Finset κ} {K : κ → Finset α}
    (hK : ProbabilityTheory.IsClusterPartition S J K) (hT : T ⊆ S) :
    ProbabilityTheory.IsClusterPartition T J (fun j ↦ T ∩ K j) := by
  rw [ProbabilityTheory.isClusterPartition_iff]
  refine ⟨?_, fun j₁ hj₁ j₂ hj₂ hne ↦ (hK.disjoint hj₁ hj₂ hne).mono inf_le_right inf_le_right⟩
  rw [← Finset.inter_biUnion, hK.biUnion_eq, Finset.inter_eq_left.mpr hT]

/-- For two cluster partitions $(I, C)$ and $(J, K)$ of $S$, the $i$-th row marginal equals
$|C_i|$ for every $i \in I$. -/
theorem rowMarginal_eq_card {S : Finset α} {I : Finset ι} {J : Finset κ} {C : ι → Finset α}
    {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) {i : ι} (hi : i ∈ I) :
    rowMarginal J C K i = (C i).card := sum_card_inter_eq_card hK (hC.subset hi)

/-- For two cluster partitions $(I, C)$ and $(J, K)$ of $S$, the $j$-th column marginal equals
$|K_j|$ for every $j \in J$. -/
theorem colMarginal_eq_card {S : Finset α} {I : Finset ι} {J : Finset κ} {C : ι → Finset α}
    {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) {j : κ} (hj : j ∈ J) :
    colMarginal I C K j = (K j).card := by
  rw [colMarginal_eq_rowMarginal]; exact rowMarginal_eq_card hK hC hj

/-- The row marginals across $I$ sum to the total sample size $|S|$. -/
theorem sum_rowMarginal_eq_card {S : Finset α} {I : Finset ι} {J : Finset κ} {C : ι → Finset α}
    {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) :
    ∑ i ∈ I, rowMarginal J C K i = S.card := by
  rw [Finset.sum_congr rfl fun i hi ↦ rowMarginal_eq_card hC hK hi]; exact hC.card_sum

/-- The column marginals across $J$ sum to the total sample size $|S|$. -/
theorem sum_colMarginal_eq_card {S : Finset α} {I : Finset ι} {J : Finset κ} {C : ι → Finset α}
    {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) :
    ∑ j ∈ J, colMarginal I C K j = S.card := by
  rw [Finset.sum_congr rfl fun j hj ↦ colMarginal_eq_card hC hK hj]; exact hK.card_sum

/-- All entries of the contingency table across $I \times J$ sum to the total sample size $|S|$. -/
theorem sum_contingencyEntry_eq_card {S : Finset α} {I : Finset ι} {J : Finset κ}
    {C : ι → Finset α} {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) :
    ∑ i ∈ I, ∑ j ∈ J, contingencyEntry C K i j = S.card := sum_rowMarginal_eq_card hC hK

end ContingencyTable

/-! ### Section 2: Pair Counts and Sum-of-Pairs Identities -/

section PairCount

/-- Real-valued unordered pair count $\binom{m}{2}$ of a finite set of cardinality $m$. -/
def pairCount (m : ℕ) : ℝ := (Nat.choose m 2 : ℝ)
lemma pairCount_def (m : ℕ) : pairCount m = (Nat.choose m 2 : ℝ) := by rfl
@[simp, grind =] lemma pairCount_zero : pairCount 0 = 0 := by simp [pairCount_def]
@[simp, grind =] lemma pairCount_one : pairCount 1 = 0 := by simp [pairCount_def]
@[simp, grind =] lemma pairCount_two : pairCount 2 = 1 := by simp [pairCount_def]

/-- Polynomial identity $\binom{m}{2} = m(m - 1) / 2$ over $\mathbb{R}$, valid for all $m \in
\mathbb{N}$ including $m = 0$. -/
theorem pairCount_eq_mul_sub_one_div_two (m : ℕ) :
    pairCount m = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pairCount_def, show Nat.choose (n + 1) 2 = Nat.choose n 1 + Nat.choose n 2 from
      Nat.choose_succ_succ n 1, Nat.choose_one_right, Nat.cast_add, ← pairCount_def, ih]
    push_cast; ring

/-- Unordered pair counts are nonnegative. -/
lemma pairCount_nonneg (m : ℕ) : 0 ≤ pairCount m := Nat.cast_nonneg _

/-- `pairCount m = 0` holds if and only if $m \le 1$. -/
theorem pairCount_eq_zero_iff (m : ℕ) : pairCount m = 0 ↔ m ≤ 1 := by
  rw [pairCount_def, Nat.cast_eq_zero, Nat.choose_eq_zero_iff]; omega

/-- `0 < pairCount m` holds if and only if $2 \le m$. -/
theorem pairCount_pos_iff (m : ℕ) : 0 < pairCount m ↔ 2 ≤ m := by
  refine ⟨fun h ↦ ?_, fun h ↦ lt_of_le_of_ne (pairCount_nonneg m)
    (Ne.symm ((pairCount_eq_zero_iff m).not.mpr (by omega)))⟩
  by_contra hle
  linarith [(pairCount_eq_zero_iff m).mpr (by omega)]

/-- `pairCount` is monotone on $\mathbb{N}$. -/
lemma pairCount_mono : Monotone pairCount := fun _ _ h ↦ Nat.cast_le.mpr (Nat.choose_mono 2 h)

/-- The sum of within-cluster pair counts vanishes if and only if every cluster has size at most
one. -/
theorem sum_pairCount_card_eq_zero_iff {α ι : Type*} (I : Finset ι) (C : ι → Finset α) :
    ∑ i ∈ I, pairCount (C i).card = 0 ↔ ∀ i ∈ I, (C i).card ≤ 1 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ pairCount_nonneg (C i).card]
  exact forall₂_congr fun i _ ↦ pairCount_eq_zero_iff (C i).card

private lemma pairCount_sum_sub_sum_pairCount {ι : Type*} (I : Finset ι) (f : ι → ℕ) :
    pairCount (∑ i ∈ I, f i) - ∑ i ∈ I, pairCount (f i) =
      (1 / 2 : ℝ) * ∑ i ∈ I, (f i : ℝ) * ((∑ j ∈ I, (f j : ℝ)) - (f i : ℝ)) := by
  let M : ℝ := ∑ j ∈ I, (f j : ℝ)
  have hcast : ((∑ i ∈ I, f i : ℕ) : ℝ) = M := Nat.cast_sum I f
  rw [pairCount_eq_mul_sub_one_div_two, hcast,
    show M * (M - 1) / 2 = ∑ i ∈ I, (f i : ℝ) * (M - 1) / 2 by
      rw [← Finset.sum_div, ← Finset.sum_mul],
    Finset.sum_congr rfl fun i _ ↦ pairCount_eq_mul_sub_one_div_two (f i),
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_pairCount_le_pairCount_sum {ι : Type*} (I : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ I, pairCount (f i) ≤ pairCount (∑ i ∈ I, f i) := by
  have h := pairCount_sum_sub_sum_pairCount I f
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ i ∈ I, (f i : ℝ) * ((∑ j ∈ I, (f j : ℝ)) - (f i : ℝ)) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i hi ↦ mul_nonneg (Nat.cast_nonneg _) ?_)
    have hle : (f i : ℝ) ≤ ∑ j ∈ I, (f j : ℝ) := by
      exact_mod_cast Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    linarith
  linarith

private lemma sum_pairCount_eq_pairCount_sum_iff {ι : Type*} (I : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ I, pairCount (f i) = pairCount (∑ i ∈ I, f i) ↔
      ∀ i ∈ I, f i = 0 ∨ f i = ∑ j ∈ I, f j := by
  have hid := pairCount_sum_sub_sum_pairCount I f
  have hterm_nn : ∀ i ∈ I, 0 ≤ (f i : ℝ) * ((∑ j ∈ I, (f j : ℝ)) - (f i : ℝ)) := fun i hi ↦ by
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    have hle : (f i : ℝ) ≤ ∑ j ∈ I, (f j : ℝ) := by
      exact_mod_cast Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    linarith
  have hiff : ∑ i ∈ I, pairCount (f i) = pairCount (∑ i ∈ I, f i) ↔
      ∑ i ∈ I, (f i : ℝ) * ((∑ j ∈ I, (f j : ℝ)) - (f i : ℝ)) = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hiff, Finset.sum_eq_zero_iff_of_nonneg hterm_nn]
  refine forall₂_congr fun i _ ↦ ?_
  rw [mul_eq_zero, sub_eq_zero, ← Nat.cast_sum, Nat.cast_eq_zero, Nat.cast_inj]
  exact or_congr_right eq_comm

end PairCount

/-! ### Section 3: Hubert–Arabie Adjusted Rand Index and Multi-Instance Subset -/

section AdjustedRandIndex
variable {α ι κ : Type*} [DecidableEq α]

/-- Sum of within-cell pair counts $\sum_{i \in I} \sum_{j \in J} \binom{n_{ij}}{2}$ of a
contingency table. -/
def ariIndexSum (I : Finset ι) (J : Finset κ) (C : ι → Finset α) (K : κ → Finset α) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ J, pairCount (contingencyEntry C K i j)
lemma ariIndexSum_def (I : Finset ι) (J : Finset κ) (C : ι → Finset α) (K : κ → Finset α) :
    ariIndexSum I J C K = ∑ i ∈ I, ∑ j ∈ J, pairCount (contingencyEntry C K i j) := by rfl

/-- Expected pair-agreement index $\bigl(\sum_{i \in I} \binom{a_i}{2}\bigr)
\bigl(\sum_{j \in J} \binom{b_j}{2}\bigr) / \binom{|S|}{2}$ under the hypergeometric permutation
null model. -/
noncomputable def ariExpectedIndex (S : Finset α) (I : Finset ι) (J : Finset κ)
    (C : ι → Finset α) (K : κ → Finset α) : ℝ :=
  (∑ i ∈ I, pairCount (rowMarginal J C K i)) * (∑ j ∈ J, pairCount (colMarginal I C K j)) /
    pairCount S.card
lemma ariExpectedIndex_def (S : Finset α) (I : Finset ι) (J : Finset κ) (C : ι → Finset α)
    (K : κ → Finset α) :
    ariExpectedIndex S I J C K =
      (∑ i ∈ I, pairCount (rowMarginal J C K i)) * (∑ j ∈ J, pairCount (colMarginal I C K j)) /
        pairCount S.card := by rfl

/-- Arithmetic-mean maximum pair index $\frac{1}{2}\bigl(\sum_{i \in I} \binom{a_i}{2} +
\sum_{j \in J} \binom{b_j}{2}\bigr)$ in the Hubert–Arabie normalization. -/
noncomputable def ariMaxIndex (I : Finset ι) (J : Finset κ) (C : ι → Finset α)
    (K : κ → Finset α) : ℝ :=
  (1 / 2 : ℝ) *
    ((∑ i ∈ I, pairCount (rowMarginal J C K i)) + (∑ j ∈ J, pairCount (colMarginal I C K j)))
lemma ariMaxIndex_def (I : Finset ι) (J : Finset κ) (C : ι → Finset α) (K : κ → Finset α) :
    ariMaxIndex I J C K = (1 / 2 : ℝ) * ((∑ i ∈ I, pairCount (rowMarginal J C K i)) +
      (∑ j ∈ J, pairCount (colMarginal I C K j))) := by
  rfl

/-- Hubert–Arabie Adjusted Rand Index comparing partitions $(I, C)$ and $(J, K)$ of $S$:
$(\mathrm{Index} - \mathrm{ExpectedIndex}) / (\mathrm{MaxIndex} - \mathrm{ExpectedIndex})$. -/
noncomputable def adjustedRandIndex (S : Finset α) (I : Finset ι) (J : Finset κ)
    (C : ι → Finset α) (K : κ → Finset α) : ℝ :=
  (ariIndexSum I J C K - ariExpectedIndex S I J C K) /
    (ariMaxIndex I J C K - ariExpectedIndex S I J C K)
lemma adjustedRandIndex_def (S : Finset α) (I : Finset ι) (J : Finset κ) (C : ι → Finset α)
    (K : κ → Finset α) :
    adjustedRandIndex S I J C K =
      (ariIndexSum I J C K - ariExpectedIndex S I J C K) /
        (ariMaxIndex I J C K - ariExpectedIndex S I J C K) := by rfl

/-- Expanded contingency-table formula for `adjustedRandIndex`. -/
theorem adjustedRandIndex_eq_formula (S : Finset α) (I : Finset ι) (J : Finset κ)
    (C : ι → Finset α) (K : κ → Finset α) :
    adjustedRandIndex S I J C K =
      ((∑ i ∈ I, ∑ j ∈ J, pairCount (contingencyEntry C K i j)) -
        (∑ i ∈ I, pairCount (rowMarginal J C K i)) *
          (∑ j ∈ J, pairCount (colMarginal I C K j)) / pairCount S.card) /
      ((1 / 2 : ℝ) * ((∑ i ∈ I, pairCount (rowMarginal J C K i)) +
          (∑ j ∈ J, pairCount (colMarginal I C K j))) -
        (∑ i ∈ I, pairCount (rowMarginal J C K i)) *
          (∑ j ∈ J, pairCount (colMarginal I C K j)) / pairCount S.card) := by rfl

/-- Symmetry of `ariIndexSum` under swapping the two partitions. -/
theorem ariIndexSum_comm (I : Finset ι) (J : Finset κ) (C : ι → Finset α) (K : κ → Finset α) :
    ariIndexSum I J C K = ariIndexSum J I K C := by
  rw [ariIndexSum_def, ariIndexSum_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [contingencyEntry_comm]

/-- Symmetry of `ariExpectedIndex` under swapping the two partitions. -/
theorem ariExpectedIndex_comm (S : Finset α) (I : Finset ι) (J : Finset κ) (C : ι → Finset α)
    (K : κ → Finset α) : ariExpectedIndex S I J C K = ariExpectedIndex S J I K C := by
  simp only [ariExpectedIndex_def, colMarginal_eq_rowMarginal]; ring

/-- Symmetry of `ariMaxIndex` under swapping the two partitions. -/
theorem ariMaxIndex_comm (I : Finset ι) (J : Finset κ) (C : ι → Finset α) (K : κ → Finset α) :
    ariMaxIndex I J C K = ariMaxIndex J I K C := by
  simp only [ariMaxIndex_def, colMarginal_eq_rowMarginal]; ring

/-- The Hubert–Arabie Adjusted Rand Index is symmetric in its two partition arguments. -/
theorem adjustedRandIndex_comm (S : Finset α) (I : Finset ι) (J : Finset κ) (C : ι → Finset α)
    (K : κ → Finset α) : adjustedRandIndex S I J C K = adjustedRandIndex S J I K C := by
  rw [adjustedRandIndex_def, adjustedRandIndex_def, ariIndexSum_comm, ariExpectedIndex_comm,
    ariMaxIndex_comm]

/-- For any cluster partition $(I, C)$ of $S$, the sum of within-cluster pair counts never exceeds
the total pair count $\binom{|S|}{2}$. -/
theorem sum_pairCount_card_le {S : Finset α} {I : Finset ι} {C : ι → Finset α}
    (hC : ProbabilityTheory.IsClusterPartition S I C) :
    ∑ i ∈ I, pairCount (C i).card ≤ pairCount S.card := by
  rw [← hC.card_sum]; exact sum_pairCount_le_pairCount_sum I fun i ↦ (C i).card

/-- On a nonempty dataset $S$, a cluster partition $(I, C)$ achieves the maximal pair sum
$\binom{|S|}{2}$ if and only if some single cluster $C_i$ ($i \in I$) equals all of $S$. -/
theorem sum_pairCount_card_eq_iff_exists_eq {S : Finset α} {I : Finset ι} {C : ι → Finset α}
    (hC : ProbabilityTheory.IsClusterPartition S I C) (hS : S.Nonempty) :
    ∑ i ∈ I, pairCount (C i).card = pairCount S.card ↔ ∃ i ∈ I, C i = S := by
  rw [← hC.card_sum, sum_pairCount_eq_pairCount_sum_iff, hC.card_sum]
  constructor
  · intro h
    by_contra hno
    push Not at hno
    have hall0 : ∀ i ∈ I, (C i).card = 0 := fun i hi ↦ by
      rcases h i hi with h0 | hfull
      · exact h0
      · exact absurd (Finset.eq_of_subset_of_card_le (hC.subset hi) hfull.ge) (hno i hi)
    exact hS.card_ne_zero (by rw [← hC.card_sum, Finset.sum_eq_zero hall0])
  · rintro ⟨i₀, hi₀, rfl⟩ i hi
    by_cases h : i = i₀
    · right; subst h; rfl
    · left
      have hempty : C i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        Finset.disjoint_left.mp (hC.disjoint hi hi₀ h) hx (hC.subset hi hx)
      rw [hempty, Finset.card_empty]

/-- For any contingency table, `ariIndexSum` is bounded above by the row-marginal pair sum. -/
lemma ariIndexSum_le_sum_rowMarginal (I : Finset ι) (J : Finset κ) (C : ι → Finset α)
    (K : κ → Finset α) : ariIndexSum I J C K ≤ ∑ i ∈ I, pairCount (rowMarginal J C K i) :=
  Finset.sum_le_sum fun i _ ↦ sum_pairCount_le_pairCount_sum J (contingencyEntry C K i)

/-- For any contingency table, `ariIndexSum` is bounded above by `ariMaxIndex`. -/
theorem ariIndexSum_le_ariMaxIndex (I : Finset ι) (J : Finset κ) (C : ι → Finset α)
    (K : κ → Finset α) : ariIndexSum I J C K ≤ ariMaxIndex I J C K := by
  have h1 := ariIndexSum_le_sum_rowMarginal I J C K
  have h2 : ariIndexSum I J C K ≤ ∑ j ∈ J, pairCount (colMarginal I C K j) := by
    rw [ariIndexSum_comm]
    simpa only [colMarginal_eq_rowMarginal] using ariIndexSum_le_sum_rowMarginal J I K C
  rw [ariMaxIndex_def]; linarith

private lemma ariDenom_eq_weighted_sum {S : Finset α} {I : Finset ι} {J : Finset κ}
    {C : ι → Finset α} {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) (hS : 2 ≤ S.card) :
    ariMaxIndex I J C K - ariExpectedIndex S I J C K =
      ((∑ i ∈ I, pairCount (C i).card) * (pairCount S.card - ∑ j ∈ J, pairCount (K j).card) +
        (∑ j ∈ J, pairCount (K j).card) * (pairCount S.card - ∑ i ∈ I, pairCount (C i).card)) /
        (2 * pairCount S.card) := by
  have hN : pairCount S.card ≠ 0 := ne_of_gt ((pairCount_pos_iff S.card).mpr hS)
  have hrow : ∑ i ∈ I, pairCount (rowMarginal J C K i) = ∑ i ∈ I, pairCount (C i).card :=
    Finset.sum_congr rfl fun i hi ↦ by rw [rowMarginal_eq_card hC hK hi]
  have hcol : ∑ j ∈ J, pairCount (colMarginal I C K j) = ∑ j ∈ J, pairCount (K j).card :=
    Finset.sum_congr rfl fun j hj ↦ by rw [colMarginal_eq_card hC hK hj]
  rw [ariMaxIndex_def, ariExpectedIndex_def, hrow, hcol]; field_simp [hN]; ring

/-- When $2 \le |S|$, the Hubert–Arabie denominator $\mathrm{MaxIndex} - \mathrm{ExpectedIndex}$
is nonnegative for all cluster partitions $(I, C)$ and $(J, K)$ of $S$. -/
theorem ariMaxIndex_sub_ariExpectedIndex_nonneg {S : Finset α} {I : Finset ι} {J : Finset κ}
    {C : ι → Finset α} {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) (hS : 2 ≤ S.card) :
    0 ≤ ariMaxIndex I J C K - ariExpectedIndex S I J C K := by
  rw [ariDenom_eq_weighted_sum hC hK hS]
  have hN : 0 < pairCount S.card := (pairCount_pos_iff S.card).mpr hS
  have hP0 : 0 ≤ ∑ i ∈ I, pairCount (C i).card := Finset.sum_nonneg fun _ _ ↦ pairCount_nonneg _
  have hQ0 : 0 ≤ ∑ j ∈ J, pairCount (K j).card := Finset.sum_nonneg fun _ _ ↦ pairCount_nonneg _
  have hPN := sum_pairCount_card_le hC
  have hQN := sum_pairCount_card_le hK
  exact div_nonneg (add_nonneg (mul_nonneg hP0 (by linarith)) (mul_nonneg hQ0 (by linarith)))
    (by linarith)

/-- When $2 \le |S|$, the Hubert–Arabie denominator is strictly positive if and only if the two
partitions are neither both completely atomized into clusters of size $\le 1$ nor both concentrated
into a single cluster equal to $S$. -/
theorem ariMaxIndex_sub_ariExpectedIndex_pos_iff {S : Finset α} {I : Finset ι} {J : Finset κ}
    {C : ι → Finset α} {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) (hS : 2 ≤ S.card) :
    0 < ariMaxIndex I J C K - ariExpectedIndex S I J C K ↔
      ¬ (((∀ i ∈ I, (C i).card ≤ 1) ∧ ∀ j ∈ J, (K j).card ≤ 1) ∨
        ((∃ i ∈ I, C i = S) ∧ ∃ j ∈ J, K j = S)) := by
  have hnn := ariMaxIndex_sub_ariExpectedIndex_nonneg hC hK hS
  have hpos_iff : 0 < ariMaxIndex I J C K - ariExpectedIndex S I J C K ↔
      ariMaxIndex I J C K - ariExpectedIndex S I J C K ≠ 0 :=
    ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne hnn h.symm⟩
  rw [hpos_iff, Ne]
  refine not_congr ?_
  have hN : 0 < pairCount S.card := (pairCount_pos_iff S.card).mpr hS
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let P := ∑ i ∈ I, pairCount (C i).card
  let Q := ∑ j ∈ J, pairCount (K j).card
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ ↦ pairCount_nonneg _
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ pairCount_nonneg _
  have hPN : P ≤ pairCount S.card := sum_pairCount_card_le hC
  have hQN : Q ≤ pairCount S.card := sum_pairCount_card_le hK
  rw [ariDenom_eq_weighted_sum hC hK hS, div_eq_zero_iff,
    or_iff_left (by linarith : (2 * pairCount S.card) ≠ 0),
    ← sum_pairCount_card_eq_zero_iff I C, ← sum_pairCount_card_eq_zero_iff J K,
    ← sum_pairCount_card_eq_iff_exists_eq hC hSne,
    ← sum_pairCount_card_eq_iff_exists_eq hK hSne]
  change P * (pairCount S.card - Q) + Q * (pairCount S.card - P) = 0 ↔
    (P = 0 ∧ Q = 0) ∨ (P = pairCount S.card ∧ Q = pairCount S.card)
  constructor
  · intro hsum
    have h1 : P * (pairCount S.card - Q) = 0 := by
      nlinarith [mul_nonneg hP0 (sub_nonneg.mpr hQN), mul_nonneg hQ0 (sub_nonneg.mpr hPN)]
    have h2 : Q * (pairCount S.card - P) = 0 := by
      nlinarith [mul_nonneg hP0 (sub_nonneg.mpr hQN), mul_nonneg hQ0 (sub_nonneg.mpr hPN)]
    rcases mul_eq_zero.mp h1 with hP | hQeq
    · left; refine ⟨hP, ?_⟩
      rcases mul_eq_zero.mp h2 with hQ | hNP <;> linarith
    · right
      have hQ : Q = pairCount S.card := by linarith
      refine ⟨?_, hQ⟩
      rcases mul_eq_zero.mp h2 with hQz | hNP <;> linarith
  · rintro (⟨hP, hQ⟩ | ⟨hP, hQ⟩) <;> rw [hP, hQ] <;> ring

/-- Whenever $2 \le |S|$ and the Hubert–Arabie denominator is nonzero, `adjustedRandIndex` is at
most $1$. -/
theorem adjustedRandIndex_le_one {S : Finset α} {I : Finset ι} {J : Finset κ}
    {C : ι → Finset α} {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) (hS : 2 ≤ S.card)
    (hden : ariMaxIndex I J C K ≠ ariExpectedIndex S I J C K) :
    adjustedRandIndex S I J C K ≤ 1 := by
  have hpos : 0 < ariMaxIndex I J C K - ariExpectedIndex S I J C K :=
    lt_of_le_of_ne (ariMaxIndex_sub_ariExpectedIndex_nonneg hC hK hS) (sub_ne_zero.mpr hden).symm
  rw [adjustedRandIndex_def, div_le_one hpos]
  linarith [ariIndexSum_le_ariMaxIndex I J C K]

/-- **Perfect self-agreement of ARI**: for any non-trivial cluster partition $(I, C)$ of $S$ (having
at least one cluster of size $\ge 2$ and no single cluster equal to $S$),
`adjustedRandIndex S I I C C = 1`. -/
theorem adjustedRandIndex_self {S : Finset α} {I : Finset ι} {C : ι → Finset α}
    (hC : ProbabilityTheory.IsClusterPartition S I C) (h2 : ∃ i ∈ I, 2 ≤ (C i).card)
    (hneS : ∀ i ∈ I, C i ≠ S) : adjustedRandIndex S I I C C = 1 := by
  classical
  obtain ⟨i₀, hi₀, hcard₀⟩ := h2
  have hS : 2 ≤ S.card := le_trans hcard₀ (Finset.card_le_card (hC.subset hi₀))
  have hdiag : ariIndexSum I I C C = ∑ i ∈ I, pairCount (C i).card := by
    rw [ariIndexSum_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [contingencyEntry_self]
    · intro i' hi' hne
      rw [contingencyEntry_eq_zero_of_disjoint (hC.disjoint hi hi' hne.symm), pairCount_zero]
    · intro hni; exact absurd hi hni
  have hrow : ∑ i ∈ I, pairCount (rowMarginal I C C i) = ∑ i ∈ I, pairCount (C i).card :=
    Finset.sum_congr rfl fun i hi ↦ by rw [rowMarginal_eq_card hC hC hi]
  have hcol : ∑ i ∈ I, pairCount (colMarginal I C C i) = ∑ i ∈ I, pairCount (C i).card :=
    Finset.sum_congr rfl fun i hi ↦ by rw [colMarginal_eq_card hC hC hi]
  have hmax : ariMaxIndex I I C C = ∑ i ∈ I, pairCount (C i).card := by
    rw [ariMaxIndex_def, hrow, hcol]; ring
  have hpos : 0 < ariMaxIndex I I C C - ariExpectedIndex S I I C C := by
    rw [ariMaxIndex_sub_ariExpectedIndex_pos_iff hC hC hS]
    rintro (⟨hall1, _⟩ | ⟨⟨i, hi, hiS⟩, _⟩)
    · have := hall1 i₀ hi₀; omega
    · exact hneS i hi hiS
  rw [adjustedRandIndex_def, hdiag, ← hmax]
  exact div_self (ne_of_gt hpos)

/-- **Singleton atomization theorem**: if every true class $C_i$ ($i \in I$) has size at most $1$,
both `ariIndexSum` and `ariExpectedIndex` vanish and `adjustedRandIndex S I J C K = 0` against
every partition $(J, K)$ of $S$. -/
theorem adjustedRandIndex_eq_zero_of_card_le_one {S : Finset α} {I : Finset ι} {J : Finset κ}
    {C : ι → Finset α} {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) (hsingle : ∀ i ∈ I, (C i).card ≤ 1) :
    adjustedRandIndex S I J C K = 0 := by
  have hidx : ariIndexSum I J C K = 0 := by
    rw [ariIndexSum_def]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    exact (pairCount_eq_zero_iff _).mpr (le_trans (contingencyEntry_le_card_left C K i j)
      (hsingle i hi))
  have hexp : ariExpectedIndex S I J C K = 0 := by
    rw [ariExpectedIndex_def]
    have hrow0 : ∑ i ∈ I, pairCount (rowMarginal J C K i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [rowMarginal_eq_card hC hK hi, pairCount_eq_zero_iff]; exact hsingle i hi
    rw [hrow0, zero_mul, zero_div]
  rw [adjustedRandIndex_def, hidx, hexp, sub_zero, zero_div]

/-- On a fully atomized singleton true partition, whenever a predicted partition $(J, K)$ merges at
least two elements into a common cluster, the Hubert–Arabie denominator is strictly positive, so
`adjustedRandIndex = 0` holds with a non-vanishing denominator. -/
theorem ariMaxIndex_sub_ariExpectedIndex_pos_of_singleton_collision {S : Finset α} {I : Finset ι}
    {J : Finset κ} {C : ι → Finset α} {K : κ → Finset α}
    (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) (hsingle : ∀ i ∈ I, (C i).card ≤ 1)
    (hcoll : ∃ j ∈ J, 2 ≤ (K j).card) :
    0 < ariMaxIndex I J C K - ariExpectedIndex S I J C K := by
  obtain ⟨j₀, hj₀, hcard₀⟩ := hcoll
  have hS : 2 ≤ S.card := le_trans hcard₀ (Finset.card_le_card (hK.subset hj₀))
  rw [ariMaxIndex_sub_ariExpectedIndex_pos_iff hC hK hS]
  rintro (⟨_, hallK⟩ | ⟨⟨i, hi, hiS⟩, _⟩)
  · have := hallK j₀ hj₀; omega
  · have hle1 := hsingle i hi; rw [hiS] at hle1; omega

/-- Multi-instance subset $\bigcup_{i \in I,\, |C_i| \ge 2} C_i$ retaining all elements whose true
class contains at least two elements. -/
def multiInstanceSubset (I : Finset ι) (C : ι → Finset α) : Finset α :=
  I.biUnion fun i ↦ if 2 ≤ (C i).card then C i else ∅
lemma multiInstanceSubset_def (I : Finset ι) (C : ι → Finset α) :
    multiInstanceSubset I C = I.biUnion fun i ↦ if 2 ≤ (C i).card then C i else ∅ := by rfl

@[simp, grind =]
lemma mem_multiInstanceSubset_iff (I : Finset ι) (C : ι → Finset α) (x : α) :
    x ∈ multiInstanceSubset I C ↔ ∃ i ∈ I, 2 ≤ (C i).card ∧ x ∈ C i := by
  rw [multiInstanceSubset_def, Finset.mem_biUnion]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  split_ifs with h
  · exact ⟨fun hx ↦ ⟨h, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
  · simp [h]

/-- `multiInstanceSubset` equals the union of $C_i$ over the filtered index set
$\{i \in I : 2 \le |C_i|\}$. -/
lemma multiInstanceSubset_eq_filter_biUnion (I : Finset ι) (C : ι → Finset α) :
    multiInstanceSubset I C = (I.filter fun i ↦ 2 ≤ (C i).card).biUnion C := by
  ext x; simp only [mem_multiInstanceSubset_iff, Finset.mem_biUnion, Finset.mem_filter, and_assoc]

/-- For any cluster partition $(I, C)$ of $S$, `multiInstanceSubset I C` is a subset of $S$. -/
lemma multiInstanceSubset_subset {S : Finset α} {I : Finset ι} {C : ι → Finset α}
    (hC : ProbabilityTheory.IsClusterPartition S I C) : multiInstanceSubset I C ⊆ S := by
  intro x hx
  obtain ⟨i, hi, _, hxC⟩ := (mem_multiInstanceSubset_iff I C x).mp hx
  exact hC.subset hi hxC

/-- Restricting $(I, C)$ to indices $\{i \in I : 2 \le |C_i|\}$ yields a valid
`ProbabilityTheory.IsClusterPartition` of `multiInstanceSubset I C` in which every retained class
has cardinality at least $2$. -/
theorem isClusterPartition_multiInstanceSubset {S : Finset α} {I : Finset ι} {C : ι → Finset α}
    (hC : ProbabilityTheory.IsClusterPartition S I C) :
    ProbabilityTheory.IsClusterPartition (multiInstanceSubset I C)
      (I.filter fun i ↦ 2 ≤ (C i).card) C := by
  rw [ProbabilityTheory.isClusterPartition_iff]
  exact ⟨(multiInstanceSubset_eq_filter_biUnion I C).symm,
    hC.pairwiseDisjoint.subset fun _ hi ↦ (Finset.mem_filter.mp hi).1⟩

end AdjustedRandIndex

section MultiInstanceFilter

/-- Every retained class index in `I.filter (fun i ↦ 2 ≤ (C i).card)` has cluster cardinality at
least $2$. -/
theorem card_ge_two_of_mem_multiInstance_filter {α ι : Type*} {I : Finset ι} {C : ι → Finset α}
    {i : ι} (hi : i ∈ I.filter fun i ↦ 2 ≤ (C i).card) : 2 ≤ (C i).card :=
  (Finset.mem_filter.mp hi).2

end MultiInstanceFilter

/-! ### Section 4: Partition Entropy, Conditional Entropy, Homogeneity, Completeness, V-Measure -/

section LogRatioTerm

private noncomputable def logRatioTerm (c b n : ℕ) : ℝ :=
  if c = 0 ∨ b = 0 ∨ n = 0 then 0
  else -(((c : ℝ) / (n : ℝ)) * Real.log ((c : ℝ) / (b : ℝ)))
@[simp] private lemma logRatioTerm_zero_left (b n : ℕ) : logRatioTerm 0 b n = 0 := by
  simp [logRatioTerm]
@[simp] private lemma logRatioTerm_zero_mid (c n : ℕ) : logRatioTerm c 0 n = 0 := by
  simp [logRatioTerm]
@[simp] private lemma logRatioTerm_zero_right (c b : ℕ) : logRatioTerm c b 0 = 0 := by
  simp [logRatioTerm]
@[simp] private lemma logRatioTerm_self (c n : ℕ) : logRatioTerm c c n = 0 := by
  unfold logRatioTerm
  split_ifs with h
  · rfl
  · push Not at h; rw [div_self (Nat.cast_ne_zero.mpr h.1), Real.log_one, mul_zero, neg_zero]

private lemma logRatioTerm_nonneg {c b : ℕ} (hcb : c ≤ b) (n : ℕ) : 0 ≤ logRatioTerm c b n := by
  unfold logRatioTerm; split_ifs with h
  · exact le_rfl
  · push Not at h
    have hc : 0 < (c : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.1)
    have hb : 0 < (b : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.2.1)
    have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.2.2)
    have hle1 : (c : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hb).mpr (Nat.cast_le.mpr hcb)
    have hlog := Real.log_nonpos (div_nonneg hc.le hb.le) hle1
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hc.le hn.le) hlog)

private lemma logRatioTerm_eq_zero_iff {c b n : ℕ} (hcb : c ≤ b) (hn : n ≠ 0) :
    logRatioTerm c b n = 0 ↔ c = 0 ∨ c = b := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ logRatioTerm_zero_left b n)
    (fun h ↦ h ▸ logRatioTerm_self c n)⟩
  by_cases hc0 : c = 0
  · exact Or.inl hc0
  · right
    have hb0 : b ≠ 0 := by omega
    unfold logRatioTerm at h0
    split_ifs at h0 with hcond
    · exfalso; tauto
    · have hcn : (c : ℝ) / (n : ℝ) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr hc0) (Nat.cast_ne_zero.mpr hn)
      have hlog : Real.log ((c : ℝ) / (b : ℝ)) = 0 :=
        (mul_eq_zero.mp (neg_eq_zero.mp h0)).resolve_left hcn
      have hpos : 0 < (c : ℝ) / (b : ℝ) :=
        div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0))
          (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0))
      rcases Real.log_eq_zero.mp hlog with hratio | hratio | hratio
      · linarith
      · exact Nat.cast_inj.mp ((div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hb0)).mp hratio)
      · linarith

private lemma mul_logRatioTerm_eq {c b m n : ℕ} (hm : m ≠ 0) :
    ((m : ℝ) / (n : ℝ)) * logRatioTerm c b m = logRatioTerm c b n := by
  by_cases hn : n = 0
  · subst hn; simp
  · by_cases hcb : c = 0 ∨ b = 0
    · rcases hcb with rfl | rfl <;> simp
    · unfold logRatioTerm
      split_ifs with h1 h2
      · exfalso; tauto
      · exfalso; tauto
      · exfalso; tauto
      · have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
        field_simp [hmR]

private noncomputable def margCellTerm (c a n : ℕ) : ℝ :=
  if a = 0 ∨ n = 0 then 0 else -(((c : ℝ) / (n : ℝ)) * Real.log ((a : ℝ) / (n : ℝ)))

private lemma sum_margCellTerm_eq_logRatioTerm {κ : Type*} (J : Finset κ) (c : κ → ℕ) (n : ℕ) :
    ∑ j ∈ J, margCellTerm (c j) (∑ j' ∈ J, c j') n = logRatioTerm (∑ j' ∈ J, c j') n n := by
  unfold margCellTerm logRatioTerm
  by_cases ha : (∑ j' ∈ J, c j') = 0
  · simp [ha]
  · by_cases hn : n = 0
    · simp [hn]
    · simp only [ha, hn, or_self, ↓reduceIte]
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_div, Nat.cast_sum]

private lemma logRatioTerm_sub_margCellTerm_le {c a b n : ℕ} (hca : c ≤ a) (hcb : c ≤ b)
    (hn : n ≠ 0) :
    logRatioTerm c b n - margCellTerm c a n ≤
      ((a : ℝ) * (b : ℝ)) / (n : ℝ) ^ 2 - (c : ℝ) / (n : ℝ) := by
  by_cases hc : c = 0
  · subst hc
    have hm0 : margCellTerm 0 a n = 0 := by unfold margCellTerm; split_ifs <;> simp
    rw [logRatioTerm_zero_left, hm0, sub_zero, Nat.cast_zero, zero_div, sub_zero]; positivity
  · have ha : a ≠ 0 := by omega
    have hb : b ≠ 0 := by omega
    have hcPos : 0 < (c : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    have haPos : 0 < (a : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
    have hbPos : 0 < (b : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
    have hnPos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    unfold logRatioTerm margCellTerm
    split_ifs with h1 h2
    · exfalso; tauto
    · exfalso; tauto
    · exfalso; tauto
    · have hlog_eq : -(((c : ℝ) / (n : ℝ)) * Real.log ((c : ℝ) / (b : ℝ))) -
          -(((c : ℝ) / (n : ℝ)) * Real.log ((a : ℝ) / (n : ℝ))) =
          ((c : ℝ) / (n : ℝ)) * Real.log (((a : ℝ) * (b : ℝ)) / ((n : ℝ) * (c : ℝ))) := by
        rw [Real.log_div hcPos.ne' hbPos.ne', Real.log_div haPos.ne' hnPos.ne',
          Real.log_div (mul_pos haPos hbPos).ne' (mul_pos hnPos hcPos).ne',
          Real.log_mul haPos.ne' hbPos.ne', Real.log_mul hnPos.ne' hcPos.ne']
        ring
      rw [hlog_eq]
      have hbound := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos
          (by positivity : 0 < ((a : ℝ) * (b : ℝ)) / ((n : ℝ) * (c : ℝ))))
        (by positivity : 0 ≤ (c : ℝ) / (n : ℝ))
      exact hbound.trans_eq (by field_simp)

end LogRatioTerm

section PartitionEntropyBasic
variable {α ι : Type*}

/-- Empirical Shannon entropy $H(C) = -\sum_{i \in I} \frac{|C_i|}{|S|} \log\frac{|C_i|}{|S|}$ of a
partition $(I, C)$ of $S$, omitting zero-count summands. -/
noncomputable def partitionEntropy (S : Finset α) (I : Finset ι) (C : ι → Finset α) : ℝ :=
  if S.card = 0 then 0
  else -∑ i ∈ I,
    if (C i).card = 0 then 0
    else ((C i).card : ℝ) / (S.card : ℝ) * Real.log (((C i).card : ℝ) / (S.card : ℝ))

private lemma partitionEntropy_eq_sum (S : Finset α) (I : Finset ι) (C : ι → Finset α) :
    partitionEntropy S I C = ∑ i ∈ I, logRatioTerm (C i).card S.card S.card := by
  unfold partitionEntropy logRatioTerm
  split_ifs with hS
  · symm; refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with h
    · rfl
    · exfalso; exact h (Or.inr (Or.inl hS))
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h1 h2 h2
    · exact neg_zero
    · exfalso; exact h2 (Or.inl h1)
    · exfalso; tauto
    · rfl

@[simp, grind =] lemma partitionEntropy_empty_set (I : Finset ι) (C : ι → Finset α) :
    partitionEntropy (∅ : Finset α) I C = 0 := by simp [partitionEntropy_eq_sum]
@[simp, grind =] lemma partitionEntropy_empty_index (S : Finset α) (C : ι → Finset α) :
    partitionEntropy S (∅ : Finset ι) C = 0 := by simp [partitionEntropy_eq_sum]

end PartitionEntropyBasic

section EntropyAndVMeasure
variable {α ι κ : Type*} [DecidableEq α]

/-- Conditional empirical entropy $H(C \mid K) = -\sum_{j \in J} \sum_{i \in I} \frac{n_{ij}}{|S|}
\log\frac{n_{ij}}{b_j}$, omitting zero-count cells. -/
noncomputable def condPartitionEntropy (S : Finset α) (I : Finset ι) (J : Finset κ)
    (C : ι → Finset α) (K : κ → Finset α) : ℝ :=
  if S.card = 0 then 0
  else -∑ j ∈ J, ∑ i ∈ I,
    if contingencyEntry C K i j = 0 then 0
    else ((contingencyEntry C K i j : ℝ) / (S.card : ℝ)) *
      Real.log ((contingencyEntry C K i j : ℝ) / (colMarginal I C K j : ℝ))

private lemma condPartitionEntropy_eq_sum (S : Finset α) (I : Finset ι) (J : Finset κ)
    (C : ι → Finset α) (K : κ → Finset α) :
    condPartitionEntropy S I J C K =
      ∑ j ∈ J, ∑ i ∈ I, logRatioTerm (contingencyEntry C K i j) (colMarginal I C K j) S.card := by
  unfold condPartitionEntropy logRatioTerm
  split_ifs with hS
  · symm; refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    split_ifs with h
    · rfl
    · exfalso; exact h (Or.inr (Or.inr hS))
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    split_ifs with h1 h2 h2
    · exact neg_zero
    · exfalso; exact h2 (Or.inl h1)
    · exfalso
      have hle := contingencyEntry_le_colMarginal C K hi j
      rcases h2 with h2 | h2 | h2 <;> omega
    · rfl

@[simp, grind =] lemma condPartitionEntropy_empty_set (I : Finset ι) (J : Finset κ)
    (C : ι → Finset α) (K : κ → Finset α) : condPartitionEntropy (∅ : Finset α) I J C K = 0 := by
  simp [condPartitionEntropy_eq_sum]
@[simp, grind =] lemma condPartitionEntropy_empty_left (S : Finset α) (J : Finset κ)
    (C : ι → Finset α) (K : κ → Finset α) : condPartitionEntropy S (∅ : Finset ι) J C K = 0 := by
  simp [condPartitionEntropy_eq_sum]
@[simp, grind =] lemma condPartitionEntropy_empty_right (S : Finset α) (I : Finset ι)
    (C : ι → Finset α) (K : κ → Finset α) : condPartitionEntropy S I (∅ : Finset κ) C K = 0 := by
  simp [condPartitionEntropy_eq_sum]

/-- For cluster partitions $(I, C)$ and $(J, K)$ of $S$, `partitionEntropy S I C` agrees with the
row-marginal entropy formula $H(C) = -\sum_{i \in I} \frac{a_i}{|S|} \log\frac{a_i}{|S|}$ where
$a_i = \mathrm{rowMarginal}\,J\,C\,K\,i$. -/
theorem partitionEntropy_eq_rowMarginal {S : Finset α} {I : Finset ι} {J : Finset κ}
    {C : ι → Finset α} {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) :
    partitionEntropy S I C =
      if S.card = 0 then 0
      else -∑ i ∈ I,
        if rowMarginal J C K i = 0 then 0
        else ((rowMarginal J C K i : ℝ) / (S.card : ℝ)) *
          Real.log ((rowMarginal J C K i : ℝ) / (S.card : ℝ)) := by
  unfold partitionEntropy
  split_ifs with hS
  · rfl
  · congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [rowMarginal_eq_card hC hK hi]

private lemma partitionEntropy_eq_sum_rowMarginal {S : Finset α} {I : Finset ι} {J : Finset κ}
    {C : ι → Finset α} {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) :
    partitionEntropy S I C = ∑ i ∈ I, logRatioTerm (rowMarginal J C K i) S.card S.card := by
  rw [partitionEntropy_eq_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [rowMarginal_eq_card hC hK hi]

/-- Rosenberg–Hirschberg homogeneity $h(C, K) = 1$ if $H(C) = 0$, else $1 - H(C \mid K) / H(C)$. -/
noncomputable def homogeneity (S : Finset α) (I : Finset ι) (J : Finset κ)
    (C : ι → Finset α) (K : κ → Finset α) : ℝ :=
  if partitionEntropy S I C = 0 then 1
  else 1 - condPartitionEntropy S I J C K / partitionEntropy S I C
lemma homogeneity_def (S : Finset α) (I : Finset ι) (J : Finset κ) (C : ι → Finset α)
    (K : κ → Finset α) :
    homogeneity S I J C K =
      if partitionEntropy S I C = 0 then 1
      else 1 - condPartitionEntropy S I J C K / partitionEntropy S I C := by rfl

/-- Rosenberg–Hirschberg completeness $c(C, K) = 1$ if $H(K) = 0$, else
$1 - H(K \mid C) / H(K)$. -/
noncomputable def completeness (S : Finset α) (I : Finset ι) (J : Finset κ)
    (C : ι → Finset α) (K : κ → Finset α) : ℝ :=
  if partitionEntropy S J K = 0 then 1
  else 1 - condPartitionEntropy S J I K C / partitionEntropy S J K
lemma completeness_def (S : Finset α) (I : Finset ι) (J : Finset κ) (C : ι → Finset α)
    (K : κ → Finset α) :
    completeness S I J C K =
      if partitionEntropy S J K = 0 then 1
      else 1 - condPartitionEntropy S J I K C / partitionEntropy S J K := by rfl

/-- Completeness of $(C, K)$ equals homogeneity of the swapped pair $(K, C)$. -/
theorem completeness_eq_homogeneity_swap (S : Finset α) (I : Finset ι) (J : Finset κ)
    (C : ι → Finset α) (K : κ → Finset α) :
    completeness S I J C K = homogeneity S J I K C := by rfl

/-- Rosenberg–Hirschberg V-measure: harmonic mean $2 h c / (h + c)$ of homogeneity $h$ and
completeness $c$ (with $0$ when $h + c = 0$). -/
noncomputable def vMeasure (S : Finset α) (I : Finset ι) (J : Finset κ)
    (C : ι → Finset α) (K : κ → Finset α) : ℝ :=
  let h := homogeneity S I J C K
  let c := completeness S I J C K
  if h + c = 0 then 0 else 2 * h * c / (h + c)
lemma vMeasure_def (S : Finset α) (I : Finset ι) (J : Finset κ) (C : ι → Finset α)
    (K : κ → Finset α) :
    vMeasure S I J C K =
      if homogeneity S I J C K + completeness S I J C K = 0 then 0
      else 2 * homogeneity S I J C K * completeness S I J C K /
        (homogeneity S I J C K + completeness S I J C K) := by rfl

/-- Symmetry of V-measure under swapping the true and predicted partitions. -/
theorem vMeasure_comm (S : Finset α) (I : Finset ι) (J : Finset κ) (C : ι → Finset α)
    (K : κ → Finset α) : vMeasure S I J C K = vMeasure S J I K C := by
  simp only [vMeasure_def, completeness_eq_homogeneity_swap]
  split_ifs with h1 h2
  · rfl
  · exfalso; exact h2 (by linarith)
  · exfalso; exact h1 (by linarith)
  · ring

/-- For any cluster partition $(I, C)$ of $S$, `partitionEntropy S I C` is nonnegative. -/
theorem partitionEntropy_nonneg {S : Finset α} {I : Finset ι} {C : ι → Finset α}
    (hC : ProbabilityTheory.IsClusterPartition S I C) : 0 ≤ partitionEntropy S I C := by
  rw [partitionEntropy_eq_sum]
  exact Finset.sum_nonneg fun i hi ↦
    logRatioTerm_nonneg (Finset.card_le_card (hC.subset hi)) S.card

/-- Conditional partition entropy `condPartitionEntropy S I J C K` is always nonnegative. -/
theorem condPartitionEntropy_nonneg (S : Finset α) (I : Finset ι) (J : Finset κ)
    (C : ι → Finset α) (K : κ → Finset α) : 0 ≤ condPartitionEntropy S I J C K := by
  rw [condPartitionEntropy_eq_sum]
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i hi ↦
    logRatioTerm_nonneg (contingencyEntry_le_colMarginal C K hi j) S.card

/-- On a nonempty dataset $S$, `partitionEntropy S I C = 0` holds if and only if a single cluster
$C_i$ ($i \in I$) equals $S$. -/
theorem partitionEntropy_eq_zero_iff {S : Finset α} {I : Finset ι} {C : ι → Finset α}
    (hC : ProbabilityTheory.IsClusterPartition S I C) (hS : S.Nonempty) :
    partitionEntropy S I C = 0 ↔ ∃ i ∈ I, C i = S := by
  rw [partitionEntropy_eq_sum, Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
    logRatioTerm_nonneg (Finset.card_le_card (hC.subset hi)) S.card]
  have hiff : (∀ i ∈ I, logRatioTerm (C i).card S.card S.card = 0) ↔
      ∀ i ∈ I, (C i).card = 0 ∨ (C i).card = S.card :=
    forall₂_congr fun i hi ↦
      logRatioTerm_eq_zero_iff (Finset.card_le_card (hC.subset hi)) hS.card_ne_zero
  rw [hiff]
  have hpair := sum_pairCount_card_eq_iff_exists_eq hC hS
  rw [← hC.card_sum, sum_pairCount_eq_pairCount_sum_iff, hC.card_sum] at hpair
  exact hpair

/-- **Conditioning reduces partition entropy**: for any two cluster partitions $(I, C)$ and
$(J, K)$ of $S$, $H(C \mid K) \le H(C)$. -/
theorem condPartitionEntropy_le_partitionEntropy {S : Finset α} {I : Finset ι} {J : Finset κ}
    {C : ι → Finset α} {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) :
    condPartitionEntropy S I J C K ≤ partitionEntropy S I C := by
  by_cases hS : S.card = 0
  · rw [Finset.card_eq_zero.mp hS, condPartitionEntropy_empty_set, partitionEntropy_empty_set]
  · have hnNe : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS
    have hmarg : partitionEntropy S I C =
        ∑ j ∈ J, ∑ i ∈ I, margCellTerm (contingencyEntry C K i j) (rowMarginal J C K i) S.card := by
      rw [partitionEntropy_eq_sum_rowMarginal hC hK, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦
        (sum_margCellTerm_eq_logRatioTerm J (contingencyEntry C K i) S.card).symm
    have hdiff : condPartitionEntropy S I J C K - partitionEntropy S I C ≤
        ∑ j ∈ J, ∑ i ∈ I,
          (((rowMarginal J C K i : ℝ) * (colMarginal I C K j : ℝ)) / (S.card : ℝ) ^ 2 -
            (contingencyEntry C K i j : ℝ) / (S.card : ℝ)) := by
      rw [condPartitionEntropy_eq_sum, hmarg, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i hi ↦ logRatioTerm_sub_margCellTerm_le
        (contingencyEntry_le_rowMarginal C K i hj) (contingencyEntry_le_colMarginal C K hi j) hS
    have hrhs0 : ∑ j ∈ J, ∑ i ∈ I,
        (((rowMarginal J C K i : ℝ) * (colMarginal I C K j : ℝ)) / (S.card : ℝ) ^ 2 -
          (contingencyEntry C K i j : ℝ) / (S.card : ℝ)) = 0 := by
      have hsumA : ∑ i ∈ I, (rowMarginal J C K i : ℝ) = (S.card : ℝ) := by
        exact_mod_cast sum_rowMarginal_eq_card hC hK
      have hsumB : ∑ j ∈ J, (colMarginal I C K j : ℝ) = (S.card : ℝ) := by
        exact_mod_cast sum_colMarginal_eq_card hC hK
      have hsumN : ∑ j ∈ J, ∑ i ∈ I, (contingencyEntry C K i j : ℝ) = (S.card : ℝ) := by
        rw [Finset.sum_comm]; exact_mod_cast sum_contingencyEntry_eq_card hC hK
      simp only [Finset.sum_sub_distrib, ← Finset.sum_div]
      rw [Finset.sum_comm (s := J), ← Finset.sum_mul_sum, hsumA, hsumB, hsumN]
      field_simp [hnNe]; ring
    linarith

/-- Homogeneity lies in the unit interval $[0, 1]$ for all cluster partitions of $S$. -/
theorem homogeneity_nonneg_and_le_one {S : Finset α} {I : Finset ι} {J : Finset κ}
    {C : ι → Finset α} {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) :
    0 ≤ homogeneity S I J C K ∧ homogeneity S I J C K ≤ 1 := by
  rw [homogeneity_def]
  split_ifs with h0
  · exact ⟨by norm_num, le_rfl⟩
  · have hpos := lt_of_le_of_ne (partitionEntropy_nonneg hC) (Ne.symm h0)
    exact ⟨sub_nonneg.mpr ((div_le_one hpos).mpr (condPartitionEntropy_le_partitionEntropy hC hK)),
      sub_le_self 1 (div_nonneg (condPartitionEntropy_nonneg S I J C K) hpos.le)⟩

/-- Homogeneity is nonnegative for all cluster partitions of $S$. -/
theorem homogeneity_nonneg {S : Finset α} {I : Finset ι} {J : Finset κ}
    {C : ι → Finset α} {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) : 0 ≤ homogeneity S I J C K :=
  (homogeneity_nonneg_and_le_one hC hK).1

/-- Homogeneity is at most $1$ for all cluster partitions of $S$. -/
theorem homogeneity_le_one {S : Finset α} {I : Finset ι} {J : Finset κ}
    {C : ι → Finset α} {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) : homogeneity S I J C K ≤ 1 :=
  (homogeneity_nonneg_and_le_one hC hK).2

/-- Completeness lies in the unit interval $[0, 1]$ for all cluster partitions of $S$. -/
theorem completeness_nonneg_and_le_one {S : Finset α} {I : Finset ι} {J : Finset κ}
    {C : ι → Finset α} {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) :
    0 ≤ completeness S I J C K ∧ completeness S I J C K ≤ 1 := by
  rw [completeness_eq_homogeneity_swap]; exact homogeneity_nonneg_and_le_one hK hC

/-- Completeness is nonnegative for all cluster partitions of $S$. -/
theorem completeness_nonneg {S : Finset α} {I : Finset ι} {J : Finset κ}
    {C : ι → Finset α} {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) : 0 ≤ completeness S I J C K :=
  (completeness_nonneg_and_le_one hC hK).1

/-- Completeness is at most $1$ for all cluster partitions of $S$. -/
theorem completeness_le_one {S : Finset α} {I : Finset ι} {J : Finset κ}
    {C : ι → Finset α} {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) : completeness S I J C K ≤ 1 :=
  (completeness_nonneg_and_le_one hC hK).2

/-- V-measure is nonnegative for all cluster partitions of $S$. -/
theorem vMeasure_nonneg {S : Finset α} {I : Finset ι} {J : Finset κ}
    {C : ι → Finset α} {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) : 0 ≤ vMeasure S I J C K := by
  have hh := homogeneity_nonneg hC hK
  have hc := completeness_nonneg hC hK
  rw [vMeasure_def]; split_ifs with h0
  · exact le_rfl
  · positivity

/-- Harmonic–arithmetic mean inequality: V-measure is bounded above by the arithmetic mean of
homogeneity and completeness. -/
theorem vMeasure_le_avg {S : Finset α} {I : Finset ι} {J : Finset κ}
    {C : ι → Finset α} {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) :
    vMeasure S I J C K ≤ (homogeneity S I J C K + completeness S I J C K) / 2 := by
  let h := homogeneity S I J C K
  let c := completeness S I J C K
  have hh : 0 ≤ h := homogeneity_nonneg hC hK
  have hc : 0 ≤ c := completeness_nonneg hC hK
  rw [vMeasure_def]
  change (if h + c = 0 then 0 else 2 * h * c / (h + c)) ≤ (h + c) / 2
  split_ifs with h0
  · rw [h0, zero_div]
  · rw [div_le_div_iff₀ (lt_of_le_of_ne (by linarith) (Ne.symm h0)) (by norm_num)]
    nlinarith [sq_nonneg (h - c)]

/-- V-measure is at most $1$ for all cluster partitions of $S$. -/
theorem vMeasure_le_one {S : Finset α} {I : Finset ι} {J : Finset κ}
    {C : ι → Finset α} {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) : vMeasure S I J C K ≤ 1 := by
  linarith [vMeasure_le_avg hC hK, homogeneity_le_one hC hK, completeness_le_one hC hK]

/-- On a nonempty dataset $S$, `condPartitionEntropy S I J C K = 0` holds if and only if every
cluster $K_j$ ($j \in J$) is contained within a single class of $(I, C)$. -/
theorem condPartitionEntropy_eq_zero_iff {S : Finset α} {I : Finset ι} {J : Finset κ}
    {C : ι → Finset α} {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) (hS : S.Nonempty) :
    condPartitionEntropy S I J C K = 0 ↔
      ∀ j ∈ J, ∀ x ∈ K j, ∀ y ∈ K j, ∀ i ∈ I, x ∈ C i → y ∈ C i := by
  rw [condPartitionEntropy_eq_sum, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    Finset.sum_nonneg fun i hi ↦ logRatioTerm_nonneg (contingencyEntry_le_colMarginal C K hi j) _]
  constructor
  · intro h0 j hj x hxK y hyK i hi hxC
    have hcell0 := (Finset.sum_eq_zero_iff_of_nonneg fun i' hi' ↦
      logRatioTerm_nonneg (contingencyEntry_le_colMarginal C K hi' j) S.card).mp (h0 j hj) i hi
    rw [logRatioTerm_eq_zero_iff (contingencyEntry_le_colMarginal C K hi j) hS.card_ne_zero,
      colMarginal_eq_card hC hK hj] at hcell0
    rcases hcell0 with hempty | hfull
    · have hmem : x ∈ C i ∩ K j := Finset.mem_inter.mpr ⟨hxC, hxK⟩
      exact absurd (Finset.card_eq_zero.mp hempty ▸ hmem) (Finset.notMem_empty x)
    · have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hfull.ge
      exact (Finset.mem_inter.mp (heq ▸ hyK)).1
  · intro href j hj
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [logRatioTerm_eq_zero_iff (contingencyEntry_le_colMarginal C K hi j) hS.card_ne_zero,
      colMarginal_eq_card hC hK hj, contingencyEntry_apply]
    by_cases hne : (C i ∩ K j).Nonempty
    · right
      obtain ⟨x, hx⟩ := hne
      obtain ⟨hxC, hxK⟩ := Finset.mem_inter.mp hx
      have hsub : K j ⊆ C i ∩ K j := fun y hyK ↦
        Finset.mem_inter.mpr ⟨href j hj x hxK y hyK i hi hxC, hyK⟩
      rw [Finset.Subset.antisymm Finset.inter_subset_right hsub]
    · left; rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]

/-- **Refinement characterization of homogeneity**: on a nonempty dataset $S$,
`homogeneity S I J C K = 1` holds if and only if every predicted cluster $K_j$ ($j \in J$) lies
entirely inside a single true class $C_i$. -/
theorem homogeneity_eq_one_iff {S : Finset α} {I : Finset ι} {J : Finset κ}
    {C : ι → Finset α} {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) (hS : S.Nonempty) :
    homogeneity S I J C K = 1 ↔
      ∀ j ∈ J, ∀ x ∈ K j, ∀ y ∈ K j, ∀ i ∈ I, x ∈ C i → y ∈ C i := by
  rw [homogeneity_def]
  split_ifs with h0
  · simp only [true_iff]
    obtain ⟨i₀, hi₀, hi₀S⟩ := (partitionEntropy_eq_zero_iff hC hS).mp h0
    intro j hj x hxK y hyK i hi hxC
    have hxS : x ∈ C i₀ := hi₀S ▸ hK.subset hj hxK
    have hyS : y ∈ C i₀ := hi₀S ▸ hK.subset hj hyK
    by_cases hii₀ : i = i₀
    · exact hii₀ ▸ hyS
    · exact absurd hxS (Finset.disjoint_left.mp (hC.disjoint hi hi₀ hii₀) hxC)
  · rw [sub_eq_self, div_eq_zero_iff, or_iff_left h0]
    exact condPartitionEntropy_eq_zero_iff hC hK hS

/-- **Mutual-refinement characterization of V-measure**: `vMeasure S I J C K = 1` holds if and
only if both `homogeneity S I J C K = 1` and `completeness S I J C K = 1`. -/
theorem vMeasure_eq_one_iff {S : Finset α} {I : Finset ι} {J : Finset κ}
    {C : ι → Finset α} {K : κ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK : ProbabilityTheory.IsClusterPartition S J K) :
    vMeasure S I J C K = 1 ↔ homogeneity S I J C K = 1 ∧ completeness S I J C K = 1 := by
  refine ⟨fun hv ↦ ?_, fun ⟨hh, hc⟩ ↦ by rw [vMeasure_def, hh, hc]; norm_num⟩
  have havg := vMeasure_le_avg hC hK
  have hh := homogeneity_le_one hC hK
  have hc := completeness_le_one hC hK
  exact ⟨by linarith, by linarith⟩

/-- Perfect self-homogeneity of any cluster partition with itself. -/
theorem homogeneity_self {S : Finset α} {I : Finset ι} {C : ι → Finset α}
    (hC : ProbabilityTheory.IsClusterPartition S I C) : homogeneity S I I C C = 1 := by
  by_cases hS : S.Nonempty
  · rw [homogeneity_eq_one_iff hC hC hS]
    intro j hj x hxCj y hyCj i hi hxCi
    by_cases hji : j = i
    · exact hji ▸ hyCj
    · exact absurd hxCi (Finset.disjoint_left.mp (hC.disjoint hj hi hji) hxCj)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, homogeneity_def, partitionEntropy_empty_set]
    simp

/-- Perfect self-completeness of any cluster partition with itself. -/
theorem completeness_self {S : Finset α} {I : Finset ι} {C : ι → Finset α}
    (hC : ProbabilityTheory.IsClusterPartition S I C) : completeness S I I C C = 1 :=
  homogeneity_self hC

/-- Perfect self-V-measure of any cluster partition with itself. -/
theorem vMeasure_self {S : Finset α} {I : Finset ι} {C : ι → Finset α}
    (hC : ProbabilityTheory.IsClusterPartition S I C) : vMeasure S I I C C = 1 :=
  (vMeasure_eq_one_iff hC hC).mpr ⟨homogeneity_self hC, completeness_self hC⟩

end EntropyAndVMeasure

/-! ### Section 5: Refinement Monotonicity and $k$-Feature Prefix Partitions -/

section RefinementMonotonicity
variable {α ι κ₁ κ₂ : Type*} [DecidableEq α]

/-- **Data-processing / refinement monotonicity for conditional entropy**: if partition $(J_1, K_1)$
refines $(J_2, K_2)$ via a coarsening map $\pi : \kappa_1 \to \kappa_2$ satisfying $\pi(j_1) \in
J_2$ and $K_1(j_1) \subseteq K_2(\pi(j_1))$ for all $j_1 \in J_1$, then
$H(C \mid K_1) \le H(C \mid K_2)$. -/
theorem condPartitionEntropy_le_of_refines {S : Finset α} {I : Finset ι}
    {J₁ : Finset κ₁} {J₂ : Finset κ₂} {C : ι → Finset α} {K₁ : κ₁ → Finset α}
    {K₂ : κ₂ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK₁ : ProbabilityTheory.IsClusterPartition S J₁ K₁)
    (hK₂ : ProbabilityTheory.IsClusterPartition S J₂ K₂) {π : κ₁ → κ₂}
    (hπ_mem : ∀ j₁ ∈ J₁, π j₁ ∈ J₂) (hπ_sub : ∀ j₁ ∈ J₁, K₁ j₁ ⊆ K₂ (π j₁)) :
    condPartitionEntropy S I J₁ C K₁ ≤ condPartitionEntropy S I J₂ C K₂ := by
  classical
  by_cases hS : S.card = 0
  · rw [Finset.card_eq_zero.mp hS, condPartitionEntropy_empty_set, condPartitionEntropy_empty_set]
  · let F : κ₂ → Finset κ₁ := fun j₂ ↦ J₁.filter fun j₁ ↦ π j₁ = j₂
    have hblock : ∀ j₂ ∈ J₂,
        ∑ j₁ ∈ F j₂, ∑ i ∈ I,
          logRatioTerm (contingencyEntry C K₁ i j₁) (colMarginal I C K₁ j₁) S.card ≤
        ∑ i ∈ I, logRatioTerm (contingencyEntry C K₂ i j₂) (colMarginal I C K₂ j₂) S.card := by
      intro j₂ hj₂
      have hpart₁ : ProbabilityTheory.IsClusterPartition (K₂ j₂) (F j₂) K₁ := by
        rw [ProbabilityTheory.isClusterPartition_iff]
        refine ⟨Finset.Subset.antisymm ?_ ?_,
          hK₁.pairwiseDisjoint.subset fun _ hj₁ ↦ (Finset.mem_filter.mp hj₁).1⟩
        · intro x hx
          obtain ⟨j₁, hj₁F, hx₁⟩ := Finset.mem_biUnion.mp hx
          obtain ⟨hj₁, hπeq⟩ := Finset.mem_filter.mp hj₁F
          exact hπeq ▸ hπ_sub j₁ hj₁ hx₁
        · intro x hx₂
          obtain ⟨j₁, hj₁, hx₁⟩ := hK₁.exists_mem_of_mem (hK₂.subset hj₂ hx₂)
          have hπeq : π j₁ = j₂ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hK₂.disjoint (hπ_mem j₁ hj₁) hj₂ hne)
              (hπ_sub j₁ hj₁ hx₁) hx₂
          exact Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_filter.mpr ⟨hj₁, hπeq⟩, hx₁⟩
      have hpartC := isClusterPartition_inter_left hC (hK₂.subset hj₂)
      by_cases hb0 : (K₂ j₂).card = 0
      · have hK₂empty : K₂ j₂ = ∅ := Finset.card_eq_zero.mp hb0
        have hlhs0 : ∑ j₁ ∈ F j₂, ∑ i ∈ I,
            logRatioTerm (contingencyEntry C K₁ i j₁) (colMarginal I C K₁ j₁) S.card = 0 := by
          refine Finset.sum_eq_zero fun j₁ hj₁F ↦ Finset.sum_eq_zero fun i _ ↦ ?_
          obtain ⟨hj₁, hπeq⟩ := Finset.mem_filter.mp hj₁F
          have h0 : contingencyEntry C K₁ i j₁ = 0 := by
            have hsub0 : K₁ j₁ ⊆ ∅ := hK₂empty ▸ hπeq ▸ hπ_sub j₁ hj₁
            have hk0 : K₁ j₁ = ∅ := Finset.subset_empty.mp hsub0
            have hle := contingencyEntry_le_card_right C K₁ i j₁
            rw [hk0, Finset.card_empty] at hle; omega
          rw [h0, logRatioTerm_zero_left]
        have hrhs0 : ∑ i ∈ I,
            logRatioTerm (contingencyEntry C K₂ i j₂) (colMarginal I C K₂ j₂) S.card = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have h0 : contingencyEntry C K₂ i j₂ = 0 := by
            have := contingencyEntry_le_card_right C K₂ i j₂
            rw [hK₂empty, Finset.card_empty] at this; omega
          rw [h0, logRatioTerm_zero_left]
        rw [hlhs0, hrhs0]
      · have hscaled := mul_le_mul_of_nonneg_left
          (condPartitionEntropy_le_partitionEntropy hpartC hpart₁)
          (by positivity : 0 ≤ ((K₂ j₂).card : ℝ) / (S.card : ℝ))
        have hcell_eq : ∀ j₁ ∈ F j₂, ∀ i,
            contingencyEntry (fun i' ↦ K₂ j₂ ∩ C i') K₁ i j₁ = contingencyEntry C K₁ i j₁ := by
          intro j₁ hj₁F i
          obtain ⟨hj₁, hπeq⟩ := Finset.mem_filter.mp hj₁F
          have hsub : K₁ j₁ ⊆ K₂ j₂ := hπeq ▸ hπ_sub j₁ hj₁
          simp only [contingencyEntry_apply]
          congr 1; ext x; simp only [Finset.mem_inter]
          exact ⟨fun ⟨⟨_, hxC⟩, hxK₁⟩ ↦ ⟨hxC, hxK₁⟩, fun ⟨hxC, hxK₁⟩ ↦ ⟨⟨hsub hxK₁, hxC⟩, hxK₁⟩⟩
        have hlhs_eq : (((K₂ j₂).card : ℝ) / (S.card : ℝ)) *
            condPartitionEntropy (K₂ j₂) I (F j₂) (fun i ↦ K₂ j₂ ∩ C i) K₁ =
            ∑ j₁ ∈ F j₂, ∑ i ∈ I,
              logRatioTerm (contingencyEntry C K₁ i j₁) (colMarginal I C K₁ j₁) S.card := by
          rw [condPartitionEntropy_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j₁ hj₁F ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hcol_eq : colMarginal I (fun i' ↦ K₂ j₂ ∩ C i') K₁ j₁ = colMarginal I C K₁ j₁ :=
            Finset.sum_congr rfl fun i' _ ↦ hcell_eq j₁ hj₁F i'
          rw [hcell_eq j₁ hj₁F i, hcol_eq, mul_logRatioTerm_eq hb0]
        have hrhs_eq : (((K₂ j₂).card : ℝ) / (S.card : ℝ)) *
            partitionEntropy (K₂ j₂) I (fun i ↦ K₂ j₂ ∩ C i) =
            ∑ i ∈ I, logRatioTerm (contingencyEntry C K₂ i j₂) (colMarginal I C K₂ j₂) S.card := by
          rw [partitionEntropy_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show (K₂ j₂ ∩ C i).card = contingencyEntry C K₂ i j₂ by
            rw [Finset.inter_comm, contingencyEntry_apply],
            mul_logRatioTerm_eq hb0, colMarginal_eq_card hC hK₂ hj₂]
        linarith
    rw [condPartitionEntropy_eq_sum, condPartitionEntropy_eq_sum,
      ← Finset.sum_fiberwise_of_maps_to hπ_mem]
    exact Finset.sum_le_sum hblock

/-- **Refinement monotonicity of homogeneity**: if $(J_1, K_1)$ refines $(J_2, K_2)$ via a
coarsening map $\pi : \kappa_1 \to \kappa_2$, then homogeneity with respect to any true partition
$(I, C)$ of $S$ is at least as large for $K_1$ as for $K_2$. -/
theorem homogeneity_le_of_refines {S : Finset α} {I : Finset ι}
    {J₁ : Finset κ₁} {J₂ : Finset κ₂} {C : ι → Finset α} {K₁ : κ₁ → Finset α}
    {K₂ : κ₂ → Finset α} (hC : ProbabilityTheory.IsClusterPartition S I C)
    (hK₁ : ProbabilityTheory.IsClusterPartition S J₁ K₁)
    (hK₂ : ProbabilityTheory.IsClusterPartition S J₂ K₂) {π : κ₁ → κ₂}
    (hπ_mem : ∀ j₁ ∈ J₁, π j₁ ∈ J₂) (hπ_sub : ∀ j₁ ∈ J₁, K₁ j₁ ⊆ K₂ (π j₁)) :
    homogeneity S I J₂ C K₂ ≤ homogeneity S I J₁ C K₁ := by
  rw [homogeneity_def, homogeneity_def]
  split_ifs with h0
  · exact le_rfl
  · have hpos := lt_of_le_of_ne (partitionEntropy_nonneg hC) (Ne.symm h0)
    have hdiv := div_le_div_of_nonneg_right
      (condPartitionEntropy_le_of_refines hC hK₁ hK₂ hπ_mem hπ_sub) hpos.le
    linarith

end RefinementMonotonicity

section FeaturePrefixDef

/-- Prefix feature map $x \mapsto (\mathrm{feat}(0, x), \dots, \mathrm{feat}(k - 1, x))$ extracting
the first $k$ coordinates along a sequence of features $\mathrm{feat} : \mathbb{N} \to \alpha \to
\tau$. -/
def featurePrefix {α τ : Type*} (feat : ℕ → α → τ) (k : ℕ) (x : α) : Fin k → τ :=
  fun r ↦ feat r.1 x
lemma featurePrefix_def {α τ : Type*} (feat : ℕ → α → τ) (k : ℕ) :
    featurePrefix feat k = fun x r ↦ feat r.1 x := by rfl
@[simp, grind =]
lemma featurePrefix_apply {α τ : Type*} (feat : ℕ → α → τ) (k : ℕ) (x : α) (r : Fin k) :
    featurePrefix feat k x r = feat r.1 x := by rfl

/-- For $k_1 \le k_2$, `featurePrefix feat k₁` factors through `featurePrefix feat k₂` via
coordinate restriction along `Fin.castLE`. -/
theorem featurePrefix_eq_comp_castLE {α τ : Type*} (feat : ℕ → α → τ) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    featurePrefix feat k₁ = (fun (t : Fin k₂ → τ) (r : Fin k₁) ↦ t (Fin.castLE hk r)) ∘
      featurePrefix feat k₂ := by rfl

/-- Every fiber of `key₁` is contained in the fiber of `proj ∘ key₁` over the projected label. -/
theorem clusterFiber_subset_comp {α β₁ β₂ : Type*} [Fintype α] [DecidableEq β₁] [DecidableEq β₂]
    (key₁ : α → β₁) (proj : β₁ → β₂) (b₁ : β₁) :
    ProbabilityTheory.clusterFiber key₁ b₁ ⊆
      ProbabilityTheory.clusterFiber (proj ∘ key₁) (proj b₁) := by
  intro x hx; rw [ProbabilityTheory.mem_clusterFiber_iff] at hx ⊢; exact congrArg proj hx

end FeaturePrefixDef

section ClusterFiberMonotonicity
variable {α ι : Type*} [Fintype α] [DecidableEq α]

/-- The nonempty fibers of any assignment `key : α → β` indexed by the empirical image
`Finset.univ.image key` form a cluster partition of `Finset.univ` (without requiring `[Fintype β]`).
-/
theorem isClusterPartition_image_clusterFiber {β : Type*} [DecidableEq β] (key : α → β) :
    ProbabilityTheory.IsClusterPartition (Finset.univ : Finset α) (Finset.univ.image key)
      (ProbabilityTheory.clusterFiber key) := by
  rw [ProbabilityTheory.isClusterPartition_iff]
  refine ⟨?_, ProbabilityTheory.pairwiseDisjoint_clusterFiber key _⟩
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
    ProbabilityTheory.mem_clusterFiber_iff, iff_true]
  exact ⟨key x, ⟨x, rfl⟩, rfl⟩

/-- Over finite key spaces, projecting a key via `proj ∘ key₁` coarsens its `clusterFiber`
partition and therefore never increases homogeneity against any true partition $(I, C)$. -/
theorem homogeneity_clusterFiber_comp_le {β₁ β₂ : Type*} [Fintype β₁] [DecidableEq β₁]
    [Fintype β₂] [DecidableEq β₂] {I : Finset ι} {C : ι → Finset α}
    (hC : ProbabilityTheory.IsClusterPartition (Finset.univ : Finset α) I C)
    (key₁ : α → β₁) (proj : β₁ → β₂) :
    homogeneity Finset.univ I Finset.univ C (ProbabilityTheory.clusterFiber (proj ∘ key₁)) ≤
      homogeneity Finset.univ I Finset.univ C (ProbabilityTheory.clusterFiber key₁) :=
  homogeneity_le_of_refines hC (ProbabilityTheory.isClusterPartition_clusterFiber key₁)
    (ProbabilityTheory.isClusterPartition_clusterFiber (proj ∘ key₁))
    (fun _ _ ↦ Finset.mem_univ _) (fun b₁ _ ↦ clusterFiber_subset_comp key₁ proj b₁)

/-- Over arbitrary decidable key spaces (without `[Fintype]` on keys), projecting `key₁` via
`proj ∘ key₁` never increases homogeneity on the image-indexed `clusterFiber` partition. -/
theorem homogeneity_image_clusterFiber_comp_le {β₁ β₂ : Type*} [DecidableEq β₁] [DecidableEq β₂]
    {I : Finset ι} {C : ι → Finset α}
    (hC : ProbabilityTheory.IsClusterPartition (Finset.univ : Finset α) I C)
    (key₁ : α → β₁) (proj : β₁ → β₂) :
    homogeneity Finset.univ I (Finset.univ.image (proj ∘ key₁)) C
        (ProbabilityTheory.clusterFiber (proj ∘ key₁)) ≤
      homogeneity Finset.univ I (Finset.univ.image key₁) C
        (ProbabilityTheory.clusterFiber key₁) := by
  refine homogeneity_le_of_refines hC (isClusterPartition_image_clusterFiber key₁)
    (isClusterPartition_image_clusterFiber (proj ∘ key₁)) ?_
    (fun b₁ _ ↦ clusterFiber_subset_comp key₁ proj b₁)
  intro b₁ hb₁
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb₁
  exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩

/-- **Monotonicity of homogeneity in $k$ (finite feature alphabet)**: for any true partition
$(I, C)$ of a finite dataset $\alpha$ and any sequence of finite-alphabet features
$\mathrm{feat} : \mathbb{N} \to \alpha \to \tau$, the homogeneity of the $k$-tuple fiber partition
`clusterFiber (featurePrefix feat k)` is monotone nondecreasing in $k$. -/
theorem monotone_homogeneity_clusterFiber_featurePrefix {τ : Type*} [Fintype τ] [DecidableEq τ]
    {I : Finset ι} {C : ι → Finset α}
    (hC : ProbabilityTheory.IsClusterPartition (Finset.univ : Finset α) I C)
    (feat : ℕ → α → τ) :
    Monotone fun k ↦ homogeneity Finset.univ I Finset.univ C
      (ProbabilityTheory.clusterFiber (featurePrefix feat k)) := by
  intro k₁ k₂ hk; dsimp only
  rw [featurePrefix_eq_comp_castLE feat hk]
  exact homogeneity_clusterFiber_comp_le hC (featurePrefix feat k₂)
    (fun t r ↦ t (Fin.castLE hk r))

/-- **Monotonicity of homogeneity in $k$ (arbitrary decidable feature alphabet, e.g. $\mathbb{N}$
or $\mathbb{Z}$)**: for any true partition $(I, C)$ of a finite dataset $\alpha$ and any sequence
of features $\mathrm{feat} : \mathbb{N} \to \alpha \to \tau$ (such as Frobenius trace magnitudes
$|a_{p_r}(E)| \in \mathbb{N}$), the homogeneity of the image-indexed $k$-tuple fiber partition is
monotone nondecreasing in $k$. -/
theorem monotone_homogeneity_image_clusterFiber_featurePrefix {τ : Type*} [DecidableEq τ]
    {I : Finset ι} {C : ι → Finset α}
    (hC : ProbabilityTheory.IsClusterPartition (Finset.univ : Finset α) I C)
    (feat : ℕ → α → τ) :
    Monotone fun k ↦ homogeneity Finset.univ I (Finset.univ.image (featurePrefix feat k)) C
      (ProbabilityTheory.clusterFiber (featurePrefix feat k)) := by
  intro k₁ k₂ hk; dsimp only
  rw [featurePrefix_eq_comp_castLE feat hk]
  exact homogeneity_image_clusterFiber_comp_le hC (featurePrefix feat k₂)
    (fun t r ↦ t (Fin.castLE hk r))

end ClusterFiberMonotonicity

/-! ### Section 6: Concrete 4-Element Non-Degenerate Benchmark Evaluations -/

section Benchmark

/-- Non-trivial two-class reference partition $\{\{0, 1\}, \{2, 3\}\}$ of `Fin 4`. -/
def benchTruePartition : Fin 2 → Finset (Fin 4) | 0 => {0, 1} | 1 => {2, 3}

/-- Non-trivial three-cluster refinement $\{\{0\}, \{1\}, \{2, 3\}\}$ of `Fin 4` oversplitting the
first class while recovering the second class intact. -/
def benchPredPartition : Fin 3 → Finset (Fin 4) | 0 => {0} | 1 => {1} | 2 => {2, 3}

/-- Orthogonal two-cluster partition $\{\{0, 2\}, \{1, 3\}\}$ of `Fin 4` cutting across both
reference classes. -/
def benchCrossPartition : Fin 2 → Finset (Fin 4) | 0 => {0, 2} | 1 => {1, 3}

/-- `benchTruePartition` is a valid cluster partition of `Fin 4`. -/
theorem isClusterPartition_benchTruePartition :
    ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin 4))
      (Finset.univ : Finset (Fin 2)) benchTruePartition := by
  rw [ProbabilityTheory.isClusterPartition_iff]
  refine ⟨by decide, fun i₁ _ i₂ _ hne ↦ ?_⟩
  fin_cases i₁ <;> fin_cases i₂ <;> simp_all [Function.onFun, benchTruePartition]

/-- `benchPredPartition` is a valid cluster partition of `Fin 4`. -/
theorem isClusterPartition_benchPredPartition :
    ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin 4))
      (Finset.univ : Finset (Fin 3)) benchPredPartition := by
  rw [ProbabilityTheory.isClusterPartition_iff]
  refine ⟨by decide, fun j₁ _ j₂ _ hne ↦ ?_⟩
  fin_cases j₁ <;> fin_cases j₂ <;> simp_all [Function.onFun, benchPredPartition]

/-- `benchCrossPartition` is a valid cluster partition of `Fin 4`. -/
theorem isClusterPartition_benchCrossPartition :
    ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin 4))
      (Finset.univ : Finset (Fin 2)) benchCrossPartition := by
  rw [ProbabilityTheory.isClusterPartition_iff]
  refine ⟨by decide, fun j₁ _ j₂ _ hne ↦ ?_⟩
  fin_cases j₁ <;> fin_cases j₂ <;> simp_all [Function.onFun, benchCrossPartition]

/-- Exact rational evaluation of ARI, homogeneity, completeness, and V-measure on the 4-element
benchmark pair `(benchTruePartition, benchPredPartition)`:
$\mathrm{ARI} = 4 / 7$, $h = 1$, $c = 2 / 3$, and $V = 4 / 5$. -/
theorem benchmark_metrics_eval :
    adjustedRandIndex Finset.univ Finset.univ Finset.univ
        benchTruePartition benchPredPartition = 4 / 7 ∧
      homogeneity Finset.univ Finset.univ Finset.univ
        benchTruePartition benchPredPartition = 1 ∧
      completeness Finset.univ Finset.univ Finset.univ
        benchTruePartition benchPredPartition = 2 / 3 ∧
      vMeasure Finset.univ Finset.univ Finset.univ
        benchTruePartition benchPredPartition = 4 / 5 := by
  have hhom : homogeneity Finset.univ Finset.univ Finset.univ
      benchTruePartition benchPredPartition = 1 := by
    rw [homogeneity_eq_one_iff isClusterPartition_benchTruePartition
      isClusterPartition_benchPredPartition Finset.univ_nonempty]
    decide
  have hcomp : completeness Finset.univ Finset.univ Finset.univ
      benchTruePartition benchPredPartition = 2 / 3 := by
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hlog14 : Real.log ((1 : ℝ) / 4) = -2 * Real.log 2 := by
      rw [show (1 : ℝ) / 4 = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; ring
    have hlog12 : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
      rw [show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have hHK : partitionEntropy (Finset.univ : Finset (Fin 4))
        (Finset.univ : Finset (Fin 3)) benchPredPartition = (3 / 2 : ℝ) * Real.log 2 := by
      rw [partitionEntropy_eq_sum, show (Finset.univ : Finset (Fin 4)).card = 4 from rfl,
        Fin.sum_univ_three]
      change logRatioTerm 1 4 4 + logRatioTerm 1 4 4 + logRatioTerm 2 4 4 = (3 / 2 : ℝ) * Real.log 2
      unfold logRatioTerm; norm_num [hlog14, hlog12]; ring
    have hHKC : condPartitionEntropy (Finset.univ : Finset (Fin 4))
        (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 2))
        benchPredPartition benchTruePartition = (1 / 2 : ℝ) * Real.log 2 := by
      rw [condPartitionEntropy_eq_sum, show (Finset.univ : Finset (Fin 4)).card = 4 from rfl,
        Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
      change (logRatioTerm 1 2 4 + logRatioTerm 1 2 4 + logRatioTerm 0 2 4) +
        (logRatioTerm 0 2 4 + logRatioTerm 0 2 4 + logRatioTerm 2 2 4) = (1 / 2 : ℝ) * Real.log 2
      unfold logRatioTerm; norm_num [hlog12]; ring
    rw [completeness_def, hHK, hHKC]
    split_ifs with hz
    · exfalso; exact mul_ne_zero (by norm_num) hlog2 hz
    · field_simp [hlog2]; ring
  have hari : adjustedRandIndex Finset.univ Finset.univ Finset.univ
      benchTruePartition benchPredPartition = 4 / 7 := by
    rw [adjustedRandIndex_eq_formula, show (Finset.univ : Finset (Fin 4)).card = 4 from rfl,
      Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_two,
      Fin.sum_univ_three]
    change (((pairCount 1 + pairCount 1 + pairCount 0) +
        (pairCount 0 + pairCount 0 + pairCount 2)) -
        (pairCount 2 + pairCount 2) * (pairCount 1 + pairCount 1 + pairCount 2) / pairCount 4) /
      ((1 / 2 : ℝ) * ((pairCount 2 + pairCount 2) + (pairCount 1 + pairCount 1 + pairCount 2)) -
        (pairCount 2 + pairCount 2) * (pairCount 1 + pairCount 1 + pairCount 2) / pairCount 4) =
      4 / 7
    norm_num [pairCount_eq_mul_sub_one_div_two]
  refine ⟨hari, hhom, hcomp, ?_⟩
  rw [vMeasure_def, hhom, hcomp]; norm_num

/-- On the orthogonal 4-element benchmark pair `(benchTruePartition, benchCrossPartition)`, the
Adjusted Rand Index is strictly negative ($\mathrm{ARI} = -1 / 2$), demonstrating below-chance pair
agreement. -/
theorem benchmark_cross_adjustedRandIndex_neg :
    adjustedRandIndex Finset.univ Finset.univ Finset.univ
      benchTruePartition benchCrossPartition = -1 / 2 := by
  rw [adjustedRandIndex_eq_formula, show (Finset.univ : Finset (Fin 4)).card = 4 from rfl,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  change (((pairCount 1 + pairCount 1) + (pairCount 1 + pairCount 1)) -
      (pairCount 2 + pairCount 2) * (pairCount 2 + pairCount 2) / pairCount 4) /
    ((1 / 2 : ℝ) * ((pairCount 2 + pairCount 2) + (pairCount 2 + pairCount 2)) -
      (pairCount 2 + pairCount 2) * (pairCount 2 + pairCount 2) / pairCount 4) = -1 / 2
  norm_num [pairCount_eq_mul_sub_one_div_two]

end Benchmark

end Papers.arxiv_2605_14288
