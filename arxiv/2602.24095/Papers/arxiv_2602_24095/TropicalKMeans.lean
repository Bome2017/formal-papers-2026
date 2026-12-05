module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Lenzen, Lena Weis, "Tropical
   $k$-means clustering for phylogenetic trees", arXiv:2602.24095,
   https://arxiv.org/abs/2602.24095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2602_24095.BergmanTrees
public import PaperLib.Statistics.Clustering.CompetitiveRatio
import Mathlib.Tactic.FinCases

/-!
# Tropical $k$-Means and $k$-Means++ Clustering

Formalizes Section 3 (`sec:tropical-k-means`, L843–1056) of Fabian Lenzen and Lena Weis,
"Tropical $k$-means clustering for phylogenetic trees" (`arXiv:2602.24095`, 2026):
multi-center, optimal $k$-center, and partition Fermat–Weber losses; tie-preserving tropical Lloyd
iteration via `tropicalMedian`; monotone/strict descent, finite termination at a generalized CVT,
and `bergmanFanKN X` centroid closure; the four-site local-optimum example; the modified
Comăneci–Joswig example; and the $2n(2 + \log k)$ competitive bound for tropical $k$-means++.

## Main declarations & source correspondence (`notes.tex`, `sec:tropical-k-means`)

- Objectives & Algorithm 1 (`eq:clustering-objective-func` L848–867, `al:kmedian` L875–898):
  `tropMultiCenterLoss`, `optTropMultiCenterLoss`, `tropPartitionLoss`, `tropInitAssign`,
  `tropLloydStep`, `tropLloydRun`, `tropLloydLoss`, `tropLloydClusters`, `tropKMeansPPFinalAssign`,
  `tropLloydLoss_eq_tropPartitionLoss`, `optTropMultiCenterLoss_le_tropLloydLoss`.
- Convergence & Bergman fan closure (`prop:convergence` L903–931): `tropLloydLoss_step_le`,
  `tropLloydLoss_step_lt`, `tropicalKMeans_terminates`, `tropicalKMeans_centroids_mem_bergmanFanKN`.
- Examples (`ex:local-optimum` L934–1004, modified Comăneci–Joswig L1009–1034):
  `localOptSites`, `exampleLocalOptimum`, `cjModSites`, `cjModTargetMedian`,
  `exampleModifiedComaneciJoswig`.
- Competitive bound (`thm:competitive` L1036–1055): `isDirectedQuasiMetric_tropicalAsymDist`,
  `tropicalKMeansPP_expected_loss_le`, `tropicalKMeansPP_expected_loss_le_opt`,
  `tropicalKMeansPP_competitive_factor_le`.
- Errata (`Errata.lean`): `fig:local-optimum` (L993–999) has $d_\Delta(v_2, v_1) = 3$,
  $d_\Delta(v_2, c_1^*) = 1$, $d_\Delta(v_1, c_2^*) = 7$ (clusters, medians, and losses $6$ vs $4$
  hold); L1025–1026 has $d_\Delta(v_4, (9, -6, -3)^\top) = 21 > 12 = d_\Delta(v_4, v_6)$, and L1032
  isolates `{v_3}` under coordinatewise maxima iff $\alpha > 40$.
-/
public section
open scoped BigOperators
namespace Papers.arxiv_2602_24095
open Tropical ProbabilityTheory

/-! ### Tropical Clustering Objectives and Tropical Lloyd Iteration -/

section ClusterCollection
/-- Finite family of nonempty clusters induced on `S` by `assign : {s // s ∈ S} → Fin k`. -/
noncomputable def tropLloydClusters {ι : Type*} (S : Finset (TropicalTorus ι)) {k : ℕ}
    (assign : {s // s ∈ S} → Fin k) : Finset (Finset (TropicalTorus ι)) := by
  classical exact (Finset.univ.image (lloydCluster S assign)).filter Finset.Nonempty
theorem tropLloydClusters_def {ι : Type*} (S : Finset (TropicalTorus ι)) {k : ℕ}
    (assign : {s // s ∈ S} → Fin k) : tropLloydClusters S assign = by
      classical exact (Finset.univ.image (lloydCluster S assign)).filter Finset.Nonempty := by rfl
@[simp] theorem mem_tropLloydClusters_iff {ι : Type*} (S : Finset (TropicalTorus ι)) {k : ℕ}
    (assign : {s // s ∈ S} → Fin k) (C : Finset (TropicalTorus ι)) :
    C ∈ tropLloydClusters S assign ↔ C.Nonempty ∧ ∃ j : Fin k, lloydCluster S assign j = C := by
  classical
  rw [tropLloydClusters_def, Finset.mem_filter, Finset.mem_image]
  exact ⟨fun ⟨⟨j, _, hj⟩, hne⟩ ↦ ⟨hne, j, hj⟩, fun ⟨hne, j, hj⟩ ↦ ⟨⟨j, Finset.mem_univ j, hj⟩, hne⟩⟩
private theorem lloydCluster_injOn_nonempty {ι : Type*} (S : Finset (TropicalTorus ι)) {k : ℕ}
    (assign : {s // s ∈ S} → Fin k) :
    Set.InjOn (lloydCluster S assign) {j : Fin k | (lloydCluster S assign j).Nonempty} :=
  fun j₁ ⟨x, hx₁⟩ j₂ _ heq ↦ ((mem_lloydCluster_iff S assign j₁ x).mp hx₁).2.symm.trans
    ((mem_lloydCluster_iff S assign j₂ x).mp (heq ▸ hx₁)).2

/-- Partition clustering loss $\ell(\mathcal{C}) = \sum_{C \in P} \sum_{s \in C} d_\Delta(s, \mu_C)$
evaluating each cluster `C ∈ P` at its tropical median `tropicalMedian C`. -/
noncomputable def tropPartitionLoss {ι : Type*} [Fintype ι]
    (P : Finset (Finset (TropicalTorus ι))) : ℝ := ∑ C ∈ P, fermatWeberScore C (tropicalMedian C)
theorem tropPartitionLoss_def {ι : Type*} [Fintype ι] (P : Finset (Finset (TropicalTorus ι))) :
    tropPartitionLoss P = ∑ C ∈ P, fermatWeberScore C (tropicalMedian C) := by rfl
@[simp] theorem tropPartitionLoss_apply {ι : Type*} [Fintype ι]
    (P : Finset (Finset (TropicalTorus ι))) :
    tropPartitionLoss P = ∑ C ∈ P, fermatWeberScore C (tropicalMedian C) := by rfl
/-- `tropPartitionLoss P` equals the sum of Fermat–Weber minimum values across `C ∈ P`. -/
theorem tropPartitionLoss_eq_sum_fermatWeberValue {ι : Type*} [Fintype ι]
    (P : Finset (Finset (TropicalTorus ι))) :
    tropPartitionLoss P = ∑ C ∈ P, fermatWeberValue C := by
  rw [tropPartitionLoss_def]; exact Finset.sum_congr rfl fun C _ ↦ fermatWeberScore_tropicalMedian C
/-- Nonnegativity of `tropPartitionLoss`. -/
theorem tropPartitionLoss_nonneg {ι : Type*} [Fintype ι] (P : Finset (Finset (TropicalTorus ι))) :
    0 ≤ tropPartitionLoss P := by
  rw [tropPartitionLoss_def]; exact Finset.sum_nonneg fun C _ ↦ fermatWeberScore_nonneg C _
end ClusterCollection

section ObjectivesAndConvergence
variable {ι : Type*} [Fintype ι] (S : Finset (TropicalTorus ι))

/-- Multi-center tropical clustering objective $\sum_{s \in S} \min_i d_\Delta(s, c_i)$. -/
noncomputable def tropMultiCenterLoss {k : ℕ} [NeZero k] (c : Fin k → TropicalTorus ι) : ℝ :=
  multiCenterLoss S tropicalAsymDist c
theorem tropMultiCenterLoss_def {k : ℕ} [NeZero k] (c : Fin k → TropicalTorus ι) :
    tropMultiCenterLoss S c = multiCenterLoss S tropicalAsymDist c := by rfl
@[simp] theorem tropMultiCenterLoss_apply {k : ℕ} [NeZero k] (c : Fin k → TropicalTorus ι) :
    tropMultiCenterLoss S c =
      ∑ s ∈ S, Finset.univ.inf' Finset.univ_nonempty (fun i ↦ tropicalAsymDist s (c i)) := by
  rw [tropMultiCenterLoss_def, multiCenterLoss_apply]
/-- Nonnegativity of `tropMultiCenterLoss`. -/
theorem tropMultiCenterLoss_nonneg {k : ℕ} [NeZero k] (c : Fin k → TropicalTorus ι) :
    0 ≤ tropMultiCenterLoss S c := by
  rw [tropMultiCenterLoss_def]; exact multiCenterLoss_nonneg fun s _ _ ↦ tropicalAsymDist_nonneg s _
/-- Optimal `k`-center tropical clustering loss $\inf_c \sum_{s \in S} \min_i d_\Delta(s, c_i)$. -/
noncomputable def optTropMultiCenterLoss (k : ℕ) [NeZero k] : ℝ :=
  sInf (Set.range (tropMultiCenterLoss S (k := k)))
theorem optTropMultiCenterLoss_def (k : ℕ) [NeZero k] :
    optTropMultiCenterLoss S k = sInf (Set.range (tropMultiCenterLoss S (k := k))) := by rfl
/-- Nonnegativity of `optTropMultiCenterLoss`. -/
theorem optTropMultiCenterLoss_nonneg (k : ℕ) [NeZero k] : 0 ≤ optTropMultiCenterLoss S k := by
  rw [optTropMultiCenterLoss_def]
  exact le_csInf ⟨tropMultiCenterLoss S (fun _ : Fin k ↦ 0), (fun _ ↦ 0), rfl⟩
    fun _ ⟨c, hc⟩ ↦ hc ▸ tropMultiCenterLoss_nonneg S c
/-- Upper bound on `optTropMultiCenterLoss` from any `k`-tuple of candidate centers `c`. -/
theorem optTropMultiCenterLoss_le {k : ℕ} [NeZero k] (c : Fin k → TropicalTorus ι) :
    optTropMultiCenterLoss S k ≤ tropMultiCenterLoss S c := by
  rw [optTropMultiCenterLoss_def]
  exact csInf_le ⟨0, fun _ ⟨c', hc'⟩ ↦ hc' ▸ tropMultiCenterLoss_nonneg S c'⟩ ⟨c, rfl⟩
/-- Initial nearest-centroid Voronoi assignment of `S` with respect to initial centroids `c₀`. -/
noncomputable def tropInitAssign {k : ℕ} [NeZero k] (c₀ : Fin k → TropicalTorus ι)
    (s : {s // s ∈ S}) : Fin k := genVoronoiAssign tropicalAsymDist c₀ s.1
theorem tropInitAssign_def {k : ℕ} [NeZero k] (c₀ : Fin k → TropicalTorus ι) :
    tropInitAssign S c₀ = fun s ↦ genVoronoiAssign tropicalAsymDist c₀ s.1 := by rfl
@[simp] theorem tropInitAssign_apply {k : ℕ} [NeZero k] (c₀ : Fin k → TropicalTorus ι)
    (s : {s // s ∈ S}) : tropInitAssign S c₀ s = genVoronoiAssign tropicalAsymDist c₀ s.1 := by rfl
/-- One tie-preserving iteration of tropical `k`-means clustering via `tropicalMedian`. -/
noncomputable def tropLloydStep {k : ℕ} [NeZero k] (assign : {s // s ∈ S} → Fin k) :
    {s // s ∈ S} → Fin k := lloydClusterStep tropicalAsymDist S tropicalMedian assign
theorem tropLloydStep_def {k : ℕ} [NeZero k] (assign : {s // s ∈ S} → Fin k) :
    tropLloydStep S assign = lloydClusterStep tropicalAsymDist S tropicalMedian assign := by rfl
/-- Bounded-step tropical `k`-means runner stopping at any assignment fixed point. -/
noncomputable def tropLloydRun {k : ℕ} [NeZero k] (n : ℕ) (assign : {s // s ∈ S} → Fin k) :
    {s // s ∈ S} → Fin k := lloydRun tropicalAsymDist S tropicalMedian n assign
theorem tropLloydRun_def {k : ℕ} [NeZero k] (n : ℕ) (assign : {s // s ∈ S} → Fin k) :
    tropLloydRun S n assign = lloydRun tropicalAsymDist S tropicalMedian n assign := by rfl
@[simp] theorem tropLloydRun_zero {k : ℕ} [NeZero k] (assign : {s // s ∈ S} → Fin k) :
    tropLloydRun S 0 assign = assign := by rw [tropLloydRun_def, lloydRun_zero]
/-- Total tropical clustering loss of `assign` evaluated at its cluster tropical medians. -/
noncomputable def tropLloydLoss {k : ℕ} (assign : {s // s ∈ S} → Fin k) : ℝ :=
  lloydClusterLoss S tropicalAsymDist tropicalMedian assign
theorem tropLloydLoss_def {k : ℕ} (assign : {s // s ∈ S} → Fin k) :
    tropLloydLoss S assign = lloydClusterLoss S tropicalAsymDist tropicalMedian assign := by rfl
/-- Nonnegativity of `tropLloydLoss`. -/
theorem tropLloydLoss_nonneg {k : ℕ} (assign : {s // s ∈ S} → Fin k) :
    0 ≤ tropLloydLoss S assign := by
  rw [tropLloydLoss_def, lloydClusterLoss_apply]
  exact Finset.sum_nonneg fun s _ ↦ tropicalAsymDist_nonneg s.1 _
/-- Final cluster assignment from initial centers `c₀` after `k ^ S.card` tropical Lloyd steps. -/
noncomputable def tropKMeansPPFinalAssign {k : ℕ} [NeZero k] (c₀ : Fin k → TropicalTorus ι) :
    {s // s ∈ S} → Fin k := tropLloydRun S (k ^ S.card) (tropInitAssign S c₀)
theorem tropKMeansPPFinalAssign_def {k : ℕ} [NeZero k] (c₀ : Fin k → TropicalTorus ι) :
    tropKMeansPPFinalAssign S c₀ = tropLloydRun S (k ^ S.card) (tropInitAssign S c₀) := by rfl

/-- Equivalence of `tropLloydLoss` and `tropPartitionLoss` over `tropLloydClusters S assign`. -/
theorem tropLloydLoss_eq_tropPartitionLoss {k : ℕ} (assign : {s // s ∈ S} → Fin k) :
    tropLloydLoss S assign = tropPartitionLoss (tropLloydClusters S assign) := by
  classical
  rw [tropLloydLoss_def, lloydClusterLoss_eq_sum_clusters, tropPartitionLoss_def]
  let J := Finset.univ.filter fun j : Fin k ↦ (lloydCluster S assign j).Nonempty
  have hscore : ∑ j : Fin k, genClusterLoss tropicalAsymDist (lloydCluster S assign j)
        (lloydCentroids S tropicalMedian assign j) =
      ∑ j ∈ J, fermatWeberScore (lloydCluster S assign j)
        (tropicalMedian (lloydCluster S assign j)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin k ↦ (lloydCluster S assign j).Nonempty), Finset.sum_eq_zero
      (s := Finset.univ.filter fun j : Fin k ↦ ¬ (lloydCluster S assign j).Nonempty) fun j hj ↦ by
        rw [Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hj).2, genClusterLoss_empty],
      add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [lloydCentroids_apply, genClusterLoss_apply, fermatWeberScore_apply]
  have himg : tropLloydClusters S assign = J.image (lloydCluster S assign) := Finset.ext fun C ↦ by
    rw [mem_tropLloydClusters_iff, Finset.mem_image]
    exact ⟨fun ⟨hne, j, hj⟩ ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj ▸ hne⟩, hj⟩,
      fun ⟨j, hj, hjC⟩ ↦ ⟨hjC ▸ (Finset.mem_filter.mp hj).2, j, hjC⟩⟩
  rw [hscore, himg, Finset.sum_image]
  exact fun j₁ hj₁ j₂ hj₂ h ↦ lloydCluster_injOn_nonempty S assign
    (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2 h

/-- Any assignment's tropical Lloyd loss is bounded below by `optTropMultiCenterLoss S k`. -/
theorem optTropMultiCenterLoss_le_tropLloydLoss {k : ℕ} [NeZero k]
    (assign : {s // s ∈ S} → Fin k) : optTropMultiCenterLoss S k ≤ tropLloydLoss S assign := by
  let c := lloydCentroids S tropicalMedian assign
  refine (optTropMultiCenterLoss_le S c).trans ?_
  rw [tropMultiCenterLoss_apply, ← Finset.sum_attach S, tropLloydLoss_def, lloydClusterLoss_apply]
  exact Finset.sum_le_sum fun s _ ↦
    Finset.inf'_le (fun i ↦ tropicalAsymDist s.1 (c i)) (Finset.mem_univ (assign s))
/-- Monotone loss descent under one iteration of `tropLloydStep`. -/
theorem tropLloydLoss_step_le {k : ℕ} [NeZero k] (assign : {s // s ∈ S} → Fin k) :
    tropLloydLoss S (tropLloydStep S assign) ≤ tropLloydLoss S assign := by
  rw [tropLloydLoss_def, tropLloydLoss_def, tropLloydStep_def]
  exact lloydClusterLoss_lloydClusterStep_le S tropicalAsymDist tropicalMedian
    (fun C _ _ ↦ isGenCentroid_tropicalMedian C) assign
/-- Strict loss descent whenever `tropLloydStep` modifies the cluster assignment. -/
theorem tropLloydLoss_step_lt {k : ℕ} [NeZero k] {assign : {s // s ∈ S} → Fin k}
    (hchg : tropLloydStep S assign ≠ assign) :
    tropLloydLoss S (tropLloydStep S assign) < tropLloydLoss S assign := by
  rw [tropLloydLoss_def, tropLloydLoss_def, tropLloydStep_def]; rw [tropLloydStep_def] at hchg
  exact lloydClusterLoss_lloydClusterStep_lt S tropicalAsymDist tropicalMedian
    (fun C _ _ ↦ isGenCentroid_tropicalMedian C) hchg
/-- Tropical `k`-means clustering reaches a fixed point in at most `k ^ S.card` iterations,
forming an indexed generalized centroidal Voronoi tessellation (`IsIndexedGenCVT`) with final loss
bounded above by the initial multi-center loss for any seeding `c₀`. -/
theorem tropicalKMeans_terminates {k : ℕ} [NeZero k] (assign : {s // s ∈ S} → Fin k) :
    tropLloydStep S (tropLloydRun S (k ^ S.card) assign) = tropLloydRun S (k ^ S.card) assign ∧
      IsIndexedGenCVT tropicalAsymDist Subtype.val (fun _ ↦ Set.univ)
        (tropLloydRun S (k ^ S.card) assign)
        (lloydCentroids S tropicalMedian (tropLloydRun S (k ^ S.card) assign)) ∧
      tropLloydLoss S (tropLloydRun S (k ^ S.card) assign) ≤ tropLloydLoss S assign ∧
      ∀ c₀ : Fin k → TropicalTorus ι,
        tropLloydLoss S (tropLloydRun S (k ^ S.card) (tropInitAssign S c₀)) ≤
          tropMultiCenterLoss S c₀ := by
  have hφ : ∀ C : Finset (TropicalTorus ι), C.Nonempty → C ⊆ S →
      IsGenCentroid tropicalAsymDist Set.univ C (tropicalMedian C) :=
    fun C _ _ ↦ isGenCentroid_tropicalMedian C
  have hfix := lloydClusterStep_lloydRun_eq tropicalAsymDist S tropicalMedian hφ assign
  refine ⟨by rw [tropLloydStep_def, tropLloydRun_def]; exact hfix, ?_, ?_, fun c₀ ↦ ?_⟩
  · rw [tropLloydRun_def]; exact isIndexedGenCVT_of_lloydClusterStep_eq _ S _ hφ hfix
  · rw [tropLloydLoss_def, tropLloydLoss_def, tropLloydRun_def]
    exact lloydClusterLoss_lloydRun_le S tropicalAsymDist tropicalMedian hφ (k ^ S.card) assign
  · rw [tropLloydLoss_def, tropLloydRun_def, tropInitAssign_def, tropMultiCenterLoss_def]
    exact lloydClusterLoss_lloydRun_init_le S tropicalAsymDist tropicalMedian hφ c₀
end ObjectivesAndConvergence

/-- Nonempty cluster centroids of sites in `bergmanFanKN X` remain in `bergmanFanKN X`. -/
theorem tropicalKMeans_centroids_mem_bergmanFanKN {X : Type*} [Fintype X] [DecidableEq X]
    {S : Finset (TropicalTorus (TaxonPair X))}
    (hSub : (S : Set (TropicalTorus (TaxonPair X))) ⊆ bergmanFanKN X)
    {k : ℕ} (assign : {s // s ∈ S} → Fin k) {j : Fin k} (hne : (lloydCluster S assign j).Nonempty) :
    lloydCentroids S tropicalMedian assign j ∈ bergmanFanKN X := by
  rw [lloydCentroids_apply]
  exact tropicalMedian_mem_bergmanFanKN hne
    ((Finset.coe_subset.mpr (lloydCluster_subset S assign j)).trans hSub)

/-! ### Private `Fin 3` Torus and Two-Cluster Helpers -/

section FinThreeHelpers
private theorem fin3_le_max (f : Fin 3 → ℝ) (i : Fin 3) : f i ≤ max (f 0) (max (f 1) (f 2)) := by
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)
private theorem fin3_sup'_eq_max (f : Fin 3 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (max (f 1) (f 2)) :=
  le_antisymm (Finset.sup'_le _ _ fun i _ ↦ fin3_le_max f i)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0))
      (max_le (Finset.le_sup' f (Finset.mem_univ 1)) (Finset.le_sup' f (Finset.mem_univ 2))))
private theorem fin3_asymDist_mk (x y : Fin 3 → ℝ) :
    tropicalAsymDist (TropicalTorus.mk x) (TropicalTorus.mk y) =
      (y 0 - x 0) + (y 1 - x 1) + (y 2 - x 2) +
        3 * max (x 0 - y 0) (max (x 1 - y 1) (x 2 - y 2)) := by
  rw [tropicalAsymDist_mk, rawTropicalAsymDist_of_nonempty,
    Fin.sum_univ_three, Fintype.card_fin, fin3_sup'_eq_max]; ring
private theorem fin3_dist_lt {x c₁ c₂ : Fin 3 → ℝ} (j : Fin 3)
    (h0 : c₁ 0 + c₁ 1 + c₁ 2 + 3 * (x 0 - c₁ 0) <
      c₂ 0 + c₂ 1 + c₂ 2 + 3 * (x j - c₂ j) := by dsimp; linarith)
    (h1 : c₁ 0 + c₁ 1 + c₁ 2 + 3 * (x 1 - c₁ 1) <
      c₂ 0 + c₂ 1 + c₂ 2 + 3 * (x j - c₂ j) := by dsimp; linarith)
    (h2 : c₁ 0 + c₁ 1 + c₁ 2 + 3 * (x 2 - c₁ 2) <
      c₂ 0 + c₂ 1 + c₂ 2 + 3 * (x j - c₂ j) := by dsimp; linarith) :
    tropicalAsymDist (TropicalTorus.mk x) (TropicalTorus.mk c₁) <
      tropicalAsymDist (TropicalTorus.mk x) (TropicalTorus.mk c₂) := by
  rw [fin3_asymDist_mk, fin3_asymDist_mk]
  have hm₁ : max (x 0 - c₁ 0) (max (x 1 - c₁ 1) (x 2 - c₁ 2)) <
      (c₂ 0 + c₂ 1 + c₂ 2 + 3 * (x j - c₂ j) - (c₁ 0 + c₁ 1 + c₁ 2)) / 3 :=
    max_lt (by linarith) (max_lt (by linarith) (by linarith))
  linarith [fin3_le_max (fun k ↦ x k - c₂ k) j]
private theorem fin3_mk_eq_imp_sub_eq {x y : Fin 3 → ℝ}
    (h : TropicalTorus.mk x = TropicalTorus.mk y) :
    x 0 - y 0 = x 2 - y 2 ∧ x 1 - y 1 = x 2 - y 2 := by
  obtain ⟨c, hc⟩ := TropicalTorus.mk_eq_mk_iff.mp h
  exact ⟨(hc 0).trans (hc 2).symm, (hc 1).trans (hc 2).symm⟩
private theorem fin3_zero_sum_mk_ne {x y : Fin 3 → ℝ}
    (hx : x 0 + x 1 + x 2 = 0 := by dsimp; ring) (hy : y 0 + y 1 + y 2 = 0 := by dsimp; ring)
    (hne : x 2 ≠ y 2 := by dsimp; linarith) :
    TropicalTorus.mk x ≠ TropicalTorus.mk y := fun heq ↦ by
  obtain ⟨c, hc⟩ := TropicalTorus.mk_eq_mk_iff.mp heq; exact hne (by linarith [hc 0, hc 1, hc 2])
private theorem fw_singleton_of_unique_min {ι : Type*} [Fintype ι]
    {C : Finset (TropicalTorus ι)} {x₀ : TropicalTorus ι} {val : ℝ}
    (hval : fermatWeberScore C x₀ = val)
    (hlb : ∀ y : ι → ℝ, val ≤ fermatWeberScore C (TropicalTorus.mk y) ∧
      (fermatWeberScore C (TropicalTorus.mk y) = val → TropicalTorus.mk y = x₀)) :
    fermatWeberValue C = val ∧ fermatWeberSet C = {x₀} ∧ tropicalMedian C = x₀ := by
  have hall : ∀ q : TropicalTorus ι, val ≤ fermatWeberScore C q ∧
      (fermatWeberScore C q = val → q = x₀) := fun q ↦ by
    obtain ⟨y, rfl⟩ := TropicalTorus.exists_mk q; exact hlb y
  have hfw_val : fermatWeberValue C = val := le_antisymm (hval ▸ fermatWeberValue_le_score C x₀)
    (le_csInf ⟨fermatWeberScore C x₀, x₀, rfl⟩ fun _ ⟨q, hq⟩ ↦ hq ▸ (hall q).1)
  have hfw_set : fermatWeberSet C = {x₀} := Set.ext fun q ↦ by
    rw [mem_fermatWeberSet_iff, hfw_val, Set.mem_singleton_iff]
    exact ⟨(hall q).2, fun hq ↦ hq ▸ hval⟩
  have hmem := tropicalMedian_mem_fermatWeberSet C
  rw [hfw_set, Set.mem_singleton_iff] at hmem; exact ⟨hfw_val, hfw_set, hmem⟩
private theorem fin3_pair_fw_eq {C : Finset (TropicalTorus (Fin 3))} {u v z : Fin 3 → ℝ} {val : ℝ}
    (huv : TropicalTorus.mk u ≠ TropicalTorus.mk v)
    (hC : (C : Set (TropicalTorus (Fin 3))) = {TropicalTorus.mk u, TropicalTorus.mk v})
    (iu ju iv jv kz : Fin 3)
    (hlb : ∀ y : Fin 3 → ℝ,
      let mu := max (u 0 - y 0) (max (u 1 - y 1) (u 2 - y 2))
      let mv := max (v 0 - y 0) (max (v 1 - y 1) (v 2 - y 2))
      u iu - y iu ≤ mu → u ju - y ju ≤ mu → v iv - y iv ≤ mv → v jv - y jv ≤ mv →
      let d := (y 0 - u 0 + (y 1 - u 1) + (y 2 - u 2) + 3 * mu) +
        (y 0 - v 0 + (y 1 - v 1) + (y 2 - v 2) + 3 * mv)
      val ≤ d ∧ (d = val → ∀ i, y i - z i = y kz - z kz))
    (hval : tropicalAsymDist (TropicalTorus.mk u) (TropicalTorus.mk z) +
      tropicalAsymDist (TropicalTorus.mk v) (TropicalTorus.mk z) = val := by
        rw [fin3_asymDist_mk, fin3_asymDist_mk]; norm_num) :
    fermatWeberValue C = val ∧ fermatWeberSet C = {TropicalTorus.mk z} ∧
      tropicalMedian C = TropicalTorus.mk z := by
  have hsum : ∀ q, fermatWeberScore C q =
      tropicalAsymDist (TropicalTorus.mk u) q + tropicalAsymDist (TropicalTorus.mk v) q :=
    fun q ↦ by
    classical
    rw [fermatWeberScore_apply, show C = {TropicalTorus.mk u, TropicalTorus.mk v} from
      Finset.coe_injective (by simpa using hC), Finset.sum_pair huv]
  refine fw_singleton_of_unique_min (by rw [hsum, hval]) fun y ↦ ?_
  rw [hsum, fin3_asymDist_mk, fin3_asymDist_mk]
  obtain ⟨hge, heq⟩ := hlb y (fin3_le_max (fun k ↦ u k - y k) iu)
    (fin3_le_max (fun k ↦ u k - y k) ju) (fin3_le_max (fun k ↦ v k - y k) iv)
    (fin3_le_max (fun k ↦ v k - y k) jv)
  exact ⟨hge, fun h ↦ TropicalTorus.mk_eq_mk_iff.mpr ⟨y kz - z kz, heq h⟩⟩
private theorem tropInitAssign_two_clusters {ι : Type*} [Fintype ι]
    {S T₀ T₁ : Finset (TropicalTorus ι)} (c₀ c₁ : TropicalTorus ι)
    (hu : ∀ x, x ∈ S ↔ x ∈ T₀ ∨ x ∈ T₁)
    (h0 : ∀ x ∈ T₀, tropicalAsymDist x c₀ < tropicalAsymDist x c₁)
    (h1 : ∀ x ∈ T₁, tropicalAsymDist x c₁ < tropicalAsymDist x c₀) :
    lloydCluster S (tropInitAssign S ![c₀, c₁]) 0 = T₀ ∧
      lloydCluster S (tropInitAssign S ![c₀, c₁]) 1 = T₁ := by
  have hv0 : ∀ {s}, tropicalAsymDist s c₀ < tropicalAsymDist s c₁ →
      genVoronoiAssign tropicalAsymDist ![c₀, c₁] s = 0 := fun hlt ↦
    genVoronoiAssign_eq_of_strict _ ![c₀, c₁] fun j hj ↦ by
      fin_cases j
      · exact absurd rfl hj
      · exact hlt
  have hv1 : ∀ {s}, tropicalAsymDist s c₁ < tropicalAsymDist s c₀ →
      genVoronoiAssign tropicalAsymDist ![c₀, c₁] s = 1 := fun hlt ↦
    genVoronoiAssign_eq_of_strict _ ![c₀, c₁] fun j hj ↦ by
      fin_cases j
      · exact hlt
      · exact absurd rfl hj
  refine ⟨Finset.ext fun x ↦ ?_, Finset.ext fun x ↦ ?_⟩
  · rw [mem_lloydCluster_iff]
    refine ⟨fun ⟨hxS, heq⟩ ↦ ?_, fun hx0 ↦ ⟨(hu x).mpr (Or.inl hx0), hv0 (h0 x hx0)⟩⟩
    exact ((hu x).mp hxS).elim id fun hx1 ↦ absurd (heq.symm.trans (hv1 (h1 x hx1))) (by decide)
  · rw [mem_lloydCluster_iff]
    refine ⟨fun ⟨hxS, heq⟩ ↦ ?_, fun hx1 ↦ ⟨(hu x).mpr (Or.inr hx1), hv1 (h1 x hx1)⟩⟩
    exact ((hu x).mp hxS).elim (fun hx0 ↦ absurd ((hv0 (h0 x hx0)).symm.trans heq) (by decide)) id
private theorem assign_eq_of_lloydCluster_eq {V : Type*} {S : Finset V} {k : ℕ}
    {a₁ a₂ : {s // s ∈ S} → Fin k} (h : ∀ j, lloydCluster S a₁ j = lloydCluster S a₂ j) :
    a₁ = a₂ := funext fun ⟨x, hx⟩ ↦ by
  have hm : x ∈ lloydCluster S a₁ (a₁ ⟨x, hx⟩) := (mem_lloydCluster_iff S a₁ _ x).mpr ⟨hx, rfl⟩
  rw [h] at hm; exact ((mem_lloydCluster_iff S a₂ _ x).mp hm).2.symm
private theorem fin2_centroids_eq {ι : Type*} [Fintype ι] {S : Finset (TropicalTorus ι)}
    {a : {s // s ∈ S} → Fin 2} {m₀ m₁ : TropicalTorus ι}
    (h0 : tropicalMedian (lloydCluster S a 0) = m₀)
    (h1 : tropicalMedian (lloydCluster S a 1) = m₁) :
    lloydCentroids S tropicalMedian a = ![m₀, m₁] := funext fun j ↦ by
  fin_cases j
  · exact h0
  · exact h1
private theorem fin2_lloydLoss_eq {ι : Type*} [Fintype ι] {S : Finset (TropicalTorus ι)}
    {a : {s // s ∈ S} → Fin 2} {m₀ m₁ : TropicalTorus ι} {v₀ v₁ : ℝ}
    (hc : lloydCentroids S tropicalMedian a = ![m₀, m₁])
    (hm₀ : tropicalMedian (lloydCluster S a 0) = m₀)
    (hv₀ : fermatWeberValue (lloydCluster S a 0) = v₀)
    (hm₁ : tropicalMedian (lloydCluster S a 1) = m₁)
    (hv₁ : fermatWeberValue (lloydCluster S a 1) = v₁) :
    tropLloydLoss S a = v₀ + v₁ := by
  rw [tropLloydLoss_def, lloydClusterLoss_eq_sum_clusters, Fin.sum_univ_two, hc,
    genClusterLoss_apply, genClusterLoss_apply]
  change fermatWeberScore (lloydCluster S a 0) m₀ + fermatWeberScore (lloydCluster S a 1) m₁ = _
  rw [← hm₀, ← hm₁, fermatWeberScore_tropicalMedian, fermatWeberScore_tropicalMedian, hv₀, hv₁]
private theorem tropLloydStep_init_eq_of_centroids_eq {ι : Type*} [Fintype ι]
    (S : Finset (TropicalTorus ι)) {k : ℕ} [NeZero k] (c₀ : Fin k → TropicalTorus ι)
    (hcent : lloydCentroids S tropicalMedian (tropInitAssign S c₀) = c₀) :
    tropLloydStep S (tropInitAssign S c₀) = tropInitAssign S c₀ := by
  funext s; rw [tropLloydStep_def, lloydClusterStep_apply, hcent]
  split_ifs
  · rfl
  · exact (tropInitAssign_apply S c₀ s).symm
end FinThreeHelpers

/-! ### Suboptimal Local Minimum on Four Sites in $\mathbb{R}^3 / \mathbb{R}\mathbf{1}$ -/

section LocalOptimumExample
/-- First site `[1, 3, 0]` of the four-site local-optimum configuration. -/
noncomputable def localOptV1 : TropicalTorus (Fin 3) := TropicalTorus.mk ![1, 3, 0]
theorem localOptV1_def : localOptV1 = TropicalTorus.mk ![1, 3, 0] := by rfl
/-- Second site `[0, 3, 1]` of the four-site local-optimum configuration. -/
noncomputable def localOptV2 : TropicalTorus (Fin 3) := TropicalTorus.mk ![0, 3, 1]
theorem localOptV2_def : localOptV2 = TropicalTorus.mk ![0, 3, 1] := by rfl
/-- Third site `[0, 0, 1]` of the four-site local-optimum configuration. -/
noncomputable def localOptV3 : TropicalTorus (Fin 3) := TropicalTorus.mk ![0, 0, 1]
theorem localOptV3_def : localOptV3 = TropicalTorus.mk ![0, 0, 1] := by rfl
/-- Fourth site `[1, 0, 0]` of the four-site local-optimum configuration. -/
noncomputable def localOptV4 : TropicalTorus (Fin 3) := TropicalTorus.mk ![1, 0, 0]
theorem localOptV4_def : localOptV4 = TropicalTorus.mk ![1, 0, 0] := by rfl
/-- First optimal centroid `[0, 2, 0]` of the four-site configuration. -/
noncomputable def localOptC1Star : TropicalTorus (Fin 3) := TropicalTorus.mk ![0, 2, 0]
theorem localOptC1Star_def : localOptC1Star = TropicalTorus.mk ![0, 2, 0] := by rfl
/-- Second optimal centroid `[1, 0, 1]` of the four-site configuration. -/
noncomputable def localOptC2Star : TropicalTorus (Fin 3) := TropicalTorus.mk ![1, 0, 1]
theorem localOptC2Star_def : localOptC2Star = TropicalTorus.mk ![1, 0, 1] := by rfl
/-- Four-site dataset `{localOptV1, localOptV2, localOptV3, localOptV4}`. -/
noncomputable def localOptSites : Finset (TropicalTorus (Fin 3)) := by
  classical exact {localOptV1, localOptV2, localOptV3, localOptV4}
theorem localOptSites_def : localOptSites = by
    classical exact {localOptV1, localOptV2, localOptV3, localOptV4} := by rfl
@[simp] theorem mem_localOptSites_iff (x : TropicalTorus (Fin 3)) :
    x ∈ localOptSites ↔ x = localOptV1 ∨ x = localOptV2 ∨ x = localOptV3 ∨ x = localOptV4 := by
  classical rw [localOptSites_def]; simp only [Finset.mem_insert, Finset.mem_singleton]

private theorem localOpt_pairwise_ne :
    localOptV1 ≠ localOptV2 ∧ localOptV1 ≠ localOptV3 ∧ localOptV1 ≠ localOptV4 ∧
      localOptV2 ≠ localOptV3 ∧ localOptV2 ≠ localOptV4 ∧ localOptV3 ≠ localOptV4 := by
  have f : ∀ {x y : Fin 3 → ℝ}, ¬(x 0 - y 0 = x 2 - y 2 ∧ x 1 - y 1 = x 2 - y 2) →
      TropicalTorus.mk x ≠ TropicalTorus.mk y := fun h heq ↦ h (fin3_mk_eq_imp_sub_eq heq)
  simp only [localOptV1_def, localOptV2_def, localOptV3_def, localOptV4_def]
  exact ⟨f (by norm_num), f (by norm_num), f (by norm_num),
    f (by norm_num), f (by norm_num), f (by norm_num)⟩
private theorem sum_localOptSites (f : TropicalTorus (Fin 3) → ℝ) :
    ∑ s ∈ localOptSites, f s = f localOptV1 + f localOptV2 + f localOptV3 + f localOptV4 := by
  classical
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := localOpt_pairwise_ne
  rw [localOptSites_def, Finset.sum_insert (by simp [h12, h13, h14]),
    Finset.sum_insert (by simp [h23, h24]), Finset.sum_pair h34]; ring
private theorem localOpt_fw_pairs {C₁ C₂ C₁S C₂S : Finset (TropicalTorus (Fin 3))}
    (hC₁ : (C₁ : Set _) = {localOptV1, localOptV4}) (hC₂ : (C₂ : Set _) = {localOptV2, localOptV3})
    (hC₁S : (C₁S : Set _) = {localOptV1, localOptV2})
    (hC₂S : (C₂S : Set _) = {localOptV3, localOptV4}) :
    (fermatWeberValue C₁ = 3 ∧ fermatWeberSet C₁ = {localOptV1} ∧ tropicalMedian C₁ = localOptV1) ∧
      (fermatWeberValue C₂ = 3 ∧ fermatWeberSet C₂ = {localOptV2} ∧
        tropicalMedian C₂ = localOptV2) ∧
      (fermatWeberValue C₁S = 2 ∧ fermatWeberSet C₁S = {localOptC1Star} ∧
        tropicalMedian C₁S = localOptC1Star) ∧
      (fermatWeberValue C₂S = 2 ∧ fermatWeberSet C₂S = {localOptC2Star} ∧
        tropicalMedian C₂S = localOptC2Star) := by
  simp only [localOptV1_def, localOptV2_def, localOptV3_def, localOptV4_def, localOptC1Star_def,
    localOptC2Star_def] at hC₁ hC₂ hC₁S hC₂S ⊢
  exact ⟨fin3_pair_fw_eq localOpt_pairwise_ne.2.2.1 hC₁ 0 1 0 2 2 fun y h1 h2 h3 h4 ↦ by
      dsimp at h1 h2 h3 h4 ⊢; exact ⟨by linarith, fun _ i ↦ by fin_cases i <;> dsimp <;> linarith⟩,
    fin3_pair_fw_eq localOpt_pairwise_ne.2.2.2.1 hC₂ 1 2 0 2 0 fun y h1 h2 h3 h4 ↦ by
      dsimp at h1 h2 h3 h4 ⊢; exact ⟨by linarith, fun _ i ↦ by fin_cases i <;> dsimp <;> linarith⟩,
    fin3_pair_fw_eq localOpt_pairwise_ne.1 hC₁S 0 1 1 2 0 fun y h1 h2 h3 h4 ↦ by
      dsimp at h1 h2 h3 h4 ⊢; exact ⟨by linarith, fun _ i ↦ by fin_cases i <;> dsimp <;> linarith⟩,
    fin3_pair_fw_eq localOpt_pairwise_ne.2.2.2.2.2 hC₂S 1 2 0 1 1 fun y h1 h2 h3 h4 ↦ by
      dsimp at h1 h2 h3 h4 ⊢; exact ⟨by linarith, fun _ i ↦ by fin_cases i <;> dsimp <;> linarith⟩⟩
private theorem localOpt_diag_pair_lb (q : TropicalTorus (Fin 3)) :
    4 ≤ tropicalAsymDist localOptV1 q + tropicalAsymDist localOptV3 q ∧
      4 ≤ tropicalAsymDist localOptV2 q + tropicalAsymDist localOptV4 q := by
  obtain ⟨y, rfl⟩ := TropicalTorus.exists_mk q
  rw [localOptV1_def, localOptV2_def, localOptV3_def, localOptV4_def, fin3_asymDist_mk,
    fin3_asymDist_mk, fin3_asymDist_mk, fin3_asymDist_mk]
  let g (u : Fin 3 → ℝ) (i : Fin 3) := fin3_le_max (fun k ↦ u k - y k) i
  have h10 := g ![1, 3, 0] 0; have h11 := g ![1, 3, 0] 1
  have h21 := g ![0, 3, 1] 1; have h22 := g ![0, 3, 1] 2
  have h30 := g ![0, 0, 1] 0; have h32 := g ![0, 0, 1] 2
  have h40 := g ![1, 0, 0] 0; have h42 := g ![1, 0, 0] 2
  dsimp [g] at *; exact ⟨by linarith, by linarith⟩

/-- Tropical $2$-means clustering on `localOptSites` initialized at `![localOptV1, localOptV2]`
terminates after one iteration with clusters `{localOptV1, localOptV4}` and
`{localOptV2, localOptV3}`, unique medians `localOptV1` and `localOptV2`, and suboptimal loss `6`,
whereas `{localOptV1, localOptV2}` and `{localOptV3, localOptV4}` with unique medians
`localOptC1Star` and `localOptC2Star` achieve the global minimum `2`-center loss `4`. -/
theorem exampleLocalOptimum :
    let assign₀ := tropInitAssign localOptSites ![localOptV1, localOptV2]
    let C₁ := lloydCluster localOptSites assign₀ 0; let C₂ := lloydCluster localOptSites assign₀ 1
    let assignStar := tropInitAssign localOptSites ![localOptC1Star, localOptC2Star]
    let C₁Star := lloydCluster localOptSites assignStar 0
    let C₂Star := lloydCluster localOptSites assignStar 1
    (C₁ : Set (TropicalTorus (Fin 3))) = {localOptV1, localOptV4} ∧
      (C₂ : Set (TropicalTorus (Fin 3))) = {localOptV2, localOptV3} ∧
      fermatWeberSet C₁ = {localOptV1} ∧ fermatWeberSet C₂ = {localOptV2} ∧
      tropicalMedian C₁ = localOptV1 ∧ tropicalMedian C₂ = localOptV2 ∧
      tropLloydStep localOptSites assign₀ = assign₀ ∧ tropLloydLoss localOptSites assign₀ = 6 ∧
      (C₁Star : Set (TropicalTorus (Fin 3))) = {localOptV1, localOptV2} ∧
      (C₂Star : Set (TropicalTorus (Fin 3))) = {localOptV3, localOptV4} ∧
      fermatWeberSet C₁Star = {localOptC1Star} ∧ fermatWeberSet C₂Star = {localOptC2Star} ∧
      tropicalMedian C₁Star = localOptC1Star ∧ tropicalMedian C₂Star = localOptC2Star ∧
      tropLloydLoss localOptSites assignStar = 4 ∧
      tropMultiCenterLoss localOptSites ![localOptC1Star, localOptC2Star] = 4 ∧
      optTropMultiCenterLoss localOptSites 2 = 4 := by
  classical
  intro assign₀ C₁ C₂ assignStar C₁Star C₂Star
  have hcl₀ : C₁ = {localOptV1, localOptV4} ∧ C₂ = {localOptV2, localOptV3} :=
    tropInitAssign_two_clusters localOptV1 localOptV2
      (fun x ↦ by simp only [mem_localOptSites_iff, Finset.mem_insert, Finset.mem_singleton]; tauto)
      (fun x hx ↦ by
        rcases (by simpa using hx : x = localOptV1 ∨ x = localOptV4) with rfl | rfl <;>
          simp only [localOptV1_def, localOptV2_def, localOptV4_def, fin3_asymDist_mk] <;> norm_num)
      (fun x hx ↦ by
        rcases (by simpa using hx : x = localOptV2 ∨ x = localOptV3) with rfl | rfl <;>
          simp only [localOptV1_def, localOptV2_def, localOptV3_def, fin3_asymDist_mk] <;> norm_num)
  have hclS : C₁Star = {localOptV1, localOptV2} ∧ C₂Star = {localOptV3, localOptV4} :=
    tropInitAssign_two_clusters localOptC1Star localOptC2Star
      (fun x ↦ by simp only [mem_localOptSites_iff, Finset.mem_insert, Finset.mem_singleton]; tauto)
      (fun x hx ↦ by
        rcases (by simpa using hx : x = localOptV1 ∨ x = localOptV2) with rfl | rfl <;>
          simp only [localOptV1_def, localOptV2_def, localOptC1Star_def, localOptC2Star_def,
            fin3_asymDist_mk] <;> norm_num)
      (fun x hx ↦ by
        rcases (by simpa using hx : x = localOptV3 ∨ x = localOptV4) with rfl | rfl <;>
          simp only [localOptV3_def, localOptV4_def, localOptC1Star_def, localOptC2Star_def,
            fin3_asymDist_mk] <;> norm_num)
  have hC₁_coe : (C₁ : Set _) = {localOptV1, localOptV4} := by rw [hcl₀.1]; simp
  have hC₂_coe : (C₂ : Set _) = {localOptV2, localOptV3} := by rw [hcl₀.2]; simp
  have hC₁S_coe : (C₁Star : Set _) = {localOptV1, localOptV2} := by rw [hclS.1]; simp
  have hC₂S_coe : (C₂Star : Set _) = {localOptV3, localOptV4} := by rw [hclS.2]; simp
  obtain ⟨hfw14, hfw23, hfw12, hfw34⟩ := localOpt_fw_pairs hC₁_coe hC₂_coe hC₁S_coe hC₂S_coe
  have hcent₀ := fin2_centroids_eq hfw14.2.2 hfw23.2.2
  have hcentS := fin2_centroids_eq hfw12.2.2 hfw34.2.2
  have hfix₀ := tropLloydStep_init_eq_of_centroids_eq localOptSites ![localOptV1, localOptV2] hcent₀
  have hloss₀ : tropLloydLoss localOptSites assign₀ = 6 := by
    rw [fin2_lloydLoss_eq hcent₀ hfw14.2.2 hfw14.1 hfw23.2.2 hfw23.1]; norm_num
  have hlossS : tropLloydLoss localOptSites assignStar = 4 := by
    rw [fin2_lloydLoss_eq hcentS hfw12.2.2 hfw12.1 hfw34.2.2 hfw34.1]; norm_num
  have hmc_star : tropMultiCenterLoss localOptSites ![localOptC1Star, localOptC2Star] = 4 := by
    rw [← hlossS, tropLloydLoss_def, lloydClusterLoss_apply, hcentS,
      tropMultiCenterLoss_apply, ← Finset.sum_attach localOptSites]
    exact Finset.sum_congr rfl fun s _ ↦
      (loss_genVoronoiAssign_eq_inf' tropicalAsymDist ![localOptC1Star, localOptC2Star] s.1).symm
  have hpair_lb : ∀ {C : Finset (TropicalTorus (Fin 3))} {a b : TropicalTorus (Fin 3)} {v : ℝ},
      fermatWeberValue C = v → C = {a, b} → a ≠ b →
      ∀ q, v ≤ tropicalAsymDist a q + tropicalAsymDist b q := fun hv hC hab q ↦ by
    have h := hv ▸ fermatWeberValue_le_score _ q
    rwa [fermatWeberScore_apply, hC, Finset.sum_pair hab] at h
  have hmc_lb : ∀ c : Fin 2 → TropicalTorus (Fin 3), 4 ≤ tropMultiCenterLoss localOptSites c :=
    fun c ↦ by
      rw [tropMultiCenterLoss_apply, sum_localOptSites]
      simp_rw [← loss_genVoronoiAssign_eq_inf' tropicalAsymDist c]
      have hb12 := hpair_lb hfw12.1 hclS.1 localOpt_pairwise_ne.1
      have hb34 := hpair_lb hfw34.1 hclS.2 localOpt_pairwise_ne.2.2.2.2.2
      have hb14 := hpair_lb hfw14.1 hcl₀.1 localOpt_pairwise_ne.2.2.1
      have hb23 := hpair_lb hfw23.1 hcl₀.2 localOpt_pairwise_ne.2.2.2.1
      have hall : ∀ i₁ i₂ i₃ i₄ : Fin 2, 4 ≤ tropicalAsymDist localOptV1 (c i₁) +
          tropicalAsymDist localOptV2 (c i₂) + tropicalAsymDist localOptV3 (c i₃) +
          tropicalAsymDist localOptV4 (c i₄) := fun i₁ i₂ i₃ i₄ ↦ by
        have hnn1 := tropicalAsymDist_nonneg localOptV1 (c i₁)
        have hnn2 := tropicalAsymDist_nonneg localOptV2 (c i₂)
        have hnn3 := tropicalAsymDist_nonneg localOptV3 (c i₃)
        have hnn4 := tropicalAsymDist_nonneg localOptV4 (c i₄)
        have hd0 := localOpt_diag_pair_lb (c 0); have hd1 := localOpt_diag_pair_lb (c 1)
        fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> fin_cases i₄ <;> dsimp at * <;>
          linarith [hb12 (c 0), hb12 (c 1), hb34 (c 0), hb34 (c 1), hb14 (c 0), hb14 (c 1),
            hb23 (c 0), hb23 (c 1), hd0.1, hd0.2, hd1.1, hd1.2]
      exact hall _ _ _ _
  have hopt_eq : optTropMultiCenterLoss localOptSites 2 = 4 := le_antisymm
    (hmc_star ▸ optTropMultiCenterLoss_le localOptSites ![localOptC1Star, localOptC2Star]) (by
      rw [optTropMultiCenterLoss_def]
      exact le_csInf ⟨4, ![localOptC1Star, localOptC2Star], hmc_star⟩ fun _ ⟨c, hc⟩ ↦ hc ▸ hmc_lb c)
  exact ⟨hC₁_coe, hC₂_coe, hfw14.2.1, hfw23.2.1, hfw14.2.2, hfw23.2.2, hfix₀, hloss₀,
    hC₁S_coe, hC₂S_coe, hfw12.2.1, hfw34.2.1, hfw12.2.2, hfw34.2.2, hlossS, hmc_star, hopt_eq⟩
end LocalOptimumExample

/-! ### Modified Comăneci–Joswig Outlier-Sensitivity Example -/

section ModifiedComaneciJoswigExample
/-- First column `[14, -7, -7]` of `V_α` in the modified Comăneci–Joswig configuration. -/
noncomputable def cjModV1 : TropicalTorus (Fin 3) := TropicalTorus.mk ![14, -7, -7]
theorem cjModV1_def : cjModV1 = TropicalTorus.mk ![14, -7, -7] := by rfl
/-- Second column `[13, -14, 1]` of `V_α` in the modified Comăneci–Joswig configuration. -/
noncomputable def cjModV2 : TropicalTorus (Fin 3) := TropicalTorus.mk ![13, -14, 1]
theorem cjModV2_def : cjModV2 = TropicalTorus.mk ![13, -14, 1] := by rfl
/-- Third column `[11 - α / 2, -13 - α / 2, 2 + α]` of `V_α` parameterized by `α : ℝ`. -/
noncomputable def cjModV3 (α : ℝ) : TropicalTorus (Fin 3) :=
  TropicalTorus.mk ![11 - α / 2, -13 - α / 2, 2 + α]
theorem cjModV3_def (α : ℝ) :
    cjModV3 α = TropicalTorus.mk ![11 - α / 2, -13 - α / 2, 2 + α] := by rfl
/-- Fourth column `[10, 1, -11]` of `V_α` in the modified Comăneci–Joswig configuration. -/
noncomputable def cjModV4 : TropicalTorus (Fin 3) := TropicalTorus.mk ![10, 1, -11]
theorem cjModV4_def : cjModV4 = TropicalTorus.mk ![10, 1, -11] := by rfl
/-- Fifth column `[3, -3, 0]` of `V_α` in the modified Comăneci–Joswig configuration. -/
noncomputable def cjModV5 : TropicalTorus (Fin 3) := TropicalTorus.mk ![3, -3, 0]
theorem cjModV5_def : cjModV5 = TropicalTorus.mk ![3, -3, 0] := by rfl
/-- Sixth column `[16, -1, -15]` of `V_α` in the modified Comăneci–Joswig configuration. -/
noncomputable def cjModV6 : TropicalTorus (Fin 3) := TropicalTorus.mk ![16, -1, -15]
theorem cjModV6_def : cjModV6 = TropicalTorus.mk ![16, -1, -15] := by rfl
/-- Unique tropical median `[9, -6, -3]` of `cjModCluster5 α` for all `α ≥ 2`. -/
noncomputable def cjModTargetMedian : TropicalTorus (Fin 3) := TropicalTorus.mk ![9, -6, -3]
theorem cjModTargetMedian_def : cjModTargetMedian = TropicalTorus.mk ![9, -6, -3] := by rfl
/-- Coordinatewise maximum `[14, 1, 2 + α]` of the zero-sum representatives of `cjModCluster5 α`. -/
noncomputable def cjModPwMax1 (α : ℝ) : TropicalTorus (Fin 3) := TropicalTorus.mk ![14, 1, 2 + α]
theorem cjModPwMax1_def (α : ℝ) : cjModPwMax1 α = TropicalTorus.mk ![14, 1, 2 + α] := by rfl
/-- Coordinatewise maximum `[16, 1, 1]` of the zero-sum representatives of `cjModOutlierRest`. -/
noncomputable def cjModPwMax2 : TropicalTorus (Fin 3) := TropicalTorus.mk ![16, 1, 1]
theorem cjModPwMax2_def : cjModPwMax2 = TropicalTorus.mk ![16, 1, 1] := by rfl
/-- Six-site dataset `{cjModV1, cjModV2, cjModV3 α, cjModV4, cjModV5, cjModV6}` of `V_α`. -/
noncomputable def cjModSites (α : ℝ) : Finset (TropicalTorus (Fin 3)) := by
  classical exact {cjModV1, cjModV2, cjModV3 α, cjModV4, cjModV5, cjModV6}
theorem cjModSites_def (α : ℝ) : cjModSites α = by
    classical exact {cjModV1, cjModV2, cjModV3 α, cjModV4, cjModV5, cjModV6} := by rfl
@[simp] theorem mem_cjModSites_iff (α : ℝ) (x : TropicalTorus (Fin 3)) : x ∈ cjModSites α ↔
    x = cjModV1 ∨ x = cjModV2 ∨ x = cjModV3 α ∨ x = cjModV4 ∨ x = cjModV5 ∨ x = cjModV6 := by
  classical rw [cjModSites_def]; simp only [Finset.mem_insert, Finset.mem_singleton]
/-- Five-site subset `{cjModV1, cjModV2, cjModV3 α, cjModV4, cjModV5}` at the first A-step. -/
noncomputable def cjModCluster5 (α : ℝ) : Finset (TropicalTorus (Fin 3)) := by
  classical exact {cjModV1, cjModV2, cjModV3 α, cjModV4, cjModV5}
theorem cjModCluster5_def (α : ℝ) : cjModCluster5 α = by
    classical exact {cjModV1, cjModV2, cjModV3 α, cjModV4, cjModV5} := by rfl
@[simp] theorem mem_cjModCluster5_iff (α : ℝ) (x : TropicalTorus (Fin 3)) : x ∈ cjModCluster5 α ↔
    x = cjModV1 ∨ x = cjModV2 ∨ x = cjModV3 α ∨ x = cjModV4 ∨ x = cjModV5 := by
  classical rw [cjModCluster5_def]; simp only [Finset.mem_insert, Finset.mem_singleton]
/-- Five-site non-outlier cluster `{cjModV1, cjModV2, cjModV4, cjModV5, cjModV6}` for `α > 40`. -/
noncomputable def cjModOutlierRest : Finset (TropicalTorus (Fin 3)) := by
  classical exact {cjModV1, cjModV2, cjModV4, cjModV5, cjModV6}
theorem cjModOutlierRest_def : cjModOutlierRest = by
    classical exact {cjModV1, cjModV2, cjModV4, cjModV5, cjModV6} := by rfl
@[simp] theorem mem_cjModOutlierRest_iff (x : TropicalTorus (Fin 3)) : x ∈ cjModOutlierRest ↔
    x = cjModV1 ∨ x = cjModV2 ∨ x = cjModV4 ∨ x = cjModV5 ∨ x = cjModV6 := by
  classical rw [cjModOutlierRest_def]; simp only [Finset.mem_insert, Finset.mem_singleton]

private theorem sum_cjModCluster5 {α : ℝ} (hα : 2 ≤ α) (f : TropicalTorus (Fin 3) → ℝ) :
    ∑ s ∈ cjModCluster5 α, f s =
      f cjModV1 + f cjModV2 + f (cjModV3 α) + f cjModV4 + f cjModV5 := by
  classical
  rw [cjModCluster5_def,
    Finset.sum_insert (by simp [show cjModV1 ≠ cjModV2 from fin3_zero_sum_mk_ne,
      show cjModV1 ≠ cjModV3 α from fin3_zero_sum_mk_ne,
      show cjModV1 ≠ cjModV4 from fin3_zero_sum_mk_ne,
      show cjModV1 ≠ cjModV5 from fin3_zero_sum_mk_ne]),
    Finset.sum_insert (by simp [show cjModV2 ≠ cjModV3 α from fin3_zero_sum_mk_ne,
      show cjModV2 ≠ cjModV4 from fin3_zero_sum_mk_ne,
      show cjModV2 ≠ cjModV5 from fin3_zero_sum_mk_ne]),
    Finset.sum_insert (by simp [show cjModV3 α ≠ cjModV4 from fin3_zero_sum_mk_ne,
      show cjModV3 α ≠ cjModV5 from fin3_zero_sum_mk_ne]),
    Finset.sum_pair (show cjModV4 ≠ cjModV5 from fin3_zero_sum_mk_ne)]; ring
private theorem cjMod_fw_cluster5 {α : ℝ} (hα : 2 ≤ α) :
    fermatWeberValue (cjModCluster5 α) = 72 + 3 * α ∧
      fermatWeberSet (cjModCluster5 α) = {cjModTargetMedian} ∧
      tropicalMedian (cjModCluster5 α) = cjModTargetMedian := by
  refine fw_singleton_of_unique_min ?_ fun y ↦ ?_
  · rw [fermatWeberScore_apply, sum_cjModCluster5 hα, cjModV1_def, cjModV2_def, cjModV3_def,
      cjModV4_def, cjModV5_def, cjModTargetMedian_def]
    simp only [fin3_asymDist_mk]; dsimp
    have hm : max (11 - α / 2 - 9) (max (-13 - α / 2 - -6) (2 + α - -3)) = 2 + α - -3 :=
      le_antisymm (max_le (by linarith) (max_le (by linarith) le_rfl))
        (le_max_of_le_right (le_max_right _ _))
    rw [hm]; norm_num; ring
  · rw [fermatWeberScore_apply, sum_cjModCluster5 hα, cjModV1_def, cjModV2_def, cjModV3_def,
      cjModV4_def, cjModV5_def, cjModTargetMedian_def]
    simp only [fin3_asymDist_mk]
    let g (u : Fin 3 → ℝ) (i : Fin 3) := fin3_le_max (fun k ↦ u k - y k) i
    have h10 := g ![14, -7, -7] 0; have h20 := g ![13, -14, 1] 0; have h22 := g ![13, -14, 1] 2
    have h32 := g ![11 - α / 2, -13 - α / 2, 2 + α] 2; have h41 := g ![10, 1, -11] 1
    have h51 := g ![3, -3, 0] 1; have h52 := g ![3, -3, 0] 2
    dsimp [g] at *
    refine ⟨by linarith, fun _ ↦ TropicalTorus.mk_eq_mk_iff.mpr ⟨y 2 + 3, fun i ↦ ?_⟩⟩
    fin_cases i <;> dsimp <;> linarith

/-- Modified Comăneci–Joswig outlier-sensitivity theorem:
(1) for `α ≥ 2`, `cjModCluster5 α` has unique Fermat–Weber point and median `cjModTargetMedian`,
and the first Voronoi step from `![cjModV4, cjModV6]` yields `cjModCluster5 α` and `{cjModV6}`;
(2) for `α > 40`, coordinatewise-maximum updates `![cjModPwMax1 α, cjModV6]` isolate `{cjModV3 α}`
from `cjModOutlierRest` at the second A-step, remaining fixed at the third A-step under
`![cjModV3 α, cjModPwMax2]`. -/
theorem exampleModifiedComaneciJoswig :
    (∀ α : ℝ, 2 ≤ α →
      let assign₁ := tropInitAssign (cjModSites α) ![cjModV4, cjModV6]
      fermatWeberSet (cjModCluster5 α) = {cjModTargetMedian} ∧
        tropicalMedian (cjModCluster5 α) = cjModTargetMedian ∧
        lloydCluster (cjModSites α) assign₁ 0 = cjModCluster5 α ∧
        lloydCluster (cjModSites α) assign₁ 1 = {cjModV6} ∧
        lloydCentroids (cjModSites α) tropicalMedian assign₁ = ![cjModTargetMedian, cjModV6]) ∧
    (∀ α : ℝ, 40 < α →
      let assign₂ := tropInitAssign (cjModSites α) ![cjModPwMax1 α, cjModV6]
      let assign₃ := tropInitAssign (cjModSites α) ![cjModV3 α, cjModPwMax2]
      lloydCluster (cjModSites α) assign₂ 0 = {cjModV3 α} ∧
        lloydCluster (cjModSites α) assign₂ 1 = cjModOutlierRest ∧ assign₃ = assign₂ ∧
        lloydCluster (cjModSites α) assign₃ 0 = {cjModV3 α} ∧
        lloydCluster (cjModSites α) assign₃ 1 = cjModOutlierRest) := by
  classical
  refine ⟨fun α hα ↦ ?_, fun α hα ↦ ?_⟩
  · intro assign₁
    have hfw := cjMod_fw_cluster5 hα
    have hcl₁ : lloydCluster (cjModSites α) assign₁ 0 = cjModCluster5 α ∧
        lloydCluster (cjModSites α) assign₁ 1 = {cjModV6} :=
      tropInitAssign_two_clusters cjModV4 cjModV6
        (fun x ↦ by
          simp only [mem_cjModSites_iff, mem_cjModCluster5_iff, Finset.mem_singleton]; tauto)
        (fun x hx ↦ by
          rcases (mem_cjModCluster5_iff α x).mp hx with rfl | rfl | rfl | rfl | rfl <;>
            simp only [cjModV1_def, cjModV2_def, cjModV3_def, cjModV4_def, cjModV5_def,
              cjModV6_def] <;> exact fin3_dist_lt 2)
        (fun x hx ↦ by
          rw [Finset.mem_singleton.mp hx, cjModV6_def, cjModV4_def]; exact fin3_dist_lt 0)
    have hmed6 : tropicalMedian ({cjModV6} : Finset _) = cjModV6 := by
      have hmem := tropicalMedian_mem_fermatWeberSet ({cjModV6} : Finset _)
      rwa [fermatWeberSet_singleton, Set.mem_singleton_iff] at hmem
    exact ⟨hfw.2.1, hfw.2.2, hcl₁.1, hcl₁.2,
      fin2_centroids_eq (hcl₁.1.symm ▸ hfw.2.2) (hcl₁.2.symm ▸ hmed6)⟩
  · intro assign₂ assign₃
    have hu : ∀ x, x ∈ cjModSites α ↔ x ∈ ({cjModV3 α} : Finset _) ∨ x ∈ cjModOutlierRest :=
      fun x ↦ by
        simp only [mem_cjModSites_iff, Finset.mem_singleton, mem_cjModOutlierRest_iff]; tauto
    have hcl₂ := tropInitAssign_two_clusters (cjModPwMax1 α) cjModV6 hu
      (fun x hx ↦ by
        rw [Finset.mem_singleton.mp hx, cjModV3_def, cjModPwMax1_def, cjModV6_def]
        exact fin3_dist_lt 2)
      (fun x hx ↦ by
        rcases (mem_cjModOutlierRest_iff x).mp hx with rfl | rfl | rfl | rfl | rfl <;>
          simp only [cjModV1_def, cjModV2_def, cjModV4_def, cjModV5_def, cjModV6_def,
            cjModPwMax1_def] <;> first | exact fin3_dist_lt 0 | exact fin3_dist_lt 1)
    have hcl₃ := tropInitAssign_two_clusters (cjModV3 α) cjModPwMax2 hu
      (fun x hx ↦ by
        rw [Finset.mem_singleton.mp hx, cjModV3_def, cjModPwMax2_def]; exact fin3_dist_lt 2)
      (fun x hx ↦ by
        rcases (mem_cjModOutlierRest_iff x).mp hx with rfl | rfl | rfl | rfl | rfl <;>
          simp only [cjModV1_def, cjModV2_def, cjModV3_def, cjModV4_def, cjModV5_def, cjModV6_def,
            cjModPwMax2_def] <;> exact fin3_dist_lt 0)
    have hassign₃ : assign₃ = assign₂ := assign_eq_of_lloydCluster_eq fun j ↦ by
      fin_cases j
      · exact hcl₃.1.trans hcl₂.1.symm
      · exact hcl₃.2.trans hcl₂.2.symm
    exact ⟨hcl₂.1, hcl₂.2, hassign₃, hcl₃.1, hcl₃.2⟩
end ModifiedComaneciJoswigExample

/-! ### Competitive Expectation Bound for Tropical $k$-Means++ -/

section CompetitiveBound
/-- For `2 ≤ Fintype.card ι`, `tropicalAsymDist` on `TropicalTorus ι` is a directed quasi-metric
with skewness `(Fintype.card ι : ℝ) - 1`. -/
theorem isDirectedQuasiMetric_tropicalAsymDist {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) :
    IsDirectedQuasiMetric (tropicalAsymDist (ι := ι)) ((Fintype.card ι : ℝ) - 1) := by
  rw [isDirectedQuasiMetric_iff]
  have hcard_real : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  exact ⟨by linarith, tropicalAsymDist_self, tropicalAsymDist_nonneg,
    tropicalAsymDist_triangle, tropicalAsymDist_skewness hcard⟩
/-- Expected final loss of tropical `k`-means++ is at most
`2 * Fintype.card ι * (2 + Real.log k) * tropMultiCenterLoss S opt` for any `opt`. -/
theorem tropicalKMeansPP_expected_loss_le {ι : Type*} [Fintype ι]
    (S : Finset (TropicalTorus ι)) (hS : S.Nonempty) {k : ℕ} [NeZero k]
    (opt : Fin k → TropicalTorus ι) :
    pmfExpectation (kmeansPPCentersPMF S hS tropicalAsymDist (k - 1))
        (fun c₀ ↦ tropLloydLoss S (tropKMeansPPFinalAssign S c₀)) ≤
      2 * (Fintype.card ι : ℝ) * (2 + Real.log k) * tropMultiCenterLoss S opt := by
  rw [pmfExpectation_eq_pmfFinsetExpectation
    (support_kmeansPPCentersPMF_subset_piFinset S hS tropicalAsymDist (k - 1))]
  by_cases hcard : 2 ≤ Fintype.card ι
  · have hd := isDirectedQuasiMetric_tropicalAsymDist hcard
    have hbound := expected_lloydRun_kmeansPPCentersPMF_le S hS hd tropicalMedian
      (fun C _ _ ↦ isGenCentroid_tropicalMedian C) opt
    have hfun : (fun c₀ : Fin ((k - 1) + 1) → TropicalTorus ι ↦
          tropLloydLoss S (tropKMeansPPFinalAssign S c₀)) =
        fun c₀ ↦ lloydClusterLoss S tropicalAsymDist tropicalMedian
          (lloydRun tropicalAsymDist S tropicalMedian (((k - 1) + 1) ^ S.card)
            (fun s : {s // s ∈ S} ↦ genVoronoiAssign tropicalAsymDist c₀ s.1)) :=
      funext fun _ ↦ by
        rw [tropLloydLoss_def, tropKMeansPPFinalAssign_def, tropLloydRun_def, tropInitAssign_def]
    rw [hfun, tropMultiCenterLoss_def]; exact hbound.trans_eq (by ring)
  · have hsub_idx : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hsub : Subsingleton (TropicalTorus ι) := TropicalTorus.subsingleton_of_subsingleton_index
    have hlhs : pmfFinsetExpectation (kmeansPPCentersPMF S hS tropicalAsymDist (k - 1))
        (Fintype.piFinset fun _ : Fin ((k - 1) + 1) ↦ S)
        (fun c₀ ↦ tropLloydLoss S (tropKMeansPPFinalAssign S c₀)) = 0 := by
      rw [pmfFinsetExpectation_apply]; refine Finset.sum_eq_zero fun c₀ _ ↦ ?_
      have hloss0 : tropLloydLoss S (tropKMeansPPFinalAssign S c₀) = 0 := by
        rw [tropLloydLoss_def, lloydClusterLoss_apply]
        exact Finset.sum_eq_zero fun s _ ↦ by rw [Subsingleton.elim s.1 _, tropicalAsymDist_self]
      rw [hloss0, mul_zero]
    rw [hlhs]
    have hlog_nn : 0 ≤ Real.log (k : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k))
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (by linarith))
      (tropMultiCenterLoss_nonneg S opt)
/-- Infimum form of the tropical `k`-means++ expectation bound against `optTropMultiCenterLoss`. -/
theorem tropicalKMeansPP_expected_loss_le_opt {ι : Type*} [Fintype ι]
    (S : Finset (TropicalTorus ι)) (hS : S.Nonempty) (k : ℕ) [NeZero k] :
    pmfExpectation (kmeansPPCentersPMF S hS tropicalAsymDist (k - 1))
        (fun c₀ ↦ tropLloydLoss S (tropKMeansPPFinalAssign S c₀)) ≤
      2 * (Fintype.card ι : ℝ) * (2 + Real.log k) * optTropMultiCenterLoss S k := by
  by_cases hpos : 0 < Fintype.card ι
  · let M : ℝ := 2 * (Fintype.card ι : ℝ) * (2 + Real.log k)
    have hlog_nn : 0 ≤ Real.log (k : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k))
    have hM_pos : 0 < M := mul_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr hpos)) (by linarith)
    refine (div_le_iff₀' hM_pos).mp ?_; rw [optTropMultiCenterLoss_def]
    refine le_csInf ⟨tropMultiCenterLoss S (fun _ : Fin k ↦ 0), (fun _ ↦ 0), rfl⟩ ?_
    rintro _ ⟨opt, rfl⟩
    exact (div_le_iff₀' hM_pos).mpr (tropicalKMeansPP_expected_loss_le S hS opt)
  · have hc0 : Fintype.card ι = 0 := by omega
    have hle := tropicalKMeansPP_expected_loss_le S hS (fun _ : Fin k ↦ 0)
    simpa [hc0] using hle
/-- Competitive-factor bound for tropical `k`-means++: when `0 < optTropMultiCenterLoss S k`,
the expected competitive ratio is at most `2 * Fintype.card ι * (2 + Real.log k)`. -/
theorem tropicalKMeansPP_competitive_factor_le {ι : Type*} [Fintype ι]
    (S : Finset (TropicalTorus ι)) (hS : S.Nonempty) {k : ℕ} [NeZero k]
    (hopt : 0 < optTropMultiCenterLoss S k) :
    pmfExpectation (kmeansPPCentersPMF S hS tropicalAsymDist (k - 1))
        (fun c₀ ↦ tropLloydLoss S (tropKMeansPPFinalAssign S c₀) / optTropMultiCenterLoss S k) ≤
      2 * (Fintype.card ι : ℝ) * (2 + Real.log k) := by
  let μ := kmeansPPCentersPMF S hS tropicalAsymDist (k - 1)
  have hsupp := support_kmeansPPCentersPMF_subset_piFinset S hS tropicalAsymDist (k - 1)
  have hdiv : pmfExpectation μ
        (fun c₀ ↦ tropLloydLoss S (tropKMeansPPFinalAssign S c₀) / optTropMultiCenterLoss S k) =
      pmfExpectation μ
        (fun c₀ ↦ tropLloydLoss S (tropKMeansPPFinalAssign S c₀)) / optTropMultiCenterLoss S k := by
    rw [pmfExpectation_eq_pmfFinsetExpectation hsupp, pmfExpectation_eq_pmfFinsetExpectation hsupp,
      pmfFinsetExpectation_apply, pmfFinsetExpectation_apply, Finset.sum_div]
    exact Finset.sum_congr rfl fun c₀ _ ↦ (mul_div_assoc _ _ _).symm
  rw [hdiv]; exact (div_le_iff₀ hopt).mpr (tropicalKMeansPP_expected_loss_le_opt S hS k)
end CompetitiveBound

end Papers.arxiv_2602_24095
end
