module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy R. Lederman, David Silva-Sánchez,
   Ziling Chen, Gilles Mordant, Amnon Balanov, Tamir Bendory, "The Catastrophic Failure of The
   k-Means Algorithm in High Dimensions, and How Hartigan's Algorithm Avoids It",
   arXiv:2602.09936 (v1), https://arxiv.org/abs/2602.09936. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for Two-Cluster Gaussian Mixtures, Partitions, and Proportions

Core definitions and deterministic finite-sample identities for `arXiv:2602.09936v1`, built on
`EuclideanSpace ℝ (Fin d)`, `ProbabilityTheory.multivariateGaussian`, and the clustering
infrastructure (`ProbabilityTheory.voronoiCluster`, `ProbabilityTheory.IsClusterPartition`,
`ProbabilityTheory.clusterWCSS`, `ProbabilityTheory.partitionWCSS`) from
`PaperLib.Statistics.Clustering.KMeans`.

## Main declarations

- `otherLabel`, `cluster`, `IsNonemptyBipartition`, `clusterCentroid`, `kmeansWCSS`:
  binary cluster labeling on `Fin 2`, empirical centroids, and total WCSS objective.
- `gmmSample`, `IsTwoClusterGMM`, `IsRandomClassTwoClusterGMM`:
  two-component isotropic Gaussian mixture observational model.
- `classProportion`, `minClassProportion`, `clusterPurity`, `IsCorrectBipartition`,
  `exists_mixed_sample_of_not_correct`: ground-truth proportions, purity coefficients, partition
  correctness, and mixed-cluster witness extraction.
- `IsApproxBalanced`: $q$-approximately balanced partitions.

## Source correspondence (`main.tex`)

- `\label{model:gmm2}`: `gmmSample`, `IsTwoClusterGMM`, `IsRandomClassTwoClusterGMM`.
- `\label{eq:kmeans:loss1}`, `\label{item:current_cluster_assignment}`,
  `\label{eq:centroid_def_iter}`: `cluster`, `IsNonemptyBipartition`, `clusterCentroid`,
  `kmeansWCSS`.
- `\label{def:proportions_purity_correct}`: `classProportion`, `minClassProportion`,
  `clusterPurity`, `IsCorrectBipartition`, `exists_mixed_sample_of_not_correct`.
- `\label{def:approx_balanced_partitions}`: `IsApproxBalanced`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2602_09936

/-! ### Binary Labels and Bipartition Clusters -/

/-- The complementary cluster or class label on `Fin 2`, sending `0 ↦ 1` and `1 ↦ 0`. -/
def otherLabel (j : Fin 2) : Fin 2 := 1 - j

/-- Unfolding lemma for `otherLabel`. -/
lemma otherLabel_def (j : Fin 2) : otherLabel j = 1 - j := by rfl

@[simp, grind =]
lemma otherLabel_zero : otherLabel 0 = 1 := by rfl

@[simp, grind =]
lemma otherLabel_one : otherLabel 1 = 0 := by rfl

@[simp, grind =]
lemma otherLabel_otherLabel (j : Fin 2) : otherLabel (otherLabel j) = j := by
  fin_cases j <;> rfl

lemma otherLabel_ne (j : Fin 2) : otherLabel j ≠ j := by
  fin_cases j <;> decide

lemma fin2_eq_or_eq_otherLabel (j k : Fin 2) : k = j ∨ k = otherLabel j := by
  fin_cases j <;> fin_cases k <;> simp

lemma fin2_sum_other (j : Fin 2) {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) :
    ∑ k : Fin 2, f k = f j + f (otherLabel j) := by
  fin_cases j <;> simp [Fin.sum_univ_two, add_comm]

/-- The cluster `C_j = {i ∈ Fin n | z i = j}` induced by a binary assignment `z : Fin n → Fin 2`,
built on `ProbabilityTheory.voronoiCluster`. -/
def cluster {n : ℕ} (z : Fin n → Fin 2) (j : Fin 2) : Finset (Fin n) :=
  voronoiCluster Finset.univ z j

/-- Unfolding lemma for `cluster`. -/
lemma cluster_def {n : ℕ} (z : Fin n → Fin 2) (j : Fin 2) :
    cluster z j = voronoiCluster Finset.univ z j := by rfl

@[simp, grind =]
lemma mem_cluster_iff {n : ℕ} (z : Fin n → Fin 2) (j : Fin 2) (i : Fin n) :
    i ∈ cluster z j ↔ z i = j := by
  simp [cluster_def]

lemma isClusterPartition_cluster {n : ℕ} (z : Fin n → Fin 2) :
    IsClusterPartition (Finset.univ : Finset (Fin n)) Finset.univ (cluster z) :=
  isClusterPartition_voronoiCluster fun _ _ ↦ Finset.mem_univ _

lemma cluster_disjoint_other {n : ℕ} (z : Fin n → Fin 2) (j : Fin 2) :
    Disjoint (cluster z j) (cluster z (otherLabel j)) :=
  (isClusterPartition_cluster z).disjoint (Finset.mem_univ j)
    (Finset.mem_univ (otherLabel j)) (otherLabel_ne j).symm

lemma cluster_union_other {n : ℕ} (z : Fin n → Fin 2) (j : Fin 2) :
    cluster z j ∪ cluster z (otherLabel j) = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_cluster_iff, Finset.mem_univ, iff_true]
  exact fin2_eq_or_eq_otherLabel j (z i)

lemma card_cluster_add_other {n : ℕ} (z : Fin n → Fin 2) (j : Fin 2) :
    (cluster z j).card + (cluster z (otherLabel j)).card = n := by
  rw [← Finset.card_union_of_disjoint (cluster_disjoint_other z j), cluster_union_other,
    Finset.card_univ, Fintype.card_fin]

lemma sum_cluster_add_other {n : ℕ} (z : Fin n → Fin 2) (j : Fin 2) {M : Type*}
    [AddCommMonoid M] (f : Fin n → M) :
    (∑ i ∈ cluster z j, f i) + ∑ i ∈ cluster z (otherLabel j), f i = ∑ i : Fin n, f i := by
  rw [← Finset.sum_union (cluster_disjoint_other z j), cluster_union_other]

lemma card_cluster_sub_self {n : ℕ} (z : Fin n → Fin 2) (j : Fin 2) :
    n - (cluster z j).card = (cluster z (otherLabel j)).card := by
  have h := card_cluster_add_other z j
  omega

/-- Predicate asserting that both clusters `cluster z 0` and `cluster z 1` are nonempty. -/
def IsNonemptyBipartition {n : ℕ} (z : Fin n → Fin 2) : Prop :=
  (cluster z 0).Nonempty ∧ (cluster z 1).Nonempty

/-- Unfolding lemma for `IsNonemptyBipartition`. -/
lemma isNonemptyBipartition_def {n : ℕ} (z : Fin n → Fin 2) :
    IsNonemptyBipartition z = ((cluster z 0).Nonempty ∧ (cluster z 1).Nonempty) := by rfl

@[simp, grind =]
lemma isNonemptyBipartition_iff {n : ℕ} (z : Fin n → Fin 2) :
    IsNonemptyBipartition z ↔ (cluster z 0).Nonempty ∧ (cluster z 1).Nonempty := by
  exact Iff.rfl

lemma IsNonemptyBipartition.nonempty {n : ℕ} {z : Fin n → Fin 2}
    (hz : IsNonemptyBipartition z) (j : Fin 2) : (cluster z j).Nonempty := by
  fin_cases j
  · exact hz.1
  · exact hz.2

lemma IsNonemptyBipartition.card_pos {n : ℕ} {z : Fin n → Fin 2}
    (hz : IsNonemptyBipartition z) (j : Fin 2) : 0 < (cluster z j).card :=
  (hz.nonempty j).card_pos

lemma IsNonemptyBipartition.card_lt {n : ℕ} {z : Fin n → Fin 2}
    (hz : IsNonemptyBipartition z) (j : Fin 2) : (cluster z j).card < n := by
  have h1 := hz.card_pos (otherLabel j)
  have h2 := card_cluster_add_other z j
  omega

lemma IsNonemptyBipartition.n_ge_two {n : ℕ} {z : Fin n → Fin 2}
    (hz : IsNonemptyBipartition z) : 2 ≤ n := by
  have h0 := hz.card_pos 0
  have h1 := hz.card_pos 1
  have hsum := card_cluster_add_other z 0
  simp only [otherLabel_zero] at hsum
  omega

/-- Empirical centroid $\widehat{\mu}_j = |C_j|^{-1} \sum_{i \in C_j} x_i$ of cluster `j`,
using Mathlib's `Finset.centroid`. -/
def clusterCentroid {n d : ℕ} (z : Fin n → Fin 2) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (j : Fin 2) : EuclideanSpace ℝ (Fin d) :=
  (cluster z j).centroid ℝ x

/-- Unfolding lemma for `clusterCentroid`. -/
lemma clusterCentroid_def {n d : ℕ} (z : Fin n → Fin 2) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (j : Fin 2) : clusterCentroid z x j = (cluster z j).centroid ℝ x := by rfl

lemma clusterCentroid_eq_inv_smul_sum {n d : ℕ} {z : Fin n → Fin 2} {j : Fin 2}
    (hz : (cluster z j).Nonempty) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    clusterCentroid z x j = ((cluster z j).card : ℝ)⁻¹ • ∑ i ∈ cluster z j, x i := by
  rw [clusterCentroid_def]
  have h := (cluster z j).centroid_vsub_eq_smul_sum_vsub ℝ (p := x) hz 0
  simpa only [vsub_eq_sub, sub_zero] using h

/-- Total within-cluster sum of squares (WCSS) of assignment `z` on samples `x` with empirical
centroids, built on `ProbabilityTheory.partitionWCSS`. -/
def kmeansWCSS {n d : ℕ} (z : Fin n → Fin 2) (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  partitionWCSS Finset.univ (cluster z) x (clusterCentroid z x)

/-- Unfolding lemma for `kmeansWCSS`. -/
lemma kmeansWCSS_def {n d : ℕ} (z : Fin n → Fin 2) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    kmeansWCSS z x = partitionWCSS Finset.univ (cluster z) x (clusterCentroid z x) := by rfl

lemma kmeansWCSS_eq_sum {n d : ℕ} (z : Fin n → Fin 2) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    kmeansWCSS z x =
      ∑ j : Fin 2, ∑ i ∈ cluster z j, ‖x i - clusterCentroid z x j‖ ^ 2 := by
  simp [kmeansWCSS_def, partitionWCSS_apply, clusterWCSS_apply]

lemma kmeansWCSS_nonneg {n d : ℕ} (z : Fin n → Fin 2) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 ≤ kmeansWCSS z x :=
  partitionWCSS_nonneg Finset.univ (cluster z) x (clusterCentroid z x)

/-! ### Observational Model: Two-Component Isotropic GMM -/

/-- Sample vector $x_i(\omega) = \mu^\star_{z^\star_i}(\omega) + \xi_i(\omega)$ in the
two-component Gaussian mixture model (`model:gmm2`). -/
def gmmSample {Ω : Type*} {n d : ℕ} (μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (zStar : Fin n → Fin 2) (i : Fin n) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  μStar (zStar i) ω + ξ i ω

/-- Unfolding lemma for `gmmSample`. -/
lemma gmmSample_def {Ω : Type*} {n d : ℕ} (μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (zStar : Fin n → Fin 2) :
    gmmSample μStar ξ zStar = fun i ω ↦ μStar (zStar i) ω + ξ i ω := by rfl

@[simp, grind =]
lemma gmmSample_apply {Ω : Type*} {n d : ℕ} (μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (zStar : Fin n → Fin 2) (i : Fin n) (ω : Ω) :
    gmmSample μStar ξ zStar i ω = μStar (zStar i) ω + ξ i ω := by rfl

lemma measurable_gmmSample {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)} {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ k, Measurable (μStar k)) (hξ : ∀ i, Measurable (ξ i))
    (zStar : Fin n → Fin 2) (i : Fin n) :
    Measurable (gmmSample μStar ξ zStar i) :=
  (hμ (zStar i)).add (hξ i)

lemma aemeasurable_gmmSample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ}
    {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)} {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ k, AEMeasurable (μStar k) P) (hξ : ∀ i, AEMeasurable (ξ i) P)
    (zStar : Fin n → Fin 2) (i : Fin n) :
    AEMeasurable (gmmSample μStar ξ zStar i) P :=
  (hμ (zStar i)).add (hξ i)

/-- Two-component isotropic Gaussian mixture model (`model:gmm2`) with fixed non-trivial
ground-truth assignment `zStar`: independent isotropic class centers
$\mu^\star_0, \mu^\star_1 \sim \mathcal{N}(0, \tau^2 I_d)$ ($\tau > 0$) and independent
isotropic noise $\xi_i \sim \mathcal{N}(0, \sigma^2 I_d)$ ($\sigma \ge 0$). -/
def IsTwoClusterGMM {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} (P : Measure Ω)
    (μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (zStar : Fin n → Fin 2) (τ σ : ℝ) : Prop :=
  0 < τ ∧ 0 ≤ σ ∧
    iIndepFun (Sum.elim μStar ξ) P ∧
    (∀ k : Fin 2,
      HasLaw (μStar k) (multivariateGaussian 0 (τ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P) ∧
    (∀ i : Fin n,
      HasLaw (ξ i) (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P) ∧
    IsNonemptyBipartition zStar

/-- Unfolding lemma for `IsTwoClusterGMM`. -/
lemma isTwoClusterGMM_def {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} (P : Measure Ω)
    (μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (zStar : Fin n → Fin 2) (τ σ : ℝ) :
    IsTwoClusterGMM P μStar ξ zStar τ σ =
      (0 < τ ∧ 0 ≤ σ ∧
        iIndepFun (Sum.elim μStar ξ) P ∧
        (∀ k : Fin 2, HasLaw (μStar k)
          (multivariateGaussian 0 (τ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P) ∧
        (∀ i : Fin n, HasLaw (ξ i)
          (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P) ∧
        IsNonemptyBipartition zStar) := by rfl

lemma IsTwoClusterGMM.tau_pos {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ) : 0 < τ := h.1

lemma IsTwoClusterGMM.sigma_nonneg {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ) : 0 ≤ σ := h.2.1

lemma IsTwoClusterGMM.iIndepFun {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ) : iIndepFun (Sum.elim μStar ξ) P := h.2.2.1

lemma IsTwoClusterGMM.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ) : IsProbabilityMeasure P :=
  h.iIndepFun.isProbabilityMeasure

lemma IsTwoClusterGMM.hasLaw_mu {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ) (k : Fin 2) :
    HasLaw (μStar k) (multivariateGaussian 0 (τ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P :=
  h.2.2.2.1 k

lemma IsTwoClusterGMM.hasLaw_xi {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ) (i : Fin n) :
    HasLaw (ξ i) (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P :=
  h.2.2.2.2.1 i

lemma IsTwoClusterGMM.nonempty_zStar {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ) : IsNonemptyBipartition zStar :=
  h.2.2.2.2.2

lemma IsTwoClusterGMM.iIndepFun_mu {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ) : ProbabilityTheory.iIndepFun μStar P :=
  ProbabilityTheory.iIndepFun.precomp (g := Sum.inl) Sum.inl_injective h.iIndepFun

lemma IsTwoClusterGMM.iIndepFun_xi {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ) : ProbabilityTheory.iIndepFun ξ P :=
  ProbabilityTheory.iIndepFun.precomp (g := Sum.inr) Sum.inr_injective h.iIndepFun

/-- Random-assignment form of `model:gmm2`, where the latent assignment
`zStar : Ω → (Fin n → Fin 2)` is random, independent of `(μStar, ξ)`, and almost surely has both
classes nonempty. -/
def IsRandomClassTwoClusterGMM {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} (P : Measure Ω)
    (μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (zStar : Ω → (Fin n → Fin 2)) (τ σ : ℝ) : Prop :=
  0 < τ ∧ 0 ≤ σ ∧
    iIndepFun (Sum.elim μStar ξ) P ∧
    IndepFun zStar (fun ω ↦ (fun k ↦ μStar k ω, fun i ↦ ξ i ω)) P ∧
    (∀ k : Fin 2,
      HasLaw (μStar k) (multivariateGaussian 0 (τ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P) ∧
    (∀ i : Fin n,
      HasLaw (ξ i) (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P) ∧
    (∀ᵐ ω ∂P, IsNonemptyBipartition (zStar ω))

lemma isRandomClassTwoClusterGMM_def {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} (P : Measure Ω)
    (μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (zStar : Ω → (Fin n → Fin 2)) (τ σ : ℝ) :
    IsRandomClassTwoClusterGMM P μStar ξ zStar τ σ =
      (0 < τ ∧ 0 ≤ σ ∧
        iIndepFun (Sum.elim μStar ξ) P ∧
        IndepFun zStar (fun ω ↦ (fun k ↦ μStar k ω, fun i ↦ ξ i ω)) P ∧
        (∀ k : Fin 2, HasLaw (μStar k)
          (multivariateGaussian 0 (τ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P) ∧
        (∀ i : Fin n, HasLaw (ξ i)
          (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P) ∧
        (∀ᵐ ω ∂P, IsNonemptyBipartition (zStar ω))) := by rfl

lemma IsRandomClassTwoClusterGMM.to_fixed {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Ω → (Fin n → Fin 2)} {τ σ : ℝ}
    (h : IsRandomClassTwoClusterGMM P μStar ξ zStar τ σ)
    {z₀ : Fin n → Fin 2} (hz₀ : IsNonemptyBipartition z₀) :
    IsTwoClusterGMM P μStar ξ z₀ τ σ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, hz₀⟩

/-! ### Class Proportions, Purity Coefficients, and Partition Correctness -/

/-- Ground-truth class proportion $R^\ell = |S^\star_\ell| / n$
(`def:proportions_purity_correct`). -/
def classProportion {n : ℕ} (zStar : Fin n → Fin 2) (l : Fin 2) : ℝ :=
  ((cluster zStar l).card : ℝ) / (n : ℝ)

lemma classProportion_def {n : ℕ} (zStar : Fin n → Fin 2) (l : Fin 2) :
    classProportion zStar l = ((cluster zStar l).card : ℝ) / (n : ℝ) := by rfl

lemma classProportion_nonneg {n : ℕ} (zStar : Fin n → Fin 2) (l : Fin 2) :
    0 ≤ classProportion zStar l := by
  rw [classProportion_def]; positivity

lemma classProportion_le_one {n : ℕ} (zStar : Fin n → Fin 2) (l : Fin 2) :
    classProportion zStar l ≤ 1 := by
  rw [classProportion_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hn)]
    exact_mod_cast (Finset.card_le_univ (cluster zStar l)).trans_eq (Fintype.card_fin n)

lemma classProportion_pos {n : ℕ} {zStar : Fin n → Fin 2}
    (hz : IsNonemptyBipartition zStar) (l : Fin 2) : 0 < classProportion zStar l := by
  rw [classProportion_def]
  have hn : 0 < n := lt_of_lt_of_le (by decide) hz.n_ge_two
  exact div_pos (Nat.cast_pos.mpr (hz.card_pos l)) (Nat.cast_pos.mpr hn)

lemma classProportion_add_other {n : ℕ} (hn : 0 < n) (zStar : Fin n → Fin 2) (l : Fin 2) :
    classProportion zStar l + classProportion zStar (otherLabel l) = 1 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [classProportion_def, classProportion_def, ← add_div, ← Nat.cast_add,
    card_cluster_add_other zStar l, div_self hnR]

lemma one_sub_classProportion {n : ℕ} (hn : 0 < n) (zStar : Fin n → Fin 2) (l : Fin 2) :
    1 - classProportion zStar l = classProportion zStar (otherLabel l) := by
  linarith [classProportion_add_other hn zStar l]

/-- Smallest ground-truth class proportion $R^\star = \min(R^1, R^2)$. -/
def minClassProportion {n : ℕ} (zStar : Fin n → Fin 2) : ℝ :=
  min (classProportion zStar 0) (classProportion zStar 1)

lemma minClassProportion_def {n : ℕ} (zStar : Fin n → Fin 2) :
    minClassProportion zStar = min (classProportion zStar 0) (classProportion zStar 1) := by rfl

lemma minClassProportion_le {n : ℕ} (zStar : Fin n → Fin 2) (l : Fin 2) :
    minClassProportion zStar ≤ classProportion zStar l := by
  fin_cases l <;> simp [minClassProportion_def]

lemma minClassProportion_pos {n : ℕ} {zStar : Fin n → Fin 2}
    (hz : IsNonemptyBipartition zStar) : 0 < minClassProportion zStar :=
  lt_min (classProportion_pos hz 0) (classProportion_pos hz 1)

lemma minClassProportion_le_half {n : ℕ} (hn : 0 < n) (zStar : Fin n → Fin 2) :
    minClassProportion zStar ≤ 1 / 2 := by
  have hsum := classProportion_add_other hn zStar 0
  simp only [otherLabel_zero] at hsum
  have hm0 := minClassProportion_le zStar 0
  have hm1 := minClassProportion_le zStar 1
  linarith

/-- Purity coefficient $R_j^\ell = |C_j \cap S_\ell^\star| / |C_j|$ of cluster `j` with respect
to ground-truth class `l` (`def:proportions_purity_correct`). -/
def clusterPurity {n : ℕ} (z zStar : Fin n → Fin 2) (j l : Fin 2) : ℝ :=
  ((cluster z j ∩ cluster zStar l).card : ℝ) / ((cluster z j).card : ℝ)

lemma clusterPurity_def {n : ℕ} (z zStar : Fin n → Fin 2) (j l : Fin 2) :
    clusterPurity z zStar j l =
      ((cluster z j ∩ cluster zStar l).card : ℝ) / ((cluster z j).card : ℝ) := by rfl

lemma clusterPurity_nonneg {n : ℕ} (z zStar : Fin n → Fin 2) (j l : Fin 2) :
    0 ≤ clusterPurity z zStar j l := by
  rw [clusterPurity_def]; positivity

lemma clusterPurity_le_one {n : ℕ} (z zStar : Fin n → Fin 2) (j l : Fin 2) :
    clusterPurity z zStar j l ≤ 1 := by
  rw [clusterPurity_def]
  rcases Nat.eq_zero_or_pos (cluster z j).card with hc | hc
  · simp [hc]
  · rw [div_le_one (Nat.cast_pos.mpr hc)]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left

lemma card_inter_cluster_add_other {n : ℕ} (z zStar : Fin n → Fin 2) (j l : Fin 2) :
    (cluster z j ∩ cluster zStar l).card +
      (cluster z j ∩ cluster zStar (otherLabel l)).card = (cluster z j).card := by
  have hdisj : Disjoint (cluster z j ∩ cluster zStar l)
      (cluster z j ∩ cluster zStar (otherLabel l)) :=
    (cluster_disjoint_other zStar l).mono Finset.inter_subset_right Finset.inter_subset_right
  have hunion : (cluster z j ∩ cluster zStar l) ∪
      (cluster z j ∩ cluster zStar (otherLabel l)) = cluster z j := by
    rw [← Finset.inter_union_distrib_left, cluster_union_other, Finset.inter_univ]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

lemma clusterPurity_add_other {n : ℕ} {z : Fin n → Fin 2} {j : Fin 2}
    (hz : (cluster z j).Nonempty) (zStar : Fin n → Fin 2) (l : Fin 2) :
    clusterPurity z zStar j l + clusterPurity z zStar j (otherLabel l) = 1 := by
  have hcR : ((cluster z j).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz.card_pos.ne'
  rw [clusterPurity_def, clusterPurity_def, ← add_div, ← Nat.cast_add,
    card_inter_cluster_add_other z zStar j l, div_self hcR]

lemma one_sub_clusterPurity {n : ℕ} {z : Fin n → Fin 2} {j : Fin 2}
    (hz : (cluster z j).Nonempty) (zStar : Fin n → Fin 2) (l : Fin 2) :
    1 - clusterPurity z zStar j l = clusterPurity z zStar j (otherLabel l) := by
  linarith [clusterPurity_add_other hz zStar l]

lemma clusterPurity_mul_card {n : ℕ} {z : Fin n → Fin 2} {j : Fin 2}
    (hz : (cluster z j).Nonempty) (zStar : Fin n → Fin 2) (l : Fin 2) :
    clusterPurity z zStar j l * ((cluster z j).card : ℝ) =
      ((cluster z j ∩ cluster zStar l).card : ℝ) := by
  have hcR : ((cluster z j).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz.card_pos.ne'
  rw [clusterPurity_def, div_mul_cancel₀ _ hcR]

lemma inv_card_le_clusterPurity_of_mem {n : ℕ} {z zStar : Fin n → Fin 2} {j l : Fin 2} {i : Fin n}
    (hij : z i = j) (hil : zStar i = l) :
    1 / ((cluster z j).card : ℝ) ≤ clusterPurity z zStar j l := by
  have hmem : i ∈ cluster z j ∩ cluster zStar l :=
    Finset.mem_inter.mpr ⟨(mem_cluster_iff z j i).mpr hij, (mem_cluster_iff zStar l i).mpr hil⟩
  have h1 : 1 ≤ (cluster z j ∩ cluster zStar l).card := Finset.card_pos.mpr ⟨i, hmem⟩
  rw [clusterPurity_def]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg _)

lemma clusterPurity_pos_of_mem {n : ℕ} {z zStar : Fin n → Fin 2} {j l : Fin 2} {i : Fin n}
    (hij : z i = j) (hil : zStar i = l) : 0 < clusterPurity z zStar j l := by
  have hmem : i ∈ cluster z j := (mem_cluster_iff z j i).mpr hij
  have hc : (0 : ℝ) < ((cluster z j).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hmem⟩)
  exact lt_of_lt_of_le (one_div_pos.mpr hc) (inv_card_le_clusterPurity_of_mem hij hil)

lemma clusterPurity_other_eq {n : ℕ} {z : Fin n → Fin 2} (hz : IsNonemptyBipartition z)
    (zStar : Fin n → Fin 2) (j l : Fin 2) :
    clusterPurity z zStar (otherLabel j) l =
      (classProportion zStar l * n - clusterPurity z zStar j l * (cluster z j).card) /
        (n - (cluster z j).card) := by
  have hdisj : Disjoint (cluster z j ∩ cluster zStar l)
      (cluster z (otherLabel j) ∩ cluster zStar l) :=
    (cluster_disjoint_other z j).mono Finset.inter_subset_left Finset.inter_subset_left
  have hunion : (cluster z j ∩ cluster zStar l) ∪
      (cluster z (otherLabel j) ∩ cluster zStar l) = cluster zStar l := by
    rw [← Finset.union_inter_distrib_right, cluster_union_other, Finset.univ_inter]
  have hcard_split : (cluster z j ∩ cluster zStar l).card +
      (cluster z (otherLabel j) ∩ cluster zStar l).card = (cluster zStar l).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hz.n_ge_two)
  have hdiff : ((cluster z (otherLabel j)).card : ℝ) = n - (cluster z j).card := by
    rw [← card_cluster_sub_self z j, Nat.cast_sub (hz.card_lt j).le]
  rw [clusterPurity_def, hdiff, classProportion_def, div_mul_cancel₀ _ hn.ne',
    clusterPurity_mul_card (hz.nonempty j)]
  congr 1
  have hR : ((cluster z j ∩ cluster zStar l).card : ℝ) +
      ((cluster z (otherLabel j) ∩ cluster zStar l).card : ℝ) =
      ((cluster zStar l).card : ℝ) := by exact_mod_cast hcard_split
  linarith

/-- An assignment `z` is correct relative to ground-truth `zStar` if `{C_0, C_1} = {S^\star_0,
S^\star_1}` as unordered bipartitions (`def:proportions_purity_correct`). -/
def IsCorrectBipartition {n : ℕ} (z zStar : Fin n → Fin 2) : Prop :=
  (cluster z 0 = cluster zStar 0 ∧ cluster z 1 = cluster zStar 1) ∨
    (cluster z 0 = cluster zStar 1 ∧ cluster z 1 = cluster zStar 0)

lemma isCorrectBipartition_def {n : ℕ} (z zStar : Fin n → Fin 2) :
    IsCorrectBipartition z zStar =
      ((cluster z 0 = cluster zStar 0 ∧ cluster z 1 = cluster zStar 1) ∨
        (cluster z 0 = cluster zStar 1 ∧ cluster z 1 = cluster zStar 0)) := by rfl

lemma isCorrectBipartition_iff_forall {n : ℕ} (z zStar : Fin n → Fin 2) :
    IsCorrectBipartition z zStar ↔
      (∀ i, z i = zStar i) ∨ (∀ i, z i = otherLabel (zStar i)) := by
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · left; intro i
      have hi := fin2_eq_or_eq_otherLabel 0 (zStar i)
      simp only [otherLabel_zero] at hi
      rcases hi with h | h
      · have : i ∈ cluster z 0 := by rw [h0]; simp [h]
        simp only [mem_cluster_iff] at this
        exact this.trans h.symm
      · have : i ∈ cluster z 1 := by rw [h1]; simp [h]
        simp only [mem_cluster_iff] at this
        exact this.trans h.symm
    · right; intro i
      have hi := fin2_eq_or_eq_otherLabel 0 (zStar i)
      simp only [otherLabel_zero] at hi
      rcases hi with h | h
      · have : i ∈ cluster z 1 := by rw [h1]; simp [h]
        simp only [mem_cluster_iff] at this
        simp [this, h]
      · have : i ∈ cluster z 0 := by rw [h0]; simp [h]
        simp only [mem_cluster_iff] at this
        simp [this, h]
  · rintro (h | h)
    · left; constructor <;> ext i <;> simp [h i]
    · right; constructor <;> ext i <;>
        · simp only [mem_cluster_iff, h i]
          rcases fin2_eq_or_eq_otherLabel 0 (zStar i) with hzi | hzi <;> simp [hzi]

/-- Any nonempty incorrect bipartition with nonempty ground-truth classes admits a mixed cluster
`j`, a class `l`, and a sample `i ∈ C_j ∩ S^\star_l` satisfying
`0 < R^\ell_j ≤ R^\ell ≤ R^\ell_{\overline{j}} ≤ 1` and `R^\ell_j < 1`
(Steps 1–2 of `cor:single_parition:not_fixed:bound`). -/
lemma exists_mixed_sample_of_not_correct {n : ℕ} {z zStar : Fin n → Fin 2}
    (hz : IsNonemptyBipartition z) (hzStar : IsNonemptyBipartition zStar)
    (hnc : ¬ IsCorrectBipartition z zStar) :
    ∃ (j l : Fin 2) (i : Fin n), z i = j ∧ zStar i = l ∧
      0 < clusterPurity z zStar j l ∧ clusterPurity z zStar j l < 1 ∧
      clusterPurity z zStar j l ≤ classProportion zStar l ∧
      classProportion zStar l ≤ clusterPurity z zStar (otherLabel j) l ∧
      clusterPurity z zStar (otherLabel j) l ≤ 1 := by
  have hm : ∃ j : Fin 2, 0 < clusterPurity z zStar j 0 ∧ clusterPurity z zStar j 0 < 1 := by
    by_contra hpure
    push Not at hpure
    have hcase : ∀ j : Fin 2, clusterPurity z zStar j 0 = 0 ∨ clusterPurity z zStar j 0 = 1 := by
      intro j
      rcases eq_or_lt_of_le (clusterPurity_nonneg z zStar j 0) with h0 | h0pos
      · exact Or.inl h0.symm
      · exact Or.inr (le_antisymm (clusterPurity_le_one z zStar j 0) (hpure j h0pos))
    have hpure_sub : ∀ j : Fin 2,
        cluster z j ⊆ cluster zStar 0 ∨ cluster z j ⊆ cluster zStar 1 := by
      intro j
      rcases hcase j with h0 | h1
      · right; intro i hi
        have hdis : (cluster z j ∩ cluster zStar 0).card = 0 := by
          have hc : ((cluster z j).card : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (hz.card_pos j).ne'
          rw [clusterPurity_def, div_eq_zero_iff] at h0
          rcases h0 with h | h
          · exact_mod_cast h
          · exact absurd h hc
        rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty] at hdis
        have := Finset.disjoint_left.mp hdis hi
        simp only [mem_cluster_iff] at this ⊢
        rcases fin2_eq_or_eq_otherLabel 0 (zStar i) with hzi | hzi
        · exact absurd hzi this
        · simpa using hzi
      · left; intro i hi
        have hfull : (cluster z j ∩ cluster zStar 0).card = (cluster z j).card := by
          have hc : ((cluster z j).card : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (hz.card_pos j).ne'
          rw [clusterPurity_def, div_eq_one_iff_eq hc] at h1
          exact_mod_cast h1
        have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hfull.ge
        have : i ∈ cluster z j ∩ cluster zStar 0 := by rw [heq]; exact hi
        exact (Finset.mem_inter.mp this).2
    have hsub_all (s : Fin 2) : cluster z 0 ⊆ cluster zStar s → cluster z 1 ⊆ cluster zStar s →
        False := by
      intro h0s h1s
      have hun : (Finset.univ : Finset (Fin n)) ⊆ cluster zStar s := by
        rw [← cluster_union_other z 0, otherLabel_zero]
        exact Finset.union_subset h0s h1s
      obtain ⟨i, hi⟩ := hzStar.nonempty (otherLabel s)
      have his := hun (Finset.mem_univ i)
      simp only [mem_cluster_iff] at hi his
      exact (otherLabel_ne s) (hi.symm.trans his)
    rcases hpure_sub 0 with h00 | h01 <;> rcases hpure_sub 1 with h10 | h11
    · exact hsub_all 0 h00 h10
    · apply hnc; left
      have heq0 : cluster z 0 = cluster zStar 0 := by
        ext i; refine ⟨fun h ↦ h00 h, fun h ↦ ?_⟩
        by_contra hni
        have hi1 : i ∈ cluster z 1 := by
          have := fin2_eq_or_eq_otherLabel 0 (z i)
          simp only [otherLabel_zero, ← mem_cluster_iff] at this
          exact this.resolve_left hni
        have hiS1 := h11 hi1
        simp only [mem_cluster_iff] at h hiS1
        exact absurd (h.symm.trans hiS1) (by decide)
      have heq1 : cluster z 1 = cluster zStar 1 := by
        ext i; refine ⟨fun h ↦ h11 h, fun h ↦ ?_⟩
        by_contra hni
        have hi0 : i ∈ cluster z 0 := by
          have := fin2_eq_or_eq_otherLabel 0 (z i)
          simp only [otherLabel_zero, ← mem_cluster_iff] at this
          exact this.resolve_right hni
        have hiS0 := h00 hi0
        simp only [mem_cluster_iff] at h hiS0
        exact absurd (h.symm.trans hiS0) (by decide)
      exact ⟨heq0, heq1⟩
    · apply hnc; right
      have heq0 : cluster z 0 = cluster zStar 1 := by
        ext i; refine ⟨fun h ↦ h01 h, fun h ↦ ?_⟩
        by_contra hni
        have hi1 : i ∈ cluster z 1 := by
          have := fin2_eq_or_eq_otherLabel 0 (z i)
          simp only [otherLabel_zero, ← mem_cluster_iff] at this
          exact this.resolve_left hni
        have hiS0 := h10 hi1
        simp only [mem_cluster_iff] at h hiS0
        exact absurd (h.symm.trans hiS0) (by decide)
      have heq1 : cluster z 1 = cluster zStar 0 := by
        ext i; refine ⟨fun h ↦ h10 h, fun h ↦ ?_⟩
        by_contra hni
        have hi0 : i ∈ cluster z 0 := by
          have := fin2_eq_or_eq_otherLabel 0 (z i)
          simp only [otherLabel_zero, ← mem_cluster_iff] at this
          exact this.resolve_right hni
        have hiS1 := h01 hi0
        simp only [mem_cluster_iff] at h hiS1
        exact absurd (h.symm.trans hiS1) (by decide)
      exact ⟨heq0, heq1⟩
    · exact hsub_all 1 h01 h11
  obtain ⟨j, hj0, hj1⟩ := hm
  have hn : 0 < n := lt_of_lt_of_le (by decide) hz.n_ge_two
  have hj_mix : ∀ l : Fin 2, 0 < clusterPurity z zStar j l ∧ clusterPurity z zStar j l < 1 := by
    intro l
    rcases fin2_eq_or_eq_otherLabel 0 l with rfl | rfl
    · exact ⟨hj0, hj1⟩
    · simp only [otherLabel_zero]
      have hadd := clusterPurity_add_other (hz.nonempty j) zStar 0
      simp only [otherLabel_zero] at hadd
      exact ⟨by linarith, by linarith⟩
  have hl_ex : ∃ l : Fin 2, clusterPurity z zStar j l ≤ classProportion zStar l := by
    by_contra hnot
    push Not at hnot
    have h0 := hnot 0
    have h1 := hnot 1
    have hsum1 := clusterPurity_add_other (hz.nonempty j) zStar 0
    have hsum2 := classProportion_add_other hn zStar 0
    simp only [otherLabel_zero] at hsum1 hsum2
    linarith
  obtain ⟨l, hl⟩ := hl_ex
  have hpos_jl := (hj_mix l).1
  have hne_inter : (cluster z j ∩ cluster zStar l).Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have hc0 : (cluster z j ∩ cluster zStar l).card = 0 := by omega
    rw [clusterPurity_def, hc0, Nat.cast_zero, zero_div] at hpos_jl
    exact lt_irrefl _ hpos_jl
  obtain ⟨i, hi⟩ := hne_inter
  rw [Finset.mem_inter, mem_cluster_iff, mem_cluster_iff] at hi
  have hother : classProportion zStar l ≤ clusterPurity z zStar (otherLabel j) l := by
    rw [clusterPurity_other_eq hz zStar j l]
    have hc_lt : ((cluster z j).card : ℝ) < n := by exact_mod_cast hz.card_lt j
    have hden : 0 < (n : ℝ) - (cluster z j).card := sub_pos.mpr hc_lt
    rw [le_div_iff₀ hden]
    nlinarith
  exact ⟨j, l, i, hi.1, hi.2, hpos_jl, (hj_mix l).2, hl, hother,
    clusterPurity_le_one z zStar (otherLabel j) l⟩

/-! ### $q$-Approximately Balanced Partitions -/

/-- A bipartition `z : Fin n → Fin 2` is $q$-approximately balanced if both clusters have size
strictly greater than $2$ and within $q \sqrt{n/4}$ of $n/2$ (`def:approx_balanced_partitions`). -/
def IsApproxBalanced (n : ℕ) (q : ℝ) (z : Fin n → Fin 2) : Prop :=
  ∀ k : Fin 2, 2 < (cluster z k).card ∧
    (n : ℝ) / 2 - q * Real.sqrt ((n : ℝ) / 4) < ((cluster z k).card : ℝ) ∧
    ((cluster z k).card : ℝ) < (n : ℝ) / 2 + q * Real.sqrt ((n : ℝ) / 4)

lemma isApproxBalanced_def (n : ℕ) (q : ℝ) (z : Fin n → Fin 2) :
    IsApproxBalanced n q z = (∀ k : Fin 2, 2 < (cluster z k).card ∧
      (n : ℝ) / 2 - q * Real.sqrt ((n : ℝ) / 4) < ((cluster z k).card : ℝ) ∧
      ((cluster z k).card : ℝ) < (n : ℝ) / 2 + q * Real.sqrt ((n : ℝ) / 4)) := by rfl

@[simp, grind =]
lemma isApproxBalanced_iff (n : ℕ) (q : ℝ) (z : Fin n → Fin 2) :
    IsApproxBalanced n q z ↔ (∀ k : Fin 2, 2 < (cluster z k).card ∧
      (n : ℝ) / 2 - q * Real.sqrt ((n : ℝ) / 4) < ((cluster z k).card : ℝ) ∧
      ((cluster z k).card : ℝ) < (n : ℝ) / 2 + q * Real.sqrt ((n : ℝ) / 4)) := by exact Iff.rfl

lemma IsApproxBalanced.isNonemptyBipartition {n : ℕ} {q : ℝ} {z : Fin n → Fin 2}
    (hz : IsApproxBalanced n q z) : IsNonemptyBipartition z :=
  ⟨Finset.card_pos.mp (lt_trans (by decide) (hz 0).1),
    Finset.card_pos.mp (lt_trans (by decide) (hz 1).1)⟩

lemma IsApproxBalanced.two_lt_card {n : ℕ} {q : ℝ} {z : Fin n → Fin 2}
    (hz : IsApproxBalanced n q z) (k : Fin 2) : 2 < (cluster z k).card :=
  (hz k).1

lemma IsApproxBalanced.card_lt_upper {n : ℕ} {q : ℝ} {z : Fin n → Fin 2}
    (hz : IsApproxBalanced n q z) (k : Fin 2) :
    ((cluster z k).card : ℝ) < ((n : ℝ) + q * Real.sqrt n) / 2 := by
  have h := (hz k).2.2
  have hsq : Real.sqrt ((n : ℝ) / 4) = Real.sqrt n / 2 := by
    rw [Real.sqrt_div (Nat.cast_nonneg n), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  rw [hsq] at h
  linarith

end Papers.arxiv_2602_09936

end
