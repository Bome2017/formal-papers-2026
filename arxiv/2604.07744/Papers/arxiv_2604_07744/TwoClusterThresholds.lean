module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romano Li, Jianfei Cao, "The
   Condition-Number Principle for Prototype Clustering", arXiv:2604.07744 (v1),
   https://arxiv.org/abs/2604.07744v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2604_07744.Defs
public import Papers.arxiv_2604_07744.LossExamples

/-!
# Two-Cluster Exact-Recovery Thresholds for $k$-Means and 1D Continuous $k$-Median

Exact-recovery separation thresholds for the two-ball clustering model from Li and Cao
(`arXiv:2604.07744v1`, Section 4.3 and Appendix A.1), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_07744.partitionOptObj`, `partitionOptObj_sq_eq_sum_clusterWCSS`,
  `partitionOptObj_id_eq_sum_medianObj`: partition-profiled clustering objective and its
  $k$-means WCSS and 1D $k$-median characterizations.
- `Papers.arxiv_2604_07744.medianObj`, `exists_isMinOn_medianObj_Icc`: 1D continuous median
  objective and compact interval minimizer existence.
- `Papers.arxiv_2604_07744.merge_penalty_1d_linear`, `merge_penalty_1d_linear_set`: **Lemma A.1**
  (`lem:1d_merge_penalty_app`, `A.tex:54-148`).
- `Papers.arxiv_2604_07744.kmeansMixCoeff`, `kmeansMixCoeff_ge_balance_mul`: **Lemma A.2**
  (`lem:anova_mix_lb_app`, `A.tex:154-286`).
- `Papers.arxiv_2604_07744.two_cluster_exact_recovery_kmeans` (`_ratio`, `_condNumber`),
  `two_cluster_exact_recovery_kmedian_1d` (`_ratio`, `_condNumber`, `_collinear`): **Theorem 4.1**
  (`thm:two_cluster_thresholds`, `04-examples.tex:106-118`, `A.tex:288-559`).
- `Papers.arxiv_2604_07744.exists_nondegenerate_two_cluster_thresholds`: non-degenerate
  consistency witness in $\mathbb{R}^2$ and $\mathbb{R}$ ($n = 4$, $k = 2$, $D > 0$,
  $0 < c_b < 1/2$).

## Source correspondence (`arXiv:2604.07744v1`)

- Two-ball model & benchmark upper bound (`04-examples.tex:86-98`, `A.tex:8-48`):
  `partitionOptObj`, `partitionOptObj_sq_eq_sum_clusterWCSS`, `partitionOptObj_id_eq_sum_medianObj`.
- `\label{lem:1d_merge_penalty_app}`, `\label{eq:1d_merge_penalty}` (`A.tex:54-148`):
  `medianObj`, `exists_isMinOn_medianObj_Icc`, `merge_penalty_1d_linear`,
  `merge_penalty_1d_linear_set`.
- `\label{lem:anova_mix_lb_app}`, `\label{eq:mixcoeff_lb_app}`
  (`A.tex:154-286`): `kmeansMixCoeff`, `kmeansMixCoeff_ge_balance_mul`.
- `\label{thm:two_cluster_thresholds}`,
  `\label{eq:kmedian_threshold}` (`04-examples.tex:106-118`, `A.tex:288-559`):
  `two_cluster_exact_recovery_kmeans` (`_ratio`, `_condNumber`),
  `two_cluster_exact_recovery_kmedian_1d` (`_ratio`, `_condNumber`, `_collinear`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2604_07744

open ProbabilityTheory
open scoped RealInnerProductSpace

/-! ### Section 1: Partition-Profiled Objective, WCSS Bounds, and 1D Median -/

section PartitionOptObj

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [PseudoMetricSpace X]

/-- Partition-profiled clustering objective $\inf_{\theta} \mathcal{L}_n(\mathcal{C}, \theta)$. -/
noncomputable def partitionOptObj (x : ι → X) (g : ℝ → ℝ) (c : ι → κ) : ℝ :=
  sInf {v : ℝ | ∃ θ : κ → X, v = clusteringObj x g c θ}

/-- Definitional unfolding of `partitionOptObj`. -/
lemma partitionOptObj_def (x : ι → X) (g : ℝ → ℝ) (c : ι → κ) :
    partitionOptObj x g c = sInf {v : ℝ | ∃ θ : κ → X, v = clusteringObj x g c θ} := by rfl

/-- For an admissible loss, `partitionOptObj` values are bounded below by `0`. -/
lemma partitionOptObj_bddBelow (x : ι → X) {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) (c : ι → κ) :
    BddBelow {v : ℝ | ∃ θ : κ → X, v = clusteringObj x g c θ} :=
  ⟨0, fun _ ⟨θ, hθ⟩ ↦ hθ ▸ clusteringObj_nonneg x hg c θ⟩

/-- Any prototype assignment `θ` upper-bounds `partitionOptObj`. -/
theorem partitionOptObj_le (x : ι → X) {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) (c : ι → κ)
    (θ : κ → X) : partitionOptObj x g c ≤ clusteringObj x g c θ := by
  rw [partitionOptObj_def]
  exact csInf_le (partitionOptObj_bddBelow x hg c) ⟨θ, rfl⟩

/-- Lower-bound characterization of `partitionOptObj` when `X` is nonempty. -/
theorem le_partitionOptObj [Nonempty X] (x : ι → X) (g : ℝ → ℝ) (c : ι → κ) {b : ℝ}
    (hb : ∀ θ : κ → X, b ≤ clusteringObj x g c θ) : b ≤ partitionOptObj x g c := by
  rw [partitionOptObj_def]
  let θ₀ : κ → X := fun _ ↦ Classical.arbitrary X
  exact le_csInf ⟨clusteringObj x g c θ₀, θ₀, rfl⟩ fun _ ⟨θ, hθ⟩ ↦ hθ ▸ hb θ

/-- Label-permutation invariance of `partitionOptObj`. -/
theorem partitionOptObj_perm (x : ι → X) (g : ℝ → ℝ) (c : ι → κ) (π : Equiv.Perm κ) :
    partitionOptObj x g (π ∘ c) = partitionOptObj x g c := by
  rw [partitionOptObj_def, partitionOptObj_def]; congr 1; ext v; constructor
  · rintro ⟨θ, rfl⟩; exact ⟨θ ∘ π, by simp only [clusteringObj_eq_sum, Function.comp_apply]⟩
  · rintro ⟨θ, rfl⟩; exact ⟨θ ∘ π.symm, (clusteringObj_perm x g c θ π).symm⟩

end PartitionOptObj

section KMeansBounds

variable {ι E : Type*} [NormedAddCommGroup E]

private lemma clusteringObj_sq_eq_sum_clusterWCSS [Fintype ι] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (x : ι → E) (c : ι → κ) (θ : κ → E) :
    clusteringObj x (fun r : ℝ ↦ r ^ 2) c θ =
      ∑ j : κ, clusterWCSS (clusterFiber c j) x (θ j) := by
  rw [clusteringObj_eq_sum_clusterFiber]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [clusterWCSS_apply]; exact Finset.sum_congr rfl fun i _ ↦ by rw [dist_eq_norm]

variable [InnerProductSpace ℝ E]

/-- For $k$-means over a real inner product space, the partition-profiled objective equals the
sum of centroid WCSS values across all cluster fibers. -/
theorem partitionOptObj_sq_eq_sum_clusterWCSS [Fintype ι] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (x : ι → E) (c : ι → κ) :
    partitionOptObj x (fun r : ℝ ↦ r ^ 2) c =
      ∑ j : κ, clusterWCSS (clusterFiber c j) x ((clusterFiber c j).centroid ℝ x) := by
  refine le_antisymm ?_ ?_
  · calc partitionOptObj x (fun r : ℝ ↦ r ^ 2) c
        ≤ clusteringObj x (fun r : ℝ ↦ r ^ 2) c (fun j ↦ (clusterFiber c j).centroid ℝ x) :=
          partitionOptObj_le x isAdmissibleLoss_sq c _
      _ = _ := clusteringObj_sq_eq_sum_clusterWCSS x c _
  · refine le_partitionOptObj x (fun r : ℝ ↦ r ^ 2) c fun θ ↦ ?_
    rw [clusteringObj_sq_eq_sum_clusterWCSS]
    exact Finset.sum_le_sum fun j _ ↦ clusterWCSS_centroid_le (clusterFiber c j) x (θ j)

private lemma dist_centroid_le_of_ball {S : Finset ι} (hS : S.Nonempty) (x : ι → E) (θ : E)
    {D : ℝ} (hx : ∀ i ∈ S, dist (x i) θ ≤ D) : dist (S.centroid ℝ x) θ ≤ D := by
  have hsum : ∑ i ∈ S, (x i - θ) = (S.card : ℝ) • (S.centroid ℝ x - θ) := by
    calc ∑ i ∈ S, (x i - θ)
        = ∑ i ∈ S, ((x i - S.centroid ℝ x) + (S.centroid ℝ x - θ)) :=
          Finset.sum_congr rfl fun _ _ ↦ by abel
      _ = ∑ i ∈ S, (x i - S.centroid ℝ x) + ∑ _i ∈ S, (S.centroid ℝ x - θ) :=
          Finset.sum_add_distrib
      _ = (S.card : ℝ) • (S.centroid ℝ x - θ) := by
          rw [S.sum_sub_centroid ℝ hS x, zero_add, Finset.sum_const,
            Nat.cast_smul_eq_nsmul ℝ S.card]
  have hc : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hnorm : (S.card : ℝ) * dist (S.centroid ℝ x) θ ≤ (S.card : ℝ) * D := by
    calc (S.card : ℝ) * dist (S.centroid ℝ x) θ
        = ‖(S.card : ℝ) • (S.centroid ℝ x - θ)‖ := by
          rw [dist_eq_norm, norm_smul, Real.norm_of_nonneg hc.le]
      _ = ‖∑ i ∈ S, (x i - θ)‖ := by rw [hsum]
      _ ≤ ∑ i ∈ S, ‖x i - θ‖ := norm_sum_le S _
      _ ≤ ∑ _i ∈ S, D := Finset.sum_le_sum fun i hi ↦ by simpa only [dist_eq_norm] using hx i hi
      _ = (S.card : ℝ) * D := by simp [Finset.sum_const, nsmul_eq_mul]
  exact le_of_mul_le_mul_left hnorm hc

private lemma two_point_wcss_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (μA μB μ : E) :
    (a * b / (a + b)) * ‖μA - μB‖ ^ 2 ≤ a * ‖μA - μ‖ ^ 2 + b * ‖μB - μ‖ ^ 2 := by
  have hab : 0 < a + b := add_pos ha hb
  let ν : E := (a / (a + b)) • μA + (b / (a + b)) • μB
  have hfa : 1 - a / (a + b) = b / (a + b) := by field_simp [hab.ne']; ring
  have hfb : 1 - b / (a + b) = a / (a + b) := by field_simp [hab.ne']; ring
  have hdiffA : μA - ν = (b / (a + b)) • (μA - μB) := by
    have h1 : μA - ν = (1 - a / (a + b)) • μA - (b / (a + b)) • μB := by
      dsimp only [ν]; rw [sub_smul, one_smul]; abel
    rw [h1, hfa, smul_sub]
  have hdiffB : μB - ν = -(a / (a + b)) • (μA - μB) := by
    have h1 : μB - ν = (1 - b / (a + b)) • μB - (a / (a + b)) • μA := by
      dsimp only [ν]; rw [sub_smul, one_smul]; abel
    rw [h1, hfb, neg_smul, smul_sub]; abel
  have hcross : a * ⟪μA - ν, ν - μ⟫ + b * ⟪μB - ν, ν - μ⟫ = 0 := by
    rw [hdiffA, hdiffB, real_inner_smul_left, real_inner_smul_left]; ring
  have hexpA : ‖μA - μ‖ ^ 2 = ‖μA - ν‖ ^ 2 + 2 * ⟪μA - ν, ν - μ⟫ + ‖ν - μ‖ ^ 2 := by
    rw [show μA - μ = (μA - ν) + (ν - μ) by abel]; exact norm_add_sq_real _ _
  have hexpB : ‖μB - μ‖ ^ 2 = ‖μB - ν‖ ^ 2 + 2 * ⟪μB - ν, ν - μ⟫ + ‖ν - μ‖ ^ 2 := by
    rw [show μB - μ = (μB - ν) + (ν - μ) by abel]; exact norm_add_sq_real _ _
  have hnormA : ‖μA - ν‖ ^ 2 = (b / (a + b)) ^ 2 * ‖μA - μB‖ ^ 2 := by
    rw [hdiffA, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]
  have hnormB : ‖μB - ν‖ ^ 2 = (a / (a + b)) ^ 2 * ‖μA - μB‖ ^ 2 := by
    rw [hdiffB, norm_smul, mul_pow, norm_neg, Real.norm_of_nonneg (by positivity)]
  have halg : a * ((b / (a + b)) ^ 2 * ‖μA - μB‖ ^ 2) +
      b * ((a / (a + b)) ^ 2 * ‖μA - μB‖ ^ 2) = (a * b / (a + b)) * ‖μA - μB‖ ^ 2 := by
    field_simp [hab.ne']; ring
  have hcomb : a * ‖μA - μ‖ ^ 2 + b * ‖μB - μ‖ ^ 2 =
      a * ‖μA - ν‖ ^ 2 + b * ‖μB - ν‖ ^ 2 +
        2 * (a * ⟪μA - ν, ν - μ⟫ + b * ⟪μB - ν, ν - μ⟫) +
        (a + b) * ‖ν - μ‖ ^ 2 := by
    rw [hexpA, hexpB]; ring
  rw [hcross, mul_zero, add_zero, hnormA, hnormB] at hcomb
  have hrem_nn : 0 ≤ (a + b) * ‖ν - μ‖ ^ 2 := by positivity
  linarith [hcomb, halg, hrem_nn]

/-- Cross-ball ANOVA lower bound for $k$-means (`A.tex:318-341`): merging disjoint subsets
$A \subset B(\theta_1, D)$ and $B \subset B(\theta_2, D)$ with $d(\theta_1, \theta_2) \ge
2 D + \gamma$
incurs at least $\frac{|A| |B|}{|A| + |B|} \gamma^2$ excess WCSS (including empty edge cases). -/
theorem clusterWCSS_union_ge_of_disjoint [DecidableEq ι] {A B : Finset ι} (hAB : Disjoint A B)
    (x : ι → E) {θ₁ θ₂ : E} {D γ : ℝ} (hγ : 0 ≤ γ) (hA : ∀ i ∈ A, dist (x i) θ₁ ≤ D)
    (hB : ∀ i ∈ B, dist (x i) θ₂ ≤ D) (hsep : 2 * D + γ ≤ dist θ₁ θ₂) :
    clusterWCSS A x (A.centroid ℝ x) + clusterWCSS B x (B.centroid ℝ x) +
        (((A.card : ℝ) * (B.card : ℝ)) / ((A.card : ℝ) + (B.card : ℝ))) * γ ^ 2 ≤
      clusterWCSS (A ∪ B) x ((A ∪ B).centroid ℝ x) := by
  by_cases hAne : A.Nonempty
  · by_cases hBne : B.Nonempty
    · have hμA := dist_centroid_le_of_ball hAne x θ₁ hA
      have hμB := dist_centroid_le_of_ball hBne x θ₂ hB
      have htri : dist θ₁ θ₂ ≤ dist (A.centroid ℝ x) θ₁ +
          ‖A.centroid ℝ x - B.centroid ℝ x‖ + dist (B.centroid ℝ x) θ₂ := by
        have h1 := dist_triangle θ₁ (A.centroid ℝ x) θ₂
        have h2 := dist_triangle (A.centroid ℝ x) (B.centroid ℝ x) θ₂
        rw [dist_comm θ₁ (A.centroid ℝ x)] at h1
        rw [dist_eq_norm (A.centroid ℝ x) (B.centroid ℝ x)] at h2
        linarith
      have hsq := pow_le_pow_left₀ hγ (by linarith : γ ≤ ‖A.centroid ℝ x - B.centroid ℝ x‖) 2
      let μ := (A ∪ B).centroid ℝ x
      have hunion : clusterWCSS (A ∪ B) x μ = clusterWCSS A x μ + clusterWCSS B x μ := by
        simp only [clusterWCSS_apply, Finset.sum_union hAB]
      have hsplitA := clusterWCSS_eq_centroid_add hAne x μ
      have hsplitB := clusterWCSS_eq_centroid_add hBne x μ
      have htwo := two_point_wcss_ge (Nat.cast_pos.mpr hAne.card_pos)
        (Nat.cast_pos.mpr hBne.card_pos) (A.centroid ℝ x) (B.centroid ℝ x) μ
      have hmul : (((A.card : ℝ) * (B.card : ℝ)) / ((A.card : ℝ) + (B.card : ℝ))) * γ ^ 2 ≤
          (((A.card : ℝ) * (B.card : ℝ)) / ((A.card : ℝ) + (B.card : ℝ))) *
            ‖A.centroid ℝ x - B.centroid ℝ x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hBne]; simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne]; simp

private lemma clusterWCSS_sub_sdiff_le [DecidableEq ι] {S M : Finset ι} (hMS : M ⊆ S)
    (x : ι → E) (θ : E) {D : ℝ} (hS : ∀ i ∈ S, dist (x i) θ ≤ D) :
    clusterWCSS S x (S.centroid ℝ x) - clusterWCSS (S \ M) x ((S \ M).centroid ℝ x) ≤
      4 * (M.card : ℝ) * D ^ 2 := by
  by_cases hne : (S \ M).Nonempty
  · let μ : E := (S \ M).centroid ℝ x
    have hμ := dist_centroid_le_of_ball hne x θ fun i hi ↦ hS i (Finset.sdiff_subset hi)
    have hcent := clusterWCSS_centroid_le S x μ
    have hpart : clusterWCSS S x μ = clusterWCSS (S \ M) x μ + clusterWCSS M x μ := by
      simp only [clusterWCSS_apply]
      rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hMS]
    have hM : clusterWCSS M x μ ≤ 4 * (M.card : ℝ) * D ^ 2 := by
      rw [clusterWCSS_apply]
      calc ∑ i ∈ M, ‖x i - μ‖ ^ 2
          ≤ ∑ _i ∈ M, (2 * D) ^ 2 := Finset.sum_le_sum fun i hi ↦ by
              have h1 := dist_triangle (x i) θ μ; rw [dist_comm θ μ] at h1
              rw [← dist_eq_norm]
              exact pow_le_pow_left₀ dist_nonneg (by linarith [hS i (hMS hi)]) 2
        _ = 4 * (M.card : ℝ) * D ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  · have heq : S \ M = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hSM : S = M := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp heq) hMS
    rw [heq, clusterWCSS_empty, sub_zero, hSM]
    calc clusterWCSS M x (M.centroid ℝ x) ≤ clusterWCSS M x θ := clusterWCSS_centroid_le M x θ
      _ ≤ ∑ _i ∈ M, D ^ 2 := by
          rw [clusterWCSS_apply]; exact Finset.sum_le_sum fun i hi ↦ by
            rw [← dist_eq_norm]; exact pow_le_pow_left₀ dist_nonneg (hS i (hMS hi)) 2
      _ ≤ 4 * (M.card : ℝ) * D ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; nlinarith [sq_nonneg D]

end KMeansBounds

section Median1D

variable {ι : Type*}

/-- One-dimensional continuous median objective $\phi(S) := \inf_{t \in \mathbb{R}}
\sum_{i \in S} |x_i - t|$. -/
noncomputable def medianObj (x : ι → ℝ) (S : Finset ι) : ℝ :=
  sInf {v : ℝ | ∃ t : ℝ, v = ∑ i ∈ S, |x i - t|}

/-- Definitional unfolding of `medianObj`. -/
lemma medianObj_def (x : ι → ℝ) (S : Finset ι) :
    medianObj x S = sInf {v : ℝ | ∃ t : ℝ, v = ∑ i ∈ S, |x i - t|} := by rfl

/-- Values in the defining set of `medianObj` are bounded below by `0`. -/
lemma medianObj_bddBelow (x : ι → ℝ) (S : Finset ι) :
    BddBelow {v : ℝ | ∃ t : ℝ, v = ∑ i ∈ S, |x i - t|} :=
  ⟨0, fun _ ⟨_, ht⟩ ↦ ht ▸ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩

/-- Any threshold `t : ℝ` upper-bounds `medianObj`. -/
theorem medianObj_le (x : ι → ℝ) (S : Finset ι) (t : ℝ) :
    medianObj x S ≤ ∑ i ∈ S, |x i - t| := by
  rw [medianObj_def]; exact csInf_le (medianObj_bddBelow x S) ⟨t, rfl⟩

/-- Lower-bound characterization of `medianObj`. -/
theorem le_medianObj (x : ι → ℝ) (S : Finset ι) {b : ℝ}
    (hb : ∀ t : ℝ, b ≤ ∑ i ∈ S, |x i - t|) : b ≤ medianObj x S := by
  rw [medianObj_def]; exact le_csInf ⟨∑ i ∈ S, |x i - 0|, 0, rfl⟩ fun _ ⟨t, ht⟩ ↦ ht ▸ hb t

/-- Nonnegativity of `medianObj`. -/
lemma medianObj_nonneg (x : ι → ℝ) (S : Finset ι) : 0 ≤ medianObj x S :=
  le_medianObj x S fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- On an empty set, `medianObj` vanishes. -/
@[simp]
lemma medianObj_empty (x : ι → ℝ) : medianObj x ∅ = 0 :=
  le_antisymm (by simpa using medianObj_le x ∅ 0) (medianObj_nonneg x ∅)

private lemma abs_sub_clamp_le {a b x t : ℝ} (hab : a ≤ b) (hx : x ∈ Set.Icc a b) :
    |x - max a (min b t)| ≤ |x - t| := by
  rcases le_total t a with hta | hat
  · rw [max_eq_left (min_le_of_right_le hta), abs_of_nonneg (by linarith [hx.1]),
      abs_of_nonneg (by linarith [hx.1])]; linarith
  · rcases le_total t b with htb | hbt
    · rw [min_eq_right htb, max_eq_right hat]
    · rw [min_eq_left hbt, max_eq_right hab, abs_sub_comm, abs_of_nonneg (by linarith [hx.2]),
        abs_sub_comm x t, abs_of_nonneg (by linarith [hx.2])]; linarith

/-- If every point of `S` lies in `[a, b]` with `a ≤ b`, then `medianObj x S` is attained by a
global minimizer `tStar ∈ [a, b]`. -/
theorem exists_isMinOn_medianObj_Icc (x : ι → ℝ) (S : Finset ι) {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ i ∈ S, x i ∈ Set.Icc a b) :
    ∃ tStar ∈ Set.Icc a b, medianObj x S = ∑ i ∈ S, |x i - tStar| ∧
      ∀ t : ℝ, ∑ i ∈ S, |x i - tStar| ≤ ∑ i ∈ S, |x i - t| := by
  classical
  let f : ℝ → ℝ := fun t ↦ ∑ i ∈ S, |x i - t|
  have hcont : ContinuousOn f (Set.Icc a b) := by
    dsimp only [f]; clear hx f
    induction S using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert i S hi ih =>
        have hsum : (fun t ↦ ∑ j ∈ insert i S, |x j - t|) =
            (fun t ↦ |x i - t| + ∑ j ∈ S, |x j - t|) := by
          ext t; exact Finset.sum_insert hi
        rw [hsum]
        exact ((continuous_const.sub continuous_id).abs.continuousOn).add ih
  obtain ⟨tStar, htStar, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hcont
  have hglobal : ∀ t : ℝ, f tStar ≤ f t := fun t ↦
    (hmin ⟨le_max_left a _, max_le hab (min_le_left b t)⟩).trans
      (Finset.sum_le_sum fun i hi ↦ abs_sub_clamp_le hab (hx i hi))
  exact ⟨tStar, htStar, le_antisymm (medianObj_le x S tStar) (le_medianObj x S hglobal), hglobal⟩

private lemma exists_medianObj_eq_sum (x : ι → ℝ) (S : Finset ι) :
    ∃ tStar : ℝ, medianObj x S = ∑ i ∈ S, |x i - tStar| := by
  by_cases hS : S.Nonempty
  · obtain ⟨i, hi⟩ := hS
    obtain ⟨tStar, _, heq, _⟩ := exists_isMinOn_medianObj_Icc x S
      ((Finset.inf'_le x hi).trans (Finset.le_sup' x hi))
      fun j hj ↦ ⟨Finset.inf'_le x hj, Finset.le_sup' x hj⟩
    exact ⟨tStar, heq⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; exact ⟨0, by simp⟩

/-- For 1D continuous $k$-median, the partition-profiled objective equals the sum of fiber
median objectives $\sum_j \phi(C_j)$. -/
theorem partitionOptObj_id_eq_sum_medianObj [Fintype ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x : ι → ℝ) (c : ι → κ) :
    partitionOptObj x id c = ∑ j : κ, medianObj x (clusterFiber c j) := by
  have hobj : ∀ θ : κ → ℝ,
      clusteringObj x id c θ = ∑ j : κ, ∑ i ∈ clusterFiber c j, |x i - θ j| := fun θ ↦ by
    rw [clusteringObj_eq_sum_clusterFiber]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [id_eq, Real.dist_eq]
  refine le_antisymm ?_ ?_
  · choose θ hθ using fun j : κ ↦ exists_medianObj_eq_sum x (clusterFiber c j)
    calc partitionOptObj x id c
        ≤ clusteringObj x id c θ := partitionOptObj_le x isAdmissibleLoss_id c θ
      _ = ∑ j : κ, medianObj x (clusterFiber c j) := by
          rw [hobj θ]; exact Finset.sum_congr rfl fun j _ ↦ (hθ j).symm
  · refine le_partitionOptObj x id c fun θ ↦ ?_
    rw [hobj θ]; exact Finset.sum_le_sum fun j _ ↦ medianObj_le x (clusterFiber c j) (θ j)

private lemma medianObj_neg (x : ι → ℝ) (S : Finset ι) :
    medianObj (fun i ↦ -x i) S = medianObj x S := by
  have heq : ∀ t : ℝ, (∑ i ∈ S, |-x i - t|) = ∑ i ∈ S, |x i - (-t)| := fun t ↦
    Finset.sum_congr rfl fun i _ ↦ by rw [show -x i - t = -(x i - (-t)) by ring, abs_neg]
  refine le_antisymm (le_medianObj x S fun t ↦ ?_) (le_medianObj (fun i ↦ -x i) S fun t ↦ ?_)
  · rw [show (∑ i ∈ S, |x i - t|) = ∑ i ∈ S, |-x i - (-t)| by
      simpa only [neg_neg] using (heq (-t)).symm]
    exact medianObj_le (fun i ↦ -x i) S (-t)
  · rw [heq t]; exact medianObj_le x S (-t)

private lemma medianObj_sub_sdiff_le [DecidableEq ι] {S M : Finset ι} (hMS : M ⊆ S)
    (x : ι → ℝ) {u D : ℝ} (hD : 0 ≤ D) (hS : ∀ i ∈ S, x i ∈ Set.Icc (u - D) (u + D)) :
    medianObj x S - medianObj x (S \ M) ≤ 2 * (M.card : ℝ) * D := by
  obtain ⟨t, ht, hmed, _⟩ :=
    exists_isMinOn_medianObj_Icc x (S \ M) (by linarith) fun i hi ↦ hS i (Finset.sdiff_subset hi)
  have hle := medianObj_le x S t
  have hsplit : ∑ i ∈ S, |x i - t| = (∑ i ∈ S \ M, |x i - t|) + ∑ i ∈ M, |x i - t| := by
    rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hMS]
  have hM : ∑ i ∈ M, |x i - t| ≤ 2 * (M.card : ℝ) * D := by
    calc ∑ i ∈ M, |x i - t| ≤ ∑ _i ∈ M, (2 * D) := Finset.sum_le_sum fun i hi ↦ by
            have hxi := hS i (hMS hi); rw [abs_sub_le_iff]
            constructor <;> linarith [hxi.1, hxi.2, ht.1, ht.2]
      _ = 2 * (M.card : ℝ) * D := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  linarith

end Median1D

/-! ### Section 2: Lemma A.1 (1D Merge Penalty for Linear Loss) -/

section LemmaA1

variable {ι : Type*}

private lemma merge_penalty_1d_linear_of_card_le [DecidableEq ι] {A B : Finset ι}
    (hAB : Disjoint A B) (hcard : B.card ≤ A.card) (x : ι → ℝ) {u₁ u₂ D γ : ℝ}
    (hD : 0 ≤ D) (hγ : 0 ≤ γ) (hsep : γ ≤ u₂ - u₁ - 2 * D)
    (hA : ∀ i ∈ A, x i ∈ Set.Icc (u₁ - D) (u₁ + D))
    (hB : ∀ i ∈ B, x i ∈ Set.Icc (u₂ - D) (u₂ + D)) :
    medianObj x A + medianObj x B + γ * (B.card : ℝ) ≤ medianObj x (A ∪ B) := by
  let τ₁ : ℝ := u₁ + D; let τ₂ : ℝ := u₂ - D
  have hτ : γ ≤ τ₂ - τ₁ := by dsimp only [τ₁, τ₂]; linarith
  have hAB_mem : ∀ i ∈ A ∪ B, x i ∈ Set.Icc (u₁ - D) (u₂ + D) := fun i hi ↦ by
    rcases Finset.mem_union.mp hi with hiA | hiB
    · exact ⟨(hA i hiA).1, (hA i hiA).2.trans (by linarith)⟩
    · exact ⟨(by linarith : u₁ - D ≤ u₂ - D).trans (hB i hiB).1, (hB i hiB).2⟩
  obtain ⟨tStar, _, hmed, _⟩ := exists_isMinOn_medianObj_Icc x (A ∪ B) (by linarith) hAB_mem
  let tOpt : ℝ := min tStar τ₁
  have htOpt_le : tOpt ≤ τ₁ := min_le_right _ _
  have hF_opt : ∑ i ∈ A ∪ B, |x i - tOpt| = medianObj x (A ∪ B) := by
    rcases le_or_gt tStar τ₁ with hle | hgt
    · rw [show tOpt = tStar from min_eq_left hle, hmed]
    · have hA_diff : ∑ i ∈ A, |x i - tStar| =
          (∑ i ∈ A, |x i - τ₁|) + (A.card : ℝ) * (tStar - τ₁) := by
        rw [show (A.card : ℝ) * (tStar - τ₁) = ∑ _i ∈ A, (tStar - τ₁) by
          rw [Finset.sum_const, nsmul_eq_mul]]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ by
          have hxi := (hA i hi).2
          rw [abs_sub_comm (x i) tStar, abs_of_nonneg (by linarith),
            abs_sub_comm (x i) τ₁, abs_of_nonneg (by linarith)]; ring
      have hB_diff : ∑ i ∈ B, |x i - τ₁| ≤
          (∑ i ∈ B, |x i - tStar|) + (B.card : ℝ) * (tStar - τ₁) := by
        rw [show (B.card : ℝ) * (tStar - τ₁) = ∑ _i ∈ B, (tStar - τ₁) by
          rw [Finset.sum_const, nsmul_eq_mul]]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ by
          have htri := abs_sub_le (x i) tStar τ₁
          rwa [abs_of_nonneg (sub_nonneg.mpr hgt.le)] at htri
      have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sub_nonneg.mpr hgt.le)
      have hle_sum : ∑ i ∈ A ∪ B, |x i - τ₁| ≤ ∑ i ∈ A ∪ B, |x i - tStar| := by
        rw [Finset.sum_union hAB, Finset.sum_union hAB]; linarith
      rw [show tOpt = τ₁ from min_eq_right hgt.le]
      exact le_antisymm (hle_sum.trans_eq hmed.symm) (medianObj_le x (A ∪ B) τ₁)
  have hpart : medianObj x (A ∪ B) = (∑ i ∈ A, |x i - tOpt|) + ∑ i ∈ B, |x i - tOpt| := by
    rw [← hF_opt, Finset.sum_union hAB]
  have hA_lb : medianObj x A ≤ ∑ i ∈ A, |x i - tOpt| := medianObj_le x A tOpt
  have hsumB : (∑ i ∈ B, |x i - τ₂|) + (B.card : ℝ) * (τ₂ - τ₁) ≤ ∑ i ∈ B, |x i - tOpt| := by
    calc (∑ i ∈ B, |x i - τ₂|) + (B.card : ℝ) * (τ₂ - τ₁)
        = ∑ i ∈ B, (|x i - τ₂| + (τ₂ - τ₁)) := by
          simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ B, |x i - tOpt| := Finset.sum_le_sum fun i hi ↦ by
          have hxi := (hB i hi).1
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  have h1 := medianObj_le x B τ₂
  have h2 : γ * (B.card : ℝ) ≤ (B.card : ℝ) * (τ₂ - τ₁) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hτ (Nat.cast_nonneg _)
  linarith

/-- **Lemma A.1 (`lem:1d_merge_penalty_app`, `A.tex:54-148`)**: merging two separated 1D subsets
$A \subset [u_1 - D, u_1 + D]$ and $B \subset [u_2 - D, u_2 + D]$ with $u_2 - u_1 - 2 D \ge \gamma$
incurs at least $\gamma \min\{|A|, |B|\}$ additional 1D median cost. -/
theorem merge_penalty_1d_linear [DecidableEq ι] {A B : Finset ι} (hAB : Disjoint A B)
    (x : ι → ℝ) {u₁ u₂ D γ : ℝ} (hD : 0 ≤ D) (hγ : 0 ≤ γ) (hsep : γ ≤ u₂ - u₁ - 2 * D)
    (hA : ∀ i ∈ A, x i ∈ Set.Icc (u₁ - D) (u₁ + D))
    (hB : ∀ i ∈ B, x i ∈ Set.Icc (u₂ - D) (u₂ + D)) :
    medianObj x A + medianObj x B + γ * min (A.card : ℝ) (B.card : ℝ) ≤
      medianObj x (A ∪ B) := by
  rcases le_total B.card A.card with hBA | hAB_card
  · rw [min_eq_right (Nat.cast_le.mpr hBA)]
    exact merge_penalty_1d_linear_of_card_le hAB hBA x hD hγ hsep hA hB
  · rw [min_eq_left (Nat.cast_le.mpr hAB_card)]
    have hmain := merge_penalty_1d_linear_of_card_le hAB.symm hAB_card (fun i ↦ -x i)
      (u₁ := -u₂) (u₂ := -u₁) hD hγ (by linarith)
      (fun i hi ↦ ⟨by linarith [(hB i hi).2], by linarith [(hB i hi).1]⟩)
      (fun i hi ↦ ⟨by linarith [(hA i hi).2], by linarith [(hA i hi).1]⟩)
    simpa only [medianObj_neg, Finset.union_comm B A, add_comm (medianObj x B) (medianObj x A)]
      using hmain

/-- `Finset ℝ` specialization of Lemma A.1 (`merge_penalty_1d_linear`). -/
theorem merge_penalty_1d_linear_set {A B : Finset ℝ} (hAB : Disjoint A B)
    {u₁ u₂ D γ : ℝ} (hD : 0 ≤ D) (hγ : 0 ≤ γ) (hsep : γ ≤ u₂ - u₁ - 2 * D)
    (hA : ∀ x ∈ A, x ∈ Set.Icc (u₁ - D) (u₁ + D))
    (hB : ∀ x ∈ B, x ∈ Set.Icc (u₂ - D) (u₂ + D)) :
    medianObj id A + medianObj id B + γ * min (A.card : ℝ) (B.card : ℝ) ≤
      medianObj id (A ∪ B) :=
  merge_penalty_1d_linear hAB id hD hγ hsep hA hB

end LemmaA1

/-! ### Section 3: Lemma A.2 (Lower Bound on the $k$-Means Mixing Coefficient) -/

section LemmaA2

/-- Mixing coefficient $\Psi(m_1, m_2) :=
\frac{(n_1 - m_1) m_2}{n_1 - m_1 + m_2} + \frac{(n_2 - m_2) m_1}{n_2 - m_2 + m_1}$
in the two-cluster $k$-means ANOVA bound (`A.tex:161-167`), with `0 / 0 = 0` matching the
convention when a numerator vanishes. -/
noncomputable def kmeansMixCoeff (n₁ n₂ m₁ m₂ : ℝ) : ℝ :=
  ((n₁ - m₁) * m₂) / (n₁ - m₁ + m₂) + ((n₂ - m₂) * m₁) / (n₂ - m₂ + m₁)

/-- Definitional unfolding of `kmeansMixCoeff`. -/
lemma kmeansMixCoeff_def (n₁ n₂ m₁ m₂ : ℝ) :
    kmeansMixCoeff n₁ n₂ m₁ m₂ =
      ((n₁ - m₁) * m₂) / (n₁ - m₁ + m₂) + ((n₂ - m₂) * m₁) / (n₂ - m₂ + m₁) := by rfl

private noncomputable def parSum (x y : ℝ) : ℝ := x * y / (x + y)

private lemma parSum_concave_combo {x₁ y₁ x₂ y₂ t : ℝ} (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁)
    (hx₂ : 0 ≤ x₂) (hy₂ : 0 ≤ y₂) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * parSum x₁ y₁ + t * parSum x₂ y₂ ≤
      parSum ((1 - t) * x₁ + t * x₂) ((1 - t) * y₁ + t * y₂) := by
  dsimp only [parSum]
  rcases eq_or_lt_of_le (add_nonneg hx₁ hy₁) with h1 | h1
  · have hx10 : x₁ = 0 := by linarith
    have hy10 : y₁ = 0 := by linarith
    subst hx10 hy10; simp only [mul_zero, zero_add, zero_div]
    rcases eq_or_lt_of_le ht0 with rfl | htp
    · simp
    · have hlin : (t * x₂) * (t * y₂) / (t * x₂ + t * y₂) = t * (x₂ * y₂ / (x₂ + y₂)) := by
        rw [show (t * x₂) * (t * y₂) = t * (t * (x₂ * y₂)) by ring, ← mul_add,
          mul_div_mul_left _ _ htp.ne', mul_div_assoc']
      linarith
  · rcases eq_or_lt_of_le (add_nonneg hx₂ hy₂) with h2 | h2
    · have hx20 : x₂ = 0 := by linarith
      have hy20 : y₂ = 0 := by linarith
      subst hx20 hy20; simp only [mul_zero, add_zero, zero_div]
      rcases eq_or_lt_of_le (sub_nonneg.mpr ht1) with h1t | h1tp
      · have : t = 1 := by linarith
        subst this; simp
      · have hlin : ((1 - t) * x₁) * ((1 - t) * y₁) / ((1 - t) * x₁ + (1 - t) * y₁) =
            (1 - t) * (x₁ * y₁ / (x₁ + y₁)) := by
          rw [show ((1 - t) * x₁) * ((1 - t) * y₁) = (1 - t) * ((1 - t) * (x₁ * y₁)) by ring,
            ← mul_add, mul_div_mul_left _ _ h1tp.ne', mul_div_assoc']
        linarith
    · have hden : 0 < ((1 - t) * x₁ + t * x₂) + ((1 - t) * y₁ + t * y₂) := by
        rw [show ((1 - t) * x₁ + t * x₂) + ((1 - t) * y₁ + t * y₂) =
            (1 - t) * (x₁ + y₁) + t * (x₂ + y₂) by ring]
        rcases eq_or_lt_of_le ht0 with rfl | htp
        · simpa using h1
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) h1.le) (mul_pos htp h2)
      have hterm1 : (1 - t) * (x₁ * y₁ / (x₁ + y₁)) = (1 - t) * x₁ * y₁ / (x₁ + y₁) := by
        ring
      have hterm2 : t * (x₂ * y₂ / (x₂ + y₂)) = t * x₂ * y₂ / (x₂ + y₂) := by
        ring
      rw [hterm1, hterm2, div_add_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (mul_pos h1 h2) hden]
      have hsq := mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg (x₁ * y₂ - x₂ * y₁))
      have hid :
          ((1 - t) * x₁ + t * x₂) * ((1 - t) * y₁ + t * y₂) * ((x₁ + y₁) * (x₂ + y₂)) -
            ((1 - t) * x₁ * y₁ * (x₂ + y₂) + t * x₂ * y₂ * (x₁ + y₁)) *
              (((1 - t) * x₁ + t * x₂) + ((1 - t) * y₁ + t * y₂)) =
            t * (1 - t) * (x₁ * y₂ - x₂ * y₁) ^ 2 := by ring
      linarith

/-- **Lemma A.2 (`lem:anova_mix_lb_app`, `A.tex:154-286`)**: for $0 \le n_1 \le n_2$,
$n_1 + n_2 > 0$, $0 \le m_1 \le n_1$, $0 \le m_2 \le n_2$, and $m_1 + m_2 \le (n_1 + n_2) / 2$,
the $k$-means mixing coefficient satisfies $\Psi(m_1, m_2) \ge \frac{n_1}{n_1 + n_2} (m_1 + m_2)$.
-/
theorem kmeansMixCoeff_ge_balance_mul {n₁ n₂ m₁ m₂ : ℝ} (hn₁ : 0 ≤ n₁) (hle : n₁ ≤ n₂)
    (hn : 0 < n₁ + n₂) (hm₁0 : 0 ≤ m₁) (hm₁ : m₁ ≤ n₁) (hm₂0 : 0 ≤ m₂) (hm₂ : m₂ ≤ n₂)
    (hm : m₁ + m₂ ≤ (n₁ + n₂) / 2) :
    (n₁ / (n₁ + n₂)) * (m₁ + m₂) ≤ kmeansMixCoeff n₁ n₂ m₁ m₂ := by
  set m : ℝ := m₁ + m₂
  have hm0 : 0 ≤ m := add_nonneg hm₁0 hm₂0
  have hmn₂ : m ≤ n₂ := by linarith
  have hn₂ : 0 < n₂ := by linarith
  have h0 : (n₁ / (n₁ + n₂)) * m ≤ kmeansMixCoeff n₁ n₂ 0 m := by
    rw [kmeansMixCoeff_def]; simp only [sub_zero, mul_zero, zero_div, add_zero]
    rcases eq_or_lt_of_le hn₁ with rfl | hn₁p
    · simp
    · rcases eq_or_lt_of_le hm0 with hm_z | hmp
      · simp [← hm_z]
      · rw [div_mul_eq_mul_div, div_le_div_iff₀ hn (add_pos hn₁p hmp)]
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hn₁ hm0)
  have h1 : (n₁ / (n₁ + n₂)) * m ≤ kmeansMixCoeff n₁ n₂ (min n₁ m) (m - min n₁ m) := by
    rcases le_total m n₁ with hmn₁ | hn₁m
    · rw [min_eq_right hmn₁, sub_self, kmeansMixCoeff_def]
      simp only [mul_zero, zero_div, sub_zero, zero_add]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hn (add_pos_of_pos_of_nonneg hn₂ hm0)]
      nlinarith [mul_nonneg hm0 (sub_nonneg.mpr (mul_le_mul hle (hmn₁.trans hle) hm0 hn₂.le))]
    · rw [min_eq_left hn₁m, kmeansMixCoeff_def]
      simp only [sub_self, zero_mul, zero_div, zero_add]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hn (by linarith : 0 < n₂ - (m - n₁) + n₁)]
      have hsq : n₁ * m ≤ (n₁ + n₂ - m) ^ 2 := by
        nlinarith [mul_le_mul (by linarith : n₁ ≤ n₁ + n₂ - m)
          (by linarith : m ≤ n₁ + n₂ - m) hm0 (by linarith : 0 ≤ n₁ + n₂ - m)]
      nlinarith [mul_nonneg hn₁ (sub_nonneg.mpr hsq)]
  set b : ℝ := min n₁ m
  have hm₁b : m₁ ≤ b := le_min hm₁ (by linarith [hm₂0])
  have hb_nn : 0 ≤ b := le_min hn₁ hm0
  rcases eq_or_lt_of_le hb_nn with hb0 | hb_pos
  · have hm₁0' : m₁ = 0 := le_antisymm (hm₁b.trans_eq hb0.symm) hm₁0
    simpa [hm₁0', m] using h0
  · let t : ℝ := m₁ / b
    have ht0 : 0 ≤ t := div_nonneg hm₁0 hb_pos.le
    have ht1 : t ≤ 1 := (div_le_one hb_pos).mpr hm₁b
    have htb : t * b = m₁ := div_mul_cancel₀ m₁ hb_pos.ne'
    have hax : (1 - t) * n₁ + t * (n₁ - b) = n₁ - m₁ := by linarith [sub_mul 1 t n₁, mul_sub t n₁ b]
    have hay : (1 - t) * m + t * (m - b) = m₂ := by linarith [sub_mul 1 t m, mul_sub t m b]
    have hbx : (1 - t) * (n₂ - m) + t * (n₂ - m + b) = n₂ - m₂ := by
      linarith [sub_mul 1 t (n₂ - m), mul_add t (n₂ - m) b]
    have hby : (1 - t) * 0 + t * b = m₁ := by linarith
    have hc1 := parSum_concave_combo hn₁ hm0 (sub_nonneg.mpr (min_le_left n₁ m))
      (sub_nonneg.mpr (min_le_right n₁ m)) ht0 ht1
    have hc2 := parSum_concave_combo (sub_nonneg.mpr hmn₂) le_rfl
      (add_nonneg (sub_nonneg.mpr hmn₂) hb_nn) hb_nn ht0 ht1
    rw [hax, hay] at hc1; rw [hbx, hby] at hc2
    have hcomb : (1 - t) * kmeansMixCoeff n₁ n₂ 0 m +
        t * kmeansMixCoeff n₁ n₂ b (m - b) ≤ kmeansMixCoeff n₁ n₂ m₁ m₂ := by
      rw [kmeansMixCoeff_def, kmeansMixCoeff_def, kmeansMixCoeff_def]
      dsimp only [parSum] at hc1 hc2
      have hs1 : n₂ - (m - b) = n₂ - m + b := by ring
      rw [hs1, sub_zero]
      linarith
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    exact (by nlinarith : (n₁ / (n₁ + n₂)) * m ≤
      (1 - t) * kmeansMixCoeff n₁ n₂ 0 m + t * kmeansMixCoeff n₁ n₂ b (m - b)).trans hcomb

end LemmaA2

/-! ### Section 4: Relabeling Helpers and Theorem 4.1 (`two_cluster_thresholds`) -/

section Theorem41

private lemma fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp

private lemma two_cluster_balanceCoeff_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (cStar : ι → Fin 2) (hcard : (clusterFiber cStar 0).card ≤ (clusterFiber cStar 1).card) :
    balanceCoeff cStar = ((clusterFiber cStar 0).card : ℝ) / (Fintype.card ι : ℝ) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hle : ((clusterFiber cStar 0).card : ℝ) / (Fintype.card ι : ℝ) ≤
      ((clusterFiber cStar 1).card : ℝ) / (Fintype.card ι : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) hn.le
  refine le_antisymm (balanceCoeff_le cStar 0) ?_
  rw [balanceCoeff_def, Finset.le_inf'_iff]; intro j _
  rcases fin_two_cases j with rfl | rfl
  · exact le_rfl
  · exact hle

private lemma two_cluster_card_add {ι : Type*} [Fintype ι] (cStar : ι → Fin 2) :
    (clusterFiber cStar 0).card + (clusterFiber cStar 1).card = Fintype.card ι := by
  simpa only [Fin.sum_univ_two] using sum_card_clusterFiber cStar

private lemma two_cluster_swap_equiv {ι X : Type*} [Fintype ι] [Nonempty ι] [PseudoMetricSpace X]
    (x : ι → X) (g : ℝ → ℝ) (cStar cHat : ι → Fin 2) (θStar : Fin 2 → X) :
    let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let cStar' := π ∘ cStar; let cHat' := π ∘ cHat; let θStar' := θStar ∘ π
    (clusterFiber cStar' 0 = clusterFiber cStar 1 ∧
      clusterFiber cStar' 1 = clusterFiber cStar 0) ∧
    balanceCoeff cStar' = balanceCoeff cStar ∧
    (0 < hammingDist cHat cStar → 0 < hammingDist cHat' cStar') ∧
    (∀ i, dist (x i) (θStar' (cStar' i)) = dist (x i) (θStar (cStar i))) ∧
    dist (θStar' 0) (θStar' 1) = dist (θStar 0) (θStar 1) ∧
    partitionOptObj x g cStar' = partitionOptObj x g cStar ∧
    partitionOptObj x g cHat' = partitionOptObj x g cHat := by
  let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hf0 : clusterFiber (π ∘ cStar) 0 = clusterFiber cStar 1 := by
    ext i; simp only [mem_clusterFiber_iff, Function.comp_apply]
    rcases fin_two_cases (cStar i) with h | h <;> simp [h, π]
  have hf1 : clusterFiber (π ∘ cStar) 1 = clusterFiber cStar 0 := by
    ext i; simp only [mem_clusterFiber_iff, Function.comp_apply]
    rcases fin_two_cases (cStar i) with h | h <;> simp [h, π]
  have hcb : balanceCoeff (π ∘ cStar) = balanceCoeff cStar := by
    refine le_antisymm ?_ ?_
    · rw [balanceCoeff_def cStar, Finset.le_inf'_iff]; intro j _
      rcases fin_two_cases j with rfl | rfl
      · simpa only [← hf1] using balanceCoeff_le (π ∘ cStar) 1
      · simpa only [← hf0] using balanceCoeff_le (π ∘ cStar) 0
    · rw [balanceCoeff_def (π ∘ cStar), Finset.le_inf'_iff]; intro j _
      rcases fin_two_cases j with rfl | rfl
      · simpa only [hf0] using balanceCoeff_le cStar 1
      · simpa only [hf1] using balanceCoeff_le cStar 0
  refine ⟨⟨hf0, hf1⟩, hcb, ?_, fun i ↦ ?_, ?_, partitionOptObj_perm x g cStar π,
    partitionOptObj_perm x g cHat π⟩
  · intro hdiff; by_contra hle; push Not at hle
    obtain ⟨τ, hτ⟩ := (hammingDist_eq_zero_iff (π ∘ cHat) (π ∘ cStar)).mp
      (le_antisymm hle (hammingDist_nonneg _ _))
    have heq : cHat = (π * τ * π) ∘ cStar := funext fun i ↦ by
      have hi := congrFun hτ i; simp only [Function.comp_apply] at hi
      calc cHat i = π (π (cHat i)) := by simp [π]
        _ = π (τ (π (cStar i))) := congrArg π hi
        _ = (π * τ * π) (cStar i) := rfl
    linarith [(hammingDist_eq_zero_iff cHat cStar).mpr ⟨_, heq⟩]
  · simp [Function.comp_apply]
  · simp [Function.comp_apply, dist_comm]

private lemma exists_aligned_two_cluster {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (cStar cHat : ι → Fin 2) (hdiff : 0 < hammingDist cHat cStar) :
    ∃ (σ : Equiv.Perm (Fin 2)),
      let c' := σ ∘ cHat
      let M₁ := clusterFiber cStar 0 ∩ clusterFiber c' 1
      let M₂ := clusterFiber cStar 1 ∩ clusterFiber c' 0
      1 ≤ M₁.card + M₂.card ∧ 2 * (M₁.card + M₂.card) ≤ Fintype.card ι := by
  let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hcard_eq : ∀ c : ι → Fin 2,
      (clusterFiber cStar 0 ∩ clusterFiber c 1).card +
        (clusterFiber cStar 1 ∩ clusterFiber c 0).card =
      (Finset.univ.filter fun i : ι ↦ c i ≠ cStar i).card := fun c ↦ by
    have hd : Disjoint (clusterFiber cStar 0 ∩ clusterFiber c 1)
        (clusterFiber cStar 1 ∩ clusterFiber c 0) :=
      (disjoint_clusterFiber cStar (by decide)).mono Finset.inter_subset_left
        Finset.inter_subset_left
    rw [← Finset.card_union_of_disjoint hd]
    congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_inter, mem_clusterFiber_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rcases fin_two_cases (cStar i) with hcs | hcs <;>
      rcases fin_two_cases (c i) with hc | hc <;> simp [hcs, hc]
  have hsum : (Finset.univ.filter fun i : ι ↦ cHat i ≠ cStar i).card +
      (Finset.univ.filter fun i : ι ↦ (π ∘ cHat) i ≠ cStar i).card = Fintype.card ι := by
    have hcompl : (Finset.univ.filter fun i : ι ↦ (π ∘ cHat) i ≠ cStar i) =
        Finset.univ.filter fun i : ι ↦ ¬ cHat i ≠ cStar i := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, not_not]
      rcases fin_two_cases (cStar i) with hcs | hcs <;>
        rcases fin_two_cases (cHat i) with hc | hc <;> simp [π, hcs, hc]
    rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hne : ∀ σ : Equiv.Perm (Fin 2),
      1 ≤ (clusterFiber cStar 0 ∩ clusterFiber (σ ∘ cHat) 1).card +
        (clusterFiber cStar 1 ∩ clusterFiber (σ ∘ cHat) 0).card := fun σ ↦ by
    rw [hcard_eq]; by_contra hlt; push Not at hlt
    have heq : Finset.univ.filter (fun i : ι ↦ (σ ∘ cHat) i ≠ cStar i) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    have hfun : cHat = σ.symm ∘ cStar := funext fun i ↦ by
      have hi := Finset.filter_eq_empty_iff.mp heq (Finset.mem_univ i)
      rw [not_not] at hi
      exact (Equiv.eq_symm_apply σ).mpr hi
    linarith [(hammingDist_eq_zero_iff cHat cStar).mpr ⟨σ.symm, hfun⟩]
  rw [← hcard_eq cHat, ← hcard_eq (π ∘ cHat)] at hsum
  rcases le_total
      ((clusterFiber cStar 0 ∩ clusterFiber cHat 1).card +
        (clusterFiber cStar 1 ∩ clusterFiber cHat 0).card)
      ((clusterFiber cStar 0 ∩ clusterFiber (π ∘ cHat) 1).card +
        (clusterFiber cStar 1 ∩ clusterFiber (π ∘ cHat) 0).card) with hle | hle
  · refine ⟨1, hne 1, ?_⟩; change 2 * ((clusterFiber cStar 0 ∩ clusterFiber cHat 1).card +
      (clusterFiber cStar 1 ∩ clusterFiber cHat 0).card) ≤ Fintype.card ι; omega
  · exact ⟨π, hne π, by omega⟩

private lemma clusterFiber_two_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cStar cHat : ι → Fin 2) :
    let M₁ := clusterFiber cStar 0 ∩ clusterFiber cHat 1
    let M₂ := clusterFiber cStar 1 ∩ clusterFiber cHat 0
    clusterFiber cHat 0 = (clusterFiber cStar 0 \ M₁) ∪ M₂ ∧
    clusterFiber cHat 1 = (clusterFiber cStar 1 \ M₂) ∪ M₁ := by
  constructor <;> ext i <;>
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, mem_clusterFiber_iff] <;>
    rcases fin_two_cases (cStar i) with hcs | hcs <;>
    rcases fin_two_cases (cHat i) with hch | hch <;> simp [hcs, hch]

private lemma two_cluster_exact_recovery_kmeans_ordered {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ι → E} {cStar : ι → Fin 2}
    {θStar : Fin 2 → E} {D Δ : ℝ} (hx : ∀ i, dist (x i) (θStar (cStar i)) ≤ D)
    (hΔ : 2 * D < Δ) (hsep : Δ ≤ dist (θStar 0) (θStar 1))
    (hcard : (clusterFiber cStar 0).card ≤ (clusterFiber cStar 1).card)
    (hthr : balanceCoeff cStar * (Δ - 2 * D) ^ 2 > 4 * D ^ 2)
    {cHat : ι → Fin 2} (hdiff : 0 < hammingDist cHat cStar) :
    partitionOptObj x (fun r ↦ r ^ 2) cStar < partitionOptObj x (fun r ↦ r ^ 2) cHat := by
  classical
  obtain ⟨σ, hm_pos, hm_half⟩ := exists_aligned_two_cluster cStar cHat hdiff
  let c' := σ ∘ cHat
  rw [← partitionOptObj_perm x (fun r ↦ r ^ 2) cHat σ]
  change partitionOptObj x (fun r ↦ r ^ 2) cStar < partitionOptObj x (fun r ↦ r ^ 2) c'
  let C₁ := clusterFiber cStar 0; let C₂ := clusterFiber cStar 1
  let M₁ := C₁ ∩ clusterFiber c' 1; let M₂ := C₂ ∩ clusterFiber c' 0
  let A₁ := C₁ \ M₁; let A₂ := C₂ \ M₂
  obtain ⟨hChat0, hChat1⟩ := clusterFiber_two_decomp cStar c'
  set γ : ℝ := Δ - 2 * D
  have hγ : 0 < γ := sub_pos.mpr hΔ
  have hball₁ : ∀ i ∈ C₁, dist (x i) (θStar 0) ≤ D := fun i hi ↦ by
    simpa [(mem_clusterFiber_iff cStar 0 i).mp hi] using hx i
  have hball₂ : ∀ i ∈ C₂, dist (x i) (θStar 1) ≤ D := fun i hi ↦ by
    simpa [(mem_clusterFiber_iff cStar 1 i).mp hi] using hx i
  have hsep' : 2 * D + γ ≤ dist (θStar 0) (θStar 1) := by dsimp only [γ]; linarith
  have hdisj1 : Disjoint A₁ M₂ :=
    (disjoint_clusterFiber cStar (by decide)).mono Finset.sdiff_subset Finset.inter_subset_left
  have hdisj2 : Disjoint A₂ M₁ :=
    (disjoint_clusterFiber cStar (by decide)).mono Finset.sdiff_subset Finset.inter_subset_left
  have hmerge1 := clusterWCSS_union_ge_of_disjoint hdisj1 x hγ.le
    (fun i hi ↦ hball₁ i (Finset.sdiff_subset hi))
    (fun i hi ↦ hball₂ i (Finset.inter_subset_left hi)) hsep'
  have hmerge2 := clusterWCSS_union_ge_of_disjoint hdisj2 x hγ.le
    (fun i hi ↦ hball₂ i (Finset.sdiff_subset hi))
    (fun i hi ↦ hball₁ i (Finset.inter_subset_left hi)) (by rw [dist_comm]; exact hsep')
  rw [← hChat0] at hmerge1; rw [← hChat1] at hmerge2
  have hdel1 := clusterWCSS_sub_sdiff_le (Finset.inter_subset_left : M₁ ⊆ C₁) x (θStar 0) hball₁
  have hdel2 := clusterWCSS_sub_sdiff_le (Finset.inter_subset_left : M₂ ⊆ C₂) x (θStar 1) hball₂
  have hcA₁ : (A₁.card : ℝ) = (C₁.card : ℝ) - (M₁.card : ℝ) := by
    dsimp only [A₁]
    rw [Finset.card_sdiff_of_subset (Finset.inter_subset_left : M₁ ⊆ C₁),
      Nat.cast_sub (Finset.card_le_card (Finset.inter_subset_left : M₁ ⊆ C₁))]
  have hcA₂ : (A₂.card : ℝ) = (C₂.card : ℝ) - (M₂.card : ℝ) := by
    dsimp only [A₂]
    rw [Finset.card_sdiff_of_subset (Finset.inter_subset_left : M₂ ⊆ C₂),
      Nat.cast_sub (Finset.card_le_card (Finset.inter_subset_left : M₂ ⊆ C₂))]
  have hsum_card : (C₁.card : ℝ) + (C₂.card : ℝ) = (Fintype.card ι : ℝ) := by
    exact_mod_cast two_cluster_card_add cStar
  have hmix_lb : balanceCoeff cStar * ((M₁.card : ℝ) + (M₂.card : ℝ)) ≤
      kmeansMixCoeff (C₁.card : ℝ) (C₂.card : ℝ) (M₁.card : ℝ) (M₂.card : ℝ) := by
    dsimp only [C₁, C₂]
    rw [two_cluster_balanceCoeff_eq cStar hcard, ← hsum_card]
    exact kmeansMixCoeff_ge_balance_mul (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard)
      (by rw [hsum_card]; exact Nat.cast_pos.mpr Fintype.card_pos)
      (Nat.cast_nonneg _) (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left))
      (Nat.cast_nonneg _) (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left))
      (by
        rw [hsum_card]
        have hmR : (2 : ℝ) * ((M₁.card : ℝ) + (M₂.card : ℝ)) ≤ (Fintype.card ι : ℝ) := by
          exact_mod_cast hm_half
        linarith)
  have hopt_star : partitionOptObj x (fun r ↦ r ^ 2) cStar =
      clusterWCSS C₁ x (C₁.centroid ℝ x) + clusterWCSS C₂ x (C₂.centroid ℝ x) := by
    rw [partitionOptObj_sq_eq_sum_clusterWCSS, Fin.sum_univ_two]
  have hopt_hat : partitionOptObj x (fun r ↦ r ^ 2) c' =
      clusterWCSS (clusterFiber c' 0) x ((clusterFiber c' 0).centroid ℝ x) +
        clusterWCSS (clusterFiber c' 1) x ((clusterFiber c' 1).centroid ℝ x) := by
    rw [partitionOptObj_sq_eq_sum_clusterWCSS, Fin.sum_univ_two]
  have hpen :
      kmeansMixCoeff (C₁.card : ℝ) (C₂.card : ℝ) (M₁.card : ℝ) (M₂.card : ℝ) * γ ^ 2 -
          4 * ((M₁.card : ℝ) + (M₂.card : ℝ)) * D ^ 2 ≤
        partitionOptObj x (fun r ↦ r ^ 2) c' - partitionOptObj x (fun r ↦ r ^ 2) cStar := by
    rw [hopt_star, hopt_hat, kmeansMixCoeff_def, ← hcA₁, ← hcA₂]
    linarith [hmerge1, hmerge2, hdel1, hdel2,
      clusterWCSS_nonneg M₁ x (M₁.centroid ℝ x), clusterWCSS_nonneg M₂ x (M₂.centroid ℝ x)]
  have hm_posR : (0 : ℝ) < (M₁.card : ℝ) + (M₂.card : ℝ) := by exact_mod_cast hm_pos
  have hmul := mul_le_mul_of_nonneg_right hmix_lb (sq_nonneg γ)
  nlinarith

/-- **Theorem 4.1(i) (`thm:two_cluster_thresholds`, `04-examples.tex:106-112`, `A.tex:300-402`)**:
multiplicative form of the exact-recovery threshold for $k$-means in any real inner product space.
-/
theorem two_cluster_exact_recovery_kmeans {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ι → E} {cStar : ι → Fin 2}
    {θStar : Fin 2 → E} {D Δ : ℝ} (hx : ∀ i, dist (x i) (θStar (cStar i)) ≤ D)
    (hΔ : 2 * D < Δ) (hsep : Δ ≤ dist (θStar 0) (θStar 1))
    (hthr : balanceCoeff cStar * (Δ - 2 * D) ^ 2 > 4 * D ^ 2)
    {cHat : ι → Fin 2} (hdiff : 0 < hammingDist cHat cStar) :
    partitionOptObj x (fun r ↦ r ^ 2) cStar < partitionOptObj x (fun r ↦ r ^ 2) cHat := by
  by_cases hcard : (clusterFiber cStar 0).card ≤ (clusterFiber cStar 1).card
  · exact two_cluster_exact_recovery_kmeans_ordered hx hΔ hsep hcard hthr hdiff
  · obtain ⟨⟨hf0, hf1⟩, hcb_eq, hdiff', hx', hsep', hpS, hpH⟩ :=
      two_cluster_swap_equiv x (fun r ↦ r ^ 2) cStar cHat θStar
    rw [← hpS, ← hpH]
    exact two_cluster_exact_recovery_kmeans_ordered (fun i ↦ by rw [hx']; exact hx i) hΔ
      (by rw [hsep']; exact hsep) (by rw [hf0, hf1]; omega) (by rwa [hcb_eq]) (hdiff' hdiff)

/-- **Theorem 4.1(i)** in separation-ratio form: $\Delta / D > 2 + 2 / \sqrt{c_b}$. -/
theorem two_cluster_exact_recovery_kmeans_ratio {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ι → E} {cStar : ι → Fin 2}
    {θStar : Fin 2 → E} {D Δ : ℝ} (hx : ∀ i, dist (x i) (θStar (cStar i)) ≤ D)
    (hD : 0 < D) (hΔ : 2 * D < Δ) (hsep : Δ ≤ dist (θStar 0) (θStar 1))
    (hcb : 0 < balanceCoeff cStar) (hratio : Δ / D > 2 + 2 / Real.sqrt (balanceCoeff cStar))
    {cHat : ι → Fin 2} (hdiff : 0 < hammingDist cHat cStar) :
    partitionOptObj x (fun r ↦ r ^ 2) cStar < partitionOptObj x (fun r ↦ r ^ 2) cHat :=
  two_cluster_exact_recovery_kmeans hx hΔ hsep
    ((kmeans_threshold_iff_mul_sq hD hcb hΔ).mp hratio) hdiff

/-- **Theorem 4.1(i)** in condition-number form:
$\kappa_{\mathrm{means}}(\Delta - 2 D, D) < c_b / 4$. -/
theorem two_cluster_exact_recovery_kmeans_condNumber {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ι → E} {cStar : ι → Fin 2}
    {θStar : Fin 2 → E} {D Δ : ℝ} (hx : ∀ i, dist (x i) (θStar (cStar i)) ≤ D)
    (hD : 0 ≤ D) (hΔ : 2 * D < Δ) (hsep : Δ ≤ dist (θStar 0) (θStar 1))
    (hcond : condNumber (fun r ↦ r ^ 2) (Δ - 2 * D) D < balanceCoeff cStar / 4)
    {cHat : ι → Fin 2} (hdiff : 0 < hammingDist cHat cStar) :
    partitionOptObj x (fun r ↦ r ^ 2) cStar < partitionOptObj x (fun r ↦ r ^ 2) cHat := by
  have hγ : 0 < Δ - 2 * D := sub_pos.mpr hΔ
  rw [condNumber_sq hγ.le hD, div_lt_div_iff₀ (sq_pos_of_pos hγ) (by norm_num : (0 : ℝ) < 4)]
    at hcond
  exact two_cluster_exact_recovery_kmeans hx hΔ hsep (by linarith) hdiff

private lemma two_cluster_exact_recovery_kmedian_1d_ordered {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → ℝ} {cStar : ι → Fin 2} {θStar : Fin 2 → ℝ} {D Δ : ℝ}
    (hx : ∀ i, dist (x i) (θStar (cStar i)) ≤ D) (hD : 0 ≤ D) (hΔ : 2 * D < Δ)
    (hsep : Δ ≤ dist (θStar 0) (θStar 1)) (hord : θStar 0 < θStar 1)
    (hcard : (clusterFiber cStar 0).card ≤ (clusterFiber cStar 1).card)
    (hthr : balanceCoeff cStar * (Δ - 2 * D) > D)
    {cHat : ι → Fin 2} (hdiff : 0 < hammingDist cHat cStar) :
    partitionOptObj x id cStar < partitionOptObj x id cHat := by
  classical
  obtain ⟨σ, hm_pos, hm_half⟩ := exists_aligned_two_cluster cStar cHat hdiff
  let c' := σ ∘ cHat
  rw [← partitionOptObj_perm x id cHat σ]
  change partitionOptObj x id cStar < partitionOptObj x id c'
  let C₁ := clusterFiber cStar 0; let C₂ := clusterFiber cStar 1
  let M₁ := C₁ ∩ clusterFiber c' 1; let M₂ := C₂ ∩ clusterFiber c' 0
  let A₁ := C₁ \ M₁; let A₂ := C₂ \ M₂
  obtain ⟨hChat0, hChat1⟩ := clusterFiber_two_decomp cStar c'
  set γ : ℝ := Δ - 2 * D
  have hγ : 0 < γ := sub_pos.mpr hΔ
  have hI₁ : ∀ i ∈ C₁, x i ∈ Set.Icc (θStar 0 - D) (θStar 0 + D) := fun i hi ↦ by
    have hd := abs_sub_le_iff.mp (by
      simpa [Real.dist_eq, (mem_clusterFiber_iff cStar 0 i).mp hi] using hx i)
    exact ⟨by linarith [hd.2], by linarith [hd.1]⟩
  have hI₂ : ∀ i ∈ C₂, x i ∈ Set.Icc (θStar 1 - D) (θStar 1 + D) := fun i hi ↦ by
    have hd := abs_sub_le_iff.mp (by
      simpa [Real.dist_eq, (mem_clusterFiber_iff cStar 1 i).mp hi] using hx i)
    exact ⟨by linarith [hd.2], by linarith [hd.1]⟩
  have hsep_ord : γ ≤ θStar 1 - θStar 0 - 2 * D := by
    have hd : dist (θStar 0) (θStar 1) = θStar 1 - θStar 0 := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hord.le)]
    linarith [hsep, hd]
  have hdisj1 : Disjoint A₁ M₂ :=
    (disjoint_clusterFiber cStar (by decide)).mono Finset.sdiff_subset Finset.inter_subset_left
  have hdisj2 : Disjoint M₁ A₂ :=
    (disjoint_clusterFiber cStar (by decide)).mono Finset.inter_subset_left Finset.sdiff_subset
  have hmerge1 := merge_penalty_1d_linear hdisj1 x hD hγ.le hsep_ord
    (fun i hi ↦ hI₁ i (Finset.sdiff_subset hi)) (fun i hi ↦ hI₂ i (Finset.inter_subset_left hi))
  have hmerge2 := merge_penalty_1d_linear hdisj2 x hD hγ.le hsep_ord
    (fun i hi ↦ hI₁ i (Finset.inter_subset_left hi)) (fun i hi ↦ hI₂ i (Finset.sdiff_subset hi))
  rw [← hChat0] at hmerge1; rw [Finset.union_comm M₁ A₂, ← hChat1] at hmerge2
  have hdel1 := medianObj_sub_sdiff_le (Finset.inter_subset_left : M₁ ⊆ C₁) x hD hI₁
  have hdel2 := medianObj_sub_sdiff_le (Finset.inter_subset_left : M₂ ⊆ C₂) x hD hI₂
  have hopt_star : partitionOptObj x id cStar = medianObj x C₁ + medianObj x C₂ := by
    rw [partitionOptObj_id_eq_sum_medianObj, Fin.sum_univ_two]
  have hopt_hat : partitionOptObj x id c' =
      medianObj x (clusterFiber c' 0) + medianObj x (clusterFiber c' 1) := by
    rw [partitionOptObj_id_eq_sum_medianObj, Fin.sum_univ_two]
  have hsum_card : C₁.card + C₂.card = Fintype.card ι := two_cluster_card_add cStar
  have hmin2 : min (M₁.card : ℝ) (A₂.card : ℝ) = (M₁.card : ℝ) := by
    have hC₁C₂ : C₁.card ≤ C₂.card := hcard
    have hhm : 2 * (M₁.card + M₂.card) ≤ C₁.card + C₂.card := by rw [hsum_card]; exact hm_half
    have hA₂_card : A₂.card = C₂.card - M₂.card :=
      Finset.card_sdiff_of_subset (Finset.inter_subset_left : M₂ ⊆ C₂)
    exact min_eq_left (Nat.cast_le.mpr (by omega))
  have hpre : γ * (min (A₁.card : ℝ) (M₂.card : ℝ) + (M₁.card : ℝ)) -
      2 * ((M₁.card : ℝ) + (M₂.card : ℝ)) * D ≤
      partitionOptObj x id c' - partitionOptObj x id cStar := by
    rw [hopt_star, hopt_hat]; rw [hmin2] at hmerge2
    linarith [hmerge1, hmerge2, hdel1, hdel2, medianObj_nonneg x M₁, medianObj_nonneg x M₂]
  have hgap_pos : 0 < γ * (min (A₁.card : ℝ) (M₂.card : ℝ) + (M₁.card : ℝ)) -
      2 * ((M₁.card : ℝ) + (M₂.card : ℝ)) * D := by
    rcases le_total M₂.card A₁.card with hle | hlt
    · rw [min_eq_right (Nat.cast_le.mpr hle)]
      have hcb_le : balanceCoeff cStar ≤ 1 / 2 := by
        simpa only [Fintype.card_fin, Nat.cast_ofNat] using balanceCoeff_le_inv_card cStar
      have hγ_gt : 2 * D < γ := by nlinarith [hthr]
      have hm_posR : (0 : ℝ) < (M₁.card : ℝ) + (M₂.card : ℝ) := by exact_mod_cast hm_pos
      nlinarith
    · rw [min_eq_left (Nat.cast_le.mpr hlt),
        Finset.card_sdiff_of_subset (Finset.inter_subset_left : M₁ ⊆ C₁)]
      have hsum_A : ((C₁.card - M₁.card : ℕ) : ℝ) + (M₁.card : ℝ) = (C₁.card : ℝ) := by
        rw [Nat.cast_sub (Finset.card_le_card (Finset.inter_subset_left : M₁ ⊆ C₁))]; ring
      rw [hsum_A]
      have hm_halfR : 2 * ((M₁.card : ℝ) + (M₂.card : ℝ)) ≤ (Fintype.card ι : ℝ) := by
        exact_mod_cast hm_half
      have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
      have hcb_eq : (Fintype.card ι : ℝ) * balanceCoeff cStar = (C₁.card : ℝ) := by
        rw [two_cluster_balanceCoeff_eq cStar hcard, mul_div_cancel₀ _ hn_pos.ne']
      nlinarith [mul_le_mul_of_nonneg_right hm_halfR hD, mul_lt_mul_of_pos_left hthr hn_pos]
  linarith

/-- **Theorem 4.1(ii) (`thm:two_cluster_thresholds`, `04-examples.tex:113-116`, `A.tex:405-526`)**:
multiplicative form of the exact-recovery threshold for 1D continuous $k$-median, handling both
$\theta^*_0 < \theta^*_1$ and $\theta^*_1 < \theta^*_0$. -/
theorem two_cluster_exact_recovery_kmedian_1d {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → ℝ} {cStar : ι → Fin 2} {θStar : Fin 2 → ℝ} {D Δ : ℝ}
    (hx : ∀ i, dist (x i) (θStar (cStar i)) ≤ D) (hD : 0 ≤ D) (hΔ : 2 * D < Δ)
    (hsep : Δ ≤ dist (θStar 0) (θStar 1))
    (hthr : balanceCoeff cStar * (Δ - 2 * D) > D) {cHat : ι → Fin 2}
    (hdiff : 0 < hammingDist cHat cStar) :
    partitionOptObj x id cStar < partitionOptObj x id cHat := by
  have h1d_symm : ∀ (y : ι → ℝ) (cs : ι → Fin 2) (θs : Fin 2 → ℝ),
      (∀ i, dist (y i) (θs (cs i)) ≤ D) → Δ ≤ dist (θs 0) (θs 1) →
      (clusterFiber cs 0).card ≤ (clusterFiber cs 1).card →
      balanceCoeff cs * (Δ - 2 * D) > D →
      ∀ (ch : ι → Fin 2), 0 < hammingDist ch cs →
      partitionOptObj y id cs < partitionOptObj y id ch := fun y cs θs hy hsy hcy hthry ch hdy ↦ by
    have hne : θs 0 ≠ θs 1 := fun h ↦ by rw [h, dist_self] at hsy; linarith
    rcases lt_or_gt_of_ne hne with hord | hrev
    · exact two_cluster_exact_recovery_kmedian_1d_ordered hy hD hΔ hsy hord hcy hthry hdy
    · have hpart_neg : ∀ c : ι → Fin 2, partitionOptObj (fun i ↦ -y i) id c =
          partitionOptObj y id c := fun c ↦ by
        rw [partitionOptObj_id_eq_sum_medianObj, partitionOptObj_id_eq_sum_medianObj]
        exact Finset.sum_congr rfl fun j _ ↦ medianObj_neg y _
      rw [← hpart_neg cs, ← hpart_neg ch]
      exact two_cluster_exact_recovery_kmedian_1d_ordered (x := fun i ↦ -y i)
        (θStar := fun j ↦ -θs j) (fun i ↦ by simpa only [dist_neg_neg] using hy i)
        hD hΔ (by simpa only [dist_neg_neg] using hsy) (by linarith) hcy hthry hdy
  by_cases hcard : (clusterFiber cStar 0).card ≤ (clusterFiber cStar 1).card
  · exact h1d_symm x cStar θStar hx hsep hcard hthr cHat hdiff
  · obtain ⟨⟨hf0, hf1⟩, hcb_eq, hdiff', hx', hsep', hpS, hpH⟩ :=
      two_cluster_swap_equiv x id cStar cHat θStar
    rw [← hpS, ← hpH]
    exact h1d_symm x _ _ (fun i ↦ by rw [hx']; exact hx i) (by rw [hsep']; exact hsep)
      (by rw [hf0, hf1]; omega) (by rwa [hcb_eq]) _ (hdiff' hdiff)

/-- **Theorem 4.1(ii)** in separation-ratio form: $\Delta / D > 2 + 1 / c_b$. -/
theorem two_cluster_exact_recovery_kmedian_ratio {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → ℝ} {cStar : ι → Fin 2} {θStar : Fin 2 → ℝ} {D Δ : ℝ}
    (hx : ∀ i, dist (x i) (θStar (cStar i)) ≤ D) (hD : 0 < D) (hΔ : 2 * D < Δ)
    (hsep : Δ ≤ dist (θStar 0) (θStar 1)) (hcb : 0 < balanceCoeff cStar)
    (hratio : Δ / D > 2 + 1 / balanceCoeff cStar) {cHat : ι → Fin 2}
    (hdiff : 0 < hammingDist cHat cStar) :
    partitionOptObj x id cStar < partitionOptObj x id cHat :=
  two_cluster_exact_recovery_kmedian_1d hx hD.le hΔ hsep
    ((kmedian_threshold_iff_mul hD hcb hΔ).mp hratio) hdiff

/-- **Theorem 4.1(ii)** in condition-number form: $\kappa_{\mathrm{med}}(\Delta - 2 D, D) < c_b$.
-/
theorem two_cluster_exact_recovery_kmedian_condNumber {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → ℝ} {cStar : ι → Fin 2} {θStar : Fin 2 → ℝ} {D Δ : ℝ}
    (hx : ∀ i, dist (x i) (θStar (cStar i)) ≤ D) (hD : 0 ≤ D) (hΔ : 2 * D < Δ)
    (hsep : Δ ≤ dist (θStar 0) (θStar 1))
    (hcond : condNumber id (Δ - 2 * D) D < balanceCoeff cStar) {cHat : ι → Fin 2}
    (hdiff : 0 < hammingDist cHat cStar) :
    partitionOptObj x id cStar < partitionOptObj x id cHat := by
  have hγ : 0 < Δ - 2 * D := sub_pos.mpr hΔ
  change condNumber (fun r : ℝ ↦ r) (Δ - 2 * D) D < balanceCoeff cStar at hcond
  rw [condNumber_id hγ.le hD, div_lt_iff₀ hγ] at hcond
  exact two_cluster_exact_recovery_kmedian_1d hx hD hΔ hsep (by linarith) hdiff

/-- **Theorem 4.1(ii) collinear corollary (`04-examples.tex:113-116`, `A.tex:19, 405-424`)**:
in any real inner product space, if every point lies on the line spanned by $\theta^*_0$ and
$\theta^*_1$, orthogonal projection onto that line preserves the continuous $k$-median optimal
partition objective, yielding exact recovery under $c_b (\Delta - 2 D) > D$. -/
theorem two_cluster_exact_recovery_kmedian_collinear {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ι → E} {cStar : ι → Fin 2}
    {θStar : Fin 2 → E} {D Δ : ℝ} (hx : ∀ i, dist (x i) (θStar (cStar i)) ≤ D)
    (hcol : ∀ i, ∃ t : ℝ, x i = θStar 0 + t • (θStar 1 - θStar 0))
    (hD : 0 ≤ D) (hΔ : 2 * D < Δ) (hsep : Δ ≤ dist (θStar 0) (θStar 1))
    (hthr : balanceCoeff cStar * (Δ - 2 * D) > D)
    {cHat : ι → Fin 2} (hdiff : 0 < hammingDist cHat cStar) :
    partitionOptObj x id cStar < partitionOptObj x id cHat := by
  let v : E := θStar 1 - θStar 0
  have hv_pos : 0 < ‖v‖ := by
    have hnorm : Δ ≤ ‖v‖ := by simpa only [v, dist_eq_norm, norm_sub_rev] using hsep
    linarith
  let e : E := ‖v‖⁻¹ • v
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have he_inner : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  have hv_eq : v = ‖v‖ • e := by
    dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
  let u : ι → ℝ := fun i ↦ ⟪x i - θStar 0, e⟫
  have hx_eq : ∀ i, x i = θStar 0 + u i • e := fun i ↦ by
    obtain ⟨t, ht⟩ := hcol i
    have hx_sub : x i - θStar 0 = (t * ‖v‖) • e := by
      rw [ht, add_sub_cancel_left]
      calc
        t • (θStar 1 - θStar 0) = t • v := rfl
        _ = t • (‖v‖ • e) := congrArg (t • ·) hv_eq
        _ = (t * ‖v‖) • e := smul_smul t ‖v‖ e
    have hu_eq : u i = t * ‖v‖ := by
      dsimp only [u]; rw [hx_sub, real_inner_smul_left, he_inner, mul_one]
    rw [hu_eq, ← hx_sub]; abel
  have hdist_proj : ∀ (i : ι) (w : E), dist (u i) ⟪w - θStar 0, e⟫ ≤ dist (x i) w := fun i w ↦ by
    let sw : ℝ := ⟪w - θStar 0, e⟫; let p : E := θStar 0 + sw • e
    have horth : ⟪(u i - sw) • e, p - w⟫ = 0 := by
      rw [real_inner_smul_left, show p - w = sw • e - (w - θStar 0) by dsimp only [p]; abel,
        inner_sub_right, real_inner_smul_right, he_inner, mul_one,
        real_inner_comm (w - θStar 0) e, sub_self, mul_zero]
    have hpyth : ‖x i - w‖ ^ 2 = (u i - sw) ^ 2 + ‖p - w‖ ^ 2 := by
      have hsub : x i - w = (u i - sw) • e + (p - w) := by
        rw [hx_eq i]; dsimp only [p]; rw [sub_smul]; abel
      rw [hsub, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, he_norm, mul_one,
        Real.norm_eq_abs, sq_abs]
    rw [Real.dist_eq, dist_eq_norm]
    exact le_of_sq_le_sq (by rw [sq_abs, hpyth]; linarith [sq_nonneg ‖p - w‖]) (norm_nonneg _)
  have hdist_line : ∀ (i : ι) (s : ℝ), dist (x i) (θStar 0 + s • e) = dist (u i) s := fun i s ↦ by
    rw [hx_eq i, dist_eq_norm, show (θStar 0 + u i • e) - (θStar 0 + s • e) = (u i - s) • e by
      rw [sub_smul]; abel, norm_smul, he_norm, mul_one, Real.norm_eq_abs, Real.dist_eq]
  have hpart_eq : ∀ c : ι → Fin 2, partitionOptObj x id c = partitionOptObj u id c := fun c ↦ by
    refine le_antisymm ?_ ?_
    · refine le_partitionOptObj u id c fun s ↦ ?_
      have hobj : clusteringObj u id c s = clusteringObj x id c (fun j ↦ θStar 0 + s j • e) := by
        simp only [clusteringObj_eq_sum, id_eq]
        exact Finset.sum_congr rfl fun i _ ↦ (hdist_line i (s (c i))).symm
      rw [hobj]; exact partitionOptObj_le x isAdmissibleLoss_id c _
    · refine le_partitionOptObj x id c fun θ ↦ ?_
      have hle : clusteringObj u id c (fun j ↦ ⟪θ j - θStar 0, e⟫) ≤ clusteringObj x id c θ := by
        simp only [clusteringObj_eq_sum, id_eq]
        exact Finset.sum_le_sum fun i _ ↦ hdist_proj i (θ (c i))
      exact (partitionOptObj_le u isAdmissibleLoss_id c _).trans hle
  let θ1d : Fin 2 → ℝ := ![0, ‖v‖]
  have hx1d : ∀ i, dist (u i) (θ1d (cStar i)) ≤ D := fun i ↦ by
    have hci : θStar (cStar i) = θStar 0 + θ1d (cStar i) • e := by
      rcases fin_two_cases (cStar i) with h | h <;> simp [h, θ1d, ← hv_eq, v]
    rw [← hdist_line i (θ1d (cStar i)), ← hci]; exact hx i
  have hsep1d : Δ ≤ dist (θ1d 0) (θ1d 1) := by
    have hline : dist (θ1d 0) (θ1d 1) = ‖v‖ := by
      simp [θ1d, Real.dist_eq, abs_of_nonneg hv_pos.le]
    linarith [(by simpa only [v, dist_eq_norm, norm_sub_rev] using hsep : Δ ≤ ‖v‖)]
  rw [hpart_eq cStar, hpart_eq cHat]
  exact two_cluster_exact_recovery_kmedian_1d hx1d hD hΔ hsep1d hthr hdiff

end Theorem41

/-! ### Section 5: Non-Degenerate Intended-Domain Witness -/

section NonVacuity

private lemma dist_euclidean2 (a b c d : ℝ) :
    dist (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![c, d]) = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]

/-- Non-degenerate intended-domain witness in $\mathbb{R}^2$ and $\mathbb{R}$ ($n = 4$, $k = 2$,
$D = 1 > 0$, $\Delta = 7$, $c_b = 1/4 < 1/2$): a non-collinear $k$-means instance in $\mathbb{R}^2$
and a 1D $k$-median instance in $\mathbb{R}$ satisfying all hypotheses of Theorem 4.1. -/
theorem exists_nondegenerate_two_cluster_thresholds :
    ∃ (x2d : Fin 4 → EuclideanSpace ℝ (Fin 2)) (x1d : Fin 4 → ℝ) (cStar : Fin 4 → Fin 2)
      (θStar2d : Fin 2 → EuclideanSpace ℝ (Fin 2)) (θStar1d : Fin 2 → ℝ) (D Δ : ℝ),
      0 < D ∧ 2 * D < Δ ∧ 0 < balanceCoeff cStar ∧ balanceCoeff cStar < 1 / 2 ∧
      (∀ t : ℝ, x2d 2 - x2d 0 ≠ t • (x2d 1 - x2d 0)) ∧
      (∀ i, dist (x2d i) (θStar2d (cStar i)) ≤ D) ∧
      Δ ≤ dist (θStar2d 0) (θStar2d 1) ∧
      condNumber (fun r ↦ r ^ 2) (Δ - 2 * D) D < balanceCoeff cStar / 4 ∧
      (∀ cHat : Fin 4 → Fin 2, 0 < hammingDist cHat cStar →
        partitionOptObj x2d (fun r ↦ r ^ 2) cStar <
          partitionOptObj x2d (fun r ↦ r ^ 2) cHat) ∧
      (∀ i, dist (x1d i) (θStar1d (cStar i)) ≤ D) ∧
      Δ ≤ dist (θStar1d 0) (θStar1d 1) ∧
      condNumber id (Δ - 2 * D) D < balanceCoeff cStar ∧
      (∀ cHat : Fin 4 → Fin 2, 0 < hammingDist cHat cStar →
        partitionOptObj x1d id cStar < partitionOptObj x1d id cHat) := by
  let x2d : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![7, 1],
      WithLp.toLp 2 ![6, 0], WithLp.toLp 2 ![7, -1]]
  let x1d : Fin 4 → ℝ := ![1, 6, 7, 8]; let cStar : Fin 4 → Fin 2 := ![0, 1, 1, 1]
  let θStar2d : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![7, 0]]
  let θStar1d : Fin 2 → ℝ := ![0, 7]
  have hf0 : (clusterFiber cStar 0).card = 1 := by
    rw [show clusterFiber cStar 0 = {0} from by
      ext i; fin_cases i <;> simp [cStar, mem_clusterFiber_iff]]
    exact Finset.card_singleton 0
  have hf1 : (clusterFiber cStar 1).card = 3 := by
    rw [show clusterFiber cStar 1 = {1, 2, 3} from by
      ext i; fin_cases i <;> simp [cStar, mem_clusterFiber_iff]]; decide
  have hcb : balanceCoeff cStar = 1 / 4 := by
    rw [two_cluster_balanceCoeff_eq cStar (by rw [hf0, hf1]; decide), hf0]; norm_num
  have hnoncol : ∀ t : ℝ, x2d 2 - x2d 0 ≠ t • (x2d 1 - x2d 0) := fun t ht ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ht
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ht
    simp only [x2d, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1; linarith
  have hx2d : ∀ i, dist (x2d i) (θStar2d (cStar i)) ≤ 1 := fun i ↦ by
    fin_cases i <;> simp [x2d, θStar2d, cStar, dist_euclidean2]; norm_num
  have hsep2d : (7 : ℝ) ≤ dist (θStar2d 0) (θStar2d 1) := by simp [θStar2d, dist_euclidean2]
  have hcond_km : condNumber (fun r ↦ r ^ 2) (7 - 2 * 1) 1 < balanceCoeff cStar / 4 := by
    rw [condNumber_sq (by norm_num) (by norm_num), hcb]; norm_num
  have hx1d : ∀ i, dist (x1d i) (θStar1d (cStar i)) ≤ 1 := fun i ↦ by
    fin_cases i <;> simp [x1d, θStar1d, cStar, Real.dist_eq] <;> norm_num
  have hsep1d : (7 : ℝ) ≤ dist (θStar1d 0) (θStar1d 1) := by simp [θStar1d, Real.dist_eq]
  have hcond_med : condNumber id (7 - 2 * 1) 1 < balanceCoeff cStar := by
    change condNumber (fun r : ℝ ↦ r) (7 - 2 * 1) 1 < balanceCoeff cStar
    rw [condNumber_id (by norm_num) (by norm_num), hcb]; norm_num
  refine ⟨x2d, x1d, cStar, θStar2d, θStar1d, 1, 7,
    by norm_num, by norm_num, by rw [hcb]; norm_num, by rw [hcb]; norm_num,
    hnoncol, hx2d, hsep2d, hcond_km, ?_, hx1d, hsep1d, hcond_med, ?_⟩
  · exact fun _ hdiff ↦ two_cluster_exact_recovery_kmeans_condNumber hx2d (by norm_num)
      (by norm_num) hsep2d hcond_km hdiff
  · exact fun _ hdiff ↦ two_cluster_exact_recovery_kmedian_condNumber hx1d (by norm_num)
      (by norm_num) hsep1d hcond_med hdiff

end NonVacuity

end Papers.arxiv_2604_07744
