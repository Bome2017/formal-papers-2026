module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Samberg, YoonHaeng Hur, Yuehaw
   Khoo, Nir Sharon, "Cluster-Aware Matching via Laplacian Optimal Transport", arXiv:2607.16178
   (v1), https://arxiv.org/abs/2607.16178. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Dependence.Correlation
public import PaperLib.Statistics.SampleCovariance.Basic
public import Papers.arxiv_2607_16178.ApplicationsAndRSC

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Hierarchical RSC Alignment and Financial Risk Applications

Formalizes Sections 5.1, 5.2, and Appendix B of Samberg, Hur, Khoo, and Sharon, *"Cluster-Aware
Matching via Laplacian Optimal Transport"*, `arXiv:2607.16178v1`, under standard Lean axioms:

- **Orthogonal Procrustes and hierarchical RSC alignment (Section 5.1, `main.tex` L611–631)**:
  bridges `orthogonalProcrustesObjective`, `orthogonalProcrustesValue`,
  `isLeast_orthogonalProcrustes_orthogonalGroup`, and `exists_isMinOn_orthogonalProcrustes` to
  `PaperLib/Analysis/Matrix/OrthogonalProcrustes.lean`; reuses `Finset.centroid ℝ`
  (`clusterCentroid`, `clusterCentroid_map`) and `clusterWeightMarginal`; and constructs the full
  4-stage hierarchical alignment pipeline `rscHierarchicalAlignment` (RSC $\to$ cluster centroids
  and degree weights $\to$ centroid OT matching $\to$ parallel within-cluster OT matching $\to$
  orthogonal Procrustes estimation) with soundness theorem `rscHierarchicalAlignment_spec`.
- **Financial time-series return, covariance, correlation, and market beta (Section 5.2,
  `main.tex` L683–702)**: defines `normalizedPrice` ($P(0) = 1$) and `dailyReturns`
  ($R(0) = 0$, $R(t) = (P(t) - P(t-1))/P(t-1)$) with scaling invariance, bridges
  `ProbabilityTheory.sampleMean` to `TauCeti.finiteMean`, defines Bessel-corrected `sampleCov` and
  `sampleVar` via `ProbabilityTheory.besselSampleCov`, bridges `sampleCorr` to
  `ProbabilityTheory.pearsonCorr` on `MeasureTheory.uniformProbMeasure id`, proves
  `abs_sampleCorr_le_one`, `sampleCorr_self`, `corrDistance_self`, `corrDistance_le_two`, and
  defines `stockBeta`.
- **Similarity-profile beta Wasserstein-1 upper bound (Appendix B, `main.tex` L881–899)**:
  formalizes `stockSimProfile`, `sampleMean_stockSimProfile_eq_stockBeta`,
  `stockBeta_diff_le_empiricalW1`, `stockBeta_diff_le_wassersteinEDist`, and concrete joint
  non-vacuity witnesses (`orthogonalProcrustes_rotation_witness`, `stockBeta_alignment_witness`).

## Source correspondence

- Section `\ref{sec:applications}`, Section 5.1 (`main.tex` L611–631): hierarchical RSC point
  cloud alignment and orthogonal Procrustes.
- Section `\ref{subsec:stockmarket}` (`main.tex` L679–722): normalized prices, daily returns,
  Bessel sample covariance, Pearson correlation distance, and systematic risk beta.
- Appendix `\ref{appendix:stock market}` (`main.tex` L879–899): similarity profiles
  $\bar{\rho}_{ij}$ and $|\beta_i - \beta'_j| \le W_1(\mu_i, \nu_j)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_16178

open Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace ProbabilityTheory ENNReal

/-! ### 1. Orthogonal Procrustes via Canonical Nuclear-Norm Attainment (Section 5.1) -/

/-- Orthogonal Procrustes objective $\|L - M Q\|_{\mathrm{F}}^2$ over $Q \in O(d)$. -/
noncomputable def orthogonalProcrustesObjective {ι d : Type*} [Fintype ι] [Fintype d]
    (L M : Matrix ι d ℝ) (Q : Matrix d d ℝ) : ℝ :=
  ‖L - M * Q‖ ^ 2

theorem orthogonalProcrustesObjective_def {ι d : Type*} [Fintype ι] [Fintype d]
    (L M : Matrix ι d ℝ) (Q : Matrix d d ℝ) :
    orthogonalProcrustesObjective L M Q = ‖L - M * Q‖ ^ 2 := by rfl

/-- Closed-form minimum Orthogonal Procrustes value
$\|L\|_{\mathrm{F}}^2 + \|M\|_{\mathrm{F}}^2 - 2 \|L^\top M\|_*$ from
`PaperLib/Analysis/Matrix/OrthogonalProcrustes.lean`. -/
noncomputable def orthogonalProcrustesValue {ι d : Type*} [Fintype ι] [Fintype d]
    [DecidableEq d] (L M : Matrix ι d ℝ) : ℝ :=
  ‖L‖ ^ 2 + ‖M‖ ^ 2 - 2 * Matrix.nuclearNorm (Lᵀ * M)

theorem orthogonalProcrustesValue_def {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    (L M : Matrix ι d ℝ) :
    orthogonalProcrustesValue L M = ‖L‖ ^ 2 + ‖M‖ ^ 2 - 2 * Matrix.nuclearNorm (Lᵀ * M) := by
  rfl

/-- Exact bridge equating the minimum of `orthogonalProcrustesObjective L M` over
`Matrix.orthogonalGroup d ℝ` to `orthogonalProcrustesValue L M` via
`Matrix.isLeast_frobenius_sub_sq_orthogonal`. -/
theorem isLeast_orthogonalProcrustes_orthogonalGroup {ι d : Type*} [Fintype ι] [Fintype d]
    [DecidableEq d] (L M : Matrix ι d ℝ) :
    IsLeast
      (orthogonalProcrustesObjective L M '' (Matrix.orthogonalGroup d ℝ : Set (Matrix d d ℝ)))
      (orthogonalProcrustesValue L M) := by
  have hset :
      (Matrix.orthogonalGroup d ℝ : Set (Matrix d d ℝ)) = {Q : Matrix d d ℝ | Qᵀ * Q = 1} :=
    Set.ext fun _ ↦ Matrix.mem_orthogonalGroup_iff' d ℝ
  rw [hset]
  exact Matrix.isLeast_frobenius_sub_sq_orthogonal L M

/-- Existence of an orthogonal matrix `Q ∈ Matrix.orthogonalGroup d ℝ` attaining
`orthogonalProcrustesValue L M`. -/
theorem exists_isMinOn_orthogonalProcrustes {ι d : Type*} [Fintype ι] [Fintype d]
    [DecidableEq d] (L M : Matrix ι d ℝ) :
    ∃ Q ∈ (Matrix.orthogonalGroup d ℝ : Set (Matrix d d ℝ)),
      IsMinOn (orthogonalProcrustesObjective L M)
          (Matrix.orthogonalGroup d ℝ : Set (Matrix d d ℝ)) Q ∧
        orthogonalProcrustesObjective L M Q = orthogonalProcrustesValue L M := by
  have hleast := isLeast_orthogonalProcrustes_orthogonalGroup L M
  rcases hleast.1 with ⟨Q, hQ, hval⟩
  exact ⟨Q, hQ, isMinOn_iff.mpr fun R hR ↦ hval.symm ▸ hleast.2 ⟨R, hR, rfl⟩, hval⟩

/-- Canonical orthogonal Procrustes minimizer `Q* ∈ Matrix.orthogonalGroup d ℝ` minimizing
`‖L - M * Q‖_F^2`. -/
noncomputable def optimalProcrustesRotation {ι d : Type*} [Fintype ι] [Fintype d]
    [DecidableEq d] (L M : Matrix ι d ℝ) : Matrix d d ℝ :=
  Classical.choose (exists_isMinOn_orthogonalProcrustes L M)

theorem optimalProcrustesRotation_mem {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    (L M : Matrix ι d ℝ) :
    optimalProcrustesRotation L M ∈ Matrix.orthogonalGroup d ℝ :=
  (Classical.choose_spec (exists_isMinOn_orthogonalProcrustes L M)).1

theorem isMinOn_optimalProcrustesRotation {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    (L M : Matrix ι d ℝ) :
    IsMinOn (orthogonalProcrustesObjective L M)
      (Matrix.orthogonalGroup d ℝ : Set (Matrix d d ℝ)) (optimalProcrustesRotation L M) :=
  (Classical.choose_spec (exists_isMinOn_orthogonalProcrustes L M)).2.1

theorem orthogonalProcrustesObjective_optimalProcrustesRotation {ι d : Type*} [Fintype ι]
    [Fintype d] [DecidableEq d] (L M : Matrix ι d ℝ) :
    orthogonalProcrustesObjective L M (optimalProcrustesRotation L M) =
      orthogonalProcrustesValue L M :=
  (Classical.choose_spec (exists_isMinOn_orthogonalProcrustes L M)).2.2

/-- Exact orthogonal alignment recovery: if `L = M * Q₀` for `Q₀ ∈ Matrix.orthogonalGroup d ℝ`,
then `optimalProcrustesRotation L M` achieves zero Procrustes error. -/
theorem orthogonalProcrustesObjective_optimal_eq_zero_of_eq_mul {ι d : Type*} [Fintype ι]
    [Fintype d] [DecidableEq d] {L M : Matrix ι d ℝ} {Q₀ : Matrix d d ℝ}
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup d ℝ) (hLM : L = M * Q₀) :
    orthogonalProcrustesObjective L M (optimalProcrustesRotation L M) = 0 := by
  refine le_antisymm ?_ (sq_nonneg _)
  have hle := isMinOn_iff.mp (isMinOn_optimalProcrustesRotation L M) Q₀ hQ₀
  simpa [orthogonalProcrustesObjective_def, hLM] using hle

/-! ### 2. Cluster Centroids, Degree-Weight Marginals, and Hierarchical Alignment (Section 5.1) -/

/-- Empirical cluster centroid on a `Finset ι`, reusing canonical `Finset.centroid ℝ` from
`Mathlib`/`PaperLib/Statistics/Clustering/KMeans.lean`. -/
noncomputable def clusterCentroid {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Finset ι) (x : ι → E) : E :=
  S.centroid ℝ x

@[simp]
theorem clusterCentroid_def {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Finset ι) (x : ι → E) :
    clusterCentroid S x = S.centroid ℝ x := by rfl

/-- On any nonempty cluster `S`, `clusterCentroid S x` equals `(|S| : ℝ)⁻¹ • ∑ i ∈ S, x i`. -/
theorem clusterCentroid_eq_inv_card_smul_sum {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Finset ι} (hS : S.Nonempty) (x : ι → E) :
    clusterCentroid S x = (S.card : ℝ)⁻¹ • ∑ i ∈ S, x i := by
  simpa only [clusterCentroid_def, vsub_eq_sub, sub_zero] using
    S.centroid_vsub_eq_smul_sum_vsub ℝ hS (0 : E)

/-- Image invariance of `clusterCentroid` via `Finset.centroid_map`. -/
theorem clusterCentroid_map {ι ι' E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Finset ι') (e : ι' ↪ ι) (x : ι → E) :
    clusterCentroid (S.map e) x = clusterCentroid S (x ∘ e) :=
  S.centroid_map ℝ e x

/-- Sum of vertex degrees $\sum_{i \in A_\alpha} \mathrm{deg}(i)$ inside cluster `A α`. -/
def clusterWeightSum {ι γ : Type*} [Fintype ι] (K : Matrix ι ι ℝ) (A : γ → Finset ι)
    (α : γ) : ℝ :=
  ∑ i ∈ A α, K.outWeight i

theorem clusterWeightSum_def {ι γ : Type*} [Fintype ι] (K : Matrix ι ι ℝ) (A : γ → Finset ι)
    (α : γ) :
    clusterWeightSum K A α = ∑ i ∈ A α, K.outWeight i := by rfl

/-- Normalized cluster-degree marginal proportional to `clusterWeightSum K A α`
(`main.tex` L614). -/
noncomputable def clusterWeightMarginal {ι γ : Type*} [Fintype ι] (K : Matrix ι ι ℝ)
    (A : γ → Finset ι) : γ → ℝ :=
  fun α ↦ clusterWeightSum K A α / ∑ i, K.outWeight i

theorem clusterWeightMarginal_def {ι γ : Type*} [Fintype ι] (K : Matrix ι ι ℝ)
    (A : γ → Finset ι) (α : γ) :
    clusterWeightMarginal K A α = clusterWeightSum K A α / ∑ i, K.outWeight i := by rfl

/-- For any `ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ A` on a similarity
matrix with nonnegative entries and positive total degree, `clusterWeightMarginal K A` lies in
`probSimplex γ`. -/
theorem clusterWeightMarginal_mem_probSimplex_of_isClusterPartition {ι γ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype γ] {K : Matrix ι ι ℝ} (hKnn : K.IsNonnegWeightMatrix)
    (hpos : 0 < ∑ i, K.outWeight i) {A : γ → Finset ι}
    (hA : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ A) :
    clusterWeightMarginal K A ∈ probSimplex γ := by
  rw [mem_probSimplex_iff]
  refine ⟨fun α ↦ div_nonneg (Finset.sum_nonneg fun i _ ↦ Matrix.outWeight_nonneg hKnn i)
      hpos.le, ?_⟩
  simp_rw [clusterWeightMarginal_def, clusterWeightSum_def]
  rw [← Finset.sum_div, ← hA.sum_biUnion (fun i ↦ K.outWeight i), div_self hpos.ne']

/-- When `A` is an `IsIndexPartition`, `clusterWeightMarginal K A` lies in `probSimplex (Fin r)`. -/
theorem clusterWeightMarginal_mem_probSimplex {ι : Type*} [Fintype ι] {r : ℕ}
    {K : Matrix ι ι ℝ} (hKnn : K.IsNonnegWeightMatrix) (hpos : 0 < ∑ i, K.outWeight i)
    {A : Fin r → Finset ι} (hA : IsIndexPartition A) :
    clusterWeightMarginal K A ∈ probSimplex (Fin r) := by
  rw [mem_probSimplex_iff]
  refine ⟨fun α ↦ div_nonneg (Finset.sum_nonneg fun i _ ↦ Matrix.outWeight_nonneg hKnn i)
      hpos.le, ?_⟩
  simp_rw [clusterWeightMarginal_def, clusterWeightSum_def]
  rw [← Finset.sum_div, hA.sum_blocks (fun i ↦ K.outWeight i), div_self hpos.ne']

/-- Pairwise metric distance matrix $(D)_{ij} = \mathrm{dist}(x_i, x_j)$ of a point family
`x : ι → E`. -/
noncomputable def pointCloudDistMatrix {ι E : Type*} [PseudoMetricSpace E] (x : ι → E) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ dist (x i) (x j)

@[simp]
theorem pointCloudDistMatrix_apply {ι E : Type*} [PseudoMetricSpace E] (x : ι → E) (i j : ι) :
    pointCloudDistMatrix x i j = dist (x i) (x j) := by rfl

/-- Stage 2–3 centroid profile cost matrix between RSC clusters `partX` of `X` and `partY` of `Y`
with cluster-degree marginals (`main.tex` L614). -/
noncomputable def rscCentroidCostMatrix {n m k : ℕ} {d : Type*} [Fintype d]
    (X : Matrix (Fin n) d ℝ) (Y : Matrix (Fin m) d ℝ)
    (K_X : Matrix (Fin n) (Fin n) ℝ) (K_Y : Matrix (Fin m) (Fin m) ℝ)
    (partX : Fin k → Finset (Fin n)) (partY : Fin k → Finset (Fin m)) :
    Matrix (Fin k) (Fin k) ℝ :=
  let centX : Fin k → EuclideanSpace ℝ d := fun α ↦ (partX α).centroid ℝ (rowPoints X)
  let centY : Fin k → EuclideanSpace ℝ d := fun β ↦ (partY β).centroid ℝ (rowPoints Y)
  profileCostMatrix (pointCloudDistMatrix centX) (pointCloudDistMatrix centY)
    (clusterWeightMarginal K_X partX) (clusterWeightMarginal K_Y partY)

/-- Optimal centroid-level discrete OT coupling between cluster-degree marginals `wX` and `wY`
and cost `rscCentroidCostMatrix` (`\eqref{eq:discrete_ot}`). -/
noncomputable def rscCentroidCoupling {n m k : ℕ} {d : Type*} [Fintype d]
    (X : Matrix (Fin n) d ℝ) (Y : Matrix (Fin m) d ℝ)
    (K_X : Matrix (Fin n) (Fin n) ℝ) (K_Y : Matrix (Fin m) (Fin m) ℝ)
    (partX : Fin k → Finset (Fin n)) (partY : Fin k → Finset (Fin m)) :
    Matrix (Fin k) (Fin k) ℝ := by
  classical
  let wX := clusterWeightMarginal K_X partX
  let wY := clusterWeightMarginal K_Y partY
  let Ccent := rscCentroidCostMatrix X Y K_X K_Y partX partY
  exact if hne : (Matrix.transportPolytope wX wY).Nonempty then
    Classical.choose (exists_isMinOn_discreteOTObjective hne Ccent)
  else 0

theorem rscCentroidCoupling_mem_and_isMinOn {n m k : ℕ} {d : Type*} [Fintype d]
    (X : Matrix (Fin n) d ℝ) (Y : Matrix (Fin m) d ℝ)
    {K_X : Matrix (Fin n) (Fin n) ℝ} {K_Y : Matrix (Fin m) (Fin m) ℝ}
    (hKXnn : K_X.IsNonnegWeightMatrix) (hKYnn : K_Y.IsNonnegWeightMatrix)
    (hKXpos : 0 < ∑ i, K_X.outWeight i) (hKYpos : 0 < ∑ j, K_Y.outWeight j)
    {partX : Fin k → Finset (Fin n)} {partY : Fin k → Finset (Fin m)}
    (hpartX : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ partX)
    (hpartY : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ partY) :
    let wX := clusterWeightMarginal K_X partX
    let wY := clusterWeightMarginal K_Y partY
    let Pcent := rscCentroidCoupling X Y K_X K_Y partX partY
    Pcent ∈ Matrix.transportPolytope wX wY ∧
      IsMinOn (discreteOTObjective (rscCentroidCostMatrix X Y K_X K_Y partX partY))
        (Matrix.transportPolytope wX wY) Pcent := by
  have hwX := clusterWeightMarginal_mem_probSimplex_of_isClusterPartition hKXnn hKXpos hpartX
  have hwY := clusterWeightMarginal_mem_probSimplex_of_isClusterPartition hKYnn hKYpos hpartY
  have hne : (Matrix.transportPolytope (clusterWeightMarginal K_X partX)
      (clusterWeightMarginal K_Y partY)).Nonempty :=
    transportPolytope_nonempty hwX hwY
  have hspec := Classical.choose_spec
    (exists_isMinOn_discreteOTObjective hne (rscCentroidCostMatrix X Y K_X K_Y partX partY))
  dsimp only
  unfold rscCentroidCoupling
  dsimp only
  simp only [hne]
  exact ⟨hspec.1, hspec.2.1⟩

/-- Permutation matching clusters `α : Fin k` in `X` to `σ α : Fin k` in `Y` by maximizing
coupled centroid mass `∑ α, Pcent α (σ α)` over `Equiv.Perm (Fin k)`. -/
noncomputable def bestClusterPermutation {k : ℕ} (Pcent : Matrix (Fin k) (Fin k) ℝ) :
    Equiv.Perm (Fin k) :=
  Classical.choose
    (Finset.univ.exists_max_image (fun σ : Equiv.Perm (Fin k) ↦ ∑ α : Fin k, Pcent α (σ α))
      ⟨1, Finset.mem_univ _⟩)

theorem bestClusterPermutation_isMax {k : ℕ} (Pcent : Matrix (Fin k) (Fin k) ℝ)
    (σ : Equiv.Perm (Fin k)) :
    ∑ α : Fin k, Pcent α (σ α) ≤
      ∑ α : Fin k, Pcent α (bestClusterPermutation Pcent α) :=
  (Classical.choose_spec (Finset.univ.exists_max_image
    (fun σ' : Equiv.Perm (Fin k) ↦ ∑ α : Fin k, Pcent α (σ' α))
    ⟨1, Finset.mem_univ _⟩)).2 σ (Finset.mem_univ σ)

/-- Distance-profile cost matrix on restricted intra-cluster subsets `sX ⊆ Fin n` and
`sY ⊆ Fin m` (`main.tex` L614). -/
noncomputable def withinClusterCostMatrix {n m : ℕ} {d : Type*} [Fintype d]
    (X : Matrix (Fin n) d ℝ) (Y : Matrix (Fin m) d ℝ)
    (sX : Finset (Fin n)) (sY : Finset (Fin m)) : Matrix ↥sX ↥sY ℝ :=
  profileCostMatrix
    (pointCloudDistMatrix (fun i : ↥sX ↦ rowPoints X i.1))
    (pointCloudDistMatrix (fun j : ↥sY ↦ rowPoints Y j.1))
    (fun _ ↦ (sX.card : ℝ)⁻¹) (fun _ ↦ (sY.card : ℝ)⁻¹)

private lemma uniformSubset_mem_probSimplex {ι : Type*} {s : Finset ι} (hs : s.Nonempty) :
    (fun _ : ↥s ↦ (s.card : ℝ)⁻¹) ∈ probSimplex ↥s := by
  rw [mem_probSimplex_iff]
  have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  refine ⟨fun _ ↦ by positivity, ?_⟩
  simp [Finset.sum_const, nsmul_eq_mul, hc]

/-- Optimal within-cluster OT coupling for a matched cluster pair `(sX, sY)`, returning `0` when
either cluster is empty. -/
noncomputable def withinClusterOTCoupling {n m : ℕ} {d : Type*} [Fintype d]
    (X : Matrix (Fin n) d ℝ) (Y : Matrix (Fin m) d ℝ)
    (sX : Finset (Fin n)) (sY : Finset (Fin m)) : Matrix ↥sX ↥sY ℝ := by
  classical
  let uX : ↥sX → ℝ := fun _ ↦ (sX.card : ℝ)⁻¹
  let uY : ↥sY → ℝ := fun _ ↦ (sY.card : ℝ)⁻¹
  exact if hne : (Matrix.transportPolytope uX uY).Nonempty then
    Classical.choose
      (exists_isMinOn_discreteOTObjective hne (withinClusterCostMatrix X Y sX sY))
  else 0

theorem withinClusterOTCoupling_mem_and_isMinOn {n m : ℕ} {d : Type*} [Fintype d]
    (X : Matrix (Fin n) d ℝ) (Y : Matrix (Fin m) d ℝ)
    {sX : Finset (Fin n)} {sY : Finset (Fin m)} (hsX : sX.Nonempty) (hsY : sY.Nonempty) :
    let uX : ↥sX → ℝ := fun _ ↦ (sX.card : ℝ)⁻¹
    let uY : ↥sY → ℝ := fun _ ↦ (sY.card : ℝ)⁻¹
    let Psub := withinClusterOTCoupling X Y sX sY
    Psub ∈ Matrix.transportPolytope uX uY ∧
      IsMinOn (discreteOTObjective (withinClusterCostMatrix X Y sX sY))
        (Matrix.transportPolytope uX uY) Psub := by
  have hne : (Matrix.transportPolytope (fun _ : ↥sX ↦ (sX.card : ℝ)⁻¹)
      (fun _ : ↥sY ↦ (sY.card : ℝ)⁻¹)).Nonempty :=
    transportPolytope_nonempty (uniformSubset_mem_probSimplex hsX)
      (uniformSubset_mem_probSimplex hsY)
  have hspec := Classical.choose_spec
    (exists_isMinOn_discreteOTObjective hne (withinClusterCostMatrix X Y sX sY))
  dsimp only
  unfold withinClusterOTCoupling
  dsimp only
  simp only [hne]
  exact ⟨hspec.1, hspec.2.1⟩

/-- Global block-diagonal row-stochastic point correspondence matrix assembled from the `k`
matched within-cluster OT couplings `withinClusterOTCoupling X Y (partX α) (partY (σ α))`. -/
noncomputable def clusterBlockCorrespondence {n m k : ℕ} {d : Type*} [Fintype d]
    (X : Matrix (Fin n) d ℝ) (Y : Matrix (Fin m) d ℝ)
    (partX : Fin k → Finset (Fin n)) (partY : Fin k → Finset (Fin m))
    (σ : Equiv.Perm (Fin k)) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    ∑ α : Fin k,
      if hi : i ∈ partX α then
        if hj : j ∈ partY (σ α) then
          ((partX α).card : ℝ) *
            withinClusterOTCoupling X Y (partX α) (partY (σ α)) ⟨i, hi⟩ ⟨j, hj⟩
        else 0
      else 0

theorem clusterBlockCorrespondence_nonneg {n m k : ℕ} {d : Type*} [Fintype d]
    (X : Matrix (Fin n) d ℝ) (Y : Matrix (Fin m) d ℝ)
    (partX : Fin k → Finset (Fin n)) (partY : Fin k → Finset (Fin m))
    (σ : Equiv.Perm (Fin k)) (i : Fin n) (j : Fin m) :
    0 ≤ clusterBlockCorrespondence X Y partX partY σ i j := by
  rw [clusterBlockCorrespondence, Matrix.of_apply]
  refine Finset.sum_nonneg fun α _ ↦ ?_
  split_ifs with hi hj
  · have hsX : (partX α).Nonempty := ⟨i, hi⟩
    have hsY : (partY (σ α)).Nonempty := ⟨j, hj⟩
    exact mul_nonneg (Nat.cast_nonneg _)
      ((Matrix.mem_transportPolytope.mp
        (withinClusterOTCoupling_mem_and_isMinOn X Y hsX hsY).1).1 ⟨i, hi⟩ ⟨j, hj⟩)
  · exact le_rfl
  · exact le_rfl

theorem clusterBlockCorrespondence_rowSum_eq_one {n m k : ℕ} {d : Type*} [Fintype d]
    (X : Matrix (Fin n) d ℝ) (Y : Matrix (Fin m) d ℝ)
    {partX : Fin k → Finset (Fin n)} {partY : Fin k → Finset (Fin m)}
    (hpartX : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ partX)
    (σ : Equiv.Perm (Fin k))
    (hnonempty : ∀ α : Fin k, (partX α).Nonempty → (partY (σ α)).Nonempty) (i : Fin n) :
    ∑ j : Fin m, clusterBlockCorrespondence X Y partX partY σ i j = 1 := by
  rcases hpartX.existsUnique_mem_of_mem (Finset.mem_univ i) with ⟨α₀, ⟨_, hi₀⟩, huniq⟩
  have hterm : ∀ j : Fin m, clusterBlockCorrespondence X Y partX partY σ i j =
      if hj : j ∈ partY (σ α₀) then
        ((partX α₀).card : ℝ) *
          withinClusterOTCoupling X Y (partX α₀) (partY (σ α₀)) ⟨i, hi₀⟩ ⟨j, hj⟩
      else 0 := fun j ↦ by
    rw [clusterBlockCorrespondence, Matrix.of_apply,
      Finset.sum_eq_single α₀ (fun α _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ α₀) h)]
    · simp only [hi₀, ↓reduceDIte]
    · have hnot : i ∉ partX α := fun hia ↦ hne (huniq α ⟨Finset.mem_univ α, hia⟩)
      simp [hnot]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j,
    ← Finset.sum_subset (Finset.subset_univ (partY (σ α₀))) fun j _ hj ↦ by simp [hj]]
  have hsX : (partX α₀).Nonempty := ⟨i, hi₀⟩
  have hsY : (partY (σ α₀)).Nonempty := hnonempty α₀ hsX
  have hmem := (Matrix.mem_transportPolytope.mp
    (withinClusterOTCoupling_mem_and_isMinOn X Y hsX hsY).1).2
  rw [Matrix.hasMarginals_def] at hmem
  have hrow := hmem.1 ⟨i, hi₀⟩
  have hattach :
      (∑ x ∈ partY (σ α₀),
        if hx : x ∈ partY (σ α₀) then
          ((partX α₀).card : ℝ) *
            withinClusterOTCoupling X Y (partX α₀) (partY (σ α₀)) ⟨i, hi₀⟩ ⟨x, hx⟩
        else 0) =
      ((partX α₀).card : ℝ) *
        ∑ j : ↥(partY (σ α₀)),
          withinClusterOTCoupling X Y (partX α₀) (partY (σ α₀)) ⟨i, hi₀⟩ j := by
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (partY (σ α₀))]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
  rw [hattach]
  have hcard0 : ((partX α₀).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hsX.card_ne_zero
  rw [show (∑ j : ↥(partY (σ α₀)),
        withinClusterOTCoupling X Y (partX α₀) (partY (σ α₀)) ⟨i, hi₀⟩ j) =
      ((partX α₀).card : ℝ)⁻¹ from hrow,
    mul_inv_cancel₀ hcard0]

/-- End-to-end 4-stage hierarchical RSC alignment pipeline from Section 5.1 (`main.tex` L614):
(1) runs 6-step `rscAlgorithm` to obtain cluster partitions `(partX, partY)`,
(2) computes centroid OT coupling `Pcent` and matched cluster permutation `σ`,
(3) computes parallel within-cluster OT point correspondence `Pcorr`, and
(4) solves the orthogonal Procrustes problem for `X` and `Pcorr * Y`, returning
`((partX, partY), Pcent, σ, Pcorr, Qest)`. -/
noncomputable def rscHierarchicalAlignment {n m k' k : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (hk' : 0 < k') (hk_pos : 0 < k) (hkn : k ≤ n) (hkm : k ≤ m)
    {K_X : Matrix (Fin n) (Fin n) ℝ} (hKXsym : K_X.IsSymm)
    {K_Y : Matrix (Fin m) (Fin m) ℝ} (hKYsym : K_Y.IsSymm)
    (lamX lamY lam : ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ) (C : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) d ℝ) (Y : Matrix (Fin m) d ℝ) :
    ((Fin k → Finset (Fin n)) × (Fin k → Finset (Fin m))) ×
      Matrix (Fin k) (Fin k) ℝ × Equiv.Perm (Fin k) ×
      Matrix (Fin n) (Fin m) ℝ × Matrix d d ℝ :=
  let parts := rscAlgorithm hk' hk_pos hkn hkm hKXsym hKYsym lamX lamY lam a b C
  let Pcent := rscCentroidCoupling X Y K_X K_Y parts.1 parts.2
  let σ := bestClusterPermutation Pcent
  let Pcorr := clusterBlockCorrespondence X Y parts.1 parts.2 σ
  let Qest := optimalProcrustesRotation X (Pcorr * Y)
  (parts, Pcent, σ, Pcorr, Qest)

/-- Complete soundness theorem for the 4-stage hierarchical alignment pipeline
`rscHierarchicalAlignment` (Section 5.1, `main.tex` L614): certifies RSC partition validity,
centroid-OT optimality, optimal cluster-pair permutation matching, within-cluster OT optimality
and block-diagonal row-stochastic point correspondence, and orthogonal Procrustes attainment over
`Matrix.orthogonalGroup d ℝ`. -/
theorem rscHierarchicalAlignment_spec {n m k' k : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (hk' : 0 < k') (hk_pos : 0 < k) (hkn : k ≤ n) (hkm : k ≤ m)
    {lamX lamY lam : ℝ} (hlamX : 0 ≤ lamX) (hlamY : 0 ≤ lamY) (hlam : 0 < lam)
    {a : Fin n → ℝ} {b : Fin m → ℝ} (hne : (Matrix.transportPolytope a b).Nonempty)
    (C : Matrix (Fin n) (Fin m) ℝ)
    {K_X : Matrix (Fin n) (Fin n) ℝ} (hKXsym : K_X.IsSymm) (hKXnn : K_X.IsNonnegWeightMatrix)
    {K_Y : Matrix (Fin m) (Fin m) ℝ} (hKYsym : K_Y.IsSymm) (hKYnn : K_Y.IsNonnegWeightMatrix)
    (hKXpos : 0 < ∑ i, K_X.outWeight i) (hKYpos : 0 < ∑ j, K_Y.outWeight j)
    (X : Matrix (Fin n) d ℝ) (Y : Matrix (Fin m) d ℝ) :
    let out := rscHierarchicalAlignment hk' hk_pos hkn hkm hKXsym hKYsym lamX lamY lam a b C X Y
    let parts := out.1
    let Pcent := out.2.1
    let σ := out.2.2.1
    let Pcorr := out.2.2.2.1
    let Qest := out.2.2.2.2
    let wX := clusterWeightMarginal K_X parts.1
    let wY := clusterWeightMarginal K_Y parts.2
    ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ parts.1 ∧
      ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ parts.2 ∧
      Pcent ∈ Matrix.transportPolytope wX wY ∧
      IsMinOn (discreteOTObjective (rscCentroidCostMatrix X Y K_X K_Y parts.1 parts.2))
        (Matrix.transportPolytope wX wY) Pcent ∧
      (∀ τ : Equiv.Perm (Fin k),
        ∑ α : Fin k, Pcent α (τ α) ≤ ∑ α : Fin k, Pcent α (σ α)) ∧
      (∀ α : Fin k, (parts.1 α).Nonempty → (parts.2 (σ α)).Nonempty →
        let Psub := withinClusterOTCoupling X Y (parts.1 α) (parts.2 (σ α))
        Psub ∈ Matrix.transportPolytope
            (fun _ : ↥(parts.1 α) ↦ ((parts.1 α).card : ℝ)⁻¹)
            (fun _ : ↥(parts.2 (σ α)) ↦ ((parts.2 (σ α)).card : ℝ)⁻¹) ∧
          IsMinOn (discreteOTObjective (withinClusterCostMatrix X Y (parts.1 α) (parts.2 (σ α))))
            (Matrix.transportPolytope
              (fun _ : ↥(parts.1 α) ↦ ((parts.1 α).card : ℝ)⁻¹)
              (fun _ : ↥(parts.2 (σ α)) ↦ ((parts.2 (σ α)).card : ℝ)⁻¹)) Psub) ∧
      (∀ i j, 0 ≤ Pcorr i j) ∧
      ((∀ α : Fin k, (parts.1 α).Nonempty → (parts.2 (σ α)).Nonempty) →
        ∀ i, ∑ j, Pcorr i j = 1) ∧
      Qest ∈ Matrix.orthogonalGroup d ℝ ∧
      IsMinOn (orthogonalProcrustesObjective X (Pcorr * Y))
        (Matrix.orthogonalGroup d ℝ : Set (Matrix d d ℝ)) Qest ∧
      orthogonalProcrustesObjective X (Pcorr * Y) Qest =
        orthogonalProcrustesValue X (Pcorr * Y) := by
  have hrsc := rscAlgorithm_spec hk' hk_pos hkn hkm hlamX hlamY hlam hne C
    hKXsym hKXnn hKYsym hKYnn
  dsimp only at hrsc
  have hpart1 : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ
      (rscAlgorithm hk' hk_pos hkn hkm hKXsym hKYsym lamX lamY lam a b C).1 :=
    hrsc.2.2.2.2.2.2.2.2.2.2.1
  have hpart2 : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ
      (rscAlgorithm hk' hk_pos hkn hkm hKXsym hKYsym lamX lamY lam a b C).2 :=
    hrsc.2.2.2.2.2.2.2.2.2.2.2.1
  have hcent := rscCentroidCoupling_mem_and_isMinOn X Y hKXnn hKYnn hKXpos hKYpos hpart1 hpart2
  refine ⟨hpart1, hpart2, hcent.1, hcent.2, fun τ ↦ bestClusterPermutation_isMax _ τ,
    fun α h1 h2 ↦ withinClusterOTCoupling_mem_and_isMinOn X Y h1 h2,
    fun i j ↦ clusterBlockCorrespondence_nonneg X Y _ _ _ i j,
    fun hne_cl i ↦ clusterBlockCorrespondence_rowSum_eq_one X Y hpart1 _ hne_cl i,
    optimalProcrustesRotation_mem X _, isMinOn_optimalProcrustesRotation X _,
    orthogonalProcrustesObjective_optimalProcrustesRotation X _⟩

/-! ### 3. Normalized Stock Prices, Daily Returns, Sample Covariance, Correlation, and Beta -/

/-- Normalized stock price series $P_{\mathrm{norm}}(t) = P(t) / P(0)$ satisfying
$P_{\mathrm{norm}}(0) = 1$ (`main.tex` L683). -/
noncomputable def normalizedPrice {T : ℕ} (P : Fin T → ℝ) (hT : 0 < T) : Fin T → ℝ :=
  fun t ↦ P t / P ⟨0, hT⟩

theorem normalizedPrice_def {T : ℕ} (P : Fin T → ℝ) (hT : 0 < T) (t : Fin T) :
    normalizedPrice P hT t = P t / P ⟨0, hT⟩ := by rfl

theorem normalizedPrice_zero {T : ℕ} (P : Fin T → ℝ) (hT : 0 < T) (h0 : P ⟨0, hT⟩ ≠ 0) :
    normalizedPrice P hT ⟨0, hT⟩ = 1 :=
  div_self h0

/-- Currency/unit scaling invariance of `normalizedPrice`. -/
theorem normalizedPrice_smul {T : ℕ} (P : Fin T → ℝ) (hT : 0 < T) {c : ℝ} (hc : c ≠ 0) :
    normalizedPrice (fun t ↦ c * P t) hT = normalizedPrice P hT := by
  ext t; simp only [normalizedPrice_def, mul_div_mul_left _ _ hc]

/-- Daily percentage return series $R(0) = 0$ and
$R(t) = (P(t) - P(t - 1)) / P(t - 1)$ for $t \ge 1$ (`main.tex` L683). -/
noncomputable def dailyReturns {T : ℕ} (P : Fin T → ℝ) : Fin T → ℝ :=
  fun t ↦
    if 0 < t.1 then
      let prev : Fin T := ⟨t.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.2⟩
      (P t - P prev) / P prev
    else 0

theorem dailyReturns_zero {T : ℕ} (P : Fin (T + 1) → ℝ) : dailyReturns P 0 = 0 := by
  simp [dailyReturns]

theorem dailyReturns_succ {T : ℕ} (P : Fin (T + 1) → ℝ) (t : Fin T) :
    dailyReturns P t.succ = (P t.succ - P t.castSucc) / P t.castSucc := by
  simp [dailyReturns]
  rfl

/-- Price-scaling invariance of `dailyReturns`. -/
theorem dailyReturns_smul {T : ℕ} (P : Fin T → ℝ) {c : ℝ} (hc : c ≠ 0) :
    dailyReturns (fun t ↦ c * P t) = dailyReturns P := by
  ext t
  dsimp only [dailyReturns]
  split_ifs with h
  · simp_rw [← mul_sub, mul_div_mul_left _ _ hc]
  · rfl

/-- Normalizing the initial price does not alter `dailyReturns` when `P 0 ≠ 0`. -/
theorem dailyReturns_normalizedPrice {T : ℕ} (P : Fin T → ℝ) (hT : 0 < T) (h0 : P ⟨0, hT⟩ ≠ 0) :
    dailyReturns (normalizedPrice P hT) = dailyReturns P := by
  have hnorm : normalizedPrice P hT = fun t ↦ (P ⟨0, hT⟩)⁻¹ * P t := by
    ext t; simp [normalizedPrice_def, div_eq_inv_mul, mul_comm]
  rw [hnorm]
  exact dailyReturns_smul P (inv_ne_zero h0)

/-- Exact bridge equating canonical `ProbabilityTheory.sampleMean`
(`PaperLib/Statistics/Clustering/Standardization.lean`) to `TauCeti.finiteMean ℝ`. -/
theorem sampleMean_eq_finiteMean {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ProbabilityTheory.sampleMean x = TauCeti.finiteMean ℝ x := by
  rw [ProbabilityTheory.sampleMean_apply, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul,
    div_eq_mul_inv, mul_comm]

theorem sampleMean_add {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    ProbabilityTheory.sampleMean (fun i ↦ x i + y i) =
      ProbabilityTheory.sampleMean x + ProbabilityTheory.sampleMean y := by
  simp only [ProbabilityTheory.sampleMean_apply, Finset.sum_add_distrib, add_div]

theorem sampleMean_sub {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    ProbabilityTheory.sampleMean (fun i ↦ x i - y i) =
      ProbabilityTheory.sampleMean x - ProbabilityTheory.sampleMean y := by
  simp only [ProbabilityTheory.sampleMean_apply, Finset.sum_sub_distrib, sub_div]

theorem sampleMean_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (f : κ → ι → ℝ) :
    ProbabilityTheory.sampleMean (fun i ↦ ∑ k, f k i) =
      ∑ k, ProbabilityTheory.sampleMean (f k) := by
  simp only [ProbabilityTheory.sampleMean_apply, Finset.sum_div]
  exact Finset.sum_comm

/-- Pair embedding into `EuclideanSpace ℝ (Fin 2)` for `ProbabilityTheory.besselSampleCov`. -/
def pairSampleVec {ι : Type*} (x y : ι → ℝ) : ι → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ WithLp.toLp 2 ![x i, y i]

private lemma piLp_sum_apply {ι κ : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ κ) (k : κ) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  let eval : EuclideanSpace ℝ κ →+ ℝ :=
    ⟨⟨fun v ↦ v k, by simp [PiLp.zero_apply]⟩, fun u v ↦ by simp [PiLp.add_apply]⟩
  exact map_sum eval f s

private lemma finiteMean_pairSampleVec_zero {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    TauCeti.finiteMean ℝ (pairSampleVec x y) 0 = ProbabilityTheory.sampleMean x := by
  rw [TauCeti.finiteMean_eq_inv_smul_sum, PiLp.smul_apply, smul_eq_mul,
    ProbabilityTheory.sampleMean_apply, div_eq_inv_mul]
  congr 1
  rw [piLp_sum_apply Finset.univ (pairSampleVec x y) 0]
  simp [pairSampleVec]

private lemma finiteMean_pairSampleVec_one {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    TauCeti.finiteMean ℝ (pairSampleVec x y) 1 = ProbabilityTheory.sampleMean y := by
  rw [TauCeti.finiteMean_eq_inv_smul_sum, PiLp.smul_apply, smul_eq_mul,
    ProbabilityTheory.sampleMean_apply, div_eq_inv_mul]
  congr 1
  rw [piLp_sum_apply Finset.univ (pairSampleVec x y) 1]
  simp [pairSampleVec]

/-- Bessel-corrected sample covariance (`main.tex` L696), defined directly via canonical
`ProbabilityTheory.besselSampleCov` (`PaperLib/Statistics/SampleCovariance/Basic.lean`). -/
noncomputable def sampleCov {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  ProbabilityTheory.besselSampleCov (pairSampleVec x y) 0 1

/-- Coordinatewise Bessel covariance formula matching `main.tex` L696. -/
theorem sampleCov_eq_inv_sub_one_mul_sum {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    sampleCov x y = ((Fintype.card ι : ℝ) - 1)⁻¹ *
      ∑ i, (x i - ProbabilityTheory.sampleMean x) * (y i - ProbabilityTheory.sampleMean y) := by
  rw [sampleCov, ProbabilityTheory.besselSampleCov_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.sub_apply, pairSampleVec, finiteMean_pairSampleVec_zero,
    finiteMean_pairSampleVec_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

/-- Bessel-corrected sample variance $\mathrm{Var}(x) = \mathrm{Cov}(x, x)$. -/
noncomputable def sampleVar {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  sampleCov x x

/-- Bridge equating `sampleVar x` to `ProbabilityTheory.besselSampleCov` on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem sampleVar_eq_besselSampleCov_fin1 {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    sampleVar x =
      ProbabilityTheory.besselSampleCov (fun i ↦ WithLp.toLp 2 ![x i]) 0 0 := by
  have hm0 : TauCeti.finiteMean ℝ (fun i ↦ WithLp.toLp 2 ![x i]) 0 =
      ProbabilityTheory.sampleMean x := by
    rw [TauCeti.finiteMean_eq_inv_smul_sum, PiLp.smul_apply, smul_eq_mul,
      ProbabilityTheory.sampleMean_apply, div_eq_inv_mul]
    congr 1
    rw [piLp_sum_apply Finset.univ (fun i ↦ WithLp.toLp 2 ![x i]) 0]
    simp
  rw [sampleVar, sampleCov_eq_inv_sub_one_mul_sum, ProbabilityTheory.besselSampleCov_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp [PiLp.sub_apply, hm0]

theorem sampleVar_eq_inv_sub_one_mul_sum {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    sampleVar x = ((Fintype.card ι : ℝ) - 1)⁻¹ *
      ∑ i, (x i - ProbabilityTheory.sampleMean x) ^ 2 := by
  simp_rw [sampleVar, sampleCov_eq_inv_sub_one_mul_sum, sq]

theorem sampleCov_comm {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    sampleCov x y = sampleCov y x := by
  simp_rw [sampleCov_eq_inv_sub_one_mul_sum, mul_comm]

theorem sampleVar_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ sampleVar x := by
  rw [sampleVar_eq_besselSampleCov_fin1]
  exact (ProbabilityTheory.posSemidef_besselSampleCov _).diag_nonneg

theorem two_le_card_of_sampleVar_pos {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : 0 < sampleVar x) : 2 ≤ Fintype.card ι := by
  by_contra hlt
  have hle : Fintype.card ι ≤ 1 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
  have h0 : sampleVar x = 0 := by
    rw [sampleVar, sampleCov, ProbabilityTheory.besselSampleCov_of_card_le_one _ hle]; simp
  linarith

theorem sampleCov_const_right {ι : Type*} [Fintype ι] (x : ι → ℝ) (c : ℝ) :
    sampleCov x (fun _ ↦ c) = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [sampleCov_eq_inv_sub_one_mul_sum]
  · simp [sampleCov_eq_inv_sub_one_mul_sum]

theorem sampleCov_const_left {ι : Type*} [Fintype ι] (c : ℝ) (y : ι → ℝ) :
    sampleCov (fun _ ↦ c) y = 0 := by
  rw [sampleCov_comm, sampleCov_const_right]

theorem sampleCov_add_left {ι : Type*} [Fintype ι] (x₁ x₂ y : ι → ℝ) :
    sampleCov (fun i ↦ x₁ i + x₂ i) y = sampleCov x₁ y + sampleCov x₂ y := by
  simp only [sampleCov_eq_inv_sub_one_mul_sum, sampleMean_add, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem sampleCov_add_right {ι : Type*} [Fintype ι] (x y₁ y₂ : ι → ℝ) :
    sampleCov x (fun i ↦ y₁ i + y₂ i) = sampleCov x y₁ + sampleCov x y₂ := by
  rw [sampleCov_comm, sampleCov_add_left, sampleCov_comm x y₁, sampleCov_comm x y₂]

theorem sampleCov_smul_left {ι : Type*} [Fintype ι] (c : ℝ) (x y : ι → ℝ) :
    sampleCov (fun i ↦ c * x i) y = c * sampleCov x y := by
  simp only [sampleCov_eq_inv_sub_one_mul_sum, ProbabilityTheory.sampleMean_const_mul]
  have h : ∑ i, (c * x i - c * ProbabilityTheory.sampleMean x) *
      (y i - ProbabilityTheory.sampleMean y) =
      c * ∑ i, (x i - ProbabilityTheory.sampleMean x) *
        (y i - ProbabilityTheory.sampleMean y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h, mul_left_comm]

theorem sampleCov_smul_right {ι : Type*} [Fintype ι] (c : ℝ) (x y : ι → ℝ) :
    sampleCov x (fun i ↦ c * y i) = c * sampleCov x y := by
  rw [sampleCov_comm, sampleCov_smul_left, sampleCov_comm]

theorem sampleCov_sum_right {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → ℝ) (f : κ → ι → ℝ) :
    sampleCov x (fun i ↦ ∑ k, f k i) = ∑ k, sampleCov x (f k) := by
  simp only [sampleCov_eq_inv_sub_one_mul_sum, sampleMean_sum, ← Finset.sum_sub_distrib]
  have hswap : ∑ i, (x i - ProbabilityTheory.sampleMean x) *
      ∑ k, (f k i - ProbabilityTheory.sampleMean (f k)) =
      ∑ k, ∑ i, (x i - ProbabilityTheory.sampleMean x) *
        (f k i - ProbabilityTheory.sampleMean (f k)) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]

/-- Sample Pearson correlation $\rho_{xy}$ (`main.tex` L698). -/
noncomputable def sampleCorr {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  sampleCov x y / (Real.sqrt (sampleVar x) * Real.sqrt (sampleVar y))

theorem sampleCorr_def {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    sampleCorr x y = sampleCov x y / (Real.sqrt (sampleVar x) * Real.sqrt (sampleVar y)) := by
  rfl

private lemma memLp_two_uniformProbMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (x : ι → ℝ) :
    MeasureTheory.MemLp x 2 (MeasureTheory.uniformProbMeasure (id : ι → ι)) := by
  have hae : MeasureTheory.AEStronglyMeasurable x
      (MeasureTheory.uniformProbMeasure (id : ι → ι)) :=
    (MeasureTheory.aemeasurable_finiteProbMeasure _ _ x).aestronglyMeasurable
  exact MeasureTheory.MemLp.of_bound hae (∑ i : ι, ‖x i‖)
    (MeasureTheory.ae_of_all _ fun i ↦
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i))

private lemma integral_uniformProbMeasure_id {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (f : ι → ℝ) :
    ∫ i, f i ∂MeasureTheory.uniformProbMeasure (id : ι → ι) =
      ProbabilityTheory.sampleMean f := by
  simp [MeasureTheory.integral_uniformProbMeasure, smul_eq_mul,
    ProbabilityTheory.sampleMean_apply, div_eq_inv_mul]

private lemma sampleCov_eq_card_div_mul_covariance {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (hι : 2 ≤ Fintype.card ι) (x y : ι → ℝ) :
    sampleCov x y = ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
      cov[x, y; MeasureTheory.uniformProbMeasure (id : ι → ι)] := by
  have hc0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card ι)
    linarith
  rw [sampleCov_eq_inv_sub_one_mul_sum, ProbabilityTheory.covariance]
  have hint : ∀ f : ι → ℝ,
      (MeasureTheory.uniformProbMeasure (id : ι → ι))[f] =
        ProbabilityTheory.sampleMean f := fun f ↦ integral_uniformProbMeasure_id f
  simp_rw [hint]
  conv_rhs => rw [ProbabilityTheory.sampleMean_apply]
  field_simp

private lemma sampleVar_eq_card_div_mul_variance {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hι : 2 ≤ Fintype.card ι) (x : ι → ℝ) :
    sampleVar x = ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
      Var[x; MeasureTheory.uniformProbMeasure (id : ι → ι)] := by
  simpa [sampleVar, ProbabilityTheory.covariance_self
    (memLp_two_uniformProbMeasure x).aemeasurable] using
    sampleCov_eq_card_div_mul_covariance hι x x

/-- Exact bridge equating `sampleCorr x y` to canonical `ProbabilityTheory.pearsonCorr`
(`PaperLib/Statistics/Dependence/Correlation.lean`) against
`MeasureTheory.uniformProbMeasure id` whenever `2 ≤ Fintype.card ι`. -/
theorem sampleCorr_eq_pearsonCorr {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hι : 2 ≤ Fintype.card ι) (x y : ι → ℝ) :
    sampleCorr x y =
      ProbabilityTheory.pearsonCorr x y (MeasureTheory.uniformProbMeasure (id : ι → ι)) := by
  let μ := MeasureTheory.uniformProbMeasure (id : ι → ι)
  let c : ℝ := (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)
  have hc_pos : 0 < c := by
    have h1 : (1 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card ι)
    exact div_pos (by linarith) (by linarith)
  have hcov : sampleCov x y = c * cov[x, y; μ] := sampleCov_eq_card_div_mul_covariance hι x y
  have hvx : sampleVar x = c * Var[x; μ] := sampleVar_eq_card_div_mul_variance hι x
  have hvy : sampleVar y = c * Var[y; μ] := sampleVar_eq_card_div_mul_variance hι y
  rw [sampleCorr_def, ProbabilityTheory.pearsonCorr_def, hcov, hvx, hvy,
    Real.sqrt_mul hc_pos.le, Real.sqrt_mul hc_pos.le,
    show Real.sqrt c * Real.sqrt Var[x; μ] * (Real.sqrt c * Real.sqrt Var[y; μ]) =
      (Real.sqrt c * Real.sqrt c) * (Real.sqrt Var[x; μ] * Real.sqrt Var[y; μ]) by ring,
    Real.mul_self_sqrt hc_pos.le, mul_div_mul_left _ _ hc_pos.ne']

theorem sampleCorr_comm {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    sampleCorr x y = sampleCorr y x := by
  rw [sampleCorr_def, sampleCorr_def, sampleCov_comm, mul_comm (Real.sqrt (sampleVar x))]

/-- Self-correlation equals `1` when `0 < sampleVar x`. -/
theorem sampleCorr_self {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : 0 < sampleVar x) :
    sampleCorr x x = 1 := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  have hcard : 2 ≤ Fintype.card ι := two_le_card_of_sampleVar_pos hx
  have hx_var : 0 < Var[x; MeasureTheory.uniformProbMeasure (id : ι → ι)] := by
    have h1 : (1 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card ι)
    have hc : 0 < (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) :=
      div_pos (by linarith) (by linarith)
    exact pos_of_mul_pos_right (sampleVar_eq_card_div_mul_variance hcard x ▸ hx) hc.le
  rw [sampleCorr_eq_pearsonCorr hcard]
  exact ProbabilityTheory.pearsonCorr_self (memLp_two_uniformProbMeasure x) hx_var

/-- Boundedness $|\rho_{xy}| \le 1$ under non-degenerate sample variances `0 < sampleVar x` and
`0 < sampleVar y`. -/
theorem abs_sampleCorr_le_one {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    (hx : 0 < sampleVar x) (hy : 0 < sampleVar y) : |sampleCorr x y| ≤ 1 := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  have hcard : 2 ≤ Fintype.card ι := two_le_card_of_sampleVar_pos hx
  let μ := MeasureTheory.uniformProbMeasure (id : ι → ι)
  let c : ℝ := (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)
  have hc_pos : 0 < c := by
    have h1 : (1 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card ι)
    exact div_pos (by linarith) (by linarith)
  have hden : 0 < Real.sqrt (sampleVar x) * Real.sqrt (sampleVar y) :=
    mul_pos (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hy)
  have hbd := ProbabilityTheory.abs_covariance_le_sqrt_variance_mul
    (memLp_two_uniformProbMeasure x) (memLp_two_uniformProbMeasure y)
  rw [sampleCorr_def, abs_div, abs_of_pos hden, div_le_one hden,
    sampleCov_eq_card_div_mul_covariance hcard x y, abs_mul, abs_of_pos hc_pos,
    sampleVar_eq_card_div_mul_variance hcard x, sampleVar_eq_card_div_mul_variance hcard y,
    Real.sqrt_mul hc_pos.le, Real.sqrt_mul hc_pos.le]
  calc c * |cov[x, y; μ]|
      ≤ c * (Real.sqrt Var[x; μ] * Real.sqrt Var[y; μ]) := mul_le_mul_of_nonneg_left hbd hc_pos.le
    _ = Real.sqrt c * Real.sqrt Var[x; μ] * (Real.sqrt c * Real.sqrt Var[y; μ]) := by
        rw [show Real.sqrt c * Real.sqrt Var[x; μ] * (Real.sqrt c * Real.sqrt Var[y; μ]) =
          (Real.sqrt c * Real.sqrt c) * (Real.sqrt Var[x; μ] * Real.sqrt Var[y; μ]) by ring,
          Real.mul_self_sqrt hc_pos.le]

/-- Correlation distance $d_{xy} = \sqrt{2(1 - \rho_{xy})}$ (`main.tex` L698). -/
noncomputable def corrDistance {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  Real.sqrt (2 * (1 - sampleCorr x y))

theorem corrDistance_nonneg {ι : Type*} [Fintype ι] (x y : ι → ℝ) : 0 ≤ corrDistance x y :=
  Real.sqrt_nonneg _

theorem corrDistance_comm {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    corrDistance x y = corrDistance y x := by
  simp only [corrDistance, sampleCorr_comm]

theorem corrDistance_self {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : 0 < sampleVar x) :
    corrDistance x x = 0 := by
  simp [corrDistance, sampleCorr_self hx]

/-- Correlation distance satisfies $d_{xy} \le 2$ under positive sample variances
`0 < sampleVar x` and `0 < sampleVar y`. -/
theorem corrDistance_le_two {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    (hx : 0 < sampleVar x) (hy : 0 < sampleVar y) : corrDistance x y ≤ 2 := by
  rw [corrDistance, Real.sqrt_le_left (by norm_num)]
  have hbd : -1 ≤ sampleCorr x y := (abs_le.mp (abs_sampleCorr_le_one hx hy)).1
  linarith

/-- Market beta $\beta_i = \mathrm{Cov}(R_i, R_{\text{market}}) / \mathrm{Var}(R_{\text{market}})$
(`main.tex` L702). -/
noncomputable def stockBeta {ι : Type*} [Fintype ι] (r rMkt : ι → ℝ) : ℝ :=
  sampleCov r rMkt / sampleVar rMkt

theorem stockBeta_def {ι : Type*} [Fintype ι] (r rMkt : ι → ℝ) :
    stockBeta r rMkt = sampleCov r rMkt / sampleVar rMkt := by rfl

theorem stockBeta_self {ι : Type*} [Fintype ι] {rMkt : ι → ℝ} (hmkt : 0 < sampleVar rMkt) :
    stockBeta rMkt rMkt = 1 :=
  div_self hmkt.ne'

theorem stockBeta_add_left {ι : Type*} [Fintype ι] (r₁ r₂ rMkt : ι → ℝ) :
    stockBeta (fun t ↦ r₁ t + r₂ t) rMkt = stockBeta r₁ rMkt + stockBeta r₂ rMkt := by
  simp only [stockBeta_def, sampleCov_add_left, add_div]

theorem stockBeta_smul_left {ι : Type*} [Fintype ι] (c : ℝ) (r rMkt : ι → ℝ) :
    stockBeta (fun t ↦ c * r t) rMkt = c * stockBeta r rMkt := by
  simp only [stockBeta_def, sampleCov_smul_left, mul_div_assoc]

/-! ### 4. Stock Similarity Profiles and Appendix B Wasserstein-1 Beta Bound -/

/-- Appendix B stock similarity profile
$\bar{\rho}_{ik} = \mathrm{Cov}(R_i, \frac{P_k}{P_{\mathrm{market}}} R_k) /
\mathrm{Var}(R_{\mathrm{market}})$ (`main.tex` L885). -/
noncomputable def stockSimProfile {n T : ℕ} (R P : Fin n → Fin T → ℝ)
    (pMkt rMkt : Fin T → ℝ) (i k : Fin n) : ℝ :=
  sampleCov (R i) (fun t ↦ (P k t / pMkt t) * R k t) / sampleVar rMkt

/-- Average similarity profile $\frac{1}{n} \sum_{k=1}^n \bar{\rho}_{ik}$ equals $\beta_i$ when
$R_{\mathrm{market}}(t) = \frac{1}{n} \sum_{k=1}^n \frac{P_k(t)}{P_{\mathrm{market}}(t)} R_k(t)$
(Appendix B, `main.tex` L893–895). -/
theorem sampleMean_stockSimProfile_eq_stockBeta {n T : ℕ}
    (R P : Fin n → Fin T → ℝ) (pMkt rMkt : Fin T → ℝ)
    (hrMkt : ∀ t, rMkt t = (n : ℝ)⁻¹ * ∑ k, (P k t / pMkt t) * R k t) (i : Fin n) :
    ProbabilityTheory.sampleMean (stockSimProfile R P pMkt rMkt i) = stockBeta (R i) rMkt := by
  rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, div_eq_inv_mul]
  simp_rw [stockSimProfile]
  rw [← Finset.sum_div, ← mul_div_assoc, Finset.mul_sum]
  simp_rw [← sampleCov_smul_right]
  rw [← sampleCov_sum_right,
    show (fun t ↦ ∑ k : Fin n, (n : ℝ)⁻¹ * ((P k t / pMkt t) * R k t)) = rMkt by
      ext t; rw [← Finset.mul_sum]; exact (hrMkt t).symm,
    stockBeta_def]

/-- Appendix B beta-difference upper bound (`main.tex` L889–897):
$|\beta_i - \beta'_j| \le W_1(\mu_i, \nu_j)$. -/
theorem stockBeta_diff_le_empiricalW1 {n m T T' : ℕ} (hn : 0 < n) (hm : 0 < m)
    (R P : Fin n → Fin T → ℝ) (pMkt rMkt : Fin T → ℝ)
    (R' P' : Fin m → Fin T' → ℝ) (pMkt' rMkt' : Fin T' → ℝ)
    (hrMkt : ∀ t, rMkt t = (n : ℝ)⁻¹ * ∑ k, (P k t / pMkt t) * R k t)
    (hrMkt' : ∀ t, rMkt' t = (m : ℝ)⁻¹ * ∑ l, (P' l t / pMkt' t) * R' l t)
    (i : Fin n) (j : Fin m) :
    |stockBeta (R i) rMkt - stockBeta (R' j) rMkt'| ≤
      empiricalW1 (stockSimProfile R P pMkt rMkt i) (stockSimProfile R' P' pMkt' rMkt' j) := by
  rw [← sampleMean_stockSimProfile_eq_stockBeta R P pMkt rMkt hrMkt i,
    ← sampleMean_stockSimProfile_eq_stockBeta R' P' pMkt' rMkt' hrMkt' j,
    ProbabilityTheory.sampleMean_apply, ProbabilityTheory.sampleMean_apply,
    Fintype.card_fin, Fintype.card_fin, div_eq_inv_mul, div_eq_inv_mul,
    Finset.mul_sum, Finset.mul_sum]
  simpa only [empiricalW1_def, uniformProb_apply,
      ← toReal_wassersteinEDist_one_finiteProbMeasure
        (uniformProb_mem_probSimplex hn) (uniformProb_mem_probSimplex hm) _ _] using
    abs_weightedMean_sub_le_wasserstein (uniformProb_mem_probSimplex hn)
      (uniformProb_mem_probSimplex hm) (stockSimProfile R P pMkt rMkt i)
      (stockSimProfile R' P' pMkt' rMkt' j)

/-- Appendix B beta-difference upper bound expressed directly via canonical
`TauCeti.wassersteinEDist 1` on `MeasureTheory.uniformProbMeasure`. -/
theorem stockBeta_diff_le_wassersteinEDist {n m T T' : ℕ} (hn : 0 < n) (hm : 0 < m)
    (R P : Fin n → Fin T → ℝ) (pMkt rMkt : Fin T → ℝ)
    (R' P' : Fin m → Fin T' → ℝ) (pMkt' rMkt' : Fin T' → ℝ)
    (hrMkt : ∀ t, rMkt t = (n : ℝ)⁻¹ * ∑ k, (P k t / pMkt t) * R k t)
    (hrMkt' : ∀ t, rMkt' t = (m : ℝ)⁻¹ * ∑ l, (P' l t / pMkt' t) * R' l t)
    (i : Fin n) (j : Fin m) :
    |stockBeta (R i) rMkt - stockBeta (R' j) rMkt'| ≤
      (TauCeti.wassersteinEDist 1
        (MeasureTheory.uniformProbMeasure (stockSimProfile R P pMkt rMkt i))
        (MeasureTheory.uniformProbMeasure (stockSimProfile R' P' pMkt' rMkt' j))).toReal := by
  rw [toReal_wassersteinEDist_one_uniformProbMeasure hn hm]
  exact stockBeta_diff_le_empiricalW1 hn hm R P pMkt rMkt R' P' pMkt' rMkt' hrMkt hrMkt' i j

/-! ### 5. Non-Vacuity Witnesses for Alignment and Financial Quantities -/

/-- Non-trivial Procrustes rotation witness on `Fin 2` rotated by 90 degrees (`Q₀ ≠ 1`). -/
theorem orthogonalProcrustes_rotation_witness :
    ∃ (L M Q₀ : Matrix (Fin 2) (Fin 2) ℝ),
      Q₀ ≠ 1 ∧ Q₀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ L = M * Q₀ ∧
        optimalProcrustesRotation L M ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
        orthogonalProcrustesObjective L M (optimalProcrustesRotation L M) = 0 := by
  let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
  let L : Matrix (Fin 2) (Fin 2) ℝ := M * Q₀
  have hQne : Q₀ ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; norm_num [Q₀] at h00
  have hQmem : Q₀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q₀, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨L, M, Q₀, hQne, hQmem, rfl, optimalProcrustesRotation_mem L M,
    orthogonalProcrustesObjective_optimal_eq_zero_of_eq_mul hQmem rfl⟩

/-- Non-vacuity witness confirming `0 < sampleVar`, `corrDistance = 0` on self, non-equal betas
(`5/7 ≠ 3`), and strict non-triviality of `stockBeta_diff_le_wassersteinEDist`. -/
theorem stockBeta_alignment_witness :
    ∃ (R : Fin 2 → Fin 3 → ℝ) (R' : Fin 3 → Fin 3 → ℝ)
      (pMkt : Fin 3 → ℝ) (pMkt' : Fin 3 → ℝ)
      (rMkt rMkt' : Fin 3 → ℝ),
      0 < sampleVar rMkt ∧ 0 < sampleVar rMkt' ∧
      corrDistance (R 0) (R 0) = 0 ∧
      stockBeta (R 0) rMkt ≠ stockBeta (R' 0) rMkt' ∧
      |stockBeta (R 0) rMkt - stockBeta (R' 0) rMkt'| ≤
        (TauCeti.wassersteinEDist 1
          (MeasureTheory.uniformProbMeasure (stockSimProfile R (fun _ _ ↦ 1) pMkt rMkt 0))
          (MeasureTheory.uniformProbMeasure
            (stockSimProfile R' (fun _ _ ↦ 1) pMkt' rMkt' 0))).toReal := by
  let R : Fin 2 → Fin 3 → ℝ := ![ ![0, 1, 2], ![0, 2, 1] ]
  let R' : Fin 3 → Fin 3 → ℝ := ![ ![0, 1, 2], ![0, 0, 0], ![0, 0, 0] ]
  let pMkt : Fin 3 → ℝ := ![1, 1, 1]
  let rMkt : Fin 3 → ℝ := fun t ↦ (2 : ℝ)⁻¹ * ∑ k : Fin 2, (1 / pMkt t) * R k t
  let rMkt' : Fin 3 → ℝ := fun t ↦ (3 : ℝ)⁻¹ * ∑ l : Fin 3, (1 / pMkt t) * R' l t
  have hvar1 : 0 < sampleVar rMkt := by
    norm_num [sampleVar, sampleCov_eq_inv_sub_one_mul_sum, ProbabilityTheory.sampleMean_apply,
      rMkt, R, pMkt, Fin.sum_univ_three, Fin.sum_univ_two]
  have hvar2 : 0 < sampleVar rMkt' := by
    norm_num [sampleVar, sampleCov_eq_inv_sub_one_mul_sum, ProbabilityTheory.sampleMean_apply,
      rMkt', R', pMkt, Fin.sum_univ_three]
  have hvarR0 : 0 < sampleVar (R 0) := by
    norm_num [sampleVar, sampleCov_eq_inv_sub_one_mul_sum, ProbabilityTheory.sampleMean_apply,
      R, Fin.sum_univ_three]
  have hne : stockBeta (R 0) rMkt ≠ stockBeta (R' 0) rMkt' := by
    norm_num [stockBeta_def, sampleVar, sampleCov_eq_inv_sub_one_mul_sum,
      ProbabilityTheory.sampleMean_apply, rMkt, rMkt', R, R', pMkt, Fin.sum_univ_three,
      Fin.sum_univ_two]
  exact ⟨R, R', pMkt, pMkt, rMkt, rMkt', hvar1, hvar2, corrDistance_self hvarR0, hne,
    stockBeta_diff_le_wassersteinEDist (by decide) (by decide) R (fun _ _ ↦ 1) pMkt rMkt
      R' (fun _ _ ↦ 1) pMkt rMkt' (fun _ ↦ rfl) (fun _ ↦ rfl) 0 0⟩

end Papers.arxiv_2607_16178
