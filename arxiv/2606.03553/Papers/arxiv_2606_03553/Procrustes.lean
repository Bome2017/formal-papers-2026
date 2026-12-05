module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Vävinggren, Francis Bach,
   André M. H. Teixeira, Dave Zachariah, and Antônio H. Ribeiro, "A Robust Optimization
   Approach to Sparse Principal Component Analysis", arXiv:2606.03553 (v1),
   https://arxiv.org/abs/2606.03553.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Analysis.Normed.BestApproximation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2606_03553.Formulation
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matrix Reformulation and Orthogonal Procrustes Decoder Updates (`arXiv:2606.03553v1`)

This module formalizes the matrix-form Adversarial PCA reconstruction problem, its equivalence
with the sample-sum min-max objective, the optimality of $B = A$ for ordinary PCA with fixed
orthonormal decoder $A$, the reduction of the decoder subproblem on `Matrix.stiefelMatrixSet`
to Frobenius metric projection and trace maximization, the closed-form singular value
decomposition update, and the damped Stiefel projection step.

## Main declarations

* `advPCAMatrixObj`, `advPCAMatrixObj_def`: matrix-form Adversarial PCA reconstruction loss
  `‖X - (X * B + R) * Aᵀ‖_F^2`.
* `advPCAMaxMatrixPert`, `advPCAMaxMatrixPert_def`, `advPCAMaxMatrixPert_apply`,
  `advPCAMaxMatrixPert_eq_mul_diagonal`, `abs_advPCAMaxMatrixPert_le`: worst-case latent-space
  perturbation matrix `\widehat{R} = \mathrm{posSign}(X (B - \bar{A})) D`.
* `procrustesSmoothObj`, `procrustesSmoothObj_def`: smoothed Stiefel projection objective
  `‖A - A_{\mathrm{smooth}}‖_F^2`.
* `advPCAMatrixObj_eq_sum_row_sq`, `advPCAMatrixObj_eq_sum_sampleLoss`,
  `advPCAMatrixObj_zero_eq_pcaObj`, `advPCAMatrixObj_maxMatrixPert_self_eq_advPCAObj`,
  `sSup_advPCAMatrixObj_eq_advPCAObj`, `isMinOn_pcaObj_B_self`: bridges between the matrix
  formulation and the samplewise objectives in `Formulation`, plus optimal encoder coincidence
  $B = A$ for ordinary PCA.
* `advPCAMatrixObj_eq_trace_of_mem_stiefel`, `isMinOn_advPCAMatrixObj_iff_mem_metricProjSet`,
  `mem_metricProjSet_stiefelMatrixSet_iff_isMinOn`,
  `isMinOn_procrustesSmoothObj_iff_mem_metricProjSet`: Frobenius-to-trace identity and exact
  equivalence with `NormedSpace.metricProjSet` onto `Matrix.stiefelMatrixSet`.
* `fullSVD_leadingCols_eq_toThin_castRank_U`, `fullSVD_V_eq_toThin_castRank_V`,
  `fullSVD_toThin_V_mul_transpose`, `fullSVD_eq_leadingCols_mul_diagonal_mul_transpose`,
  `fullSVD_leadingCols_mul_transpose_eq_toThin`,
  `fullSVD_leadingCols_mul_transpose_mem_metricProjSet`,
  `fullSVD_leadingCols_mul_transpose_mem_stiefel`,
  `trace_mul_transpose_le_sum_of_fullSVD`, `trace_mul_transpose_leadingCols_eq_sum`:
  leading-column thin-SVD extraction from `Matrix.FullSVD`, Von Neumann trace bound, and
  Stiefel metric-projection attainment for `k ≤ d`.
* `stiefelMatrixSet_fin_nonempty_iff`, `advPCA_procrustes_minimizer`,
  `advPCA_procrustes_max_trace`, `advPCA_procrustes_exists_minimizer`,
  `advPCA_procrustes_minimizer_of_nonempty`: closed-form Procrustes decoder update, trace
  maximization, and unconditional existence via `Matrix.exists_fullSVD`.
* `smoothed_stiefel_projection`, `smoothed_stiefel_projection_step`,
  `exists_smoothed_stiefel_projection`: smoothed orthogonal update projecting
  `A_{\mathrm{smooth}} = \varepsilon A + (1 - \varepsilon) A_{\mathrm{upd}}` onto
  `Matrix.stiefelMatrixSet`.
* `exists_nontrivial_prop2_witness`, `exists_smoothed_step_off_manifold_witness`:
  explicit finite-dimensional intended-domain witnesses.

## Source correspondence

Corresponds to `main_preprint.tex` (`arXiv:2606.03553v1`):
* Section 3 (L291): `isMinOn_pcaObj_B_self`.
* Section 4.2 (matrix-form min-max and Procrustes subproblems):
  `advPCAMatrixObj`, `advPCAMaxMatrixPert`, `advPCAMatrixObj_eq_sum_row_sq`,
  `advPCAMatrixObj_eq_sum_sampleLoss`, `advPCAMatrixObj_zero_eq_pcaObj`,
  `advPCAMatrixObj_maxMatrixPert_self_eq_advPCAObj`, `sSup_advPCAMatrixObj_eq_advPCAObj`,
  `advPCAMatrixObj_eq_trace_of_mem_stiefel`, `isMinOn_advPCAMatrixObj_iff_mem_metricProjSet`.
* Section 4.2 Proposition 2 and Appendix B.2:
  `advPCA_procrustes_minimizer`, `advPCA_procrustes_max_trace`,
  `advPCA_procrustes_exists_minimizer`.
* Appendix A.4:
  `procrustesSmoothObj`, `smoothed_stiefel_projection`, `smoothed_stiefel_projection_step`.
-/

@[expose] public section

namespace Papers.arxiv_2606_03553

open scoped BigOperators Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Matrix-Form Objectives and Worst-Case Latent Perturbations -/

section Definitions

/-- Matrix-form Adversarial PCA reconstruction objective `‖X - (X * B + R) * Aᵀ‖_F^2`. -/
noncomputable def advPCAMatrixObj {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin k) ℝ) (A : Matrix (Fin d) (Fin k) ℝ)
    (R : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  ‖X - (X * B + R) * Aᵀ‖ ^ 2

/-- Definitional expansion of `advPCAMatrixObj`. -/
theorem advPCAMatrixObj_def {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin k) ℝ) (A : Matrix (Fin d) (Fin k) ℝ)
    (R : Matrix (Fin n) (Fin k) ℝ) :
    advPCAMatrixObj X B A R = ‖X - (X * B + R) * Aᵀ‖ ^ 2 := rfl

/-- Worst-case latent-space perturbation matrix
`\widehat{R}_{ij} = \mathrm{posSign}((X(B - \bar{A}))_{ij}) \delta_j \|B_{:,j}\|_1`. -/
noncomputable def advPCAMaxMatrixPert {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (B Abar : Matrix (Fin d) (Fin k) ℝ) (δ : Fin k → ℝ) :
    Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j ↦ posSign ((X * (B - Abar)) i j) * (δ j * l1VecNorm (fun r ↦ B r j))

/-- Definitional expansion of `advPCAMaxMatrixPert`. -/
theorem advPCAMaxMatrixPert_def {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (B Abar : Matrix (Fin d) (Fin k) ℝ) (δ : Fin k → ℝ) :
    advPCAMaxMatrixPert X B Abar δ =
      Matrix.of fun i j ↦
        posSign ((X * (B - Abar)) i j) * (δ j * l1VecNorm (fun r ↦ B r j)) := rfl

/-- Entrywise evaluation of `advPCAMaxMatrixPert`. -/
@[simp, grind =]
theorem advPCAMaxMatrixPert_apply {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (B Abar : Matrix (Fin d) (Fin k) ℝ) (δ : Fin k → ℝ) (i : Fin n) (j : Fin k) :
    advPCAMaxMatrixPert X B Abar δ i j =
      posSign ((X * (B - Abar)) i j) * (δ j * l1VecNorm (fun r ↦ B r j)) := rfl

/-- Matrix-product factorization `\widehat{R} = \mathrm{posSign}(X(B - \bar{A})) D` with
`D = \mathrm{diag}(\delta_1 \|B_{:,1}\|_1, \dots, \delta_k \|B_{:,k}\|_1)`. -/
theorem advPCAMaxMatrixPert_eq_mul_diagonal {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (B Abar : Matrix (Fin d) (Fin k) ℝ) (δ : Fin k → ℝ) :
    advPCAMaxMatrixPert X B Abar δ =
      (Matrix.of fun i j ↦ posSign ((X * (B - Abar)) i j)) *
        Matrix.diagonal (fun j ↦ δ j * l1VecNorm (fun r ↦ B r j)) := by
  ext i j
  rw [advPCAMaxMatrixPert_apply, Matrix.mul_diagonal, Matrix.of_apply]

/-- Entrywise hyperrectangle bound `|\widehat{R}_{ij}| \le \delta_j \|B_{:,j}\|_1` whenever
`0 \le \delta_j`. -/
theorem abs_advPCAMaxMatrixPert_le {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (B Abar : Matrix (Fin d) (Fin k) ℝ) {δ : Fin k → ℝ} (hδ : ∀ j, 0 ≤ δ j)
    (i : Fin n) (j : Fin k) :
    |advPCAMaxMatrixPert X B Abar δ i j| ≤ δ j * l1VecNorm (fun r ↦ B r j) := by
  rw [advPCAMaxMatrixPert_apply, abs_mul, abs_posSign_eq_one, one_mul,
    abs_of_nonneg (mul_nonneg (hδ j) (l1VecNorm_nonneg _))]

/-- Smoothed Stiefel projection objective `‖A - A_{\mathrm{smooth}}‖_F^2`. -/
noncomputable def procrustesSmoothObj {d k : ℕ}
    (ASmooth A : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  ‖A - ASmooth‖ ^ 2

/-- Definitional expansion of `procrustesSmoothObj`. -/
theorem procrustesSmoothObj_def {d k : ℕ} (ASmooth A : Matrix (Fin d) (Fin k) ℝ) :
    procrustesSmoothObj ASmooth A = ‖A - ASmooth‖ ^ 2 := rfl

end Definitions

/-! ### 2. Row-Sum Equivalence, Formulation Bridges, Trace Reduction, and Metric Projection -/

section TraceAndMetricProjection

private lemma frobenius_real_inner_eq_trace_transpose_mul {m n : ℕ}
    (P Q : Matrix (Fin m) (Fin n) ℝ) :
    ⟪P, Q⟫_ℝ = Matrix.trace (Pᵀ * Q) := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul P Q

/-- **Matrix-form row-sum identity**: the squared Frobenius objective
`‖X - (X * B + R) * Aᵀ‖_F^2` equals the row-wise sum of squared Euclidean reconstruction
errors `\sum_{i=1}^n \|x_i - A (Bᵀ x_i + r_i)\|_2^2`. -/
theorem advPCAMatrixObj_eq_sum_row_sq {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin k) ℝ) (A : Matrix (Fin d) (Fin k) ℝ)
    (R : Matrix (Fin n) (Fin k) ℝ) :
    advPCAMatrixObj X B A R =
      ∑ i : Fin n, ∑ r : Fin d, (X i r - (A *ᵥ (Bᵀ *ᵥ X i + R i)) r) ^ 2 := by
  rw [advPCAMatrixObj_def, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← sq]
  congr 1
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Pi.add_apply, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_add_distrib]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- **Sample-sum bridge**: `advPCAMatrixObj X B A R` equals the sum over samples `i` of
`advPCASampleLoss (X i) A B (R i)`. -/
theorem advPCAMatrixObj_eq_sum_sampleLoss {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (B A : Matrix (Fin d) (Fin k) ℝ) (R : Matrix (Fin n) (Fin k) ℝ) :
    advPCAMatrixObj X B A R = ∑ i : Fin n, advPCASampleLoss (X i) A B (R i) := by
  rw [advPCAMatrixObj_eq_sum_row_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [advPCASampleLoss_def, l2VecNormSq_def]
  rfl

/-- At zero perturbation matrix `R = 0`, `advPCAMatrixObj X B A 0` coincides with the ordinary
PCA reconstruction objective `pcaObj X A B`. -/
theorem advPCAMatrixObj_zero_eq_pcaObj {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (B A : Matrix (Fin d) (Fin k) ℝ) :
    advPCAMatrixObj X B A 0 = pcaObj X A B := by
  rw [advPCAMatrixObj_eq_sum_sampleLoss, pcaObj_def]
  exact Finset.sum_congr rfl fun i _ ↦ advPCASampleLoss_zero (X i) A B

private lemma advPCAMaxMatrixPert_self_row_eq {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (B A : Matrix (Fin d) (Fin k) ℝ) (δ : Fin k → ℝ) (i : Fin n) :
    advPCAMaxMatrixPert X B A δ i =
      fun j : Fin k ↦
        posSign ((fun r ↦ B r j) ⬝ᵥ X i - (fun r ↦ A r j) ⬝ᵥ X i) *
          (δ j * l1VecNorm (fun r ↦ B r j)) := by
  ext j
  rw [advPCAMaxMatrixPert_apply]
  congr 2
  simp only [Matrix.mul_apply, Matrix.sub_apply, dotProduct, mul_sub, Finset.sum_sub_distrib]
  exact congrArg₂ Sub.sub (Finset.sum_congr rfl fun r _ ↦ mul_comm _ _)
    (Finset.sum_congr rfl fun r _ ↦ mul_comm _ _)

/-- Evaluating `advPCAMatrixObj` at the worst-case perturbation matrix
`advPCAMaxMatrixPert X B A δ` recovers `advPCAObj X δ A B` for any Stiefel decoder `A` and
nonnegative radii `δ`. -/
theorem advPCAMatrixObj_maxMatrixPert_self_eq_advPCAObj {n d k : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (B A : Matrix (Fin d) (Fin k) ℝ) (δ : Fin k → ℝ)
    (hA : A ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) (hδ : ∀ j, 0 ≤ δ j) :
    advPCAMatrixObj X B A (advPCAMaxMatrixPert X B A δ) = advPCAObj X δ A B := by
  have hAtA : Aᵀ * A = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hA)
  rw [advPCAMatrixObj_eq_sum_sampleLoss, advPCAObj_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [advPCAMaxMatrixPert_self_row_eq, advPCASampleLoss_optPert_eq (X i) δ A B hAtA,
    advPCASampleSupLoss_eq_closedForm (X i) δ A B hAtA hδ]

/-- **Matrix-form inner maximization equivalence**: for any Stiefel decoder `A` and nonnegative
radii `δ`, the supremum of `advPCAMatrixObj X B A R` over rowwise perturbations
`∀ i, R i ∈ latentHyperrectangle δ B` equals `advPCAObj X δ A B`. -/
theorem sSup_advPCAMatrixObj_eq_advPCAObj {n d k : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (B A : Matrix (Fin d) (Fin k) ℝ) (δ : Fin k → ℝ)
    (hA : A ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) (hδ : ∀ j, 0 ≤ δ j) :
    sSup {advPCAMatrixObj X B A R |
      (R : Matrix (Fin n) (Fin k) ℝ) (_ : ∀ i, R i ∈ latentHyperrectangle δ B)} =
      advPCAObj X δ A B := by
  have hAtA : Aᵀ * A = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hA)
  refine IsGreatest.csSup_eq ⟨⟨advPCAMaxMatrixPert X B A δ, fun i ↦ ?_,
    advPCAMatrixObj_maxMatrixPert_self_eq_advPCAObj X B A δ hA hδ⟩, ?_⟩
  · rw [mem_latentHyperrectangle_iff]
    exact fun j ↦ abs_advPCAMaxMatrixPert_le X B A hδ i j
  · rintro _ ⟨R, hR, rfl⟩
    rw [advPCAMatrixObj_eq_sum_sampleLoss, advPCAObj_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [advPCASampleSupLoss_eq_closedForm (X i) δ A B hAtA hδ]
    exact advPCASampleLoss_le_closedForm (X i) A B (hR i) hAtA

/-- **Optimal encoder coincidence for ordinary PCA**: for any orthonormal decoder matrix `A`
(`Aᵀ * A = 1`), the encoder `B = A` globally minimizes `pcaObj X A B` over `Set.univ`. -/
theorem isMinOn_pcaObj_B_self {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    {A : Matrix (Fin d) (Fin k) ℝ} (hA : Aᵀ * A = 1) :
    IsMinOn (fun B : Matrix (Fin d) (Fin k) ℝ ↦ pcaObj X A B) Set.univ A := by
  intro B _
  change pcaObj X A A ≤ pcaObj X A B
  have hB : pcaObj X A B = advPCAClosedFormObj X 0 A B := by
    rw [← advPCAObj_zero_eq_pcaObj X A B hA,
      advPCAObj_eq_closedFormObj X 0 A B hA (fun _ ↦ le_rfl)]
  rw [hB, advPCAClosedFormObj_eq_sum_col]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun j _ ↦ advPCAFixedAColObj_nonneg X _ 0 _)

/-- **Frobenius-to-trace identity on the Stiefel manifold**: whenever
`A ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)` (`Aᵀ * A = 1`),
`advPCAMatrixObj X B A R` equals
`‖X‖ ^ 2 + ‖X * B + R‖ ^ 2 - 2 * Matrix.trace (Aᵀ * (Xᵀ * (X * B + R)))`. -/
theorem advPCAMatrixObj_eq_trace_of_mem_stiefel {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin k) ℝ) {A : Matrix (Fin d) (Fin k) ℝ}
    (R : Matrix (Fin n) (Fin k) ℝ) (hA : A ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    advPCAMatrixObj X B A R =
      ‖X‖ ^ 2 + ‖X * B + R‖ ^ 2 - 2 * Matrix.trace (Aᵀ * (Xᵀ * (X * B + R))) := by
  set Y : Matrix (Fin n) (Fin k) ℝ := X * B + R
  have hAtA : Aᵀ * A = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hA)
  have hcross : ⟪X, Y * Aᵀ⟫_ℝ = Matrix.trace (Aᵀ * (Xᵀ * Y)) := by
    rw [frobenius_real_inner_eq_trace_transpose_mul, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (Xᵀ * Y) Aᵀ]
  have hquad : ‖Y * Aᵀ‖ ^ 2 = ‖Y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (Y * Aᵀ), ← real_inner_self_eq_norm_sq Y,
      frobenius_real_inner_eq_trace_transpose_mul, frobenius_real_inner_eq_trace_transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      Matrix.trace_mul_comm A (Yᵀ * (Y * Aᵀ))]
    simp only [Matrix.mul_assoc, hAtA, Matrix.mul_one]
  rw [advPCAMatrixObj_def, norm_sub_sq_real, hcross, hquad]
  ring

/-- **Equivalence with Stiefel Frobenius metric projection**: for any Stiefel matrix
`A ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)`, `A` globally minimizes `advPCAMatrixObj X B · R`
over `Matrix.stiefelMatrixSet (Fin d) (Fin k)` if and only if `A` belongs to the Frobenius
metric projection `NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin d) (Fin k))
(Xᵀ * (X * B + R))`. -/
theorem isMinOn_advPCAMatrixObj_iff_mem_metricProjSet {n d k : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (A : Matrix (Fin d) (Fin k) ℝ) (R : Matrix (Fin n) (Fin k) ℝ)
    (hA : A ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    IsMinOn (fun Z ↦ advPCAMatrixObj X B Z R) (Matrix.stiefelMatrixSet (Fin d) (Fin k)) A ↔
      A ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin d) (Fin k))
        (Xᵀ * (X * B + R)) := by
  set M : Matrix (Fin d) (Fin k) ℝ := Xᵀ * (X * B + R)
  rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨A, hA⟩, isMinOn_iff]
  refine ⟨fun hmin ↦ ⟨hA, fun Z hZ ↦ ?_⟩, fun ⟨_, hdist⟩ Z hZ ↦ ?_⟩
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Matrix.frobenius_dist_sq_eq_of_stiefelMatrixSet M hA,
      Matrix.frobenius_dist_sq_eq_of_stiefelMatrixSet M hZ]
    have hobj := hmin Z hZ
    rw [advPCAMatrixObj_eq_trace_of_mem_stiefel X B R hA,
      advPCAMatrixObj_eq_trace_of_mem_stiefel X B R hZ] at hobj
    linarith
  · have hsq : ‖M - A‖ ^ 2 ≤ ‖M - Z‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hdist Z hZ)
    rw [Matrix.frobenius_dist_sq_eq_of_stiefelMatrixSet M hA,
      Matrix.frobenius_dist_sq_eq_of_stiefelMatrixSet M hZ] at hsq
    rw [advPCAMatrixObj_eq_trace_of_mem_stiefel X B R hA,
      advPCAMatrixObj_eq_trace_of_mem_stiefel X B R hZ]
    linarith

/-- Full characterization of `NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin d) (Fin k))
(Xᵀ * (X * B + R))` via Stiefel membership and global optimality for `advPCAMatrixObj`. -/
theorem mem_metricProjSet_stiefelMatrixSet_iff_isMinOn {n d k : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (A : Matrix (Fin d) (Fin k) ℝ) (R : Matrix (Fin n) (Fin k) ℝ) :
    A ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin d) (Fin k))
        (Xᵀ * (X * B + R)) ↔
      A ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) ∧
        IsMinOn (fun Z ↦ advPCAMatrixObj X B Z R)
          (Matrix.stiefelMatrixSet (Fin d) (Fin k)) A :=
  ⟨fun h ↦ ⟨h.1, (isMinOn_advPCAMatrixObj_iff_mem_metricProjSet X B A R h.1).mpr h⟩,
    fun ⟨hA, hmin⟩ ↦ (isMinOn_advPCAMatrixObj_iff_mem_metricProjSet X B A R hA).mp hmin⟩

/-- Equivalence between minimizing `procrustesSmoothObj ASmooth` over
`Matrix.stiefelMatrixSet (Fin d) (Fin k)` and belonging to the Frobenius metric projection
of `ASmooth` onto `Matrix.stiefelMatrixSet (Fin d) (Fin k)`. -/
theorem isMinOn_procrustesSmoothObj_iff_mem_metricProjSet {d k : ℕ}
    (ASmooth A : Matrix (Fin d) (Fin k) ℝ)
    (hA : A ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    IsMinOn (procrustesSmoothObj ASmooth) (Matrix.stiefelMatrixSet (Fin d) (Fin k)) A ↔
      A ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin d) (Fin k)) ASmooth := by
  rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨A, hA⟩, isMinOn_iff]
  refine ⟨fun hmin ↦ ⟨hA, fun Z hZ ↦ ?_⟩, fun ⟨_, hdist⟩ Z hZ ↦ ?_⟩
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simpa only [procrustesSmoothObj_def, norm_sub_rev] using hmin Z hZ
  · have hsq : ‖ASmooth - A‖ ^ 2 ≤ ‖ASmooth - Z‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hdist Z hZ)
    simpa only [procrustesSmoothObj_def, norm_sub_rev] using hsq

end TraceAndMetricProjection

/-! ### 3. Leading-Column Thin SVD Extraction and Stiefel Projection -/

section FullSVDLeadingCols

/-- When `k ≤ d`, the leading `k` columns `D.U.submatrix id (Fin.castLE hkd)` of a full SVD
`D : Matrix.FullSVD d k` coincide with `(D.toThin.castRank (Nat.min_eq_right hkd)).U`. -/
theorem fullSVD_leadingCols_eq_toThin_castRank_U {d k : ℕ} (hkd : k ≤ d)
    (D : Matrix.FullSVD d k) :
    D.U.submatrix id (Fin.castLE hkd) =
      (D.toThin.castRank (Nat.min_eq_right hkd)).U := rfl

/-- When `k ≤ d`, the right orthogonal factor `D.V` of `D : Matrix.FullSVD d k` coincides with
`(D.toThin.castRank (Nat.min_eq_right hkd)).V`. -/
theorem fullSVD_V_eq_toThin_castRank_V {d k : ℕ} (hkd : k ≤ d) (D : Matrix.FullSVD d k) :
    D.V = (D.toThin.castRank (Nat.min_eq_right hkd)).V := rfl

/-- When `k ≤ d` and `D.IsFullSVD M`, the extracted thin factor `D.toThin.V` satisfies
`D.toThin.V * D.toThin.Vᵀ = 1`. -/
theorem fullSVD_toThin_V_mul_transpose {d k : ℕ} (hkd : k ≤ d) {D : Matrix.FullSVD d k}
    {M : Matrix (Fin d) (Fin k) ℝ} (hD : D.IsFullSVD M) :
    D.toThin.V * D.toThin.Vᵀ = 1 := by
  have hVorth : D.V ∈ Matrix.orthogonalGroup (Fin k) ℝ :=
    ((Matrix.FullSVD.isFullSVD_iff D M).mp hD).2.1
  have hVVt : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp hVorth
  ext i j
  rw [Matrix.mul_apply]
  have hsum :
      ∑ l : Fin (min d k), D.toThin.V i l * D.toThin.Vᵀ l j =
        ∑ l : Fin k, D.V i l * D.Vᵀ l j := by
    refine Fintype.sum_equiv (finCongr (Nat.min_eq_right hkd)) _ _ fun l ↦ ?_
    rfl
  rw [hsum, ← Matrix.mul_apply, hVVt]

/-- When `k ≤ d` and `D.IsFullSVD M`, `M` factors through the leading `k` columns of `D.U` as
`M = U_{1:k} * \mathrm{diag}(s) * D.Vᵀ`. -/
theorem fullSVD_eq_leadingCols_mul_diagonal_mul_transpose {d k : ℕ} (hkd : k ≤ d)
    {D : Matrix.FullSVD d k} {M : Matrix (Fin d) (Fin k) ℝ} (hD : D.IsFullSVD M) :
    M = D.U.submatrix id (Fin.castLE hkd) *
      Matrix.diagonal (D.toThin.castRank (Nat.min_eq_right hkd)).s * D.Vᵀ := by
  have hcast : (D.toThin.castRank (Nat.min_eq_right hkd)).IsCompactSVD M :=
    hD.toOrderedThinSVD.1.castRank (Nat.min_eq_right hkd)
  have heval : M = (D.toThin.castRank (Nat.min_eq_right hkd)).eval :=
    ((Matrix.CompactSVD.isCompactSVD_iff _ M).mp hcast).2.2.2
  rw [heval, Matrix.CompactSVD.eval_def, ← fullSVD_leadingCols_eq_toThin_castRank_U hkd D,
    ← fullSVD_V_eq_toThin_castRank_V hkd D]

/-- When `k ≤ d`, the product `D.U.submatrix id (Fin.castLE hkd) * D.Vᵀ` equals
`D.toThin.U * D.toThin.Vᵀ`. -/
theorem fullSVD_leadingCols_mul_transpose_eq_toThin {d k : ℕ} (hkd : k ≤ d)
    (D : Matrix.FullSVD d k) :
    D.U.submatrix id (Fin.castLE hkd) * D.Vᵀ = D.toThin.U * D.toThin.Vᵀ := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  symm
  refine Fintype.sum_equiv (finCongr (Nat.min_eq_right hkd)) _ _ fun l ↦ ?_
  rfl

/-- **Full-SVD Stiefel projection attainment**: for `k ≤ d` and any full SVD `D` of
`M : Matrix (Fin d) (Fin k) ℝ`, the product `U_{1:k} * D.Vᵀ` lies in
`NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin d) (Fin k)) M`. -/
theorem fullSVD_leadingCols_mul_transpose_mem_metricProjSet {d k : ℕ} (hkd : k ≤ d)
    {D : Matrix.FullSVD d k} {M : Matrix (Fin d) (Fin k) ℝ} (hD : D.IsFullSVD M) :
    D.U.submatrix id (Fin.castLE hkd) * D.Vᵀ ∈
      NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin d) (Fin k)) M := by
  obtain ⟨hU, hV, hs, heval⟩ :=
    (Matrix.CompactSVD.isCompactSVD_def D.toThin M).mp hD.toOrderedThinSVD.1
  have hM : M = D.toThin.U * Matrix.diagonal D.toThin.s * D.toThin.Vᵀ :=
    heval.trans (Matrix.CompactSVD.eval_def D.toThin)
  rw [fullSVD_leadingCols_mul_transpose_eq_toThin hkd D]
  exact Matrix.mul_transpose_mem_metricProjSet_stiefelMatrixSet hU hV
    (fullSVD_toThin_V_mul_transpose hkd hD) hs hM

/-- For `k ≤ d` and any full SVD `D` of `M : Matrix (Fin d) (Fin k) ℝ`, `U_{1:k} * D.Vᵀ`
belongs to `Matrix.stiefelMatrixSet (Fin d) (Fin k)`. -/
theorem fullSVD_leadingCols_mul_transpose_mem_stiefel {d k : ℕ} (hkd : k ≤ d)
    {D : Matrix.FullSVD d k} {M : Matrix (Fin d) (Fin k) ℝ} (hD : D.IsFullSVD M) :
    D.U.submatrix id (Fin.castLE hkd) * D.Vᵀ ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) :=
  (fullSVD_leadingCols_mul_transpose_mem_metricProjSet hkd hD).1

/-- **Von Neumann trace bound along a full SVD**: for any full SVD `D.IsFullSVD M`, every
`A ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)` satisfies `\mathrm{tr}(M Aᵀ) \le \sum_i D.s_i`. -/
theorem trace_mul_transpose_le_sum_of_fullSVD {d k : ℕ}
    {D : Matrix.FullSVD d k} {M A : Matrix (Fin d) (Fin k) ℝ} (hD : D.IsFullSVD M)
    (hA : A ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    Matrix.trace (M * Aᵀ) ≤ ∑ i : Fin (min d k), D.s i := by
  obtain ⟨hU, hV, hs, heval⟩ :=
    (Matrix.CompactSVD.isCompactSVD_def D.toThin M).mp hD.toOrderedThinSVD.1
  have hM : M = D.toThin.U * Matrix.diagonal D.toThin.s * D.toThin.Vᵀ :=
    heval.trans (Matrix.CompactSVD.eval_def D.toThin)
  rw [Matrix.trace_mul_comm M Aᵀ]
  exact Matrix.trace_transpose_mul_le_sum_of_thinSVD hU hV hs hM hA

/-- **Von Neumann trace equality at the SVD Procrustes point**: for `k ≤ d` and `D.IsFullSVD M`,
`\widehat{A} = U_{1:k} D.Vᵀ` achieves `\mathrm{tr}(M \widehat{A}ᵀ) = \sum_i D.s_i`. -/
theorem trace_mul_transpose_leadingCols_eq_sum {d k : ℕ} (hkd : k ≤ d)
    {D : Matrix.FullSVD d k} {M : Matrix (Fin d) (Fin k) ℝ} (hD : D.IsFullSVD M) :
    Matrix.trace (M * (D.U.submatrix id (Fin.castLE hkd) * D.Vᵀ)ᵀ) =
      ∑ i : Fin (min d k), D.s i := by
  obtain ⟨hU, hV, _, heval⟩ :=
    (Matrix.CompactSVD.isCompactSVD_def D.toThin M).mp hD.toOrderedThinSVD.1
  have hUtU : D.toThin.Uᵀ * D.toThin.U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  have hVtV : D.toThin.Vᵀ * D.toThin.V = 1 := Matrix.isOrthonormalCols_iff.mp hV
  have hM : M = D.toThin.U * Matrix.diagonal D.toThin.s * D.toThin.Vᵀ :=
    heval.trans (Matrix.CompactSVD.eval_def D.toThin)
  rw [fullSVD_leadingCols_mul_transpose_eq_toThin hkd D, Matrix.transpose_mul,
    Matrix.transpose_transpose, hM]
  calc
    (D.toThin.U * Matrix.diagonal D.toThin.s * D.toThin.Vᵀ *
        (D.toThin.V * D.toThin.Uᵀ)).trace
        = ((D.toThin.U * Matrix.diagonal D.toThin.s * (D.toThin.Vᵀ * D.toThin.V)) *
            D.toThin.Uᵀ).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((D.toThin.U * Matrix.diagonal D.toThin.s) * D.toThin.Uᵀ).trace := by
          rw [hVtV, Matrix.mul_one]
    _ = (D.toThin.Uᵀ * (D.toThin.U * Matrix.diagonal D.toThin.s)).trace :=
          Matrix.trace_mul_comm _ D.toThin.Uᵀ
    _ = (Matrix.diagonal D.toThin.s).trace := by
          rw [← Matrix.mul_assoc, hUtU, Matrix.one_mul]
    _ = ∑ i : Fin (min d k), D.s i := Matrix.trace_diagonal D.toThin.s

end FullSVDLeadingCols

/-! ### 4. Closed-Form Procrustes Decoder Update and Smoothed Stiefel Projection -/

section ProcrustesAndSmoothing

/-- The real `d × k` Stiefel set `Matrix.stiefelMatrixSet (Fin d) (Fin k)` is nonempty
if and only if `k ≤ d`. -/
theorem stiefelMatrixSet_fin_nonempty_iff {d k : ℕ} :
    (Matrix.stiefelMatrixSet (Fin d) (Fin k)).Nonempty ↔ k ≤ d := by
  simpa only [Fintype.card_fin] using Matrix.stiefelMatrixSet_nonempty_iff (Fin d) (Fin k)

/-- **Closed-form Procrustes decoder update**: for `k ≤ d`, let
`\widehat{R} = \mathrm{advPCAMaxMatrixPert}\, X\, B\, \bar{A}\, \delta` and let `D` be any full SVD
of `Xᵀ * (X * B + \widehat{R})`. Then `\widehat{A} = U_{1:k} Vᵀ` lies in
`Matrix.stiefelMatrixSet (Fin d) (Fin k)` and globally minimizes
`advPCAMatrixObj X B · \widehat{R}` over `Matrix.stiefelMatrixSet (Fin d) (Fin k)`. -/
theorem advPCA_procrustes_minimizer {n d k : ℕ} (hkd : k ≤ d)
    (X : Matrix (Fin n) (Fin d) ℝ) (B Abar : Matrix (Fin d) (Fin k) ℝ) (δ : Fin k → ℝ)
    {D : Matrix.FullSVD d k}
    (hD : D.IsFullSVD (Xᵀ * (X * B + advPCAMaxMatrixPert X B Abar δ))) :
    let AHat := D.U.submatrix id (Fin.castLE hkd) * D.Vᵀ
    AHat ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) ∧
      IsMinOn (fun A ↦ advPCAMatrixObj X B A (advPCAMaxMatrixPert X B Abar δ))
        (Matrix.stiefelMatrixSet (Fin d) (Fin k)) AHat := by
  intro AHat
  have hproj := fullSVD_leadingCols_mul_transpose_mem_metricProjSet hkd hD
  exact ⟨hproj.1,
    (isMinOn_advPCAMatrixObj_iff_mem_metricProjSet X B AHat
      (advPCAMaxMatrixPert X B Abar δ) hproj.1).mpr hproj⟩

/-- Variant of `advPCA_procrustes_minimizer` parameterized directly by nonemptiness
of `Matrix.stiefelMatrixSet (Fin d) (Fin k)`. -/
theorem advPCA_procrustes_minimizer_of_nonempty {n d k : ℕ}
    (hne : (Matrix.stiefelMatrixSet (Fin d) (Fin k)).Nonempty)
    (X : Matrix (Fin n) (Fin d) ℝ) (B Abar : Matrix (Fin d) (Fin k) ℝ) (δ : Fin k → ℝ)
    {D : Matrix.FullSVD d k}
    (hD : D.IsFullSVD (Xᵀ * (X * B + advPCAMaxMatrixPert X B Abar δ))) :
    let AHat :=
      D.U.submatrix id (Fin.castLE (stiefelMatrixSet_fin_nonempty_iff.mp hne)) * D.Vᵀ
    AHat ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) ∧
      IsMinOn (fun A ↦ advPCAMatrixObj X B A (advPCAMaxMatrixPert X B Abar δ))
        (Matrix.stiefelMatrixSet (Fin d) (Fin k)) AHat :=
  advPCA_procrustes_minimizer (stiefelMatrixSet_fin_nonempty_iff.mp hne) X B Abar δ hD

/-- **Trace maximization characterization of the Procrustes decoder update**: under the
hypotheses of `advPCA_procrustes_minimizer`, `\widehat{A} = U_{1:k} Vᵀ` globally maximizes
`A ↦ \mathrm{tr}(Xᵀ (X B + \widehat{R}) Aᵀ)` over `Matrix.stiefelMatrixSet (Fin d) (Fin k)`. -/
theorem advPCA_procrustes_max_trace {n d k : ℕ} (hkd : k ≤ d)
    (X : Matrix (Fin n) (Fin d) ℝ) (B Abar : Matrix (Fin d) (Fin k) ℝ) (δ : Fin k → ℝ)
    {D : Matrix.FullSVD d k}
    (hD : D.IsFullSVD (Xᵀ * (X * B + advPCAMaxMatrixPert X B Abar δ))) :
    IsMaxOn (fun A ↦ Matrix.trace (Xᵀ * (X * B + advPCAMaxMatrixPert X B Abar δ) * Aᵀ))
      (Matrix.stiefelMatrixSet (Fin d) (Fin k))
      (D.U.submatrix id (Fin.castLE hkd) * D.Vᵀ) := by
  rw [isMaxOn_iff]
  intro A hA
  exact (trace_mul_transpose_le_sum_of_fullSVD hD hA).trans_eq
    (trace_mul_transpose_leadingCols_eq_sum hkd hD).symm

/-- **Unconditional existence of an optimal Procrustes decoder update**: whenever `k ≤ d`,
there exists `\widehat{A} ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)` that simultaneously
minimizes `advPCAMatrixObj X B · \widehat{R}` and maximizes
`\mathrm{tr}(Xᵀ (X B + \widehat{R}) ·ᵀ)` over `Matrix.stiefelMatrixSet (Fin d) (Fin k)`. -/
theorem advPCA_procrustes_exists_minimizer {n d k : ℕ} (hkd : k ≤ d)
    (X : Matrix (Fin n) (Fin d) ℝ) (B Abar : Matrix (Fin d) (Fin k) ℝ) (δ : Fin k → ℝ) :
    ∃ AHat ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k),
      IsMinOn (fun A ↦ advPCAMatrixObj X B A (advPCAMaxMatrixPert X B Abar δ))
        (Matrix.stiefelMatrixSet (Fin d) (Fin k)) AHat ∧
      IsMaxOn (fun A ↦ Matrix.trace (Xᵀ * (X * B + advPCAMaxMatrixPert X B Abar δ) * Aᵀ))
        (Matrix.stiefelMatrixSet (Fin d) (Fin k)) AHat := by
  obtain ⟨D, hD⟩ :=
    Matrix.exists_fullSVD (Xᵀ * (X * B + advPCAMaxMatrixPert X B Abar δ))
  obtain ⟨hmem, hmin⟩ := advPCA_procrustes_minimizer hkd X B Abar δ hD
  exact ⟨_, hmem, hmin, advPCA_procrustes_max_trace hkd X B Abar δ hD⟩

/-- **Smoothed Stiefel projection**: for `k ≤ d` and any full SVD `D` of
`ASmooth : Matrix (Fin d) (Fin k) ℝ`, `\widehat{A} = U_{1:k} Vᵀ` lies in
`Matrix.stiefelMatrixSet (Fin d) (Fin k)` and globally minimizes
`procrustesSmoothObj ASmooth` over `Matrix.stiefelMatrixSet (Fin d) (Fin k)`. -/
theorem smoothed_stiefel_projection {d k : ℕ} (hkd : k ≤ d)
    (ASmooth : Matrix (Fin d) (Fin k) ℝ) {D : Matrix.FullSVD d k}
    (hD : D.IsFullSVD ASmooth) :
    let AHat := D.U.submatrix id (Fin.castLE hkd) * D.Vᵀ
    AHat ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) ∧
      IsMinOn (procrustesSmoothObj ASmooth)
        (Matrix.stiefelMatrixSet (Fin d) (Fin k)) AHat := by
  intro AHat
  have hproj := fullSVD_leadingCols_mul_transpose_mem_metricProjSet hkd hD
  exact ⟨hproj.1,
    (isMinOn_procrustesSmoothObj_iff_mem_metricProjSet ASmooth AHat hproj.1).mpr hproj⟩

/-- **Damped orthogonal update step**: for `k ≤ d`, smoothing weight `ε : ℝ`, current iterate
`A`, and Procrustes update `AUpd`, projecting `A_{\mathrm{smooth}} = ε • A + (1 - ε) • AUpd`
via a full SVD `D` yields a Stiefel matrix minimizing `procrustesSmoothObj A_{\mathrm{smooth}}`. -/
theorem smoothed_stiefel_projection_step {d k : ℕ} (hkd : k ≤ d) (ε : ℝ)
    (A AUpd : Matrix (Fin d) (Fin k) ℝ) {D : Matrix.FullSVD d k}
    (hD : D.IsFullSVD (ε • A + (1 - ε) • AUpd)) :
    let AHat := D.U.submatrix id (Fin.castLE hkd) * D.Vᵀ
    AHat ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) ∧
      IsMinOn (procrustesSmoothObj (ε • A + (1 - ε) • AUpd))
        (Matrix.stiefelMatrixSet (Fin d) (Fin k)) AHat :=
  smoothed_stiefel_projection hkd (ε • A + (1 - ε) • AUpd) hD

/-- Unconditional existence of a smoothed Stiefel projection for
`A_{\mathrm{smooth}} = ε • A + (1 - ε) • A_{\mathrm{upd}}` whenever `k ≤ d`. -/
theorem exists_smoothed_stiefel_projection {d k : ℕ} (hkd : k ≤ d) (ε : ℝ)
    (A AUpd : Matrix (Fin d) (Fin k) ℝ) :
    ∃ AHat ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k),
      IsMinOn (procrustesSmoothObj (ε • A + (1 - ε) • AUpd))
        (Matrix.stiefelMatrixSet (Fin d) (Fin k)) AHat := by
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD (ε • A + (1 - ε) • AUpd)
  obtain ⟨hmem, hmin⟩ := smoothed_stiefel_projection_step hkd ε A AUpd hD
  exact ⟨_, hmem, hmin⟩

end ProcrustesAndSmoothing

/-! ### 5. Nontrivial Intended-Domain Witnesses -/

section Witnesses

/-- **Nontrivial intended-domain witness**: explicit `(n, d, k) = (4, 3, 2)` instance with
nonzero data matrix `X`, nonzero encoder `B`, Stiefel previous iterate `\bar{A}`, strictly
positive radii `δ`, nonzero worst-case perturbation `\widehat{R}`, and an explicit Stiefel
minimizer `\widehat{A} ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2)` globally minimizing
`advPCAMatrixObj X B · \widehat{R}` and maximizing `\mathrm{tr}(Xᵀ (X B + \widehat{R}) ·ᵀ)`. -/
theorem exists_nontrivial_prop2_witness :
    ∃ (X : Matrix (Fin 4) (Fin 3) ℝ) (B Abar : Matrix (Fin 3) (Fin 2) ℝ)
      (δ : Fin 2 → ℝ) (AHat : Matrix (Fin 3) (Fin 2) ℝ),
      X ≠ 0 ∧ B ≠ 0 ∧ Abar ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) ∧
      (∀ j, 0 < δ j) ∧ advPCAMaxMatrixPert X B Abar δ ≠ 0 ∧
      AHat ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) ∧
      IsMinOn (fun A ↦ advPCAMatrixObj X B A (advPCAMaxMatrixPert X B Abar δ))
        (Matrix.stiefelMatrixSet (Fin 3) (Fin 2)) AHat ∧
      IsMaxOn (fun A ↦ Matrix.trace (Xᵀ * (X * B + advPCAMaxMatrixPert X B Abar δ) * Aᵀ))
        (Matrix.stiefelMatrixSet (Fin 3) (Fin 2)) AHat := by
  let X : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then 3 else 0)
    else if i.1 = 1 then (if j.1 = 1 then 2 else 0)
    else if i.1 = 2 then (if j.1 = 2 then 1 else 0)
    else (if j.1 = 2 then -1 else 0)
  let B : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if j.1 = 0 then
      (if i.1 = 0 then (7 : ℝ) / 25 else if i.1 = 1 then -((7 : ℝ) / 25) else -((14 : ℝ) / 25))
    else
      (if i.1 = 0 then (3 : ℝ) / 25 else if i.1 = 1 then (6 : ℝ) / 25 else -((9 : ℝ) / 25))
  let Abar : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if j.1 = 0 then
      (if i.1 = 0 then (12 : ℝ) / 25 else if i.1 = 1 then -((15 : ℝ) / 25) else -((16 : ℝ) / 25))
    else
      (if i.1 = 0 then (9 : ℝ) / 25 else if i.1 = 1 then (20 : ℝ) / 25 else -((12 : ℝ) / 25))
  let δ : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  let M : Matrix (Fin 3) (Fin 2) ℝ := Xᵀ * (X * B + advPCAMaxMatrixPert X B Abar δ)
  let s : Fin (min 3 2) → ℝ := fun j ↦ if j.1 = 0 then (21 : ℝ) / 25 else (6 : ℝ) / 25
  let D : Matrix.FullSVD 3 2 := ⟨1, s, 1⟩
  have hX0 : X ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [X] at h00
  have hB0 : B ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [B] at h00
  have hAbar : Abar ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Abar, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hδ : ∀ j, 0 < δ j := fun _ ↦ by norm_num
  have hR0 : advPCAMaxMatrixPert X B Abar δ ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [advPCAMaxMatrixPert_apply, posSign_def, l1VecNorm_def, Matrix.zero_apply,
      Fin.sum_univ_three] at h00
    have hmul : (X * (B - Abar)) 0 0 = -((15 : ℝ) / 25) := by
      simp [X, B, Abar, Matrix.mul_apply]
      norm_num
    rw [hmul] at h00
    norm_num [B, δ] at h00
  have hM : M = D.eval := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, D, s, X, B, Abar, δ, advPCAMaxMatrixPert_apply, posSign_def, PiLp.norm_eq_of_L1,
        Real.norm_eq_abs, Matrix.FullSVD.eval_def, Matrix.FullSVD.sigmaMatrix_apply,
        Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four] <;> norm_num
  have hD : D.IsFullSVD M := by
    refine (Matrix.FullSVD.isFullSVD_iff D M).mpr
      ⟨OneMemClass.one_mem _, OneMemClass.one_mem _, fun j ↦ ?_, fun i j hij ↦ ?_, hM⟩
    · fin_cases j <;> simp [D, s] <;> norm_num
    · fin_cases i <;> fin_cases j <;> simp [D, s] at hij ⊢
      norm_num
  have h23 : (2 : ℕ) ≤ 3 := by decide
  obtain ⟨hmem, hmin⟩ := advPCA_procrustes_minimizer h23 X B Abar δ hD
  exact ⟨X, B, Abar, δ, _, hX0, hB0, hAbar, hδ, hR0, hmem, hmin,
    advPCA_procrustes_max_trace h23 X B Abar δ hD⟩

/-- Intended-domain witness for damped Stiefel smoothing: taking `A` and `AUpd` in
`Matrix.stiefelMatrixSet (Fin 2) (Fin 1)` with weight `ε = 1 / 2` produces a linear combination
`A_{\mathrm{smooth}} = (1 / 2) • A + (1 - 1 / 2) • AUpd` outside
`Matrix.stiefelMatrixSet (Fin 2) (Fin 1)`, while its Stiefel projection lies in
`Matrix.stiefelMatrixSet (Fin 2) (Fin 1)` and minimizes `procrustesSmoothObj`. -/
theorem exists_smoothed_step_off_manifold_witness :
    ∃ (A AUpd : Matrix (Fin 2) (Fin 1) ℝ),
      A ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
      AUpd ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
      ((1 / 2 : ℝ) • A + (1 - 1 / 2 : ℝ) • AUpd) ∉
        Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
      ∃ AHat ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1),
        IsMinOn (procrustesSmoothObj ((1 / 2 : ℝ) • A + (1 - 1 / 2 : ℝ) • AUpd))
          (Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) AHat := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
  let AUpd : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 1 then 1 else 0
  have hA : A ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [A, Matrix.mul_apply]
  have hAUpd : AUpd ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [AUpd, Matrix.mul_apply]
  have hoff :
      ((1 / 2 : ℝ) • A + (1 - 1 / 2 : ℝ) • AUpd) ∉
        Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [A, AUpd, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] at h00
    norm_num at h00
  exact ⟨A, AUpd, hA, hAUpd, hoff,
    exists_smoothed_stiefel_projection (by decide : 1 ≤ 2) (1 / 2) A AUpd⟩

end Witnesses

end Papers.arxiv_2606_03553
