module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theophilus Amaefuna, Hitesh Vaidya,
   Anshuman Chhabra, Ankur Mali, "Curvature-Weighted Capacity Allocation: A Minimum Description
   Length Framework for Layer-Adaptive Large Language Model Optimization", arXiv:2603.00910
   (v3), https://arxiv.org/abs/2603.00910. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2603_00910.CapacityAllocation
public import Papers.arxiv_2603_00910.CurvatureGain
public import Papers.arxiv_2603_00910.LayerPruning

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Layer Non-Diagonal Quadratic Benchmark Witness

End-to-end, non-degenerate multi-layer intended-domain instantiation from Amaefuna, Vaidya,
Chhabra, and Mali (`arXiv:2603.00910v3`, `camera_ready.tex`) connecting curvature-adjusted layer
gains (`CurvatureGain`), curvature-weighted water-filling capacity allocation
(`CapacityAllocation`), and curvature-protected layer pruning (`LayerPruning`) on a 4-parameter,
2-layer quadratic empirical risk landscape with non-diagonal positive-definite Hessian blocks.

## Main declarations

- **Empirical risk landscape**: `benchmarkPartition`, `benchmarkBlock0`, `benchmarkBlock1`,
  `benchmarkHessian`, `benchmarkHessian_isHermitian`, `benchmarkHessian_posDef`,
  `benchmarkHessian_nonDiag`, `benchmarkGrad`, `benchmarkRisk`, `benchmarkSampleLoss`,
  `empiricalRisk_benchmarkSampleLoss_eq`, `benchmarkTheta`, `benchmarkTheta_ne_zero`.
- **Gradient and Hessian verification**: `benchmarkHessianCLM`, `gradient_benchmarkRisk`,
  `gradHessian_benchmarkRisk`, `hessianMatrix_gradHessian_benchmarkRisk`, and
  `benchmarkRisk_grad_and_hessian`.
- **Tikhonov surrogates, layer gains, and validity**: `benchmarkSurrogate0`,
  `benchmarkSurrogate0Inv`, `benchmarkSurrogate1`, `benchmarkSurrogate1Inv`,
  `layerHessian_benchmark_zero`, `layerHessian_benchmark_one`,
  `layerSurrogateAt_benchmark_zero`, `layerSurrogateAt_benchmark_one`,
  `benchmarkSurrogate0_inv`, `benchmarkSurrogate1_inv`,
  `benchmarkSurrogate0_posDef`, `benchmarkSurrogate1_posDef`,
  `layerGradAt_benchmark_zero`, `layerGradAt_benchmark_one`,
  `regLayerStep_benchmark_zero`, `regLayerStep_benchmark_one`,
  `layerGain_benchmark_zero`, `layerGain_benchmark_one`,
  `benchmark_layer_gains`, and `benchmark_surrogate_ranking_preserved`.
- **Normalized curvature quality scores**: `benchmarkGains`, `benchmarkGains_zero`,
  `benchmarkGains_one`, `benchmarkQualityScores`, `benchmarkQualityScores_zero`,
  `benchmarkQualityScores_one`, `benchmark_quality_scores`.
- **Capacity allocation witness**: `benchmark_capacity_allocation`.
- **Layer pruning witnesses**: `benchmark_layer_pruning`, `benchmark_layer_pruning_capped`,
  `benchmark_layer_pruning_boundary`, and `benchmark_end_to_end_pipeline`.
- **Block-diagonal influence decomposition**: `inv_sum_selectMatrix_mul_block`,
  `sampleInfluence_eq_sum_layerInfluence_of_posDef_blocks`, and
  `benchmark_sampleInfluence_eq_sum_layerInfluence`.

## Source correspondence

- `camera_ready.tex` (`arXiv:2603.00910v3`):
  - Section 2.1–2.2 and Appendix B.3: `benchmarkPartition`,
    `benchmarkHessian`, `benchmarkRisk`, `benchmarkRisk_grad_and_hessian`,
    `benchmark_layer_gains`, `benchmark_surrogate_ranking_preserved`,
    `benchmark_sampleInfluence_eq_sum_layerInfluence`.
  - Section 2.3 and Section 3.1 (Allocation): `benchmarkQualityScores`,
    `benchmark_quality_scores`, `benchmark_capacity_allocation`.
  - Section 3.1 and Section 3.4 (Pruning): `benchmark_layer_pruning`,
    `benchmark_layer_pruning_capped` (Gemma-7B 50% sparsity cap `ρ_max = 11 / 20`),
    `benchmark_layer_pruning_boundary`, `benchmark_end_to_end_pipeline`.

## Formalization notes

None.
-/

public section

open Filter Matrix Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2603_00910

/-! ### Four-Parameter Two-Layer Non-Diagonal Quadratic Empirical Risk Landscape -/

section Landscape

/-- Canonical two-layer block partition of `Fin 4` into two blocks of dimension `2`. -/
abbrev benchmarkPartition : LayerPartition 4 2 :=
  LayerPartition.ofTwo 2 2

/-- Non-diagonal symmetric positive-definite `2 × 2` Hessian block for layer `0`. -/
def benchmarkBlock0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, 1], ![1, 2]]

/-- Non-diagonal symmetric positive-definite `2 × 2` Hessian block for layer `1`. -/
def benchmarkBlock1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![4, 1], ![1, 4]]

/-- Block-diagonal `4 × 4` symmetric positive-definite Hessian with non-diagonal `2 × 2` layer
blocks `![![2, 1], ![1, 2]]` and `![![4, 1], ![1, 4]]`. -/
def benchmarkHessian : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![2, 1, 0, 0], ![1, 2, 0, 0], ![0, 0, 4, 1], ![0, 0, 1, 4]]

/-- Linear gradient term `![3, 0, 5, 0]` of the benchmark quadratic empirical risk. -/
def benchmarkGrad : Fin 4 → ℝ :=
  ![3, 0, 5, 0]

/-- Four-parameter quadratic empirical risk `θ ↦ benchmarkGrad ⬝ᵥ θ + (1 / 2) * (θ ⬝ᵥ H *ᵥ θ)`. -/
noncomputable def benchmarkRisk (θ : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  dotProduct benchmarkGrad (WithLp.ofLp θ) +
    (1 / 2 : ℝ) * dotProduct (WithLp.ofLp θ) (benchmarkHessian *ᵥ WithLp.ofLp θ)

/-- Two-sample per-sample loss whose uniform empirical average over `Fin 2` equals
`benchmarkRisk`. -/
noncomputable def benchmarkSampleLoss (i : Fin 2) (θ : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  if i = 0 then
    dotProduct ![4, -1, 6, -1] (WithLp.ofLp θ) +
      (1 / 2 : ℝ) * dotProduct (WithLp.ofLp θ) (benchmarkHessian *ᵥ WithLp.ofLp θ)
  else
    dotProduct ![2, 1, 4, 1] (WithLp.ofLp θ) +
      (1 / 2 : ℝ) * dotProduct (WithLp.ofLp θ) (benchmarkHessian *ᵥ WithLp.ofLp θ)

/-- Nonzero evaluation point `θ₀ = (1, 4, 1, -2)` in `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def benchmarkTheta : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1, 4, 1, -2]

/-- The evaluation point `benchmarkTheta` is nonzero. -/
theorem benchmarkTheta_ne_zero : benchmarkTheta ≠ 0 := by
  intro h
  have h0 : benchmarkTheta 0 = (0 : EuclideanSpace ℝ (Fin 4)) 0 := congrArg (fun v ↦ v 0) h
  norm_num [benchmarkTheta] at h0

/-- The empirical risk of `benchmarkSampleLoss` over `Finset.univ : Finset (Fin 2)` coincides
with `benchmarkRisk`. -/
theorem empiricalRisk_benchmarkSampleLoss_eq (θ : EuclideanSpace ℝ (Fin 4)) :
    empiricalRisk benchmarkSampleLoss Finset.univ θ = benchmarkRisk θ := by
  rw [empiricalRisk_def, Fin.sum_univ_two]
  simp [benchmarkSampleLoss, benchmarkRisk, dotProduct, Fin.sum_univ_four, benchmarkGrad]
  ring

/-- Symmetry of `benchmarkHessian`. -/
theorem benchmarkHessian_isHermitian : benchmarkHessian.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Quadratic-form expansion of `benchmarkHessian` as a sum of squares. -/
private lemma dotProduct_mulVec_benchmarkHessian (v : Fin 4 → ℝ) :
    dotProduct v (benchmarkHessian *ᵥ v) =
      (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 +
        (v 2 + v 3) ^ 2 + 3 * v 2 ^ 2 + 3 * v 3 ^ 2 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, benchmarkHessian]
  ring

/-- Positive definiteness of `benchmarkHessian`. -/
theorem benchmarkHessian_posDef : benchmarkHessian.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨benchmarkHessian_isHermitian, fun v hv ↦ ?_⟩
  simp only [star_trivial, dotProduct_mulVec_benchmarkHessian]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext fun i ↦ by fin_cases i <;> tauto)
  rcases hne with h0 | h1 | h2 | h3
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 0 + v 1), sq_nonneg (v 1),
      sq_nonneg (v 2 + v 3), sq_nonneg (v 2), sq_nonneg (v 3)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0 + v 1), sq_nonneg (v 0),
      sq_nonneg (v 2 + v 3), sq_nonneg (v 2), sq_nonneg (v 3)]
  · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (v 0 + v 1), sq_nonneg (v 0),
      sq_nonneg (v 1), sq_nonneg (v 2 + v 3), sq_nonneg (v 3)]
  · nlinarith [sq_pos_of_ne_zero h3, sq_nonneg (v 0 + v 1), sq_nonneg (v 0),
      sq_nonneg (v 1), sq_nonneg (v 2 + v 3), sq_nonneg (v 2)]

/-- `benchmarkHessian` is non-diagonal and has nonzero off-diagonal entries in both layer
blocks. -/
theorem benchmarkHessian_nonDiag :
    benchmarkHessian 0 1 ≠ 0 ∧ benchmarkHessian 2 3 ≠ 0 ∧ ¬ benchmarkHessian.IsDiag := by
  refine ⟨by norm_num [benchmarkHessian], by norm_num [benchmarkHessian], fun hdiag ↦ ?_⟩
  have h01 : benchmarkHessian 0 1 = 0 := hdiag (by decide : (0 : Fin 4) ≠ 1)
  norm_num [benchmarkHessian] at h01

end Landscape

/-! ### Exact Gradient and Hessian at `benchmarkTheta` -/

section GradientAndHessian

/-- Continuous linear operator on `EuclideanSpace ℝ (Fin 4)` induced by `benchmarkHessian`. -/
noncomputable def benchmarkHessianCLM :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin benchmarkHessian)

private lemma benchmarkHessianCLM_apply (v : EuclideanSpace ℝ (Fin 4)) :
    benchmarkHessianCLM v = WithLp.toLp 2 (benchmarkHessian *ᵥ WithLp.ofLp v) :=
  rfl

private lemma isSymmetric_benchmarkHessianCLM :
    (benchmarkHessianCLM : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 4)).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr benchmarkHessian_isHermitian

private lemma benchmarkRisk_eq_quadraticModel (θ : EuclideanSpace ℝ (Fin 4)) :
    benchmarkRisk θ =
      Optimization.quadraticModel 0 (WithLp.toLp 2 benchmarkGrad) benchmarkHessianCLM 0 θ := by
  rw [Optimization.quadraticModel_def, sub_zero, zero_add, PiLp.inner_apply, PiLp.inner_apply]
  simp only [benchmarkRisk, benchmarkHessianCLM_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Exact gradient of `benchmarkRisk` at any `θ : EuclideanSpace ℝ (Fin 4)`. -/
theorem gradient_benchmarkRisk (θ : EuclideanSpace ℝ (Fin 4)) :
    gradient benchmarkRisk θ =
      WithLp.toLp 2 (benchmarkGrad + benchmarkHessian *ᵥ WithLp.ofLp θ) := by
  have hfn : benchmarkRisk =
      Optimization.quadraticModel 0 (WithLp.toLp 2 benchmarkGrad) benchmarkHessianCLM 0 :=
    funext benchmarkRisk_eq_quadraticModel
  rw [hfn, Optimization.gradient_quadraticModel 0 (WithLp.toLp 2 benchmarkGrad)
    isSymmetric_benchmarkHessianCLM 0 θ, sub_zero]
  rfl

/-- Exact gradient Hessian operator of `benchmarkRisk` at any `θ : EuclideanSpace ℝ (Fin 4)`. -/
theorem gradHessian_benchmarkRisk (θ : EuclideanSpace ℝ (Fin 4)) :
    Optimization.gradHessian benchmarkRisk θ = benchmarkHessianCLM := by
  have hfn : benchmarkRisk =
      Optimization.quadraticModel 0 (WithLp.toLp 2 benchmarkGrad) benchmarkHessianCLM 0 :=
    funext benchmarkRisk_eq_quadraticModel
  rw [hfn, Optimization.gradHessian_quadraticModel 0 (WithLp.toLp 2 benchmarkGrad)
    isSymmetric_benchmarkHessianCLM 0 θ]

/-- Matrix representation of `Optimization.gradHessian benchmarkRisk θ` equals
`benchmarkHessian`. -/
theorem hessianMatrix_gradHessian_benchmarkRisk (θ : EuclideanSpace ℝ (Fin 4)) :
    hessianMatrix (Optimization.gradHessian benchmarkRisk θ) = benchmarkHessian := by
  rw [gradHessian_benchmarkRisk, benchmarkHessianCLM, hessianMatrix_toContinuousLinearMap]

/-- Gradient and gradient Hessian verification at the nonzero parameter vector
`benchmarkTheta = (1, 4, 1, -2)`: `gradient benchmarkRisk benchmarkTheta = (9, 9, 7, -7)`,
`Optimization.gradHessian benchmarkRisk benchmarkTheta` has matrix `benchmarkHessian`, and
its off-diagonal entries `(0, 1)` and `(2, 3)` are nonzero. -/
theorem benchmarkRisk_grad_and_hessian :
    benchmarkTheta ≠ 0 ∧
      gradient benchmarkRisk benchmarkTheta = WithLp.toLp 2 ![9, 9, 7, -7] ∧
      hessianMatrix (Optimization.gradHessian benchmarkRisk benchmarkTheta) = benchmarkHessian ∧
      hessianMatrix (Optimization.gradHessian benchmarkRisk benchmarkTheta) 0 1 ≠ 0 ∧
      hessianMatrix (Optimization.gradHessian benchmarkRisk benchmarkTheta) 2 3 ≠ 0 ∧
      ¬ (hessianMatrix (Optimization.gradHessian benchmarkRisk benchmarkTheta)).IsDiag := by
  refine ⟨benchmarkTheta_ne_zero, ?_, hessianMatrix_gradHessian_benchmarkRisk benchmarkTheta, ?_⟩
  · rw [gradient_benchmarkRisk]
    ext i
    fin_cases i <;> simp [benchmarkGrad, benchmarkHessian, benchmarkTheta] <;> norm_num
  · rw [hessianMatrix_gradHessian_benchmarkRisk]
    exact benchmarkHessian_nonDiag

end GradientAndHessian

/-! ### Tikhonov Layer Surrogates, Curvature Gains, and Regularization Validity -/

section LayerGainsAndValidity

/-- Regularized layer-0 Hessian surrogate `H_tilde_0 = ![![3, 1], ![1, 3]]` at `τ = 1`. -/
def benchmarkSurrogate0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3, 1], ![1, 3]]

/-- Exact inverse `![![3/8, -1/8], ![-1/8, 3/8]]` of `benchmarkSurrogate0`. -/
noncomputable def benchmarkSurrogate0Inv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3 / 8, -1 / 8], ![-1 / 8, 3 / 8]]

/-- Regularized layer-1 Hessian surrogate `H_tilde_1 = ![![5, 1], ![1, 5]]` at `τ = 1`. -/
def benchmarkSurrogate1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![5, 1], ![1, 5]]

/-- Exact inverse `![![5/24, -1/24], ![-1/24, 5/24]]` of `benchmarkSurrogate1`. -/
noncomputable def benchmarkSurrogate1Inv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![5 / 24, -1 / 24], ![-1 / 24, 5 / 24]]

/-- Layer-0 Hessian block extraction `E_0 * benchmarkHessian * E_0ᵀ = ![![2, 1], ![1, 2]]`. -/
theorem layerHessian_benchmark_zero :
    layerHessian (benchmarkPartition.selectMatrix 0) benchmarkHessian = benchmarkBlock0 := by
  have h0 : (benchmarkPartition.embedding 0) 0 = 0 :=
    LayerPartition.ofTwo_embedding_zero 2 2 0
  have h1 : (benchmarkPartition.embedding 0) 1 = 1 :=
    LayerPartition.ofTwo_embedding_zero 2 2 1
  rw [layerHessian_def, LayerPartition.selectMatrix_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, coordSelectMatrix_apply, h0, h1, benchmarkHessian, benchmarkBlock0]

/-- Layer-1 Hessian block extraction `E_1 * benchmarkHessian * E_1ᵀ = ![![4, 1], ![1, 4]]`. -/
theorem layerHessian_benchmark_one :
    layerHessian (benchmarkPartition.selectMatrix 1) benchmarkHessian = benchmarkBlock1 := by
  have h0 : (benchmarkPartition.embedding 1) 0 = 2 :=
    LayerPartition.ofTwo_embedding_one 2 2 0
  have h1 : (benchmarkPartition.embedding 1) 1 = 3 :=
    LayerPartition.ofTwo_embedding_one 2 2 1
  rw [layerHessian_def, LayerPartition.selectMatrix_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, coordSelectMatrix_apply, h0, h1, benchmarkHessian, benchmarkBlock1]

/-- Exact layer-0 Tikhonov surrogate at `benchmarkTheta` with `τ = 1`. -/
theorem layerSurrogateAt_benchmark_zero :
    layerSurrogateAt (benchmarkPartition.embedding 0) benchmarkRisk benchmarkTheta 1 =
      benchmarkSurrogate0 := by
  change tikhonovSurrogate
      (layerHessian (coordSelectMatrix (benchmarkPartition.embedding 0))
        (hessianMatrix (Optimization.gradHessian benchmarkRisk benchmarkTheta))) 1 =
    benchmarkSurrogate0
  rw [hessianMatrix_gradHessian_benchmarkRisk, ← LayerPartition.selectMatrix_def,
    layerHessian_benchmark_zero, tikhonovSurrogate_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [benchmarkBlock0, benchmarkSurrogate0] <;> norm_num

/-- Exact layer-1 Tikhonov surrogate at `benchmarkTheta` with `τ = 1`. -/
theorem layerSurrogateAt_benchmark_one :
    layerSurrogateAt (benchmarkPartition.embedding 1) benchmarkRisk benchmarkTheta 1 =
      benchmarkSurrogate1 := by
  change tikhonovSurrogate
      (layerHessian (coordSelectMatrix (benchmarkPartition.embedding 1))
        (hessianMatrix (Optimization.gradHessian benchmarkRisk benchmarkTheta))) 1 =
    benchmarkSurrogate1
  rw [hessianMatrix_gradHessian_benchmarkRisk, ← LayerPartition.selectMatrix_def,
    layerHessian_benchmark_one, tikhonovSurrogate_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [benchmarkBlock1, benchmarkSurrogate1] <;> norm_num

/-- Exact inverse of `benchmarkSurrogate0`. -/
theorem benchmarkSurrogate0_inv : benchmarkSurrogate0⁻¹ = benchmarkSurrogate0Inv := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, benchmarkSurrogate0, benchmarkSurrogate0Inv] <;> norm_num

/-- Exact inverse of `benchmarkSurrogate1`. -/
theorem benchmarkSurrogate1_inv : benchmarkSurrogate1⁻¹ = benchmarkSurrogate1Inv := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, benchmarkSurrogate1, benchmarkSurrogate1Inv] <;> norm_num

/-- Positive definiteness of `benchmarkSurrogate0`. -/
theorem benchmarkSurrogate0_posDef : benchmarkSurrogate0.PosDef := by
  have hpd : (tikhonovSurrogate
      (layerHessian (benchmarkPartition.selectMatrix 0) benchmarkHessian) 1).PosDef :=
    posDef_tikhonovSurrogate_of_posSemidef
      (posSemidef_layerHessian _ benchmarkHessian_posDef.posSemidef) zero_lt_one
  have heq : tikhonovSurrogate
      (layerHessian (benchmarkPartition.selectMatrix 0) benchmarkHessian) 1 =
      benchmarkSurrogate0 := by
    calc tikhonovSurrogate (layerHessian (benchmarkPartition.selectMatrix 0) benchmarkHessian) 1
        = tikhonovSurrogate benchmarkBlock0 1 := by rw [layerHessian_benchmark_zero]
      _ = layerSurrogateAt (benchmarkPartition.embedding 0) benchmarkRisk benchmarkTheta 1 := by
          change tikhonovSurrogate benchmarkBlock0 1 = tikhonovSurrogate
            (layerHessian (coordSelectMatrix (benchmarkPartition.embedding 0))
              (hessianMatrix (Optimization.gradHessian benchmarkRisk benchmarkTheta))) 1
          rw [hessianMatrix_gradHessian_benchmarkRisk, ← LayerPartition.selectMatrix_def,
            layerHessian_benchmark_zero]
      _ = benchmarkSurrogate0 := layerSurrogateAt_benchmark_zero
  rwa [heq] at hpd

/-- Positive definiteness of `benchmarkSurrogate1`. -/
theorem benchmarkSurrogate1_posDef : benchmarkSurrogate1.PosDef := by
  have hpd : (tikhonovSurrogate
      (layerHessian (benchmarkPartition.selectMatrix 1) benchmarkHessian) 1).PosDef :=
    posDef_tikhonovSurrogate_of_posSemidef
      (posSemidef_layerHessian _ benchmarkHessian_posDef.posSemidef) zero_lt_one
  have heq : tikhonovSurrogate
      (layerHessian (benchmarkPartition.selectMatrix 1) benchmarkHessian) 1 =
      benchmarkSurrogate1 := by
    calc tikhonovSurrogate (layerHessian (benchmarkPartition.selectMatrix 1) benchmarkHessian) 1
        = tikhonovSurrogate benchmarkBlock1 1 := by rw [layerHessian_benchmark_one]
      _ = layerSurrogateAt (benchmarkPartition.embedding 1) benchmarkRisk benchmarkTheta 1 := by
          change tikhonovSurrogate benchmarkBlock1 1 = tikhonovSurrogate
            (layerHessian (coordSelectMatrix (benchmarkPartition.embedding 1))
              (hessianMatrix (Optimization.gradHessian benchmarkRisk benchmarkTheta))) 1
          rw [hessianMatrix_gradHessian_benchmarkRisk, ← LayerPartition.selectMatrix_def,
            layerHessian_benchmark_one]
      _ = benchmarkSurrogate1 := layerSurrogateAt_benchmark_one
  rwa [heq] at hpd

/-- Exact layer-0 gradient `![9, 9]` at `benchmarkTheta`. -/
theorem layerGradAt_benchmark_zero :
    layerGradAt (benchmarkPartition.embedding 0) benchmarkRisk benchmarkTheta = ![9, 9] := by
  have hg := benchmarkRisk_grad_and_hessian.2.1
  change layerGrad (coordSelectMatrix (benchmarkPartition.embedding 0))
    (WithLp.ofLp (gradient benchmarkRisk benchmarkTheta)) = ![9, 9]
  rw [hg]
  ext r
  rw [layerGrad_coordSelectMatrix_apply]
  fin_cases r <;> rfl

/-- Exact layer-1 gradient `![7, -7]` at `benchmarkTheta`. -/
theorem layerGradAt_benchmark_one :
    layerGradAt (benchmarkPartition.embedding 1) benchmarkRisk benchmarkTheta = ![7, -7] := by
  have hg := benchmarkRisk_grad_and_hessian.2.1
  change layerGrad (coordSelectMatrix (benchmarkPartition.embedding 1))
    (WithLp.ofLp (gradient benchmarkRisk benchmarkTheta)) = ![7, -7]
  rw [hg]
  ext r
  rw [layerGrad_coordSelectMatrix_apply]
  fin_cases r <;> rfl

/-- Exact regularized layer-0 step `![-9 / 4, -9 / 4]`. -/
theorem regLayerStep_benchmark_zero :
    regLayerStep (layerSurrogateAt (benchmarkPartition.embedding 0) benchmarkRisk benchmarkTheta 1)
      (layerGradAt (benchmarkPartition.embedding 0) benchmarkRisk benchmarkTheta) =
      ![-9 / 4, -9 / 4] := by
  rw [layerSurrogateAt_benchmark_zero, layerGradAt_benchmark_zero, regLayerStep_def,
    benchmarkSurrogate0_inv]
  ext r
  fin_cases r <;> simp [benchmarkSurrogate0Inv] <;> norm_num

/-- Exact regularized layer-1 step `![-7 / 4, 7 / 4]`. -/
theorem regLayerStep_benchmark_one :
    regLayerStep (layerSurrogateAt (benchmarkPartition.embedding 1) benchmarkRisk benchmarkTheta 1)
      (layerGradAt (benchmarkPartition.embedding 1) benchmarkRisk benchmarkTheta) =
      ![-7 / 4, 7 / 4] := by
  rw [layerSurrogateAt_benchmark_one, layerGradAt_benchmark_one, regLayerStep_def,
    benchmarkSurrogate1_inv]
  ext r
  fin_cases r <;> simp [benchmarkSurrogate1Inv] <;> norm_num

/-- Exact curvature-adjusted layer-0 gain `ζ_0^2 = 81 / 2`. -/
theorem layerGain_benchmark_zero :
    layerGain (layerGradAt (benchmarkPartition.embedding 0) benchmarkRisk benchmarkTheta)
      (layerSurrogateAt (benchmarkPartition.embedding 0) benchmarkRisk benchmarkTheta 1) =
      81 / 2 := by
  rw [layerSurrogateAt_benchmark_zero, layerGradAt_benchmark_zero, layerGain_def,
    benchmarkSurrogate0_inv]
  simp [dotProduct, Matrix.mulVec, benchmarkSurrogate0Inv]
  norm_num

/-- Exact curvature-adjusted layer-1 gain `ζ_1^2 = 49 / 2`. -/
theorem layerGain_benchmark_one :
    layerGain (layerGradAt (benchmarkPartition.embedding 1) benchmarkRisk benchmarkTheta)
      (layerSurrogateAt (benchmarkPartition.embedding 1) benchmarkRisk benchmarkTheta 1) =
      49 / 2 := by
  rw [layerSurrogateAt_benchmark_one, layerGradAt_benchmark_one, layerGain_def,
    benchmarkSurrogate1_inv]
  simp [dotProduct, Matrix.mulVec, benchmarkSurrogate1Inv]
  norm_num

private lemma eigenvalue_eq_dotProduct_eigenvector {p_k : ℕ}
    {B : Matrix (Fin p_k) (Fin p_k) ℝ} (hB : B.IsHermitian) (i : Fin p_k) :
    let v : Fin p_k → ℝ := (hB.eigenvectorUnitary : Matrix (Fin p_k) (Fin p_k) ℝ) *ᵥ
      Pi.single i (1 : ℝ)
    dotProduct v v = 1 ∧ hB.eigenvalues i = dotProduct v (B *ᵥ v) := by
  intro v
  let U : Matrix (Fin p_k) (Fin p_k) ℝ := hB.eigenvectorUnitary
  have hstar : star U = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU : Uᵀ * U = 1 := by
    have hmem := Unitary.coe_star_mul_self hB.eigenvectorUnitary
    simpa [U, hstar] using hmem
  have hspec : B = U * Matrix.diagonal hB.eigenvalues * Uᵀ := by
    have hs := hB.spectral_theorem
    simpa [U, hstar, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using hs
  have hUtv : Uᵀ *ᵥ v = Pi.single i (1 : ℝ) := by
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have hvv : dotProduct v v = 1 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUtv]
    simp
  have hquad_pull : dotProduct v (U *ᵥ (Matrix.diagonal hB.eigenvalues *ᵥ (Uᵀ *ᵥ v))) =
      dotProduct (Uᵀ *ᵥ v) (Matrix.diagonal hB.eigenvalues *ᵥ (Uᵀ *ᵥ v)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  refine ⟨hvv, ?_⟩
  calc hB.eigenvalues i
      = dotProduct (Pi.single i (1 : ℝ))
          (Matrix.diagonal hB.eigenvalues *ᵥ Pi.single i (1 : ℝ)) := by
        simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    _ = dotProduct (Uᵀ *ᵥ v) (Matrix.diagonal hB.eigenvalues *ᵥ (Uᵀ *ᵥ v)) := by
        rw [hUtv]
    _ = dotProduct v (U *ᵥ (Matrix.diagonal hB.eigenvalues *ᵥ (Uᵀ *ᵥ v))) :=
        hquad_pull.symm
    _ = dotProduct v ((U * Matrix.diagonal hB.eigenvalues * Uᵀ) *ᵥ v) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct v (B *ᵥ v) := by
        conv_rhs => rw [hspec]

private lemma benchmarkSurrogate0_eigenvalue_ge (i : Fin 2) :
    (2 : ℝ) ≤ benchmarkSurrogate0_posDef.isHermitian.eigenvalues i := by
  obtain ⟨hvv, heig⟩ :=
    eigenvalue_eq_dotProduct_eigenvector benchmarkSurrogate0_posDef.isHermitian i
  set v : Fin 2 → ℝ :=
    (benchmarkSurrogate0_posDef.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
      Pi.single i (1 : ℝ)
  have hnorm : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two, sq] using hvv
  have hquad : dotProduct v (benchmarkSurrogate0 *ᵥ v) =
      2 * (v 0 ^ 2 + v 1 ^ 2) + (v 0 + v 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, benchmarkSurrogate0]
    ring
  rw [heig, hquad, hnorm]
  nlinarith [sq_nonneg (v 0 + v 1)]

private lemma benchmarkSurrogate1_eigenvalue_ge (i : Fin 2) :
    (4 : ℝ) ≤ benchmarkSurrogate1_posDef.isHermitian.eigenvalues i := by
  obtain ⟨hvv, heig⟩ :=
    eigenvalue_eq_dotProduct_eigenvector benchmarkSurrogate1_posDef.isHermitian i
  set v : Fin 2 → ℝ :=
    (benchmarkSurrogate1_posDef.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
      Pi.single i (1 : ℝ)
  have hnorm : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two, sq] using hvv
  have hquad : dotProduct v (benchmarkSurrogate1 *ᵥ v) =
      4 * (v 0 ^ 2 + v 1 ^ 2) + (v 0 + v 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, benchmarkSurrogate1]
    ring
  rw [heig, hquad, hnorm]
  nlinarith [sq_nonneg (v 0 + v 1)]

/-- Curvature-adjusted layer gain, surrogate positive definiteness, `layer_restricted_optimum`,
and `surrogate_bias_bound` verification at `benchmarkTheta` with Tikhonov damping `τ = 1`. -/
theorem benchmark_layer_gains :
    (∑ k : Fin 2, benchmarkPartition.blockDim k = 4) ∧
      layerSurrogateAt (benchmarkPartition.embedding 0) benchmarkRisk benchmarkTheta 1 =
        benchmarkSurrogate0 ∧
      layerSurrogateAt (benchmarkPartition.embedding 1) benchmarkRisk benchmarkTheta 1 =
        benchmarkSurrogate1 ∧
      benchmarkSurrogate0⁻¹ = benchmarkSurrogate0Inv ∧
      benchmarkSurrogate1⁻¹ = benchmarkSurrogate1Inv ∧
      benchmarkSurrogate0.PosDef ∧
      benchmarkSurrogate1.PosDef ∧
      let g₀ := layerGradAt (benchmarkPartition.embedding 0) benchmarkRisk benchmarkTheta
      let g₁ := layerGradAt (benchmarkPartition.embedding 1) benchmarkRisk benchmarkTheta
      let H₀ := layerSurrogateAt (benchmarkPartition.embedding 0) benchmarkRisk benchmarkTheta 1
      let H₁ := layerSurrogateAt (benchmarkPartition.embedding 1) benchmarkRisk benchmarkTheta 1
      layerGain g₀ H₀ = 81 / 2 ∧
        layerGain g₁ H₁ = 49 / 2 ∧
        0 < layerGain g₁ H₁ ∧
        layerGain g₁ H₁ < layerGain g₀ H₀ ∧
        regLayerQuadModel g₀ H₀ (regLayerStep H₀ g₀) = -(1 / 2 : ℝ) * layerGain g₀ H₀ ∧
        (∀ d : Fin 2 → ℝ,
          regLayerQuadModel g₀ H₀ (regLayerStep H₀ g₀) ≤ regLayerQuadModel g₀ H₀ d) ∧
        regLayerQuadModel g₁ H₁ (regLayerStep H₁ g₁) = -(1 / 2 : ℝ) * layerGain g₁ H₁ ∧
        (∀ d : Fin 2 → ℝ,
          regLayerQuadModel g₁ H₁ (regLayerStep H₁ g₁) ≤ regLayerQuadModel g₁ H₁ d) ∧
        (1 / 2 : ℝ) *
          ‖WithLp.toLp 2 ((coordSelectMatrix (benchmarkPartition.embedding 0))ᵀ *ᵥ
            regLayerStep H₀ g₀)‖ ^ 2 ≤
          (1 / (2 * 2 : ℝ)) * layerGain g₀ H₀ ∧
        (1 / 2 : ℝ) *
          ‖WithLp.toLp 2 ((coordSelectMatrix (benchmarkPartition.embedding 1))ᵀ *ᵥ
            regLayerStep H₁ g₁)‖ ^ 2 ≤
          (1 / (2 * 4 : ℝ)) * layerGain g₁ H₁ := by
  have hH₀_pd : (layerSurrogateAt (benchmarkPartition.embedding 0)
      benchmarkRisk benchmarkTheta 1).PosDef :=
    layerSurrogateAt_benchmark_zero ▸ benchmarkSurrogate0_posDef
  have hH₁_pd : (layerSurrogateAt (benchmarkPartition.embedding 1)
      benchmarkRisk benchmarkTheta 1).PosDef :=
    layerSurrogateAt_benchmark_one ▸ benchmarkSurrogate1_posDef
  have hopt₀ := layer_restricted_optimum hH₀_pd
    (layerGradAt (benchmarkPartition.embedding 0) benchmarkRisk benchmarkTheta)
  have hopt₁ := layer_restricted_optimum hH₁_pd
    (layerGradAt (benchmarkPartition.embedding 1) benchmarkRisk benchmarkTheta)
  have hbias₀ := surrogate_bias_bound (benchmarkPartition.embedding 0) hH₀_pd
    (layerGradAt (benchmarkPartition.embedding 0) benchmarkRisk benchmarkTheta)
    (lam_min := 2) zero_le_one (by norm_num) fun i ↦ by
      simpa only [layerSurrogateAt_benchmark_zero] using benchmarkSurrogate0_eigenvalue_ge i
  have hbias₁ := surrogate_bias_bound (benchmarkPartition.embedding 1) hH₁_pd
    (layerGradAt (benchmarkPartition.embedding 1) benchmarkRisk benchmarkTheta)
    (lam_min := 4) zero_le_one (by norm_num) fun i ↦ by
      simpa only [layerSurrogateAt_benchmark_one] using benchmarkSurrogate1_eigenvalue_ge i
  refine ⟨benchmarkPartition.sum_blockDim, layerSurrogateAt_benchmark_zero,
    layerSurrogateAt_benchmark_one, benchmarkSurrogate0_inv, benchmarkSurrogate1_inv,
    benchmarkSurrogate0_posDef, benchmarkSurrogate1_posDef, ?_⟩
  dsimp only
  refine ⟨layerGain_benchmark_zero, layerGain_benchmark_one, ?_, ?_, hopt₀.1, hopt₀.2.1,
    hopt₁.1, hopt₁.2.1, hbias₀, hbias₁⟩
  · rw [layerGain_benchmark_one]
    norm_num
  · rw [layerGain_benchmark_zero, layerGain_benchmark_one]
    norm_num

/-- Surrogate ranking preservation on `benchmarkRisk` at `benchmarkTheta`: updating layer `0`
achieves strictly lower empirical risk than updating layer `1`. -/
theorem benchmark_surrogate_ranking_preserved :
    benchmarkRisk
      (benchmarkTheta +
        layerStepAt (benchmarkPartition.embedding 0) benchmarkRisk benchmarkTheta 1) <
      benchmarkRisk
        (benchmarkTheta +
          layerStepAt (benchmarkPartition.embedding 1) benchmarkRisk benchmarkTheta 1) := by
  have hH₀_pd : (layerSurrogateAt (benchmarkPartition.embedding 0)
      benchmarkRisk benchmarkTheta 1).PosDef :=
    layerSurrogateAt_benchmark_zero ▸ benchmarkSurrogate0_posDef
  have hH₁_pd : (layerSurrogateAt (benchmarkPartition.embedding 1)
      benchmarkRisk benchmarkTheta 1).PosDef :=
    layerSurrogateAt_benchmark_one ▸ benchmarkSurrogate1_posDef
  have hdiff : ∀ θ : EuclideanSpace ℝ (Fin 4), DifferentiableAt ℝ benchmarkRisk θ := by
    intro θ
    have hfn : benchmarkRisk =
        Optimization.quadraticModel 0 (WithLp.toLp 2 benchmarkGrad) benchmarkHessianCLM 0 :=
      funext benchmarkRisk_eq_quadraticModel
    rw [hfn]
    exact (Optimization.hasFDerivAt_quadraticModel 0 (WithLp.toLp 2 benchmarkGrad)
      isSymmetric_benchmarkHessianCLM 0 θ).differentiableAt
  have hgrad_diff : ∀ θ : EuclideanSpace ℝ (Fin 4),
      DifferentiableAt ℝ (gradient benchmarkRisk) θ := by
    intro θ
    have hfn : gradient benchmarkRisk = fun w : EuclideanSpace ℝ (Fin 4) ↦
        WithLp.toLp 2 benchmarkGrad + benchmarkHessianCLM w := by
      ext w i
      rw [gradient_benchmarkRisk, PiLp.add_apply]
      rfl
    rw [hfn]
    exact benchmarkHessianCLM.differentiableAt.const_add (WithLp.toLp 2 benchmarkGrad)
  have hLip : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 4))),
      ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 4))),
      ‖Optimization.gradHessian benchmarkRisk y - Optimization.gradHessian benchmarkRisk z‖ ≤
        (0 : ℝ) * ‖y - z‖ := by
    intro y _ z _
    rw [gradHessian_benchmarkRisk, gradHessian_benchmarkRisk, sub_self, norm_zero, zero_mul]
  refine surrogate_ranking_preserved (benchmarkPartition.embedding 0)
    (benchmarkPartition.embedding 1) convex_univ (Set.mem_univ benchmarkTheta) hLip
    zero_le_one (by norm_num : (0 : ℝ) < 4) le_rfl hH₀_pd hH₁_pd
    (fun i ↦ by
      simpa only [layerSurrogateAt_benchmark_one] using benchmarkSurrogate1_eigenvalue_ge i)
    (Set.mem_univ _) (Set.mem_univ _) (fun t _ ↦ hdiff _) (fun t _ ↦ hgrad_diff _)
    (fun t _ ↦ hdiff _) (fun t _ ↦ hgrad_diff _) ?_
  rw [layerGain_benchmark_zero, layerGain_benchmark_one]
  norm_num

end LayerGainsAndValidity

/-! ### Normalized Curvature Quality Scores -/

section QualityScores

/-- Curvature-adjusted layer gain vector `ζSq : Fin 2 → ℝ` for the benchmark landscape. -/
noncomputable def benchmarkGains : Fin 2 → ℝ :=
  fun k ↦ layerGain
    (layerGradAt (benchmarkPartition.embedding k) benchmarkRisk benchmarkTheta)
    (layerSurrogateAt (benchmarkPartition.embedding k) benchmarkRisk benchmarkTheta 1)

/-- Normalized curvature quality scores `q = normQualityScore benchmarkGains`. -/
noncomputable def benchmarkQualityScores : Fin 2 → ℝ :=
  normQualityScore benchmarkGains

/-- Exact layer-0 gain `benchmarkGains 0 = 81 / 2`. -/
theorem benchmarkGains_zero : benchmarkGains 0 = 81 / 2 :=
  layerGain_benchmark_zero

/-- Exact layer-1 gain `benchmarkGains 1 = 49 / 2`. -/
theorem benchmarkGains_one : benchmarkGains 1 = 49 / 2 :=
  layerGain_benchmark_one

/-- Exact normalized quality score `benchmarkQualityScores 0 = 81 / 130`. -/
theorem benchmarkQualityScores_zero : benchmarkQualityScores 0 = 81 / 130 := by
  rw [benchmarkQualityScores, normQualityScore_def, Fin.sum_univ_two,
    benchmarkGains_zero, benchmarkGains_one]
  norm_num

/-- Exact normalized quality score `benchmarkQualityScores 1 = 49 / 130`. -/
theorem benchmarkQualityScores_one : benchmarkQualityScores 1 = 49 / 130 := by
  rw [benchmarkQualityScores, normQualityScore_def, Fin.sum_univ_two,
    benchmarkGains_zero, benchmarkGains_one]
  norm_num

/-- Exact normalized curvature quality scores `q = normQualityScore ζSq` on the 2-layer benchmark:
`q 0 = 81 / 130`, `q 1 = 49 / 130`, `0 < q 1 < q 0 < 1`, and `q 0 + q 1 = 1`. -/
theorem benchmark_quality_scores :
    benchmarkQualityScores 0 = 81 / 130 ∧
      benchmarkQualityScores 1 = 49 / 130 ∧
      0 < benchmarkQualityScores 1 ∧
      benchmarkQualityScores 1 < benchmarkQualityScores 0 ∧
      benchmarkQualityScores 0 < 1 ∧
      benchmarkQualityScores 0 + benchmarkQualityScores 1 = 1 := by
  have hsum : ∑ k : Fin 2, benchmarkQualityScores k = 1 := by
    refine sum_normQualityScore_eq_one_of_pos (fun k ↦ ?_) ⟨0, ?_⟩
    · fin_cases k <;> dsimp
      · rw [benchmarkGains_zero]; norm_num
      · rw [benchmarkGains_one]; norm_num
    · rw [benchmarkGains_zero]; norm_num
  rw [Fin.sum_univ_two] at hsum
  refine ⟨benchmarkQualityScores_zero, benchmarkQualityScores_one, ?_, ?_, ?_, hsum⟩
  · rw [benchmarkQualityScores_one]; norm_num
  · rw [benchmarkQualityScores_zero, benchmarkQualityScores_one]; norm_num
  · rw [benchmarkQualityScores_zero]; norm_num

end QualityScores

/-! ### Curvature-Weighted Capacity Allocation Witness -/

section CapacityAllocationWitness

/-- Instantiation of `logAllocObj`, `allocFeasibleSet`, and `alloc_closed_form_theorem` on
`benchmarkQualityScores` with unit costs `c = ![1, 1]`, `α = 1 / 2`, `γ = 4`, `β = 1`, and active
budget `B = 1`: verifies unique multiplier `lamStar = 5 / 6 > 0`, active budget saturation
`∑ k, c k * eStar k = 1`, strict priority `0 < eStar 1 < eStar 0`, and global optimality. -/
theorem benchmark_capacity_allocation :
    let q : Fin 2 → ℝ := benchmarkQualityScores
    let c : Fin 2 → ℝ := ![1, 1]
    ∃ lamStar : ℝ,
      lamStar = 5 / 6 ∧
      0 < lamStar ∧
      let eStar := allocWaterfill q c (1 / 2) 4 1 lamStar
      eStar 0 = 113 / 130 ∧
      eStar 1 = 17 / 130 ∧
      ∑ k : Fin 2, c k * eStar k = 1 ∧
      0 < eStar 1 ∧
      eStar 1 < eStar 0 ∧
      eStar ∈ allocFeasibleSet c 1 ∧
      IsMinOn (logAllocObj q c (1 / 2) 4 1) (allocFeasibleSet c 1) eStar ∧
      ∀ e ∈ allocFeasibleSet c 1,
        IsMinOn (logAllocObj q c (1 / 2) 4 1) (allocFeasibleSet c 1) e → e = eStar := by
  intro q c
  have hq0 : q 0 = 81 / 130 := benchmarkQualityScores_zero
  have hq1 : q 1 = 49 / 130 := benchmarkQualityScores_one
  have hq_nonneg : ∀ k : Fin 2, 0 ≤ q k := fun k ↦ by
    fin_cases k <;> dsimp
    · rw [hq0]; norm_num
    · rw [hq1]; norm_num
  have hc_pos : ∀ k : Fin 2, 0 < c k := fun k ↦ by
    fin_cases k <;> norm_num [c]
  obtain ⟨lamStar, _, huniq, _, _, _, _, _⟩ :=
    alloc_closed_form_theorem (q := q) (c := c) (α := 1 / 2) (γ := 4) (β := 1) (B := 1)
      (by norm_num) (by norm_num) hc_pos hq_nonneg zero_lt_one
  have he0_cand : allocWaterfill q c (1 / 2) 4 1 (5 / 6) 0 = 113 / 130 := by
    rw [allocWaterfill_def, hq0]
    norm_num [c]
  have he1_cand : allocWaterfill q c (1 / 2) 4 1 (5 / 6) 1 = 17 / 130 := by
    rw [allocWaterfill_def, hq1]
    norm_num [c]
  have hsum_cand : ∑ k : Fin 2, c k * allocWaterfill q c (1 / 2) 4 1 (5 / 6) k = 1 := by
    rw [Fin.sum_univ_two, he0_cand, he1_cand]
    norm_num [c]
  have hslack_cand :
      (5 / 6 : ℝ) * (∑ k : Fin 2, c k * allocWaterfill q c (1 / 2) 4 1 (5 / 6) k - 1) = 0 := by
    rw [hsum_cand, sub_self, mul_zero]
  have hlam_eq : lamStar = 5 / 6 :=
    (huniq (5 / 6) (by norm_num) hsum_cand.le hslack_cand).symm
  subst hlam_eq
  obtain ⟨heStar_mem, heStar_min, heStar_uniq⟩ :=
    alloc_kkt_sufficient (q := q) (c := c) (α := 1 / 2) (γ := 4) (β := 1) (B := 1)
      (lam := 5 / 6) (by norm_num) (by norm_num) hc_pos hq_nonneg (by norm_num)
      hsum_cand.le hslack_cand
  refine ⟨5 / 6, rfl, by norm_num, he0_cand, he1_cand, hsum_cand, ?_, ?_,
    heStar_mem, heStar_min, heStar_uniq⟩
  · rw [he1_cand]; norm_num
  · exact allocWaterfill_lt_of_lt_of_eq_cost (by norm_num) zero_lt_one (hc_pos 1) rfl
      (by norm_num) (hq_nonneg 1) benchmark_quality_scores.2.2.2.1 (by rw [he0_cand]; norm_num)

end CapacityAllocationWitness

/-! ### Curvature-Protected Layer Pruning Witnesses -/

section LayerPruningWitness

private lemma benchmarkQualityScores_pos (k : Fin 2) : 0 < benchmarkQualityScores k := by
  fin_cases k <;> dsimp
  · rw [benchmarkQualityScores_zero]; norm_num
  · rw [benchmarkQualityScores_one]; norm_num

private lemma benchmarkQualityScores_rpow_one_pos (k : Fin 2) :
    0 < benchmarkQualityScores k ^ (1 : ℝ) := by
  rw [Real.rpow_one]
  exact benchmarkQualityScores_pos k

private lemma benchmarkPruneSizes_pos (k : Fin 2) :
    (0 : ℝ) < (![100, 100] : Fin 2 → ℝ) k := by
  fin_cases k <;> norm_num

private lemma benchmark_pruning_kkt_at (η ρ_max lamCand : ℝ) (hη : 0 < η) (hρ : 0 < ρ_max)
    (hS_lt : (100 : ℝ) < ρ_max * ∑ k : Fin 2, (![100, 100] : Fin 2 → ℝ) k)
    (hlam_nonneg : 0 ≤ lamCand)
    (hS_feas : (100 : ℝ) ≤ ∑ k : Fin 2,
      (![100, 100] : Fin 2 → ℝ) k *
        pruneClosedForm benchmarkQualityScores ![100, 100] 1 η 1 ρ_max lamCand k)
    (hcomp : lamCand * (∑ k : Fin 2,
      (![100, 100] : Fin 2 → ℝ) k *
        pruneClosedForm benchmarkQualityScores ![100, 100] 1 η 1 ρ_max lamCand k - 100) = 0) :
    let ρStar := pruneClosedForm benchmarkQualityScores ![100, 100] 1 η 1 ρ_max lamCand
    ρStar ∈ pruneFeasibleSet ![100, 100] 100 ρ_max ∧
      IsMinOn (quadPruneObj benchmarkQualityScores ![100, 100] 1 η 1)
        (pruneFeasibleSet ![100, 100] 100 ρ_max) ρStar ∧
      ∀ ρ ∈ pruneFeasibleSet ![100, 100] 100 ρ_max,
        IsMinOn (quadPruneObj benchmarkQualityScores ![100, 100] 1 η 1)
          (pruneFeasibleSet ![100, 100] 100 ρ_max) ρ → ρ = ρStar := by
  obtain ⟨lamStar, hProp, _⟩ :=
    prune_closed_form_theorem (q := benchmarkQualityScores) (n := ![100, 100])
      (b := 1) (η := η) (κ := 1) (ρ_max := ρ_max) (S := 100)
      zero_lt_one hη hρ benchmarkPruneSizes_pos benchmarkQualityScores_rpow_one_pos hS_lt
  obtain ⟨_, _, hUniq⟩ :=
    existsUnique_prune_kkt_multiplier (q := benchmarkQualityScores) (n := ![100, 100])
      (b := 1) (η := η) (κ := 1) (ρ_max := ρ_max) (S := 100)
      zero_lt_one hη hρ benchmarkPruneSizes_pos benchmarkQualityScores_rpow_one_pos hS_lt
  have hlam_eq : lamStar = lamCand :=
    (hUniq lamStar ⟨hProp.1, hProp.2.1, hProp.2.2.1⟩).trans
      (hUniq lamCand ⟨hlam_nonneg, hS_feas, hcomp⟩).symm
  subst hlam_eq
  exact ⟨hProp.2.2.2.1, hProp.2.2.2.2.1, hProp.2.2.2.2.2.1⟩

/-- Instantiation of `quadPruneObj`, `pruneFeasibleSet`, and `prune_closed_form_theorem` on
`benchmarkQualityScores` with layer parameter counts `n = ![100, 100]`, bit cost `b = 1`,
degradation scale `η = 500`, curvature emphasis `κ = 1`, upper cap `ρ_max = 1`, and active
sparsity target `S = 100`: verifies unique multiplier `lamStar = 2279 / 1690 > 0`, active
sparsity `∑ k, n k * ρStar k = 100`, strict interior protection `0 < ρStar 0 < ρStar 1 < 1`,
and unique global optimality. (For `η = 100`, `2 * η * q 1 < b * n 1`, placing the program in
the unconstrained upper-clipped regime `lamStar = 0` verified in
`benchmark_layer_pruning_boundary`; for `ρ_max = 11 / 20`, layer `1` hits the upper cap as
verified in `benchmark_layer_pruning_capped`.) -/
theorem benchmark_layer_pruning :
    let q : Fin 2 → ℝ := benchmarkQualityScores
    let n : Fin 2 → ℝ := ![100, 100]
    ∃ lamStar : ℝ,
      lamStar = 2279 / 1690 ∧
      0 < lamStar ∧
      let ρStar := pruneClosedForm q n 1 500 1 1 lamStar
      ρStar 0 = 49 / 130 ∧
      ρStar 1 = 81 / 130 ∧
      ∑ k : Fin 2, n k * ρStar k = 100 ∧
      0 < ρStar 0 ∧
      ρStar 0 < ρStar 1 ∧
      ρStar 1 < 1 ∧
      ρStar ∈ pruneFeasibleSet n 100 1 ∧
      IsMinOn (quadPruneObj q n 1 500 1) (pruneFeasibleSet n 100 1) ρStar ∧
      ∀ ρ ∈ pruneFeasibleSet n 100 1,
        IsMinOn (quadPruneObj q n 1 500 1) (pruneFeasibleSet n 100 1) ρ → ρ = ρStar := by
  intro q n
  have hρ0_cand : pruneClosedForm q n 1 500 1 1 (2279 / 1690) 0 = 49 / 130 := by
    rw [pruneClosedForm_def, show q 0 = 81 / 130 from benchmarkQualityScores_zero]
    norm_num [n]
  have hρ1_cand : pruneClosedForm q n 1 500 1 1 (2279 / 1690) 1 = 81 / 130 := by
    rw [pruneClosedForm_def, show q 1 = 49 / 130 from benchmarkQualityScores_one]
    norm_num [n]
  have hsum_cand : ∑ k : Fin 2, n k * pruneClosedForm q n 1 500 1 1 (2279 / 1690) k = 100 := by
    rw [Fin.sum_univ_two, hρ0_cand, hρ1_cand]
    norm_num [n]
  have hcomp_cand :
      (2279 / 1690 : ℝ) *
        (∑ k : Fin 2, n k * pruneClosedForm q n 1 500 1 1 (2279 / 1690) k - 100) = 0 := by
    rw [hsum_cand, sub_self, mul_zero]
  have hS_lt : (100 : ℝ) < 1 * ∑ k : Fin 2, n k := by
    rw [Fin.sum_univ_two]
    norm_num [n]
  obtain ⟨hfeas, hmin, huniq_min⟩ :=
    benchmark_pruning_kkt_at 500 1 (2279 / 1690) (by norm_num) zero_lt_one hS_lt (by norm_num)
      hsum_cand.ge hcomp_cand
  refine ⟨2279 / 1690, rfl, by norm_num, hρ0_cand, hρ1_cand, hsum_cand, ?_, ?_, ?_,
    hfeas, hmin, huniq_min⟩
  · rw [hρ0_cand]; norm_num
  · refine pruneClosedForm_strictAntiOn_interior zero_lt_one (by norm_num) (by norm_num)
      (fun k ↦ (benchmarkQualityScores_pos k).le)
      ⟨by rw [hρ1_cand]; norm_num, by rw [hρ1_cand]; norm_num⟩
      ⟨by rw [hρ0_cand]; norm_num, by rw [hρ0_cand]; norm_num⟩
      rfl benchmark_quality_scores.2.2.2.1
  · rw [hρ1_cand]; norm_num

/-- Upper-capped layer pruning witness modeling the Gemma-7B 50% sparsity regime
(`camera_ready.tex`, Section 3.4, `ρ_max = 0.55 = 11 / 20`): on `benchmarkQualityScores`,
`n = ![100, 100]`, `b = 1`, `η = 500`, `κ = 1`, and `S = 100`, strict Slater feasibility
`100 < (11 / 20) * ∑ k, n k` (`100 < 110`) holds, the unique dual multiplier is
`lamStar = 469 / 260 > 0`, layer `0` remains strictly interior at `ρStar 0 = 9 / 20`, layer `1`
saturates the upper cap at `ρStar 1 = 11 / 20`, and `ρStar` is the unique global minimizer. -/
theorem benchmark_layer_pruning_capped :
    let q : Fin 2 → ℝ := benchmarkQualityScores
    let n : Fin 2 → ℝ := ![100, 100]
    (100 : ℝ) < (11 / 20 : ℝ) * ∑ k : Fin 2, n k ∧
    ∃ lamStar : ℝ,
      lamStar = 469 / 260 ∧
      0 < lamStar ∧
      let ρStar := pruneClosedForm q n 1 500 1 (11 / 20) lamStar
      ρStar 0 = 9 / 20 ∧
      ρStar 1 = 11 / 20 ∧
      ∑ k : Fin 2, n k * ρStar k = 100 ∧
      0 < ρStar 0 ∧
      ρStar 0 < ρStar 1 ∧
      ρStar ∈ pruneFeasibleSet n 100 (11 / 20) ∧
      IsMinOn (quadPruneObj q n 1 500 1) (pruneFeasibleSet n 100 (11 / 20)) ρStar ∧
      ∀ ρ ∈ pruneFeasibleSet n 100 (11 / 20),
        IsMinOn (quadPruneObj q n 1 500 1) (pruneFeasibleSet n 100 (11 / 20)) ρ → ρ = ρStar := by
  intro q n
  have hρ0_cand : pruneClosedForm q n 1 500 1 (11 / 20) (469 / 260) 0 = 9 / 20 := by
    rw [pruneClosedForm_def, show q 0 = 81 / 130 from benchmarkQualityScores_zero]
    norm_num [n]
  have hρ1_cand : pruneClosedForm q n 1 500 1 (11 / 20) (469 / 260) 1 = 11 / 20 := by
    rw [pruneClosedForm_def, show q 1 = 49 / 130 from benchmarkQualityScores_one]
    norm_num [n]
  have hsum_cand :
      ∑ k : Fin 2, n k * pruneClosedForm q n 1 500 1 (11 / 20) (469 / 260) k = 100 := by
    rw [Fin.sum_univ_two, hρ0_cand, hρ1_cand]
    norm_num [n]
  have hcomp_cand :
      (469 / 260 : ℝ) *
        (∑ k : Fin 2, n k * pruneClosedForm q n 1 500 1 (11 / 20) (469 / 260) k - 100) = 0 := by
    rw [hsum_cand, sub_self, mul_zero]
  have hS_lt : (100 : ℝ) < (11 / 20 : ℝ) * ∑ k : Fin 2, n k := by
    rw [Fin.sum_univ_two]
    norm_num [n]
  obtain ⟨hfeas, hmin, huniq_min⟩ :=
    benchmark_pruning_kkt_at 500 (11 / 20) (469 / 260) (by norm_num) (by norm_num) hS_lt
      (by norm_num) hsum_cand.ge hcomp_cand
  refine ⟨hS_lt, 469 / 260, rfl, by norm_num, hρ0_cand, hρ1_cand, hsum_cand, ?_, ?_,
    hfeas, hmin, huniq_min⟩
  · rw [hρ0_cand]; norm_num
  · rw [hρ0_cand, hρ1_cand]; norm_num

/-- Complementary upper-clipped boundary regime at `η = 100` (`n = ![100, 100]`, `b = 1`, `κ = 1`,
`ρ_max = 1`, `S = 100`): since `q 1 = 49 / 130 < 1 / 2`, the unconstrained ratio on layer `1`
exceeds `1`, clipping `ρStar 1 = 1` with `lamStar = 0` and slack `S < ∑ k, n k * ρStar k`. -/
theorem benchmark_layer_pruning_boundary :
    let q : Fin 2 → ℝ := benchmarkQualityScores
    let n : Fin 2 → ℝ := ![100, 100]
    ∃ lamStar : ℝ,
      lamStar = 0 ∧
      let ρStar := pruneClosedForm q n 1 100 1 1 lamStar
      ρStar 0 = 65 / 81 ∧
      ρStar 1 = 1 ∧
      0 < ρStar 0 ∧
      ρStar 0 < ρStar 1 ∧
      (100 : ℝ) < ∑ k : Fin 2, n k * ρStar k ∧
      ρStar ∈ pruneFeasibleSet n 100 1 ∧
      IsMinOn (quadPruneObj q n 1 100 1) (pruneFeasibleSet n 100 1) ρStar := by
  intro q n
  have hρ0_cand : pruneClosedForm q n 1 100 1 1 0 0 = 65 / 81 := by
    rw [pruneClosedForm_def, show q 0 = 81 / 130 from benchmarkQualityScores_zero]
    norm_num [n]
  have hρ1_cand : pruneClosedForm q n 1 100 1 1 0 1 = 1 := by
    rw [pruneClosedForm_def, show q 1 = 49 / 130 from benchmarkQualityScores_one]
    norm_num [n]
  have hsum_cand : ∑ k : Fin 2, n k * pruneClosedForm q n 1 100 1 1 0 k = 14600 / 81 := by
    rw [Fin.sum_univ_two, hρ0_cand, hρ1_cand]
    norm_num [n]
  have hS_lt : (100 : ℝ) < 1 * ∑ k : Fin 2, n k := by
    rw [Fin.sum_univ_two]
    norm_num [n]
  obtain ⟨hfeas, hmin, _⟩ :=
    benchmark_pruning_kkt_at 100 1 0 (by norm_num) zero_lt_one hS_lt le_rfl
      (by rw [hsum_cand]; norm_num) (zero_mul _)
  refine ⟨0, rfl, hρ0_cand, hρ1_cand, ?_, ?_, ?_, hfeas, hmin⟩
  · rw [hρ0_cand]; norm_num
  · rw [hρ0_cand, hρ1_cand]; norm_num
  · rw [hsum_cand]; norm_num

/-- Unified end-to-end multi-layer pipeline witness connecting the 4-parameter empirical risk
landscape, non-diagonal Hessian blocks, curvature-adjusted layer gains, surrogate ranking
preservation, normalized quality scores, water-filling capacity allocation, and curvature-protected
layer pruning. -/
theorem benchmark_end_to_end_pipeline :
    benchmarkTheta ≠ 0 ∧
      ¬ (hessianMatrix (Optimization.gradHessian benchmarkRisk benchmarkTheta)).IsDiag ∧
      benchmarkGains 1 < benchmarkGains 0 ∧
      benchmarkQualityScores 0 + benchmarkQualityScores 1 = 1 ∧
      benchmarkRisk
        (benchmarkTheta + layerStepAt (benchmarkPartition.embedding 0)
          benchmarkRisk benchmarkTheta 1) <
        benchmarkRisk
          (benchmarkTheta + layerStepAt (benchmarkPartition.embedding 1)
            benchmarkRisk benchmarkTheta 1) ∧
      (∃ lamAlloc : ℝ, 0 < lamAlloc ∧
        ∑ k : Fin 2, (![1, 1] : Fin 2 → ℝ) k *
          allocWaterfill benchmarkQualityScores ![1, 1] (1 / 2) 4 1 lamAlloc k = 1 ∧
        allocWaterfill benchmarkQualityScores ![1, 1] (1 / 2) 4 1 lamAlloc 1 <
          allocWaterfill benchmarkQualityScores ![1, 1] (1 / 2) 4 1 lamAlloc 0) ∧
      (∃ lamPrune : ℝ, 0 < lamPrune ∧
        ∑ k : Fin 2, (![100, 100] : Fin 2 → ℝ) k *
          pruneClosedForm benchmarkQualityScores ![100, 100] 1 500 1 1 lamPrune k = 100 ∧
        pruneClosedForm benchmarkQualityScores ![100, 100] 1 500 1 1 lamPrune 0 <
          pruneClosedForm benchmarkQualityScores ![100, 100] 1 500 1 1 lamPrune 1) := by
  obtain ⟨hθ, _, _, _, _, hnonDiag⟩ := benchmarkRisk_grad_and_hessian
  obtain ⟨_, _, _, _, _, hqsum⟩ := benchmark_quality_scores
  obtain ⟨lamAlloc, _, hlamAlloc_pos, _, _, hAllocSum, _, hAllocLt, _⟩ :=
    benchmark_capacity_allocation
  obtain ⟨lamPrune, _, hlamPrune_pos, _, _, hPruneSum, _, hPruneLt, _⟩ :=
    benchmark_layer_pruning
  refine ⟨hθ, hnonDiag, ?_, hqsum, benchmark_surrogate_ranking_preserved,
    ⟨lamAlloc, hlamAlloc_pos, hAllocSum, hAllocLt⟩,
    ⟨lamPrune, hlamPrune_pos, hPruneSum, hPruneLt⟩⟩
  rw [benchmarkGains_zero, benchmarkGains_one]
  norm_num

end LayerPruningWitness

section BlockDiagInfluence

/-- Inverse of a block-diagonal matrix assembled across a `LayerPartition` from invertible
layer blocks equals the block-diagonal sum of the block inverses. -/
theorem inv_sum_selectMatrix_mul_block {p K : ℕ} (P : LayerPartition p K)
    (H_block : ∀ k : Fin K, Matrix (Fin (P.blockDim k)) (Fin (P.blockDim k)) ℝ)
    (hunit : ∀ k : Fin K, IsUnit (H_block k).det) :
    (∑ k : Fin K, (P.selectMatrix k)ᵀ * H_block k * P.selectMatrix k)⁻¹ =
      ∑ k : Fin K, (P.selectMatrix k)ᵀ * (H_block k)⁻¹ * P.selectMatrix k := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Finset.sum_mul]
  have hterm : ∀ j : Fin K,
      ((P.selectMatrix j)ᵀ * H_block j * P.selectMatrix j) *
          (∑ k : Fin K, (P.selectMatrix k)ᵀ * (H_block k)⁻¹ * P.selectMatrix k) =
        (P.selectMatrix j)ᵀ * P.selectMatrix j := by
    intro j
    rw [Finset.mul_sum]
    have hzero : ∀ k : Fin K, k ≠ j →
        ((P.selectMatrix j)ᵀ * H_block j * P.selectMatrix j) *
          ((P.selectMatrix k)ᵀ * (H_block k)⁻¹ * P.selectMatrix k) =
          (0 : Matrix (Fin p) (Fin p) ℝ) := by
      intro k hkj
      have hjk : j ≠ k := hkj.symm
      calc ((P.selectMatrix j)ᵀ * H_block j * P.selectMatrix j) *
            ((P.selectMatrix k)ᵀ * (H_block k)⁻¹ * P.selectMatrix k)
          = (P.selectMatrix j)ᵀ * H_block j * (P.selectMatrix j * (P.selectMatrix k)ᵀ) *
              (H_block k)⁻¹ * P.selectMatrix k := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [P.selectMatrix_mul_transpose_of_ne hjk]; simp
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ hzero k hkj)
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    calc ((P.selectMatrix j)ᵀ * H_block j * P.selectMatrix j) *
          ((P.selectMatrix j)ᵀ * (H_block j)⁻¹ * P.selectMatrix j)
        = (P.selectMatrix j)ᵀ * H_block j * (P.selectMatrix j * (P.selectMatrix j)ᵀ) *
            (H_block j)⁻¹ * P.selectMatrix j := by simp only [Matrix.mul_assoc]
      _ = (P.selectMatrix j)ᵀ * (H_block j * (H_block j)⁻¹) * P.selectMatrix j := by
            rw [P.selectMatrix_mul_transpose_self, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (P.selectMatrix j)ᵀ * P.selectMatrix j := by
            rw [Matrix.mul_nonsing_inv (H_block j) (hunit j), Matrix.mul_one]
  simp_rw [hterm]
  exact P.sum_transpose_mul_selectMatrix

/-- Block-diagonal sample influence decomposition derived directly from block-diagonal matrix
assembly and positive-definite layer blocks (`\label{eq:IF}` and `\label{eq:layerIF}`). -/
theorem sampleInfluence_eq_sum_layerInfluence_of_posDef_blocks {ι ι' : Type*} {p K : ℕ}
    (P : LayerPartition p K)
    (gVal : ι' → Fin p → ℝ) (gTrain : ι → Fin p → ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ)
    (H_block : ∀ k : Fin K, Matrix (Fin (P.blockDim k)) (Fin (P.blockDim k)) ℝ)
    (sVal : Finset ι') (i : ι)
    (hH : H = ∑ k : Fin K, (P.selectMatrix k)ᵀ * H_block k * P.selectMatrix k)
    (hpd : ∀ k : Fin K, (H_block k).PosDef) :
    sampleInfluence gVal gTrain H sVal i =
      ∑ k : Fin K, layerInfluence
        (fun j ↦ layerGrad (P.selectMatrix k) (gVal j))
        (fun m ↦ layerGrad (P.selectMatrix k) (gTrain m))
        (H_block k) sVal i :=
  sampleInfluence_eq_sum_layerInfluence_of_blockDiag P gVal gTrain H H_block sVal i
    (hH ▸ inv_sum_selectMatrix_mul_block P H_block fun k ↦ (hpd k).det_pos.ne'.isUnit)

/-- Block-diagonal decomposition of `sampleInfluence` for `benchmarkHessian` across
`benchmarkPartition`. -/
theorem benchmark_sampleInfluence_eq_sum_layerInfluence {ι ι' : Type*}
    (gVal : ι' → Fin 4 → ℝ) (gTrain : ι → Fin 4 → ℝ) (sVal : Finset ι') (i : ι) :
    sampleInfluence gVal gTrain benchmarkHessian sVal i =
      ∑ k : Fin 2, layerInfluence
        (fun j ↦ layerGrad (benchmarkPartition.selectMatrix k) (gVal j))
        (fun m ↦ layerGrad (benchmarkPartition.selectMatrix k) (gTrain m))
        (layerHessian (benchmarkPartition.selectMatrix k) benchmarkHessian) sVal i := by
  have hH : benchmarkHessian =
      ∑ k : Fin 2, (benchmarkPartition.selectMatrix k)ᵀ *
        layerHessian (benchmarkPartition.selectMatrix k) benchmarkHessian *
        benchmarkPartition.selectMatrix k := by
    rw [Fin.sum_univ_two, layerHessian_benchmark_zero, layerHessian_benchmark_one]
    have h00 : (benchmarkPartition.embedding 0) 0 = 0 :=
      LayerPartition.ofTwo_embedding_zero 2 2 0
    have h01 : (benchmarkPartition.embedding 0) 1 = 1 :=
      LayerPartition.ofTwo_embedding_zero 2 2 1
    have h10 : (benchmarkPartition.embedding 1) 0 = 2 :=
      LayerPartition.ofTwo_embedding_one 2 2 0
    have h11 : (benchmarkPartition.embedding 1) 1 = 3 :=
      LayerPartition.ofTwo_embedding_one 2 2 1
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [LayerPartition.selectMatrix_def, coordSelectMatrix_apply, Matrix.mul_apply,
        h00, h01, h10, h11, benchmarkHessian, benchmarkBlock0, benchmarkBlock1]
  refine sampleInfluence_eq_sum_layerInfluence_of_posDef_blocks benchmarkPartition
    gVal gTrain benchmarkHessian
    (fun k ↦ layerHessian (benchmarkPartition.selectMatrix k) benchmarkHessian)
    sVal i hH fun k ↦ ?_
  rw [LayerPartition.selectMatrix_def]
  exact posDef_layerHessian_coordSelectMatrix (benchmarkPartition.embedding k)
    benchmarkHessian_posDef

end BlockDiagInfluence

end Papers.arxiv_2603_00910
