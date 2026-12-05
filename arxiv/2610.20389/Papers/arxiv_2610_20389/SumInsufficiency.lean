module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Kazemi, Mert Ozates, "Exact Joint
   MAP Decoding for Unknown Load and Message Counts in Orthogonal Unsourced Random Access",
   arXiv:2610.20389 (v1), https://arxiv.org/abs/2610.20389v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Decision.Risk.Basic
public import Mathlib.Probability.Kernel.Composition.MapComap
public import PaperLib.Probability.Decision.GaussianThreshold
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2610_20389.SumChannel
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Multinomial.Moments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Insufficiency of the Sum-Only Statistic and Scalar Load Channel Analysis

This module completes the formalization of Section IV (*What a Sum-Only Receiver Discards*,
equations `\ref{eq:rmean}`, `\ref{eq:rcov}`, `\ref{eq:separation}`, and Proposition 1) of
Mohammad Kazemi and Mert Ozates, *Exact Joint MAP Decoding for Unknown Load and Message Counts
in Orthogonal Unsourced Random Access*, `arXiv:2610.20389v1`, building on the orthogonal projection
`R = P Y` and conditional independence `T ⟂ R | K` established in
`Papers.arxiv_2610_20389.SumChannel`, under standard Lean axioms.

## Mathematical overview

1. **Conditional Moments of the Residual (`eq:rmean` and `eq:rcov`)**:
   - `integral_residualStat_loadObservationKernel`: conditioned on `K = q`,
     `E[R | K = q] = a q P p` (`eq:rmean`), vanishing when `p` is uniform
     (`integral_residualStat_loadObservationKernel_uniform`).
   - `covMatrix_map_residualStat_loadObservationKernel`: conditioned on `K = q`,
     `Cov(R | K = q) = σ² P + a² q P [Diag(p) - p p^T] P` (`eq:rcov`), simplifying to
     `(σ² + a² q / M) P` when `p` is uniform
     (`covMatrix_map_residualStat_loadObservationKernel_uniform`).

2. **Non-Sufficiency of `T` (Proposition 1) and Bayes Risk Dominance**:
   - `proposition1_sumStat_not_sufficient`: whenever at least two loads carry positive prior
     probability, `M ≥ 2`, `a > 0`, `σ > 0`, and `p` is nondegenerate (`IsNondegenerateSimplex p`),
     the sum-only statistic `T = sumStat Y` is not sufficient for `K`
     (`¬ IsSufficientStatistic ...`).
   - `bayesRisk_loadObservationKernel_le_sumStat` and `exists_strict_bayesRisk_lt_sumStat`:
     full-vector Bayes load risk is always bounded above by sum-based Bayes load risk, and is
     strictly smaller on a concrete `M = 2` two-point-load instance.

3. **Two Equiprobable Loads Scalar MAP Error (`eq:separation`)**:
   - `sumSeparation` (`d_T = a ΔK / (σ √M)`), `sumSeparation_eq_ebN0`
     (`d_T = ΔK √(2 k (E_b / N_0) / M)` for `M = 2 ^ k`),
     `avgRisk_sumStat_twoPoint_threshold_eq_gaussianQ_half_sumSeparation` (for `0 ≤ a`, `0 < σ`),
     and `bayesRisk_sumStat_twoPoint_eq_gaussianQ_half_sumSeparation` (exact scalar MAP error
     `ProbabilityTheory.gaussianQ (d_T / 2)` for equiprobable loads separated by `ΔK`).

## Main declarations

* `Papers.arxiv_2610_20389.integral_residualStat_loadObservationKernel`,
  `Papers.arxiv_2610_20389.integral_residualStat_loadObservationKernel_uniform`,
  `Papers.arxiv_2610_20389.covMatrix_map_residualStat_loadObservationKernel`,
  `Papers.arxiv_2610_20389.covMatrix_map_residualStat_loadObservationKernel_uniform`:
  conditional mean `eq:rmean` and conditional covariance `eq:rcov`.
* `Papers.arxiv_2610_20389.IsNondegenerateSimplex`,
  `Papers.arxiv_2610_20389.IsSufficientStatistic`,
  `Papers.arxiv_2610_20389.proposition1_sumStat_not_sufficient`: Proposition 1.
* `Papers.arxiv_2610_20389.zeroOneLoss`,
  `Papers.arxiv_2610_20389.bayesRisk_loadObservationKernel_le_sumStat`,
  `Papers.arxiv_2610_20389.exists_strict_bayesRisk_lt_sumStat`: Bayes load risk dominance and
  strict gap witness.
* `Papers.arxiv_2610_20389.sumSeparation`, `Papers.arxiv_2610_20389.sumSeparation_eq_ebN0`,
  `Papers.arxiv_2610_20389.avgRisk_sumStat_twoPoint_threshold_eq_gaussianQ_half_sumSeparation`,
  `Papers.arxiv_2610_20389.bayesRisk_sumStat_twoPoint_eq_gaussianQ_half_sumSeparation`: scalar
  MAP separation and exact Bayes error `eq:separation` using `ProbabilityTheory.gaussianQ`.

## Source correspondence

* `main.tex` lines 110–129: Section IV (`\label{eq:rmean}`, Proposition 1, Bayes load risk
  comparison, and `\label{eq:separation}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_20389

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### 1. Conditional moments `eq:rmean` and `eq:rcov` -/

private lemma posSemidef_sq_smul_one_real (M : ℕ) (σ : ℝ) :
    ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)).PosSemidef :=
  Matrix.PosSemidef.smul Matrix.PosSemidef.one (sq_nonneg σ)

private noncomputable def loadSignalMap {M : ℕ} (a : ℝ)
    (nz : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  a • multinomialToEuclidean nz.1 + nz.2

private lemma measurable_loadSignalMap {M : ℕ} (a : ℝ) :
    Measurable (loadSignalMap (M := M) a) :=
  (measurable_multinomialToEuclidean.comp measurable_fst).const_smul a |>.add measurable_snd

private lemma map_prod_eq_loadObservationKernel (Kmax M : ℕ) (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (q : Fin (Kmax + 1)) :
    ((multinomialMeasure (q : ℕ) p).prod
      (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)))).map
        (loadSignalMap a) =
      loadObservationKernel Kmax M a σ p q :=
  (loadObservationKernel_eq_map_prod_multinomial_gaussian Kmax M a σ p q).symm

/-- **Conditional Mean of Residual (`eq:rmean`)**: for every load `q`,
`E[R | K = q] = a q P p`. -/
theorem integral_residualStat_loadObservationKernel {Kmax M : ℕ}
    (a σ : ℝ) (p : StdSimplex ℝ≥0 (Fin M)) (q : Fin (Kmax + 1)) :
    ∫ y, residualStat y ∂(loadObservationKernel Kmax M a σ p q) =
      (a * (q : ℝ)) • residualStat (WithLp.toLp 2 (fun m ↦ (p.weights m : ℝ))) := by
  have : IsProbabilityMeasure (multinomialMeasure (q : ℕ) p) :=
    isProbabilityMeasure_multinomialMeasure (q : ℕ) p
  let μN := multinomialMeasure (q : ℕ) p
  let μZ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
    ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))
  let ν := μN.prod μZ
  rw [← map_prod_eq_loadObservationKernel Kmax M a σ p q,
    integral_map (measurable_loadSignalMap a).aemeasurable
      measurable_residualStat.aestronglyMeasurable]
  have hsplit :
      (fun nz : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M) ↦ residualStat (loadSignalMap a nz)) =
      fun nz ↦ a • residualStat (multinomialToEuclidean nz.1) + residualStat nz.2 := by
    ext nz : 1
    simp [loadSignalMap, residualStat_add, residualStat_smul]
  have hint_N0 : Integrable (fun n : Fin M → ℕ ↦ residualStat (multinomialToEuclidean n)) μN :=
    integrable_multinomialMeasure _ (q : ℕ) p
  have hint_Z0 : Integrable residualStat μZ := by
    simpa [residualStat_def] using
      (centeringMatrix M).toEuclideanLin.toContinuousLinearMap.integrable_comp
        (IsGaussian.integrable_id (μ := μZ))
  have hN_int :
      Integrable (fun nz : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M) ↦
        a • residualStat (multinomialToEuclidean nz.1)) ν :=
    (hint_N0.smul a).comp_fst μZ
  have hZ_int :
      Integrable (fun nz : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M) ↦ residualStat nz.2) ν :=
    hint_Z0.comp_snd μN
  have hfst : ν.map Prod.fst = μN := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : ν.map Prod.snd = μZ := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hI1 :
      ∫ nz, residualStat (multinomialToEuclidean nz.1) ∂ν =
        ∫ n, residualStat (multinomialToEuclidean n) ∂μN := by
    have hae : AEStronglyMeasurable
        (fun n : Fin M → ℕ ↦ residualStat (multinomialToEuclidean n)) (ν.map Prod.fst) := by
      rw [hfst]
      exact hint_N0.aestronglyMeasurable
    rw [← hfst, integral_map measurable_fst.aemeasurable hae]
  have hI2 : ∫ nz, residualStat nz.2 ∂ν = ∫ z, residualStat z ∂μZ := by
    have hae : AEStronglyMeasurable residualStat (ν.map Prod.snd) := by
      rw [hsnd]
      exact hint_Z0.aestronglyMeasurable
    rw [← hsnd, integral_map measurable_snd.aemeasurable hae]
  rw [hsplit, integral_add hN_int hZ_int, integral_smul, hI1, hI2]
  have hZ0 : ∫ z, residualStat z ∂μZ = 0 := by
    have hL := (centeringMatrix M).toEuclideanLin.toContinuousLinearMap
      |>.integral_comp_id_comm (IsGaussian.integrable_id (μ := μZ))
    simpa [μZ, residualStat_def] using hL
  have hN_mean :
      ∫ n, residualStat (multinomialToEuclidean n) ∂μN =
        (q : ℝ) • residualStat (WithLp.toLp 2 (fun m ↦ (p.weights m : ℝ))) := by
    let L := (centeringMatrix M).toEuclideanLin.toContinuousLinearMap
    have hL := L.integral_comp_comm (φ := fun z ↦ z)
      ((memLp_id_map_multinomialToEuclidean_multinomialMeasure (q : ℕ) p).integrable one_le_two)
    rw [integral_id_map_multinomialToEuclidean_multinomialMeasure,
      integral_map measurable_multinomialToEuclidean.aemeasurable
        L.continuous.aestronglyMeasurable] at hL
    have heq : (EuclideanSpace.equiv (Fin M) ℝ).symm (fun m ↦ (q : ℝ) * (p.weights m : ℝ)) =
        (q : ℝ) • WithLp.toLp 2 (fun m ↦ (p.weights m : ℝ)) := by
      ext m; simp
    rw [heq, map_smul] at hL
    simpa [L, residualStat_def] using hL
  rw [hN_mean, hZ0, add_zero, smul_smul]

/-- **Conditional Covariance of Residual (`eq:rcov`)**: for `M > 0` and every load `q`,
`Cov(R | K = q) = σ² P + a² q P [Diag(p) - p p^T] P`. -/
theorem covMatrix_map_residualStat_loadObservationKernel {Kmax M : ℕ} (hM : 0 < M)
    (a σ : ℝ) (p : StdSimplex ℝ≥0 (Fin M)) (q : Fin (Kmax + 1)) :
    TauCeti.covMatrix ((loadObservationKernel Kmax M a σ p q).map residualStat) =
      (σ ^ 2) • centeringMatrix M +
        (a ^ 2 * (q : ℝ)) •
          (centeringMatrix M *
            (Matrix.diagonal (fun m ↦ (p.weights m : ℝ)) -
              Matrix.vecMulVec (fun m ↦ (p.weights m : ℝ)) (fun m ↦ (p.weights m : ℝ))) *
            centeringMatrix M) := by
  have : IsProbabilityMeasure (multinomialMeasure (q : ℕ) p) :=
    isProbabilityMeasure_multinomialMeasure (q : ℕ) p
  let μN := multinomialMeasure (q : ℕ) p
  let μZ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
    ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))
  let ν := μN.prod μZ
  have hmap_eq :
      (loadObservationKernel Kmax M a σ p q).map residualStat =
        ν.map (residualStat ∘ loadSignalMap a) := by
    rw [← map_prod_eq_loadObservationKernel Kmax M a σ p q,
      Measure.map_map measurable_residualStat (measurable_loadSignalMap a)]
  rw [hmap_eq]
  ext i j
  rw [TauCeti.covMatrix_apply]
  refine (covariance_map
    (X := fun z : EuclideanSpace ℝ (Fin M) ↦ z i)
    (Y := fun z : EuclideanSpace ℝ (Fin M) ↦ z j)
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.aestronglyMeasurable
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.aestronglyMeasurable
    (measurable_residualStat.comp (measurable_loadSignalMap a)).aemeasurable).trans ?_
  let U : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) :=
    fun nz ↦ a • residualStat (multinomialToEuclidean nz.1)
  let V : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) :=
    fun nz ↦ residualStat nz.2
  have hUV : ∀ k : Fin M,
      (fun nz ↦ (residualStat ∘ loadSignalMap a) nz k) = fun nz ↦ U nz k + V nz k := fun k ↦ by
    ext nz; simp [U, V, loadSignalMap, residualStat_add, residualStat_smul]
  have hUV' : ∀ k : Fin M,
      (fun nz ↦ ((fun z : EuclideanSpace ℝ (Fin M) ↦ z k) ∘ (residualStat ∘ loadSignalMap a)) nz) =
        (fun nz ↦ U nz k) + (fun nz ↦ V nz k) :=
    hUV
  have hmemU0 : ∀ k : Fin M,
      MemLp (fun n : Fin M → ℕ ↦ (a • residualStat (multinomialToEuclidean n)) k) 2 μN :=
    fun k ↦ (memLp_two_iff_integrable_sq_norm Measurable.of_discrete.aestronglyMeasurable).mpr
      (integrable_multinomialMeasure _ (q : ℕ) p)
  have hmemV0 : ∀ k : Fin M,
      MemLp (fun z : EuclideanSpace ℝ (Fin M) ↦ residualStat z k) 2 μZ := fun k ↦ by
    simp only [residualStat_def]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) k).comp
      (centeringMatrix M).toEuclideanLin.toContinuousLinearMap).comp_memLp'
        (IsGaussian.memLp_two_id (μ := μZ))
  have hmemU : ∀ k, MemLp (fun nz ↦ U nz k) 2 ν := fun k ↦ (hmemU0 k).comp_fst μZ
  have hmemV : ∀ k, MemLp (fun nz ↦ V nz k) 2 ν := fun k ↦ (hmemV0 k).comp_snd μN
  have hcov_add :
      cov[fun nz ↦ ((fun z : EuclideanSpace ℝ (Fin M) ↦ z i) ∘
            (residualStat ∘ loadSignalMap a)) nz,
          fun nz ↦ ((fun z : EuclideanSpace ℝ (Fin M) ↦ z j) ∘
            (residualStat ∘ loadSignalMap a)) nz; ν] =
        cov[fun nz ↦ U nz i, fun nz ↦ U nz j; ν] +
          cov[fun nz ↦ V nz i, fun nz ↦ V nz j; ν] := by
    rw [hUV' i, hUV' j,
      covariance_add_left (hmemU i) (hmemV i) ((hmemU j).add (hmemV j)),
      covariance_add_right (hmemU i) (hmemU j) (hmemV j),
      covariance_add_right (hmemV i) (hmemU j) (hmemV j)]
    have hUV0 : cov[fun nz ↦ U nz i, fun nz ↦ V nz j; ν] = 0 :=
      covariance_fst_snd_prod (hmemU0 i) (hmemV0 j)
    have hVU0 : cov[fun nz ↦ V nz i, fun nz ↦ U nz j; ν] = 0 := by
      rw [covariance_comm]
      exact covariance_fst_snd_prod (hmemU0 j) (hmemV0 i)
    rw [hUV0, hVU0]
    ring
  have hV_cov : cov[fun nz ↦ V nz i, fun nz ↦ V nz j; ν] = ((σ ^ 2) • centeringMatrix M) i j := by
    have hZ_map : μZ.map residualStat =
        multivariateGaussian 0 ((σ ^ 2) • centeringMatrix M) := by
      have h := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
        (posSemidef_sq_smul_one_real M σ) (centeringMatrix M) 0
      simpa [μZ, residualStat_def, centeringMatrix_transpose, centeringMatrix_mul_self hM] using h
    have hV_eq :
        cov[fun nz ↦ V nz i, fun nz ↦ V nz j; ν] =
          TauCeti.covMatrix (μZ.map residualStat) i j := by
      have h1 :
          cov[fun nz : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M) ↦ residualStat nz.2 i,
              fun nz ↦ residualStat nz.2 j; ν] =
            cov[fun z : EuclideanSpace ℝ (Fin M) ↦ residualStat z i,
                fun z ↦ residualStat z j; ν.map Prod.snd] :=
        (covariance_map
          (X := fun z : EuclideanSpace ℝ (Fin M) ↦ residualStat z i)
          (Y := fun z : EuclideanSpace ℝ (Fin M) ↦ residualStat z j)
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
            measurable_residualStat).aestronglyMeasurable
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
            measurable_residualStat).aestronglyMeasurable
          measurable_snd.aemeasurable).symm
      have hsnd : ν.map Prod.snd = μZ := by
        rw [Measure.map_snd_prod, measure_univ, one_smul]
      have h2 :
          cov[fun z : EuclideanSpace ℝ (Fin M) ↦ residualStat z i,
              fun z ↦ residualStat z j; μZ] =
            cov[fun z : EuclideanSpace ℝ (Fin M) ↦ z i,
                fun z ↦ z j; μZ.map residualStat] :=
        (covariance_map
          (X := fun z : EuclideanSpace ℝ (Fin M) ↦ z i)
          (Y := fun z : EuclideanSpace ℝ (Fin M) ↦ z j)
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.aestronglyMeasurable
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.aestronglyMeasurable
          measurable_residualStat.aemeasurable).symm
      rw [TauCeti.covMatrix_apply, ← h2, ← hsnd]
      exact h1
    rw [hV_eq, hZ_map, TauCeti.Probability.covMatrix_multivariateGaussian 0
      ((centeringMatrix_posSemidef hM).smul (sq_nonneg σ))]
  have hU_cov :
      cov[fun nz ↦ U nz i, fun nz ↦ U nz j; ν] =
        ((a ^ 2 * (q : ℝ)) •
          (centeringMatrix M *
            (Matrix.diagonal (fun m ↦ (p.weights m : ℝ)) -
              Matrix.vecMulVec (fun m ↦ (p.weights m : ℝ)) (fun m ↦ (p.weights m : ℝ))) *
            centeringMatrix M)) i j := by
    let μE := μN.map multinomialToEuclidean
    have hU_map :
        cov[fun nz ↦ U nz i, fun nz ↦ U nz j; ν] =
          cov[fun x : EuclideanSpace ℝ (Fin M) ↦ a * residualStat x i,
            fun x : EuclideanSpace ℝ (Fin M) ↦ a * residualStat x j; μE] := by
      have hfst : ν.map Prod.fst = μN := by
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      have h1 :
          cov[fun nz : (Fin M → ℕ) × EuclideanSpace ℝ (Fin M) ↦
                a * residualStat (multinomialToEuclidean nz.1) i,
              fun nz ↦ a * residualStat (multinomialToEuclidean nz.1) j; ν] =
            cov[fun n : Fin M → ℕ ↦ a * residualStat (multinomialToEuclidean n) i,
                fun n ↦ a * residualStat (multinomialToEuclidean n) j; ν.map Prod.fst] :=
        (covariance_map
          (X := fun n : Fin M → ℕ ↦ a * residualStat (multinomialToEuclidean n) i)
          (Y := fun n : Fin M → ℕ ↦ a * residualStat (multinomialToEuclidean n) j)
          Measurable.of_discrete.aestronglyMeasurable
          Measurable.of_discrete.aestronglyMeasurable measurable_fst.aemeasurable).symm
      have h2 :
          cov[fun n : Fin M → ℕ ↦ a * residualStat (multinomialToEuclidean n) i,
              fun n ↦ a * residualStat (multinomialToEuclidean n) j; μN] =
            cov[fun x : EuclideanSpace ℝ (Fin M) ↦ a * residualStat x i,
                fun x ↦ a * residualStat x j; μE] :=
        (covariance_map
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
            measurable_residualStat).const_mul a).aestronglyMeasurable
          (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
            measurable_residualStat).const_mul a).aestronglyMeasurable
          measurable_multinomialToEuclidean.aemeasurable).symm
      rw [← h2, ← hfst]
      exact h1
    rw [hU_map, covariance_const_mul_left, covariance_const_mul_right]
    have hmemE := memLp_id_map_multinomialToEuclidean_multinomialMeasure (q : ℕ) p
    have hcoord : ∀ k, MemLp (fun x : EuclideanSpace ℝ (Fin M) ↦ x k) 2 μE := fun k ↦ by
      simpa [μE] using hmemE.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
    have hlin : ∀ k (x : EuclideanSpace ℝ (Fin M)),
        residualStat x k = ∑ l, centeringMatrix M k l * x l := by
      intro k x
      simp [residualStat_apply, sumStat_apply, centeringMatrix_apply, sub_mul,
        Finset.sum_sub_distrib, Finset.mul_sum]
    simp_rw [hlin]
    rw [covariance_fun_sum_fun_sum (fun l ↦ (hcoord l).const_mul _)
      (fun l' ↦ (hcoord l').const_mul _)]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right]
    have hcov_E : ∀ l l',
        cov[fun x : EuclideanSpace ℝ (Fin M) ↦ x l, fun x ↦ x l'; μE] =
          (q : ℝ) * ((Matrix.diagonal (fun m ↦ (p.weights m : ℝ))) l l' -
            (p.weights l : ℝ) * (p.weights l' : ℝ)) := fun l l' ↦ by
      convert covariance_eval_map_multinomialToEuclidean_multinomialMeasure (q : ℕ) p l l'
    simp_rw [hcov_E]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ ?_
    have htr : centeringMatrix M j l' = centeringMatrix M l' j :=
      congr_fun (congr_fun (centeringMatrix_transpose M) l') j
    rw [htr]
    ring
  rw [hcov_add, hV_cov, hU_cov, Matrix.add_apply]
  ring

/-- Uniform-message specialization of `eq:rmean` (`p_m = 1 / M` for all `m`): `E[R | K = q] = 0`. -/
theorem integral_residualStat_loadObservationKernel_uniform {Kmax M : ℕ} (hM : 0 < M)
    (a σ : ℝ) (p : StdSimplex ℝ≥0 (Fin M)) (hp : ∀ m, (p.weights m : ℝ) = (M : ℝ)⁻¹)
    (q : Fin (Kmax + 1)) :
    ∫ y, residualStat y ∂(loadObservationKernel Kmax M a σ p q) = 0 := by
  rw [integral_residualStat_loadObservationKernel]
  have hp_eq : WithLp.toLp 2 (fun m ↦ (p.weights m : ℝ)) = (M : ℝ)⁻¹ • onesVec M := by
    ext m
    simp [hp m]
  rw [hp_eq, residualStat_smul_onesVec hM, smul_zero]

/-- Uniform-message specialization of `eq:rcov` (`p_m = 1 / M` for all `m`):
`Cov(R | K = q) = (σ² + a² q / M) P`. -/
theorem covMatrix_map_residualStat_loadObservationKernel_uniform {Kmax M : ℕ} (hM : 0 < M)
    (a σ : ℝ) (p : StdSimplex ℝ≥0 (Fin M)) (hp : ∀ m, (p.weights m : ℝ) = (M : ℝ)⁻¹)
    (q : Fin (Kmax + 1)) :
    TauCeti.covMatrix ((loadObservationKernel Kmax M a σ p q).map residualStat) =
      (σ ^ 2 + a ^ 2 * (q : ℝ) / (M : ℝ)) • centeringMatrix M := by
  rw [covMatrix_map_residualStat_loadObservationKernel hM]
  have hdiag :
      Matrix.diagonal (fun m ↦ (p.weights m : ℝ)) =
        (M : ℝ)⁻¹ • (1 : Matrix (Fin M) (Fin M) ℝ) := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, hp]
  have hvec :
      Matrix.vecMulVec (fun m ↦ (p.weights m : ℝ)) (fun m ↦ (p.weights m : ℝ)) =
        ((M : ℝ)⁻¹ ^ 2) • Matrix.of (fun _ _ : Fin M ↦ (1 : ℝ)) := by
    ext i j
    simp [Matrix.vecMulVec_apply, hp, sq]
  have hP_ones : centeringMatrix M * Matrix.of (fun _ _ : Fin M ↦ (1 : ℝ)) = 0 := by
    ext i j
    have hrow := congr_fun (centeringMatrix_mulVec_one hM) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hrow
  rw [hdiag, hvec, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, centeringMatrix_mul_self hM, Matrix.mul_smul, hP_ones, smul_zero,
    Matrix.zero_mul, sub_zero, smul_smul, add_smul]
  congr 2

/-! ### 2. Proposition 1: Non-sufficiency of the sum-only statistic `T` -/

/-- A probability simplex `p` is nondegenerate when at least two distinct coordinates carry
positive probability mass (`p` is not a point mass). -/
def IsNondegenerateSimplex {ι : Type*} (p : StdSimplex ℝ≥0 ι) : Prop :=
  ∃ i j : ι, i ≠ j ∧ 0 < p.weights i ∧ 0 < p.weights j

theorem isNondegenerateSimplex_def {ι : Type*} (p : StdSimplex ℝ≥0 ι) :
    IsNondegenerateSimplex p ↔ ∃ i j : ι, i ≠ j ∧ 0 < p.weights i ∧ 0 < p.weights j := by
  rfl

/-- A probability simplex `p` is nondegenerate iff every coordinate has mass strictly less than
`1`. -/
theorem isNondegenerateSimplex_iff_forall_lt_one {ι : Type*}
    (p : StdSimplex ℝ≥0 ι) :
    IsNondegenerateSimplex p ↔ ∀ i : ι, (p.weights i : ℝ) < 1 := by
  have hsum : ∑ m ∈ p.weights.support, (p.weights m : ℝ) = 1 := by
    have h1 : ∑ m ∈ p.weights.support, p.weights m = 1 := p.total
    exact_mod_cast h1
  constructor
  · rintro ⟨i, j, hij, hpi, hpj⟩ k
    have hi : i ∈ p.weights.support := Finsupp.mem_support_iff.mpr hpi.ne'
    have hj : j ∈ p.weights.support := Finsupp.mem_support_iff.mpr hpj.ne'
    by_cases hk : k ∈ p.weights.support
    · by_cases hki : k = i
      · subst hki
        have hle : (p.weights k : ℝ) + (p.weights j : ℝ) ≤
            ∑ m ∈ p.weights.support, (p.weights m : ℝ) :=
          Finset.add_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) hk hj hij
        have hpj_pos : (0 : ℝ) < (p.weights j : ℝ) := NNReal.coe_pos.mpr hpj
        linarith
      · have hle : (p.weights k : ℝ) + (p.weights i : ℝ) ≤
            ∑ m ∈ p.weights.support, (p.weights m : ℝ) :=
          Finset.add_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) hk hi hki
        have hpi_pos : (0 : ℝ) < (p.weights i : ℝ) := NNReal.coe_pos.mpr hpi
        linarith
    · have hk0 : p.weights k = 0 := Finsupp.notMem_support_iff.mp hk
      simp [hk0]
  · intro hlt
    have hne : p.weights.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [hempty, Finset.sum_empty] at hsum
      norm_num at hsum
    obtain ⟨i, hi⟩ := hne
    have hpi : 0 < p.weights i := pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    by_cases hother : ∃ j ∈ p.weights.support, j ≠ i
    · rcases hother with ⟨j, hj, hji⟩
      have hpj : 0 < p.weights j := pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      exact ⟨i, j, hji.symm, hpi, hpj⟩
    · exfalso
      push Not at hother
      have hs : ∑ m ∈ p.weights.support, (p.weights m : ℝ) = (p.weights i : ℝ) := by
        rw [Finset.sum_eq_single i]
        · intro m hm hmi
          exact absurd (hother m hm) hmi
        · intro hni
          exact absurd hi hni
      have hlti := hlt i
      linarith

/-- Bayesian measure-theoretic sufficiency of a statistic `T : 𝒳 → 𝒯` of observation `Y : Ω → 𝒳`
for parameter `K : Ω → Θ` under joint probability measure `P`: `K` and `Y` are conditionally
independent given `T(Y)` (`main.tex` line 119; distinct from frequentist parametric sufficiency
`ProbabilityTheory.IsSufficientStatistic` in `PaperLib.Statistics.Sufficiency.Factorization`). -/
def IsSufficientStatistic {Ω Θ 𝒳 𝒯 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Θ] [MeasurableSpace 𝒳] [MeasurableSpace 𝒯] (P : Measure Ω)
    [IsFiniteMeasure P] (K : Ω → Θ) (Y : Ω → 𝒳) (T : 𝒳 → 𝒯)
    (hY : Measurable Y) (hT : Measurable T) : Prop :=
  CondIndepFun (MeasurableSpace.comap (T ∘ Y) inferInstance) (hT.comp hY).comap_le K Y P

theorem isSufficientStatistic_def {Ω Θ 𝒳 𝒯 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Θ] [MeasurableSpace 𝒳] [MeasurableSpace 𝒯] (P : Measure Ω)
    [IsFiniteMeasure P] (K : Ω → Θ) (Y : Ω → 𝒳) (T : 𝒳 → 𝒯)
    (hY : Measurable Y) (hT : Measurable T) :
    IsSufficientStatistic P K Y T hY hT ↔
      CondIndepFun (MeasurableSpace.comap (T ∘ Y) inferInstance) (hT.comp hY).comap_le K Y P := by
  rfl

/-- **Proposition 1 (`arXiv:2610.20389v1`, Section IV)**: if at least two loads have positive
prior probability, `M ≥ 2`, `a > 0`, `σ > 0`, and `p` is nondegenerate, then the sum-only
statistic `T = sumStat Y` is not sufficient for the active user load `K`. -/
theorem proposition1_sumStat_not_sufficient {Kmax M : ℕ}
    {π : StdSimplex ℝ≥0 (Fin (Kmax + 1))}
    (hq : ∃ q₁ q₂ : Fin (Kmax + 1), q₁ ≠ q₂ ∧ 0 < π.weights q₁ ∧ 0 < π.weights q₂)
    (hM : 2 ≤ M) {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    {p : StdSimplex ℝ≥0 (Fin M)} (hp : IsNondegenerateSimplex p) :
    ¬ IsSufficientStatistic (uraModelGenMeasure π p σ) genLoad (genSignal a) sumStat
      (measurable_genSignal a) measurable_sumStat := by
  intro hSuff
  rcases hq with ⟨q₁, q₂, hq12, hπ1, hπ2⟩
  have hM_pos : 0 < M := by omega
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  let Ω := (Fin (Kmax + 1) × (Fin M → ℕ)) × EuclideanSpace ℝ (Fin M)
  let μ : Measure Ω := uraModelGenMeasure π p σ
  let T : Ω → ℝ := sumStat ∘ genSignal (Kmax := Kmax) (M := M) a
  let R : Ω → EuclideanSpace ℝ (Fin M) := residualStat ∘ genSignal (Kmax := Kmax) (M := M) a
  have hmT : MeasurableSpace.comap T inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    (measurable_sumStat.comp (measurable_genSignal a)).comap_le
  have : SigmaFinite (μ.trim hmT) := inferInstance
  have hKR_T : CondIndepFun (MeasurableSpace.comap T inferInstance) hmT genLoad R μ :=
    hSuff.comp measurable_id measurable_residualStat
  let v : ℝ≥0 := ⟨M * σ ^ 2, by positivity⟩
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hv0' : (M : ℝ) * σ ^ 2 = 0 := congr_arg NNReal.toReal hv0
    have : 0 < (M : ℝ) * σ ^ 2 := by positivity
    linarith
  have hfiber_joint :
      ∀ (q : Fin (Kmax + 1)) (A : Set ℝ) (B : Set (EuclideanSpace ℝ (Fin M))),
        MeasurableSet A → MeasurableSet B →
          μ.real (genLoad ⁻¹' {q} ∩ R ⁻¹' B ∩ T ⁻¹' A) =
            (loadObservationKernel Kmax M a σ p q).real (residualStat ⁻¹' B) *
              μ.real (genLoad ⁻¹' {q} ∩ T ⁻¹' A) := by
    intro q A B hA hB
    have h1 := uraModelGenMeasure_inter_genLoad_genSignal π p a σ q
      ((measurable_residualStat hB).inter (measurable_sumStat hA))
    have h2 := uraModelGenMeasure_inter_genLoad_genSignal π p a σ q (measurable_sumStat hA)
    have hindep := indepFun_sumStat_residualStat_loadObservationKernel hM_pos a σ p q
    have hprod := indepFun_iff_measure_inter_preimage_eq_mul.mp hindep A B hA hB
    rw [Set.inter_comm (sumStat ⁻¹' A) (residualStat ⁻¹' B)] at hprod
    have h1_real :
        μ.real (genLoad ⁻¹' {q} ∩ R ⁻¹' B ∩ T ⁻¹' A) =
          (π.weights q : ℝ) *
            (loadObservationKernel Kmax M a σ p q).real (residualStat ⁻¹' B ∩ sumStat ⁻¹' A) := by
      have heq_set :
          genLoad ⁻¹' {q} ∩ R ⁻¹' B ∩ T ⁻¹' A =
            genLoad ⁻¹' {q} ∩ (genSignal a) ⁻¹' (residualStat ⁻¹' B ∩ sumStat ⁻¹' A) := by
        ext ω
        simp [R, T, Set.inter_assoc]
      rw [heq_set, Measure.real, h1, ENNReal.toReal_mul, ENNReal.coe_toReal, Measure.real]
    have h2_real :
        μ.real (genLoad ⁻¹' {q} ∩ T ⁻¹' A) =
          (π.weights q : ℝ) * (loadObservationKernel Kmax M a σ p q).real (sumStat ⁻¹' A) := by
      have heq_set :
          genLoad ⁻¹' {q} ∩ T ⁻¹' A = genLoad ⁻¹' {q} ∩ (genSignal a) ⁻¹' (sumStat ⁻¹' A) := rfl
      rw [heq_set, Measure.real, h2, ENNReal.toReal_mul, ENNReal.coe_toReal, Measure.real]
    have hprod_real :
        (loadObservationKernel Kmax M a σ p q).real (residualStat ⁻¹' B ∩ sumStat ⁻¹' A) =
          (loadObservationKernel Kmax M a σ p q).real (residualStat ⁻¹' B) *
            (loadObservationKernel Kmax M a σ p q).real (sumStat ⁻¹' A) := by
      have h := congr_arg ENNReal.toReal hprod
      rw [ENNReal.toReal_mul, mul_comm] at h
      simpa only [Measure.real] using h
    rw [h1_real, h2_real, hprod_real]
    ring
  have hfiber_T :
      ∀ (q : Fin (Kmax + 1)) (A : Set ℝ), MeasurableSet A →
        μ (genLoad ⁻¹' {q} ∩ T ⁻¹' A) =
          (π.weights q : ℝ≥0∞) * gaussianReal (a * (q : ℝ)) v A := by
    intro q A hA
    have h1 := uraModelGenMeasure_inter_genLoad_genSignal π p a σ q (measurable_sumStat hA)
    have hmap := map_sumStat_loadObservationKernel Kmax M a σ p q
    rw [← Measure.map_apply measurable_sumStat hA, hmap] at h1
    exact h1
  have hlaw_R_eq :
      (loadObservationKernel Kmax M a σ p q₁).map residualStat =
        (loadObservationKernel Kmax M a σ p q₂).map residualStat := by
    ext B hB
    rw [Measure.map_apply measurable_residualStat hB, Measure.map_apply measurable_residualStat hB]
    set c : Fin (Kmax + 1) → ℝ := fun q ↦
      (loadObservationKernel Kmax M a σ p q).real (residualStat ⁻¹' B)
    let g : Ω → ℝ :=
      condExp (MeasurableSpace.comap T inferInstance) μ ((R ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)))
    have hg_meas : StronglyMeasurable[MeasurableSpace.comap T inferInstance] g :=
      stronglyMeasurable_condExp
    have hg_int : Integrable g μ := integrable_condExp
    have hway1 :
        ∀ (q : Fin (Kmax + 1)) (A : Set ℝ), MeasurableSet A →
          ∫ ω in genLoad ⁻¹' {q} ∩ T ⁻¹' A, g ω ∂μ =
            c q * μ.real (genLoad ⁻¹' {q} ∩ T ⁻¹' A) := by
      intro q A hA
      have hmTA : MeasurableSet[MeasurableSpace.comap T inferInstance] (T ⁻¹' A) := ⟨A, hA, rfl⟩
      have hq_meas : MeasurableSet (genLoad (Kmax := Kmax) (M := M) ⁻¹' {q}) :=
        measurable_genLoad (MeasurableSet.singleton q)
      have hq_ind_int : Integrable ((genLoad ⁻¹' {q}).indicator (fun _ : Ω ↦ (1 : ℝ))) μ :=
        (integrable_const (1 : ℝ)).indicator hq_meas
      have hq_mul_int :
          Integrable ((genLoad ⁻¹' {q}).indicator (fun _ : Ω ↦ (1 : ℝ)) * g) μ :=
        hg_int.bdd_mul (c := (1 : ℝ)) (measurable_const.indicator hq_meas).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ by
            by_cases hω : ω ∈ genLoad ⁻¹' {q} <;> simp [hω])
      have hpull :
          μ[(genLoad ⁻¹' {q}).indicator (fun _ : Ω ↦ (1 : ℝ)) * g |
              MeasurableSpace.comap T inferInstance] =ᵐ[μ]
            μ[(genLoad ⁻¹' {q}).indicator (fun _ : Ω ↦ (1 : ℝ)) |
              MeasurableSpace.comap T inferInstance] * g :=
        condExp_mul_of_stronglyMeasurable_right hg_meas hq_mul_int hq_ind_int
      have hce_q := (condIndepFun_iff_condExp_inter_preimage_eq_mul measurable_genLoad
        (measurable_residualStat.comp (measurable_genSignal a))).mp hKR_T {q} B
        (MeasurableSet.singleton q) hB
      have hce_q' :
          μ[(genLoad ⁻¹' {q}).indicator (fun _ : Ω ↦ (1 : ℝ)) |
              MeasurableSpace.comap T inferInstance] * g =ᵐ[μ]
            μ[(genLoad ⁻¹' {q} ∩ R ⁻¹' B).indicator (fun _ : Ω ↦ (1 : ℝ)) |
              MeasurableSpace.comap T inferInstance] :=
        hce_q.symm
      have hset_int1 :
          ∫ ω in T ⁻¹' A, ((genLoad ⁻¹' {q}).indicator (fun _ : Ω ↦ (1 : ℝ)) * g) ω ∂μ =
            ∫ ω in T ⁻¹' A,
              μ[(genLoad ⁻¹' {q}).indicator (fun _ : Ω ↦ (1 : ℝ)) * g |
                MeasurableSpace.comap T inferInstance] ω ∂μ :=
        (setIntegral_condExp hmT hq_mul_int hmTA).symm
      have hqB_meas : MeasurableSet (genLoad ⁻¹' {q} ∩ R ⁻¹' B) :=
        hq_meas.inter ((measurable_residualStat.comp (measurable_genSignal a)) hB)
      have hset_int2 :
          ∫ ω in T ⁻¹' A,
              μ[(genLoad ⁻¹' {q} ∩ R ⁻¹' B).indicator (fun _ : Ω ↦ (1 : ℝ)) |
                MeasurableSpace.comap T inferInstance] ω ∂μ =
            ∫ ω in T ⁻¹' A,
              (genLoad ⁻¹' {q} ∩ R ⁻¹' B).indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∂μ :=
        setIntegral_condExp hmT ((integrable_const (1 : ℝ)).indicator hqB_meas) hmTA
      have hlhs :
          ∫ ω in T ⁻¹' A, ((genLoad ⁻¹' {q}).indicator (fun _ : Ω ↦ (1 : ℝ)) * g) ω ∂μ =
            ∫ ω in genLoad ⁻¹' {q} ∩ T ⁻¹' A, g ω ∂μ := by
        rw [Set.inter_comm (genLoad ⁻¹' {q}) (T ⁻¹' A), ← setIntegral_indicator hq_meas]
        refine setIntegral_congr_fun (hmT _ hmTA) fun ω _ ↦ ?_
        by_cases hω : ω ∈ genLoad ⁻¹' {q} <;> simp [hω]
      have hrhs :
          ∫ ω in T ⁻¹' A,
              (genLoad ⁻¹' {q} ∩ R ⁻¹' B).indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∂μ =
            μ.real (genLoad ⁻¹' {q} ∩ R ⁻¹' B ∩ T ⁻¹' A) := by
        rw [setIntegral_indicator hqB_meas, setIntegral_const, smul_eq_mul, mul_one,
          Set.inter_comm (T ⁻¹' A), Set.inter_assoc]
      rw [← hlhs, hset_int1, setIntegral_congr_ae (hmT _ hmTA) (hpull.mono fun ω hω _ ↦ hω),
        setIntegral_congr_ae (hmT _ hmTA) (hce_q'.mono fun ω hω _ ↦ hω),
        hset_int2, hrhs, hfiber_joint q A B hA hB]
    have hnull_q2_of_strict :
        ∀ (S : Set Ω) (hSm : MeasurableSet[MeasurableSpace.comap T inferInstance] S),
          ((∀ ω ∈ S, c q₁ < g ω) ∨ (∀ ω ∈ S, g ω < c q₁)) → μ (genLoad ⁻¹' {q₂} ∩ S) = 0 := by
      intro S hSm hsign
      rcases hSm with ⟨A, hA, rfl⟩
      have hS_meas : MeasurableSet (genLoad ⁻¹' {q₁} ∩ T ⁻¹' A) :=
        (measurable_genLoad (MeasurableSet.singleton q₁)).inter
          ((measurable_sumStat.comp (measurable_genSignal a)) hA)
      have hint0 : ∫ ω in genLoad ⁻¹' {q₁} ∩ T ⁻¹' A, (g ω - c q₁) ∂μ = 0 := by
        rw [integral_sub hg_int.integrableOn (integrableOn_const (hs := measure_ne_top _ _)),
          hway1 q₁ A hA, setIntegral_const, smul_eq_mul]
        ring
      have hae0 : ∀ᵐ ω ∂(μ.restrict (genLoad ⁻¹' {q₁} ∩ T ⁻¹' A)), g ω - c q₁ = 0 := by
        rcases hsign with hgt | hlt
        · refine (integral_eq_zero_iff_of_nonneg_ae ?_
            (hg_int.sub (integrable_const _)).integrableOn).mp hint0
          exact (ae_restrict_iff' hS_meas).mpr
            (Filter.Eventually.of_forall fun ω hω ↦ sub_nonneg.mpr (le_of_lt (hgt ω hω.2)))
        · have hint0' : ∫ ω in genLoad ⁻¹' {q₁} ∩ T ⁻¹' A, (c q₁ - g ω) ∂μ = 0 := by
            have hneg : (fun ω ↦ c q₁ - g ω) = fun ω ↦ -(g ω - c q₁) := by ext ω; ring
            rw [hneg, integral_neg, hint0, neg_zero]
          have h0 := (integral_eq_zero_iff_of_nonneg_ae ?_
            ((integrable_const _).sub hg_int).integrableOn).mp hint0'
          · exact h0.mono fun ω hω ↦ by
              dsimp only [Pi.sub_apply, Pi.zero_apply] at hω
              linarith
          · exact (ae_restrict_iff' hS_meas).mpr
              (Filter.Eventually.of_forall fun ω hω ↦ sub_nonneg.mpr (le_of_lt (hlt ω hω.2)))
      rw [ae_restrict_iff' hS_meas, ae_iff] at hae0
      have hq1_zero : μ (genLoad ⁻¹' {q₁} ∩ T ⁻¹' A) = 0 := by
        rw [← nonpos_iff_eq_zero]
        refine le_trans (measure_mono fun ω hω ↦ ?_) (le_of_eq hae0)
        intro himp
        have h0 : g ω - c q₁ = 0 := himp hω
        rcases hsign with hgt | hlt
        · exact (hgt ω hω.2).ne' (sub_eq_zero.mp h0)
        · exact (hlt ω hω.2).ne (sub_eq_zero.mp h0)
      rw [hfiber_T q₁ A hA, mul_eq_zero] at hq1_zero
      have hπ1_ne : (π.weights q₁ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hπ1.ne'
      have hg1_zero : gaussianReal (a * (q₁ : ℝ)) v A = 0 := hq1_zero.resolve_left hπ1_ne
      have hg2_zero : gaussianReal (a * (q₂ : ℝ)) v A = 0 :=
        gaussianReal_absolutelyContinuous (a * (q₂ : ℝ)) hv_ne
          ((gaussianReal_absolutelyContinuous' (a * (q₁ : ℝ)) hv_ne) hg1_zero)
      rw [hfiber_T q₂ A hA, hg2_zero, mul_zero]
    have hae_q2 : ∀ᵐ ω ∂(μ.restrict (genLoad ⁻¹' {q₂})), g ω = c q₁ := by
      rw [ae_restrict_iff' (measurable_genLoad (MeasurableSet.singleton q₂)), ae_iff]
      have hsub :
          {ω | ¬(ω ∈ genLoad ⁻¹' {q₂} → g ω = c q₁)} ⊆
            (genLoad ⁻¹' {q₂} ∩ {ω | c q₁ < g ω}) ∪ (genLoad ⁻¹' {q₂} ∩ {ω | g ω < c q₁}) := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, not_imp] at hω
        rcases lt_trichotomy (g ω) (c q₁) with hlt | heq | hgt
        · exact Or.inr ⟨hω.1, hlt⟩
        · exact absurd heq hω.2
        · exact Or.inl ⟨hω.1, hgt⟩
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · exact hnull_q2_of_strict _ (hg_meas.measurable measurableSet_Ioi) (Or.inl fun _ h ↦ h)
      · exact hnull_q2_of_strict _ (hg_meas.measurable measurableSet_Iio) (Or.inr fun _ h ↦ h)
    have hint_q2 : ∫ ω in genLoad ⁻¹' {q₂}, g ω ∂μ = c q₁ * μ.real (genLoad ⁻¹' {q₂}) := by
      rw [setIntegral_congr_ae (measurable_genLoad (MeasurableSet.singleton q₂))
        ((ae_restrict_iff' (measurable_genLoad (MeasurableSet.singleton q₂))).mp hae_q2),
        setIntegral_const, smul_eq_mul, mul_comm]
    have hint_q2' : ∫ ω in genLoad ⁻¹' {q₂}, g ω ∂μ = c q₂ * μ.real (genLoad ⁻¹' {q₂}) := by
      simpa using hway1 q₂ Set.univ MeasurableSet.univ
    have hq2_meas : μ (genLoad ⁻¹' {q₂}) = (π.weights q₂ : ℝ≥0∞) := by
      simpa using hfiber_T q₂ Set.univ MeasurableSet.univ
    have hq2_pos : 0 < μ.real (genLoad ⁻¹' {q₂}) := by
      rw [Measure.real, hq2_meas, ENNReal.coe_toReal]
      exact NNReal.coe_pos.mpr hπ2
    have hceq : c q₁ = c q₂ := mul_right_cancel₀ hq2_pos.ne' (hint_q2.symm.trans hint_q2')
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hceq
  let pVec : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun m ↦ (p.weights m : ℝ))
  by_cases hPp : residualStat pVec = 0
  · have hp_unif : ∀ m, (p.weights m : ℝ) = (M : ℝ)⁻¹ := by
      intro m
      have hm := congr_fun (congr_arg WithLp.ofLp hPp) m
      simp only [residualStat_apply, sumStat_apply, pVec, PiLp.zero_apply] at hm
      have hsum : ∑ i : Fin M, (p.weights i : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
      rw [hsum, mul_one, sub_eq_zero] at hm
      exact hm
    have hcov1 := covMatrix_map_residualStat_loadObservationKernel_uniform hM_pos a σ p hp_unif q₁
    have hcov2 := covMatrix_map_residualStat_loadObservationKernel_uniform hM_pos a σ p hp_unif q₂
    rw [hlaw_R_eq] at hcov1
    have hcov_eq :
        (σ ^ 2 + a ^ 2 * (q₁ : ℝ) / (M : ℝ)) • centeringMatrix M =
          (σ ^ 2 + a ^ 2 * (q₂ : ℝ) / (M : ℝ)) • centeringMatrix M :=
      hcov1.symm.trans hcov2
    rcases hp with ⟨i, j, hij, _, _⟩
    have hent := congr_fun (congr_fun hcov_eq i) j
    simp only [Matrix.smul_apply, centeringMatrix_apply, hij, ↓reduceIte, zero_sub, smul_eq_mul]
      at hent
    have hcoeff : σ ^ 2 + a ^ 2 * (q₁ : ℝ) / (M : ℝ) = σ ^ 2 + a ^ 2 * (q₂ : ℝ) / (M : ℝ) :=
      mul_right_cancel₀ (neg_ne_zero.mpr (inv_ne_zero hM_ne)) hent
    have hq_real : (q₁ : ℝ) = (q₂ : ℝ) := by
      have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
      have h1 : a ^ 2 * (q₁ : ℝ) / (M : ℝ) = a ^ 2 * (q₂ : ℝ) / (M : ℝ) := by linarith
      exact mul_left_cancel₀ ha2 (div_left_inj₀ hM_ne |>.mp h1)
    exact hq12 (Fin.ext (Nat.cast_injective hq_real))
  · have hint1 :
        ∫ r, r ∂((loadObservationKernel Kmax M a σ p q₁).map residualStat) =
          ∫ r, r ∂((loadObservationKernel Kmax M a σ p q₂).map residualStat) := by
      rw [hlaw_R_eq]
    change (∫ r, id r ∂((loadObservationKernel Kmax M a σ p q₁).map residualStat)) =
        ∫ r, id r ∂((loadObservationKernel Kmax M a σ p q₂).map residualStat) at hint1
    rw [integral_map measurable_residualStat.aemeasurable aestronglyMeasurable_id,
      integral_map measurable_residualStat.aemeasurable aestronglyMeasurable_id] at hint1
    dsimp only [Function.comp_apply, id_eq] at hint1
    rw [integral_residualStat_loadObservationKernel,
      integral_residualStat_loadObservationKernel] at hint1
    have hq_real : (q₁ : ℝ) = (q₂ : ℝ) :=
      mul_left_cancel₀ ha.ne' (smul_left_injective ℝ hPp hint1)
    exact hq12 (Fin.ext (Nat.cast_injective hq_real))

/-! ### 3. Bayes load risk dominance and strict gap witness -/

/-- Standard 0-1 classification loss `ℓ(q, q̂) = 0` if `q = q̂` and `1` otherwise. -/
def zeroOneLoss {Θ : Type*} [DecidableEq Θ] (q qhat : Θ) : ℝ≥0∞ :=
  if q = qhat then 0 else 1

theorem zeroOneLoss_def {Θ : Type*} [DecidableEq Θ] (q qhat : Θ) :
    zeroOneLoss q qhat = if q = qhat then 0 else 1 := by
  rfl

@[simp, grind =]
theorem zeroOneLoss_apply {Θ : Type*} [DecidableEq Θ] (q qhat : Θ) :
    zeroOneLoss q qhat = if q = qhat then 0 else 1 := by
  rfl

/-- **Data-Processing Bayes Risk Dominance (`main.tex` line 121)**: full-vector Bayes 0-1 load
risk under `Y` is always bounded above by sum-based Bayes 0-1 load risk under `T = sumStat Y`. -/
theorem bayesRisk_loadObservationKernel_le_sumStat (Kmax M : ℕ) (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) :
    bayesRisk zeroOneLoss (loadObservationKernel Kmax M a σ p) (categoricalMeasure π) ≤
      bayesRisk zeroOneLoss ((loadObservationKernel Kmax M a σ p).map sumStat)
        (categoricalMeasure π) :=
  bayesRisk_le_bayesRisk_map zeroOneLoss (loadObservationKernel Kmax M a σ p)
    (categoricalMeasure π) measurable_sumStat

private lemma gaussianReal_Ici_eq_Ioi (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianReal μ v (Set.Ici x) = gaussianReal μ v (Set.Ioi x) := by
  have hsing : gaussianReal μ v {x} = 0 :=
    gaussianReal_absolutelyContinuous μ hv Real.volume_singleton
  rw [← Set.Ici_sdiff_left]
  exact (measure_sdiff_null hsing).symm

private lemma gaussianReal_Iic_eq_Iio (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianReal μ v (Set.Iic x) = gaussianReal μ v (Set.Iio x) := by
  have hsing : gaussianReal μ v {x} = 0 :=
    gaussianReal_absolutelyContinuous μ hv Real.volume_singleton
  rw [← Set.Iic_sdiff_right]
  exact (measure_sdiff_null hsing).symm

private lemma measureReal_gaussianReal_zero_one_Ioi_three_le :
    (gaussianReal 0 1).real (Set.Ioi 3) ≤
      (1 / 3) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-9 / 2) := by
  rw [← gaussianQ_eq_measureReal_Ioi]
  have hq : gaussianQ 3 < 2 * gaussianPDFReal 0 1 3 / (3 + Real.sqrt (3 ^ 2 + 8 / Real.pi)) :=
    gaussianQ_lt_mitrinovic (by norm_num)
  have hsq : (3 : ℝ) ≤ Real.sqrt (3 ^ 2 + 8 / Real.pi) := by
    have h9 : (3 : ℝ) = Real.sqrt (3 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    conv_lhs => rw [h9]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hden : (6 : ℝ) ≤ 3 + Real.sqrt (3 ^ 2 + 8 / Real.pi) := by linarith
  have hdiv :
      2 * gaussianPDFReal 0 1 3 / (3 + Real.sqrt (3 ^ 2 + 8 / Real.pi)) ≤
        2 * gaussianPDFReal 0 1 3 / 6 :=
    div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ _))
      (by norm_num) hden
  have hpdf3 :
      2 * gaussianPDFReal 0 1 3 / 6 =
        (1 / 3) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-9 / 2) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    ring_nf
  exact le_trans hq.le (hdiv.trans_eq hpdf3)

private lemma avgRisk_zeroOneLoss_categoricalMeasure {Kmax : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Kernel (Fin (Kmax + 1)) 𝒳) (κ : Kernel 𝒳 (Fin (Kmax + 1)))
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) :
    avgRisk zeroOneLoss P κ (categoricalMeasure π) =
      ∑ q : Fin (Kmax + 1), (π.weights q : ℝ≥0∞) * ((κ ∘ₖ P) q {q}ᶜ) := by
  rw [avgRisk, lintegral_fintype]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [categoricalMeasure_singleton, mul_comm]
  congr 1
  have hind : (fun qhat : Fin (Kmax + 1) ↦ zeroOneLoss q qhat) =
      ({q}ᶜ : Set (Fin (Kmax + 1))).indicator 1 := by
    ext qhat
    by_cases hq : q = qhat <;> simp [zeroOneLoss_apply, hq, eq_comm]
  rw [hind, lintegral_indicator_one (MeasurableSet.of_discrete)]

private lemma avgRisk_zeroOneLoss_deterministic_categoricalMeasure {Kmax : ℕ} {𝒳 : Type*}
    [MeasurableSpace 𝒳] (P : Kernel (Fin (Kmax + 1)) 𝒳)
    {dec : 𝒳 → Fin (Kmax + 1)} (hdec : Measurable dec)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) :
    avgRisk zeroOneLoss P (Kernel.deterministic dec hdec) (categoricalMeasure π) =
      ∑ q : Fin (Kmax + 1), (π.weights q : ℝ≥0∞) * P q (dec ⁻¹' {q}ᶜ) := by
  rw [avgRisk_zeroOneLoss_categoricalMeasure]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Kernel.deterministic_comp_eq_map, Kernel.map_apply' P hdec q MeasurableSet.of_discrete]

/-- **Strict Bayes Risk Gap Witness (`main.tex` line 121)**: on `M = 2` with equiprobable loads
`q₁ = 0` and `q₂ = 2` (`Kmax = 2`), `a = 3`, `σ = 1`, and concentrated nondegenerate message
simplex `p = (9999 / 10000, 1 / 10000)`, full-vector Bayes 0-1 load risk is strictly smaller
than sum-based Bayes 0-1 load risk. -/
theorem exists_strict_bayesRisk_lt_sumStat :
    ∃ (Kmax M : ℕ) (a σ : ℝ) (π : StdSimplex ℝ≥0 (Fin (Kmax + 1)))
      (p : StdSimplex ℝ≥0 (Fin M)),
      2 ≤ M ∧ 0 < a ∧ 0 < σ ∧ IsNondegenerateSimplex p ∧
      (∃ q₁ q₂ : Fin (Kmax + 1), q₁ ≠ q₂ ∧ 0 < π.weights q₁ ∧ 0 < π.weights q₂) ∧
      bayesRisk zeroOneLoss (loadObservationKernel Kmax M a σ p) (categoricalMeasure π) <
        bayesRisk zeroOneLoss ((loadObservationKernel Kmax M a σ p).map sumStat)
          (categoricalMeasure π) := by
  let π : StdSimplex ℝ≥0 (Fin 3) :=
    ⟨Finsupp.equivFunOnFinite.symm ![1 / 2, 0, 1 / 2], fun i ↦ by fin_cases i <;> norm_num, by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simp [Fin.sum_univ_three]
      norm_num⟩
  let p : StdSimplex ℝ≥0 (Fin 2) :=
    ⟨Finsupp.equivFunOnFinite.symm ![9999 / 10000, 1 / 10000],
      fun i ↦ by fin_cases i <;> norm_num, by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simp [Fin.sum_univ_two]
      norm_num⟩
  refine ⟨2, 2, 3, 1, π, p, le_rfl, by norm_num, zero_lt_one, ?_, ?_, ?_⟩
  · refine ⟨0, 1, by decide, ?_, ?_⟩ <;> simp [p]
  · refine ⟨0, 2, by decide, ?_, ?_⟩ <;> simp [π]
  · let P := loadObservationKernel 2 2 3 1 p
    let cLow : ℝ := (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-4)
    let cHigh : ℝ := (1 / 3) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-9 / 2) + 1 / 8000
    have hlow_lt_high : cHigh < cLow := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hsqrt4 : Real.sqrt (4 * Real.pi) < 4 := by
        conv_rhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
        exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
      have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hexp4 : Real.exp 4 < 81 := by
        have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h4, show (81 : ℝ) = (3 : ℝ) ^ 4 by norm_num]
        exact pow_lt_pow_left₀ hexp1 (Real.exp_nonneg 1) (by decide)
      have hexp_le : Real.exp (-9 / 2) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by norm_num)
      have hsqrt_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 2 * (Real.sqrt (4 * Real.pi))⁻¹ := by
        have hpos2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
        have h4eq : Real.sqrt (4 * Real.pi) = Real.sqrt 2 * Real.sqrt (2 * Real.pi) := by
          rw [← Real.sqrt_mul (by norm_num)]; ring_nf
        rw [h4eq, inv_le_iff_one_le_mul₀ hpos2]
        have hsq2 : Real.sqrt 2 ≤ 2 := by
          conv_rhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by norm_num)
        have : 2 * (Real.sqrt 2 * Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi) =
            2 / Real.sqrt 2 := by
          field_simp [hpos2.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
        rw [this, le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
        linarith
      have h1 : (1 / 3) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-9 / 2) ≤ (2 / 3) * cLow := by
        have := mul_le_mul hsqrt_le hexp_le (Real.exp_nonneg _) (by positivity)
        dsimp only [cLow]; linarith
      have h2 : (1 / 8000 : ℝ) < (1 / 3) * cLow := by
        have hinv_gt : (1 / 4 : ℝ) < (Real.sqrt (4 * Real.pi))⁻¹ := by
          rw [one_div]
          exact inv_lt_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by positivity)) |>.mpr hsqrt4
        have hexp_gt : (1 / 81 : ℝ) < Real.exp (-4) := by
          rw [Real.exp_neg, one_div]
          exact inv_lt_inv₀ (by norm_num) (Real.exp_pos 4) |>.mpr hexp4
        dsimp only [cLow]; nlinarith
      dsimp only [cHigh]; linarith
    have hproj0 : ∀ (m : EuclideanSpace ℝ (Fin 2)),
        (multivariateGaussian m ((1 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) = gaussianReal (m 0) 1 := by
      intro m
      let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
      let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      have hmap :
          (multivariateGaussian m ((1 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).map L =
            gaussianReal
              (∫ x, L x ∂multivariateGaussian m
                ((1 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
              Var[L; multivariateGaussian m
                ((1 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))].toNNReal :=
        IsGaussian.map_eq_gaussianReal L
      have hint :
          ∫ x, L x ∂multivariateGaussian m
            ((1 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = m 0 := by
        rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian]
        rfl
      have hL_inner : (⇑L) = fun u ↦ ⟪e0, u⟫ := by
        ext u; simp [L, e0, EuclideanSpace.inner_single_left]
      have hvar :
          Var[L; multivariateGaussian m
            ((1 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))] = 1 := by
        rw [← covariance_self L.measurable.aemeasurable, hL_inner,
          ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id e0 e0,
          covarianceBilin_multivariateGaussian (posSemidef_sq_smul_one_real 2 1)]
        simp [e0, PiLp.single_apply, Matrix.mulVec, dotProduct]
      rw [hint, hvar, Real.toNNReal_one] at hmap
      exact hmap
    have hupper : bayesRisk zeroOneLoss P (categoricalMeasure π) ≤ ENNReal.ofReal cHigh := by
      let dec : EuclideanSpace ℝ (Fin 2) → Fin 3 := fun y ↦ if 3 ≤ y 0 then 2 else 0
      have hdec_meas : Measurable dec :=
        Measurable.ite (measurableSet_Ici.preimage
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable)
          measurable_const measurable_const
      refine le_trans (bayesRisk_le_avgRisk zeroOneLoss P (Kernel.deterministic dec hdec_meas)
        (categoricalMeasure π)) ?_
      rw [avgRisk_zeroOneLoss_deterministic_categoricalMeasure, Fin.sum_univ_three]
      have hπ0 : (π.weights 0 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by simp [π]
      have hπ1 : (π.weights 1 : ℝ≥0∞) = 0 := by simp [π]
      have hπ2 : (π.weights 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by simp [π]
      rw [hπ0, hπ1, hπ2, zero_mul, add_zero]
      have hterm0 : P 0 (dec ⁻¹' {0}ᶜ) ≤
          ENNReal.ofReal ((1 / 3) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-9 / 2)) := by
        have hpre0 : dec ⁻¹' {0}ᶜ = {y : EuclideanSpace ℝ (Fin 2) | 3 ≤ y 0} := by
          ext y; simp [dec]
        rw [hpre0]
        have hP0 : P 0 =
            multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
              ((1 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
          have : IsProbabilityMeasure (multinomialMeasure 0 p) :=
            isProbabilityMeasure_multinomialMeasure 0 p
          dsimp only [P]
          rw [loadObservationKernel_eq_bind_multinomial]
          have hae : ∀ᵐ n ∂(multinomialMeasure 0 p), n = 0 := by
            rw [ae_iff]
            have h0 : multinomialMeasure 0 p {n : Fin 2 → ℕ | ∑ i, n i = 0} = 1 :=
              multinomialMeasure_sum_eq 0 p
            have hsub : {n : Fin 2 → ℕ | ¬ n = 0} ⊆ {n : Fin 2 → ℕ | ∑ i, n i = 0}ᶜ := by
              intro n hn hsum; apply hn; ext i
              fin_cases i <;> simp [Fin.sum_univ_two] at hsum ⊢ <;> omega
            refine measure_mono_null hsub ?_
            rw [prob_compl_eq_zero_iff MeasurableSet.of_discrete]; exact h0
          have hm0_zero : multinomialToEuclidean (0 : Fin 2 → ℕ) = 0 := by ext i; simp
          have hcongr :
              (fun n : Fin 2 → ℕ ↦
                multivariateGaussian ((3 : ℝ) • multinomialToEuclidean n)
                  ((1 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) =ᵐ[multinomialMeasure 0 p]
              fun _ ↦ multivariateGaussian 0 ((1 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
            filter_upwards [hae] with n hn; rw [hn, hm0_zero, smul_zero]
          change (fun n : Fin 2 → ℕ ↦
              multivariateGaussian ((3 : ℝ) • multinomialToEuclidean n)
                ((1 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∘ₘ
              multinomialMeasure 0 p = _
          rw [Measure.bind_congr_right hcongr, Measure.bind_const, measure_univ, one_smul]
        rw [hP0]
        have hmap0 :
            multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
              ((1 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
              {y : EuclideanSpace ℝ (Fin 2) | 3 ≤ y 0} =
            gaussianReal 0 1 (Set.Ici 3) := by
          have h0m : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
          rw [← h0m, ← hproj0 0,
            Measure.map_apply (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
              measurableSet_Ici]
          rfl
        rw [hmap0, gaussianReal_Ici_eq_Ioi 0 one_ne_zero 3,
          ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal measureReal_gaussianReal_zero_one_Ioi_three_le
      have hterm2 : P 2 (dec ⁻¹' {2}ᶜ) ≤
          ENNReal.ofReal
            ((1 / 3) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-9 / 2) + 1 / 4000) := by
        have hpre2 : dec ⁻¹' {2}ᶜ = {y : EuclideanSpace ℝ (Fin 2) | y 0 < 3} := by
          ext y; simp [dec]
        rw [hpre2]
        have : IsProbabilityMeasure (multinomialMeasure 2 p) :=
          isProbabilityMeasure_multinomialMeasure 2 p
        dsimp only [P]
        rw [loadObservationKernel_eq_bind_multinomial]
        change ((fun n : Fin 2 → ℕ ↦
            multivariateGaussian ((3 : ℝ) • multinomialToEuclidean n)
              ((1 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∘ₘ
            multinomialMeasure 2 p) ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ⁻¹' Set.Iio 3) ≤ _
        rw [Measure.bind_apply
          (measurableSet_Iio.preimage
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable)
          (Measurable.of_discrete (f := fun n : Fin 2 → ℕ ↦
            multivariateGaussian ((3 : ℝ) • multinomialToEuclidean n)
              ((1 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))).aemeasurable]
        let n0 : Fin 2 → ℕ := ![2, 0]
        have hn0_meas : MeasurableSet ({n0} : Set (Fin 2 → ℕ)) := MeasurableSet.of_discrete
        rw [← lintegral_add_compl _ hn0_meas, lintegral_singleton]
        have hval_n0 :
            multivariateGaussian ((3 : ℝ) • multinomialToEuclidean n0)
                ((1 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
                ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ⁻¹' Set.Iio 3) *
              multinomialMeasure 2 p {n0} ≤
            ENNReal.ofReal ((1 / 3) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-9 / 2)) := by
          have hm0 : ((3 : ℝ) • multinomialToEuclidean n0) 0 = 6 := by simp [n0]; norm_num
          have hmap2 :
              multivariateGaussian ((3 : ℝ) • multinomialToEuclidean n0)
                  ((1 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
                  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ⁻¹' Set.Iio 3) =
                gaussianReal 6 1 (Set.Iio 3) := by
            have h0eq :
                (multivariateGaussian ((3 : ℝ) • multinomialToEuclidean n0)
                  ((1 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
                    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) =
                  gaussianReal 6 1 := by
              rw [hproj0, hm0]
            rw [← h0eq, Measure.map_apply
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable measurableSet_Iio]
          have hsymm : gaussianReal 6 1 (Set.Iio 3) = gaussianReal 0 1 (Set.Ioi 3) := by
            have h1 : (1 : ℝ≥0) = NNReal.mk (1 ^ 2) (sq_nonneg 1) := by ext; norm_num
            have hth : gaussianScaleThreshold 0 1 6 1 = 3 := by
              rw [gaussianScaleThreshold_same_scale 0 6 one_ne_zero]; norm_num
            have hsym := gaussianReal_Ioi_gaussianScaleThreshold_eq_Iio 0 6 zero_lt_one zero_lt_one
            rw [hth, ← h1] at hsym
            exact hsym.symm
          rw [hmap2, hsymm]
          refine le_trans (mul_le_of_le_one_right zero_le prob_le_one) ?_
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal measureReal_gaussianReal_zero_one_Ioi_three_le
        have hval_compl :
            ∫⁻ n in ({n0} : Set (Fin 2 → ℕ))ᶜ,
              multivariateGaussian ((3 : ℝ) • multinomialToEuclidean n)
                ((1 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
                ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ⁻¹' Set.Iio 3) ∂
                (multinomialMeasure 2 p) ≤
              ENNReal.ofReal (1 / 4000) := by
          have hle_one :
              ∫⁻ n in ({n0} : Set (Fin 2 → ℕ))ᶜ,
                multivariateGaussian ((3 : ℝ) • multinomialToEuclidean n)
                  ((1 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
                  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ⁻¹' Set.Iio 3) ∂
                  (multinomialMeasure 2 p) ≤
                multinomialMeasure 2 p ({n0} : Set (Fin 2 → ℕ))ᶜ := by
            refine (lintegral_mono fun _ ↦ prob_le_one).trans_eq (by simp)
          refine le_trans hle_one ?_
          rw [prob_compl_eq_one_sub hn0_meas, multinomialMeasure_singleton]
          have hsum_n0 : ∑ i : Fin 2, n0 i = 2 := by simp [n0, Fin.sum_univ_two]
          simp only [hsum_n0, ↓reduceIte]
          have hw_real : (multinomialWeight p.weights n0).toReal = (9999 / 10000 : ℝ) ^ 2 := by
            have hmult_n0 : Nat.multinomial Finset.univ n0 = 1 := by
              have hspec := Nat.multinomial_spec Finset.univ n0
              have hprod : ∏ m ∈ (Finset.univ : Finset (Fin 2)), (n0 m).factorial = 2 := by
                simp [n0, Fin.prod_univ_two]
              have hsum_fac : (∑ m ∈ (Finset.univ : Finset (Fin 2)), n0 m).factorial = 2 := by
                simp [n0, Fin.sum_univ_two]
              rw [hprod, hsum_fac] at hspec
              omega
            rw [multinomialWeight_toReal, multinomialWeightReal_def, hmult_n0, Fin.prod_univ_two]
            simp [n0, p]
          rw [← ENNReal.ofReal_toReal (multinomialWeight_ne_top p.weights n0), hw_real,
            ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
        refine (add_le_add hval_n0 hval_compl).trans_eq ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      calc
        ENNReal.ofReal (1 / 2) * P 0 (dec ⁻¹' {0}ᶜ) +
            ENNReal.ofReal (1 / 2) * P 2 (dec ⁻¹' {2}ᶜ)
          ≤ ENNReal.ofReal (1 / 2) *
              ENNReal.ofReal ((1 / 3) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-9 / 2)) +
            ENNReal.ofReal (1 / 2) *
              ENNReal.ofReal ((1 / 3) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-9 / 2) +
                1 / 4000) :=
            add_le_add (mul_le_mul_of_nonneg_left hterm0 zero_le)
              (mul_le_mul_of_nonneg_left hterm2 zero_le)
        _ = ENNReal.ofReal cHigh := by
            rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; dsimp only [cHigh]; ring
    have hlower : ENNReal.ofReal cLow ≤
        bayesRisk zeroOneLoss (P.map sumStat) (categoricalMeasure π) := by
      rw [bayesRisk, le_iInf₂_iff]
      intro κ _
      rw [avgRisk_zeroOneLoss_categoricalMeasure, Fin.sum_univ_three]
      have hπ0 : (π.weights 0 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by simp [π]
      have hπ1 : (π.weights 1 : ℝ≥0∞) = 0 := by simp [π]
      have hπ2 : (π.weights 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by simp [π]
      rw [hπ0, hπ1, hπ2, zero_mul, add_zero, ← mul_add]
      have hP0_T : (P.map sumStat) 0 = gaussianReal 0 2 := by
        dsimp only [P]
        rw [Kernel.map_apply _ measurable_sumStat, map_sumStat_loadObservationKernel]
        simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, mul_zero, Nat.cast_ofNat,
          one_pow, mul_one]
        congr 1
      have hP2_T : (P.map sumStat) 2 = gaussianReal 6 2 := by
        dsimp only [P]
        rw [Kernel.map_apply _ measurable_sumStat, map_sumStat_loadObservationKernel]
        simp only [Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.cast_ofNat, one_pow, mul_one]
        congr 1; norm_num
      rw [Kernel.comp_apply, Kernel.comp_apply, hP0_T, hP2_T,
        Measure.bind_apply MeasurableSet.of_discrete κ.measurable.aemeasurable,
        Measure.bind_apply MeasurableSet.of_discrete κ.measurable.aemeasurable]
      have hsum_ge :
          ENNReal.ofReal (2 * cLow) ≤
            (∫⁻ t, κ t {0}ᶜ ∂gaussianReal 0 2) + (∫⁻ t, κ t {2}ᶜ ∂gaussianReal 6 2) := by
        have hv2 : (2 : ℝ≥0) ≠ 0 := by norm_num
        rw [gaussianReal_of_var_ne_zero 0 hv2, gaussianReal_of_var_ne_zero 6 hv2,
          lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 2)
            (Kernel.measurable_coe κ MeasurableSet.of_discrete),
          lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 6 2)
            (Kernel.measurable_coe κ MeasurableSet.of_discrete),
          ← lintegral_add_left ((measurable_gaussianPDF 0 2).mul
            (Kernel.measurable_coe κ MeasurableSet.of_discrete))]
        refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s := Set.Icc (2 : ℝ) 4))
          le_rfl)
        have hpt : ∀ t ∈ Set.Icc (2 : ℝ) 4,
            ENNReal.ofReal cLow ≤
              gaussianPDF 0 2 t * κ t {0}ᶜ + gaussianPDF 6 2 t * κ t {2}ᶜ := by
          intro t ⟨ht2, ht4⟩
          have hpdf0 : ENNReal.ofReal cLow ≤ gaussianPDF 0 2 t := by
            rw [gaussianPDF_def]; refine ENNReal.ofReal_le_ofReal ?_; rw [gaussianPDFReal_def]
            have hsq : t ^ 2 ≤ 16 := by nlinarith
            have hexp : Real.exp (-4) ≤ Real.exp (-(t - 0) ^ 2 / (2 * (2 : ℝ≥0))) :=
              Real.exp_le_exp.mpr (by norm_num; linarith)
            dsimp only [cLow]
            have h2pi : (2 * Real.pi * (2 : ℝ≥0) : ℝ) = 4 * Real.pi := by norm_num; ring
            rw [h2pi]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
          have hpdf6 : ENNReal.ofReal cLow ≤ gaussianPDF 6 2 t := by
            rw [gaussianPDF_def]; refine ENNReal.ofReal_le_ofReal ?_; rw [gaussianPDFReal_def]
            have hsq : (t - 6) ^ 2 ≤ 16 := by nlinarith
            have hexp : Real.exp (-4) ≤ Real.exp (-(t - 6) ^ 2 / (2 * (2 : ℝ≥0))) :=
              Real.exp_le_exp.mpr (by norm_num; linarith)
            dsimp only [cLow]
            have h2pi : (2 * Real.pi * (2 : ℝ≥0) : ℝ) = 4 * Real.pi := by norm_num; ring
            rw [h2pi]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
          have hk1 : (1 : ℝ≥0∞) ≤ κ t {0}ᶜ + κ t {2}ᶜ := by
            have huniv : ({0}ᶜ ∪ {2}ᶜ : Set (Fin 3)) = Set.univ := by
              ext x; fin_cases x <;> simp
            calc
              (1 : ℝ≥0∞) = κ t Set.univ := measure_univ.symm
              _ = κ t ({0}ᶜ ∪ {2}ᶜ) := by rw [huniv]
              _ ≤ κ t {0}ᶜ + κ t {2}ᶜ := measure_union_le _ _
          calc
            ENNReal.ofReal cLow = ENNReal.ofReal cLow * 1 := (mul_one _).symm
            _ ≤ ENNReal.ofReal cLow * (κ t {0}ᶜ + κ t {2}ᶜ) :=
                mul_le_mul_of_nonneg_left hk1 zero_le
            _ = ENNReal.ofReal cLow * κ t {0}ᶜ + ENNReal.ofReal cLow * κ t {2}ᶜ := mul_add _ _ _
            _ ≤ gaussianPDF 0 2 t * κ t {0}ᶜ + gaussianPDF 6 2 t * κ t {2}ᶜ :=
                add_le_add (mul_le_mul_of_nonneg_right hpdf0 zero_le)
                  (mul_le_mul_of_nonneg_right hpdf6 zero_le)
        calc
          ENNReal.ofReal (2 * cLow) = ENNReal.ofReal cLow * volume (Set.Icc (2 : ℝ) 4) := by
            rw [Real.volume_Icc, show (4 : ℝ) - 2 = 2 by norm_num, mul_comm,
              ← ENNReal.ofReal_mul (by positivity)]
          _ = ∫⁻ _ in Set.Icc (2 : ℝ) 4, ENNReal.ofReal cLow := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ t in Set.Icc (2 : ℝ) 4,
              (gaussianPDF 0 2 t * κ t {0}ᶜ + gaussianPDF 6 2 t * κ t {2}ᶜ) :=
            setLIntegral_mono' measurableSet_Icc hpt
      calc
        ENNReal.ofReal cLow = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * cLow) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
        _ ≤ ENNReal.ofReal (1 / 2) *
            ((∫⁻ t, κ t {0}ᶜ ∂gaussianReal 0 2) + (∫⁻ t, κ t {2}ᶜ ∂gaussianReal 6 2)) :=
          mul_le_mul_of_nonneg_left hsum_ge zero_le
    exact lt_of_le_of_lt hupper (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      hlow_lt_high) hlower)

/-! ### 4. Two equiprobable loads scalar MAP error (`eq:separation`) -/

/-- Normalized scalar separation distance `d_T = a ΔK / (σ √M)` between two loads separated
by `ΔK` (`\ref{eq:separation}`). -/
noncomputable def sumSeparation (a σ : ℝ) (M ΔK : ℕ) : ℝ :=
  a * (ΔK : ℝ) / (σ * Real.sqrt (M : ℝ))

theorem sumSeparation_def (a σ : ℝ) (M ΔK : ℕ) :
    sumSeparation a σ M ΔK = a * (ΔK : ℝ) / (σ * Real.sqrt (M : ℝ)) := by
  rfl

@[simp, grind =]
theorem sumSeparation_apply (a σ : ℝ) (M ΔK : ℕ) :
    sumSeparation a σ M ΔK = a * (ΔK : ℝ) / (σ * Real.sqrt (M : ℝ)) := by
  rfl

/-- **SNR Form of Scalar Separation (`\ref{eq:separation}`)**: for `M = 2 ^ k` with `0 < k`,
`0 ≤ a`, and `0 < σ`, `d_T = ΔK √(2 k (E_b / N_0) / M)`. -/
theorem sumSeparation_eq_ebN0 {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) {k : ℕ} (hk : 0 < k)
    (ΔK : ℕ) :
    sumSeparation a σ (2 ^ k) ΔK =
      (ΔK : ℝ) * Real.sqrt (2 * (k : ℝ) * ebN0 a σ k / ((2 ^ k : ℕ) : ℝ)) := by
  rw [sumSeparation_apply, ebN0_apply]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hM_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have harg :
      2 * (k : ℝ) * (a ^ 2 / (2 * (k : ℝ) * σ ^ 2)) / ((2 ^ k : ℕ) : ℝ) =
        (a / (σ * Real.sqrt ((2 ^ k : ℕ) : ℝ))) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hM_pos.le]
    field_simp [hk_pos.ne', hσ.ne', hM_pos.ne']
  rw [harg, Real.sqrt_sq (by positivity)]; ring

private lemma simplex_eq_zero_of_two_half {Kmax : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) {q₁ q₂ : Fin (Kmax + 1)} (hq12 : q₁ ≠ q₂)
    (hπ1 : π.weights q₁ = 1 / 2) (hπ2 : π.weights q₂ = 1 / 2) :
    ∀ q : Fin (Kmax + 1), q ≠ q₁ → q ≠ q₂ → π.weights q = 0 := by
  have hsum : ∑ q : Fin (Kmax + 1), π.weights q = 1 := π.total_of_fintype
  have hpair : ∑ q ∈ ({q₁, q₂} : Finset (Fin (Kmax + 1))), π.weights q = 1 := by
    rw [Finset.sum_pair hq12, hπ1, hπ2]; norm_num
  have hcompl : ∑ q ∈ Finset.univ \ ({q₁, q₂} : Finset (Fin (Kmax + 1))), π.weights q = 0 := by
    have hsplit :=
      Finset.sum_sdiff (Finset.subset_univ ({q₁, q₂} : Finset (Fin (Kmax + 1)))) (f := π.weights)
    rw [hpair, hsum] at hsplit; exact add_eq_right.mp hsplit
  intro q hq1 hq2
  exact Finset.sum_eq_zero_iff.mp hcompl q (by simp [hq1, hq2])

/-- **Equiprobable Two-Point Scalar Threshold Risk (`\ref{eq:separation}`)**: for `0 ≤ a`, `0 < σ`,
and two equiprobable loads `q₁ < q₂` separated by `ΔK = q₂ - q₁`, the scalar MAP threshold rule on
`T = sumStat Y` achieves 0-1 Bayes error `ProbabilityTheory.gaussianQ (d_T / 2) ≤ 1 / 2`. -/
theorem avgRisk_sumStat_twoPoint_threshold_eq_gaussianQ_half_sumSeparation {Kmax M : ℕ}
    (hM : 0 < M) {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ)
    {π : StdSimplex ℝ≥0 (Fin (Kmax + 1))} {q₁ q₂ : Fin (Kmax + 1)}
    (hq12 : (q₁ : ℕ) < (q₂ : ℕ)) (hπ1 : π.weights q₁ = 1 / 2) (hπ2 : π.weights q₂ = 1 / 2)
    (p : StdSimplex ℝ≥0 (Fin M)) :
    let σT := σ * Real.sqrt (M : ℝ)
    let thresh := gaussianScaleThreshold (a * (q₁ : ℝ)) σT (a * (q₂ : ℝ)) σT
    let dec : ℝ → Fin (Kmax + 1) := fun t ↦ if thresh ≤ t then q₂ else q₁
    have hdec : Measurable dec := Measurable.ite measurableSet_Ici measurable_const measurable_const
    avgRisk zeroOneLoss ((loadObservationKernel Kmax M a σ p).map sumStat)
        (Kernel.deterministic dec hdec) (categoricalMeasure π) =
      ENNReal.ofReal (gaussianQ (sumSeparation a σ M ((q₂ : ℕ) - (q₁ : ℕ)) / 2)) ∧
      gaussianQ (sumSeparation a σ M ((q₂ : ℕ) - (q₁ : ℕ)) / 2) ≤ 1 / 2 := by
  intro σT thresh dec hdec
  have hne : q₁ ≠ q₂ := fun h ↦ (congrArg Fin.val h ▸ hq12).false
  have : IsMarkovKernel ((loadObservationKernel Kmax M a σ p).map sumStat) :=
    Kernel.IsMarkovKernel.map _ measurable_sumStat
  rw [avgRisk_zeroOneLoss_deterministic_categoricalMeasure]
  have hzero := simplex_eq_zero_of_two_half π hne hπ1 hπ2
  have hsum2 :
      (∑ q : Fin (Kmax + 1),
        (π.weights q : ℝ≥0∞) *
          ((loadObservationKernel Kmax M a σ p).map sumStat) q (dec ⁻¹' {q}ᶜ)) =
      (π.weights q₁ : ℝ≥0∞) *
          ((loadObservationKernel Kmax M a σ p).map sumStat) q₁ (dec ⁻¹' {q₁}ᶜ) +
        (π.weights q₂ : ℝ≥0∞) *
          ((loadObservationKernel Kmax M a σ p).map sumStat) q₂ (dec ⁻¹' {q₂}ᶜ) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({q₁, q₂} : Finset (Fin (Kmax + 1))))]
    · exact Finset.sum_pair hne
    · intro q _ hq_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq_not
      simp [hzero q hq_not.1 hq_not.2]
  rw [hsum2, hπ1, hπ2]
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by simp
  rw [hhalf, ← mul_add]
  let vT : ℝ≥0 := NNReal.mk (σT ^ 2) (sq_nonneg σT)
  have hv_eq : (⟨M * σ ^ 2, by positivity⟩ : ℝ≥0) = vT := by
    refine Subtype.ext ?_
    change (M : ℝ) * σ ^ 2 = σT ^ 2
    dsimp only [σT]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
    ring
  have hσT_pos : 0 < σT := mul_pos hσ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM))
  have hv_ne : vT ≠ 0 := fun h0 ↦ (sq_pos_of_pos hσT_pos).ne' (congr_arg NNReal.toReal h0)
  have hsep_eq :
      (a * (q₂ : ℝ) - a * (q₁ : ℝ)) / (σT + σT) =
        sumSeparation a σ M ((q₂ : ℕ) - (q₁ : ℕ)) / 2 := by
    rw [sumSeparation_apply, Nat.cast_sub hq12.le]
    dsimp only [σT]; field_simp [hσ.ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)).ne']; ring
  have hpre1 : dec ⁻¹' {q₁}ᶜ = Set.Ici thresh := by ext t; simp [dec, hne.symm]
  have hpre2 : dec ⁻¹' {q₂}ᶜ = Set.Iio thresh := by ext t; simp [dec, hne]
  have h1 :
      ((loadObservationKernel Kmax M a σ p).map sumStat) q₁ (dec ⁻¹' {q₁}ᶜ) =
        gaussianReal 0 1 (Set.Ioi (sumSeparation a σ M ((q₂ : ℕ) - (q₁ : ℕ)) / 2)) := by
    rw [Kernel.map_apply _ measurable_sumStat, map_sumStat_loadObservationKernel, hv_eq, hpre1,
      gaussianReal_Ici_eq_Ioi _ hv_ne]
    dsimp only [thresh, vT]
    rw [gaussianReal_Ioi_gaussianScaleThreshold (a * (q₁ : ℝ)) (a * (q₂ : ℝ)) hσT_pos hσT_pos,
      hsep_eq]
  have h2 :
      ((loadObservationKernel Kmax M a σ p).map sumStat) q₂ (dec ⁻¹' {q₂}ᶜ) =
        gaussianReal 0 1 (Set.Ioi (sumSeparation a σ M ((q₂ : ℕ) - (q₁ : ℕ)) / 2)) := by
    rw [Kernel.map_apply _ measurable_sumStat, map_sumStat_loadObservationKernel, hv_eq, hpre2]
    dsimp only [thresh, vT]
    rw [gaussianReal_Iio_gaussianScaleThreshold (a * (q₁ : ℝ)) (a * (q₂ : ℝ)) hσT_pos hσT_pos,
      hsep_eq]
  refine ⟨?_, ?_⟩
  · rw [h1, h2, ← two_mul, ← mul_assoc, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num), gaussianQ_eq_measureReal_Ioi, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    norm_num
  · refine (antitone_gaussianQ ?_).trans gaussianQ_zero.le
    rw [sumSeparation_apply]
    positivity

/-- **Equiprobable Two-Point Scalar MAP Bayes Optimality (`\ref{eq:separation}`)**: for two
equiprobable loads `q₁ < q₂` separated by `ΔK = q₂ - q₁`, the optimal 0-1 Bayes risk of any
scalar receiver processing only `T = sumStat Y` equals `ProbabilityTheory.gaussianQ (d_T / 2)`. -/
theorem bayesRisk_sumStat_twoPoint_eq_gaussianQ_half_sumSeparation {Kmax M : ℕ}
    (hM : 0 < M) {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ)
    {π : StdSimplex ℝ≥0 (Fin (Kmax + 1))} {q₁ q₂ : Fin (Kmax + 1)}
    (hq12 : (q₁ : ℕ) < (q₂ : ℕ)) (hπ1 : π.weights q₁ = 1 / 2) (hπ2 : π.weights q₂ = 1 / 2)
    (p : StdSimplex ℝ≥0 (Fin M)) :
    bayesRisk zeroOneLoss ((loadObservationKernel Kmax M a σ p).map sumStat)
      (categoricalMeasure π) =
      ENNReal.ofReal (gaussianQ (sumSeparation a σ M ((q₂ : ℕ) - (q₁ : ℕ)) / 2)) := by
  let σT := σ * Real.sqrt (M : ℝ)
  let thresh := gaussianScaleThreshold (a * (q₁ : ℝ)) σT (a * (q₂ : ℝ)) σT
  let dec : ℝ → Fin (Kmax + 1) := fun t ↦ if thresh ≤ t then q₂ else q₁
  have hdec : Measurable dec := Measurable.ite measurableSet_Ici measurable_const measurable_const
  refine le_antisymm ?_ ?_
  · exact (bayesRisk_le_avgRisk zeroOneLoss _ (Kernel.deterministic dec hdec) _).trans_eq
      (avgRisk_sumStat_twoPoint_threshold_eq_gaussianQ_half_sumSeparation
        hM ha hσ hq12 hπ1 hπ2 p).1
  · rw [bayesRisk, le_iInf₂_iff]
    intro κ _
    have hne : q₁ ≠ q₂ := fun h ↦ (congrArg Fin.val h ▸ hq12).false
    rw [avgRisk_zeroOneLoss_categoricalMeasure]
    have hzero := simplex_eq_zero_of_two_half π hne hπ1 hπ2
    have hsum2 :
        (∑ q : Fin (Kmax + 1),
          (π.weights q : ℝ≥0∞) *
            ((κ ∘ₖ ((loadObservationKernel Kmax M a σ p).map sumStat)) q {q}ᶜ)) =
        (π.weights q₁ : ℝ≥0∞) *
            ((κ ∘ₖ ((loadObservationKernel Kmax M a σ p).map sumStat)) q₁ {q₁}ᶜ) +
          (π.weights q₂ : ℝ≥0∞) *
            ((κ ∘ₖ ((loadObservationKernel Kmax M a σ p).map sumStat)) q₂ {q₂}ᶜ) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({q₁, q₂} : Finset (Fin (Kmax + 1))))]
      · exact Finset.sum_pair hne
      · intro q _ hq_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq_not
        simp [hzero q hq_not.1 hq_not.2]
    rw [hsum2, hπ1, hπ2]
    have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by simp
    rw [hhalf, ← mul_add, Kernel.comp_apply, Kernel.comp_apply,
      Kernel.map_apply _ measurable_sumStat, Kernel.map_apply _ measurable_sumStat,
      map_sumStat_loadObservationKernel, map_sumStat_loadObservationKernel]
    let v : ℝ≥0 := NNReal.mk (σT ^ 2) (sq_nonneg σT)
    have hv_eq : (⟨M * σ ^ 2, by positivity⟩ : ℝ≥0) = v := by
      refine Subtype.ext ?_
      change (M : ℝ) * σ ^ 2 = σT ^ 2
      dsimp only [σT]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
      ring
    have hσT_pos : 0 < σT := mul_pos hσ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM))
    have hv_ne : v ≠ 0 := fun h0 ↦ (sq_pos_of_pos hσT_pos).ne' (congr_arg NNReal.toReal h0)
    let μ₁ := a * (q₁ : ℝ)
    let μ₂ := a * (q₂ : ℝ)
    rw [hv_eq, Measure.bind_apply MeasurableSet.of_discrete κ.measurable.aemeasurable,
      Measure.bind_apply MeasurableSet.of_discrete κ.measurable.aemeasurable,
      gaussianReal_of_var_ne_zero μ₁ hv_ne, gaussianReal_of_var_ne_zero μ₂ hv_ne,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF μ₁ v)
        (Kernel.measurable_coe κ MeasurableSet.of_discrete),
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF μ₂ v)
        (Kernel.measurable_coe κ MeasurableSet.of_discrete),
      ← lintegral_add_left ((measurable_gaussianPDF μ₁ v).mul
        (Kernel.measurable_coe κ MeasurableSet.of_discrete))]
    have hpt :
        ∀ t : ℝ,
          min (gaussianPDF μ₁ v t) (gaussianPDF μ₂ v t) ≤
            gaussianPDF μ₁ v t * κ t {q₁}ᶜ + gaussianPDF μ₂ v t * κ t {q₂}ᶜ := by
      intro t
      have hk1 : (1 : ℝ≥0∞) ≤ κ t {q₁}ᶜ + κ t {q₂}ᶜ := by
        have huniv : ({q₁}ᶜ ∪ {q₂}ᶜ : Set (Fin (Kmax + 1))) = Set.univ := by
          ext x
          by_cases hx1 : x = q₁
          · subst hx1; simp [hne]
          · simp [hx1]
        calc
          (1 : ℝ≥0∞) = κ t Set.univ := measure_univ.symm
          _ = κ t ({q₁}ᶜ ∪ {q₂}ᶜ) := by rw [huniv]
          _ ≤ κ t {q₁}ᶜ + κ t {q₂}ᶜ := measure_union_le _ _
      calc
        min (gaussianPDF μ₁ v t) (gaussianPDF μ₂ v t)
          = min (gaussianPDF μ₁ v t) (gaussianPDF μ₂ v t) * 1 := (mul_one _).symm
        _ ≤ min (gaussianPDF μ₁ v t) (gaussianPDF μ₂ v t) * (κ t {q₁}ᶜ + κ t {q₂}ᶜ) :=
            mul_le_mul_of_nonneg_left hk1 zero_le
        _ = min (gaussianPDF μ₁ v t) (gaussianPDF μ₂ v t) * κ t {q₁}ᶜ +
              min (gaussianPDF μ₁ v t) (gaussianPDF μ₂ v t) * κ t {q₂}ᶜ := mul_add _ _ _
        _ ≤ gaussianPDF μ₁ v t * κ t {q₁}ᶜ + gaussianPDF μ₂ v t * κ t {q₂}ᶜ :=
            add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) zero_le)
              (mul_le_mul_of_nonneg_right (min_le_right _ _) zero_le)
    have hle_min :
        (∫⁻ t, min (gaussianPDF μ₁ v t) (gaussianPDF μ₂ v t)) ≤
          ∫⁻ t, (gaussianPDF μ₁ v t * κ t {q₁}ᶜ + gaussianPDF μ₂ v t * κ t {q₂}ᶜ) :=
      lintegral_mono hpt
    have hsplit_int :
        (∫⁻ t, min (gaussianPDF μ₁ v t) (gaussianPDF μ₂ v t)) =
          (∫⁻ t in Set.Iic thresh, min (gaussianPDF μ₁ v t) (gaussianPDF μ₂ v t)) +
            (∫⁻ t in Set.Ioi thresh, min (gaussianPDF μ₁ v t) (gaussianPDF μ₂ v t)) := by
      rw [← setLIntegral_univ, ← Set.Iic_union_Ioi (a := thresh),
        lintegral_union measurableSet_Ioi (Set.Iic_disjoint_Ioi le_rfl)]
    have hμ_le : μ₁ ≤ μ₂ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq12.le) ha
    have hpdf_Iic :
        ∀ t ∈ Set.Iic thresh,
          gaussianPDF μ₂ v t ≤ min (gaussianPDF μ₁ v t) (gaussianPDF μ₂ v t) := by
      intro t ht; refine le_min ?_ le_rfl; rw [gaussianPDF_def, gaussianPDF_def]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases eq_or_lt_of_le hμ_le with heq | hlt
      · simp [heq]
      · rcases eq_or_lt_of_le (show t ≤ thresh from ht) with rfl | ht_lt
        · exact (gaussianPDFReal_gaussianScaleThreshold_eq μ₁ μ₂ hσT_pos.ne' v).ge
        · exact ((lt_gaussianScaleThreshold_iff_gaussianPDFReal_lt hlt hσT_pos.ne' hv_ne t).mp
            ht_lt).le
    have hpdf_Ioi :
        ∀ t ∈ Set.Ioi thresh,
          gaussianPDF μ₁ v t ≤ min (gaussianPDF μ₁ v t) (gaussianPDF μ₂ v t) := by
      intro t ht; refine le_min le_rfl ?_; rw [gaussianPDF_def, gaussianPDF_def]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases eq_or_lt_of_le hμ_le with heq | hlt
      · simp [heq]
      · exact ((gaussianScaleThreshold_lt_iff_gaussianPDFReal_lt hlt hσT_pos.ne' hv_ne t).mp
          ht).le
    have hsep_eq : (μ₂ - μ₁) / (σT + σT) = sumSeparation a σ M ((q₂ : ℕ) - (q₁ : ℕ)) / 2 := by
      rw [sumSeparation_apply, Nat.cast_sub hq12.le]
      dsimp only [μ₁, μ₂, σT]
      field_simp [hσ.ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)).ne']
      ring
    have htail1 :
        (∫⁻ t in Set.Ioi thresh, gaussianPDF μ₁ v t) =
          gaussianReal 0 1 (Set.Ioi (sumSeparation a σ M ((q₂ : ℕ) - (q₁ : ℕ)) / 2)) := by
      rw [← withDensity_apply _ measurableSet_Ioi, ← gaussianReal_of_var_ne_zero μ₁ hv_ne]
      dsimp only [thresh, v]
      rw [gaussianReal_Ioi_gaussianScaleThreshold μ₁ μ₂ hσT_pos hσT_pos, hsep_eq]
    have htail2 :
        (∫⁻ t in Set.Iic thresh, gaussianPDF μ₂ v t) =
          gaussianReal 0 1 (Set.Ioi (sumSeparation a σ M ((q₂ : ℕ) - (q₁ : ℕ)) / 2)) := by
      rw [← withDensity_apply _ measurableSet_Iic, ← gaussianReal_of_var_ne_zero μ₂ hv_ne,
        gaussianReal_Iic_eq_Iio _ hv_ne]
      dsimp only [thresh, v]
      rw [gaussianReal_Iio_gaussianScaleThreshold μ₁ μ₂ hσT_pos hσT_pos, hsep_eq]
    have hmin_ge :
        ENNReal.ofReal (2 * gaussianQ (sumSeparation a σ M ((q₂ : ℕ) - (q₁ : ℕ)) / 2)) ≤
          ∫⁻ t, min (gaussianPDF μ₁ v t) (gaussianPDF μ₂ v t) := by
      rw [hsplit_int]
      have h2q :
          ENNReal.ofReal (2 * gaussianQ (sumSeparation a σ M ((q₂ : ℕ) - (q₁ : ℕ)) / 2)) =
            (∫⁻ t in Set.Iic thresh, gaussianPDF μ₂ v t) +
              (∫⁻ t in Set.Ioi thresh, gaussianPDF μ₁ v t) := by
        rw [htail2, htail1, gaussianQ_eq_measureReal_Ioi, Measure.real,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal (measure_ne_top _ _),
          ENNReal.ofReal_ofNat, two_mul]
      rw [h2q]
      exact add_le_add (setLIntegral_mono' measurableSet_Iic hpdf_Iic)
        (setLIntegral_mono' measurableSet_Ioi hpdf_Ioi)
    calc
      ENNReal.ofReal (gaussianQ (sumSeparation a σ M ((q₂ : ℕ) - (q₁ : ℕ)) / 2))
        = ENNReal.ofReal (1 / 2) *
            ENNReal.ofReal (2 * gaussianQ (sumSeparation a σ M ((q₂ : ℕ) - (q₁ : ℕ)) / 2)) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ ≤ ENNReal.ofReal (1 / 2) *
            ∫⁻ t, (gaussianPDF μ₁ v t * κ t {q₁}ᶜ + gaussianPDF μ₂ v t * κ t {q₂}ᶜ) :=
          mul_le_mul_of_nonneg_left (hmin_ge.trans hle_min) zero_le

end Papers.arxiv_2610_20389
