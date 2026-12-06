module

/- Source paper attribution (adapted work):
Title: Efficient generation of Gaussian random fields on metric graphs via domain decomposition
and mass matrix lumping
Authors: Mihály Kovács, Gyula Molnár, Máté András Száraz
Source: arXiv:2605.02670v1 (2026-05-04), https://arxiv.org/abs/2605.02670v1
Copyright: Copyright (c) 2026 Mihály Kovács, Gyula Molnár, Máté András Száraz
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2605_02670.MetricGraphSPDE.EigenbasisWeyl
public import PaperLib.Probability.Distributions.HilbertGaussian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Metric-Graph Matérn Covariance Operator and Gaussian Random Field Measure

Formalization of the Whittle--Matérn Gaussian random field $u = (\kappa^2 - \Delta)^{-\beta}
\mathcal{W}$ on $L^2(\Gamma)$ from Section 2.2 of `arXiv:2605.02670`:

1. Fractional inverse operator $L^{-\beta}$ (`maternNegRpowAction`), trace-class positive
   covariance operator $C_{\kappa,\beta} = L^{-2\beta}$ (`maternCovOperator`), and trace formula
   (`operatorTrace_maternCovOperator`).
2. Matérn Gaussian random field measure `maternGaussianMeasure` on $L^2(\Gamma)$ via
   `ProbabilityTheory.hilbertGaussian`, centered mean `0`, covariance `maternCovOperator`, second
   moment identity, and full topological support `Set.univ`
   (`support_maternGaussianMeasure_eq_univ`).
3. Finite-dimensional Gaussian marginals $\mathcal{N}(0, \boldsymbol{\Sigma})$
   (`map_maternGaussianMeasure_eq_multivariateGaussian`).

## Main declarations

- `Papers.arxiv_2605_02670.MetricGraph.maternNegRpowAction`,
  `Papers.arxiv_2605_02670.MetricGraph.maternCovOperator`,
  `Papers.arxiv_2605_02670.MetricGraph.maternCovOperator_mem_traceClass`
- `Papers.arxiv_2605_02670.MetricGraph.maternGaussianMeasure`,
  `Papers.arxiv_2605_02670.MetricGraph.centeredCovarianceOperator_maternGaussianMeasure`,
  `Papers.arxiv_2605_02670.MetricGraph.support_maternGaussianMeasure_eq_univ`,
  `Papers.arxiv_2605_02670.MetricGraph.map_maternGaussianMeasure_eq_multivariateGaussian`

## Source correspondence

- `main.tex`:
  - Section 2.2 (Eq. (1), line 142, zero-mean GRF finite-dimensional marginals
    $\mathcal{N}(0, \boldsymbol{\Sigma})$).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_02670.MetricGraph

open MeasureTheory Set TopologicalSpace Topology InnerProductSpace _root_.MetricGraph
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory Real

section MaternGaussian

variable {V BEdge : Type*} [Fintype BEdge]

omit [Fintype BEdge] in
/-- Second-countable topology on `G.GraphL2` via `(lapEigenbasis G).repr` into `ℓ²(ℕ, ℝ)`. -/
theorem secondCountableTopology_graphL2 [Finite V] [Finite BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) : SecondCountableTopology G.GraphL2 := by
  classical
  let _ := Fintype.ofFinite BEdge
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := lp.separableSpace (by norm_num)
  have hsep : TopologicalSpace.SeparableSpace G.GraphL2 :=
    (lapEigenbasis G).repr.symm.surjective.denseRange.separableSpace
      (lapEigenbasis G).repr.symm.continuous
  exact UniformSpace.secondCountable_of_separable G.GraphL2

/-- Spectral fractional inverse operator $L^{-\beta} = (\kappa^2 - \Delta)^{-\beta}$ on
$L^2(\Gamma)$ defined diagonally in `(lapEigenbasis G)` (totalized to $0$ when the multiplier
sequence is unbounded). -/
@[expose, nolint defsWithUnderscore]
def maternNegRpowAction [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (κ β : ℝ) : G.GraphL2 →L[ℝ] G.GraphL2 :=
  ProbabilityTheory.hilbertBasisDiagCLM (lapEigenbasis G) fun n ↦ (maternEigval G κ n) ^ (-β)

lemma maternNegRpowAction_def [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (κ β : ℝ) :
    maternNegRpowAction G κ β =
      ProbabilityTheory.hilbertBasisDiagCLM (lapEigenbasis G)
        fun n ↦ (maternEigval G κ n) ^ (-β) :=
  rfl

/-- Matérn SPDE covariance operator
$C_{\kappa, \beta} = L^{-2\beta} = (\kappa^2 - \Delta)^{-2\beta}$ on $L^2(\Gamma)$. -/
@[expose, nolint defsWithUnderscore]
def maternCovOperator [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (κ β : ℝ) : G.GraphL2 →L[ℝ] G.GraphL2 :=
  maternNegRpowAction G κ (2 * β)

lemma maternCovOperator_def [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (κ β : ℝ) :
    maternCovOperator G κ β = maternNegRpowAction G κ (2 * β) := rfl

lemma memℓp_maternEigval_rpow_neg [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {κ β : ℝ} (hκ : κ ≠ 0) (hβ : 0 ≤ β) :
    Memℓp (fun n : ℕ ↦ (maternEigval G κ n) ^ (-β)) ∞ := by
  refine memℓp_infty ⟨(κ ^ 2) ^ (-β), ?_⟩
  rintro _ ⟨n, rfl⟩
  change ‖(maternEigval G κ n) ^ (-β)‖ ≤ (κ ^ 2) ^ (-β)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (maternEigval_pos G hκ n).le _)]
  exact Real.rpow_le_rpow_of_nonpos (sq_pos_iff.mpr hκ) (sq_le_maternEigval G κ n)
    (neg_nonpos.mpr hβ)

@[simp, grind =]
theorem maternNegRpowAction_apply_basis [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {κ β : ℝ} (hκ : κ ≠ 0) (hβ : 0 ≤ β) (n : ℕ) :
    maternNegRpowAction G κ β (lapEigenbasis G n) =
      (maternEigval G κ n) ^ (-β) • (lapEigenbasis G) n :=
  ProbabilityTheory.hilbertBasisDiagCLM_apply_basis (lapEigenbasis G)
    (memℓp_maternEigval_rpow_neg G hκ hβ) n

@[simp, grind =]
theorem maternCovOperator_apply_basis [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {κ β : ℝ} (hκ : κ ≠ 0) (hβ : 0 ≤ β) (n : ℕ) :
    maternCovOperator G κ β (lapEigenbasis G n) =
      (maternEigval G κ n) ^ (-(2 * β)) • (lapEigenbasis G) n :=
  maternNegRpowAction_apply_basis G hκ (by linarith) n

/-- Factorization $C_{\kappa, \beta} = L^{-2\beta} = L^{-\beta} \circ L^{-\beta}$ for
$\kappa \ne 0$ and $\beta \ge 0$. -/
theorem maternCovOperator_eq_comp [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {κ β : ℝ} (hκ : κ ≠ 0) (hβ : 0 ≤ β) :
    maternCovOperator G κ β =
      (maternNegRpowAction G κ β).comp (maternNegRpowAction G κ β) := by
  refine HilbertBasis.ext_inner_apply (lapEigenbasis G) (lapEigenbasis G) fun i j ↦ ?_
  rw [ContinuousLinearMap.comp_apply, maternCovOperator_apply_basis G hκ hβ j,
    maternNegRpowAction_apply_basis G hκ hβ j, map_smul,
    maternNegRpowAction_apply_basis G hκ hβ j, smul_smul,
    ← Real.rpow_add (maternEigval_pos G hκ j),
    show -β + -β = -(2 * β) by ring]

theorem isPositive_maternNegRpowAction [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (κ β : ℝ) :
    (maternNegRpowAction G κ β).IsPositive :=
  ProbabilityTheory.isPositive_hilbertBasisDiagCLM (lapEigenbasis G) fun n ↦
    Real.rpow_nonneg (by rw [maternEigval_def]; linarith [lapEigval_nonneg G n, sq_nonneg κ]) _

theorem isPositive_maternCovOperator [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (κ β : ℝ) :
    (maternCovOperator G κ β).IsPositive :=
  isPositive_maternNegRpowAction G κ (2 * β)

theorem isSelfAdjoint_maternNegRpowAction [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (κ β : ℝ) :
    IsSelfAdjoint (maternNegRpowAction G κ β) :=
  (isPositive_maternNegRpowAction G κ β).isSelfAdjoint

theorem isSelfAdjoint_maternCovOperator [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (κ β : ℝ) :
    IsSelfAdjoint (maternCovOperator G κ β) :=
  (isPositive_maternCovOperator G κ β).isSelfAdjoint

/-- **Trace-class membership**: for $\kappa \ne 0$ and $\beta > 1 / 4$, `maternCovOperator G κ β`
belongs to the trace-class operator ideal on `G.GraphL2`. -/
theorem maternCovOperator_mem_traceClass [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {κ β : ℝ} (hκ : κ ≠ 0) (hβ : 1 / 4 < β) :
    maternCovOperator G κ β ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        G.GraphL2 G.GraphL2).finiteSubmodule := by
  refine ProbabilityTheory.hilbertBasisDiagCLM_mem_traceClass (lapEigenbasis G) ?_
  exact (summable_maternEigval_rpow_neg_two_mul G hκ hβ).congr fun n ↦
    (abs_of_pos (Real.rpow_pos_of_pos (maternEigval_pos G hκ n) _)).symm

/-- Exact canonical trace formula:
$\mathrm{Tr}(L^{-2\beta}) = \sum_{n=0}^\infty (\lambda_n + \kappa^2)^{-2\beta}$
for $\kappa \ne 0$ and $\beta > 1 / 4$. -/
theorem operatorTrace_maternCovOperator [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {κ β : ℝ} (hκ : κ ≠ 0) (hβ : 1 / 4 < β) :
    (maternCovOperator G κ β).operatorTrace =
      ∑' n : ℕ, (maternEigval G κ n) ^ (-(2 * β)) := by
  rw [← (maternCovOperator G κ β).tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
    (maternCovOperator_mem_traceClass G hκ hβ) (lapEigenbasis G)]
  refine tsum_congr fun n ↦ ?_
  rw [maternCovOperator_apply_basis G hκ (by linarith) n, inner_smul_right,
    real_inner_self_eq_norm_sq, (lapEigenbasis G).orthonormal.1 n, one_pow, mul_one]

/-- Injectivity (`ker = ⊥`) of `maternCovOperator G κ β` whenever $\kappa \ne 0$ and $\beta \ge 0$.
-/
theorem ker_maternCovOperator_eq_bot [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {κ β : ℝ} (hκ : κ ≠ 0) (hβ : 0 ≤ β) :
    LinearMap.ker (maternCovOperator G κ β : G.GraphL2 →ₗ[ℝ] G.GraphL2) = ⊥ :=
  (ProbabilityTheory.ker_hilbertBasisDiagCLM_eq_bot_iff (lapEigenbasis G)
    (memℓp_maternEigval_rpow_neg G hκ (by linarith))).2 fun n ↦
    (Real.rpow_pos_of_pos (maternEigval_pos G hκ n) _).ne'

/-- **Matérn Gaussian random field measure** on `G.GraphL2` solving $(\kappa^2 - \Delta)^\beta u =
\mathcal{W}$ weakly in $L^2(\Gamma)$, constructed via `ProbabilityTheory.hilbertGaussian 0
(maternCovOperator G κ β)`. -/
@[expose, nolint defsWithUnderscore]
def maternGaussianMeasure [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty)
    [MeasurableSpace G.GraphL2] [BorelSpace G.GraphL2] (κ β : ℝ) : Measure G.GraphL2 :=
  let _ : SecondCountableTopology G.GraphL2 := secondCountableTopology_graphL2 G
  ProbabilityTheory.hilbertGaussian 0 (maternCovOperator G κ β)

lemma maternGaussianMeasure_def [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty)
    [MeasurableSpace G.GraphL2] [BorelSpace G.GraphL2] (κ β : ℝ) :
    let _ : SecondCountableTopology G.GraphL2 := secondCountableTopology_graphL2 G
    maternGaussianMeasure G κ β =
      ProbabilityTheory.hilbertGaussian 0 (maternCovOperator G κ β) := rfl

instance instIsGaussianMaternGaussianMeasure [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) [MeasurableSpace G.GraphL2] [BorelSpace G.GraphL2]
    (κ β : ℝ) :
    ProbabilityTheory.IsGaussian (maternGaussianMeasure G κ β) := by
  let _ : SecondCountableTopology G.GraphL2 := secondCountableTopology_graphL2 G
  rw [maternGaussianMeasure_def]
  infer_instance

/-- The Matérn Gaussian random field is centered: its Bochner mean in $L^2(\Gamma)$ is $0$. -/
theorem integral_id_maternGaussianMeasure [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) [MeasurableSpace G.GraphL2] [BorelSpace G.GraphL2]
    (κ β : ℝ) :
    (maternGaussianMeasure G κ β)[id] = 0 := by
  let _ : SecondCountableTopology G.GraphL2 := secondCountableTopology_graphL2 G
  rw [maternGaussianMeasure_def]
  exact ProbabilityTheory.integral_id_hilbertGaussian 0 (maternCovOperator G κ β)

/-- Centered covariance operator of `maternGaussianMeasure G κ β` equals `maternCovOperator G κ β`
for $\kappa \ne 0$ and $\beta > 1 / 4$. -/
theorem centeredCovarianceOperator_maternGaussianMeasure [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) [MeasurableSpace G.GraphL2] [BorelSpace G.GraphL2]
    {κ β : ℝ} (hκ : κ ≠ 0) (hβ : 1 / 4 < β) :
    ProbabilityTheory.centeredCovarianceOperator (maternGaussianMeasure G κ β) =
      maternCovOperator G κ β := by
  let _ : SecondCountableTopology G.GraphL2 := secondCountableTopology_graphL2 G
  rw [maternGaussianMeasure_def]
  exact ProbabilityTheory.centeredCovarianceOperator_hilbertGaussian 0
    (isPositive_maternCovOperator G κ β) (maternCovOperator_mem_traceClass G hκ hβ)

/-- Second-moment energy identity for the Matérn Gaussian random field:
$\mathbb{E}[\|u\|_{L^2(\Gamma)}^2] = \sum_{n=0}^\infty (\lambda_n + \kappa^2)^{-2\beta}$. -/
theorem integral_norm_sq_maternGaussianMeasure [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) [MeasurableSpace G.GraphL2] [BorelSpace G.GraphL2]
    {κ β : ℝ} (hκ : κ ≠ 0) (hβ : 1 / 4 < β) :
    ∫ z : G.GraphL2, ‖z‖ ^ 2 ∂(maternGaussianMeasure G κ β) =
      ∑' n : ℕ, (maternEigval G κ n) ^ (-(2 * β)) := by
  let _ : SecondCountableTopology G.GraphL2 := secondCountableTopology_graphL2 G
  have hLp : MemLp id 2 (maternGaussianMeasure G κ β) :=
    ProbabilityTheory.IsGaussian.memLp_id (maternGaussianMeasure G κ β) 2 (by simp)
  have htsum := ProbabilityTheory.tsum_inner_centeredCovarianceOperator_eq_integral_norm_sq
    hLp (lapEigenbasis G)
  simp_rw [integral_id_maternGaussianMeasure G κ β, sub_zero] at htsum
  rw [← htsum, centeredCovarianceOperator_maternGaussianMeasure G hκ hβ]
  refine tsum_congr fun n ↦ ?_
  rw [maternCovOperator_apply_basis G hκ (by linarith) n, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, (lapEigenbasis G).orthonormal.1 n, one_pow,
    mul_one]

/-- **Full topological support** of the Matérn Gaussian random field on $L^2(\Gamma)$ for
$\kappa \ne 0$ and $\beta > 1 / 4$: `(maternGaussianMeasure G κ β).support = Set.univ`. -/
theorem support_maternGaussianMeasure_eq_univ [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) [MeasurableSpace G.GraphL2] [BorelSpace G.GraphL2]
    {κ β : ℝ} (hκ : κ ≠ 0) (hβ : 1 / 4 < β) :
    (maternGaussianMeasure G κ β).support = Set.univ := by
  let _ : SecondCountableTopology G.GraphL2 := secondCountableTopology_graphL2 G
  refine ProbabilityTheory.IsGaussian.support_eq_univ_of_ker_centeredCovarianceOperator_eq_bot ?_
  rw [centeredCovarianceOperator_maternGaussianMeasure G hκ hβ]
  exact ker_maternCovOperator_eq_bot G hκ (by linarith)

/-- Finite-dimensional covariance matrix $\boldsymbol{\Sigma}$ of continuous linear observations
$\ell_1, \dots, \ell_m : L^2(\Gamma) \to \mathbb{R}$ under $L^{-2\beta}$. -/
@[expose, nolint defsWithUnderscore]
def maternCovMatrix [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty)
    (κ β : ℝ) {m : ℕ} (ℓ : Fin m → G.GraphL2 →L[ℝ] ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    ⟪maternCovOperator G κ β ((toDual ℝ G.GraphL2).symm (ℓ i)),
      (toDual ℝ G.GraphL2).symm (ℓ j)⟫_ℝ

lemma maternCovMatrix_def [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty)
    (κ β : ℝ) {m : ℕ} (ℓ : Fin m → G.GraphL2 →L[ℝ] ℝ) :
    maternCovMatrix G κ β ℓ = Matrix.of fun i j ↦
      ⟪maternCovOperator G κ β ((toDual ℝ G.GraphL2).symm (ℓ i)),
        (toDual ℝ G.GraphL2).symm (ℓ j)⟫_ℝ := rfl

@[simp, grind =]
lemma maternCovMatrix_apply [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty)
    (κ β : ℝ) {m : ℕ} (ℓ : Fin m → G.GraphL2 →L[ℝ] ℝ) (i j : Fin m) :
    maternCovMatrix G κ β ℓ i j =
      ⟪maternCovOperator G κ β ((toDual ℝ G.GraphL2).symm (ℓ i)),
        (toDual ℝ G.GraphL2).symm (ℓ j)⟫_ℝ := rfl

theorem posSemidef_maternCovMatrix [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty)
    (κ β : ℝ) {m : ℕ} (ℓ : Fin m → G.GraphL2 →L[ℝ] ℝ) :
    (maternCovMatrix G κ β ℓ).PosSemidef := by
  rw [Matrix.PosSemidef]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, maternCovMatrix_apply]
    have hsym : (maternCovOperator G κ β : G.GraphL2 →ₗ[ℝ] G.GraphL2).IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_maternCovOperator G κ β)
    rw [real_inner_comm]
    exact (hsym ((toDual ℝ G.GraphL2).symm (ℓ i)) ((toDual ℝ G.GraphL2).symm (ℓ j))).symm
  · let v : G.GraphL2 := ∑ i : Fin m, x i • (toDual ℝ G.GraphL2).symm (ℓ i)
    have hsym : (maternCovOperator G κ β : G.GraphL2 →ₗ[ℝ] G.GraphL2).IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_maternCovOperator G κ β)
    have hsum : star (⇑x) ⬝ᵥ (maternCovMatrix G κ β ℓ).mulVec (⇑x) =
        ⟪maternCovOperator G κ β v, v⟫_ℝ := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, v, map_sum, map_smul, sum_inner,
        inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        Finset.mul_sum, maternCovMatrix_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm]
      have hsym_ij :
          ⟪maternCovOperator G κ β ((toDual ℝ G.GraphL2).symm (ℓ j)),
            (toDual ℝ G.GraphL2).symm (ℓ i)⟫_ℝ =
          ⟪(toDual ℝ G.GraphL2).symm (ℓ j),
            maternCovOperator G κ β ((toDual ℝ G.GraphL2).symm (ℓ i))⟫_ℝ :=
        hsym ((toDual ℝ G.GraphL2).symm (ℓ j)) ((toDual ℝ G.GraphL2).symm (ℓ i))
      rw [hsym_ij, real_inner_comm]
      ring
    have hre : 0 ≤ RCLike.re (star (⇑x) ⬝ᵥ (maternCovMatrix G κ β ℓ).mulVec (⇑x)) := by
      rw [hsum]
      exact (isPositive_maternCovOperator G κ β).re_inner_nonneg_left v
    have hre' : 0 ≤ star (⇑x) ⬝ᵥ (maternCovMatrix G κ β ℓ).mulVec (⇑x) := by
      simpa only [RCLike.re_to_real] using hre
    have hquad : (x.sum fun i xi => x.sum fun j xj => star xi * maternCovMatrix G κ β ℓ i j * xj) =
        star (⇑x) ⬝ᵥ (maternCovMatrix G κ β ℓ).mulVec (⇑x) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, mul_assoc]
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    rw [hquad]
    exact hre'

/-- **Finite-dimensional Gaussian marginal theorem** (Section 2.2): any finite collection of
continuous linear observations $\ell = (\ell_0, \dots, \ell_{m-1})$ on `G.GraphL2` pushes
`maternGaussianMeasure G κ β` forward to the centered multivariate Gaussian
$\mathcal{N}(0, \boldsymbol{\Sigma})$ with $\boldsymbol{\Sigma}_{ij} =
\langle C_{\kappa,\beta} v_i, v_j\rangle_{L^2(\Gamma)}$. -/
theorem map_maternGaussianMeasure_eq_multivariateGaussian [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) [MeasurableSpace G.GraphL2] [BorelSpace G.GraphL2]
    {κ β : ℝ} (hκ : κ ≠ 0) (hβ : 1 / 4 < β) {m : ℕ} (ℓ : Fin m → G.GraphL2 →L[ℝ] ℝ) :
    (maternGaussianMeasure G κ β).map
        ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi ℓ)) =
      ProbabilityTheory.multivariateGaussian 0 (maternCovMatrix G κ β ℓ) := by
  let _ : SecondCountableTopology G.GraphL2 := secondCountableTopology_graphL2 G
  let Φ : G.GraphL2 →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ℓ)
  have hΦ_gauss : ProbabilityTheory.IsGaussian ((maternGaussianMeasure G κ β).map Φ) :=
    ProbabilityTheory.isGaussian_map Φ
  have hmean : ((maternGaussianMeasure G κ β).map Φ)[id] =
      (ProbabilityTheory.multivariateGaussian 0 (maternCovMatrix G κ β ℓ))[id] := by
    have hint_id : Integrable id (maternGaussianMeasure G κ β) :=
      (ProbabilityTheory.IsGaussian.memLp_id (maternGaussianMeasure G κ β) 1 (by simp)).integrable
        le_rfl
    have hmap_int : ((maternGaussianMeasure G κ β).map Φ)[id] =
        ∫ x : G.GraphL2, Φ x ∂(maternGaussianMeasure G κ β) := by
      change ∫ x : EuclideanSpace ℝ (Fin m), id x ∂((maternGaussianMeasure G κ β).map Φ) = _
      exact integral_map Φ.continuous.aemeasurable (by fun_prop)
    have hcomp_int : ∫ x : G.GraphL2, Φ x ∂(maternGaussianMeasure G κ β) =
        Φ ((maternGaussianMeasure G κ β)[id]) :=
      Φ.integral_comp_comm hint_id
    rw [hmap_int, hcomp_int, integral_id_maternGaussianMeasure G κ β, map_zero,
      ProbabilityTheory.integral_id_multivariateGaussian']
  refine ProbabilityTheory.IsGaussian.ext hmean ?_
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin m) ℝ).toBasis fun i j ↦ ?_
  have h_memLp2 : MemLp id 2 (maternGaussianMeasure G κ β) :=
    ProbabilityTheory.IsGaussian.memLp_id (maternGaussianMeasure G κ β) 2 (by simp)
  have h_memLp2_map : MemLp id 2 ((maternGaussianMeasure G κ β).map Φ) :=
    ProbabilityTheory.IsGaussian.memLp_id ((maternGaussianMeasure G κ β).map Φ) 2 (by simp)
  change ProbabilityTheory.covarianceBilin ((maternGaussianMeasure G κ β).map Φ)
      ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis i)
      ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis j) =
    ProbabilityTheory.covarianceBilin (ProbabilityTheory.multivariateGaussian 0
      (maternCovMatrix G κ β ℓ)) ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis i)
      ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis j)
  rw [ProbabilityTheory.covarianceBilin_apply_eq_cov h_memLp2_map,
    ProbabilityTheory.covarianceBilin_multivariateGaussian (posSemidef_maternCovMatrix G κ β ℓ)]
  have hbasis (r : Fin m) :
      (fun u : EuclideanSpace ℝ (Fin m) ↦ ⟪(EuclideanSpace.basisFun (Fin m) ℝ).toBasis r, u⟫_ℝ) ∘
        Φ = ℓ r := by
    ext z
    simp [Φ, PiLp.inner_apply]
  rw [ProbabilityTheory.covariance_map (by fun_prop) (by fun_prop) Φ.continuous.aemeasurable,
    hbasis i, hbasis j]
  have hℓ_inner (r : Fin m) :
      (ℓ r : G.GraphL2 → ℝ) = fun z ↦ ⟪(toDual ℝ G.GraphL2).symm (ℓ r), z⟫_ℝ := by
    ext z; simp [toDual_symm_apply]
  rw [hℓ_inner i, hℓ_inner j,
    ← ProbabilityTheory.covarianceBilin_apply_eq_cov h_memLp2,
    ← ProbabilityTheory.inner_centeredCovarianceOperator,
    centeredCovarianceOperator_maternGaussianMeasure G hκ hβ]
  have hbas (r : Fin m) :
      ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis r) = EuclideanSpace.single r 1 := by
    simp
  rw [hbas i, hbas j]
  simp [Matrix.mulVec, dotProduct, maternCovMatrix_apply]

/-- **Test-function marginal specialization**: evaluating $L^2(\Gamma)$ pairings
$z \mapsto (\langle \varphi_i, z\rangle_{L^2})_{i < m}$ under `maternGaussianMeasure G κ β`
produces $\mathcal{N}(0, (\langle C_{\kappa,\beta} \varphi_i, \varphi_j\rangle)_{i,j})$. -/
theorem map_inner_maternGaussianMeasure_eq_multivariateGaussian [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) [MeasurableSpace G.GraphL2] [BorelSpace G.GraphL2]
    {κ β : ℝ} (hκ : κ ≠ 0) (hβ : 1 / 4 < β) {m : ℕ} (φ : Fin m → G.GraphL2) :
    (maternGaussianMeasure G κ β).map
        (fun z : G.GraphL2 ↦ WithLp.toLp 2 (fun i : Fin m ↦ ⟪φ i, z⟫_ℝ)) =
      ProbabilityTheory.multivariateGaussian 0
        (Matrix.of fun i j ↦ ⟪maternCovOperator G κ β (φ i), φ j⟫_ℝ) := by
  have h := map_maternGaussianMeasure_eq_multivariateGaussian G hκ hβ (fun i ↦ innerSL ℝ (φ i))
  have hcov : maternCovMatrix G κ β (fun i ↦ innerSL ℝ (φ i)) =
      Matrix.of fun i j ↦ ⟪maternCovOperator G κ β (φ i), φ j⟫_ℝ := by
    ext i j
    have hdual (x : G.GraphL2) : (toDual ℝ G.GraphL2).symm (innerSL ℝ x) = x := by
      apply (toDual ℝ G.GraphL2).injective
      ext y
      simp
    simp only [maternCovMatrix_apply, hdual, Matrix.of_apply]
  rw [hcov] at h
  exact h

end MaternGaussian

end Papers.arxiv_2605_02670.MetricGraph

end
