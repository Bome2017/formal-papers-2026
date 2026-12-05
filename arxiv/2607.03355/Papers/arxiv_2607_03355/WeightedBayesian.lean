module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Reilly, Georg Stadler, "Amortized
   low-rank approximation for hyperparameter marginalization in PDE-governed Bayesian inverse
   problems", arXiv:2607.03355, https://arxiv.org/abs/2607.03355v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Topology.Instances.Matrix

/-!
# Hierarchical Bayesian Inverse Problems and Mass-Weighted Linear-Gaussian Marginalization

This file formalizes the probability-theoretic and discretized linear-algebraic foundations of
hierarchical PDE-governed Bayesian inverse problems under standard Lean axioms, covering
Sections 1.1, 2.1, 2.2, 2.4, 3, 3.1, and 3.2 of Sonia Reilly and Georg Stadler, *Amortized
low-rank approximation for hyperparameter marginalization in PDE-governed Bayesian inverse
problems* (`arXiv:2607.03355v1`).

## Main declarations

* `Papers.arxiv_2607_03355.forwardObservation`, `gaussianLikelihoodKernel`,
  `hierarchicalJointMeasure`, `hyperparamPosteriorKernel`, `condParamPosteriorKernel`,
  `paramMarginalPosteriorKernel`: hierarchical forward model, joint law, posterior Markov kernels,
  Bayes disintegration (`hierarchical_bayes_disintegration`), parameter marginalization
  (`paramMarginalPosteriorKernel_eq_bind`, `paramMarginalPosteriorKernel_real_apply`), and finite
  quadrature mixtures (`quadraturePosteriorMixture`).
* `Papers.arxiv_2607_03355.massInner`, `weightedQuadNormSq`, `sharpAdjoint`, `diamondAdjoint`:
  mass-weighted inner product on `ℝ^n_M`, weighted quadratic forms, weighted adjoints `F^♯ = M⁻¹ Fᵀ`
  and `V^⋄ = Vᵀ M`, and Cholesky generalized eigenvalue reduction (`cholesky_gevp_iff`,
  `cholesky_orthonormal_iff`).
* `Papers.arxiv_2607_03355.precisionUpdate`, `postPrecision`, `infoVector`, `postMean`:
  discretized linear-Gaussian posterior precision and mean, completion of the square
  (`posterior_completion_of_square`), unique MAP minimality (`negLogPosteriorPotential_eq_min_iff`),
  and exact Lebesgue Gaussian marginalization (`hyperparam_marginal_integral_eq`).
* `Papers.arxiv_2607_03355.logDetError`, `meanQuadError`, `totalMarginalError`,
  `factoredPriorPrecision`, `scaledNoisePrecision`: log-determinant and quadratic posterior-mean
  truncation errors (`logDetError_eq_neg_log_ratio_add`,
  `meanQuadError_eq_weightedQuadNormSq_inv_diff`) and factored precisions
  (`postPrecision_factored_eq`).

## Source correspondence

* Section 1.1 (`sec:problem`, equations `(1.1)`–`(1.3)`): `forwardObservation`,
  `gaussianLikelihoodKernel`, `hierarchicalJointMeasure`, `hierarchical_bayes_disintegration`,
  `paramMarginalPosteriorKernel_eq_bind`, `quadraturePosteriorMixture`.
* Section 2.1 & 2.4 (`sec:prelim`, equation `(2.1)`): `massInner`, `weightedQuadNormSq`,
  `sharpAdjoint`, `diamondAdjoint`, `inv_sharpAdjoint`, `massInner_inv_mul_comm`,
  `cholesky_gevp_iff`, `cholesky_orthonormal_iff`.
* Section 2.2 & 3 (`sec:lineargaussiancase`, `sec:pi_theta_and_PP`, equations `(2.2)`–`(3.1)`):
  `precisionUpdate`, `postPrecision`, `infoVector`, `postMean`, `posterior_completion_of_square`,
  `negLogPosteriorPotential_eq_min_iff`, `hyperparam_marginal_integral_eq`.
* Section 3.1 & 3.2 (`sec:approx-error`, `ass:theta_dependence`, equations `(3.2)`–`(3.5)`):
  `logDetError`, `meanQuadError`, `totalMarginalError`, `factoredPriorPrecision`,
  `scaledNoisePrecision`, `postPrecision_factored_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real WithLp
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_03355

/-! ### Infinite-dimensional hierarchical Bayesian inverse problem -/

section HierarchicalBayes

section ForwardAndLikelihood

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {k q : ℕ}

/-- Linear parameter-to-observable forward relation `y = A m + ε` on `X`. -/
def forwardObservation (A : X →L[ℝ] EuclideanSpace ℝ (Fin q)) (m : X)
    (ε : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) := A m + ε

/-- Defining formula for `forwardObservation`. -/
theorem forwardObservation_def (A : X →L[ℝ] EuclideanSpace ℝ (Fin q)) :
    forwardObservation A = fun m ε ↦ A m + ε := by rfl

/-- Pointwise evaluation of `forwardObservation`. -/
@[simp, grind =]
theorem forwardObservation_apply (A : X →L[ℝ] EuclideanSpace ℝ (Fin q)) (m : X)
    (ε : EuclideanSpace ℝ (Fin q)) : forwardObservation A m ε = A m + ε := by rfl

/-- Pushing `N(0, S)` forward through `ε ↦ A m + ε` yields `N(A m, S)`. -/
theorem map_forwardObservation_multivariateGaussian (A : X →L[ℝ] EuclideanSpace ℝ (Fin q))
    (m : X) (S : Matrix (Fin q) (Fin q) ℝ) :
    (multivariateGaussian 0 S).map (forwardObservation A m) = multivariateGaussian (A m) S := by
  have hfun : forwardObservation A m = fun ε ↦ A m + ε := by rfl
  rw [hfun]; simp only [multivariateGaussian, zero_add]
  rw [Measure.map_map (measurable_const_add (A m)) (by fun_prop)]; rfl

private theorem measurable_matrix_inv {m : ℕ} :
    Measurable (fun S : Matrix (Fin m) (Fin m) ℝ ↦ S⁻¹) := by
  have h : (fun S : Matrix (Fin m) (Fin m) ℝ ↦ S⁻¹) = fun S ↦ (S.det)⁻¹ • S.adjugate := by
    funext S; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

/-- Centered Gaussian observation-noise Markov kernel `θ ↦ N(0, Q_ε(θ)⁻¹)`. -/
def gaussianNoiseKernel (Q_ε : EuclideanSpace ℝ (Fin k) → Matrix (Fin q) (Fin q) ℝ)
    (hQ_ε : Measurable Q_ε) : Kernel (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin q)) where
  toFun θ := multivariateGaussian 0 (Q_ε θ)⁻¹
  measurable' :=
    measurable_multivariateGaussian.comp (measurable_const.prodMk (measurable_matrix_inv.comp hQ_ε))

/-- Pointwise evaluation of `gaussianNoiseKernel`. -/
@[simp, grind =]
theorem gaussianNoiseKernel_apply (Q_ε : EuclideanSpace ℝ (Fin k) → Matrix (Fin q) (Fin q) ℝ)
    (hQ_ε : Measurable Q_ε) (θ : EuclideanSpace ℝ (Fin k)) :
    gaussianNoiseKernel Q_ε hQ_ε θ = multivariateGaussian 0 (Q_ε θ)⁻¹ := by rfl

instance isMarkovKernel_gaussianNoiseKernel
    (Q_ε : EuclideanSpace ℝ (Fin k) → Matrix (Fin q) (Fin q) ℝ) (hQ_ε : Measurable Q_ε) :
    IsMarkovKernel (gaussianNoiseKernel Q_ε hQ_ε) :=
  ⟨fun θ ↦ by rw [gaussianNoiseKernel_apply]; infer_instance⟩

section BorelParam

variable [MeasurableSpace X]

/-- A conditional prior kernel with Gaussian fibers on `X` is a Markov kernel. -/
theorem isMarkovKernel_of_isGaussian_fibers
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X) [∀ θ, IsGaussian (κ_pr θ)] :
    IsMarkovKernel κ_pr := ⟨fun _ ↦ inferInstance⟩

variable [BorelSpace X]

/-- Conditional Gaussian likelihood Markov kernel `(θ, m) ↦ N(A m, Q_ε(θ)⁻¹)`. -/
def gaussianLikelihoodKernel (A : X →L[ℝ] EuclideanSpace ℝ (Fin q))
    (Q_ε : EuclideanSpace ℝ (Fin k) → Matrix (Fin q) (Fin q) ℝ) (hQ_ε : Measurable Q_ε) :
    Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q)) where
  toFun p := multivariateGaussian (A p.2) (Q_ε p.1)⁻¹
  measurable' := measurable_multivariateGaussian.comp
    ((A.continuous.measurable.comp measurable_snd).prodMk
      ((measurable_matrix_inv.comp hQ_ε).comp measurable_fst))

/-- Defining formula for `gaussianLikelihoodKernel`. -/
theorem gaussianLikelihoodKernel_def (A : X →L[ℝ] EuclideanSpace ℝ (Fin q))
    (Q_ε : EuclideanSpace ℝ (Fin k) → Matrix (Fin q) (Fin q) ℝ) (hQ_ε : Measurable Q_ε) :
    ⇑(gaussianLikelihoodKernel A Q_ε hQ_ε) =
      fun p : EuclideanSpace ℝ (Fin k) × X ↦ multivariateGaussian (A p.2) (Q_ε p.1)⁻¹ := by rfl

/-- Pointwise evaluation of `gaussianLikelihoodKernel` at `(θ, m)`. -/
@[simp, grind =]
theorem gaussianLikelihoodKernel_apply (A : X →L[ℝ] EuclideanSpace ℝ (Fin q))
    (Q_ε : EuclideanSpace ℝ (Fin k) → Matrix (Fin q) (Fin q) ℝ) (hQ_ε : Measurable Q_ε)
    (p : EuclideanSpace ℝ (Fin k) × X) :
    gaussianLikelihoodKernel A Q_ε hQ_ε p = multivariateGaussian (A p.2) (Q_ε p.1)⁻¹ := by rfl

instance isMarkovKernel_gaussianLikelihoodKernel (A : X →L[ℝ] EuclideanSpace ℝ (Fin q))
    (Q_ε : EuclideanSpace ℝ (Fin k) → Matrix (Fin q) (Fin q) ℝ) (hQ_ε : Measurable Q_ε) :
    IsMarkovKernel (gaussianLikelihoodKernel A Q_ε hQ_ε) :=
  ⟨fun p ↦ by rw [gaussianLikelihoodKernel_apply]; infer_instance⟩

/-- Each likelihood fiber equals the pushforward of `gaussianNoiseKernel` through
`forwardObservation A m`. -/
theorem gaussianLikelihoodKernel_eq_map_forwardObservation (A : X →L[ℝ] EuclideanSpace ℝ (Fin q))
    (Q_ε : EuclideanSpace ℝ (Fin k) → Matrix (Fin q) (Fin q) ℝ) (hQ_ε : Measurable Q_ε)
    (θ : EuclideanSpace ℝ (Fin k)) (m : X) :
    gaussianLikelihoodKernel A Q_ε hQ_ε (θ, m) =
      (gaussianNoiseKernel Q_ε hQ_ε θ).map (forwardObservation A m) := by
  rw [gaussianLikelihoodKernel_apply, gaussianNoiseKernel_apply,
    map_forwardObservation_multivariateGaussian]

/-- When `Q_ε θ` is positive definite, the likelihood fiber at `(θ, m)` has Lebesgue density
`TauCeti.Probability.multivariateGaussianPDF (A m) (Q_ε θ)⁻¹`. -/
theorem gaussianLikelihoodKernel_eq_withDensity (A : X →L[ℝ] EuclideanSpace ℝ (Fin q))
    (Q_ε : EuclideanSpace ℝ (Fin k) → Matrix (Fin q) (Fin q) ℝ) (hQ_ε : Measurable Q_ε)
    {θ : EuclideanSpace ℝ (Fin k)} (hPos : (Q_ε θ).PosDef) (m : X) :
    gaussianLikelihoodKernel A Q_ε hQ_ε (θ, m) =
      volume.withDensity (TauCeti.Probability.multivariateGaussianPDF (A m) (Q_ε θ)⁻¹) := by
  rw [gaussianLikelihoodKernel_apply]
  exact TauCeti.Probability.multivariateGaussian_eq_withDensity hPos.inv (A m)

/-- For fixed `θ`, when `κ_pr θ` is Gaussian on `X`, the conditional observation law of `A m + ε`
under independent Gaussian noise `N(0, Q_ε(θ)⁻¹)` is Gaussian on `EuclideanSpace ℝ (Fin q)`. -/
theorem isGaussian_obs_given_hyperparam (A : X →L[ℝ] EuclideanSpace ℝ (Fin q))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X) [∀ θ, IsGaussian (κ_pr θ)]
    (Q_ε : EuclideanSpace ℝ (Fin k) → Matrix (Fin q) (Fin q) ℝ) (θ : EuclideanSpace ℝ (Fin k)) :
    IsGaussian (((κ_pr θ).map A) ∗ multivariateGaussian 0 (Q_ε θ)⁻¹) := inferInstance

end BorelParam

end ForwardAndLikelihood

section JointAndQuadrature

variable {X : Type*} [MeasurableSpace X] {k q : ℕ}

/-- Joint prior measure `π_θ ⊗ₘ κ_pr` on `EuclideanSpace ℝ (Fin k) × X`. -/
def hierarchicalPriorJoint (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X) :
    Measure (EuclideanSpace ℝ (Fin k) × X) := π_θ ⊗ₘ κ_pr

/-- Defining formula for `hierarchicalPriorJoint`. -/
theorem hierarchicalPriorJoint_def (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X) :
    hierarchicalPriorJoint π_θ κ_pr = π_θ ⊗ₘ κ_pr := by rfl

/-- Full hierarchical joint measure `((π_θ ⊗ₘ κ_pr) ⊗ₘ κ_lik)` on
`(EuclideanSpace ℝ (Fin k) × X) × EuclideanSpace ℝ (Fin q)`. -/
def hierarchicalJointMeasure (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q))) :
    Measure ((EuclideanSpace ℝ (Fin k) × X) × EuclideanSpace ℝ (Fin q)) :=
  (hierarchicalPriorJoint π_θ κ_pr) ⊗ₘ κ_lik

/-- Defining formula for `hierarchicalJointMeasure`. -/
theorem hierarchicalJointMeasure_def (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q))) :
    hierarchicalJointMeasure π_θ κ_pr κ_lik = (π_θ ⊗ₘ κ_pr) ⊗ₘ κ_lik := by rfl

instance isFiniteMeasure_hierarchicalPriorJoint (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X) [IsFiniteMeasure π_θ] [IsFiniteKernel κ_pr] :
    IsFiniteMeasure (hierarchicalPriorJoint π_θ κ_pr) := by
  rw [hierarchicalPriorJoint_def]; infer_instance

instance isProbabilityMeasure_hierarchicalPriorJoint (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X) [IsProbabilityMeasure π_θ] [IsMarkovKernel κ_pr] :
    IsProbabilityMeasure (hierarchicalPriorJoint π_θ κ_pr) := by
  rw [hierarchicalPriorJoint_def]; infer_instance

instance isProbabilityMeasure_hierarchicalJointMeasure (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q)))
    [IsProbabilityMeasure π_θ] [IsMarkovKernel κ_pr] [IsMarkovKernel κ_lik] :
    IsProbabilityMeasure (hierarchicalJointMeasure π_θ κ_pr κ_lik) := by
  rw [hierarchicalJointMeasure_def]; infer_instance

/-- Marginal observation measure `κ_lik ∘ₘ (π_θ ⊗ₘ κ_pr)` on `EuclideanSpace ℝ (Fin q)`. -/
def obsMarginalMeasure (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q))) :
    Measure (EuclideanSpace ℝ (Fin q)) := κ_lik ∘ₘ hierarchicalPriorJoint π_θ κ_pr

/-- Defining formula for `obsMarginalMeasure`. -/
theorem obsMarginalMeasure_def (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q))) :
    obsMarginalMeasure π_θ κ_pr κ_lik = κ_lik ∘ₘ (π_θ ⊗ₘ κ_pr) := by rfl

instance isFiniteMeasure_obsMarginalMeasure (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q)))
    [IsFiniteMeasure π_θ] [IsFiniteKernel κ_pr] [IsFiniteKernel κ_lik] :
    IsFiniteMeasure (obsMarginalMeasure π_θ κ_pr κ_lik) := by
  rw [obsMarginalMeasure_def]; infer_instance

instance isProbabilityMeasure_obsMarginalMeasure (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q)))
    [IsProbabilityMeasure π_θ] [IsMarkovKernel κ_pr] [IsMarkovKernel κ_lik] :
    IsProbabilityMeasure (obsMarginalMeasure π_θ κ_pr κ_lik) := by
  rw [obsMarginalMeasure_def]; infer_instance

/-- Finite quadrature mixture `∑ i, w_i • κ_post(θ_i, y)` approximating the parameter marginal
posterior over hyperparameter nodes `θ_nodes` with real weights `w`. -/
def quadraturePosteriorMixture {ι : Type*} [Fintype ι]
    (κ_post : Kernel (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin q)) X)
    (θ_nodes : ι → EuclideanSpace ℝ (Fin k)) (w : ι → ℝ) (y : EuclideanSpace ℝ (Fin q)) :
    Measure X := ∑ i, ENNReal.ofReal (w i) • κ_post (θ_nodes i, y)

/-- Defining formula for `quadraturePosteriorMixture`. -/
theorem quadraturePosteriorMixture_def {ι : Type*} [Fintype ι]
    (κ_post : Kernel (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin q)) X)
    (θ_nodes : ι → EuclideanSpace ℝ (Fin k)) (w : ι → ℝ) (y : EuclideanSpace ℝ (Fin q)) :
    quadraturePosteriorMixture κ_post θ_nodes w y =
      ∑ i, ENNReal.ofReal (w i) • κ_post (θ_nodes i, y) := by rfl

/-- Setwise evaluation of `quadraturePosteriorMixture`. -/
@[simp, grind =]
theorem quadraturePosteriorMixture_apply_set {ι : Type*} [Fintype ι]
    (κ_post : Kernel (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin q)) X)
    (θ_nodes : ι → EuclideanSpace ℝ (Fin k)) (w : ι → ℝ) (y : EuclideanSpace ℝ (Fin q))
    (s : Set X) : quadraturePosteriorMixture κ_post θ_nodes w y s =
      ∑ i, ENNReal.ofReal (w i) * κ_post (θ_nodes i, y) s := by
  simp [quadraturePosteriorMixture_def]

/-- A finite quadrature mixture of conditional posterior Markov kernels with nonnegative weights
summing to `1` is a probability measure on `X`. -/
theorem isProbabilityMeasure_quadraturePosteriorMixture {ι : Type*} [Fintype ι]
    (κ_post : Kernel (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin q)) X)
    [IsMarkovKernel κ_post] (θ_nodes : ι → EuclideanSpace ℝ (Fin k)) (w : ι → ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (y : EuclideanSpace ℝ (Fin q)) :
    IsProbabilityMeasure (quadraturePosteriorMixture κ_post θ_nodes w y) where
  measure_univ := by
    rw [quadraturePosteriorMixture_apply_set]
    simp_rw [measure_univ, mul_one, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw_nonneg i, hw_sum,
      ENNReal.ofReal_one]

/-- Single-node Empirical Bayes specialization: concentrating quadrature weight `1` at node `i₀`
recovers `κ_post (θ_nodes i₀, y)`. -/
theorem quadraturePosteriorMixture_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ_post : Kernel (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin q)) X)
    (θ_nodes : ι → EuclideanSpace ℝ (Fin k)) (i₀ : ι) (y : EuclideanSpace ℝ (Fin q)) :
    quadraturePosteriorMixture κ_post θ_nodes (Pi.single i₀ 1) y = κ_post (θ_nodes i₀, y) := by
  rw [quadraturePosteriorMixture_def, Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro h; exact (h (Finset.mem_univ i₀)).elim

end JointAndQuadrature

section GaussianHierarchicalJoint

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X]
  [BorelSpace X] {k q : ℕ}

/-- Specialization of `hierarchicalJointMeasure` to `(θ, m) ↦ N(A m, Q_ε(θ)⁻¹)`. -/
def gaussianHierarchicalJoint (A : X →L[ℝ] EuclideanSpace ℝ (Fin q))
    (π_θ : Measure (EuclideanSpace ℝ (Fin k))) (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (Q_ε : EuclideanSpace ℝ (Fin k) → Matrix (Fin q) (Fin q) ℝ) (hQ_ε : Measurable Q_ε) :
    Measure ((EuclideanSpace ℝ (Fin k) × X) × EuclideanSpace ℝ (Fin q)) :=
  hierarchicalJointMeasure π_θ κ_pr (gaussianLikelihoodKernel A Q_ε hQ_ε)

/-- Defining formula for `gaussianHierarchicalJoint`. -/
theorem gaussianHierarchicalJoint_def (A : X →L[ℝ] EuclideanSpace ℝ (Fin q))
    (π_θ : Measure (EuclideanSpace ℝ (Fin k))) (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (Q_ε : EuclideanSpace ℝ (Fin k) → Matrix (Fin q) (Fin q) ℝ) (hQ_ε : Measurable Q_ε) :
    gaussianHierarchicalJoint A π_θ κ_pr Q_ε hQ_ε =
      hierarchicalJointMeasure π_θ κ_pr (gaussianLikelihoodKernel A Q_ε hQ_ε) := by rfl

/-- When `π_θ` is a probability measure, `κ_pr` is a Markov kernel, and `Q_ε θ` is positive
definite, `gaussianHierarchicalJoint` is a probability measure with Lebesgue-density likelihoods. -/
theorem isProbabilityMeasure_gaussianHierarchicalJoint (A : X →L[ℝ] EuclideanSpace ℝ (Fin q))
    (π_θ : Measure (EuclideanSpace ℝ (Fin k))) (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (Q_ε : EuclideanSpace ℝ (Fin k) → Matrix (Fin q) (Fin q) ℝ) (hQ_ε : Measurable Q_ε)
    [IsProbabilityMeasure π_θ] [IsMarkovKernel κ_pr] (hPos : ∀ θ, (Q_ε θ).PosDef) :
    IsProbabilityMeasure (gaussianHierarchicalJoint A π_θ κ_pr Q_ε hQ_ε) ∧
      ∀ θ m, gaussianLikelihoodKernel A Q_ε hQ_ε (θ, m) =
        volume.withDensity (TauCeti.Probability.multivariateGaussianPDF (A m) (Q_ε θ)⁻¹) :=
  ⟨by rw [gaussianHierarchicalJoint_def]; infer_instance,
    fun θ m ↦ gaussianLikelihoodKernel_eq_withDensity A Q_ε hQ_ε (hPos θ) m⟩

end GaussianHierarchicalJoint

section SeparableDisintegration

variable {X : Type*} [NormedAddCommGroup X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [BorelSpace X] {k q : ℕ}

/-- Full joint posterior Markov kernel `κ_lik†(π_θ ⊗ₘ κ_pr)` from observations `y` to `(θ, m)`. -/
def jointPosteriorKernel (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q)))
    [IsFiniteMeasure π_θ] [IsFiniteKernel κ_pr] [IsFiniteKernel κ_lik] :
    Kernel (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin k) × X) :=
  κ_lik†(hierarchicalPriorJoint π_θ κ_pr)

/-- Defining formula for `jointPosteriorKernel`. -/
theorem jointPosteriorKernel_def (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q)))
    [IsFiniteMeasure π_θ] [IsFiniteKernel κ_pr] [IsFiniteKernel κ_lik] :
    jointPosteriorKernel π_θ κ_pr κ_lik = κ_lik†(hierarchicalPriorJoint π_θ κ_pr) := by rfl

instance isMarkovKernel_jointPosteriorKernel (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q)))
    [IsFiniteMeasure π_θ] [IsFiniteKernel κ_pr] [IsFiniteKernel κ_lik] :
    IsMarkovKernel (jointPosteriorKernel π_θ κ_pr κ_lik) := by
  rw [jointPosteriorKernel_def]; infer_instance

/-- Hyperparameter marginal posterior Markov kernel `y ↦ P(dθ | y)`. -/
def hyperparamPosteriorKernel (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q)))
    [IsFiniteMeasure π_θ] [IsFiniteKernel κ_pr] [IsFiniteKernel κ_lik] :
    Kernel (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin k)) :=
  Kernel.fst (jointPosteriorKernel π_θ κ_pr κ_lik)

/-- Defining formula for `hyperparamPosteriorKernel`. -/
theorem hyperparamPosteriorKernel_def (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q)))
    [IsFiniteMeasure π_θ] [IsFiniteKernel κ_pr] [IsFiniteKernel κ_lik] :
    hyperparamPosteriorKernel π_θ κ_pr κ_lik =
      Kernel.fst (jointPosteriorKernel π_θ κ_pr κ_lik) := by rfl

instance isMarkovKernel_hyperparamPosteriorKernel (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q)))
    [IsFiniteMeasure π_θ] [IsFiniteKernel κ_pr] [IsFiniteKernel κ_lik] :
    IsMarkovKernel (hyperparamPosteriorKernel π_θ κ_pr κ_lik) := by
  rw [hyperparamPosteriorKernel_def]; infer_instance

/-- Conditional parameter posterior Markov kernel `(θ, y) ↦ P(dm | θ, y)`. -/
def condParamPosteriorKernel (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q)))
    [IsFiniteMeasure π_θ] [IsFiniteKernel κ_pr] [IsFiniteKernel κ_lik] :
    Kernel (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin q)) X :=
  Kernel.comap (Kernel.condKernel (jointPosteriorKernel π_θ κ_pr κ_lik)) Prod.swap measurable_swap

/-- Defining formula for `condParamPosteriorKernel`. -/
theorem condParamPosteriorKernel_def (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q)))
    [IsFiniteMeasure π_θ] [IsFiniteKernel κ_pr] [IsFiniteKernel κ_lik] :
    condParamPosteriorKernel π_θ κ_pr κ_lik =
      Kernel.comap (Kernel.condKernel (jointPosteriorKernel π_θ κ_pr κ_lik))
        Prod.swap measurable_swap := by rfl

instance isMarkovKernel_condParamPosteriorKernel (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q)))
    [IsFiniteMeasure π_θ] [IsFiniteKernel κ_pr] [IsFiniteKernel κ_lik] :
    IsMarkovKernel (condParamPosteriorKernel π_θ κ_pr κ_lik) := by
  rw [condParamPosteriorKernel_def]; infer_instance

/-- Parameter marginal posterior Markov kernel `y ↦ P(dm | y)`. -/
def paramMarginalPosteriorKernel (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q)))
    [IsFiniteMeasure π_θ] [IsFiniteKernel κ_pr] [IsFiniteKernel κ_lik] :
    Kernel (EuclideanSpace ℝ (Fin q)) X := Kernel.snd (jointPosteriorKernel π_θ κ_pr κ_lik)

/-- Defining formula for `paramMarginalPosteriorKernel`. -/
theorem paramMarginalPosteriorKernel_def (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q)))
    [IsFiniteMeasure π_θ] [IsFiniteKernel κ_pr] [IsFiniteKernel κ_lik] :
    paramMarginalPosteriorKernel π_θ κ_pr κ_lik =
      Kernel.snd (jointPosteriorKernel π_θ κ_pr κ_lik) := by rfl

instance isMarkovKernel_paramMarginalPosteriorKernel (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q)))
    [IsFiniteMeasure π_θ] [IsFiniteKernel κ_pr] [IsFiniteKernel κ_lik] :
    IsMarkovKernel (paramMarginalPosteriorKernel π_θ κ_pr κ_lik) := by
  rw [paramMarginalPosteriorKernel_def]; infer_instance

/-- Regular disintegration of `jointPosteriorKernel` into `hyperparamPosteriorKernel` and
`condParamPosteriorKernel`. -/
theorem jointPosteriorKernel_disintegrate (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q)))
    [IsFiniteMeasure π_θ] [IsFiniteKernel κ_pr] [IsFiniteKernel κ_lik] :
    hyperparamPosteriorKernel π_θ κ_pr κ_lik ⊗ₖ
        Kernel.comap (condParamPosteriorKernel π_θ κ_pr κ_lik) Prod.swap measurable_swap =
      jointPosteriorKernel π_θ κ_pr κ_lik := by
  have hswap : Kernel.comap (condParamPosteriorKernel π_θ κ_pr κ_lik) Prod.swap measurable_swap =
      Kernel.condKernel (jointPosteriorKernel π_θ κ_pr κ_lik) := by
    ext p s; simp [condParamPosteriorKernel_def]
  rw [hyperparamPosteriorKernel_def, hswap]
  exact Kernel.disintegrate (jointPosteriorKernel π_θ κ_pr κ_lik) _

/-- Measure-theoretic hierarchical Bayes disintegration: composing `P(dy)` with `P(dθ | y)` and
`P(dm | θ, y)` recovers the swapped forward hierarchical joint law. -/
theorem hierarchical_bayes_disintegration (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q)))
    [IsFiniteMeasure π_θ] [IsFiniteKernel κ_pr] [IsFiniteKernel κ_lik] :
    obsMarginalMeasure π_θ κ_pr κ_lik ⊗ₘ
        (hyperparamPosteriorKernel π_θ κ_pr κ_lik ⊗ₖ
          Kernel.comap (condParamPosteriorKernel π_θ κ_pr κ_lik) Prod.swap measurable_swap) =
      (hierarchicalJointMeasure π_θ κ_pr κ_lik).map Prod.swap := by
  have hobs : obsMarginalMeasure π_θ κ_pr κ_lik = κ_lik ∘ₘ hierarchicalPriorJoint π_θ κ_pr := rfl
  have hjoint : hierarchicalJointMeasure π_θ κ_pr κ_lik =
      hierarchicalPriorJoint π_θ κ_pr ⊗ₘ κ_lik := rfl
  rw [jointPosteriorKernel_disintegrate, hobs, jointPosteriorKernel_def, hjoint,
    compProd_posterior_eq_map_swap]

/-- Almost everywhere with respect to `obsMarginalMeasure`, `hyperparamPosteriorKernel` agrees with
the direct Bayes posterior `(κ_lik ∘ₖ (Kernel.id ×ₖ κ_pr))†π_θ` of `θ` given `y`. -/
theorem hyperparamPosteriorKernel_ae_eq_posterior (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q)))
    [IsFiniteMeasure π_θ] [IsMarkovKernel κ_pr] [IsFiniteKernel κ_lik] :
    hyperparamPosteriorKernel π_θ κ_pr κ_lik =ᵐ[obsMarginalMeasure π_θ κ_pr κ_lik]
      (κ_lik ∘ₖ (Kernel.id ×ₖ κ_pr))†π_θ := by
  have hobs : (κ_lik ∘ₖ (Kernel.id ×ₖ κ_pr)) ∘ₘ π_θ = obsMarginalMeasure π_θ κ_pr κ_lik := by
    rw [obsMarginalMeasure_def, Measure.compProd_eq_comp_prod, Measure.comp_assoc]
  have hobs' : obsMarginalMeasure π_θ κ_pr κ_lik = κ_lik ∘ₘ hierarchicalPriorJoint π_θ κ_pr := rfl
  rw [← hobs]; refine ae_eq_posterior_of_compProd_eq ?_; rw [hobs]
  let proj : (EuclideanSpace ℝ (Fin k) × X) × EuclideanSpace ℝ (Fin q) →
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin q) := fun p ↦ (p.1.1, p.2)
  have hproj : Measurable proj := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hfst : ((hierarchicalPriorJoint π_θ κ_pr) ⊗ₘ κ_lik).map proj =
      π_θ ⊗ₘ (κ_lik ∘ₖ (Kernel.id ×ₖ κ_pr)) := by
    ext s hs
    have hs' : MeasurableSet (proj ⁻¹' s) := hs.preimage hproj
    rw [Measure.map_apply hproj hs, hierarchicalPriorJoint_def, Measure.compProd_apply hs',
      Measure.compProd_apply hs,
      Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left hs')]
    refine lintegral_congr fun θ ↦ ?_
    rw [Kernel.comp_apply' _ _ _ (measurable_prodMk_left hs),
      Kernel.lintegral_id_prod (Kernel.measurable_coe κ_lik (measurable_prodMk_left hs)) κ_pr θ]
    rfl
  calc
    obsMarginalMeasure π_θ κ_pr κ_lik ⊗ₘ hyperparamPosteriorKernel π_θ κ_pr κ_lik
        = ((obsMarginalMeasure π_θ κ_pr κ_lik) ⊗ₘ
            jointPosteriorKernel π_θ κ_pr κ_lik).map (Prod.map id Prod.fst) := by
          rw [hyperparamPosteriorKernel_def, Kernel.fst_eq, Measure.compProd_map measurable_fst]
    _ = ((hierarchicalPriorJoint π_θ κ_pr) ⊗ₘ κ_lik).map (fun p ↦ (p.2, p.1.1)) := by
          rw [hobs', jointPosteriorKernel_def, compProd_posterior_eq_map_swap,
            Measure.map_map (by fun_prop) measurable_swap]; rfl
    _ = (π_θ ⊗ₘ (κ_lik ∘ₖ (Kernel.id ×ₖ κ_pr))).map Prod.swap := by
          rw [← hfst, Measure.map_map measurable_swap hproj]; rfl

/-- Parameter marginalization identity: the marginal posterior `P(dm | y)` integrates the
conditional posterior `P(dm | θ, y)` against the hyperparameter posterior `P(dθ | y)`. -/
theorem paramMarginalPosteriorKernel_eq_bind (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q)))
    [IsFiniteMeasure π_θ] [IsFiniteKernel κ_pr] [IsFiniteKernel κ_lik]
    (y : EuclideanSpace ℝ (Fin q)) : paramMarginalPosteriorKernel π_θ κ_pr κ_lik y =
      (hyperparamPosteriorKernel π_θ κ_pr κ_lik y).bind
        (fun θ ↦ condParamPosteriorKernel π_θ κ_pr κ_lik (θ, y)) := by
  ext s hs
  have hm : Measurable (fun θ ↦ condParamPosteriorKernel π_θ κ_pr κ_lik (θ, y)) := by fun_prop
  rw [paramMarginalPosteriorKernel_def, ← jointPosteriorKernel_disintegrate,
    Kernel.snd_apply' _ _ hs, Kernel.compProd_apply (hs.preimage measurable_snd),
    Measure.bind_apply hs hm.aemeasurable]; rfl

/-- Real-valued Bochner-integral form of parameter marginalization for measurable events `s ⊆ X`. -/
theorem paramMarginalPosteriorKernel_real_apply (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q)))
    [IsFiniteMeasure π_θ] [IsFiniteKernel κ_pr] [IsFiniteKernel κ_lik]
    (y : EuclideanSpace ℝ (Fin q)) {s : Set X} (hs : MeasurableSet s) :
    (paramMarginalPosteriorKernel π_θ κ_pr κ_lik y).real s =
      ∫ θ, (condParamPosteriorKernel π_θ κ_pr κ_lik (θ, y)).real s
        ∂(hyperparamPosteriorKernel π_θ κ_pr κ_lik y) := by
  have hm_meas : Measurable (fun θ ↦ condParamPosteriorKernel π_θ κ_pr κ_lik (θ, y)) := by fun_prop
  have hm_coe : Measurable (fun θ ↦ condParamPosteriorKernel π_θ κ_pr κ_lik (θ, y) s) :=
    (Kernel.measurable_coe (condParamPosteriorKernel π_θ κ_pr κ_lik) hs).comp (by fun_prop)
  rw [measureReal_def, paramMarginalPosteriorKernel_eq_bind,
    Measure.bind_apply hs hm_meas.aemeasurable,
    ← integral_toReal hm_coe.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ s)]; rfl

end SeparableDisintegration

end HierarchicalBayes

/-! ### Mass-weighted inner product, weighted adjoints, and generalized eigenproblems -/

section MassWeightedLinearAlgebra

variable {n q r s : ℕ}

/-- Mass-matrix-weighted bilinear inner product `⟨x, y⟩_M = xᵀ M y` on `Fin n → ℝ`. -/
def massInner (M : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) : ℝ := x ⬝ᵥ (M *ᵥ y)

/-- Defining formula for `massInner`. -/
theorem massInner_def (M : Matrix (Fin n) (Fin n) ℝ) :
    massInner M = fun x y ↦ x ⬝ᵥ (M *ᵥ y) := by rfl

/-- Pointwise evaluation of `massInner`. -/
@[simp, grind =]
theorem massInner_apply (M : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    massInner M x y = x ⬝ᵥ (M *ᵥ y) := by rfl

/-- Symmetry of `massInner` for a symmetric matrix `M`. -/
theorem massInner_comm {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (x y : Fin n → ℝ) :
    massInner M x y = massInner M y x := by
  rw [massInner_apply, massInner_apply, dotProduct_mulVec, ← mulVec_transpose, hM.eq,
    dotProduct_comm]

/-- Symmetry of `massInner` for a positive-definite mass matrix `M`. -/
theorem massInner_symm_of_posDef {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (x y : Fin n → ℝ) : massInner M x y = massInner M y x :=
  massInner_comm (isHermitian_iff_isSymm.mp hM.isHermitian) x y

/-- Additivity of `massInner` in its first argument. -/
theorem massInner_add_left (M : Matrix (Fin n) (Fin n) ℝ) (x₁ x₂ y : Fin n → ℝ) :
    massInner M (x₁ + x₂) y = massInner M x₁ y + massInner M x₂ y := by simp [add_dotProduct]

/-- Additivity of `massInner` in its second argument. -/
theorem massInner_add_right (M : Matrix (Fin n) (Fin n) ℝ) (x y₁ y₂ : Fin n → ℝ) :
    massInner M x (y₁ + y₂) = massInner M x y₁ + massInner M x y₂ := by
  simp [mulVec_add, dotProduct_add]

/-- Scalar linearity of `massInner` in its first argument. -/
theorem massInner_smul_left (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x y : Fin n → ℝ) :
    massInner M (c • x) y = c * massInner M x y := by simp [smul_dotProduct]

/-- Scalar linearity of `massInner` in its second argument. -/
theorem massInner_smul_right (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x y : Fin n → ℝ) :
    massInner M x (c • y) = c * massInner M x y := by simp [mulVec_smul, dotProduct_smul]

/-- Nonnegativity of `⟨x, x⟩_M` when `M` is positive semidefinite. -/
theorem massInner_self_nonneg {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (x : Fin n → ℝ) : 0 ≤ massInner M x x := by
  simpa [massInner_apply] using hM.dotProduct_mulVec_nonneg x

/-- Nonnegativity of `⟨x, x⟩_M` when `M` is positive definite. -/
theorem massInner_self_nonneg_of_posDef {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (x : Fin n → ℝ) : 0 ≤ massInner M x x := massInner_self_nonneg hM.posSemidef x

/-- Strict positivity of `⟨x, x⟩_M` for nonzero `x` when `M` is positive definite. -/
theorem massInner_self_pos {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < massInner M x x := by
  simpa [massInner_apply] using hM.dotProduct_mulVec_pos hx

/-- Definiteness of `⟨x, x⟩_M` when `M` is positive definite. -/
theorem massInner_self_eq_zero_iff {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {x : Fin n → ℝ} : massInner M x x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by by_contra hx; exact (massInner_self_pos hM hx).ne' h, fun h ↦ by simp [h]⟩

/-- Matrix-weighted quadratic form `‖x‖²_W = xᵀ W x` on `Fin m → ℝ`. -/
def weightedQuadNormSq {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) : ℝ := x ⬝ᵥ (W *ᵥ x)

/-- Defining formula for `weightedQuadNormSq`. -/
theorem weightedQuadNormSq_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    weightedQuadNormSq W = fun x ↦ x ⬝ᵥ (W *ᵥ x) := by rfl

/-- Pointwise evaluation of `weightedQuadNormSq`. -/
@[simp, grind =]
theorem weightedQuadNormSq_apply {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    weightedQuadNormSq W x = x ⬝ᵥ (W *ᵥ x) := by rfl

/-- On `Fin n → ℝ`, `weightedQuadNormSq M x` coincides with `massInner M x x`. -/
theorem weightedQuadNormSq_eq_massInner (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    weightedQuadNormSq M x = massInner M x x := by rfl

/-- Expansion of `‖x - y‖²_W` for a symmetric matrix `W`. -/
theorem weightedQuadNormSq_sub {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.IsSymm)
    (x y : Fin m → ℝ) :
    weightedQuadNormSq W (x - y) =
      weightedQuadNormSq W x - 2 * (x ⬝ᵥ (W *ᵥ y)) + weightedQuadNormSq W y := by
  have hsymm : y ⬝ᵥ (W *ᵥ x) = x ⬝ᵥ (W *ᵥ y) := massInner_comm hW y x
  simp only [weightedQuadNormSq_apply, mulVec_sub, sub_dotProduct, dotProduct_sub, hsymm]; ring

/-- Expansion of `‖x‖²_W` in terms of the Euclidean inner product with `W.toEuclideanLin`. -/
theorem inner_toEuclideanLin_eq_weightedQuadNormSq {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ⟪x, W.toEuclideanLin x⟫ = weightedQuadNormSq W x := by
  rw [PiLp.inner_apply]
  have happly : (W.toEuclideanLin x).ofLp = W *ᵥ x.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) W x
  rw [happly, weightedQuadNormSq_apply]; simp [dotProduct, mul_comm]

/-- Nonnegativity of `‖x‖²_W` when `W` is positive semidefinite. -/
theorem weightedQuadNormSq_nonneg {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef)
    (x : Fin m → ℝ) : 0 ≤ weightedQuadNormSq W x := by
  simpa [weightedQuadNormSq_apply] using hW.dotProduct_mulVec_nonneg x

/-- Strict positivity of `‖x‖²_W` for nonzero `x` when `W` is positive definite. -/
theorem weightedQuadNormSq_pos {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef)
    {x : Fin m → ℝ} (hx : x ≠ 0) : 0 < weightedQuadNormSq W x := by
  simpa [weightedQuadNormSq_apply] using hW.dotProduct_mulVec_pos hx

/-- Definiteness of `‖x‖²_W` when `W` is positive definite. -/
theorem weightedQuadNormSq_eq_zero_iff {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef)
    {x : Fin m → ℝ} : weightedQuadNormSq W x = 0 ↔ x = 0 := massInner_self_eq_zero_iff hW

/-- Adjoint `F^♯ = M⁻¹ Fᵀ` of `F : ℝ^n_M → ℝ^q`. -/
def sharpAdjoint (M : Matrix (Fin n) (Fin n) ℝ) (F : Matrix (Fin q) (Fin n) ℝ) :
    Matrix (Fin n) (Fin q) ℝ := M⁻¹ * Fᵀ

/-- Defining formula for `sharpAdjoint`. -/
theorem sharpAdjoint_def (M : Matrix (Fin n) (Fin n) ℝ) (F : Matrix (Fin q) (Fin n) ℝ) :
    sharpAdjoint M F = M⁻¹ * Fᵀ := by rfl

/-- Zero operator mapped under `sharpAdjoint`. -/
@[simp, grind =]
theorem sharpAdjoint_zero (M : Matrix (Fin n) (Fin n) ℝ) :
    sharpAdjoint M (0 : Matrix (Fin q) (Fin n) ℝ) = 0 := by simp [sharpAdjoint_def]

/-- Additivity of `sharpAdjoint`. -/
@[simp, grind =]
theorem sharpAdjoint_add (M : Matrix (Fin n) (Fin n) ℝ) (F G : Matrix (Fin q) (Fin n) ℝ) :
    sharpAdjoint M (F + G) = sharpAdjoint M F + sharpAdjoint M G := by
  rw [sharpAdjoint_def, sharpAdjoint_def, sharpAdjoint_def, transpose_add, Matrix.mul_add]

/-- Scalar homogeneity of `sharpAdjoint`. -/
@[simp, grind =]
theorem sharpAdjoint_smul (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (F : Matrix (Fin q) (Fin n) ℝ) :
    sharpAdjoint M (c • F) = c • sharpAdjoint M F := by
  rw [sharpAdjoint_def, sharpAdjoint_def, transpose_smul, Matrix.mul_smul]

/-- Left-multiplying `sharpAdjoint M F` by invertible `M` recovers `Fᵀ`. -/
theorem mul_sharpAdjoint {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (F : Matrix (Fin q) (Fin n) ℝ) : M * sharpAdjoint M F = Fᵀ := by
  rw [sharpAdjoint_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM, Matrix.one_mul]

/-- Composition rule `(G * F)^♯ = F^♯ * Gᵀ`. -/
theorem sharpAdjoint_mul (M : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin r) (Fin q) ℝ)
    (F : Matrix (Fin q) (Fin n) ℝ) : sharpAdjoint M (G * F) = sharpAdjoint M F * Gᵀ := by
  rw [sharpAdjoint_def, sharpAdjoint_def, transpose_mul, Matrix.mul_assoc]

/-- Exact adjointness `(F x) ⬝ᵥ z = ⟨x, F^♯ z⟩_M` for invertible `M`. -/
theorem dotProduct_mulVec_eq_massInner_sharpAdjoint {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (F : Matrix (Fin q) (Fin n) ℝ) (x : Fin n → ℝ) (z : Fin q → ℝ) :
    (F *ᵥ x) ⬝ᵥ z = massInner M x (sharpAdjoint M F *ᵥ z) := by
  rw [massInner_apply, mulVec_mulVec, mul_sharpAdjoint hM, dotProduct_mulVec, vecMul_transpose]

/-- Exact adjointness `(F x) ⬝ᵥ z = ⟨x, F^♯ z⟩_M` when `M` is positive definite. -/
theorem dotProduct_mulVec_eq_massInner_sharpAdjoint_of_posDef {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (F : Matrix (Fin q) (Fin n) ℝ) (x : Fin n → ℝ) (z : Fin q → ℝ) :
    (F *ᵥ x) ⬝ᵥ z = massInner M x (sharpAdjoint M F *ᵥ z) :=
  dotProduct_mulVec_eq_massInner_sharpAdjoint (isUnit_iff_ne_zero.mpr hM.det_pos.ne') F x z

/-- Explicit inverse `(R^♯)⁻¹ = (R⁻¹)ᵀ M` of the sharp adjoint of an invertible matrix `R`. -/
theorem inv_sharpAdjoint {M R : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (hR : IsUnit R.det) : (sharpAdjoint M R)⁻¹ = (R⁻¹)ᵀ * M := by
  refine Matrix.inv_eq_right_inv ?_
  calc
    sharpAdjoint M R * ((R⁻¹)ᵀ * M)
        = M⁻¹ * (R⁻¹ * R)ᵀ * M := by
          rw [sharpAdjoint_def, transpose_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [Matrix.nonsing_inv_mul R hR, transpose_one, Matrix.mul_one,
            Matrix.nonsing_inv_mul M hM]

/-- Preconditioning transition identity `(R^♯)⁻¹ R̂^♯ = (R̂ R⁻¹)ᵀ` for invertible `M` and `R`. -/
theorem inv_sharpAdjoint_mul_sharpAdjoint {M R R_hat : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hR : IsUnit R.det) :
    (sharpAdjoint M R)⁻¹ * sharpAdjoint M R_hat = (R_hat * R⁻¹)ᵀ := by
  rw [inv_sharpAdjoint hM hR, sharpAdjoint_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc M M⁻¹ R_hatᵀ, Matrix.mul_nonsing_inv M hM, Matrix.one_mul, ← transpose_mul]

/-- Adjoint `V^⋄ = Vᵀ M` of `V : ℝ^r → ℝ^n_M`. -/
def diamondAdjoint (M : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin r) (Fin n) ℝ := Vᵀ * M

/-- Defining formula for `diamondAdjoint`. -/
theorem diamondAdjoint_def (M : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) :
    diamondAdjoint M V = Vᵀ * M := by rfl

/-- Zero operator mapped under `diamondAdjoint`. -/
@[simp, grind =]
theorem diamondAdjoint_zero (M : Matrix (Fin n) (Fin n) ℝ) :
    diamondAdjoint M (0 : Matrix (Fin n) (Fin r) ℝ) = 0 := by simp [diamondAdjoint_def]

/-- Additivity of `diamondAdjoint`. -/
@[simp, grind =]
theorem diamondAdjoint_add (M : Matrix (Fin n) (Fin n) ℝ) (V W : Matrix (Fin n) (Fin r) ℝ) :
    diamondAdjoint M (V + W) = diamondAdjoint M V + diamondAdjoint M W := by
  rw [diamondAdjoint_def, diamondAdjoint_def, diamondAdjoint_def, transpose_add, Matrix.add_mul]

/-- Scalar homogeneity of `diamondAdjoint`. -/
@[simp, grind =]
theorem diamondAdjoint_smul (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (V : Matrix (Fin n) (Fin r) ℝ) :
    diamondAdjoint M (c • V) = c • diamondAdjoint M V := by
  rw [diamondAdjoint_def, diamondAdjoint_def, transpose_smul, Matrix.smul_mul]

/-- Right-multiplying `diamondAdjoint M V` by `M⁻¹` recovers `Vᵀ` when `M` is invertible. -/
theorem diamondAdjoint_mul_inv {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (V : Matrix (Fin n) (Fin r) ℝ) : diamondAdjoint M V * M⁻¹ = Vᵀ := by
  rw [diamondAdjoint_def, Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM, Matrix.mul_one]

/-- Composition rule `(V * C)^⋄ = Cᵀ * V^⋄`. -/
theorem diamondAdjoint_mul (M : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (C : Matrix (Fin r) (Fin s) ℝ) : diamondAdjoint M (V * C) = Cᵀ * diamondAdjoint M V := by
  rw [diamondAdjoint_def, diamondAdjoint_def, transpose_mul, Matrix.mul_assoc]

/-- Identity `(R⁻¹ V)^⋄ = Vᵀ (R^♯)⁻¹` for preconditioned bases. -/
theorem diamondAdjoint_inv_mul {M R : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (hR : IsUnit R.det) (V : Matrix (Fin n) (Fin r) ℝ) :
    diamondAdjoint M (R⁻¹ * V) = Vᵀ * (sharpAdjoint M R)⁻¹ := by
  rw [diamondAdjoint_def, transpose_mul, Matrix.mul_assoc, inv_sharpAdjoint hM hR]

/-- Involutive duality `(V^⋄)^♯ = V` for symmetric invertible `M`. -/
theorem sharpAdjoint_diamondAdjoint {M : Matrix (Fin n) (Fin n) ℝ} (hMsymm : M.IsSymm)
    (hM : IsUnit M.det) (V : Matrix (Fin n) (Fin r) ℝ) :
    sharpAdjoint M (diamondAdjoint M V) = V := by
  rw [sharpAdjoint_def, diamondAdjoint_def, transpose_mul, transpose_transpose, hMsymm.eq,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hM, Matrix.one_mul]

/-- Involutive duality `(F^♯)^⋄ = F` for symmetric invertible `M`. -/
theorem diamondAdjoint_sharpAdjoint {M : Matrix (Fin n) (Fin n) ℝ} (hMsymm : M.IsSymm)
    (hM : IsUnit M.det) (F : Matrix (Fin q) (Fin n) ℝ) :
    diamondAdjoint M (sharpAdjoint M F) = F := by
  have hMinv : (M⁻¹)ᵀ = M⁻¹ := by rw [transpose_nonsing_inv, hMsymm.eq]
  rw [diamondAdjoint_def, sharpAdjoint_def, transpose_mul, transpose_transpose, hMinv,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul M hM, Matrix.mul_one]

/-- Exact adjointness `⟨V c, y⟩_M = c ⬝ᵥ (V^⋄ y)` between `ℝ^r` and `ℝ^n_M`. -/
theorem massInner_mulVec_eq_dotProduct_diamondAdjoint (M : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (c : Fin r → ℝ) (y : Fin n → ℝ) :
    massInner M (V *ᵥ c) y = c ⬝ᵥ (diamondAdjoint M V *ᵥ y) := by
  rw [massInner_apply, diamondAdjoint_def, ← mulVec_mulVec, dotProduct_comm (V *ᵥ c),
    dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

/-- Discretized precision identity: for `Q = M⁻¹ B` with invertible `M`, `⟨x, Q y⟩_M = x ⬝ᵥ (B y)`.
-/
theorem massInner_inv_mul_eq_dotProduct {M B : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (x y : Fin n → ℝ) : massInner M x ((M⁻¹ * B) *ᵥ y) = x ⬝ᵥ (B *ᵥ y) := by
  rw [massInner_apply, mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM,
    Matrix.one_mul]

/-- Self-adjointness of `Q = M⁻¹ B` in the `M`-inner product when `M` and `B` are symmetric. -/
theorem massInner_inv_mul_comm {M B : Matrix (Fin n) (Fin n) ℝ} (hMsymm : M.IsSymm)
    (hM : IsUnit M.det) (hB : B.IsSymm) (x y : Fin n → ℝ) :
    massInner M x ((M⁻¹ * B) *ᵥ y) = massInner M ((M⁻¹ * B) *ᵥ x) y := by
  rw [massInner_inv_mul_eq_dotProduct hM, massInner_comm hMsymm ((M⁻¹ * B) *ᵥ x) y,
    massInner_inv_mul_eq_dotProduct hM]
  exact massInner_comm hB x y

/-- For `Q = M⁻¹ B` with invertible `M` and positive-definite `B`, `M Q = B` is positive definite.
-/
theorem posDef_mul_inv_mul {M B : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (hB : B.PosDef) : (M * (M⁻¹ * B)).PosDef := by
  rwa [← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM, Matrix.one_mul]

/-- Strict positivity of `⟨x, (M⁻¹ B) x⟩_M` for nonzero `x` when `M` is invertible and `B` is
positive definite. -/
theorem massInner_inv_mul_self_pos {M B : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (hB : B.PosDef) {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < massInner M x ((M⁻¹ * B) *ᵥ x) := by
  rw [massInner_inv_mul_eq_dotProduct hM]; simpa using hB.dotProduct_mulVec_pos hx

/-- Cholesky reduction of the symmetric generalized eigenvalue problem `H X = B X diag(d)` with
`B = L Lᵀ` and `Y = Lᵀ X` to the standard symmetric eigenvalue problem
`(L⁻¹ H L⁻ᵀ) Y = Y diag(d)`. -/
theorem cholesky_gevp_iff {H B L : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (hL : IsUnit L.det) (hB : B = L * Lᵀ) {X Y : Matrix (Fin n) (Fin r) ℝ} (hY : Y = Lᵀ * X)
    (d : Fin r → ℝ) :
    (L⁻¹ * H * (L⁻¹)ᵀ).IsSymm ∧
      (H * X = B * X * Matrix.diagonal d ↔ (L⁻¹ * H * (L⁻¹)ᵀ) * Y = Y * Matrix.diagonal d) := by
  refine ⟨?_, ?_⟩
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hH.eq, Matrix.mul_assoc]
  · have hLinvT_LT : (L⁻¹)ᵀ * Lᵀ = 1 := by
      rw [← transpose_mul, Matrix.mul_nonsing_inv L hL, transpose_one]
    have hprod : (L⁻¹ * H * (L⁻¹)ᵀ) * Y = L⁻¹ * (H * X) := by
      rw [hY, Matrix.mul_assoc (L⁻¹ * H) (L⁻¹)ᵀ (Lᵀ * X), ← Matrix.mul_assoc (L⁻¹)ᵀ Lᵀ X,
        hLinvT_LT, Matrix.one_mul, Matrix.mul_assoc]
    rw [hprod, hB, hY]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc L⁻¹ L (Lᵀ * (X * Matrix.diagonal d)), Matrix.nonsing_inv_mul L hL,
        Matrix.one_mul]
    · calc
        H * X = L * (L⁻¹ * (H * X)) := by
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv L hL, Matrix.one_mul]
        _ = L * Lᵀ * X * Matrix.diagonal d := by rw [h]; simp only [Matrix.mul_assoc]

/-- Euclidean orthonormality `Yᵀ Y = I` for `Y = Lᵀ X` is equivalent to `Xᵀ B X = I` for
`B = L Lᵀ`. -/
theorem cholesky_orthonormal_iff {B L : Matrix (Fin n) (Fin n) ℝ} (hB : B = L * Lᵀ)
    {X Y : Matrix (Fin n) (Fin r) ℝ} (hY : Y = Lᵀ * X) : Yᵀ * Y = 1 ↔ Xᵀ * B * X = 1 := by
  rw [hY, hB, transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]

end MassWeightedLinearAlgebra

/-! ### Discretized linear-Gaussian posterior and hyperparameter marginalization -/

section DiscretizedGaussianPosterior

variable {n q : ℕ}

/-- Prior-to-posterior precision update (misfit Hessian) `A^♯ Q_ε A` on `ℝ^n_M`. -/
def precisionUpdate (M : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    (Q_ε : Matrix (Fin q) (Fin q) ℝ) : Matrix (Fin n) (Fin n) ℝ := sharpAdjoint M A * Q_ε * A

/-- Defining formula for `precisionUpdate`. -/
theorem precisionUpdate_def (M : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    (Q_ε : Matrix (Fin q) (Fin q) ℝ) :
    precisionUpdate M A Q_ε = sharpAdjoint M A * Q_ε * A := by rfl

/-- Discretized linear-Gaussian posterior precision matrix `Q_post = Q_pr + A^♯ Q_ε A`. -/
def postPrecision (M Q_pr : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    (Q_ε : Matrix (Fin q) (Fin q) ℝ) : Matrix (Fin n) (Fin n) ℝ := Q_pr + precisionUpdate M A Q_ε

/-- Defining formula for `postPrecision`. -/
theorem postPrecision_def (M Q_pr : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    (Q_ε : Matrix (Fin q) (Fin q) ℝ) :
    postPrecision M Q_pr A Q_ε = Q_pr + precisionUpdate M A Q_ε := by rfl

/-- Subtracting the prior precision from `postPrecision` yields `precisionUpdate`. -/
@[simp, grind =]
theorem postPrecision_sub_prior (M Q_pr : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin q) (Fin n) ℝ) (Q_ε : Matrix (Fin q) (Fin q) ℝ) :
    postPrecision M Q_pr A Q_ε - Q_pr = precisionUpdate M A Q_ε :=
  add_sub_cancel_left Q_pr (precisionUpdate M A Q_ε)

/-- Information vector `g = Q_pr μ_pr + A^♯ Q_ε y` in the linear-Gaussian posterior mean system. -/
def infoVector (M Q_pr : Matrix (Fin n) (Fin n) ℝ) (μ_pr : Fin n → ℝ)
    (A : Matrix (Fin q) (Fin n) ℝ) (Q_ε : Matrix (Fin q) (Fin q) ℝ) (y : Fin q → ℝ) :
    Fin n → ℝ := Q_pr *ᵥ μ_pr + sharpAdjoint M A *ᵥ (Q_ε *ᵥ y)

/-- Defining formula for `infoVector`. -/
theorem infoVector_def (M Q_pr : Matrix (Fin n) (Fin n) ℝ) (μ_pr : Fin n → ℝ)
    (A : Matrix (Fin q) (Fin n) ℝ) (Q_ε : Matrix (Fin q) (Fin q) ℝ) (y : Fin q → ℝ) :
    infoVector M Q_pr μ_pr A Q_ε y = Q_pr *ᵥ μ_pr + sharpAdjoint M A *ᵥ (Q_ε *ᵥ y) := by rfl

/-- Discretized linear-Gaussian posterior mean `μ_post = Q_post⁻¹ (Q_pr μ_pr + A^♯ Q_ε y)`. -/
def postMean (M Q_pr : Matrix (Fin n) (Fin n) ℝ) (μ_pr : Fin n → ℝ)
    (A : Matrix (Fin q) (Fin n) ℝ) (Q_ε : Matrix (Fin q) (Fin q) ℝ) (y : Fin q → ℝ) :
    Fin n → ℝ := (postPrecision M Q_pr A Q_ε)⁻¹ *ᵥ infoVector M Q_pr μ_pr A Q_ε y

/-- Defining formula for `postMean`. -/
theorem postMean_def (M Q_pr : Matrix (Fin n) (Fin n) ℝ) (μ_pr : Fin n → ℝ)
    (A : Matrix (Fin q) (Fin n) ℝ) (Q_ε : Matrix (Fin q) (Fin q) ℝ) (y : Fin q → ℝ) :
    postMean M Q_pr μ_pr A Q_ε y =
      (postPrecision M Q_pr A Q_ε)⁻¹ *ᵥ infoVector M Q_pr μ_pr A Q_ε y := by rfl

/-- Left-multiplying `precisionUpdate` by invertible `M` yields `Aᵀ Q_ε A`. -/
theorem mul_precisionUpdate {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (A : Matrix (Fin q) (Fin n) ℝ) (Q_ε : Matrix (Fin q) (Fin q) ℝ) :
    M * precisionUpdate M A Q_ε = Aᵀ * Q_ε * A := by
  rw [precisionUpdate_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_sharpAdjoint hM]

/-- Left-multiplying `postPrecision` by invertible `M` yields `M Q_pr + Aᵀ Q_ε A`. -/
theorem mul_postPrecision {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (Q_pr : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    (Q_ε : Matrix (Fin q) (Fin q) ℝ) :
    M * postPrecision M Q_pr A Q_ε = M * Q_pr + Aᵀ * Q_ε * A := by
  rw [postPrecision_def, Matrix.mul_add, mul_precisionUpdate hM]

/-- Left-multiplying `infoVector` by invertible `M` yields `(M Q_pr) μ_pr + Aᵀ Q_ε y`. -/
theorem mulVec_infoVector {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (Q_pr : Matrix (Fin n) (Fin n) ℝ) (μ_pr : Fin n → ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    (Q_ε : Matrix (Fin q) (Fin q) ℝ) (y : Fin q → ℝ) :
    M *ᵥ infoVector M Q_pr μ_pr A Q_ε y = (M * Q_pr) *ᵥ μ_pr + Aᵀ *ᵥ (Q_ε *ᵥ y) := by
  rw [infoVector_def, mulVec_add, mulVec_mulVec, mulVec_mulVec, mul_sharpAdjoint hM]

/-- Positive semidefiniteness of `M * precisionUpdate M A Q_ε` when `Q_ε` is positive semidefinite.
-/
theorem posSemidef_mul_precisionUpdate {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (A : Matrix (Fin q) (Fin n) ℝ) {Q_ε : Matrix (Fin q) (Fin q) ℝ} (hQ_ε : Q_ε.PosSemidef) :
    (M * precisionUpdate M A Q_ε).PosSemidef := by
  rw [mul_precisionUpdate hM, ← conjTranspose_eq_transpose_of_trivial A]
  exact hQ_ε.conjTranspose_mul_mul_same A

/-- Positive definiteness of `M * postPrecision M Q_pr A Q_ε` when `M * Q_pr` is positive definite
and `Q_ε` is positive semidefinite. -/
theorem posDef_mul_postPrecision {M Q_pr : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (hMQ_pr : (M * Q_pr).PosDef) (A : Matrix (Fin q) (Fin n) ℝ)
    {Q_ε : Matrix (Fin q) (Fin q) ℝ} (hQ_ε : Q_ε.PosSemidef) :
    (M * postPrecision M Q_pr A Q_ε).PosDef := by
  rw [mul_postPrecision hM]
  exact hMQ_pr.add_posSemidef (by
    rw [← conjTranspose_eq_transpose_of_trivial A]; exact hQ_ε.conjTranspose_mul_mul_same A)

/-- Symmetry of `M * postPrecision M Q_pr A Q_ε`. -/
theorem isSymm_mul_postPrecision {M Q_pr : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (hMQ_pr : (M * Q_pr).PosDef) (A : Matrix (Fin q) (Fin n) ℝ)
    {Q_ε : Matrix (Fin q) (Fin q) ℝ} (hQ_ε : Q_ε.PosSemidef) :
    (M * postPrecision M Q_pr A Q_ε).IsSymm :=
  isHermitian_iff_isSymm.mp (posDef_mul_postPrecision hM hMQ_pr A hQ_ε).isHermitian

/-- Strict positivity of `(postPrecision M Q_pr A Q_ε).det`. -/
theorem det_postPrecision_pos {M Q_pr : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (hMQ_pr : (M * Q_pr).PosDef) (A : Matrix (Fin q) (Fin n) ℝ)
    {Q_ε : Matrix (Fin q) (Fin q) ℝ} (hQ_ε : Q_ε.PosSemidef) :
    0 < (postPrecision M Q_pr A Q_ε).det := by
  have hprod : 0 < M.det * (postPrecision M Q_pr A Q_ε).det := by
    rw [← det_mul]
    exact (posDef_mul_postPrecision (isUnit_iff_ne_zero.mpr hM.det_pos.ne') hMQ_pr A hQ_ε).det_pos
  exact pos_of_mul_pos_right hprod hM.det_pos.le

/-- Invertibility of `postPrecision M Q_pr A Q_ε` via its determinant. -/
theorem isUnit_det_postPrecision {M Q_pr : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (hMQ_pr : (M * Q_pr).PosDef) (A : Matrix (Fin q) (Fin n) ℝ)
    {Q_ε : Matrix (Fin q) (Fin q) ℝ} (hQ_ε : Q_ε.PosSemidef) :
    IsUnit (postPrecision M Q_pr A Q_ε).det :=
  isUnit_iff_ne_zero.mpr (det_postPrecision_pos hM hMQ_pr A hQ_ε).ne'

/-- Exact linear system `Q_post μ_post = g` satisfied by `postMean`. -/
theorem postPrecision_mulVec_postMean {M Q_pr : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (hMQ_pr : (M * Q_pr).PosDef) (μ_pr : Fin n → ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    {Q_ε : Matrix (Fin q) (Fin q) ℝ} (hQ_ε : Q_ε.PosSemidef) (y : Fin q → ℝ) :
    postPrecision M Q_pr A Q_ε *ᵥ postMean M Q_pr μ_pr A Q_ε y =
      infoVector M Q_pr μ_pr A Q_ε y := by
  rw [postMean_def, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_postPrecision hM hMQ_pr A hQ_ε), one_mulVec]

/-- Euclidean normal equations `(M Q_post) μ_post = (M Q_pr) μ_pr + Aᵀ Q_ε y`. -/
theorem mul_postPrecision_mulVec_postMean {M Q_pr : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (hMQ_pr : (M * Q_pr).PosDef) (μ_pr : Fin n → ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    {Q_ε : Matrix (Fin q) (Fin q) ℝ} (hQ_ε : Q_ε.PosSemidef) (y : Fin q → ℝ) :
    (M * postPrecision M Q_pr A Q_ε) *ᵥ postMean M Q_pr μ_pr A Q_ε y =
      (M * Q_pr) *ᵥ μ_pr + Aᵀ *ᵥ (Q_ε *ᵥ y) := by
  rw [← mulVec_mulVec, postPrecision_mulVec_postMean hM hMQ_pr μ_pr A hQ_ε y,
    mulVec_infoVector (isUnit_iff_ne_zero.mpr hM.det_pos.ne')]

/-- Mass-matrix determinant cancellation
`(M Q_pr).det / (M Q_post).det = Q_pr.det / Q_post.det` for `postPrecision`. -/
theorem det_mul_prior_div_det_mul_postPrecision {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (Q_pr : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    (Q_ε : Matrix (Fin q) (Fin q) ℝ) :
    (M * Q_pr).det / (M * postPrecision M Q_pr A Q_ε).det =
      Q_pr.det / (postPrecision M Q_pr A Q_ε).det := by
  rw [det_mul, det_mul, mul_div_mul_left _ _ hM.det_pos.ne']

/-- Exact completion of the square for the discretized linear-Gaussian prior and likelihood
quadratic forms, isolating the parameter-independent marginal quadratic residual. -/
theorem posterior_completion_of_square {M Q_pr : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (hMQ_pr : (M * Q_pr).PosDef) (μ_pr m : Fin n → ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    {Q_ε : Matrix (Fin q) (Fin q) ℝ} (hQ_ε : Q_ε.PosSemidef) (y : Fin q → ℝ) :
    weightedQuadNormSq (M * Q_pr) (m - μ_pr) + weightedQuadNormSq Q_ε (y - A *ᵥ m) -
        weightedQuadNormSq (M * postPrecision M Q_pr A Q_ε) (m - postMean M Q_pr μ_pr A Q_ε y) =
      weightedQuadNormSq Q_ε y + weightedQuadNormSq (M * Q_pr) μ_pr -
        weightedQuadNormSq (M * postPrecision M Q_pr A Q_ε) (postMean M Q_pr μ_pr A Q_ε y) := by
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hSymmPr : (M * Q_pr).IsSymm := isHermitian_iff_isSymm.mp hMQ_pr.isHermitian
  have hSymmEps : Q_ε.IsSymm := isHermitian_iff_isSymm.mp hQ_ε.isHermitian
  have hSymmPost : (M * postPrecision M Q_pr A Q_ε).IsSymm :=
    isSymm_mul_postPrecision hMu hMQ_pr A hQ_ε
  rw [weightedQuadNormSq_sub hSymmPr, weightedQuadNormSq_sub hSymmEps,
    weightedQuadNormSq_sub hSymmPost]
  have hquadA : weightedQuadNormSq Q_ε (A *ᵥ m) = m ⬝ᵥ ((Aᵀ * Q_ε * A) *ᵥ m) := by
    rw [weightedQuadNormSq_apply, dotProduct_comm (A *ᵥ m), dotProduct_mulVec, ← mulVec_transpose,
      dotProduct_comm, mulVec_mulVec, mulVec_mulVec]
  have hlinA : y ⬝ᵥ (Q_ε *ᵥ (A *ᵥ m)) = m ⬝ᵥ (Aᵀ *ᵥ (Q_ε *ᵥ y)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hSymmEps.eq, dotProduct_mulVec, ← mulVec_transpose,
      dotProduct_comm]
  have hquadPost : weightedQuadNormSq (M * postPrecision M Q_pr A Q_ε) m =
      weightedQuadNormSq (M * Q_pr) m + m ⬝ᵥ ((Aᵀ * Q_ε * A) *ᵥ m) := by
    rw [weightedQuadNormSq_apply, mul_postPrecision hMu, add_mulVec, dotProduct_add,
      ← weightedQuadNormSq_apply]
  have hlinPost : m ⬝ᵥ ((M * postPrecision M Q_pr A Q_ε) *ᵥ postMean M Q_pr μ_pr A Q_ε y) =
      m ⬝ᵥ ((M * Q_pr) *ᵥ μ_pr) + m ⬝ᵥ (Aᵀ *ᵥ (Q_ε *ᵥ y)) := by
    rw [mul_postPrecision_mulVec_postMean hM hMQ_pr μ_pr A hQ_ε y, dotProduct_add]
  rw [hquadA, hlinA, hquadPost, hlinPost]; ring

/-- Discretized negative log-posterior potential
`(1 / 2) ‖m - μ_pr‖²_{M Q_pr} + (1 / 2) ‖y - A m‖²_{Q_ε}` for MAP estimation. -/
def negLogPosteriorPotential (M Q_pr : Matrix (Fin n) (Fin n) ℝ) (μ_pr : Fin n → ℝ)
    (A : Matrix (Fin q) (Fin n) ℝ) (Q_ε : Matrix (Fin q) (Fin q) ℝ) (y : Fin q → ℝ)
    (m : Fin n → ℝ) : ℝ :=
  (1 / 2) * weightedQuadNormSq (M * Q_pr) (m - μ_pr) +
    (1 / 2) * weightedQuadNormSq Q_ε (y - A *ᵥ m)

/-- Defining formula for `negLogPosteriorPotential`. -/
theorem negLogPosteriorPotential_def (M Q_pr : Matrix (Fin n) (Fin n) ℝ) (μ_pr : Fin n → ℝ)
    (A : Matrix (Fin q) (Fin n) ℝ) (Q_ε : Matrix (Fin q) (Fin q) ℝ) (y : Fin q → ℝ)
    (m : Fin n → ℝ) :
    negLogPosteriorPotential M Q_pr μ_pr A Q_ε y m =
      (1 / 2) * weightedQuadNormSq (M * Q_pr) (m - μ_pr) +
        (1 / 2) * weightedQuadNormSq Q_ε (y - A *ᵥ m) := by rfl

/-- Excess of `negLogPosteriorPotential` above its value at `postMean` equals
`(1 / 2) ‖m - μ_post‖²_{M Q_post}`. -/
theorem negLogPosteriorPotential_sub_postMean {M Q_pr : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (hMQ_pr : (M * Q_pr).PosDef) (μ_pr : Fin n → ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    {Q_ε : Matrix (Fin q) (Fin q) ℝ} (hQ_ε : Q_ε.PosSemidef) (y : Fin q → ℝ) (m : Fin n → ℝ) :
    negLogPosteriorPotential M Q_pr μ_pr A Q_ε y m -
        negLogPosteriorPotential M Q_pr μ_pr A Q_ε y (postMean M Q_pr μ_pr A Q_ε y) =
      (1 / 2) * weightedQuadNormSq (M * postPrecision M Q_pr A Q_ε)
        (m - postMean M Q_pr μ_pr A Q_ε y) := by
  have hcs_m := posterior_completion_of_square hM hMQ_pr μ_pr m A hQ_ε y
  have hcs_mu :=
    posterior_completion_of_square hM hMQ_pr μ_pr (postMean M Q_pr μ_pr A Q_ε y) A hQ_ε y
  have hzero : weightedQuadNormSq (M * postPrecision M Q_pr A Q_ε)
      (postMean M Q_pr μ_pr A Q_ε y - postMean M Q_pr μ_pr A Q_ε y) = 0 := by simp
  rw [hzero, sub_zero] at hcs_mu
  rw [negLogPosteriorPotential_def, negLogPosteriorPotential_def]; linarith

/-- Global minimality of `postMean` for `negLogPosteriorPotential`. -/
theorem negLogPosteriorPotential_postMean_le {M Q_pr : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (hMQ_pr : (M * Q_pr).PosDef) (μ_pr : Fin n → ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    {Q_ε : Matrix (Fin q) (Fin q) ℝ} (hQ_ε : Q_ε.PosSemidef) (y : Fin q → ℝ) (m : Fin n → ℝ) :
    negLogPosteriorPotential M Q_pr μ_pr A Q_ε y (postMean M Q_pr μ_pr A Q_ε y) ≤
      negLogPosteriorPotential M Q_pr μ_pr A Q_ε y m := by
  have hdiff := negLogPosteriorPotential_sub_postMean hM hMQ_pr μ_pr A hQ_ε y m
  have hpos : 0 ≤ weightedQuadNormSq (M * postPrecision M Q_pr A Q_ε)
      (m - postMean M Q_pr μ_pr A Q_ε y) :=
    weightedQuadNormSq_nonneg
      (posDef_mul_postPrecision (isUnit_iff_ne_zero.mpr hM.det_pos.ne') hMQ_pr A hQ_ε).posSemidef _
  linarith

/-- Unique MAP minimality: `m` minimizes `negLogPosteriorPotential` iff
`m = postMean M Q_pr μ_pr A Q_ε y`. -/
theorem negLogPosteriorPotential_eq_min_iff {M Q_pr : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (hMQ_pr : (M * Q_pr).PosDef) (μ_pr : Fin n → ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    {Q_ε : Matrix (Fin q) (Fin q) ℝ} (hQ_ε : Q_ε.PosSemidef) (y : Fin q → ℝ) (m : Fin n → ℝ) :
    (∀ m' : Fin n → ℝ,
        negLogPosteriorPotential M Q_pr μ_pr A Q_ε y m ≤
          negLogPosteriorPotential M Q_pr μ_pr A Q_ε y m') ↔
      m = postMean M Q_pr μ_pr A Q_ε y := by
  have hPost : (M * postPrecision M Q_pr A Q_ε).PosDef :=
    posDef_mul_postPrecision (isUnit_iff_ne_zero.mpr hM.det_pos.ne') hMQ_pr A hQ_ε
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hle := hmin (postMean M Q_pr μ_pr A Q_ε y)
    have hge := negLogPosteriorPotential_postMean_le hM hMQ_pr μ_pr A hQ_ε y m
    have hdiff := negLogPosteriorPotential_sub_postMean hM hMQ_pr μ_pr A hQ_ε y m
    have hq0 : weightedQuadNormSq (M * postPrecision M Q_pr A Q_ε)
        (m - postMean M Q_pr μ_pr A Q_ε y) = 0 := by linarith
    exact sub_eq_zero.mp ((weightedQuadNormSq_eq_zero_iff hPost).mp hq0)
  · rintro rfl m'; exact negLogPosteriorPotential_postMean_le hM hMQ_pr μ_pr A hQ_ε y m'

private theorem multivariateGaussianPDFReal_inv_eq {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (μ x : EuclideanSpace ℝ (Fin m)) :
    TauCeti.Probability.multivariateGaussianPDFReal μ Q⁻¹ x =
      (2 * Real.pi) ^ (-(m : ℝ) / 2) * Q.det ^ ((1 : ℝ) / 2) *
        Real.exp (-(1 / 2) * weightedQuadNormSq Q (x.ofLp - μ.ofLp)) := by
  have hQdet : 0 < Q.det := hQ.det_pos
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQdet.ne'
  have hinv_inv : (Q⁻¹)⁻¹ = Q := Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv Q hQu)
  have hdet_inv : (Q⁻¹).det = (Q.det)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← det_mul, Matrix.mul_nonsing_inv Q hQu, det_one])
  have hrpow : (Q⁻¹).det ^ (-(1 : ℝ) / 2) = Q.det ^ ((1 : ℝ) / 2) := by
    rw [hdet_inv, ← Real.rpow_neg_one, ← Real.rpow_mul hQdet.le]; norm_num
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  rw [Fintype.card_fin, hrpow, hinv_inv, inner_toEuclideanLin_eq_weightedQuadNormSq]
  have hsub : (x - μ).ofLp = x.ofLp - μ.ofLp := rfl
  congr 2; rw [show (↑(x - μ) : Fin m → ℝ) = x.ofLp - μ.ofLp from hsub]; ring

private theorem integral_multivariateGaussianPDFReal {m : ℕ}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (μ : EuclideanSpace ℝ (Fin m)) :
    ∫ x : EuclideanSpace ℝ (Fin m),
      TauCeti.Probability.multivariateGaussianPDFReal μ S x ∂volume = 1 := by
  have hmeas : Measurable (TauCeti.Probability.multivariateGaussianPDFReal μ S) :=
    TauCeti.Probability.measurable_multivariateGaussianPDFReal μ S
  have hnn : ∀ x, 0 ≤ TauCeti.Probability.multivariateGaussianPDFReal μ S x :=
    TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ S
  have hlint :
      ∫⁻ x, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal μ S x) ∂volume = 1 := by
    have hd := TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ
    have huniv : (multivariateGaussian μ S) Set.univ = 1 := measure_univ
    rw [hd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      TauCeti.Probability.multivariateGaussianPDF_def] at huniv
    exact huniv
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas.aestronglyMeasurable, hlint,
    ENNReal.toReal_one]

/-- Pointwise factorization of the joint Gaussian likelihood and prior density into the marginal
observation factor and the Gaussian conditional posterior density of `m`. -/
theorem gaussian_joint_density_factorization {M Q_pr : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (hMQ_pr : (M * Q_pr).PosDef) (μ_pr m : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin q) (Fin n) ℝ) {Q_ε : Matrix (Fin q) (Fin q) ℝ} (hQ_ε : Q_ε.PosDef)
    (y : EuclideanSpace ℝ (Fin q)) :
    TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (A *ᵥ m.ofLp)) Q_ε⁻¹ y *
        TauCeti.Probability.multivariateGaussianPDFReal μ_pr (M * Q_pr)⁻¹ m =
      (2 * Real.pi) ^ (-(q : ℝ) / 2) *
        ((Q_pr.det * Q_ε.det) / (postPrecision M Q_pr A Q_ε).det) ^ ((1 : ℝ) / 2) *
        Real.exp (-(1 / 2) * (weightedQuadNormSq Q_ε y + weightedQuadNormSq (M * Q_pr) μ_pr -
          weightedQuadNormSq (M * postPrecision M Q_pr A Q_ε) (postMean M Q_pr μ_pr A Q_ε y))) *
        TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 (postMean M Q_pr μ_pr A Q_ε y))
          (M * postPrecision M Q_pr A Q_ε)⁻¹ m := by
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hPost : (M * postPrecision M Q_pr A Q_ε).PosDef :=
    posDef_mul_postPrecision hMu hMQ_pr A hQ_ε.posSemidef
  rw [multivariateGaussianPDFReal_inv_eq hQ_ε, multivariateGaussianPDFReal_inv_eq hMQ_pr,
    multivariateGaussianPDFReal_inv_eq hPost]
  have hQpr_det : 0 < Q_pr.det :=
    pos_of_mul_pos_right (by rw [← det_mul]; exact hMQ_pr.det_pos) hM.det_pos.le
  have hQpost_det : 0 < (postPrecision M Q_pr A Q_ε).det :=
    det_postPrecision_pos hM hMQ_pr A hQ_ε.posSemidef
  have hdet_eq : ((Q_pr.det * Q_ε.det) / (postPrecision M Q_pr A Q_ε).det) ^ ((1 : ℝ) / 2) *
      (M * postPrecision M Q_pr A Q_ε).det ^ ((1 : ℝ) / 2) =
      Q_ε.det ^ ((1 : ℝ) / 2) * (M * Q_pr).det ^ ((1 : ℝ) / 2) := by
    have hpos : 0 ≤ (Q_pr.det * Q_ε.det) / (postPrecision M Q_pr A Q_ε).det :=
      div_nonneg (mul_nonneg hQpr_det.le hQ_ε.det_pos.le) hQpost_det.le
    rw [← Real.mul_rpow hpos hPost.det_pos.le, ← Real.mul_rpow hQ_ε.det_pos.le hMQ_pr.det_pos.le]
    congr 1; rw [det_mul, det_mul]; field_simp [hQpost_det.ne']
  have hexp_eq : Real.exp (-(1 / 2) * weightedQuadNormSq Q_ε (y.ofLp - A *ᵥ m.ofLp)) *
      Real.exp (-(1 / 2) * weightedQuadNormSq (M * Q_pr) (m.ofLp - μ_pr.ofLp)) =
      Real.exp (-(1 / 2) * (weightedQuadNormSq Q_ε y + weightedQuadNormSq (M * Q_pr) μ_pr -
        weightedQuadNormSq (M * postPrecision M Q_pr A Q_ε) (postMean M Q_pr μ_pr A Q_ε y))) *
      Real.exp (-(1 / 2) * weightedQuadNormSq (M * postPrecision M Q_pr A Q_ε)
        (m.ofLp - postMean M Q_pr μ_pr A Q_ε y)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    have hcs := posterior_completion_of_square hM hMQ_pr μ_pr.ofLp m.ofLp A hQ_ε.posSemidef y.ofLp
    linarith
  change (2 * Real.pi) ^ (-(q : ℝ) / 2) * Q_ε.det ^ ((1 : ℝ) / 2) *
      Real.exp (-(1 / 2) * weightedQuadNormSq Q_ε (y.ofLp - A *ᵥ m.ofLp)) *
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (M * Q_pr).det ^ ((1 : ℝ) / 2) *
        Real.exp (-(1 / 2) * weightedQuadNormSq (M * Q_pr) (m.ofLp - μ_pr.ofLp))) =
    (2 * Real.pi) ^ (-(q : ℝ) / 2) *
      ((Q_pr.det * Q_ε.det) / (postPrecision M Q_pr A Q_ε).det) ^ ((1 : ℝ) / 2) *
      Real.exp (-(1 / 2) * (weightedQuadNormSq Q_ε y + weightedQuadNormSq (M * Q_pr) μ_pr -
        weightedQuadNormSq (M * postPrecision M Q_pr A Q_ε) (postMean M Q_pr μ_pr A Q_ε y))) *
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (M * postPrecision M Q_pr A Q_ε).det ^ ((1 : ℝ) / 2) *
        Real.exp (-(1 / 2) * weightedQuadNormSq (M * postPrecision M Q_pr A Q_ε)
          (m.ofLp - postMean M Q_pr μ_pr A Q_ε y)))
  calc
    _ = (2 * Real.pi) ^ (-(q : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) *
          (Q_ε.det ^ ((1 : ℝ) / 2) * (M * Q_pr).det ^ ((1 : ℝ) / 2)) *
          (Real.exp (-(1 / 2) * weightedQuadNormSq Q_ε (y.ofLp - A *ᵥ m.ofLp)) *
            Real.exp (-(1 / 2) * weightedQuadNormSq (M * Q_pr) (m.ofLp - μ_pr.ofLp))) := by ring
    _ = _ := by rw [← hdet_eq, hexp_eq]; ring

/-- Exact Lebesgue Gaussian integral marginalization identity over `m : EuclideanSpace ℝ (Fin n)`:
integrating the product of the Gaussian likelihood density, the mass-weighted Gaussian prior
density, and `π_θ` yields the closed-form unnormalized hyperparameter marginal density with `det M`
canceled. -/
theorem hyperparam_marginal_integral_eq {M Q_pr : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (hMQ_pr : (M * Q_pr).PosDef) (μ_pr : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin q) (Fin n) ℝ) {Q_ε : Matrix (Fin q) (Fin q) ℝ} (hQ_ε : Q_ε.PosDef)
    (y : EuclideanSpace ℝ (Fin q)) (π_θ : ℝ) :
    (∫ m : EuclideanSpace ℝ (Fin n),
        TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (A *ᵥ m.ofLp)) Q_ε⁻¹ y *
          TauCeti.Probability.multivariateGaussianPDFReal μ_pr (M * Q_pr)⁻¹ m * π_θ ∂volume) =
      (2 * Real.pi) ^ (-(q : ℝ) / 2) *
        ((Q_pr.det * Q_ε.det) / (postPrecision M Q_pr A Q_ε).det) ^ ((1 : ℝ) / 2) *
        Real.exp (-(1 / 2) * (weightedQuadNormSq Q_ε y + weightedQuadNormSq (M * Q_pr) μ_pr -
          weightedQuadNormSq (M * postPrecision M Q_pr A Q_ε)
            (postMean M Q_pr μ_pr A Q_ε y))) * π_θ := by
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hSpost : (M * postPrecision M Q_pr A Q_ε)⁻¹.PosDef :=
    (posDef_mul_postPrecision hMu hMQ_pr A hQ_ε.posSemidef).inv
  let μ_post_E : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (postMean M Q_pr μ_pr A Q_ε y)
  let c : ℝ := (2 * Real.pi) ^ (-(q : ℝ) / 2) *
    ((Q_pr.det * Q_ε.det) / (postPrecision M Q_pr A Q_ε).det) ^ ((1 : ℝ) / 2) *
    Real.exp (-(1 / 2) * (weightedQuadNormSq Q_ε y + weightedQuadNormSq (M * Q_pr) μ_pr -
      weightedQuadNormSq (M * postPrecision M Q_pr A Q_ε) (postMean M Q_pr μ_pr A Q_ε y)))
  have hcongr : (fun m : EuclideanSpace ℝ (Fin n) ↦
      TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (A *ᵥ m.ofLp)) Q_ε⁻¹ y *
        TauCeti.Probability.multivariateGaussianPDFReal μ_pr (M * Q_pr)⁻¹ m * π_θ) =
      fun m ↦ (c * π_θ) * TauCeti.Probability.multivariateGaussianPDFReal μ_post_E
        (M * postPrecision M Q_pr A Q_ε)⁻¹ m := by
    funext m; rw [gaussian_joint_density_factorization hM hMQ_pr μ_pr m A hQ_ε y]; ring
  rw [hcongr, integral_const_mul, integral_multivariateGaussianPDFReal hSpost μ_post_E, mul_one]

end DiscretizedGaussianPosterior

/-! ### Truncation errors and factored precision structure -/

section MarginalErrorAndFactorization

variable {n q : ℕ}

/-- Log-determinant truncation error `(1 / 2) log(det Q_post / det Q_{post,r})`. -/
def logDetError (Q_post Q_post_r : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2) * Real.log (Q_post.det / Q_post_r.det)

/-- Defining formula for `logDetError`. -/
theorem logDetError_def (Q_post Q_post_r : Matrix (Fin n) (Fin n) ℝ) :
    logDetError Q_post Q_post_r = (1 / 2) * Real.log (Q_post.det / Q_post_r.det) := by rfl

/-- Vanishing of `logDetError` when `Q_{post,r} = Q_post`. -/
@[simp, grind =]
theorem logDetError_self (Q_post : Matrix (Fin n) (Fin n) ℝ) : logDetError Q_post Q_post = 0 := by
  by_cases h : Q_post.det = 0 <;> simp [logDetError_def, h]

/-- Cancellation of `det Q_pr` in the difference between approximate and exact log-determinant
ratios. -/
theorem logDetError_eq_neg_log_ratio_add {Q_pr Q_post Q_post_r : Matrix (Fin n) (Fin n) ℝ}
    (hpr : 0 < Q_pr.det) (hpost : 0 < Q_post.det) (hpost_r : 0 < Q_post_r.det) :
    -(1 / 2) * Real.log (Q_pr.det / Q_post.det) +
        (1 / 2) * Real.log (Q_pr.det / Q_post_r.det) = logDetError Q_post Q_post_r := by
  rw [logDetError_def, Real.log_div hpr.ne' hpost.ne', Real.log_div hpr.ne' hpost_r.ne',
    Real.log_div hpost.ne' hpost_r.ne']; ring

/-- Quadratic posterior-mean truncation error
`-(1 / 2) ‖μ_post‖²_{M Q_post} + (1 / 2) ‖μ_{post,r}‖²_{M Q_{post,r}}`. -/
def meanQuadError (M Q_post : Matrix (Fin n) (Fin n) ℝ) (μ_post : Fin n → ℝ)
    (Q_post_r : Matrix (Fin n) (Fin n) ℝ) (μ_post_r : Fin n → ℝ) : ℝ :=
  -(1 / 2) * weightedQuadNormSq (M * Q_post) μ_post +
    (1 / 2) * weightedQuadNormSq (M * Q_post_r) μ_post_r

/-- Defining formula for `meanQuadError`. -/
theorem meanQuadError_def (M Q_post : Matrix (Fin n) (Fin n) ℝ) (μ_post : Fin n → ℝ)
    (Q_post_r : Matrix (Fin n) (Fin n) ℝ) (μ_post_r : Fin n → ℝ) :
    meanQuadError M Q_post μ_post Q_post_r μ_post_r =
      -(1 / 2) * weightedQuadNormSq (M * Q_post) μ_post +
        (1 / 2) * weightedQuadNormSq (M * Q_post_r) μ_post_r := by rfl

/-- Exact evaluation of `‖μ_post‖²_{M Q_post}` makes `meanQuadError` vanish. -/
@[simp, grind =]
theorem meanQuadError_self (M Q_post : Matrix (Fin n) (Fin n) ℝ) (μ_post : Fin n → ℝ) :
    meanQuadError M Q_post μ_post Q_post μ_post = 0 := by rw [meanQuadError_def]; ring

/-- Total truncation error `e = e_1 + e_2` in the negative log hyperparameter marginal density. -/
def totalMarginalError (M Q_post : Matrix (Fin n) (Fin n) ℝ) (μ_post : Fin n → ℝ)
    (Q_post_r : Matrix (Fin n) (Fin n) ℝ) (μ_post_r : Fin n → ℝ) : ℝ :=
  logDetError Q_post Q_post_r + meanQuadError M Q_post μ_post Q_post_r μ_post_r

/-- Defining formula for `totalMarginalError`. -/
theorem totalMarginalError_def (M Q_post : Matrix (Fin n) (Fin n) ℝ) (μ_post : Fin n → ℝ)
    (Q_post_r : Matrix (Fin n) (Fin n) ℝ) (μ_post_r : Fin n → ℝ) :
    totalMarginalError M Q_post μ_post Q_post_r μ_post_r =
      logDetError Q_post Q_post_r + meanQuadError M Q_post μ_post Q_post_r μ_post_r := by rfl

/-- Vanishing of `totalMarginalError` when both posterior precision and mean are exact. -/
@[simp, grind =]
theorem totalMarginalError_self (M Q_post : Matrix (Fin n) (Fin n) ℝ) (μ_post : Fin n → ℝ) :
    totalMarginalError M Q_post μ_post Q_post μ_post = 0 := by simp [totalMarginalError_def]

/-- When the mean quadratic term uses `Q_post` and `μ_post` exactly (as via conjugate gradients),
`meanQuadError` vanishes and `logDetError + meanQuadError` reduces to `logDetError`. -/
theorem logDetError_add_meanQuadError_self (M Q_post : Matrix (Fin n) (Fin n) ℝ)
    (μ_post : Fin n → ℝ) (Q_post_r : Matrix (Fin n) (Fin n) ℝ) :
    logDetError Q_post Q_post_r + meanQuadError M Q_post μ_post Q_post μ_post =
      logDetError Q_post Q_post_r := by simp

private theorem transpose_inv_mul_mass_eq {M Q : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (hMQ : (M * Q).IsSymm) (hQ : IsUnit Q.det) : (Q⁻¹)ᵀ * M = M * Q⁻¹ := by
  have hQTM : Qᵀ * M = M * Q := by rw [← hMQ.eq, transpose_mul, hM.eq]
  calc
    (Q⁻¹)ᵀ * M = (Q⁻¹)ᵀ * (M * Q) * Q⁻¹ := by
      rw [Matrix.mul_assoc (Q⁻¹)ᵀ (M * Q) Q⁻¹, Matrix.mul_assoc M Q Q⁻¹,
        Matrix.mul_nonsing_inv Q hQ, Matrix.mul_one]
    _ = ((Q * Q⁻¹)ᵀ * M) * Q⁻¹ := by
      rw [← hQTM, ← Matrix.mul_assoc (Q⁻¹)ᵀ Qᵀ M, ← transpose_mul]
    _ = M * Q⁻¹ := by rw [Matrix.mul_nonsing_inv Q hQ, transpose_one, Matrix.one_mul]

private theorem weightedQuadNormSq_inv_mulVec {M Q : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (hMQ : (M * Q).IsSymm) (hQ : IsUnit Q.det) (g : Fin n → ℝ) :
    weightedQuadNormSq (M * Q) (Q⁻¹ *ᵥ g) = weightedQuadNormSq (M * Q⁻¹) g := by
  have h1 : (M * Q) *ᵥ (Q⁻¹ *ᵥ g) = M *ᵥ g := by
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hQ, Matrix.mul_one]
  rw [weightedQuadNormSq_apply, weightedQuadNormSq_apply, h1, dotProduct_comm, dotProduct_mulVec,
    ← mulVec_transpose, mulVec_mulVec, transpose_inv_mul_mass_eq hM hMQ hQ, dotProduct_comm]

/-- Covariance-difference representation: when `μ_post = Q_post⁻¹ g` and
`μ_{post,r} = Q_{post,r}⁻¹ g`, `meanQuadError` equals `(1 / 2) ‖g‖²_{M (Q_{post,r}⁻¹ - Q_post⁻¹)}`.
-/
theorem meanQuadError_eq_weightedQuadNormSq_inv_diff {M Q_post Q_post_r : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) {μ_post μ_post_r g : Fin n → ℝ} (hμ : μ_post = Q_post⁻¹ *ᵥ g)
    (hμ_r : μ_post_r = Q_post_r⁻¹ *ᵥ g) (hSymm : (M * Q_post).IsSymm)
    (hSymm_r : (M * Q_post_r).IsSymm) (hDet : IsUnit Q_post.det) (hDet_r : IsUnit Q_post_r.det) :
    meanQuadError M Q_post μ_post Q_post_r μ_post_r =
      (1 / 2) * weightedQuadNormSq (M * (Q_post_r⁻¹ - Q_post⁻¹)) g := by
  rw [meanQuadError_def, hμ, hμ_r, weightedQuadNormSq_inv_mulVec hM hSymm hDet,
    weightedQuadNormSq_inv_mulVec hM hSymm_r hDet_r, weightedQuadNormSq_apply,
    weightedQuadNormSq_apply, weightedQuadNormSq_apply, Matrix.mul_sub, sub_mulVec, dotProduct_sub]
  ring

/-- Covariance-difference representation of `meanQuadError` for
`g = infoVector M Q_pr μ_pr A Q_ε y`. -/
theorem meanQuadError_postMean_eq {M Q_pr Q_post_r : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (hMQ_pr : (M * Q_pr).PosDef) (μ_pr : Fin n → ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    {Q_ε : Matrix (Fin q) (Fin q) ℝ} (hQ_ε : Q_ε.PosSemidef) (y : Fin q → ℝ)
    (hSymm_r : (M * Q_post_r).IsSymm) (hDet_r : IsUnit Q_post_r.det) :
    meanQuadError M (postPrecision M Q_pr A Q_ε) (postMean M Q_pr μ_pr A Q_ε y)
        Q_post_r (Q_post_r⁻¹ *ᵥ infoVector M Q_pr μ_pr A Q_ε y) =
      (1 / 2) * weightedQuadNormSq
        (M * (Q_post_r⁻¹ - (postPrecision M Q_pr A Q_ε)⁻¹))
        (infoVector M Q_pr μ_pr A Q_ε y) :=
  meanQuadError_eq_weightedQuadNormSq_inv_diff (isHermitian_iff_isSymm.mp hM.isHermitian) rfl rfl
    (isSymm_mul_postPrecision (isUnit_iff_ne_zero.mpr hM.det_pos.ne') hMQ_pr A hQ_ε) hSymm_r
    (isUnit_det_postPrecision hM hMQ_pr A hQ_ε) hDet_r

/-- Factored prior precision matrix `Q_pr = δ² R^♯ R = δ² M⁻¹ Rᵀ R`. -/
def factoredPriorPrecision (M : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := (δ ^ 2) • (sharpAdjoint M R * R)

/-- Defining formula for `factoredPriorPrecision`. -/
theorem factoredPriorPrecision_def (M : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    factoredPriorPrecision M δ R = (δ ^ 2) • (sharpAdjoint M R * R) := by rfl

/-- Left-multiplying `factoredPriorPrecision M δ R` by invertible `M` yields `δ² (Rᵀ R)`. -/
theorem mul_factoredPriorPrecision {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det) (δ : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) : M * factoredPriorPrecision M δ R = (δ ^ 2) • (Rᵀ * R) := by
  rw [factoredPriorPrecision_def, Matrix.mul_smul, ← Matrix.mul_assoc, mul_sharpAdjoint hM]

/-- Positive semidefiniteness of `M * factoredPriorPrecision M δ R` for invertible `M`. -/
theorem posSemidef_mul_factoredPriorPrecision {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (δ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) : (M * factoredPriorPrecision M δ R).PosSemidef := by
  rw [mul_factoredPriorPrecision hM, ← conjTranspose_eq_transpose_of_trivial R]
  exact (posSemidef_conjTranspose_mul_self R).smul (sq_nonneg δ)

/-- Symmetry of `M * factoredPriorPrecision M δ R` for invertible `M`. -/
theorem isSymm_mul_factoredPriorPrecision {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (δ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) : (M * factoredPriorPrecision M δ R).IsSymm :=
  isHermitian_iff_isSymm.mp (posSemidef_mul_factoredPriorPrecision hM δ R).isHermitian

/-- Self-adjointness of `factoredPriorPrecision M δ R` in the `M`-inner product. -/
theorem massInner_factoredPriorPrecision_comm {M : Matrix (Fin n) (Fin n) ℝ} (hMsymm : M.IsSymm)
    (hM : IsUnit M.det) (δ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    massInner M x (factoredPriorPrecision M δ R *ᵥ y) =
      massInner M (factoredPriorPrecision M δ R *ᵥ x) y := by
  have hB : ((δ ^ 2) • (Rᵀ * R)).IsSymm := by
    rw [← mul_factoredPriorPrecision hM]; exact isSymm_mul_factoredPriorPrecision hM δ R
  have hQ : factoredPriorPrecision M δ R = M⁻¹ * ((δ ^ 2) • (Rᵀ * R)) := by
    rw [factoredPriorPrecision_def, sharpAdjoint_def, Matrix.mul_assoc, Matrix.mul_smul]
  rw [hQ]; exact massInner_inv_mul_comm hMsymm hM hB x y

/-- Positive definiteness of `M * factoredPriorPrecision M δ R` when `M` and `R` are invertible and
`δ ≠ 0`. -/
theorem posDef_mul_factoredPriorPrecision {M R : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    {δ : ℝ} (hδ : δ ≠ 0) (hR : IsUnit R.det) : (M * factoredPriorPrecision M δ R).PosDef := by
  rw [mul_factoredPriorPrecision hM, ← conjTranspose_eq_transpose_of_trivial R]
  have hinj : Function.Injective R.mulVec :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det R).mpr hR)
  exact (PosDef.conjTranspose_mul_self R hinj).smul (sq_pos_of_ne_zero hδ)

/-- Explicit inverse `(factoredPriorPrecision M δ R)⁻¹ = (δ²)⁻¹ R⁻¹ (R^♯)⁻¹`. -/
theorem inv_factoredPriorPrecision {M R : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    {δ : ℝ} (hδ : δ ≠ 0) (hR : IsUnit R.det) :
    (factoredPriorPrecision M δ R)⁻¹ = (δ ^ 2)⁻¹ • (R⁻¹ * (sharpAdjoint M R)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  have hδ2 : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ
  have hRs : IsUnit (sharpAdjoint M R).det := by
    rw [sharpAdjoint_def, det_mul, det_transpose]
    exact (Matrix.isUnit_nonsing_inv_det M hM).mul hR
  rw [factoredPriorPrecision_def, smul_mul_smul_comm, mul_inv_cancel₀ hδ2, one_smul]
  calc
    (sharpAdjoint M R * R) * (R⁻¹ * (sharpAdjoint M R)⁻¹)
        = sharpAdjoint M R * (R * R⁻¹) * (sharpAdjoint M R)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [Matrix.mul_nonsing_inv R hR, Matrix.mul_one,
            Matrix.mul_nonsing_inv (sharpAdjoint M R) hRs]

/-- Prior-covariance-weighted norm identity `‖g‖²_{M Q_pr⁻¹} = δ⁻² ‖(R^♯)⁻¹ g‖²_2`. -/
theorem weightedQuadNormSq_mul_inv_factoredPriorPrecision {M R : Matrix (Fin n) (Fin n) ℝ}
    (hMsymm : M.IsSymm) (hM : IsUnit M.det) {δ : ℝ} (hδ : δ ≠ 0) (hR : IsUnit R.det)
    (g : Fin n → ℝ) :
    weightedQuadNormSq (M * (factoredPriorPrecision M δ R)⁻¹) g =
      (δ ^ 2)⁻¹ * (((sharpAdjoint M R)⁻¹ *ᵥ g) ⬝ᵥ ((sharpAdjoint M R)⁻¹ *ᵥ g)) := by
  rw [inv_factoredPriorPrecision hM hδ hR, Matrix.mul_smul, weightedQuadNormSq_apply, smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  congr 1
  have hMR : M * R⁻¹ = ((sharpAdjoint M R)⁻¹)ᵀ := by
    rw [inv_sharpAdjoint hM hR, transpose_mul, transpose_transpose, hMsymm.eq]
  rw [← Matrix.mul_assoc, hMR, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Multiplicatively scaled observation-noise precision `Q_ε = (1 / σ²) P`. -/
def scaledNoisePrecision (σ : ℝ) (P : Matrix (Fin q) (Fin q) ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  (1 / σ ^ 2) • P

/-- Defining formula for `scaledNoisePrecision`. -/
theorem scaledNoisePrecision_def (σ : ℝ) (P : Matrix (Fin q) (Fin q) ℝ) :
    scaledNoisePrecision σ P = (1 / σ ^ 2) • P := by rfl

/-- Positive semidefiniteness of `scaledNoisePrecision σ P` when `P` is positive semidefinite. -/
theorem posSemidef_scaledNoisePrecision (σ : ℝ) {P : Matrix (Fin q) (Fin q) ℝ}
    (hP : P.PosSemidef) : (scaledNoisePrecision σ P).PosSemidef := by
  rw [scaledNoisePrecision_def]; exact hP.smul (by positivity)

/-- Positive definiteness of `scaledNoisePrecision σ P` when `σ ≠ 0` and `P` is positive definite.
-/
theorem posDef_scaledNoisePrecision {σ : ℝ} (hσ : σ ≠ 0) {P : Matrix (Fin q) (Fin q) ℝ}
    (hP : P.PosDef) : (scaledNoisePrecision σ P).PosDef := by
  rw [scaledNoisePrecision_def]; exact hP.smul (div_pos zero_lt_one (sq_pos_of_ne_zero hσ))

/-- Scaling identity `precisionUpdate M A (scaledNoisePrecision σ P) = (1 / σ²) (A^♯ P A)`. -/
@[simp, grind =]
theorem precisionUpdate_scaledNoisePrecision (M : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin q) (Fin n) ℝ) (σ : ℝ) (P : Matrix (Fin q) (Fin q) ℝ) :
    precisionUpdate M A (scaledNoisePrecision σ P) =
      (1 / σ ^ 2) • (sharpAdjoint M A * P * A) := by
  rw [precisionUpdate_def, scaledNoisePrecision_def, Matrix.mul_smul, Matrix.smul_mul]

/-- Factored posterior precision decomposition `Q_post = δ² R^♯ R + (1 / σ²) A^♯ P A`. -/
theorem postPrecision_factored_eq (M : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin q) (Fin n) ℝ) (σ : ℝ)
    (P : Matrix (Fin q) (Fin q) ℝ) :
    postPrecision M (factoredPriorPrecision M δ R) A (scaledNoisePrecision σ P) =
      (δ ^ 2) • (sharpAdjoint M R * R) + (1 / σ ^ 2) • (sharpAdjoint M A * P * A) := by
  rw [postPrecision_def, factoredPriorPrecision_def, precisionUpdate_scaledNoisePrecision]

/-- Prior-preconditioned factorization
`Q_post = δ² R^♯ (I + (1 / (σ² δ²)) (R^♯)⁻¹ A^♯ P A R⁻¹) R`. -/
theorem postPrecision_factored_preconditioned_eq {M R : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) {δ : ℝ} (hδ : δ ≠ 0) (hR : IsUnit R.det)
    (A : Matrix (Fin q) (Fin n) ℝ) (σ : ℝ) (P : Matrix (Fin q) (Fin q) ℝ) :
    postPrecision M (factoredPriorPrecision M δ R) A (scaledNoisePrecision σ P) =
      (δ ^ 2) • (sharpAdjoint M R *
        (1 + (1 / (σ ^ 2 * δ ^ 2)) •
          ((sharpAdjoint M R)⁻¹ * sharpAdjoint M A * P * A * R⁻¹)) * R) := by
  have hδ2 : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ
  have hRs : IsUnit (sharpAdjoint M R).det := by
    rw [sharpAdjoint_def, det_mul, det_transpose]
    exact (Matrix.isUnit_nonsing_inv_det M hM).mul hR
  rw [postPrecision_factored_eq, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_add, smul_smul]
  congr 1
  have hscalar : δ ^ 2 * (1 / (σ ^ 2 * δ ^ 2)) = 1 / σ ^ 2 := by field_simp [hδ2]
  rw [hscalar]; congr 1
  calc
    sharpAdjoint M A * P * A
        = (sharpAdjoint M R * (sharpAdjoint M R)⁻¹) * (sharpAdjoint M A * P * A) * (R⁻¹ * R) := by
          rw [Matrix.mul_nonsing_inv (sharpAdjoint M R) hRs, Matrix.nonsing_inv_mul R hR,
            Matrix.one_mul, Matrix.mul_one]
    _ = sharpAdjoint M R * ((sharpAdjoint M R)⁻¹ * sharpAdjoint M A * P * A * R⁻¹) * R := by
          simp only [Matrix.mul_assoc]

end MarginalErrorAndFactorization

end Papers.arxiv_2607_03355
