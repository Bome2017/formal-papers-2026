module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Hu, Juan Zhang, "Data-driven
   accelerated multigrid method for Riesz space fractional diffusion equations",
   arXiv:2610.27017v1, https://arxiv.org/abs/2610.27017. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (CC BY 4.0 §5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2610_27017.GaussianProcessPrior

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Gaussian Process Regression Conditioning and Relaxation Parameter Selection

Formalizes, under standard Lean axioms, the measure-theoretic Bayesian conditioning of the
Gaussian process regression (GPR) model and the experimental relaxation-parameter selection
pipeline for two-grid and multigrid solvers of two-dimensional Riesz space fractional diffusion
equations (`Fde_arxiv.tex`, `arXiv:2610.27017v1`, Sections 4 and 5).

1. **Measure-theoretic Bayesian conditioning on a joint Gaussian probability space**:
   explicit construction of `(Ω_gpr d m, P_gpr d m)` as a product of standard normal distributions
   and continuous linear maps `gprJointMap`, `gprObservedVec`, and `gprLatentVec` realizing the
   marginal and joint `HasGaussianLaw` distributions, zero means, and block covariances, together
   with exact `MeasureTheory.condExp` identities for both the conditional expectation
   (`gpr_condExp_eq_posteriorMean`) and conditional variance (`gpr_condVar_eq_posteriorCov`).
2. **Experimental setup verification and clamped GPR relaxation selector**:
   verification of the paper's noise level `paperNoiseStd`, 10-point training mesh-size grid
   `paperTrainingGrid`, 1000-point relaxation search grid `paperOmegaGrid`, strict positive
   definiteness of the training covariance matrices `posDef_paperTrainingCov`, and the admissible
   GPR parameter selector `gprClampedOmega` mapping test problem sizes into
   $[1/1000, 1] \subset (0, 1]$ while agreeing identically with `gprPosteriorMeanScalar` whenever
   the raw posterior mean lies in $[1/1000, 1]$.

## Main declarations

* `Papers.arxiv_2610_27017.Ω_gpr`, `Papers.arxiv_2610_27017.P_gpr`,
  `Papers.arxiv_2610_27017.gprJointMap`, `Papers.arxiv_2610_27017.gprObservedVec`,
  `Papers.arxiv_2610_27017.gprLatentVec`, `Papers.arxiv_2610_27017.map_gprJointMap`
* `Papers.arxiv_2610_27017.hasGaussianLaw_gprObservedVec`,
  `Papers.arxiv_2610_27017.hasGaussianLaw_gprLatentVec`,
  `Papers.arxiv_2610_27017.hasGaussianLaw_gprJoint`,
  `Papers.arxiv_2610_27017.covariance_gprJoint_eq`,
  `Papers.arxiv_2610_27017.covariance_gprObservedVec_eq`,
  `Papers.arxiv_2610_27017.covariance_gprLatentVec_eq`
* `Papers.arxiv_2610_27017.gpr_condExp_eq_posteriorMean`,
  `Papers.arxiv_2610_27017.gpr_condVar_eq_posteriorCov`
* `Papers.arxiv_2610_27017.paperNoiseStd`, `Papers.arxiv_2610_27017.paperTrainingGrid`,
  `Papers.arxiv_2610_27017.paperOmegaGrid`, `Papers.arxiv_2610_27017.posDef_paperTrainingCov`,
  `Papers.arxiv_2610_27017.gprClampedOmega`,
  `Papers.arxiv_2610_27017.gprClampedOmega_mem_Icc`,
  `Papers.arxiv_2610_27017.gprClampedOmega_mem_Ioc`,
  `Papers.arxiv_2610_27017.gprClampedOmega_eq_posteriorMeanScalar`

## Source correspondence

`Fde_arxiv.tex` (`arXiv:2610.27017v1`, Section 4 `\label{GPR}` and
Section 5 `\label{Sec5}`):
* Marginal and joint Gaussian prior distributions (equations (4.2)–(4.3)): `Ω_gpr`, `P_gpr`,
  `gprJointMap`, `gprObservedVec`, `gprLatentVec`, `map_gprJointMap`,
  `hasGaussianLaw_gprObservedVec`, `hasGaussianLaw_gprLatentVec`, `hasGaussianLaw_gprJoint`,
  `integral_gprObservedVec_eq_zero`, `integral_gprLatentVec_eq_zero`, `integral_gprJoint_eq_zero`,
  `covariance_gprJoint_eq`, `covariance_gprObservedVec_eq`, `covariance_gprLatentVec_eq`.
* Conditional expectation and conditional variance of $\mathcal{F}(N)$ given $\boldsymbol{\omega}$
  (equations (4.4)–(4.5)): `gpr_condExp_eq_posteriorMean`, `gpr_condVar_eq_posteriorCov`.
* Numerical experiment GPR grid, noise level, and relaxation-parameter selection on $[0.001, 1]$
  (Section 4 noise specification and Section 5 training/prediction strategy): `paperNoiseStd`,
  `paperNoiseStd_mem_Icc`, `paperTrainingGrid`, `paperTrainingGrid_injective`, `paperOmegaGrid`,
  `paperOmegaGrid_subset_Icc`, `posDef_paperTrainingCov`, `gprClampedOmega`,
  `gprClampedOmega_mem_Icc`, `gprClampedOmega_mem_Ioc`, `gprClampedOmega_eq_posteriorMeanScalar`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2610_27017

/-! ### 1. Measure-Theoretic Bayesian Conditioning on a Joint Gaussian Probability Space -/

/-- Canonical sample space $\Omega_{\mathrm{gpr}} = \mathbb{R}^{d + m}$ carrying $d + m$
independent standard normal coordinates. -/
abbrev Ω_gpr (d m : ℕ) : Type := Fin (d + m) → ℝ

/-- Standard normal product probability measure
$P_{\mathrm{gpr}} = \bigotimes_{k=0}^{d+m-1} \mathcal{N}(0, 1)$ on `Ω_gpr d m`. -/
noncomputable def P_gpr (d m : ℕ) : Measure (Ω_gpr d m) :=
  Measure.pi (fun _ : Fin (d + m) ↦ ProbabilityTheory.gaussianReal 0 1)

/-- Definitional formula for `P_gpr`. -/
theorem P_gpr_def (d m : ℕ) :
    P_gpr d m = Measure.pi (fun _ : Fin (d + m) ↦ ProbabilityTheory.gaussianReal 0 1) := by rfl

/-- Evaluation formula for `P_gpr` on measurable sets. -/
@[simp, grind =]
theorem P_gpr_apply (d m : ℕ) (s : Set (Ω_gpr d m)) :
    P_gpr d m s =
      Measure.pi (fun _ : Fin (d + m) ↦ ProbabilityTheory.gaussianReal 0 1) s := by rfl

/-- Probability-measure instance for `P_gpr d m`. -/
instance instIsProbabilityMeasureP_gpr (d m : ℕ) : IsProbabilityMeasure (P_gpr d m) := by
  rw [P_gpr_def]
  infer_instance

/-- Continuous linear map on `(Ω_gpr d m, P_gpr d m)` whose pushforward law is the centered
multivariate Gaussian distribution with covariance `gprJointCov δF δL δ N N_star`. -/
noncomputable def gprJointMap (d m : ℕ) (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    Ω_gpr d m →L[ℝ] EuclideanSpace ℝ (Fin d ⊕ Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (gprJointCov δF δL δ N N_star))
          (WithLp.toLp 2 (fun s ↦ z (finSumFinEquiv s)))
      map_add' := fun x y ↦ by
        have h1 : (WithLp.toLp 2 fun s ↦ (x + y) (finSumFinEquiv s)) =
            (WithLp.toLp 2 fun s ↦ x (finSumFinEquiv s)) +
            (WithLp.toLp 2 fun s ↦ y (finSumFinEquiv s)) := rfl
        rw [h1, map_add]
      map_smul' := fun c x ↦ by
        have h1 : (WithLp.toLp 2 fun s ↦ (c • x) (finSumFinEquiv s)) =
            c • (WithLp.toLp 2 fun s ↦ x (finSumFinEquiv s)) := rfl
        rw [h1, map_smul, RingHom.id_apply] }

/-- Definitional formula for `gprJointMap`. -/
theorem gprJointMap_def (d m : ℕ) (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    gprJointMap d m δF δL δ N N_star =
      LinearMap.toContinuousLinearMap
        { toFun := fun z ↦
            Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (gprJointCov δF δL δ N N_star))
              (WithLp.toLp 2 (fun s ↦ z (finSumFinEquiv s)))
          map_add' := fun x y ↦ by
            have h1 : (WithLp.toLp 2 fun s ↦ (x + y) (finSumFinEquiv s)) =
                (WithLp.toLp 2 fun s ↦ x (finSumFinEquiv s)) +
                (WithLp.toLp 2 fun s ↦ y (finSumFinEquiv s)) := rfl
            rw [h1, map_add]
          map_smul' := fun c x ↦ by
            have h1 : (WithLp.toLp 2 fun s ↦ (c • x) (finSumFinEquiv s)) =
                c • (WithLp.toLp 2 fun s ↦ x (finSumFinEquiv s)) := rfl
            rw [h1, map_smul, RingHom.id_apply] } := by rfl

/-- Pointwise evaluation formula for `gprJointMap`. -/
@[simp, grind =]
theorem gprJointMap_apply (d m : ℕ) (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (ω : Ω_gpr d m) :
    gprJointMap d m δF δL δ N N_star ω =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (gprJointCov δF δL δ N N_star))
        (WithLp.toLp 2 (fun s ↦ ω (finSumFinEquiv s))) := by rfl

/-- Measurable continuous linear map producing the noisy observed vector
$W : \Omega_{\mathrm{gpr}} \to \mathbb{R}^d$ with distribution
$\mathcal{N}(\boldsymbol{0}, K(\boldsymbol{N}, \boldsymbol{N}) + \delta^2 I_d)$. -/
noncomputable def gprObservedVec {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    Ω_gpr d m →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ω i ↦ gprJointMap d m δF δL δ N N_star ω (.inl i)
      map_add' := fun x y ↦ by rw [map_add]; rfl
      map_smul' := fun c x ↦ by rw [map_smul]; rfl }

/-- Definitional formula for `gprObservedVec`. -/
theorem gprObservedVec_def {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    gprObservedVec δF δL δ N N_star =
      LinearMap.toContinuousLinearMap
        { toFun := fun ω i ↦ gprJointMap d m δF δL δ N N_star ω (.inl i)
          map_add' := fun x y ↦ by rw [map_add]; rfl
          map_smul' := fun c x ↦ by rw [map_smul]; rfl } := by rfl

/-- Coordinatewise evaluation formula for `gprObservedVec`. -/
@[simp, grind =]
theorem gprObservedVec_apply {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (ω : Ω_gpr d m) (i : Fin d) :
    gprObservedVec δF δL δ N N_star ω i =
      gprJointMap d m δF δL δ N N_star ω (.inl i) := by rfl

/-- Measurable continuous linear map producing the latent test vector
$F_* : \Omega_{\mathrm{gpr}} \to \mathbb{R}^m$ jointly Gaussian with `gprObservedVec`. -/
noncomputable def gprLatentVec {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    Ω_gpr d m →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ω j ↦ gprJointMap d m δF δL δ N N_star ω (.inr j)
      map_add' := fun x y ↦ by rw [map_add]; rfl
      map_smul' := fun c x ↦ by rw [map_smul]; rfl }

/-- Definitional formula for `gprLatentVec`. -/
theorem gprLatentVec_def {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    gprLatentVec δF δL δ N N_star =
      LinearMap.toContinuousLinearMap
        { toFun := fun ω j ↦ gprJointMap d m δF δL δ N N_star ω (.inr j)
          map_add' := fun x y ↦ by rw [map_add]; rfl
          map_smul' := fun c x ↦ by rw [map_smul]; rfl } := by rfl

/-- Coordinatewise evaluation formula for `gprLatentVec`. -/
@[simp, grind =]
theorem gprLatentVec_apply {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (ω : Ω_gpr d m) (j : Fin m) :
    gprLatentVec δF δL δ N N_star ω j =
      gprJointMap d m δF δL δ N N_star ω (.inr j) := by rfl

/-- Pushforward law of `gprJointMap` under `P_gpr d m`: it equals
`ProbabilityTheory.multivariateGaussian 0 (gprJointCov δF δL δ N N_star)`. -/
theorem map_gprJointMap (d m : ℕ) (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    (P_gpr d m).map (gprJointMap d m δF δL δ N N_star) =
      ProbabilityTheory.multivariateGaussian 0 (gprJointCov δF δL δ N N_star) := by
  let e : Ω_gpr d m ≃ᵐ (Fin d ⊕ Fin m → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin d ⊕ Fin m ↦ ℝ) finSumFinEquiv.symm
  have he_eq : ∀ ω : Ω_gpr d m, e ω = fun s ↦ ω (finSumFinEquiv s) := by
    intro ω
    funext s
    rw [MeasurableEquiv.coe_piCongrLeft]
    simpa using Equiv.piCongrLeft_apply (fun _ : Fin d ⊕ Fin m ↦ ℝ) finSumFinEquiv.symm ω s
  have hcomp :
      ⇑(gprJointMap d m δF δL δ N N_star) =
        (⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (gprJointCov δF δL δ N N_star)))) ∘
          (WithLp.toLp 2) ∘ e := by
    ext ω s
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (gprJointCov δF δL δ N N_star))
        (WithLp.toLp 2 (fun s ↦ ω (finSumFinEquiv s)))) s =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (gprJointCov δF δL δ N N_star))
        (WithLp.toLp 2 (e ω))) s
    rw [he_eq ω]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) e.measurable]
  rw [P_gpr_def, (MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Fin d ⊕ Fin m ↦ ProbabilityTheory.gaussianReal 0 1) finSumFinEquiv.symm).map_eq]
  rw [ProbabilityTheory.map_pi_eq_stdGaussian, ProbabilityTheory.multivariateGaussian]
  simp

private lemma hasGaussianLaw_gprJointMap (d m : ℕ) (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    ProbabilityTheory.HasGaussianLaw (gprJointMap d m δF δL δ N N_star) (P_gpr d m) where
  aemeasurable := (gprJointMap d m δF δL δ N N_star).continuous.aemeasurable
  isGaussian_map := map_gprJointMap d m δF δL δ N N_star ▸ inferInstance

private noncomputable def euclInlCLM (d m : ℕ) :
    EuclideanSpace ℝ (Fin d ⊕ Fin m) →L[ℝ] (Fin d → ℝ) :=
  ({ toFun := fun x i ↦ x (.inl i)
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
    EuclideanSpace ℝ (Fin d ⊕ Fin m) →ₗ[ℝ] (Fin d → ℝ)).toContinuousLinearMap

private noncomputable def euclInrCLM (d m : ℕ) :
    EuclideanSpace ℝ (Fin d ⊕ Fin m) →L[ℝ] (Fin m → ℝ) :=
  ({ toFun := fun x j ↦ x (.inr j)
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
    EuclideanSpace ℝ (Fin d ⊕ Fin m) →ₗ[ℝ] (Fin m → ℝ)).toContinuousLinearMap

private noncomputable def euclCoordCLM {ι : Type*} [Fintype ι] (s : ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  ({ toFun := fun x ↦ x s
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
    EuclideanSpace ℝ ι →ₗ[ℝ] ℝ).toContinuousLinearMap

/-- Marginal Gaussian law of the observed vector `gprObservedVec` on `(Ω_gpr d m, P_gpr d m)`. -/
theorem hasGaussianLaw_gprObservedVec {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    ProbabilityTheory.HasGaussianLaw (gprObservedVec δF δL δ N N_star) (P_gpr d m) := by
  have hcomp :
      ⇑(gprObservedVec δF δL δ N N_star) =
        euclInlCLM d m ∘ gprJointMap d m δF δL δ N N_star := rfl
  rw [hcomp]
  exact (hasGaussianLaw_gprJointMap d m δF δL δ N N_star).map _

/-- Marginal Gaussian law of the latent test vector `gprLatentVec` on `(Ω_gpr d m, P_gpr d m)`. -/
theorem hasGaussianLaw_gprLatentVec {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    ProbabilityTheory.HasGaussianLaw (gprLatentVec δF δL δ N N_star) (P_gpr d m) := by
  have hcomp :
      ⇑(gprLatentVec δF δL δ N N_star) =
        euclInrCLM d m ∘ gprJointMap d m δF δL δ N N_star := rfl
  rw [hcomp]
  exact (hasGaussianLaw_gprJointMap d m δF δL δ N N_star).map _

/-- Joint Gaussianity of `(gprObservedVec, gprLatentVec)` on `(Ω_gpr d m, P_gpr d m)`. -/
theorem hasGaussianLaw_gprJoint {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    ProbabilityTheory.HasGaussianLaw
      (fun ω ↦ (gprObservedVec δF δL δ N N_star ω, gprLatentVec δF δL δ N N_star ω))
      (P_gpr d m) := by
  have hcomp :
      (fun ω ↦ (gprObservedVec δF δL δ N N_star ω, gprLatentVec δF δL δ N N_star ω)) =
        ((euclInlCLM d m).prod (euclInrCLM d m)) ∘ gprJointMap d m δF δL δ N N_star := rfl
  rw [hcomp]
  exact (hasGaussianLaw_gprJointMap d m δF δL δ N N_star).map _

private lemma integral_clm_gprJointMap_eq_zero {d m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ)
    (L : EuclideanSpace ℝ (Fin d ⊕ Fin m) →L[ℝ] E) :
    ∫ ω, L (gprJointMap d m δF δL δ N N_star ω) ∂(P_gpr d m) = 0 := by
  have hint :
      ∫ y, L y ∂(P_gpr d m).map (gprJointMap d m δF δL δ N N_star) =
        ∫ ω, L (gprJointMap d m δF δL δ N N_star ω) ∂(P_gpr d m) :=
    integral_map (gprJointMap d m δF δL δ N N_star).continuous.aemeasurable
      L.continuous.aestronglyMeasurable
  have hcomm :
      ∫ y, L y ∂ProbabilityTheory.multivariateGaussian 0 (gprJointCov δF δL δ N N_star) =
        L (∫ y, y ∂ProbabilityTheory.multivariateGaussian 0 (gprJointCov δF δL δ N N_star)) :=
    ContinuousLinearMap.integral_comp_id_comm ProbabilityTheory.IsGaussian.integrable_id L
  rw [← hint, map_gprJointMap, hcomm, integral_id_multivariateGaussian, map_zero]

/-- Zero mean of the observed vector `gprObservedVec` under `P_gpr d m`. -/
theorem integral_gprObservedVec_eq_zero {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    ∫ ω, gprObservedVec δF δL δ N N_star ω ∂(P_gpr d m) = 0 :=
  integral_clm_gprJointMap_eq_zero δF δL δ N N_star (euclInlCLM d m)

/-- Coordinatewise zero mean of `gprObservedVec` under `P_gpr d m`. -/
theorem integral_gprObservedVec_coord_eq_zero {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (i : Fin d) :
    ∫ ω, gprObservedVec δF δL δ N N_star ω i ∂(P_gpr d m) = 0 :=
  integral_clm_gprJointMap_eq_zero δF δL δ N N_star (euclCoordCLM (.inl i))

/-- Zero mean of the latent vector `gprLatentVec` under `P_gpr d m`. -/
theorem integral_gprLatentVec_eq_zero {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    ∫ ω, gprLatentVec δF δL δ N N_star ω ∂(P_gpr d m) = 0 :=
  integral_clm_gprJointMap_eq_zero δF δL δ N N_star (euclInrCLM d m)

/-- Coordinatewise zero mean of `gprLatentVec` under `P_gpr d m`. -/
theorem integral_gprLatentVec_coord_eq_zero {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (j : Fin m) :
    ∫ ω, gprLatentVec δF δL δ N N_star ω j ∂(P_gpr d m) = 0 :=
  integral_clm_gprJointMap_eq_zero δF δL δ N N_star (euclCoordCLM (.inr j))

/-- Zero joint mean of `(gprObservedVec, gprLatentVec)` under `P_gpr d m`. -/
theorem integral_gprJoint_eq_zero {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) :
    ∫ ω, (gprObservedVec δF δL δ N N_star ω, gprLatentVec δF δL δ N N_star ω) ∂(P_gpr d m) =
      0 :=
  integral_clm_gprJointMap_eq_zero δF δL δ N N_star ((euclInlCLM d m).prod (euclInrCLM d m))

/-- Joint covariance identity: for all $s, t \in \mathrm{Fin}\,d \oplus \mathrm{Fin}\,m$, the
covariance between the $s$-th and $t$-th coordinates of `(gprObservedVec, gprLatentVec)` equals
`gprJointCov δF δL δ N N_star s t`. -/
theorem covariance_gprJoint_eq {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (s t : Fin d ⊕ Fin m) :
    cov[fun ω ↦ Sum.elim (gprObservedVec δF δL δ N N_star ω)
          (gprLatentVec δF δL δ N N_star ω) s,
        fun ω ↦ Sum.elim (gprObservedVec δF δL δ N N_star ω)
          (gprLatentVec δF δL δ N N_star ω) t; P_gpr d m] =
      gprJointCov δF δL δ N N_star s t := by
  have hZ :
      (fun ω ↦ Sum.elim (gprObservedVec δF δL δ N N_star ω)
        (gprLatentVec δF δL δ N N_star ω) s) =
        fun ω ↦ (fun x : EuclideanSpace ℝ (Fin d ⊕ Fin m) ↦ x s)
          (gprJointMap d m δF δL δ N N_star ω) := by
    cases s <;> rfl
  have hZ' :
      (fun ω ↦ Sum.elim (gprObservedVec δF δL δ N N_star ω)
        (gprLatentVec δF δL δ N N_star ω) t) =
        fun ω ↦ (fun x : EuclideanSpace ℝ (Fin d ⊕ Fin m) ↦ x t)
          (gprJointMap d m δF δL δ N N_star ω) := by
    cases t <;> rfl
  rw [hZ, hZ',
    ← covariance_map_fun (X := fun x : EuclideanSpace ℝ (Fin d ⊕ Fin m) ↦ x s)
      (Y := fun x : EuclideanSpace ℝ (Fin d ⊕ Fin m) ↦ x t)
      (by fun_prop) (by fun_prop) (gprJointMap d m δF δL δ N N_star).continuous.aemeasurable,
    map_gprJointMap]
  exact covariance_eval_multivariateGaussian (posSemidef_gprJointCov δF δL δ N N_star) s t

/-- Observed covariance identity: for all $i_1, i_2 \in \mathrm{Fin}\,d$, the covariance of
`gprObservedVec` equals $(K(\boldsymbol{N}, \boldsymbol{N}) + \delta^2 I_d)_{i_1, i_2}$. -/
theorem covariance_gprObservedVec_eq {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (i₁ i₂ : Fin d) :
    cov[fun ω ↦ gprObservedVec δF δL δ N N_star ω i₁,
        fun ω ↦ gprObservedVec δF δL δ N N_star ω i₂; P_gpr d m] =
      gprNoisyCov δF δL δ N i₁ i₂ := by
  simpa using covariance_gprJoint_eq δF δL δ N N_star (.inl i₁) (.inl i₂)

/-- Latent covariance identity: for all $j_1, j_2 \in \mathrm{Fin}\,m$, the covariance of
`gprLatentVec` equals $K(\boldsymbol{N}_*, \boldsymbol{N}_*)_{j_1, j_2}$. -/
theorem covariance_gprLatentVec_eq {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (j₁ j₂ : Fin m) :
    cov[fun ω ↦ gprLatentVec δF δL δ N N_star ω j₁,
        fun ω ↦ gprLatentVec δF δL δ N N_star ω j₂; P_gpr d m] =
      gprCovMatrix δF δL N_star N_star j₁ j₂ := by
  simpa using covariance_gprJoint_eq δF δL δ N N_star (.inr j₁) (.inr j₂)

private noncomputable def posteriorMeanCLM {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (j : Fin m) :
    EuclideanSpace ℝ (Fin d ⊕ Fin m) →L[ℝ] ℝ :=
  let c : Fin d → ℝ :=
    (gprNoisyCov δF δL δ N)⁻¹ *ᵥ fun i ↦ gprKernel δF δL (N i) (N_star j)
  ({ toFun := fun x ↦ ∑ i : Fin d, c i * x (.inl i)
     map_add' := fun x y ↦ by
       simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
     map_smul' := fun r x ↦ by
       simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
       refine Finset.sum_congr rfl fun i _ ↦ ?_
       ring } :
    EuclideanSpace ℝ (Fin d ⊕ Fin m) →ₗ[ℝ] ℝ).toContinuousLinearMap

private noncomputable def residualPairCLM {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (j : Fin m) :
    EuclideanSpace ℝ (Fin d ⊕ Fin m) →L[ℝ] (Fin d → ℝ) × (Unit → ℝ) :=
  let c : Fin d → ℝ :=
    (gprNoisyCov δF δL δ N)⁻¹ *ᵥ fun i ↦ gprKernel δF δL (N i) (N_star j)
  ({ toFun := fun x ↦ (fun i ↦ x (.inl i), fun _ ↦ x (.inr j) - ∑ i : Fin d, c i * x (.inl i))
     map_add' := fun x y ↦ by
       refine Prod.ext (by ext i; rfl) (by
         ext _
         simp only [Prod.snd_add, Pi.add_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
         ring)
     map_smul' := fun r x ↦ by
       refine Prod.ext (by ext i; rfl) (by
         ext _
         simp only [Prod.smul_mk, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply, RingHom.id_apply]
         rw [mul_sub, Finset.mul_sum]
         congr 1
         refine Finset.sum_congr rfl fun k _ ↦ ?_
         ring) } :
    EuclideanSpace ℝ (Fin d ⊕ Fin m) →ₗ[ℝ] (Fin d → ℝ) × (Unit → ℝ)).toContinuousLinearMap

private lemma memLp_gprObservedVec_coord {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (i : Fin d) :
    MemLp (fun ω ↦ gprObservedVec δF δL δ N N_star ω i) 2 (P_gpr d m) := by
  have hcomp :
      (fun ω ↦ gprObservedVec δF δL δ N N_star ω i) =
        euclCoordCLM (.inl i) ∘ gprJointMap d m δF δL δ N N_star := rfl
  rw [hcomp]
  exact ((hasGaussianLaw_gprJointMap d m δF δL δ N N_star).map _).memLp_two

private lemma memLp_gprLatentVec_coord {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (j : Fin m) :
    MemLp (fun ω ↦ gprLatentVec δF δL δ N N_star ω j) 2 (P_gpr d m) := by
  have hcomp :
      (fun ω ↦ gprLatentVec δF δL δ N N_star ω j) =
        euclCoordCLM (.inr j) ∘ gprJointMap d m δF δL δ N N_star := rfl
  rw [hcomp]
  exact ((hasGaussianLaw_gprJointMap d m δF δL δ N N_star).map _).memLp_two

private lemma posteriorMean_eq_sum_weights {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (j : Fin m) (w : Fin d → ℝ) :
    gprPosteriorMean δF δL δ N N_star w j =
      ∑ i : Fin d,
        ((gprNoisyCov δF δL δ N)⁻¹ *ᵥ fun k ↦ gprKernel δF δL (N k) (N_star j)) i * w i := by
  rw [gprPosteriorMean_apply_eq_dotProduct_symm, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma memLp_posteriorMean_observed {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (j : Fin m) :
    MemLp (fun ω ↦ gprPosteriorMean δF δL δ N N_star (gprObservedVec δF δL δ N N_star ω) j)
      2 (P_gpr d m) := by
  have hcomp :
      (fun ω ↦ gprPosteriorMean δF δL δ N N_star (gprObservedVec δF δL δ N N_star ω) j) =
        posteriorMeanCLM δF δL δ N N_star j ∘ gprJointMap d m δF δL δ N N_star := by
    ext ω
    exact posteriorMean_eq_sum_weights δF δL δ N N_star j (gprObservedVec δF δL δ N N_star ω)
  rw [hcomp]
  exact ((hasGaussianLaw_gprJointMap d m δF δL δ N N_star).map _).memLp_two

private lemma measurable_gprJointMap_coord {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (s : Fin d ⊕ Fin m) :
    Measurable (fun ω : Ω_gpr d m ↦ gprJointMap d m δF δL δ N N_star ω s) := by
  have heq : (fun ω : Ω_gpr d m ↦ gprJointMap d m δF δL δ N N_star ω s) =
      fun ω ↦ ∑ t : Fin d ⊕ Fin m,
        CFC.sqrt (gprJointCov δF δL δ N N_star) s t * ω (finSumFinEquiv t) := by
    ext ω
    simp [gprJointMap_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun t _ ↦
    (measurable_pi_apply (finSumFinEquiv t)).const_mul _

private lemma indepFun_residual_observed {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (hunit : IsUnit (gprNoisyCov δF δL δ N)) (N_star : Fin m → ℝ) (j : Fin m) :
    IndepFun
      (fun ω ↦ gprLatentVec δF δL δ N N_star ω j -
        gprPosteriorMean δF δL δ N N_star (gprObservedVec δF δL δ N N_star ω) j)
      (gprObservedVec δF δL δ N N_star)
      (P_gpr d m) := by
  let W := gprObservedVec δF δL δ N N_star
  let F_star := gprLatentVec δF δL δ N N_star
  let c : Fin d → ℝ := (gprNoisyCov δF δL δ N)⁻¹ *ᵥ fun i ↦ gprKernel δF δL (N i) (N_star j)
  let R : Ω_gpr d m → ℝ := fun ω ↦ F_star ω j - gprPosteriorMean δF δL δ N N_star (W ω) j
  have hR_eq : R = fun ω ↦ F_star ω j - ∑ i : Fin d, c i * W ω i := by
    ext ω
    exact congrArg (F_star ω j - ·) (posteriorMean_eq_sum_weights δF δL δ N N_star j (W ω))
  have hgauss :
      ProbabilityTheory.HasGaussianLaw (fun ω ↦ (fun i ↦ W ω i, fun _ : Unit ↦ R ω))
        (P_gpr d m) := by
    have hcomp :
        (fun ω ↦ (fun i ↦ W ω i, fun _ : Unit ↦ R ω)) =
          residualPairCLM δF δL δ N N_star j ∘ gprJointMap d m δF δL δ N N_star := by
      ext ω i
      · rfl
      · exact congrFun hR_eq ω
    rw [hcomp]
    exact (hasGaussianLaw_gprJointMap d m δF δL δ N N_star).map _
  have hcov_zero : ∀ (k : Fin d) (_ : Unit), cov[fun ω ↦ W ω k, R; P_gpr d m] = 0 := by
    intro k _
    have hW_mem : ∀ i : Fin d, MemLp (fun ω ↦ W ω i) 2 (P_gpr d m) :=
      memLp_gprObservedVec_coord δF δL δ N N_star
    have hF_mem : MemLp (fun ω ↦ F_star ω j) 2 (P_gpr d m) :=
      memLp_gprLatentVec_coord δF δL δ N N_star j
    have hsum_mem : MemLp (fun ω ↦ ∑ i : Fin d, c i * W ω i) 2 (P_gpr d m) := by
      have hM_eq : (fun ω ↦ ∑ i : Fin d, c i * W ω i) =
          fun ω ↦ gprPosteriorMean δF δL δ N N_star (W ω) j := by
        ext ω
        exact (posteriorMean_eq_sum_weights δF δL δ N N_star j (W ω)).symm
      rw [hM_eq]
      exact memLp_posteriorMean_observed δF δL δ N N_star j
    rw [hR_eq, covariance_fun_sub_right (hW_mem k) hF_mem hsum_mem,
      covariance_fun_sum_right (fun i ↦ (hW_mem i).const_mul (c i)) (hW_mem k)]
    have hWF : cov[fun ω ↦ W ω k, fun ω ↦ F_star ω j; P_gpr d m] =
        gprKernel δF δL (N k) (N_star j) := by
      simpa [W, F_star] using covariance_gprJoint_eq δF δL δ N N_star (.inl k) (.inr j)
    have hWW : ∀ i : Fin d,
        cov[fun ω ↦ W ω k, fun ω ↦ c i * W ω i; P_gpr d m] =
          gprNoisyCov δF δL δ N k i * c i := fun i ↦ by
      rw [covariance_const_mul_right, covariance_gprObservedVec_eq, mul_comm]
    rw [hWF]
    simp_rw [hWW]
    change gprKernel δF δL (N k) (N_star j) - (gprNoisyCov δF δL δ N *ᵥ c) k = 0
    have hsolve : gprNoisyCov δF δL δ N *ᵥ c = fun i ↦ gprKernel δF δL (N i) (N_star j) := by
      dsimp [c]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
    rw [hsolve, sub_self]
  have hind := hgauss.indepFun_of_covariance_eval hcov_zero
  exact (hind.comp measurable_id (measurable_pi_apply ())).symm

private lemma stronglyMeasurable_posteriorMean_comap {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (j : Fin m) :
    StronglyMeasurable[MeasurableSpace.comap (gprObservedVec δF δL δ N N_star) MeasurableSpace.pi]
      (fun ω ↦ gprPosteriorMean δF δL δ N N_star (gprObservedVec δF δL δ N N_star ω) j) := by
  let c : Fin d → ℝ := (gprNoisyCov δF δL δ N)⁻¹ *ᵥ fun i ↦ gprKernel δF δL (N i) (N_star j)
  have hg : Continuous (fun w : Fin d → ℝ ↦ ∑ i : Fin d, c i * w i) := by fun_prop
  have hcomp :
      (fun ω ↦ gprPosteriorMean δF δL δ N N_star (gprObservedVec δF δL δ N N_star ω) j) =
        (fun w : Fin d → ℝ ↦ ∑ i : Fin d, c i * w i) ∘ gprObservedVec δF δL δ N N_star := by
    ext ω
    exact posteriorMean_eq_sum_weights δF δL δ N N_star j (gprObservedVec δF δL δ N N_star ω)
  rw [hcomp]
  exact (hg.measurable.comp (comap_measurable _)).stronglyMeasurable

private lemma integral_residual_eq_zero {d m : ℕ} (δF δL δ : ℝ)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (j : Fin m) :
    ∫ ω, (gprLatentVec δF δL δ N N_star ω j -
      gprPosteriorMean δF δL δ N N_star (gprObservedVec δF δL δ N N_star ω) j) ∂(P_gpr d m) =
      0 := by
  have heq :
      (fun ω ↦ gprLatentVec δF δL δ N N_star ω j -
        gprPosteriorMean δF δL δ N N_star (gprObservedVec δF δL δ N N_star ω) j) =
      fun ω ↦ (euclCoordCLM (ι := Fin d ⊕ Fin m) (Sum.inr j) -
        posteriorMeanCLM δF δL δ N N_star j) (gprJointMap d m δF δL δ N N_star ω) := by
    ext ω
    exact congrArg (gprLatentVec δF δL δ N N_star ω j - ·)
      (posteriorMean_eq_sum_weights δF δL δ N N_star j (gprObservedVec δF δL δ N N_star ω))
  rw [heq]
  exact integral_clm_gprJointMap_eq_zero δF δL δ N N_star _

/-- **Bayesian conditional expectation identity**: on the joint Gaussian probability space
`(Ω_gpr d m, P_gpr d m)`, for any $\delta \ne 0$ and any test coordinate $j \in \mathrm{Fin}\,m$,
the conditional expectation of $F_{*, j}$ given the observed vector $W$ equals the GPR posterior
mean `gprPosteriorMean δF δL δ N N_star (W ω) j` almost surely. -/
theorem gpr_condExp_eq_posteriorMean {d m : ℕ} (δF δL : ℝ) {δ : ℝ} (hδ : δ ≠ 0)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (j : Fin m) :
    MeasureTheory.condExp
        (MeasurableSpace.comap (gprObservedVec δF δL δ N N_star) MeasurableSpace.pi)
        (P_gpr d m)
        (fun ω ↦ gprLatentVec δF δL δ N N_star ω j)
      =ᵐ[P_gpr d m]
    fun ω ↦ gprPosteriorMean δF δL δ N N_star (gprObservedVec δF δL δ N N_star ω) j := by
  let W := gprObservedVec δF δL δ N N_star
  let F_star := gprLatentVec δF δL δ N N_star
  have hW_meas : Measurable W :=
    measurable_pi_iff.mpr fun i ↦ measurable_gprJointMap_coord δF δL δ N N_star (.inl i)
  have hF_meas : Measurable (fun ω ↦ F_star ω j) :=
    measurable_gprJointMap_coord δF δL δ N N_star (.inr j)
  let M : Ω_gpr d m → ℝ := fun ω ↦ gprPosteriorMean δF δL δ N N_star (W ω) j
  let R : Ω_gpr d m → ℝ := fun ω ↦ F_star ω j - M ω
  have hF_int : Integrable (fun ω ↦ F_star ω j) (P_gpr d m) :=
    (memLp_gprLatentVec_coord δF δL δ N N_star j).integrable one_le_two
  have hM_int : Integrable M (P_gpr d m) :=
    (memLp_posteriorMean_observed δF δL δ N N_star j).integrable one_le_two
  have hR_int : Integrable R (P_gpr d m) := hF_int.sub hM_int
  have hle_W : MeasurableSpace.comap W MeasurableSpace.pi ≤ MeasurableSpace.pi :=
    hW_meas.comap_le
  have hM_sm : StronglyMeasurable[MeasurableSpace.comap W MeasurableSpace.pi] M :=
    stronglyMeasurable_posteriorMean_comap δF δL δ N N_star j
  have hR_meas : Measurable R := hF_meas.sub (hM_sm.measurable.mono hle_W le_rfl)
  have hcond_M : (P_gpr d m)[M | MeasurableSpace.comap W MeasurableSpace.pi] =ᵐ[P_gpr d m] M :=
    condExp_of_aestronglyMeasurable' hle_W hM_sm.aestronglyMeasurable hM_int
  have hle_R : MeasurableSpace.comap R Real.measurableSpace ≤ MeasurableSpace.pi :=
    hR_meas.comap_le
  have hR_sm : StronglyMeasurable[MeasurableSpace.comap R Real.measurableSpace] R :=
    (comap_measurable R).stronglyMeasurable
  have hind :
      Indep (MeasurableSpace.comap R Real.measurableSpace)
        (MeasurableSpace.comap W MeasurableSpace.pi) (P_gpr d m) :=
    indepFun_residual_observed δF δL δ N (isUnit_gprNoisyCov δF δL hδ N) N_star j
  have hR_mean : ∫ ω, R ω ∂(P_gpr d m) = 0 :=
    integral_residual_eq_zero δF δL δ N N_star j
  have hcond_R :
      (P_gpr d m)[R | MeasurableSpace.comap W MeasurableSpace.pi] =ᵐ[P_gpr d m] fun _ ↦ 0 := by
    have h := condExp_indep_eq hle_R hle_W hR_sm hind
    simpa [hR_mean] using h
  have hadd :
      (P_gpr d m)[M + R | MeasurableSpace.comap W MeasurableSpace.pi] =ᵐ[P_gpr d m]
        (P_gpr d m)[M | MeasurableSpace.comap W MeasurableSpace.pi] +
        (P_gpr d m)[R | MeasurableSpace.comap W MeasurableSpace.pi] :=
    condExp_add hM_int hR_int (MeasurableSpace.comap W MeasurableSpace.pi)
  have hsum_eq : (fun ω ↦ F_star ω j) = M + R := by
    ext ω
    simp [R, Pi.add_apply]
  change
    (P_gpr d m)[fun ω ↦ F_star ω j | MeasurableSpace.comap W MeasurableSpace.pi] =ᵐ[P_gpr d m] M
  rw [hsum_eq]
  filter_upwards [hadd, hcond_M, hcond_R] with ω hω h1 h2
  simp only [Pi.add_apply] at hω ⊢
  linarith

/-- **Bayesian conditional variance identity**: on the joint Gaussian probability space
`(Ω_gpr d m, P_gpr d m)`, for any $\delta \ne 0$ and any test coordinate $j \in \mathrm{Fin}\,m$,
the conditional second moment of the prediction error $F_{*, j} - \mathbb{E}[F_{*, j} \mid W]$
given $W$ equals the constant Schur-complement diagonal entry
`gprPosteriorCov δF δL δ N N_star j j` almost surely. -/
theorem gpr_condVar_eq_posteriorCov {d m : ℕ} (δF δL : ℝ) {δ : ℝ} (hδ : δ ≠ 0)
    (N : Fin d → ℝ) (N_star : Fin m → ℝ) (j : Fin m) :
    MeasureTheory.condExp
        (MeasurableSpace.comap (gprObservedVec δF δL δ N N_star) MeasurableSpace.pi)
        (P_gpr d m)
        (fun ω ↦ (gprLatentVec δF δL δ N N_star ω j -
          gprPosteriorMean δF δL δ N N_star (gprObservedVec δF δL δ N N_star ω) j) ^ 2)
      =ᵐ[P_gpr d m]
    fun _ ↦ gprPosteriorCov δF δL δ N N_star j j := by
  let W := gprObservedVec δF δL δ N N_star
  let F_star := gprLatentVec δF δL δ N N_star
  have hW_meas : Measurable W :=
    measurable_pi_iff.mpr fun i ↦ measurable_gprJointMap_coord δF δL δ N N_star (.inl i)
  have hF_meas : Measurable (fun ω ↦ F_star ω j) :=
    measurable_gprJointMap_coord δF δL δ N N_star (.inr j)
  let c : Fin d → ℝ := (gprNoisyCov δF δL δ N)⁻¹ *ᵥ fun i ↦ gprKernel δF δL (N i) (N_star j)
  let M : Ω_gpr d m → ℝ := fun ω ↦ gprPosteriorMean δF δL δ N N_star (W ω) j
  let R : Ω_gpr d m → ℝ := fun ω ↦ F_star ω j - M ω
  have hM_eq : M = fun ω ↦ ∑ i : Fin d, c i * W ω i := by
    ext ω
    exact posteriorMean_eq_sum_weights δF δL δ N N_star j (W ω)
  have hW_mem : ∀ i : Fin d, MemLp (fun ω ↦ W ω i) 2 (P_gpr d m) :=
    memLp_gprObservedVec_coord δF δL δ N N_star
  have hF_mem : MemLp (fun ω ↦ F_star ω j) 2 (P_gpr d m) :=
    memLp_gprLatentVec_coord δF δL δ N N_star j
  have hM_mem : MemLp M 2 (P_gpr d m) :=
    memLp_posteriorMean_observed δF δL δ N N_star j
  have hR_mem : MemLp R 2 (P_gpr d m) := hF_mem.sub hM_mem
  have hle_W : MeasurableSpace.comap W MeasurableSpace.pi ≤ MeasurableSpace.pi :=
    hW_meas.comap_le
  have hM_sm : StronglyMeasurable[MeasurableSpace.comap W MeasurableSpace.pi] M :=
    stronglyMeasurable_posteriorMean_comap δF δL δ N N_star j
  have hR_meas : Measurable R := hF_meas.sub (hM_sm.measurable.mono hle_W le_rfl)
  have hle_R : MeasurableSpace.comap R Real.measurableSpace ≤ MeasurableSpace.pi :=
    hR_meas.comap_le
  have hRsq_sm : StronglyMeasurable[MeasurableSpace.comap R Real.measurableSpace]
      (fun ω ↦ R ω ^ 2) :=
    ((continuous_pow 2).measurable.comp (comap_measurable R)).stronglyMeasurable
  have hind :
      Indep (MeasurableSpace.comap R Real.measurableSpace)
        (MeasurableSpace.comap W MeasurableSpace.pi) (P_gpr d m) :=
    indepFun_residual_observed δF δL δ N (isUnit_gprNoisyCov δF δL hδ N) N_star j
  have hcond_sq :
      (P_gpr d m)[fun ω ↦ R ω ^ 2 | MeasurableSpace.comap W MeasurableSpace.pi] =ᵐ[P_gpr d m]
        fun _ ↦ ∫ ω, R ω ^ 2 ∂(P_gpr d m) :=
    condExp_indep_eq hle_R hle_W hRsq_sm hind
  have hR_mean : ∫ ω, R ω ∂(P_gpr d m) = 0 :=
    integral_residual_eq_zero δF δL δ N N_star j
  have hR_var : ∫ ω, R ω ^ 2 ∂(P_gpr d m) = gprPosteriorCov δF δL δ N N_star j j := by
    rw [← variance_of_integral_eq_zero hR_meas.aemeasurable hR_mean,
      ← covariance_self hR_meas.aemeasurable]
    have hRR : cov[R, R; P_gpr d m] =
        cov[fun ω ↦ F_star ω j, R; P_gpr d m] - cov[M, R; P_gpr d m] := by
      simpa [R] using covariance_fun_sub_left hF_mem hM_mem hR_mem
    have hMR : cov[M, R; P_gpr d m] = 0 := by
      rw [hM_eq, covariance_fun_sum_left (fun i ↦ (hW_mem i).const_mul (c i)) hR_mem]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [covariance_const_mul_left]
      have hind_i : IndepFun (fun ω ↦ W ω i) R (P_gpr d m) :=
        (indepFun_residual_observed δF δL δ N
          (isUnit_gprNoisyCov δF δL hδ N) N_star j).symm.comp
          (measurable_pi_apply i) measurable_id
      rw [hind_i.covariance_eq_zero (hW_mem i) hR_mem, mul_zero]
    have hFR : cov[fun ω ↦ F_star ω j, R; P_gpr d m] =
        gprPosteriorCov δF δL δ N N_star j j := by
      have hR_sub : R = fun ω ↦ F_star ω j - ∑ i : Fin d, c i * W ω i := by
        ext ω
        simp [R, hM_eq]
      rw [hR_sub, covariance_fun_sub_right hF_mem hF_mem (hM_eq ▸ hM_mem),
        covariance_fun_sum_right (fun i ↦ (hW_mem i).const_mul (c i)) hF_mem]
      have hFF : cov[fun ω ↦ F_star ω j, fun ω ↦ F_star ω j; P_gpr d m] =
          gprKernel δF δL (N_star j) (N_star j) := by
        simpa [F_star] using covariance_gprJoint_eq δF δL δ N N_star (.inr j) (.inr j)
      have hFW : ∀ i : Fin d,
          cov[fun ω ↦ F_star ω j, fun ω ↦ c i * W ω i; P_gpr d m] =
            gprKernel δF δL (N_star j) (N i) * c i := fun i ↦ by
        rw [covariance_const_mul_right, mul_comm]
        congr 1
        simpa [F_star, W] using covariance_gprJoint_eq δF δL δ N N_star (.inr j) (.inl i)
      rw [hFF]
      simp_rw [hFW]
      rw [gprPosteriorCov_apply, dotProduct]
    rw [hRR, hMR, sub_zero, hFR]
  change (P_gpr d m)[fun ω ↦ R ω ^ 2 | MeasurableSpace.comap W MeasurableSpace.pi] =ᵐ[P_gpr d m]
    fun _ ↦ gprPosteriorCov δF δL δ N N_star j j
  filter_upwards [hcond_sq] with ω hω
  exact hω.trans hR_var

/-! ### 2. Experimental Setup Verification and Clamped GPR Parameter Selector -/

/-- Noise standard deviation $\sigma = 10^{-4}$ used in the paper's GPR experiments. -/
noncomputable def paperNoiseStd : ℝ := 1e-4

/-- Definitional formula for `paperNoiseStd`. -/
theorem paperNoiseStd_def : paperNoiseStd = (1e-4 : ℝ) := by rfl

/-- Verification that `paperNoiseStd` lies inside the paper's standard noise interval
$[10^{-6}, 10^{-2}]$. -/
theorem paperNoiseStd_mem_Icc : paperNoiseStd ∈ Set.Icc (1e-6 : ℝ) (1e-2 : ℝ) := by
  rw [paperNoiseStd_def, Set.mem_Icc]
  norm_num

/-- Positivity of `paperNoiseStd`. -/
theorem paperNoiseStd_pos : 0 < paperNoiseStd := by
  rw [paperNoiseStd_def]
  norm_num

/-- Nonzeroness of `paperNoiseStd`. -/
theorem paperNoiseStd_ne_zero : paperNoiseStd ≠ 0 :=
  paperNoiseStd_pos.ne'

/-- Training grid $N_i = 5(i + 1)$ for $i \in \{0, \dots, 9\}$, spanning $N = 5, 10, \dots, 50$
with step size $5$. -/
def paperTrainingGrid : Fin 10 → ℝ := fun i ↦ 5 * ((i.1 + 1 : ℕ) : ℝ)

/-- Definitional formula for `paperTrainingGrid`. -/
theorem paperTrainingGrid_def :
    paperTrainingGrid = fun i : Fin 10 ↦ 5 * ((i.1 + 1 : ℕ) : ℝ) := by rfl

/-- Pointwise evaluation formula for `paperTrainingGrid`. -/
@[simp, grind =]
theorem paperTrainingGrid_apply (i : Fin 10) :
    paperTrainingGrid i = 5 * ((i.1 + 1 : ℕ) : ℝ) := by rfl

/-- Injectivity and endpoint values ($N_0 = 5$, $N_9 = 50$) of `paperTrainingGrid`. -/
theorem paperTrainingGrid_injective :
    Function.Injective paperTrainingGrid ∧
      paperTrainingGrid 0 = 5 ∧ paperTrainingGrid 9 = 50 := by
  refine ⟨fun i j hij ↦ ?_, by norm_num, by norm_num⟩
  simp only [paperTrainingGrid_apply] at hij
  have hcast : ((i.1 + 1 : ℕ) : ℝ) = ((j.1 + 1 : ℕ) : ℝ) := by linarith
  exact Fin.ext (Nat.succ_inj.mp (Nat.cast_injective hcast))

/-- Relaxation-parameter search grid $\omega_k = 0.001 (k + 1)$ for $k \in \{0, \dots, 999\}$,
discretizing $[0.001, 1]$ with step size $0.001$. -/
noncomputable def paperOmegaGrid : Fin 1000 → ℝ :=
  fun k ↦ (1 / 1000 : ℝ) * ((k.1 + 1 : ℕ) : ℝ)

/-- Definitional formula for `paperOmegaGrid`. -/
theorem paperOmegaGrid_def :
    paperOmegaGrid = fun k : Fin 1000 ↦ (1 / 1000 : ℝ) * ((k.1 + 1 : ℕ) : ℝ) := by rfl

/-- Pointwise evaluation formula for `paperOmegaGrid`. -/
@[simp, grind =]
theorem paperOmegaGrid_apply (k : Fin 1000) :
    paperOmegaGrid k = (1 / 1000 : ℝ) * ((k.1 + 1 : ℕ) : ℝ) := by rfl

/-- Containment of every point of `paperOmegaGrid` inside $[1/1000, 1]$. -/
theorem paperOmegaGrid_subset_Icc :
    ∀ k : Fin 1000, paperOmegaGrid k ∈ Set.Icc (1 / 1000 : ℝ) 1 := by
  intro k
  rw [paperOmegaGrid_apply, Set.mem_Icc]
  have hk1 : (1 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k.1
  have hk2 : ((k.1 + 1 : ℕ) : ℝ) ≤ 1000 := by exact_mod_cast k.2
  constructor <;> linarith

/-- Strict positive definiteness of both the noise-free prior covariance matrix
$K(\boldsymbol{N}, \boldsymbol{N})$ and the noisy training covariance matrix
$K(\boldsymbol{N}, \boldsymbol{N}) + \sigma^2 I_{10}$ on the paper's 10-point training set for
any positive kernel hyperparameters $\delta_{\mathcal{F}} > 0$ and $\delta_{\mathcal{L}} > 0$. -/
theorem posDef_paperTrainingCov {δF δL : ℝ} (hδF : 0 < δF) (hδL : 0 < δL) :
    (gprCovMatrix δF δL paperTrainingGrid paperTrainingGrid).PosDef ∧
      (gprNoisyCov δF δL paperNoiseStd paperTrainingGrid).PosDef :=
  ⟨posDef_gprCovMatrix_of_injective hδF.ne' hδL.ne' paperTrainingGrid_injective.1,
    posDef_gprNoisyCov δF δL paperNoiseStd_ne_zero paperTrainingGrid⟩

/-- GPR relaxation-parameter selector clamping the scalar posterior predictive mean
`gprPosteriorMeanScalar δF δL δ N N_star ω_obs` at test mesh size `N_star` onto the paper's
admissible relaxation search interval $[1/1000, 1] \subset (0, 1]$. -/
noncomputable def gprClampedOmega (δF δL δ : ℝ) {d : ℕ}
    (N : Fin d → ℝ) (ω_obs : Fin d → ℝ) (N_star : ℝ) : ℝ :=
  max (1 / 1000) (min 1 (gprPosteriorMeanScalar δF δL δ N N_star ω_obs))

/-- Definitional formula for `gprClampedOmega`. -/
theorem gprClampedOmega_def (δF δL δ : ℝ) {d : ℕ}
    (N : Fin d → ℝ) (ω_obs : Fin d → ℝ) (N_star : ℝ) :
    gprClampedOmega δF δL δ N ω_obs N_star =
      max (1 / 1000) (min 1 (gprPosteriorMeanScalar δF δL δ N N_star ω_obs)) := by rfl

/-- The clamped GPR relaxation parameter always lies in the search interval $[1/1000, 1]$. -/
theorem gprClampedOmega_mem_Icc (δF δL δ : ℝ) {d : ℕ}
    (N : Fin d → ℝ) (ω_obs : Fin d → ℝ) (N_star : ℝ) :
    gprClampedOmega δF δL δ N ω_obs N_star ∈ Set.Icc (1 / 1000 : ℝ) 1 := by
  rw [gprClampedOmega_def, Set.mem_Icc]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The clamped GPR relaxation parameter always lies in $(0, 1]$, ensuring weighted Jacobi
smoothing admissibility for two-grid and multigrid solvers. -/
theorem gprClampedOmega_mem_Ioc (δF δL δ : ℝ) {d : ℕ}
    (N : Fin d → ℝ) (ω_obs : Fin d → ℝ) (N_star : ℝ) :
    gprClampedOmega δF δL δ N ω_obs N_star ∈ Set.Ioc (0 : ℝ) 1 := by
  have h := gprClampedOmega_mem_Icc δF δL δ N ω_obs N_star
  exact ⟨lt_of_lt_of_le (by norm_num) h.1, h.2⟩

/-- Whenever the raw GPR posterior predictive mean lies in the search interval $[1/1000, 1]$,
`gprClampedOmega` agrees identically with `gprPosteriorMeanScalar`. -/
theorem gprClampedOmega_eq_posteriorMeanScalar (δF δL δ : ℝ) {d : ℕ}
    (N : Fin d → ℝ) (ω_obs : Fin d → ℝ) (N_star : ℝ)
    (h : gprPosteriorMeanScalar δF δL δ N N_star ω_obs ∈ Set.Icc (1 / 1000 : ℝ) 1) :
    gprClampedOmega δF δL δ N ω_obs N_star =
      gprPosteriorMeanScalar δF δL δ N N_star ω_obs := by
  rw [gprClampedOmega_def, min_eq_right h.2, max_eq_right h.1]

end Papers.arxiv_2610_27017
