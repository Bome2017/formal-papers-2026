module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mitsuki Nagai and Keisuke Yano, "A unified approach for estimation of unnormalized models via
Stein operators", arXiv:2610.29510 (v1), https://arxiv.org/abs/2610.29510v1. Original paper
Copyright (c) 2026 Mitsuki Nagai and Keisuke Yano, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2610_29510.DirichletForm
public import Papers.arxiv_2610_29510.ScoringRule
public import Papers.arxiv_2610_29510.SteinOperator
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Unified Characterization of Asymptotic Efficiency via Stein Operators

Formalization of Section 4.3 and Appendices A.3 & B.3 of Nagai and Yano (2026),
"A unified approach for estimation of unnormalized models via Stein operators"
(`arXiv:2610.29510v1`).

## Main declarations

* `Papers.arxiv_2610_29510.fisherScore`, `Papers.arxiv_2610_29510.steinScoreVec`,
  `Papers.arxiv_2610_29510.steinFisherScoreVec`: Fisher score, Stein score, and operator-applied
  Fisher score vectors.
* `Papers.arxiv_2610_29510.GMatrix`, `Papers.arxiv_2610_29510.fisherInfoMatrix`,
  `Papers.arxiv_2610_29510.scoreOpCovMatrix`, `Papers.arxiv_2610_29510.estimatorAVar`,
  `Papers.arxiv_2610_29510.mleAVar`: sensitivity matrix `G(θ)`, Fisher information `I(θ)`,
  covariance `Σ(θ)`, and asymptotic covariance matrices `AVar[θ̂]` and `AVar[θ̂_MLE]`.
* `Papers.arxiv_2610_29510.tendstoInDistribution_estimator`,
  `Papers.arxiv_2610_29510.tendstoInDistribution_mle`: asymptotic normality of the scoring-rule
  estimator (`√n(θ̂ - θ*) ⇝ N(0, AVar[θ̂])`) and MLE (`√n(θ̂_MLE - θ*) ⇝ N(0, I(θ*)⁻¹)`).
* `Papers.arxiv_2610_29510.GMatrix_eq_dirichletForm`, `Papers.arxiv_2610_29510.GMatrix_isSymm`:
  identification `G(θ*)_{jk} = E_{θ*}(∂_{θ_j} log p_{θ*}, ∂_{θ_k} log p_{θ*})` and symmetry.
* `Papers.arxiv_2610_29510.uResidual`, `Papers.arxiv_2610_29510.asymptoticVarianceGap_eq`:
  exact decomposition `AVar[θ̂] - AVar[θ̂_MLE] = G(θ*)⁻¹ E_{θ*}[A_{θ*} u_{θ*} (A_{θ*} u_{θ*})ᵀ]
  G(θ*)⁻¹`.
* `Papers.arxiv_2610_29510.asymptoticEfficiency_iff`,
  `Papers.arxiv_2610_29510.asymptoticEfficiency_tendstoInDistribution`: necessary and sufficient
  nonsingular linear-span characterization `∂_{θ_j} log p_{θ*} = ∑_k Λ_{jk} ψ_k` for
  asymptotic efficiency `AVar[θ̂] = AVar[θ̂_MLE]` and weak convergence to `N(0, AVar[θ̂_MLE])`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.29510v1`):
* Section 4.3.
* Appendix A.3 & Appendix B.3 (`\label{lem:SteinFormMetric}`, and proof of
  `\label{thm:AsymptoticEfficiency}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace LinearPMap Matrix NNReal Topology

namespace Papers.arxiv_2610_29510

section AsymptoticEfficiencyTheory

variable {X : Type*} {d m : ℕ}

/-- Fisher score vector `∇_θ log p_θ(x) ∈ ℝ^d`. -/
def fisherScore (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (x : X) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θ

@[simp] theorem fisherScore_apply (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) (j : Fin d) :
    fisherScore p θ x j = partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θ := rfl

/-- Stein score vector `(ψ_1(x), ..., ψ_d(x)) ∈ ℝ^d`. -/
def steinScoreVec (ψ : Fin d → X → ℝ) (x : X) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦ ψ j x

@[simp] theorem steinScoreVec_apply (ψ : Fin d → X → ℝ) (x : X) (j : Fin d) :
    steinScoreVec ψ x j = ψ j x := rfl

/-- Operator-applied Fisher score vector `(A_θ ∂_{θ_1} log p_θ(x), ..., A_θ ∂_{θ_d} log p_θ(x))`.
-/
def steinFisherScoreVec (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (x : X) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦
    steinOp L LStar h p θ (fun z ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θ) x

@[simp] theorem steinFisherScoreVec_apply (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (x : X) (j : Fin d) :
    steinFisherScoreVec L LStar h p θ x j =
      steinOp L LStar h p θ (fun z ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θ) x := rfl

/-- Sensitivity matrix `G(θ)_{jk} = E_θ[∂_{θ_k}(A_θ ∂_{θ_j} log p_θ(X))]` (`R1`). -/
def GMatrix [MeasurableSpace X] (μ : Measure X) (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j k ↦ densityExpect μ (p θ) fun x ↦ partialDeriv k (fun ϑ ↦
    steinOp L LStar h p ϑ (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ) x) θ

@[simp] theorem GMatrix_apply [MeasurableSpace X] (μ : Measure X)
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    GMatrix μ L LStar h p θ j k = densityExpect μ (p θ) fun x ↦ partialDeriv k (fun ϑ ↦
      steinOp L LStar h p ϑ (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ) x) θ := rfl

/-- Fisher information matrix `I(θ)_{jk} = E_θ[∂_{θ_j} log p_θ(X) ∂_{θ_k} log p_θ(X)]` (`R2`).
-/
def fisherInfoMatrix [MeasurableSpace X] (μ : Measure X)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j k ↦ densityExpect μ (p θ) fun x ↦
    partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θ * partialDeriv k (fun ϑ ↦ Real.log (p ϑ x)) θ

@[simp] theorem fisherInfoMatrix_apply [MeasurableSpace X] (μ : Measure X)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    fisherInfoMatrix μ p θ j k = densityExpect μ (p θ) fun x ↦
      partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θ *
        partialDeriv k (fun ϑ ↦ Real.log (p ϑ x)) θ := rfl

theorem fisherInfoMatrix_isSymm [MeasurableSpace X] (μ : Measure X)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    (fisherInfoMatrix μ p θ).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, fisherInfoMatrix_apply, mul_comm]

/-- Covariance matrix `Σ(θ)_{jk} = E_θ[(A_θ ∂_{θ_j} log p_θ(X))(A_θ ∂_{θ_k} log p_θ(X))]` of
the operator-applied Fisher score. -/
def scoreOpCovMatrix [MeasurableSpace X] (μ : Measure X)
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j k ↦ densityExpect μ (p θ) fun x ↦
    steinOp L LStar h p θ (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) θ) x *
      steinOp L LStar h p θ (fun z ↦ partialDeriv k (fun η ↦ Real.log (p η z)) θ) x

@[simp] theorem scoreOpCovMatrix_apply [MeasurableSpace X] (μ : Measure X)
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    scoreOpCovMatrix μ L LStar h p θ j k = densityExpect μ (p θ) fun x ↦
      steinOp L LStar h p θ (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) θ) x *
        steinOp L LStar h p θ (fun z ↦ partialDeriv k (fun η ↦ Real.log (p η z)) θ) x := rfl

theorem scoreOpCovMatrix_isSymm [MeasurableSpace X] (μ : Measure X)
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    (scoreOpCovMatrix μ L LStar h p θ).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, scoreOpCovMatrix_apply, mul_comm]

/-- Asymptotic covariance matrix `AVar[θ̂] = G(θ*)⁻¹ Σ(θ*) G(θ*)⁻¹` of the scoring-rule
estimator `θ̂`. -/
def estimatorAVar [MeasurableSpace X] (μ : Measure X) (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θStar : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  (GMatrix μ L LStar h p θStar)⁻¹ * scoreOpCovMatrix μ L LStar h p θStar *
    (GMatrix μ L LStar h p θStar)⁻¹

theorem estimatorAVar_def [MeasurableSpace X] (μ : Measure X)
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θStar : EuclideanSpace ℝ (Fin d)) :
    estimatorAVar μ L LStar h p θStar = (GMatrix μ L LStar h p θStar)⁻¹ *
      scoreOpCovMatrix μ L LStar h p θStar * (GMatrix μ L LStar h p θStar)⁻¹ := rfl

/-- Asymptotic covariance matrix `AVar[θ̂_MLE] = I(θ*)⁻¹` of the maximum likelihood estimator. -/
def mleAVar [MeasurableSpace X] (μ : Measure X) (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (θStar : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (fisherInfoMatrix μ p θStar)⁻¹

theorem mleAVar_def [MeasurableSpace X] (μ : Measure X) (p : EuclideanSpace ℝ (Fin d) → X → ℝ)
    (θStar : EuclideanSpace ℝ (Fin d)) : mleAVar μ p θStar = (fisherInfoMatrix μ p θStar)⁻¹ := rfl

/-- **Regularity Condition R3.** Differentiation under the integral sign is valid at `θStar`:
`∫ x, ∂_{θ_k}(p_θ(x) A_θ ∂_{θ_j} log p_θ(x))|_{θ=θ*} dμ = ∂_{θ_k} E_θ[A_θ ∂_{θ_j} log p_θ(X)]`
at `θ = θStar`. -/
def HasDifferentiationUnderIntegralAt [MeasurableSpace X] (μ : Measure X)
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ j k : Fin d,
    (∫ x, partialDeriv k (fun ϑ ↦ p ϑ x * steinOp L LStar h p ϑ
      (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ) x) θStar ∂μ) =
    partialDeriv k (fun ϑ ↦ densityExpect μ (p ϑ) (steinOp L LStar h p ϑ
      (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ))) θStar

theorem hasDifferentiationUnderIntegralAt_def [MeasurableSpace X] (μ : Measure X)
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θStar : EuclideanSpace ℝ (Fin d)) :
    HasDifferentiationUnderIntegralAt μ L LStar h p θStar ↔ ∀ j k : Fin d,
      (∫ x, partialDeriv k (fun ϑ ↦ p ϑ x * steinOp L LStar h p ϑ
        (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ) x) θStar ∂μ) =
      partialDeriv k (fun ϑ ↦ densityExpect μ (p ϑ) (steinOp L LStar h p ϑ
        (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ))) θStar := Iff.rfl

/-- **Regularity Conditions R4 & R5.** An estimator sequence `θHat` is asymptotically linear at
`θStar` with influence function `influence` if
`√n (θHat n - θStar) = (1 / √n) ∑_{i=1}^n influence(X_i) + o_p(1)`. -/
def IsAsymptoticallyLinearEstimator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (θHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d))
    (X_rv : ℕ → Ω → X) (influence : X → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ n, AEMeasurable (θHat n) P) ∧
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
    ‖(√(n : ℝ)) • (θHat n ω - θStar) -
      (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, influence (X_rv i ω)‖}) atTop (𝓝 0)

theorem isAsymptoticallyLinearEstimator_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (θHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d))
    (X_rv : ℕ → Ω → X) (influence : X → EuclideanSpace ℝ (Fin d)) :
    IsAsymptoticallyLinearEstimator P θHat θStar X_rv influence ↔
      (∀ n, AEMeasurable (θHat n) P) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
        ‖(√(n : ℝ)) • (θHat n ω - θStar) -
          (√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, influence (X_rv i ω)‖}) atTop (𝓝 0) :=
  Iff.rfl

private lemma matrix_det_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) : IsUnit A.det := by
  obtain ⟨u, rfl⟩ := hA
  exact ⟨⟨(u : Matrix n n ℝ).det, ((u⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ).det,
    by rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one],
    by rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]⟩, rfl⟩

private lemma matrix_inv_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (matrix_det_isUnit hA)

private lemma matrix_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (matrix_det_isUnit hA)

private lemma matrix_isUnit_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) : IsUnit A⁻¹ := by
  obtain ⟨u, rfl⟩ := hA; exact ⟨u⁻¹, Matrix.coe_units_inv u⟩

private lemma tendstoInDistribution_of_isAsymptoticallyLinearEstimator
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ Θ)
    (A S : Matrix (Fin d) (Fin d) ℝ) (f : X → EuclideanSpace ℝ (Fin d)) (hf_meas : Measurable f)
    (hf_Lp : MemLp f 2 (modelMeasure μ (p θStar)))
    (hf_mean : ∀ j : Fin d, densityExpect μ (p θStar) (fun x ↦ f x j) = 0)
    (hS_eq : ∀ j k : Fin d, S j k = densityExpect μ (p θStar) (fun x ↦ f x j * f x k))
    {X_rv : ℕ → Ω → X} (hX_indep : iIndepFun X_rv P)
    (hX_law : ∀ k : ℕ, HasLaw (X_rv k) (modelMeasure μ (p θStar)) P)
    {θHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hAL : IsAsymptoticallyLinearEstimator P θHat θStar X_rv (fun x ↦ A.toEuclideanLin (f x))) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ)) • (θHat n ω - θStar)) atTop id
      (fun _ ↦ P) (multivariateGaussian 0 (A * S * Aᵀ)) := by
  let Pθ : Measure X := modelMeasure μ (p θStar)
  have hprob : IsProbabilityMeasure Pθ :=
    isProbabilityMeasure_modelMeasure_of_isParametricDensityModel hp hθStar
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ f (X_rv k ω)
  have hY_indep : iIndepFun Y P := hX_indep.comp (fun _ ↦ f) (fun _ ↦ hf_meas)
  have hY_ident : ∀ k : ℕ, IdentDistrib (Y k) (Y 0) P P :=
    fun k ↦ ((hX_law k).identDistrib (hX_law 0)).comp hf_meas
  have hY_map : P.map (Y 0) = Pθ.map f := by
    change P.map (f ∘ X_rv 0) = Pθ.map f
    rw [← AEMeasurable.map_map_of_aemeasurable
      (by rw [(hX_law 0).map_eq]; exact hf_meas.aemeasurable) (hX_law 0).aemeasurable,
      (hX_law 0).map_eq]
  have hid : MemLp id 2 (P.map (Y 0)) := by
    rw [hY_map]
    exact (memLp_map_measure_iff aestronglyMeasurable_id hf_meas.aemeasurable).mpr hf_Lp
  have hY_Lp : MemLp (Y 0) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id
      (hf_meas.comp_aemeasurable (hX_law 0).aemeasurable)).mp hid
  have hf_coord : ∀ j : Fin d, MemLp (fun x ↦ f x j) 2 Pθ := fun j ↦ by
    simpa only [EuclideanSpace.coe_proj] using
      hf_Lp.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j)
  have hcov_eq : TauCeti.covMatrix (P.map (Y 0)) = S := by
    ext j k
    rw [TauCeti.covMatrix_apply, hY_map]
    change cov[⇑(EuclideanSpace.proj j), ⇑(EuclideanSpace.proj k); Pθ.map f] = S j k
    rw [ProbabilityTheory.covariance_map (EuclideanSpace.proj j).continuous.aestronglyMeasurable
      (EuclideanSpace.proj k).continuous.aestronglyMeasurable hf_meas.aemeasurable]
    change cov[fun x ↦ f x j, fun x ↦ f x k; Pθ] = S j k
    rw [ProbabilityTheory.covariance_eq_sub (hf_coord j) (hf_coord k)]
    have hEj : (∫ x, f x j ∂Pθ) = 0 :=
      (integral_modelMeasure_eq_densityExpect (hp.measurable hθStar) (hp.pos hθStar)
        (fun x ↦ f x j)).trans (hf_mean j)
    have hEk : (∫ x, f x k ∂Pθ) = 0 :=
      (integral_modelMeasure_eq_densityExpect (hp.measurable hθStar) (hp.pos hθStar)
        (fun x ↦ f x k)).trans (hf_mean k)
    rw [hEj, hEk, mul_zero, sub_zero,
      integral_modelMeasure_eq_densityExpect (hp.measurable hθStar) (hp.pos hθStar)]
    exact (hS_eq j k).symm
  have hS : S.PosSemidef := hcov_eq ▸ TauCeti.posSemidef_covMatrix (P.map (Y 0)) hid
  have hY_mean : ∫ ω, Y 0 ω ∂P = 0 := by
    ext j; change (EuclideanSpace.proj j) (∫ ω, Y 0 ω ∂P) = 0
    rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj j)
      (hY_Lp.integrable one_le_two)]
    have hlaw_j : HasLaw (fun ω ↦ f (X_rv 0 ω) j) (Pθ.map fun x ↦ f x j) P :=
      { aemeasurable := (EuclideanSpace.proj j).continuous.aemeasurable.comp_aemeasurable
          (hf_meas.comp_aemeasurable (hX_law 0).aemeasurable)
        map_eq := by
          change P.map ((fun x ↦ f x j) ∘ X_rv 0) = Pθ.map fun x ↦ f x j
          rw [← AEMeasurable.map_map_of_aemeasurable
            (by rw [(hX_law 0).map_eq]
                exact (EuclideanSpace.proj j).continuous.aemeasurable.comp_aemeasurable
                  hf_meas.aemeasurable) (hX_law 0).aemeasurable, (hX_law 0).map_eq] }
    change (∫ ω, f (X_rv 0 ω) j ∂P) = 0
    rw [hlaw_j.integral_eq]
    change (∫ y : ℝ, id y ∂(Pθ.map (⇑(EuclideanSpace.proj j) ∘ f))) = 0
    rw [integral_map
      ((EuclideanSpace.proj j).continuous.aemeasurable.comp_aemeasurable hf_meas.aemeasurable)
      aestronglyMeasurable_id]
    exact (integral_modelMeasure_eq_densityExpect (hp.measurable hθStar) (hp.pos hθStar)
      (fun x ↦ f x j)).trans (hf_mean j)
  have hLawZ : HasLaw (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (multivariateGaussian 0 (TauCeti.covMatrix (P.map (Y 0)))) (multivariateGaussian 0 S) := by
    rw [hcov_eq]; exact HasLaw.id
  have hCLT : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, Y k ω) atTop id
      (fun _ ↦ P) (multivariateGaussian 0 S) := by
    have hraw := ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
      hY_indep hY_ident hY_Lp hLawZ
    simpa only [hY_mean, smul_zero, sub_zero] using hraw
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    A.toEuclideanLin.toContinuousLinearMap
  have hTCLT : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, A.toEuclideanLin (f (X_rv k ω)))
      atTop T (fun _ ↦ P) (multivariateGaussian 0 S) := by
    refine (hCLT.continuous_comp T.continuous).congr'
      (fun n ↦ ?_) (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_)
      (EventuallyEq.refl _ _)
    · exact (Finset.aemeasurable_fun_sum _ fun k _ ↦
        (T.continuous.measurable.comp hf_meas).comp_aemeasurable
          (hX_law k).aemeasurable).const_smul (√(n : ℝ))⁻¹
    · change T ((√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, Y k ω) = _
      rw [map_smul, map_sum]; rfl
  have hSlutsky : TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ)) • (θHat n ω - θStar)) atTop T
      (fun _ ↦ P) (multivariateGaussian 0 S) := by
    refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hTCLT
      (fun n ↦ ((hAL.1 n).sub_const θStar).const_smul (√(n : ℝ))) fun ε hε ↦ ?_
    simpa only [dist_eq_norm] using hAL.2 ε hε
  have hMap : (multivariateGaussian 0 S).map T = multivariateGaussian 0 (A * S * Aᵀ) := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian 0 hS A 0
    change (multivariateGaussian 0 S).map (fun x ↦ T x + 0) =
      multivariateGaussian (T 0 + 0) (A * S * Aᵀ) at haff
    simpa only [map_zero, add_zero] using haff
  exact ⟨hSlutsky.forall_aemeasurable, aemeasurable_id,
    by simpa only [Measure.map_id, hMap] using hSlutsky.tendsto⟩

/-- Asymptotic normality of the scoring-rule estimator `θ̂` under `R4`
(`√n(θ̂ - θ*) ⇝ N(0, AVar[θ̂])`). -/
theorem tendstoInDistribution_estimator
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ Θ)
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (hGSymm : (GMatrix μ L LStar h p θStar).IsSymm)
    (hMeas : Measurable (steinFisherScoreVec L LStar h p θStar))
    (hLp : MemLp (steinFisherScoreVec L LStar h p θStar) 2 (modelMeasure μ (p θStar)))
    (hMean : ∀ j : Fin d, densityExpect μ (p θStar) (fun x ↦
      steinOp L LStar h p θStar (fun z ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θStar) x) = 0)
    {X_rv : ℕ → Ω → X} (hX_indep : iIndepFun X_rv P)
    (hX_law : ∀ k : ℕ, HasLaw (X_rv k) (modelMeasure μ (p θStar)) P)
    {θHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hR4 : IsAsymptoticallyLinearEstimator P θHat θStar X_rv
      (fun x ↦ (-(GMatrix μ L LStar h p θStar)⁻¹).toEuclideanLin
        (steinFisherScoreVec L LStar h p θStar x))) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ)) • (θHat n ω - θStar)) atTop id
      (fun _ ↦ P) (multivariateGaussian 0 (estimatorAVar μ L LStar h p θStar)) := by
  have hcov : (-(GMatrix μ L LStar h p θStar)⁻¹) * scoreOpCovMatrix μ L LStar h p θStar *
      (-(GMatrix μ L LStar h p θStar)⁻¹)ᵀ = estimatorAVar μ L LStar h p θStar := by
    rw [Matrix.transpose_neg, Matrix.transpose_nonsing_inv (GMatrix μ L LStar h p θStar), hGSymm.eq]
    simp only [neg_mul, mul_neg, neg_neg, estimatorAVar_def]
  rw [← hcov]
  exact tendstoInDistribution_of_isAsymptoticallyLinearEstimator hp hθStar
    (-(GMatrix μ L LStar h p θStar)⁻¹) (scoreOpCovMatrix μ L LStar h p θStar)
    (steinFisherScoreVec L LStar h p θStar) hMeas hLp hMean (fun j k ↦ rfl) hX_indep hX_law hR4

/-- Asymptotic normality of the MLE `θ̂_MLE` under `R2` and `R5`
(`√n(θ̂_MLE - θ*) ⇝ N(0, I(θ*)⁻¹)`). -/
theorem tendstoInDistribution_mle
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ Θ)
    (hR2 : IsUnit (fisherInfoMatrix μ p θStar)) (hMeas : Measurable (fisherScore p θStar))
    (hLp : MemLp (fisherScore p θStar) 2 (modelMeasure μ (p θStar)))
    (hMean : ∀ j : Fin d,
      densityExpect μ (p θStar) (fun x ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θStar) = 0)
    {X_rv : ℕ → Ω → X} (hX_indep : iIndepFun X_rv P)
    (hX_law : ∀ k : ℕ, HasLaw (X_rv k) (modelMeasure μ (p θStar)) P)
    {θMLE : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hR5 : IsAsymptoticallyLinearEstimator P θMLE θStar X_rv
      (fun x ↦ (fisherInfoMatrix μ p θStar)⁻¹.toEuclideanLin (fisherScore p θStar x))) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ)) • (θMLE n ω - θStar)) atTop id
      (fun _ ↦ P) (multivariateGaussian 0 (mleAVar μ p θStar)) := by
  have hcov : (fisherInfoMatrix μ p θStar)⁻¹ * fisherInfoMatrix μ p θStar *
      (fisherInfoMatrix μ p θStar)⁻¹ᵀ = mleAVar μ p θStar := by
    rw [Matrix.transpose_nonsing_inv (fisherInfoMatrix μ p θStar),
      (fisherInfoMatrix_isSymm μ p θStar).eq, matrix_inv_mul hR2, one_mul, mleAVar_def]
  rw [← hcov]
  exact tendstoInDistribution_of_isAsymptoticallyLinearEstimator hp hθStar
    (fisherInfoMatrix μ p θStar)⁻¹ (fisherInfoMatrix μ p θStar) (fisherScore p θStar)
    hMeas hLp hMean (fun j k ↦ rfl) hX_indep hX_law hR5

private lemma partialDeriv_mul {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} (hf₁ : DifferentiableAt ℝ f₁ θ)
    (hf₂ : DifferentiableAt ℝ f₂ θ) (k : Fin d) :
    partialDeriv k (fun ϑ ↦ f₁ ϑ * f₂ ϑ) θ =
      f₁ θ * partialDeriv k f₂ θ + partialDeriv k f₁ θ * f₂ θ := by
  rw [partialDeriv_def, fderiv_fun_mul hf₁ hf₂]
  simp only [add_apply, smul_apply, smul_eq_mul, ← partialDeriv_def]; ring

private lemma partialDeriv_log {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f θ) (hf0 : f θ ≠ 0) (k : Fin d) :
    partialDeriv k (fun ϑ ↦ Real.log (f ϑ)) θ = (f θ)⁻¹ * partialDeriv k f θ := by
  rw [partialDeriv_def, (hf.hasFDerivAt.log hf0).fderiv]
  simp only [smul_apply, smul_eq_mul, ← partialDeriv_def]

/-- **Lemma.** Under Regularity Condition `R3`,
`G(θ*)_{jk} = E_{θ*}(∂_{θ_j} log p_{θ*}, ∂_{θ_k} log p_{θ*})`. -/
theorem GMatrix_eq_dirichletForm [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θStar : EuclideanSpace ℝ (Fin d)}
    (hθStar : θStar ∈ interior Θ) {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y)
    {domL : Set (X → ℝ)} {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
    {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)} {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hAdj : IsAdjointPair μ domL L domLStar LStar)
    (hL_meas : ∀ q ∈ domL, AEStronglyMeasurable (L q) μ) (hpDom : ∀ ϑ ∈ Θ, p ϑ ∈ domL)
    (huY : ∀ z, (p θStar z)⁻¹ • L (p θStar) z ∈ Y) (hConcave : ∀ z, ConcaveOn ℝ Y (h z))
    (hDiff : ∀ z, ∀ y ∈ Y, DifferentiableAt ℝ (h z) y)
    (hyGradDiff : ∀ z, DifferentiableAt ℝ (yGrad h z) ((p θStar z)⁻¹ • L (p θStar) z))
    (hH_meas : AEStronglyMeasurable (fun z ↦ yHess h z ((p θStar z)⁻¹ • L (p θStar) z)) μ)
    (hFisherDom : ∀ ϑ ∈ Θ, ∀ j : Fin d,
      (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ) ∈
        domSteinOp μ p domL L domLStar LStar h ϑ)
    (hp_diff : ∀ x, DifferentiableAt ℝ (fun ϑ ↦ p ϑ x) θStar)
    (hA_diff : ∀ j : Fin d, ∀ x, DifferentiableAt ℝ (fun ϑ ↦ steinOp L LStar h p ϑ
      (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ) x) θStar)
    (hG_int : ∀ j k : Fin d, Integrable (fun x ↦ p θStar x * partialDeriv k (fun ϑ ↦
      steinOp L LStar h p ϑ (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ) x) θStar) μ)
    (hR3 : HasDifferentiationUnderIntegralAt μ L LStar h p θStar) (j k : Fin d) :
    GMatrix μ L LStar h p θStar j k = dirichletForm μ L h p θStar
      (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) θStar)
      (fun z ↦ partialDeriv k (fun η ↦ Real.log (p η z)) θStar) := by
  have hθStar_mem : θStar ∈ Θ := interior_subset hθStar
  have hprob := isProbabilityMeasure_modelMeasure_of_isParametricDensityModel hp hθStar_mem
  let A : EuclideanSpace ℝ (Fin d) → X → ℝ := fun ϑ x ↦
    steinOp L LStar h p ϑ (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ) x
  have hpt : ∀ x, partialDeriv k (fun ϑ ↦ p ϑ x * A ϑ x) θStar =
      p θStar x * partialDeriv k (fun ϑ ↦ A ϑ x) θStar +
      p θStar x * (partialDeriv k (fun ϑ ↦ Real.log (p ϑ x)) θStar * A θStar x) := fun x ↦ by
    rw [partialDeriv_mul (hp_diff x) (hA_diff j x) k,
      partialDeriv_log (hp_diff x) (hp.pos hθStar_mem x).ne' k]
    have hp0 : p θStar x ≠ 0 := (hp.pos hθStar_mem x).ne'
    field_simp [hp0]; ring
  have hint_prod : Integrable (fun x ↦
      p θStar x * (partialDeriv k (fun ϑ ↦ Real.log (p ϑ x)) θStar * A θStar x)) μ :=
    densityExpect_mul_of_memLp (hp.measurable hθStar_mem) (hp.pos hθStar_mem)
      (hFisherDom θStar hθStar_mem k).1 (memLp_steinOp (hFisherDom θStar hθStar_mem j))
  have hLHS : (∫ x, partialDeriv k (fun ϑ ↦ p ϑ x * A ϑ x) θStar ∂μ) =
      GMatrix μ L LStar h p θStar j k + densityExpect μ (p θStar)
        (fun x ↦ partialDeriv k (fun ϑ ↦ Real.log (p ϑ x)) θStar * A θStar x) := by
    simp_rw [hpt]; rw [integral_add (hG_int j k) hint_prod]; rfl
  have hEvZero : (fun ϑ ↦ densityExpect μ (p ϑ) (A ϑ)) =ᶠ[𝓝 θStar] 0 := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hθStar] with ϑ hϑ
    exact densityExpect_steinOp_eq_zero hp hAdj hϑ (hpDom ϑ hϑ) (hFisherDom ϑ hϑ j)
  have hRHS : partialDeriv k (fun ϑ ↦ densityExpect μ (p ϑ) (A ϑ)) θStar = 0 := by
    rw [partialDeriv_def, hEvZero.fderiv_eq]; simp
  have hR3' := (hR3 j k).symm.trans hLHS
  rw [hRHS] at hR3'
  rw [dirichletForm_eq_neg_densityExpect_steinOp_left hp hθStar_mem hY hL hLStar hAdj hL_meas
    (hpDom θStar hθStar_mem) huY hConcave hDiff hyGradDiff hH_meas
    (hFisherDom θStar hθStar_mem j) (hFisherDom θStar hθStar_mem k)]
  linarith

/-- Symmetry of `G(θ*)` under `R3`. -/
theorem GMatrix_isSymm [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θStar : EuclideanSpace ℝ (Fin d)}
    (hθStar : θStar ∈ interior Θ) {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y)
    {domL : Set (X → ℝ)} {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
    {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)} {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hAdj : IsAdjointPair μ domL L domLStar LStar)
    (hL_meas : ∀ q ∈ domL, AEStronglyMeasurable (L q) μ) (hpDom : ∀ ϑ ∈ Θ, p ϑ ∈ domL)
    (huY : ∀ z, (p θStar z)⁻¹ • L (p θStar) z ∈ Y) (hConcave : ∀ z, ConcaveOn ℝ Y (h z))
    (hDiff : ∀ z, ∀ y ∈ Y, DifferentiableAt ℝ (h z) y)
    (hyGradDiff : ∀ z, DifferentiableAt ℝ (yGrad h z) ((p θStar z)⁻¹ • L (p θStar) z))
    (hH_meas : AEStronglyMeasurable (fun z ↦ yHess h z ((p θStar z)⁻¹ • L (p θStar) z)) μ)
    (hFisherDom : ∀ ϑ ∈ Θ, ∀ j : Fin d,
      (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ) ∈
        domSteinOp μ p domL L domLStar LStar h ϑ)
    (hp_diff : ∀ x, DifferentiableAt ℝ (fun ϑ ↦ p ϑ x) θStar)
    (hA_diff : ∀ j : Fin d, ∀ x, DifferentiableAt ℝ (fun ϑ ↦ steinOp L LStar h p ϑ
      (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ) x) θStar)
    (hG_int : ∀ j k : Fin d, Integrable (fun x ↦ p θStar x * partialDeriv k (fun ϑ ↦
      steinOp L LStar h p ϑ (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ) x) θStar) μ)
    (hR3 : HasDifferentiationUnderIntegralAt μ L LStar h p θStar) :
    (GMatrix μ L LStar h p θStar).IsSymm := by
  ext j k
  rw [Matrix.transpose_apply,
    GMatrix_eq_dirichletForm hp hθStar hY hL hLStar hAdj hL_meas hpDom huY hConcave hDiff
      hyGradDiff hH_meas hFisherDom hp_diff hA_diff hG_int hR3 k j,
    GMatrix_eq_dirichletForm hp hθStar hY hL hLStar hAdj hL_meas hpDom huY hConcave hDiff
      hyGradDiff hH_meas hFisherDom hp_diff hA_diff hG_int hR3 j k,
    dirichletForm_symm μ hY L h p θStar _ _ huY hDiff hyGradDiff]

/-- Orthogonal residual `u_{θ*, j}(x) = ∑_k (G(θ*) I(θ*)⁻¹)_{jk} ψ_k(x) - ∂_{θ_j} log p_{θ*}(x)`
from Appendix B.3. -/
def uResidual [MeasurableSpace X] (μ : Measure X) (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θStar : EuclideanSpace ℝ (Fin d))
    (ψ : Fin d → X → ℝ) (j : Fin d) (x : X) : ℝ :=
  (∑ k : Fin d, (GMatrix μ L LStar h p θStar * (fisherInfoMatrix μ p θStar)⁻¹) j k * ψ k x) -
    partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θStar

theorem uResidual_def [MeasurableSpace X] (μ : Measure X)
    (L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m)))
    (LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)) (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θStar : EuclideanSpace ℝ (Fin d))
    (ψ : Fin d → X → ℝ) (j : Fin d) (x : X) :
    uResidual μ L LStar h p θStar ψ j x =
      (∑ k : Fin d, (GMatrix μ L LStar h p θStar * (fisherInfoMatrix μ p θStar)⁻¹) j k * ψ k x) -
        partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θStar := rfl

private lemma domSteinOp.finset_sum_mem [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y) {domL : Set (X → ℝ)}
    {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))} {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)} {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hL_meas : ∀ q ∈ domL, AEStronglyMeasurable (L q) μ) (hpθ : p θ ∈ domL)
    (huY : ∀ z, (p θ z)⁻¹ • L (p θ) z ∈ Y) (hConcave : ∀ z, ConcaveOn ℝ Y (h z))
    (hDiff : ∀ z, ∀ y ∈ Y, DifferentiableAt ℝ (h z) y)
    (hyGradDiff : ∀ z, DifferentiableAt ℝ (yGrad h z) ((p θ z)⁻¹ • L (p θ) z))
    (hH_meas : AEStronglyMeasurable (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)) μ)
    {ι : Type*} (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, f i ∈ domSteinOp μ p domL L domLStar LStar h θ) :
    (fun z ↦ ∑ i ∈ s, f i z) ∈ domSteinOp μ p domL L domLStar LStar h θ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun z : X ↦ ∑ _i ∈ (∅ : Finset ι), f _i z) = 0 := funext fun _ ↦ Finset.sum_empty
    rw [h0]; exact domSteinOp.zero_mem hp hθ hL hLStar hpθ
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact domSteinOp.add_mem_of_concaveOn hp hθ hY hL hLStar hL_meas hpθ huY hConcave hDiff
      hyGradDiff hH_meas (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma steinOp_finset_sum [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y) {domL : Set (X → ℝ)}
    {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))} {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)} {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hL_meas : ∀ q ∈ domL, AEStronglyMeasurable (L q) μ) (hpθ : p θ ∈ domL)
    (huY : ∀ z, (p θ z)⁻¹ • L (p θ) z ∈ Y) (hConcave : ∀ z, ConcaveOn ℝ Y (h z))
    (hDiff : ∀ z, ∀ y ∈ Y, DifferentiableAt ℝ (h z) y)
    (hyGradDiff : ∀ z, DifferentiableAt ℝ (yGrad h z) ((p θ z)⁻¹ • L (p θ) z))
    (hH_meas : AEStronglyMeasurable (fun z ↦ yHess h z ((p θ z)⁻¹ • L (p θ) z)) μ)
    {ι : Type*} (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, f i ∈ domSteinOp μ p domL L domLStar LStar h θ) (x : X) :
    steinOp L LStar h p θ (fun z ↦ ∑ i ∈ s, f i z) x = ∑ i ∈ s, steinOp L LStar h p θ (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [steinOp_const hL hLStar hpθ 0 x]
  | insert a s ha ih =>
    have hsum_dom := domSteinOp.finset_sum_mem hp hθ hY hL hLStar hL_meas hpθ huY hConcave hDiff
      hyGradDiff hH_meas s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [steinOp_add hL hLStar (hf a (Finset.mem_insert_self a s)).2.1 hsum_dom.2.1
      (hf a (Finset.mem_insert_self a s)).2.2.1 hsum_dom.2.2.1 x,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

theorem uResidual_mem_domSteinOp [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ Θ)
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y) {domL : Set (X → ℝ)}
    {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))} {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)} {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hL_meas : ∀ q ∈ domL, AEStronglyMeasurable (L q) μ) (hpθ : p θStar ∈ domL)
    (huY : ∀ z, (p θStar z)⁻¹ • L (p θStar) z ∈ Y) (hConcave : ∀ z, ConcaveOn ℝ Y (h z))
    (hDiff : ∀ z, ∀ y ∈ Y, DifferentiableAt ℝ (h z) y)
    (hyGradDiff : ∀ z, DifferentiableAt ℝ (yGrad h z) ((p θStar z)⁻¹ • L (p θStar) z))
    (hH_meas : AEStronglyMeasurable (fun z ↦ yHess h z ((p θStar z)⁻¹ • L (p θStar) z)) μ)
    {ψ : Fin d → X → ℝ} (hψ : ∀ k : Fin d, IsSteinScore μ p domL L domLStar LStar h θStar k (ψ k))
    {j : Fin d}
    (hFisherDom : (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) θStar) ∈
      domSteinOp μ p domL L domLStar LStar h θStar) :
    uResidual μ L LStar h p θStar ψ j ∈ domSteinOp μ p domL L domLStar LStar h θStar := by
  refine domSteinOp.sub_mem_of_concaveOn hp hθStar hY hL hLStar hL_meas hpθ huY hConcave hDiff
    hyGradDiff hH_meas ?_ hFisherDom
  exact domSteinOp.finset_sum_mem hp hθStar hY hL hLStar hL_meas hpθ huY hConcave hDiff
    hyGradDiff hH_meas Finset.univ fun k _ ↦ domSteinOp.smul_mem hL hLStar _ (hψ k).mem_domSteinOp

/-- `E_{θ*}`-orthogonality of `u_{θ*, j}` to the Fisher score `∂_{θ_l} log p_{θ*}`
(Appendix B.3). -/
theorem dirichletForm_uResidual_fisherScore_eq_zero [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θStar : EuclideanSpace ℝ (Fin d)}
    (hθStar : θStar ∈ interior Θ) {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y)
    {domL : Set (X → ℝ)} {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
    {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)} {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hAdj : IsAdjointPair μ domL L domLStar LStar)
    (hL_meas : ∀ q ∈ domL, AEStronglyMeasurable (L q) μ) (hpDom : ∀ ϑ ∈ Θ, p ϑ ∈ domL)
    (huY : ∀ z, (p θStar z)⁻¹ • L (p θStar) z ∈ Y) (hConcave : ∀ z, ConcaveOn ℝ Y (h z))
    (hDiff : ∀ z, ∀ y ∈ Y, DifferentiableAt ℝ (h z) y)
    (hyGradDiff : ∀ z, DifferentiableAt ℝ (yGrad h z) ((p θStar z)⁻¹ • L (p θStar) z))
    (hH_meas : AEStronglyMeasurable (fun z ↦ yHess h z ((p θStar z)⁻¹ • L (p θStar) z)) μ)
    (hFisherDom : ∀ ϑ ∈ Θ, ∀ k : Fin d,
      (fun z ↦ partialDeriv k (fun η ↦ Real.log (p η z)) ϑ) ∈
        domSteinOp μ p domL L domLStar LStar h ϑ)
    (hp_diff : ∀ x, DifferentiableAt ℝ (fun ϑ ↦ p ϑ x) θStar)
    (hA_diff : ∀ k : Fin d, ∀ x, DifferentiableAt ℝ (fun ϑ ↦ steinOp L LStar h p ϑ
      (fun z ↦ partialDeriv k (fun η ↦ Real.log (p η z)) ϑ) x) θStar)
    (hG_int : ∀ a b : Fin d, Integrable (fun x ↦ p θStar x * partialDeriv b (fun ϑ ↦
      steinOp L LStar h p ϑ (fun z ↦ partialDeriv a (fun η ↦ Real.log (p η z)) ϑ) x) θStar) μ)
    (hR3 : HasDifferentiationUnderIntegralAt μ L LStar h p θStar)
    (hR2 : IsUnit (fisherInfoMatrix μ p θStar))
    {ψ : Fin d → X → ℝ} (hψ : ∀ k : Fin d, IsSteinScore μ p domL L domLStar LStar h θStar k (ψ k))
    (j l : Fin d) :
    dirichletForm μ L h p θStar (uResidual μ L LStar h p θStar ψ j)
      (fun z ↦ partialDeriv l (fun η ↦ Real.log (p η z)) θStar) = 0 := by
  have hθStar_mem : θStar ∈ Θ := interior_subset hθStar
  have hpθ : p θStar ∈ domL := hpDom θStar hθStar_mem
  let M := GMatrix μ L LStar h p θStar * (fisherInfoMatrix μ p θStar)⁻¹
  let f : Fin d → X → ℝ := fun a z ↦ partialDeriv a (fun η ↦ Real.log (p η z)) θStar
  have hsum_dom : (fun z ↦ ∑ k : Fin d, M j k * ψ k z) ∈
      domSteinOp μ p domL L domLStar LStar h θStar :=
    domSteinOp.finset_sum_mem hp hθStar_mem hY hL hLStar hL_meas hpθ huY hConcave hDiff
      hyGradDiff hH_meas Finset.univ fun k _ ↦ domSteinOp.smul_mem hL hLStar _ (hψ k).mem_domSteinOp
  have hint₁ := integrable_mul_inner_yHess_steinDiff_of_mem_domSteinOp hp hθStar_mem hY hL hLStar
    hL_meas hpθ huY hConcave hDiff hyGradDiff hH_meas hsum_dom (hFisherDom θStar hθStar_mem l)
  have hint₂ := integrable_mul_inner_yHess_steinDiff_of_mem_domSteinOp hp hθStar_mem hY hL hLStar
    hL_meas hpθ huY hConcave hDiff hyGradDiff hH_meas
    (hFisherDom θStar hθStar_mem j) (hFisherDom θStar hθStar_mem l)
  have hDF_sum : ∀ (s : Finset (Fin d)),
      dirichletForm μ L h p θStar (fun z ↦ ∑ k ∈ s, M j k * ψ k z) (f l) =
      ∑ k ∈ s, M j k * dirichletForm μ L h p θStar (ψ k) (f l) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [dirichletForm_const_left μ hL h hpθ 0 (f l)]
    | insert a s ha ih =>
      have hs_dom : (fun z ↦ ∑ k ∈ s, M j k * ψ k z) ∈
          domSteinOp μ p domL L domLStar LStar h θStar :=
        domSteinOp.finset_sum_mem hp hθStar_mem hY hL hLStar hL_meas hpθ huY hConcave hDiff
          hyGradDiff hH_meas s fun k _ ↦ domSteinOp.smul_mem hL hLStar _ (hψ k).mem_domSteinOp
      have ha_dom := domSteinOp.smul_mem hL hLStar (M j a) (hψ a).mem_domSteinOp
      simp_rw [Finset.sum_insert ha]
      rw [dirichletForm_add_left μ hL h p θStar ha_dom.2.1 hs_dom.2.1
        (integrable_mul_inner_yHess_steinDiff_of_mem_domSteinOp hp hθStar_mem hY hL hLStar
          hL_meas hpθ huY hConcave hDiff hyGradDiff hH_meas ha_dom (hFisherDom θStar hθStar_mem l))
        (integrable_mul_inner_yHess_steinDiff_of_mem_domSteinOp hp hθStar_mem hY hL hLStar
          hL_meas hpθ huY hConcave hDiff hyGradDiff hH_meas hs_dom (hFisherDom θStar hθStar_mem l)),
        dirichletForm_smul_left μ hL h p θStar (M j a) (hψ a).mem_domSteinOp.2.1 (f l), ih]
  have hψ_f : ∀ k : Fin d,
      dirichletForm μ L h p θStar (ψ k) (f l) = fisherInfoMatrix μ p θStar k l := fun k ↦ by
    rw [dirichletForm_eq_neg_densityExpect_steinOp_left hp hθStar_mem hY hL hLStar hAdj hL_meas hpθ
      huY hConcave hDiff hyGradDiff hH_meas (hψ k).mem_domSteinOp (hFisherDom θStar hθStar_mem l)]
    have hae : (fun x ↦ p θStar x * (f l x * steinOp L LStar h p θStar (ψ k) x)) =ᵐ[μ]
        fun x ↦ -(p θStar x * (f k x * f l x)) := by
      filter_upwards [(hψ k).steinOp_ae_eq] with x hx; dsimp only [f]; rw [hx]; ring
    rw [densityExpect_def, integral_congr_ae hae, integral_neg, neg_neg]; rfl
  have hG_eq := GMatrix_eq_dirichletForm hp hθStar hY hL hLStar hAdj hL_meas hpDom huY hConcave
    hDiff hyGradDiff hH_meas hFisherDom hp_diff hA_diff hG_int hR3 j l
  change dirichletForm μ L h p θStar (fun z ↦ (∑ k : Fin d, M j k * ψ k z) - f j z) (f l) = 0
  rw [dirichletForm_sub_left μ hL h p θStar hsum_dom.2.1 (hFisherDom θStar hθStar_mem j).2.1
    hint₁ hint₂, hDF_sum Finset.univ]
  simp_rw [hψ_f, ← hG_eq]
  have hmul : (∑ k : Fin d, M j k * fisherInfoMatrix μ p θStar k l) =
      GMatrix μ L LStar h p θStar j l := by
    change (M * fisherInfoMatrix μ p θStar) j l = GMatrix μ L LStar h p θStar j l
    dsimp only [M]; rw [Matrix.mul_assoc, matrix_inv_mul hR2, Matrix.mul_one]
  rw [hmul, sub_self]

/-- **Lemma.** Under Regularity Conditions `R1`--`R3`,
`AVar[θ̂] - AVar[θ̂_MLE] = G(θ*)⁻¹ E_{θ*}[A_{θ*} u_{θ*}(X) (A_{θ*} u_{θ*}(X))ᵀ] G(θ*)⁻¹`. -/
theorem asymptoticVarianceGap_eq [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θStar : EuclideanSpace ℝ (Fin d)}
    (hθStar : θStar ∈ interior Θ) {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y)
    {domL : Set (X → ℝ)} {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
    {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)} {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hAdj : IsAdjointPair μ domL L domLStar LStar)
    (hL_meas : ∀ q ∈ domL, AEStronglyMeasurable (L q) μ) (hpDom : ∀ ϑ ∈ Θ, p ϑ ∈ domL)
    (huY : ∀ z, (p θStar z)⁻¹ • L (p θStar) z ∈ Y) (hConcave : ∀ z, ConcaveOn ℝ Y (h z))
    (hDiff : ∀ z, ∀ y ∈ Y, DifferentiableAt ℝ (h z) y)
    (hyGradDiff : ∀ z, DifferentiableAt ℝ (yGrad h z) ((p θStar z)⁻¹ • L (p θStar) z))
    (hH_meas : AEStronglyMeasurable (fun z ↦ yHess h z ((p θStar z)⁻¹ • L (p θStar) z)) μ)
    (hFisherDom : ∀ ϑ ∈ Θ, ∀ j : Fin d,
      (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ) ∈
        domSteinOp μ p domL L domLStar LStar h ϑ)
    (hp_diff : ∀ x, DifferentiableAt ℝ (fun ϑ ↦ p ϑ x) θStar)
    (hA_diff : ∀ j : Fin d, ∀ x, DifferentiableAt ℝ (fun ϑ ↦ steinOp L LStar h p ϑ
      (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ) x) θStar)
    (hG_int : ∀ j k : Fin d, Integrable (fun x ↦ p θStar x * partialDeriv k (fun ϑ ↦
      steinOp L LStar h p ϑ (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ) x) θStar) μ)
    (hR3 : HasDifferentiationUnderIntegralAt μ L LStar h p θStar)
    (hR1 : IsUnit (GMatrix μ L LStar h p θStar))
    (hR2 : IsUnit (fisherInfoMatrix μ p θStar))
    {ψ : Fin d → X → ℝ} (hψ : ∀ k : Fin d, IsSteinScore μ p domL L domLStar LStar h θStar k (ψ k)) :
    estimatorAVar μ L LStar h p θStar - mleAVar μ p θStar =
      (GMatrix μ L LStar h p θStar)⁻¹ *
        (Matrix.of fun j k ↦ densityExpect μ (p θStar) fun x ↦
          steinOp L LStar h p θStar (uResidual μ L LStar h p θStar ψ j) x *
          steinOp L LStar h p θStar (uResidual μ L LStar h p θStar ψ k) x) *
        (GMatrix μ L LStar h p θStar)⁻¹ := by
  have hθStar_mem : θStar ∈ Θ := interior_subset hθStar
  have hpθ : p θStar ∈ domL := hpDom θStar hθStar_mem
  let G := GMatrix μ L LStar h p θStar
  let I := fisherInfoMatrix μ p θStar
  let Sigma := scoreOpCovMatrix μ L LStar h p θStar
  let M := G * I⁻¹
  let f : Fin d → X → ℝ := fun a x ↦ partialDeriv a (fun η ↦ Real.log (p η x)) θStar
  let g : Fin d → X → ℝ := fun a x ↦ steinOp L LStar h p θStar (f a) x
  let T : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun j k ↦ densityExpect μ (p θStar) fun x ↦
    steinOp L LStar h p θStar (uResidual μ L LStar h p θStar ψ j) x *
    steinOp L LStar h p θStar (uResidual μ L LStar h p θStar ψ k) x
  have hf_Lp : ∀ a, MemLp (f a) 2 (modelMeasure μ (p θStar)) :=
    fun a ↦ (hFisherDom θStar hθStar_mem a).1
  have hg_Lp : ∀ a, MemLp (g a) 2 (modelMeasure μ (p θStar)) :=
    fun a ↦ memLp_steinOp (hFisherDom θStar hθStar_mem a)
  have hAu_ae : ∀ a : Fin d,
      steinOp L LStar h p θStar (uResidual μ L LStar h p θStar ψ a) =ᵐ[μ]
        fun x ↦ -(∑ k : Fin d, M a k * f k x) - g a x := by
    intro a
    have hsum_dom := domSteinOp.finset_sum_mem hp hθStar_mem hY hL hLStar hL_meas hpθ huY
      hConcave hDiff hyGradDiff hH_meas Finset.univ fun k _ ↦
        domSteinOp.smul_mem hL hLStar (M a k) (hψ k).mem_domSteinOp
    have hae_sum : (fun x ↦ ∑ k : Fin d, steinOp L LStar h p θStar
        (fun z ↦ M a k * ψ k z) x) =ᵐ[μ] fun x ↦ ∑ k : Fin d, M a k * (-f k x) := by
      filter_upwards [ae_all_iff.mpr fun k ↦ (hψ k).steinOp_ae_eq] with x hx
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [steinOp_smul hL hLStar (M a k) (hψ k).mem_domSteinOp.2.1
        (hψ k).mem_domSteinOp.2.2.1 x, hx k]
    filter_upwards [hae_sum] with x hx
    change steinOp L LStar h p θStar (fun z ↦ (∑ k : Fin d, M a k * ψ k z) - f a z) x =
      -(∑ k : Fin d, M a k * f k x) - g a x
    rw [steinOp_sub hL hLStar hsum_dom.2.1 (hFisherDom θStar hθStar_mem a).2.1
      hsum_dom.2.2.1 (hFisherDom θStar hθStar_mem a).2.2.1 x,
      steinOp_finset_sum hp hθStar_mem hY hL hLStar hL_meas hpθ huY hConcave hDiff hyGradDiff
        hH_meas Finset.univ (fun k _ ↦ domSteinOp.smul_mem hL hLStar _ (hψ k).mem_domSteinOp) x,
      hx]
    simp only [mul_neg, Finset.sum_neg_distrib]; rfl
  have hfg_G : ∀ a b : Fin d, densityExpect μ (p θStar) (fun x ↦ f a x * g b x) = -G b a := by
    intro a b
    have hG := GMatrix_eq_dirichletForm hp hθStar hY hL hLStar hAdj hL_meas hpDom huY hConcave
      hDiff hyGradDiff hH_meas hFisherDom hp_diff hA_diff hG_int hR3 b a
    rw [dirichletForm_eq_neg_densityExpect_steinOp_left hp hθStar_mem hY hL hLStar hAdj hL_meas hpθ
      huY hConcave hDiff hyGradDiff hH_meas (hFisherDom θStar hθStar_mem b)
      (hFisherDom θStar hθStar_mem a)] at hG
    exact neg_eq_iff_eq_neg.mp hG.symm
  have hT_eq : T = M * I * Mᵀ - M * Gᵀ - G * Mᵀ + Sigma := by
    ext a b
    have hint_ff : ∀ k l, Integrable (fun x ↦ p θStar x * (M a k * f k x * (M b l * f l x))) μ :=
      fun k l ↦ (densityExpect_mul_of_memLp (hp.measurable hθStar_mem) (hp.pos hθStar_mem)
        (hf_Lp k) (hf_Lp l)).const_mul (M a k * M b l) |>.congr
        (Eventually.of_forall fun x ↦ by ring)
    have hint_fg : ∀ k, Integrable (fun x ↦ p θStar x * (M a k * f k x * g b x)) μ :=
      fun k ↦ (densityExpect_mul_of_memLp (hp.measurable hθStar_mem) (hp.pos hθStar_mem)
        (hf_Lp k) (hg_Lp b)).const_mul (M a k) |>.congr
        (Eventually.of_forall fun x ↦ by ring)
    have hint_gf : ∀ l, Integrable (fun x ↦ p θStar x * (g a x * (M b l * f l x))) μ :=
      fun l ↦ (densityExpect_mul_of_memLp (hp.measurable hθStar_mem) (hp.pos hθStar_mem)
        (hg_Lp a) (hf_Lp l)).const_mul (M b l) |>.congr
        (Eventually.of_forall fun x ↦ by ring)
    have hint_gg : Integrable (fun x ↦ p θStar x * (g a x * g b x)) μ :=
      densityExpect_mul_of_memLp (hp.measurable hθStar_mem) (hp.pos hθStar_mem)
        (hg_Lp a) (hg_Lp b)
    have hprod_ae : (fun x ↦ p θStar x *
        (steinOp L LStar h p θStar (uResidual μ L LStar h p θStar ψ a) x *
         steinOp L LStar h p θStar (uResidual μ L LStar h p θStar ψ b) x)) =ᵐ[μ]
        fun x ↦ (∑ k : Fin d, ∑ l : Fin d, p θStar x * (M a k * f k x * (M b l * f l x))) +
          (∑ k : Fin d, p θStar x * (M a k * f k x * g b x)) +
          (∑ l : Fin d, p θStar x * (g a x * (M b l * f l x))) +
          p θStar x * (g a x * g b x) := by
      filter_upwards [hAu_ae a, hAu_ae b] with x hxa hxb
      rw [hxa, hxb]
      simp_rw [sub_mul, mul_sub, neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum]; ring
    have h1 : Integrable (fun x ↦ ∑ k : Fin d, ∑ l : Fin d,
        p θStar x * (M a k * f k x * (M b l * f l x))) μ :=
      integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_ff k l
    have h2 : Integrable (fun x ↦ ∑ k : Fin d, p θStar x * (M a k * f k x * g b x)) μ :=
      integrable_finsetSum _ fun k _ ↦ hint_fg k
    have h3 : Integrable (fun x ↦ ∑ l : Fin d, p θStar x * (g a x * (M b l * f l x))) μ :=
      integrable_finsetSum _ fun l _ ↦ hint_gf l
    have h12 : Integrable (fun x ↦
        (∑ k : Fin d, ∑ l : Fin d, p θStar x * (M a k * f k x * (M b l * f l x))) +
        (∑ k : Fin d, p θStar x * (M a k * f k x * g b x))) μ := h1.add h2
    have h123 : Integrable (fun x ↦
        ((∑ k : Fin d, ∑ l : Fin d, p θStar x * (M a k * f k x * (M b l * f l x))) +
        (∑ k : Fin d, p θStar x * (M a k * f k x * g b x))) +
        (∑ l : Fin d, p θStar x * (g a x * (M b l * f l x)))) μ := h12.add h3
    have hT_ab : T a b = (∑ k : Fin d, ∑ l : Fin d, M a k * I k l * M b l) +
        (∑ k : Fin d, M a k * (-G b k)) + (∑ l : Fin d, (-G a l) * M b l) + Sigma a b := by
      change densityExpect μ (p θStar) _ = _
      rw [densityExpect_def, integral_congr_ae hprod_ae]
      change (∫ x, (((∑ k : Fin d, ∑ l : Fin d, p θStar x * (M a k * f k x * (M b l * f l x))) +
        (∑ k : Fin d, p θStar x * (M a k * f k x * g b x))) +
        (∑ l : Fin d, p θStar x * (g a x * (M b l * f l x)))) +
        p θStar x * (g a x * g b x) ∂μ) = _
      rw [integral_add h123 hint_gg, integral_add h12 h3, integral_add h1 h2,
        integral_finsetSum _ (fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_ff k l),
        integral_finsetSum _ (fun k _ ↦ hint_fg k),
        integral_finsetSum _ (fun l _ ↦ hint_gf l)]
      congr 1
      · congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [integral_finsetSum _ fun l _ ↦ hint_ff k l]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            have heq : (fun x ↦ p θStar x * (M a k * f k x * (M b l * f l x))) =
                fun x ↦ (M a k * M b l) * (p θStar x * (f k x * f l x)) := funext fun x ↦ by ring
            rw [heq, integral_const_mul]; change (M a k * M b l) * I k l = _; ring
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            have heq : (fun x ↦ p θStar x * (M a k * f k x * g b x)) =
                fun x ↦ M a k * (p θStar x * (f k x * g b x)) := funext fun x ↦ by ring
            rw [heq, integral_const_mul, ← densityExpect_def, hfg_G k b]
        · refine Finset.sum_congr rfl fun l _ ↦ ?_
          have heq : (fun x ↦ p θStar x * (g a x * (M b l * f l x))) =
              fun x ↦ M b l * (p θStar x * (f l x * g a x)) := funext fun x ↦ by ring
          rw [heq, integral_const_mul, ← densityExpect_def, hfg_G l a, mul_comm]
    have hs1 : (∑ k : Fin d, M a k * (-G b k)) = -∑ k : Fin d, M a k * G b k := by
      simp_rw [mul_neg, Finset.sum_neg_distrib]
    have hs2 : (∑ l : Fin d, (-G a l) * M b l) = -∑ l : Fin d, G a l * M b l := by
      simp_rw [neg_mul, Finset.sum_neg_distrib]
    rw [hT_ab, hs1, hs2]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]; abel
  have hGSymm : Gᵀ = G := (GMatrix_isSymm hp hθStar hY hL hLStar hAdj hL_meas hpDom huY hConcave
    hDiff hyGradDiff hH_meas hFisherDom hp_diff hA_diff hG_int hR3).eq
  have hISymm : Iᵀ = I := (fisherInfoMatrix_isSymm μ p θStar).eq
  have hIinvSymm : I⁻¹ᵀ = I⁻¹ := (Matrix.transpose_nonsing_inv I).trans (congrArg Inv.inv hISymm)
  have hM_simp : M * I * Mᵀ - M * Gᵀ - G * Mᵀ + Sigma = Sigma - G * I⁻¹ * G := by
    have h1 : M * I * Mᵀ = G * I⁻¹ * G := by
      calc M * I * Mᵀ = (G * I⁻¹) * I * (I⁻¹ᵀ * Gᵀ) := by simp only [M, Matrix.transpose_mul]
        _ = G * (I⁻¹ * I) * (I⁻¹ * G) := by rw [hIinvSymm, hGSymm]; simp only [Matrix.mul_assoc]
        _ = G * I⁻¹ * G := by rw [matrix_inv_mul hR2, Matrix.mul_one, Matrix.mul_assoc]
    have h2 : M * Gᵀ = G * I⁻¹ * G := by simp only [M, hGSymm]
    have h3 : G * Mᵀ = G * I⁻¹ * G := by
      simp only [M, Matrix.transpose_mul, hIinvSymm, hGSymm, Matrix.mul_assoc]
    rw [h1, h2, h3]; abel
  rw [estimatorAVar_def, mleAVar_def]
  change G⁻¹ * Sigma * G⁻¹ - I⁻¹ = G⁻¹ * T * G⁻¹
  rw [hT_eq, hM_simp, Matrix.mul_sub, Matrix.sub_mul]
  have hGIG : G⁻¹ * (G * I⁻¹ * G) * G⁻¹ = I⁻¹ := by
    calc G⁻¹ * (G * I⁻¹ * G) * G⁻¹
        = (G⁻¹ * G) * I⁻¹ * (G * G⁻¹) := by simp only [Matrix.mul_assoc]
      _ = I⁻¹ := by rw [matrix_inv_mul hR1, matrix_mul_inv hR1, one_mul, Matrix.mul_one]
  rw [hGIG]

/-- **Theorem.** Under Regularity Conditions `R1`--`R3` and
Assumption `\label{assumption:SteinFormKernel}`, assuming Stein score functions `ψ_1, ..., ψ_d`
exist at `θStar`, `AVar[θ̂] = AVar[θ̂_MLE]` if and only if there exists a nonsingular matrix
`Λ ∈ ℝ^{d × d}` such that `∂_{θ_j} log p_{θ*} = ∑_k Λ_{jk} ψ_k` `μ`-a.e. for all `j : Fin d`. -/
theorem asymptoticEfficiency_iff [MeasurableSpace X] {μ : Measure X}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θStar : EuclideanSpace ℝ (Fin d)}
    (hθStar : θStar ∈ interior Θ) {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y)
    {domL : Set (X → ℝ)} {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
    {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)} {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hLCongr : IsAEEqCongr μ domL L) (hLStarCongr : IsAEEqCongr μ domLStar LStar)
    (hAdj : IsAdjointPair μ domL L domLStar LStar)
    (hL_meas : ∀ q ∈ domL, AEStronglyMeasurable (L q) μ) (hpDom : ∀ ϑ ∈ Θ, p ϑ ∈ domL)
    (huY : ∀ z, (p θStar z)⁻¹ • L (p θStar) z ∈ Y) (hConcave : ∀ z, ConcaveOn ℝ Y (h z))
    (hDiff : ∀ z, ∀ y ∈ Y, DifferentiableAt ℝ (h z) y)
    (hyGradDiff : ∀ z, DifferentiableAt ℝ (yGrad h z) ((p θStar z)⁻¹ • L (p θStar) z))
    (hH_meas : AEStronglyMeasurable (fun z ↦ yHess h z ((p θStar z)⁻¹ • L (p θStar) z)) μ)
    (hKernel : HasSteinFormKernel μ Θ p domL L domLStar LStar h)
    (hFisherDom : ∀ ϑ ∈ Θ, ∀ j : Fin d,
      (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ) ∈
        domSteinOp μ p domL L domLStar LStar h ϑ)
    (hp_diff : ∀ x, DifferentiableAt ℝ (fun ϑ ↦ p ϑ x) θStar)
    (hA_diff : ∀ j : Fin d, ∀ x, DifferentiableAt ℝ (fun ϑ ↦ steinOp L LStar h p ϑ
      (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ) x) θStar)
    (hG_int : ∀ j k : Fin d, Integrable (fun x ↦ p θStar x * partialDeriv k (fun ϑ ↦
      steinOp L LStar h p ϑ (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ) x) θStar) μ)
    (hR3 : HasDifferentiationUnderIntegralAt μ L LStar h p θStar)
    (hR1 : IsUnit (GMatrix μ L LStar h p θStar))
    (hR2 : IsUnit (fisherInfoMatrix μ p θStar))
    {ψ : Fin d → X → ℝ} (hψ : ∀ k : Fin d, IsSteinScore μ p domL L domLStar LStar h θStar k (ψ k)) :
    estimatorAVar μ L LStar h p θStar = mleAVar μ p θStar ↔
      ∃ Λ : Matrix (Fin d) (Fin d) ℝ, IsUnit Λ ∧
        ∀ j : Fin d, (fun x ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θStar) =ᵐ[μ]
          fun x ↦ ∑ k : Fin d, Λ j k * ψ k x := by
  have hθStar_mem : θStar ∈ Θ := interior_subset hθStar
  have hpθ : p θStar ∈ domL := hpDom θStar hθStar_mem
  have hprob := isProbabilityMeasure_modelMeasure_of_isParametricDensityModel hp hθStar_mem
  let G := GMatrix μ L LStar h p θStar
  let I := fisherInfoMatrix μ p θStar
  let Sigma := scoreOpCovMatrix μ L LStar h p θStar
  let f : Fin d → X → ℝ := fun a x ↦ partialDeriv a (fun η ↦ Real.log (p η x)) θStar
  constructor
  · intro hEff
    refine ⟨G * I⁻¹, hR1.mul (matrix_isUnit_inv hR2), fun j ↦ ?_⟩
    let T : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b ↦ densityExpect μ (p θStar) fun x ↦
      steinOp L LStar h p θStar (uResidual μ L LStar h p θStar ψ a) x *
      steinOp L LStar h p θStar (uResidual μ L LStar h p θStar ψ b) x
    have hGap := asymptoticVarianceGap_eq hp hθStar hY hL hLStar hAdj hL_meas hpDom huY
      hConcave hDiff hyGradDiff hH_meas hFisherDom hp_diff hA_diff hG_int hR3 hR1 hR2 hψ
    have hGTG0 : G⁻¹ * T * G⁻¹ = 0 := by rw [← hGap, hEff, sub_self]
    have hTjj : T j j = 0 := by
      have hT0 : T = 0 := by
        calc T = (G * G⁻¹) * T * (G⁻¹ * G) := by
              rw [matrix_mul_inv hR1, matrix_inv_mul hR1, one_mul, Matrix.mul_one]
          _ = G * (G⁻¹ * T * G⁻¹) * G := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hGTG0, Matrix.mul_zero, Matrix.zero_mul]
      rw [hT0]; rfl
    have hu_dom := uResidual_mem_domSteinOp hp hθStar_mem hY hL hLStar hL_meas hpθ huY hConcave
      hDiff hyGradDiff hH_meas hψ (hFisherDom θStar hθStar_mem j)
    have hAu_sq : Integrable (fun x ↦ p θStar x *
        (steinOp L LStar h p θStar (uResidual μ L LStar h p θStar ψ j) x *
         steinOp L LStar h p θStar (uResidual μ L LStar h p θStar ψ j) x)) μ :=
      densityExpect_mul_of_memLp (hp.measurable hθStar_mem) (hp.pos hθStar_mem)
        (memLp_steinOp hu_dom) (memLp_steinOp hu_dom)
    have hAu_ae : steinOp L LStar h p θStar (uResidual μ L LStar h p θStar ψ j) =ᵐ[μ] 0 := by
      have h0 : (fun x ↦ steinOp L LStar h p θStar (uResidual μ L LStar h p θStar ψ j) x *
          steinOp L LStar h p θStar (uResidual μ L LStar h p θStar ψ j) x) =ᵐ[μ] 0 :=
        (densityExpect_eq_zero_iff_of_nonneg (hp.pos hθStar_mem) hAu_sq
          fun x ↦ mul_self_nonneg _).mp hTjj
      exact h0.mono fun x hx ↦ mul_self_eq_zero.mp hx
    obtain ⟨c, hc⟩ := (steinOp_ae_eq_zero_iff_const hp hθStar_mem hY hL hLStar hLCongr hLStarCongr
      hAdj hL_meas hpθ huY hConcave hDiff hyGradDiff hH_meas hKernel hu_dom).mp hAu_ae
    have hc0 : c = 0 := by
      have hEu : densityExpect μ (p θStar) (uResidual μ L LStar h p θStar ψ j) = 0 := by
        have hsum_dom := domSteinOp.finset_sum_mem hp hθStar_mem hY hL hLStar hL_meas hpθ huY
          hConcave hDiff hyGradDiff hH_meas Finset.univ fun k _ ↦
            domSteinOp.smul_mem hL hLStar ((G * I⁻¹) j k) (hψ k).mem_domSteinOp
        have hint₁ := integrable_mul_of_memLp_modelMeasure (hp.measurable hθStar_mem)
          (hp.pos hθStar_mem) hprob hsum_dom.1
        have hint₂ := integrable_mul_of_memLp_modelMeasure (hp.measurable hθStar_mem)
          (hp.pos hθStar_mem) hprob (hFisherDom θStar hθStar_mem j).1
        have hEsum : densityExpect μ (p θStar)
            (fun x ↦ ∑ k : Fin d, (G * I⁻¹) j k * ψ k x) = 0 := by
          rw [densityExpect_def]
          have hpt : (fun x ↦ p θStar x * ∑ k : Fin d, (G * I⁻¹) j k * ψ k x) =
              fun x ↦ ∑ k : Fin d, (G * I⁻¹) j k * (p θStar x * ψ k x) := by
            ext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hpt, integral_finsetSum _ fun k _ ↦ (integrable_mul_of_memLp_modelMeasure
            (hp.measurable hθStar_mem) (hp.pos hθStar_mem) hprob
            (hψ k).mem_domSteinOp.1).const_mul ((G * I⁻¹) j k)]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [integral_const_mul, ← densityExpect_def, (hψ k).densityExpect_eq_zero, mul_zero]
        have hEf : densityExpect μ (p θStar) (f j) = 0 := by
          have hStein := densityExpect_steinOp_eq_zero hp hAdj hθStar_mem hpθ (hψ j).mem_domSteinOp
          have hae : (fun x ↦ p θStar x * f j x) =ᵐ[μ]
              fun x ↦ -(p θStar x * steinOp L LStar h p θStar (ψ j) x) :=
            (hψ j).steinOp_ae_eq.mono fun x hx ↦ by dsimp only [f]; rw [hx]; ring
          rw [densityExpect_def, integral_congr_ae hae, integral_neg, ← densityExpect_def, hStein,
            neg_zero]
        change densityExpect μ (p θStar) (fun x ↦ (∑ k : Fin d, (G * I⁻¹) j k * ψ k x) - f j x) = 0
        rw [densityExpect_sub μ hint₁ hint₂, hEsum, hEf, sub_zero]
      have hEc : densityExpect μ (p θStar) (uResidual μ L LStar h p θStar ψ j) = c := by
        have hmul : (fun x ↦ p θStar x * uResidual μ L LStar h p θStar ψ j x) =ᵐ[μ]
            fun x ↦ c * p θStar x :=
          hc.mono fun x (hx : uResidual μ L LStar h p θStar ψ j x = c) ↦ by
            dsimp only; rw [hx, mul_comm]
        rw [densityExpect_def, integral_congr_ae hmul, integral_const_mul,
          hp.integral_eq_one hθStar_mem, mul_one]
      exact hEc.symm.trans hEu
    filter_upwards [hc] with x (hx : uResidual μ L LStar h p θStar ψ j x = c)
    rw [hc0, uResidual_def, sub_eq_zero] at hx; exact hx.symm
  · rintro ⟨Λ, hΛ, hspan⟩
    have hAf_ae : ∀ a : Fin d, steinOp L LStar h p θStar (f a) =ᵐ[μ]
        fun x ↦ -∑ k : Fin d, Λ a k * f k x := by
      intro a
      have hg_dom := domSteinOp.finset_sum_mem hp hθStar_mem hY hL hLStar hL_meas hpθ huY
        hConcave hDiff hyGradDiff hH_meas Finset.univ fun k _ ↦
          domSteinOp.smul_mem hL hLStar (Λ a k) (hψ k).mem_domSteinOp
      have hcong := steinOp_ae_eq_of_isAEEqCongr hLCongr hLStarCongr h p θStar
        (hFisherDom θStar hθStar_mem a).2.1 hg_dom.2.1
        (hFisherDom θStar hθStar_mem a).2.2.1 hg_dom.2.2.1 (hspan a)
      filter_upwards [hcong, ae_all_iff.mpr fun k ↦ (hψ k).steinOp_ae_eq] with x hcx hψx
      rw [hcx, steinOp_finset_sum hp hθStar_mem hY hL hLStar hL_meas hpθ huY hConcave hDiff
        hyGradDiff hH_meas Finset.univ
        (fun k _ ↦ domSteinOp.smul_mem hL hLStar (Λ a k) (hψ k).mem_domSteinOp) x]
      simp_rw [fun k ↦ steinOp_smul hL hLStar (Λ a k) (hψ k).mem_domSteinOp.2.1
        (hψ k).mem_domSteinOp.2.2.1 x, hψx]
      simp only [mul_neg, Finset.sum_neg_distrib]; rfl
    have hG_eq : G = Λ * I := by
      ext j k
      change GMatrix μ L LStar h p θStar j k = (Λ * I) j k
      rw [GMatrix_eq_dirichletForm hp hθStar hY hL hLStar hAdj hL_meas hpDom huY hConcave
        hDiff hyGradDiff hH_meas hFisherDom hp_diff hA_diff hG_int hR3 j k,
        dirichletForm_eq_neg_densityExpect_steinOp_left hp hθStar_mem hY hL hLStar hAdj hL_meas hpθ
          huY hConcave hDiff hyGradDiff hH_meas (hFisherDom θStar hθStar_mem j)
          (hFisherDom θStar hθStar_mem k)]
      have hprod : (fun x ↦ p θStar x * (f k x * steinOp L LStar h p θStar (f j) x)) =ᵐ[μ]
          fun x ↦ -∑ l : Fin d, Λ j l * (p θStar x * (f l x * f k x)) := by
        filter_upwards [hAf_ae j] with x hx
        rw [hx]; simp only [Finset.mul_sum, mul_neg]; refine congrArg Neg.neg ?_
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      rw [densityExpect_def, integral_congr_ae hprod, integral_neg, neg_neg,
        integral_finsetSum _ fun l _ ↦ (densityExpect_mul_of_memLp (hp.measurable hθStar_mem)
          (hp.pos hθStar_mem) (hFisherDom θStar hθStar_mem l).1
          (hFisherDom θStar hθStar_mem k).1).const_mul (Λ j l)]
      simp only [integral_const_mul, Matrix.mul_apply]; rfl
    have hSigma_eq : Sigma = Λ * I * Λᵀ := by
      ext j k
      have hint_ab : ∀ a b : Fin d,
          Integrable (fun x ↦ (Λ j a * Λ k b) * (p θStar x * (f a x * f b x))) μ := fun a b ↦
        (densityExpect_mul_of_memLp (hp.measurable hθStar_mem) (hp.pos hθStar_mem)
          (hFisherDom θStar hθStar_mem a).1 (hFisherDom θStar hθStar_mem b).1).const_mul _
      have hprod : (fun x ↦ p θStar x *
          (steinOp L LStar h p θStar (f j) x * steinOp L LStar h p θStar (f k) x)) =ᵐ[μ]
          fun x ↦ ∑ a : Fin d, ∑ b : Fin d, (Λ j a * Λ k b) * (p θStar x * (f a x * f b x)) := by
        filter_upwards [hAf_ae j, hAf_ae k] with x hxj hxk
        rw [hxj, hxk, neg_mul_neg, Finset.sum_mul]; simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      change densityExpect μ (p θStar) _ = _
      rw [densityExpect_def, integral_congr_ae hprod,
        integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_ab a b]
      have hinner : ∀ a : Fin d,
          (∫ x, ∑ b : Fin d, (Λ j a * Λ k b) * (p θStar x * (f a x * f b x)) ∂μ) =
          ∑ b : Fin d, (Λ j a * Λ k b) * I a b := fun a ↦ by
        rw [integral_finsetSum _ fun b _ ↦ hint_ab a b]
        refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [integral_const_mul]; rfl
      simp_rw [hinner]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hGSymm : Gᵀ = G := (GMatrix_isSymm hp hθStar hY hL hLStar hAdj hL_meas hpDom huY hConcave
      hDiff hyGradDiff hH_meas hFisherDom hp_diff hA_diff hG_int hR3).eq
    have hISymm : Iᵀ = I := (fisherInfoMatrix_isSymm μ p θStar).eq
    have hILt : I * Λᵀ = Λ * I := by
      have h1 : (Λ * I)ᵀ = Λ * I := by rw [← hG_eq, hGSymm]
      rwa [Matrix.transpose_mul, hISymm] at h1
    have hGinv : G⁻¹ = I⁻¹ * Λ⁻¹ := by rw [hG_eq, Matrix.mul_inv_rev]
    rw [estimatorAVar_def, mleAVar_def]
    change G⁻¹ * Sigma * G⁻¹ = I⁻¹
    rw [hGinv, hSigma_eq]
    calc (I⁻¹ * Λ⁻¹) * (Λ * I * Λᵀ) * (I⁻¹ * Λ⁻¹)
        = I⁻¹ * (Λ⁻¹ * Λ) * (I * Λᵀ) * I⁻¹ * Λ⁻¹ := by simp only [Matrix.mul_assoc]
      _ = I⁻¹ * (Λ * I) * I⁻¹ * Λ⁻¹ := by rw [matrix_inv_mul hΛ, Matrix.mul_one, hILt]
      _ = I⁻¹ * Λ * (I * I⁻¹) * Λ⁻¹ := by simp only [Matrix.mul_assoc]
      _ = I⁻¹ := by
        rw [matrix_mul_inv hR2, Matrix.mul_one, Matrix.mul_assoc, matrix_mul_inv hΛ, Matrix.mul_one]

/-- Under the linear-span condition of Theorem `\label{thm:AsymptoticEfficiency}`, the
scoring-rule estimator `θ̂` achieves the Cramér–Rao / MLE limiting Gaussian law
`√n(θ̂ - θ*) ⇝ N(0, AVar[θ̂_MLE])`. -/
theorem asymptoticEfficiency_tendstoInDistribution
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure X} {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : IsParametricDensityModel μ Θ p) {θStar : EuclideanSpace ℝ (Fin d)}
    (hθStar : θStar ∈ interior Θ) {Y : Set (EuclideanSpace ℝ (Fin m))} (hY : IsOpen Y)
    {domL : Set (X → ℝ)} {L : (X → ℝ) → (X → EuclideanSpace ℝ (Fin m))}
    {domLStar : Set (X → EuclideanSpace ℝ (Fin m))}
    {LStar : (X → EuclideanSpace ℝ (Fin m)) → (X → ℝ)} {h : X → EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : IsLinearOp domL L) (hLStar : IsLinearOp domLStar LStar)
    (hLCongr : IsAEEqCongr μ domL L) (hLStarCongr : IsAEEqCongr μ domLStar LStar)
    (hAdj : IsAdjointPair μ domL L domLStar LStar)
    (hL_meas : ∀ q ∈ domL, AEStronglyMeasurable (L q) μ) (hpDom : ∀ ϑ ∈ Θ, p ϑ ∈ domL)
    (huY : ∀ z, (p θStar z)⁻¹ • L (p θStar) z ∈ Y) (hConcave : ∀ z, ConcaveOn ℝ Y (h z))
    (hDiff : ∀ z, ∀ y ∈ Y, DifferentiableAt ℝ (h z) y)
    (hyGradDiff : ∀ z, DifferentiableAt ℝ (yGrad h z) ((p θStar z)⁻¹ • L (p θStar) z))
    (hH_meas : AEStronglyMeasurable (fun z ↦ yHess h z ((p θStar z)⁻¹ • L (p θStar) z)) μ)
    (hKernel : HasSteinFormKernel μ Θ p domL L domLStar LStar h)
    (hFisherDom : ∀ ϑ ∈ Θ, ∀ j : Fin d,
      (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ) ∈
        domSteinOp μ p domL L domLStar LStar h ϑ)
    (hp_diff : ∀ x, DifferentiableAt ℝ (fun ϑ ↦ p ϑ x) θStar)
    (hA_diff : ∀ j : Fin d, ∀ x, DifferentiableAt ℝ (fun ϑ ↦ steinOp L LStar h p ϑ
      (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ) x) θStar)
    (hG_int : ∀ j k : Fin d, Integrable (fun x ↦ p θStar x * partialDeriv k (fun ϑ ↦
      steinOp L LStar h p ϑ (fun z ↦ partialDeriv j (fun η ↦ Real.log (p η z)) ϑ) x) θStar) μ)
    (hR3 : HasDifferentiationUnderIntegralAt μ L LStar h p θStar)
    (hR1 : IsUnit (GMatrix μ L LStar h p θStar))
    (hR2 : IsUnit (fisherInfoMatrix μ p θStar))
    {ψ : Fin d → X → ℝ} (hψ : ∀ k : Fin d, IsSteinScore μ p domL L domLStar LStar h θStar k (ψ k))
    (hSpan : ∃ Λ : Matrix (Fin d) (Fin d) ℝ, IsUnit Λ ∧
      ∀ j : Fin d, (fun x ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θStar) =ᵐ[μ]
        fun x ↦ ∑ k : Fin d, Λ j k * ψ k x)
    (hMeas : Measurable (steinFisherScoreVec L LStar h p θStar))
    (hLp : MemLp (steinFisherScoreVec L LStar h p θStar) 2 (modelMeasure μ (p θStar)))
    {X_rv : ℕ → Ω → X} (hX_indep : iIndepFun X_rv P)
    (hX_law : ∀ k : ℕ, HasLaw (X_rv k) (modelMeasure μ (p θStar)) P)
    {θHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hR4 : IsAsymptoticallyLinearEstimator P θHat θStar X_rv
      (fun x ↦ (-(GMatrix μ L LStar h p θStar)⁻¹).toEuclideanLin
        (steinFisherScoreVec L LStar h p θStar x))) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ)) • (θHat n ω - θStar)) atTop id
      (fun _ ↦ P) (multivariateGaussian 0 (mleAVar μ p θStar)) := by
  have hθStar_mem : θStar ∈ Θ := interior_subset hθStar
  have hGSymm := GMatrix_isSymm hp hθStar hY hL hLStar hAdj hL_meas hpDom huY hConcave hDiff
    hyGradDiff hH_meas hFisherDom hp_diff hA_diff hG_int hR3
  have hMean : ∀ j : Fin d, densityExpect μ (p θStar) (fun x ↦
      steinOp L LStar h p θStar (fun z ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ z)) θStar) x) = 0 :=
    fun j ↦ densityExpect_steinOp_eq_zero hp hAdj hθStar_mem (hpDom θStar hθStar_mem)
      (hFisherDom θStar hθStar_mem j)
  have hAVar := (asymptoticEfficiency_iff hp hθStar hY hL hLStar hLCongr hLStarCongr hAdj hL_meas
    hpDom huY hConcave hDiff hyGradDiff hH_meas hKernel hFisherDom hp_diff hA_diff hG_int hR3
    hR1 hR2 hψ).mpr hSpan
  rw [← hAVar]
  exact tendstoInDistribution_estimator hp hθStar_mem L LStar h hGSymm hMeas hLp hMean
    hX_indep hX_law hR4

end AsymptoticEfficiencyTheory

section NormalScaleExample

private lemma integral_pow_add_two_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ∫ x : ℝ, x ^ (k + 2) * Real.exp (-b * x ^ 2) =
      ((k + 1 : ℝ) / (2 * b)) * ∫ x : ℝ, x ^ k * Real.exp (-b * x ^ 2) := by
  have hu : ∀ x : ℝ, HasDerivAt (fun z : ℝ ↦ z ^ (k + 1)) ((k + 1 : ℝ) * x ^ k) x := fun x ↦ by
    simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (k + 1) x
  have hv : ∀ x : ℝ, HasDerivAt (fun z : ℝ ↦ Real.exp (-b * z ^ 2))
      (-2 * b * x * Real.exp (-b * x ^ 2)) x := fun x ↦
    (((hasDerivAt_pow 2 x).const_mul (-b)).exp).congr_deriv (by ring)
  have hint : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m * Real.exp (-b * x ^ 2)) volume := fun m ↦
    (integrable_abs_pow_mul_exp_neg_mul_sq hb m).mono' (by fun_prop)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow])
  have huv' : Integrable (fun x : ℝ ↦ x ^ (k + 1) * (-2 * b * x * Real.exp (-b * x ^ 2))) volume :=
    ((hint (k + 2)).const_mul (-2 * b)).congr (Eventually.of_forall fun x ↦ by ring)
  have hu'v : Integrable (fun x : ℝ ↦ ((k + 1 : ℝ) * x ^ k) * Real.exp (-b * x ^ 2)) volume :=
    ((hint k).const_mul (k + 1 : ℝ)).congr (Eventually.of_forall fun x ↦ by ring)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ hu x) (fun x _ ↦ hv x) huv' hu'v (hint (k + 1))
  have hLHS : (∫ x : ℝ, x ^ (k + 1) * (-2 * b * x * Real.exp (-b * x ^ 2))) =
      (-2 * b) * ∫ x : ℝ, x ^ (k + 2) * Real.exp (-b * x ^ 2) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hRHS : (∫ x : ℝ, ((k + 1 : ℝ) * x ^ k) * Real.exp (-b * x ^ 2)) =
      (k + 1 : ℝ) * ∫ x : ℝ, x ^ k * Real.exp (-b * x ^ 2) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [hLHS, hRHS] at hibp
  have hne : -2 * b ≠ 0 := by linarith
  calc ∫ x : ℝ, x ^ (k + 2) * Real.exp (-b * x ^ 2)
      = (-((k + 1 : ℝ) * ∫ x : ℝ, x ^ k * Real.exp (-b * x ^ 2))) / (-2 * b) :=
        (eq_div_iff hne).mpr (by linarith [hibp])
    _ = ((k + 1 : ℝ) / (2 * b)) * ∫ x : ℝ, x ^ k * Real.exp (-b * x ^ 2) := by ring

private lemma normalScale_quartic_expect {θ : ℝ} (hθ : 0 < θ) (c₀ c₂ c₄ : ℝ) :
    densityExpect volume (normalDensity θ) (fun x ↦ c₀ + c₂ * x ^ 2 + c₄ * x ^ 4) =
      c₀ + c₂ * θ ^ 2 + c₄ * (3 * θ ^ 4) := by
  let b : ℝ := 1 / (2 * θ ^ 2)
  have hb : 0 < b := by positivity
  let S : ℝ := √(2 * Real.pi * θ ^ 2)
  have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hint : ∀ (c : ℝ) (m : ℕ),
      Integrable (fun x : ℝ ↦ (c / S) * (x ^ m * Real.exp (-b * x ^ 2))) volume := fun c m ↦
    ((integrable_abs_pow_mul_exp_neg_mul_sq hb m).mono' (by fun_prop)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow])).const_mul _
  have hi02 : Integrable (fun x : ℝ ↦ (c₀ / S) * (x ^ 0 * Real.exp (-b * x ^ 2)) +
      (c₂ / S) * (x ^ 2 * Real.exp (-b * x ^ 2))) volume := (hint c₀ 0).add (hint c₂ 2)
  have hpt : (fun x : ℝ ↦ normalDensity θ x * (c₀ + c₂ * x ^ 2 + c₄ * x ^ 4)) =
      fun x : ℝ ↦ ((c₀ / S) * (x ^ 0 * Real.exp (-b * x ^ 2)) +
        (c₂ / S) * (x ^ 2 * Real.exp (-b * x ^ 2))) +
        (c₄ / S) * (x ^ 4 * Real.exp (-b * x ^ 2)) := by
    ext x
    rw [normalDensity_def, show -x ^ 2 / (2 * θ ^ 2) = -b * x ^ 2 from by simp only [b]; ring]
    change (Real.exp (-b * x ^ 2) / S) * (c₀ + c₂ * x ^ 2 + c₄ * x ^ 4) = _; ring
  have hI0 : (∫ x : ℝ, x ^ 0 * Real.exp (-b * x ^ 2)) = S := by
    simp only [pow_zero, one_mul, integral_gaussian b]; congr 1; simp only [b]; field_simp [hθ.ne']
  have hI2 : (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) = θ ^ 2 * S := by
    simpa [b, hθ.ne'] using (integral_pow_add_two_mul_exp_neg_mul_sq hb 0).trans (by
      rw [hI0]; simp only [Nat.cast_zero, zero_add, b]; field_simp [hθ.ne'])
  have hI4 : (∫ x : ℝ, x ^ 4 * Real.exp (-b * x ^ 2)) = (3 * θ ^ 4) * S := by
    have hs := integral_pow_add_two_mul_exp_neg_mul_sq hb 2
    rw [hI2] at hs; simp only [b, Nat.cast_ofNat] at hs ⊢; field_simp [hθ.ne'] at hs ⊢; linarith
  rw [densityExpect_def, hpt, integral_add hi02 (hint c₄ 4),
    integral_add (hint c₀ 0) (hint c₂ 2), integral_const_mul, integral_const_mul,
    integral_const_mul, hI0, hI2, hI4]
  field_simp [hS.ne']

private lemma normalScale_quad_steinOp {θ : ℝ} (hθ : 0 < θ) (a₀ a₂ : ℝ) :
    (fun x : ℝ ↦ a₀ + a₂ * x ^ 2) ∈ domSteinOp volume (fun ϑ x ↦ normalDensity (ϑ 0) x)
        normalDomL normalL normalDomLStar normalLStar normalH
        (EuclideanSpace.single (0 : Fin 1) θ) ∧
    ∀ x : ℝ, steinOp normalL normalLStar normalH (fun ϑ z ↦ normalDensity (ϑ 0) z)
      (EuclideanSpace.single (0 : Fin 1) θ) (fun z ↦ a₀ + a₂ * z ^ 2) x =
      2 * a₂ - (2 * a₂ / θ ^ 2) * x ^ 2 := by
  let p : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun ϑ z ↦ normalDensity (ϑ 0) z
  let f : ℝ → ℝ := fun x ↦ a₀ + a₂ * x ^ 2
  have hp' : ∀ z, HasDerivAt (normalDensity θ) ((-z / θ ^ 2) * normalDensity θ z) z := fun z ↦ by
    have hq : HasDerivAt (fun w : ℝ ↦ -w ^ 2 / (2 * θ ^ 2)) (-z / θ ^ 2) z :=
      ((hasDerivAt_pow 2 z).neg.div_const (2 * θ ^ 2)).congr_deriv (by field_simp [hθ.ne']; ring)
    exact (hq.exp.div_const (Real.sqrt (2 * Real.pi * θ ^ 2))).congr_deriv
      (by rw [normalDensity_def]; ring)
  have hf' : ∀ z, HasDerivAt f (2 * a₂ * z) z := fun z ↦
    (((hasDerivAt_pow 2 z).const_mul a₂).const_add a₀).congr_deriv (by ring)
  have hu_eq : ∀ z, (p (EuclideanSpace.single 0 θ) z)⁻¹ •
      normalL (p (EuclideanSpace.single 0 θ)) z =
      EuclideanSpace.single (0 : Fin 1) (-z / θ ^ 2) := fun z ↦ by
    have hpz : normalDensity θ z ≠ 0 := (normalDensity_pos hθ z).ne'
    dsimp only [p]; simp_rw [show (EuclideanSpace.single (0 : Fin 1) θ) 0 = θ from by
      simp [EuclideanSpace.single]]
    ext i; obtain rfl : i = 0 := Fin.eq_zero i
    simp only [normalL_def, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
      ↓reduceIte, (hp' z).deriv]; field_simp [hpz]
  have hdf_eq : ∀ z, steinDiff normalL p (EuclideanSpace.single 0 θ) f z =
      EuclideanSpace.single (0 : Fin 1) (2 * a₂ * z) := fun z ↦ by
    have hpz : normalDensity θ z ≠ 0 := (normalDensity_pos hθ z).ne'
    have hdm : deriv (fun w ↦ f w * normalDensity θ w) z =
        2 * a₂ * z * normalDensity θ z + f z * (-z / θ ^ 2 * normalDensity θ z) :=
      ((hf' z).mul (hp' z)).deriv
    rw [steinDiff_def]; dsimp only [p]
    simp_rw [show (EuclideanSpace.single (0 : Fin 1) θ) 0 = θ from by simp [EuclideanSpace.single]]
    ext i; obtain rfl : i = 0 := Fin.eq_zero i
    simp only [normalL_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply, ↓reduceIte]; rw [hdm, (hp' z).deriv]; field_simp [hpz]; ring
  have hV_eq : ∀ z, yHess normalH z ((p (EuclideanSpace.single 0 θ) z)⁻¹ •
      normalL (p (EuclideanSpace.single 0 θ)) z)
      (steinDiff normalL p (EuclideanSpace.single 0 θ) f z) =
      EuclideanSpace.single (0 : Fin 1) (-(2 * a₂) * z) := fun z ↦ by
    change yHess (fun (_ : ℝ) (y : EuclideanSpace ℝ (Fin 1)) ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2) z _ _ = _
    rw [hdf_eq z, yHess_neg_norm_sq_apply]
    ext i; obtain rfl : i = 0 := Fin.eq_zero i; simp [EuclideanSpace.single]
  have hLStarV : ∀ z, normalLStar (fun w ↦ yHess normalH w
      ((p (EuclideanSpace.single 0 θ) w)⁻¹ • normalL (p (EuclideanSpace.single 0 θ)) w)
      (steinDiff normalL p (EuclideanSpace.single 0 θ) f w)) z = 2 * a₂ := fun z ↦ by
    have hfn : (fun w : ℝ ↦ (yHess normalH w ((p (EuclideanSpace.single 0 θ) w)⁻¹ •
        normalL (p (EuclideanSpace.single 0 θ)) w)
        (steinDiff normalL p (EuclideanSpace.single 0 θ) f w)) 0) =
        fun w : ℝ ↦ -(2 * a₂) * w := funext fun w ↦ by rw [hV_eq w]; simp [EuclideanSpace.single]
    rw [normalLStar_def, hfn, deriv_const_mul _ differentiableAt_id, deriv_id'']; ring
  have hprob : IsProbabilityMeasure (modelMeasure volume (normalDensity θ)) := by
    simpa [EuclideanSpace.single] using
      isProbabilityMeasure_modelMeasure_of_isParametricDensityModel isParametricDensityModel_normal
        (show EuclideanSpace.single (0 : Fin 1) θ ∈ {ϑ : EuclideanSpace ℝ (Fin 1) | 0 < ϑ 0} by
          simp [EuclideanSpace.single, hθ])
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
  · simp_rw [show (EuclideanSpace.single (0 : Fin 1) θ) 0 = θ from by simp [EuclideanSpace.single]]
    rw [show (fun x : ℝ ↦ a₀ + a₂ * x ^ 2) = fun x : ℝ ↦ a₀ + 0 * x + a₂ * x ^ 2 from
      funext fun x ↦ by ring]
    exact poly_memLp_normal hθ a₀ 0 a₂
  · simp_rw [show (EuclideanSpace.single (0 : Fin 1) θ) 0 = θ from by simp [EuclideanSpace.single]]
    exact poly_mul_normalDensity_mem_normalDomL hθ a₀ a₂
  · rw [show (fun w ↦ yHess normalH w ((p (EuclideanSpace.single 0 θ) w)⁻¹ •
        normalL (p (EuclideanSpace.single 0 θ)) w)
        (steinDiff normalL p (EuclideanSpace.single 0 θ) f w)) =
        fun w : ℝ ↦ EuclideanSpace.single 0 (-(2 * a₂) * w) from funext hV_eq]
    exact linear_single_mem_normalDomLStar (-(2 * a₂))
  · rw [show (normalLStar fun w ↦ yHess normalH w
        ((p (EuclideanSpace.single 0 θ) w)⁻¹ • normalL (p (EuclideanSpace.single 0 θ)) w)
        (steinDiff normalL p (EuclideanSpace.single 0 θ) f w)) =
        fun _ ↦ 2 * a₂ from funext hLStarV]
    simp_rw [show (EuclideanSpace.single (0 : Fin 1) θ) 0 = θ from by simp [EuclideanSpace.single]]
    have := hprob; exact memLp_const (2 * a₂)
  · have hinn : (fun z ↦ ⟪yHess normalH z ((p (EuclideanSpace.single 0 θ) z)⁻¹ •
        normalL (p (EuclideanSpace.single 0 θ)) z)
        (steinDiff normalL p (EuclideanSpace.single 0 θ) f z),
        (p (EuclideanSpace.single 0 θ) z)⁻¹ • normalL (p (EuclideanSpace.single 0 θ)) z⟫_ℝ) =
        fun z : ℝ ↦ 0 + 0 * z + (2 * a₂ / θ ^ 2) * z ^ 2 := by
      ext z; rw [hV_eq z, hu_eq z, EuclideanSpace.inner_single_left]
      simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, conj_trivial]; ring
    rw [hinn]; simp_rw [show (EuclideanSpace.single (0 : Fin 1) θ) 0 = θ from by
      simp [EuclideanSpace.single]]
    exact poly_memLp_normal hθ 0 0 (2 * a₂ / θ ^ 2)
  · have hint_eq : (fun z ↦ normalDensity ((EuclideanSpace.single (0 : Fin 1) θ) 0) z *
        ⟪yHess normalH z ((p (EuclideanSpace.single 0 θ) z)⁻¹ •
          normalL (p (EuclideanSpace.single 0 θ)) z)
          (steinDiff normalL p (EuclideanSpace.single 0 θ) f z),
          steinDiff normalL p (EuclideanSpace.single 0 θ) f z⟫_ℝ) =
        fun z : ℝ ↦ normalDensity θ z * (0 + 0 * z + (-(2 * a₂) ^ 2) * z ^ 2) := by
      ext z; rw [hV_eq z, hdf_eq z, EuclideanSpace.inner_single_left]
      simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, conj_trivial]; ring
    rw [hint_eq]
    exact integrable_mul_of_memLp_modelMeasure (by
        rw [show normalDensity θ = fun x : ℝ ↦
          Real.exp (-x ^ 2 / (2 * θ ^ 2)) / Real.sqrt (2 * Real.pi * θ ^ 2) from rfl]; fun_prop)
      (normalDensity_pos hθ) hprob (poly_memLp_normal hθ 0 0 (-(2 * a₂) ^ 2))
  · rw [steinOp_def, hLStarV x, hV_eq x, hu_eq x, EuclideanSpace.inner_single_left]
    simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, conj_trivial]; ring

private lemma partialDeriv_fin1 {f : ℝ → ℝ} {θ f' : ℝ} (hf' : HasDerivAt f f' θ) :
    partialDeriv (0 : Fin 1) (fun ϑ : EuclideanSpace ℝ (Fin 1) ↦ f (ϑ 0))
      (EuclideanSpace.single (0 : Fin 1) θ) = f' := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hfd : HasFDerivAt (f ∘ proj0) (f' • proj0) (EuclideanSpace.single (0 : Fin 1) θ) :=
    hf'.comp_hasFDerivAt _ proj0.hasFDerivAt
  rw [partialDeriv_def, show (fun ϑ : EuclideanSpace ℝ (Fin 1) ↦ f (ϑ 0)) = f ∘ proj0 from rfl,
    hfd.fderiv]; simp [proj0, EuclideanSpace.single]

private lemma normalScale_partialDeriv_log {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    partialDeriv (0 : Fin 1)
      (fun ϑ : EuclideanSpace ℝ (Fin 1) ↦ Real.log (normalDensity (ϑ 0) x))
      (EuclideanSpace.single (0 : Fin 1) θ) = -1 / θ + x ^ 2 / θ ^ 3 := by
  let g : ℝ → ℝ := fun r ↦ -(1 / 2) * Real.log (2 * Real.pi) - Real.log r - x ^ 2 / (2 * r ^ 2)
  have hg' : HasDerivAt g (-1 / θ + x ^ 2 / θ ^ 3) θ := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -(1 / 2) * Real.log (2 * Real.pi) - Real.log r)
        (-θ⁻¹) θ := by
      simpa using (Real.hasDerivAt_log hθ.ne').const_sub (-(1 / 2) * Real.log (2 * Real.pi))
    have h2 : HasDerivAt (fun r : ℝ ↦ x ^ 2 / (2 * r ^ 2)) (-x ^ 2 / θ ^ 3) θ := by
      have hr2 : HasDerivAt (fun r : ℝ ↦ 2 * r ^ 2) (4 * θ) θ :=
        ((hasDerivAt_pow 2 θ).const_mul 2).congr_deriv (by ring)
      exact ((hasDerivAt_const θ (x ^ 2)).div hr2 (by positivity)).congr_deriv
        (by field_simp [hθ.ne']; ring)
    exact (h1.sub h2).congr_deriv (by field_simp [hθ.ne']; ring)
  have hev : (fun ϑ : EuclideanSpace ℝ (Fin 1) ↦ Real.log (normalDensity (ϑ 0) x)) =ᶠ[
      𝓝 (EuclideanSpace.single (0 : Fin 1) θ)] fun ϑ ↦ g (ϑ 0) := by
    filter_upwards [(isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).mem_nhds
      (by simpa [EuclideanSpace.single] using hθ)] with ϑ (hϑ : 0 < ϑ 0)
    have hsqrt : Real.sqrt (2 * Real.pi * ϑ 0 ^ 2) = √(2 * Real.pi) * ϑ 0 := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hϑ.le]
    rw [normalDensity_def, hsqrt, Real.log_div (Real.exp_pos _).ne'
      (mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hϑ.ne'), Real.log_exp,
      Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' hϑ.ne', Real.log_sqrt (by positivity)]
    simp only [g]; ring
  rw [partialDeriv_def, hev.fderiv_eq, ← partialDeriv_def]
  exact partialDeriv_fin1 hg'

/-- Concrete Stein score `ψ(x) = x² / (2θ*) - θ* / 2` for the zero-mean normal scale family
(`IsSteinScore`). -/
theorem normalScale_isSteinScore {θStar : ℝ} (hθStar : 0 < θStar) :
    IsSteinScore volume (fun ϑ x ↦ normalDensity (ϑ 0) x)
      normalDomL normalL normalDomLStar normalLStar normalH
      (EuclideanSpace.single (0 : Fin 1) θStar) 0
      (fun x : ℝ ↦ x ^ 2 / (2 * θStar) - θStar / 2) := by
  have hquad := normalScale_quad_steinOp hθStar (-θStar / 2) (1 / (2 * θStar))
  rw [show (fun x : ℝ ↦ -θStar / 2 + 1 / (2 * θStar) * x ^ 2) =
      fun x : ℝ ↦ x ^ 2 / (2 * θStar) - θStar / 2 from funext fun x ↦ by ring] at hquad
  refine ⟨hquad.1, Eventually.of_forall fun x ↦ ?_, ?_⟩
  · dsimp only; rw [hquad.2 x, normalScale_partialDeriv_log hθStar x]; field_simp [hθStar.ne']; ring
  · have hE := normalScale_quartic_expect hθStar (-θStar / 2) (1 / (2 * θStar)) 0
    change densityExpect volume (normalDensity θStar) _ = 0
    rw [← show (fun x : ℝ ↦ -θStar / 2 + 1 / (2 * θStar) * x ^ 2 + 0 * x ^ 4) =
      fun x : ℝ ↦ x ^ 2 / (2 * θStar) - θStar / 2 from funext fun x ↦ by ring, hE]
    field_simp [hθStar.ne']; ring

/-- Concrete non-degenerate efficiency witness for the zero-mean normal scale family:
`AVar[θ̂] = AVar[θ̂_MLE] = [[θ*² / 2]]` with nonsingular span matrix `Λ = [[2 / θ*²]]`. -/
theorem normalScale_asymptoticEfficiency {θStar : ℝ} (hθStar : 0 < θStar) :
    let θStarVec := EuclideanSpace.single (0 : Fin 1) θStar
    let p : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun ϑ x ↦ normalDensity (ϑ 0) x
    let ψ : Fin 1 → ℝ → ℝ := fun _ x ↦ x ^ 2 / (2 * θStar) - θStar / 2
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2 / θStar ^ 2
    estimatorAVar volume normalL normalLStar normalH p θStarVec = mleAVar volume p θStarVec ∧
    estimatorAVar volume normalL normalLStar normalH p θStarVec 0 0 = θStar ^ 2 / 2 ∧
    IsUnit Λ ∧
    ∀ j : Fin 1, (fun x ↦ partialDeriv j (fun ϑ ↦ Real.log (p ϑ x)) θStarVec) =ᵐ[volume]
      fun x ↦ ∑ k : Fin 1, Λ j k * ψ k x := by
  intro θStarVec p ψ Λ
  have hmat : ∀ A B : Matrix (Fin 1) (Fin 1) ℝ, A 0 0 = B 0 0 → A = B := fun A B h ↦ by
    ext j k; obtain rfl : j = 0 := Fin.eq_zero j; obtain rfl : k = 0 := Fin.eq_zero k; exact h
  have hI : fisherInfoMatrix volume p θStarVec = Matrix.of fun _ _ : Fin 1 ↦ 2 / θStar ^ 2 := by
    refine hmat _ _ ?_; rw [fisherInfoMatrix_apply]
    change densityExpect volume (normalDensity θStar) _ = 2 / θStar ^ 2
    rw [show (fun x : ℝ ↦ partialDeriv 0 (fun ϑ ↦ Real.log (p ϑ x)) θStarVec *
        partialDeriv 0 (fun ϑ ↦ Real.log (p ϑ x)) θStarVec) =
        fun x : ℝ ↦ (1 / θStar ^ 2) + (-2 / θStar ^ 4) * x ^ 2 + (1 / θStar ^ 6) * x ^ 4 from
      funext fun x ↦ by dsimp only [p]; rw [normalScale_partialDeriv_log hθStar x]; ring,
      normalScale_quartic_expect hθStar (1 / θStar ^ 2) (-2 / θStar ^ 4) (1 / θStar ^ 6)]
    field_simp [hθStar.ne']; ring
  have hSigma : scoreOpCovMatrix volume normalL normalLStar normalH p θStarVec =
      Matrix.of fun _ _ : Fin 1 ↦ 8 / θStar ^ 6 := by
    refine hmat _ _ ?_; rw [scoreOpCovMatrix_apply]
    have hA : ∀ x : ℝ, steinOp normalL normalLStar normalH p θStarVec
        (fun z ↦ partialDeriv 0 (fun ϑ ↦ Real.log (p ϑ z)) θStarVec) x =
        2 / θStar ^ 3 - (2 / θStar ^ 5) * x ^ 2 := fun x ↦ by
      rw [show (fun z : ℝ ↦ partialDeriv 0 (fun ϑ ↦ Real.log (p ϑ z)) θStarVec) =
          fun z : ℝ ↦ (-1 / θStar) + (1 / θStar ^ 3) * z ^ 2 from
        funext fun z ↦ by dsimp only [p]; rw [normalScale_partialDeriv_log hθStar z]; ring,
        (normalScale_quad_steinOp hθStar (-1 / θStar) (1 / θStar ^ 3)).2 x]
      field_simp [hθStar.ne']
    change densityExpect volume (normalDensity θStar) _ = 8 / θStar ^ 6
    rw [show (fun x : ℝ ↦ steinOp normalL normalLStar normalH p θStarVec
          (fun z ↦ partialDeriv 0 (fun ϑ ↦ Real.log (p ϑ z)) θStarVec) x *
        steinOp normalL normalLStar normalH p θStarVec
          (fun z ↦ partialDeriv 0 (fun ϑ ↦ Real.log (p ϑ z)) θStarVec) x) =
        fun x : ℝ ↦ (4 / θStar ^ 6) + (-8 / θStar ^ 8) * x ^ 2 + (4 / θStar ^ 10) * x ^ 4 from
      funext fun x ↦ by rw [hA x]; ring,
      normalScale_quartic_expect hθStar (4 / θStar ^ 6) (-8 / θStar ^ 8) (4 / θStar ^ 10)]
    field_simp [hθStar.ne']; ring
  have hG : GMatrix volume normalL normalLStar normalH p θStarVec =
      Matrix.of fun _ _ : Fin 1 ↦ 4 / θStar ^ 4 := by
    refine hmat _ _ ?_; rw [GMatrix_apply]
    have hderiv : ∀ x : ℝ, partialDeriv 0 (fun ϑ : EuclideanSpace ℝ (Fin 1) ↦
        steinOp normalL normalLStar normalH p ϑ
          (fun z ↦ partialDeriv 0 (fun η ↦ Real.log (p η z)) ϑ) x) θStarVec =
        -6 / θStar ^ 4 + (10 / θStar ^ 6) * x ^ 2 := fun x ↦ by
      let g : ℝ → ℝ := fun r ↦ 2 / r ^ 3 - 2 * x ^ 2 / r ^ 5
      have hg' : HasDerivAt g (-6 / θStar ^ 4 + (10 / θStar ^ 6) * x ^ 2) θStar := by
        have hp : ∀ (c : ℝ) (k : ℕ), HasDerivAt (fun r : ℝ ↦ c / r ^ (k + 1))
            (-(c * (k + 1 : ℝ)) / θStar ^ (k + 2)) θStar := fun c k ↦
          ((hasDerivAt_const θStar c).div (hasDerivAt_pow (k + 1) θStar)
            (pow_ne_zero (k + 1) hθStar.ne')).congr_deriv
            (by simp only [Nat.add_sub_cancel]; push_cast; field_simp [hθStar.ne']; ring)
        exact ((hp 2 2).sub (hp (2 * x ^ 2) 4)).congr_deriv (by ring)
      have hev : (fun ϑ : EuclideanSpace ℝ (Fin 1) ↦ steinOp normalL normalLStar normalH p ϑ
          (fun z ↦ partialDeriv 0 (fun η ↦ Real.log (p η z)) ϑ) x) =ᶠ[𝓝 θStarVec]
          fun ϑ ↦ g (ϑ 0) := by
        filter_upwards [(isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).mem_nhds
          (by simpa [θStarVec, EuclideanSpace.single] using hθStar)] with ϑ (hϑ : 0 < ϑ 0)
        have hϑVec : ϑ = EuclideanSpace.single (0 : Fin 1) (ϑ 0) := by
          ext i; obtain rfl : i = 0 := Fin.eq_zero i; simp [EuclideanSpace.single]
        have hfn : (fun z : ℝ ↦ partialDeriv 0 (fun η ↦ Real.log (p η z)) ϑ) =
            fun z : ℝ ↦ (-1 / ϑ 0) + (1 / (ϑ 0) ^ 3) * z ^ 2 := by
          ext z; nth_rw 1 [hϑVec]; dsimp only [p]
          rw [normalScale_partialDeriv_log hϑ z]; ring
        nth_rw 1 [hϑVec]
        rw [hfn, (normalScale_quad_steinOp hϑ (-1 / ϑ 0) (1 / (ϑ 0) ^ 3)).2 x]
        simp only [g]; field_simp [hϑ.ne']
      rw [partialDeriv_def, hev.fderiv_eq, ← partialDeriv_def]
      exact partialDeriv_fin1 hg'
    change densityExpect volume (normalDensity θStar) _ = 4 / θStar ^ 4
    rw [show (fun x : ℝ ↦ partialDeriv 0 (fun ϑ : EuclideanSpace ℝ (Fin 1) ↦
        steinOp normalL normalLStar normalH p ϑ
          (fun z ↦ partialDeriv 0 (fun η ↦ Real.log (p η z)) ϑ) x) θStarVec) =
        fun x : ℝ ↦ (-6 / θStar ^ 4) + (10 / θStar ^ 6) * x ^ 2 + 0 * x ^ 4 from
      funext fun x ↦ by rw [hderiv x]; ring,
      normalScale_quartic_expect hθStar (-6 / θStar ^ 4) (10 / θStar ^ 6) 0]
    field_simp [hθStar.ne']; ring
  have hinv_fin1 : ∀ c : ℝ,
      (Matrix.of fun _ _ : Fin 1 ↦ c)⁻¹ = Matrix.of fun _ _ : Fin 1 ↦ c⁻¹ := fun c ↦
    hmat _ _ (by
      rw [Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one]; simp [smul_eq_mul])
  have hAVar : estimatorAVar volume normalL normalLStar normalH p θStarVec =
      Matrix.of fun _ _ : Fin 1 ↦ θStar ^ 2 / 2 :=
    hmat _ _ (by
      rw [estimatorAVar_def, hG, hinv_fin1, hSigma]
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.of_apply, inv_div]
      field_simp [hθStar.ne']; ring)
  have hMLE : mleAVar volume p θStarVec = Matrix.of fun _ _ : Fin 1 ↦ θStar ^ 2 / 2 :=
    hmat _ _ (by rw [mleAVar_def, hI, hinv_fin1]; simp only [Matrix.of_apply, inv_div])
  have hUnit : Λ * (Matrix.of fun _ _ : Fin 1 ↦ θStar ^ 2 / 2) = 1 ∧
      (Matrix.of fun _ _ : Fin 1 ↦ θStar ^ 2 / 2) * Λ = 1 := by
    constructor <;>
    · refine hmat _ _ ?_
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Λ,
        Matrix.of_apply, Matrix.one_apply_eq]
      field_simp [hθStar.ne']
  refine ⟨hAVar.trans hMLE.symm, by rw [hAVar]; simp,
    ⟨⟨Λ, Matrix.of fun _ _ : Fin 1 ↦ θStar ^ 2 / 2, hUnit.1, hUnit.2⟩, rfl⟩, fun j ↦ ?_⟩
  · obtain rfl : j = 0 := Fin.eq_zero j
    refine Eventually.of_forall fun x ↦ ?_
    dsimp only [p, Λ, ψ]; rw [normalScale_partialDeriv_log hθStar x]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply]
    field_simp [hθStar.ne']; ring

end NormalScaleExample

end Papers.arxiv_2610_29510

end
