module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Milz, Alexander Shapiro, Enlu
   Zhou, "Stochastic Optimal Control with Side Information and Bayesian Learning",
   arXiv:2602.22047 (v2), https://arxiv.org/abs/2602.22047. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Function.TendstoInDistribution
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Weighted Local Posterior Approximation and Bernstein--von Mises Delta Method

Formalization of Section 4.1 and Appendices A--B of Johannes Milz,
Alexander Shapiro, and Enlu Zhou, *Stochastic Optimal Control with Side Information and
Bayesian Learning* (`arXiv:2602.22047v2`), establishing the posterior delta method and posterior
squared-error rate under a weighted local Bernstein--von Mises approximation under standard Lean
axioms.

## Main declarations

* `markovLikelihood`, `markovPostNorm`, `markovPostDensity`, `localPostDensity`: Markov-chain
  likelihood $\mathsf{h}_N(\theta)$, normalizing constant, posterior density $\mathsf{r}_N(\theta)$,
  and localized density $\mathsf{r}_N^*(\tau)$ for $\tau = N^{1/2}(\theta - \hat{\theta}_N)$.
* `IsStochasticBigO`, `tendstoInDistribution_of_tendsto_measure_dist_ge`: $O_P(a_N)$ via `ENNReal`
  outer tail bounds (`isStochasticBigO_iff_measureReal` for finite measures) & metric Slutsky.
* `WeightedBvMAssumptions`, `integral_localPostDensity_mul_eq`
  (`\eqref{eq:posterior-mean-h}`), `ae_eventually_integral_markovPostDensity_eq_one`.
* `tendstoInDistribution_postMean_of_weightedBvM`,
  `isStochasticBigO_postMean_sq_dist_of_weightedBvM`.

## Source correspondence (`ContextBayes-arXiv-v2.tex`, `arXiv:2602.22047v2`)
* Lines 1100--1218, 1950--2228: `\label{assump:weighted-bvm}`, `\eqref{eq:posterior-mean-h}`,
  `\label{lem:posterior-delta}` / `\label{eq:posterior-mean}`,
  `\label{lem:posterior-second-moment}`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_22047

/-! ### 1. Markov-Chain Likelihood, Posterior Density, and Local Density -/

section Definitions

variable {dTheta : ℕ}

/-- The Markov-chain likelihood
$\mathsf{h}_N(\theta) = h_1(Z_0;\theta) \prod_{i=0}^{N-2} h(Z_{i+1} \mid Z_i, \theta)$
(0-indexed counterpart of $h_1(Z_1;\theta)\prod_{i=2}^N h(Z_i \mid Z_{i-1},\theta)$ for
$N \ge 1$). -/
def markovLikelihood {Z : Type*} (h₁ : Z → EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (h : Z → Z → EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (ω : ℕ → Z) (N : ℕ) (θ : EuclideanSpace ℝ (Fin dTheta)) : ℝ :=
  h₁ (ω 0) θ * ∏ i ∈ Finset.range (N - 1), h (ω i) (ω (i + 1)) θ

/-- Definitional unfolding of `markovLikelihood`. -/
lemma markovLikelihood_def {Z : Type*} (h₁ : Z → EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (h : Z → Z → EuclideanSpace ℝ (Fin dTheta) → ℝ) (ω : ℕ → Z) (N : ℕ) :
    markovLikelihood h₁ h ω N =
      fun θ ↦ h₁ (ω 0) θ * ∏ i ∈ Finset.range (N - 1), h (ω i) (ω (i + 1)) θ := (rfl)

/-- Pointwise evaluation of `markovLikelihood`. -/
@[simp]
lemma markovLikelihood_apply {Z : Type*} (h₁ : Z → EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (h : Z → Z → EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (ω : ℕ → Z) (N : ℕ) (θ : EuclideanSpace ℝ (Fin dTheta)) :
    markovLikelihood h₁ h ω N θ =
      h₁ (ω 0) θ * ∏ i ∈ Finset.range (N - 1), h (ω i) (ω (i + 1)) θ := (rfl)

/-- The posterior normalizing integral $\int_\Theta \mathsf{h}_N(\vartheta) r(\vartheta)\,
\mathrm{d}\vartheta$. -/
def markovPostNorm {Z : Type*} (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (h₁ : Z → EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (h : Z → Z → EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (r : EuclideanSpace ℝ (Fin dTheta) → ℝ) (ω : ℕ → Z) (N : ℕ) : ℝ :=
  ∫ θ in Theta, markovLikelihood h₁ h ω N θ * r θ

/-- Definitional unfolding of `markovPostNorm`. -/
lemma markovPostNorm_def {Z : Type*} (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (h₁ : Z → EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (h : Z → Z → EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (r : EuclideanSpace ℝ (Fin dTheta) → ℝ) (ω : ℕ → Z) (N : ℕ) :
    markovPostNorm Theta h₁ h r ω N = ∫ θ in Theta, markovLikelihood h₁ h ω N θ * r θ := (rfl)

/-- The posterior density $\mathsf{r}_N(\theta) = \mathsf{h}_N(\theta) r(\theta) /
\int_\Theta \mathsf{h}_N(\vartheta) r(\vartheta)\,\mathrm{d}\vartheta$. -/
def markovPostDensity {Z : Type*} (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (h₁ : Z → EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (h : Z → Z → EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (r : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (ω : ℕ → Z) (N : ℕ) (θ : EuclideanSpace ℝ (Fin dTheta)) : ℝ :=
  (markovLikelihood h₁ h ω N θ * r θ) / markovPostNorm Theta h₁ h r ω N

/-- Definitional unfolding of `markovPostDensity`. -/
lemma markovPostDensity_def {Z : Type*} (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (h₁ : Z → EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (h : Z → Z → EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (r : EuclideanSpace ℝ (Fin dTheta) → ℝ) (ω : ℕ → Z) (N : ℕ) :
    markovPostDensity Theta h₁ h r ω N =
      fun θ ↦ (markovLikelihood h₁ h ω N θ * r θ) / markovPostNorm Theta h₁ h r ω N := (rfl)

/-- Pointwise evaluation of `markovPostDensity`. -/
@[simp]
lemma markovPostDensity_apply {Z : Type*} (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (h₁ : Z → EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (h : Z → Z → EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (r : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (ω : ℕ → Z) (N : ℕ) (θ : EuclideanSpace ℝ (Fin dTheta)) :
    markovPostDensity Theta h₁ h r ω N θ =
      (markovLikelihood h₁ h ω N θ * r θ) / markovPostNorm Theta h₁ h r ω N := (rfl)

/-- The localized posterior density $\mathsf{r}_N^*(\tau) =
N^{-d/2} \mathsf{r}_N(\hat{\theta}_N + N^{-1/2}\tau) \mathbf{1}_{\{1 \le N,\;
\hat{\theta}_N + N^{-1/2}\tau \in \Theta\}}$ of $\tau = N^{1/2}(\theta - \hat{\theta}_N)$. -/
def localPostDensity (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (postDens : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (thetaHat : EuclideanSpace ℝ (Fin dTheta))
    (N : ℕ) (τ : EuclideanSpace ℝ (Fin dTheta)) : ℝ := by
  classical
  exact if 1 ≤ N ∧ thetaHat + (Real.sqrt N)⁻¹ • τ ∈ Theta then
    (Real.sqrt N) ^ (-(dTheta : ℝ)) * postDens (thetaHat + (Real.sqrt N)⁻¹ • τ)
  else 0

/-- Definitional unfolding of `localPostDensity`. -/
lemma localPostDensity_def (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (postDens : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (thetaHat : EuclideanSpace ℝ (Fin dTheta)) (N : ℕ) :
    localPostDensity Theta postDens thetaHat N = fun τ ↦
      @ite _ (1 ≤ N ∧ thetaHat + (Real.sqrt N)⁻¹ • τ ∈ Theta) (Classical.propDecidable _)
        ((Real.sqrt N) ^ (-(dTheta : ℝ)) * postDens (thetaHat + (Real.sqrt N)⁻¹ • τ)) 0 := by
  ext τ; simp [localPostDensity]

/-- Pointwise evaluation of `localPostDensity`. -/
lemma localPostDensity_apply (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (postDens : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (thetaHat : EuclideanSpace ℝ (Fin dTheta))
    (N : ℕ) (τ : EuclideanSpace ℝ (Fin dTheta)) :
    localPostDensity Theta postDens thetaHat N τ =
      @ite _ (1 ≤ N ∧ thetaHat + (Real.sqrt N)⁻¹ • τ ∈ Theta) (Classical.propDecidable _)
        ((Real.sqrt N) ^ (-(dTheta : ℝ)) * postDens (thetaHat + (Real.sqrt N)⁻¹ • τ)) 0 := by
  simp [localPostDensity]

@[simp]
lemma localPostDensity_of_mem {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {postDens : EuclideanSpace ℝ (Fin dTheta) → ℝ} {thetaHat : EuclideanSpace ℝ (Fin dTheta)}
    {N : ℕ} {τ : EuclideanSpace ℝ (Fin dTheta)}
    (hN : 1 ≤ N) (hmem : thetaHat + (Real.sqrt N)⁻¹ • τ ∈ Theta) :
    localPostDensity Theta postDens thetaHat N τ =
      (Real.sqrt N) ^ (-(dTheta : ℝ)) * postDens (thetaHat + (Real.sqrt N)⁻¹ • τ) := by
  simp [localPostDensity, hN, hmem]

@[simp]
lemma localPostDensity_of_not_mem {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {postDens : EuclideanSpace ℝ (Fin dTheta) → ℝ} {thetaHat : EuclideanSpace ℝ (Fin dTheta)}
    {N : ℕ} {τ : EuclideanSpace ℝ (Fin dTheta)}
    (hnot : ¬ (1 ≤ N ∧ thetaHat + (Real.sqrt N)⁻¹ • τ ∈ Theta)) :
    localPostDensity Theta postDens thetaHat N τ = 0 := by
  simp [localPostDensity, hnot]

lemma localPostDensity_eq_indicator (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (postDens : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (thetaHat : EuclideanSpace ℝ (Fin dTheta)) (N : ℕ) (τ : EuclideanSpace ℝ (Fin dTheta)) :
    localPostDensity Theta postDens thetaHat N τ =
      {τ' : EuclideanSpace ℝ (Fin dTheta) | 1 ≤ N ∧
        thetaHat + (Real.sqrt N)⁻¹ • τ' ∈ Theta}.indicator
        (fun τ' ↦ (Real.sqrt N) ^ (-(dTheta : ℝ)) * postDens (thetaHat +
          (Real.sqrt N)⁻¹ • τ')) τ := by
  classical
  by_cases hcond : 1 ≤ N ∧ thetaHat + (Real.sqrt N)⁻¹ • τ ∈ Theta <;> simp [hcond]

lemma markovLikelihood_nonneg {Z : Type*} {h₁ : Z → EuclideanSpace ℝ (Fin dTheta) → ℝ}
    {h : Z → Z → EuclideanSpace ℝ (Fin dTheta) → ℝ}
    (hh₁ : ∀ z θ, 0 ≤ h₁ z θ) (hh : ∀ z z' θ, 0 ≤ h z z' θ)
    (ω : ℕ → Z) (N : ℕ) (θ : EuclideanSpace ℝ (Fin dTheta)) :
    0 ≤ markovLikelihood h₁ h ω N θ :=
  mul_nonneg (hh₁ _ _) (Finset.prod_nonneg fun _ _ ↦ hh _ _ _)

lemma markovPostNorm_nonneg {Z : Type*} (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    {h₁ : Z → EuclideanSpace ℝ (Fin dTheta) → ℝ} {h : Z → Z → EuclideanSpace ℝ (Fin dTheta) → ℝ}
    {r : EuclideanSpace ℝ (Fin dTheta) → ℝ}
    (hh₁ : ∀ z θ, 0 ≤ h₁ z θ) (hh : ∀ z z' θ, 0 ≤ h z z' θ) (hr : ∀ θ, 0 ≤ r θ)
    (ω : ℕ → Z) (N : ℕ) : 0 ≤ markovPostNorm Theta h₁ h r ω N :=
  integral_nonneg fun θ ↦ mul_nonneg (markovLikelihood_nonneg hh₁ hh ω N θ) (hr θ)

lemma markovPostDensity_nonneg {Z : Type*} (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    {h₁ : Z → EuclideanSpace ℝ (Fin dTheta) → ℝ} {h : Z → Z → EuclideanSpace ℝ (Fin dTheta) → ℝ}
    {r : EuclideanSpace ℝ (Fin dTheta) → ℝ}
    (hh₁ : ∀ z θ, 0 ≤ h₁ z θ) (hh : ∀ z z' θ, 0 ≤ h z z' θ) (hr : ∀ θ, 0 ≤ r θ)
    (ω : ℕ → Z) (N : ℕ) (θ : EuclideanSpace ℝ (Fin dTheta)) :
    0 ≤ markovPostDensity Theta h₁ h r ω N θ :=
  div_nonneg (mul_nonneg (markovLikelihood_nonneg hh₁ hh ω N θ) (hr θ))
    (markovPostNorm_nonneg Theta hh₁ hh hr ω N)

lemma localPostDensity_nonneg (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    {postDens : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hpost : ∀ θ, 0 ≤ postDens θ)
    (thetaHat : EuclideanSpace ℝ (Fin dTheta)) (N : ℕ) (τ : EuclideanSpace ℝ (Fin dTheta)) :
    0 ≤ localPostDensity Theta postDens thetaHat N τ := by
  classical
  rw [localPostDensity_apply]
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (hpost _)
  · exact le_rfl

end Definitions

/-! ### 2. Weighted Bernstein--von Mises Assumptions -/

section Assumptions

/-- Weighted local Bernstein--von Mises approximation assumptions for Markov-chain data. -/
structure WeightedBvMAssumptions {dTheta : ℕ} {Z : Type*} [MeasurableSpace Z]
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (h₁ : Z → EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (h : Z → Z → EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (r : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (PStar : Measure (ℕ → Z)) [IsProbabilityMeasure PStar]
    (I_mat : Matrix (Fin dTheta) (Fin dTheta) ℝ)
    (thetaHat : ℕ → (ℕ → Z) → EuclideanSpace ℝ (Fin dTheta))
    (thetaStar : EuclideanSpace ℝ (Fin dTheta)) : Prop where
  /-- True parameter lies in the interior of $\Theta$. -/
  thetaStar_mem_interior : thetaStar ∈ interior Theta
  /-- Fisher information matrix $\mathfrak{I}(\theta^*)$ is positive semidefinite. -/
  fisher_posSemidef : I_mat.PosSemidef
  /-- Fisher information matrix $\mathfrak{I}(\theta^*)$ is nonsingular. -/
  fisher_nonsingular : IsUnit I_mat.det
  /-- Initial density $h_1$ is nonnegative. -/
  h₁_nonneg : ∀ z θ, 0 ≤ h₁ z θ
  /-- Transition density $h$ is nonnegative. -/
  h_nonneg : ∀ z z' θ, 0 ≤ h z z' θ
  /-- Prior density $r$ is nonnegative. -/
  r_nonneg : ∀ θ, 0 ≤ r θ
  /-- Joint measurability of $h_1$. -/
  h₁_meas : Measurable (Function.uncurry h₁)
  /-- Joint measurability of $h$. -/
  h_meas : Measurable (fun p : (Z × Z) × EuclideanSpace ℝ (Fin dTheta) ↦ h p.1.1 p.1.2 p.2)
  /-- Measurability of the prior density $r$. -/
  r_meas : Measurable r
  /-- Measurability of the estimator $\hat{\theta}_N$ for each $N$. -/
  thetaHat_meas : ∀ N : ℕ, Measurable (thetaHat N)
  /-- Asymptotic normality $N^{1/2}(\hat{\theta}_N - \theta^*)
  \overset{\mathfrak{P}^*}{\rightsquigarrow} \mathcal{N}(0, \mathfrak{I}(\theta^*)^{-1})$. -/
  clt_thetaHat :
    MeasureTheory.TendstoInDistribution
      (fun (N : ℕ) (ω : ℕ → Z) ↦ Real.sqrt N • (thetaHat N ω - thetaStar))
      atTop id (fun _ ↦ PStar) (ProbabilityTheory.multivariateGaussian 0 I_mat⁻¹)
  /-- Weighted $L^1$ local Bernstein--von Mises convergence (`\eqref{eq:BvM-Markov-Chain}`). -/
  local_bvm_l1 :
    ∀ᵐ ω ∂PStar, Tendsto (fun N : ℕ ↦
      ∫ τ : EuclideanSpace ℝ (Fin dTheta),
        (1 + ‖τ‖ ^ 2) *
          |localPostDensity Theta (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) N τ -
            TauCeti.Probability.multivariateGaussianPDFReal 0 I_mat⁻¹ τ|)
      atTop (𝓝 0)

section MatrixPosDef

variable {dTheta : ℕ} {Z : Type*} [MeasurableSpace Z]
  {Theta : Set (EuclideanSpace ℝ (Fin dTheta))} {h₁ : Z → EuclideanSpace ℝ (Fin dTheta) → ℝ}
  {h : Z → Z → EuclideanSpace ℝ (Fin dTheta) → ℝ} {r : EuclideanSpace ℝ (Fin dTheta) → ℝ}
  {PStar : Measure (ℕ → Z)} [IsProbabilityMeasure PStar]
  {I_mat : Matrix (Fin dTheta) (Fin dTheta) ℝ}
  {thetaHat : ℕ → (ℕ → Z) → EuclideanSpace ℝ (Fin dTheta)}
  {thetaStar : EuclideanSpace ℝ (Fin dTheta)}

lemma WeightedBvMAssumptions.fisher_posDef
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar) :
    I_mat.PosDef :=
  hbvm.fisher_posSemidef.posDef_iff_det_ne_zero.mpr hbvm.fisher_nonsingular.ne_zero

lemma WeightedBvMAssumptions.fisherInv_posDef
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar) :
    I_mat⁻¹.PosDef :=
  hbvm.fisher_posDef.inv

lemma WeightedBvMAssumptions.fisherInv_posSemidef
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar) :
    I_mat⁻¹.PosSemidef :=
  hbvm.fisherInv_posDef.posSemidef

lemma WeightedBvMAssumptions.dotProduct_fisherInv_mulVec_nonneg
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar)
    (v : EuclideanSpace ℝ (Fin dTheta)) :
    0 ≤ dotProduct v.ofLp (I_mat⁻¹.mulVec v.ofLp) := by
  simpa using hbvm.fisherInv_posSemidef.dotProduct_mulVec_nonneg v.ofLp

end MatrixPosDef

end Assumptions

/-! ### 3. Change of Variables and Eventual Posterior Normalization -/

section ChangeOfVariablesAndNormalization

variable {dTheta : ℕ}

/-- Change of variables $\theta = \hat{\theta}_N + N^{-1/2}\tau$ (`\eqref{eq:posterior-mean-h}`)
for any $N \ge 1$ and measurable parameter domain $\Theta$. -/
theorem integral_localPostDensity_mul_eq
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (hTheta : MeasurableSet Theta)
    (postDens : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (thetaHat : EuclideanSpace ℝ (Fin dTheta))
    {N : ℕ} (hN : 1 ≤ N)
    (φ : EuclideanSpace ℝ (Fin dTheta) → ℝ) :
    ∫ θ in Theta, φ θ * postDens θ =
      ∫ τ, φ (thetaHat + (Real.sqrt N)⁻¹ • τ) *
        localPostDensity Theta postDens thetaHat N τ := by
  have hsqrt_pos : 0 < Real.sqrt N :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (by omega))
  have hr_pos : 0 < (Real.sqrt N)⁻¹ := inv_pos.mpr hsqrt_pos
  have hrpow : (Real.sqrt N) ^ (-(dTheta : ℝ)) = (((Real.sqrt N)⁻¹) ^ dTheta) := by
    rw [Real.rpow_neg hsqrt_pos.le, Real.rpow_natCast, inv_pow]
  have h_eq :
      (fun τ ↦ φ (thetaHat + (Real.sqrt N)⁻¹ • τ) *
        localPostDensity Theta postDens thetaHat N τ) =
      fun τ ↦ ((Real.sqrt N)⁻¹ ^ dTheta) •
        (Theta.indicator (fun θ ↦ φ θ * postDens θ)) (thetaHat + (Real.sqrt N)⁻¹ • τ) := by
    ext τ; rw [localPostDensity_apply]
    by_cases hmem : thetaHat + (Real.sqrt N)⁻¹ • τ ∈ Theta
    · simp only [hN, hmem, and_self, ↓reduceIte, Set.indicator_of_mem, smul_eq_mul, hrpow]; ring
    · simp [hmem]
  have h_smul :
      ∫ τ, (Theta.indicator (fun θ ↦ φ θ * postDens θ)) (thetaHat + (Real.sqrt N)⁻¹ • τ) =
      |(((Real.sqrt N)⁻¹) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin dTheta)))⁻¹| •
        ∫ u, (Theta.indicator (fun θ ↦ φ θ * postDens θ)) (thetaHat + u) := by
    simpa [Function.comp_def] using
      (Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin dTheta))))
        (fun u ↦ Theta.indicator (fun θ ↦ φ θ * postDens θ) (thetaHat + u)) (Real.sqrt N)⁻¹)
  rw [h_eq, integral_smul, h_smul, finrank_euclideanSpace_fin, smul_eq_mul, smul_eq_mul,
    abs_of_pos (inv_pos.mpr (pow_pos hr_pos _)), ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hr_pos.ne'), one_mul,
    integral_add_left_eq_self (Theta.indicator (fun θ ↦ φ θ * postDens θ)) thetaHat,
    integral_indicator hTheta]

private lemma integral_one_add_norm_sq_gaussian {S : Matrix (Fin dTheta) (Fin dTheta) ℝ} :
    Integrable (fun τ : EuclideanSpace ℝ (Fin dTheta) ↦ (1 : ℝ) + ‖τ‖ ^ 2)
      (ProbabilityTheory.multivariateGaussian 0 S) :=
  (integrable_const (1 : ℝ)).add (by simpa [id] using
    (IsGaussian.memLp_two_id (μ := ProbabilityTheory.multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin dTheta)) S)).norm.integrable_sq)

private lemma integrable_one_add_norm_sq_mul_gaussianPDF
    {S : Matrix (Fin dTheta) (Fin dTheta) ℝ} (hS : S.PosDef) :
    Integrable (fun τ : EuclideanSpace ℝ (Fin dTheta) ↦
      (1 + ‖τ‖ ^ 2) * TauCeti.Probability.multivariateGaussianPDFReal 0 S τ) := by
  have h := integral_one_add_norm_sq_gaussian (S := S)
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0, integrable_withDensity_iff
    (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S)
    (.of_forall fun τ ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top 0 S τ)] at h
  simpa [TauCeti.Probability.toReal_multivariateGaussianPDF] using h

private lemma one_le_integral_one_add_norm_sq_mul_gaussianPDF
    {S : Matrix (Fin dTheta) (Fin dTheta) ℝ} (hS : S.PosDef) :
    1 ≤ ∫ τ : EuclideanSpace ℝ (Fin dTheta),
      (1 + ‖τ‖ ^ 2) * TauCeti.Probability.multivariateGaussianPDFReal 0 S τ := by
  have h_eq :
      ∫ τ : EuclideanSpace ℝ (Fin dTheta),
        (1 + ‖τ‖ ^ 2) * TauCeti.Probability.multivariateGaussianPDFReal 0 S τ =
      ∫ τ : EuclideanSpace ℝ (Fin dTheta), (1 : ℝ) + ‖τ‖ ^ 2
        ∂(ProbabilityTheory.multivariateGaussian 0 S) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
      integral_withDensity_eq_integral_toReal_smul
        (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S)
        (.of_forall fun τ ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top 0 S τ)]
    exact integral_congr_ae (.of_forall fun τ ↦ by
      simp [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm])
  rw [h_eq]
  calc (1 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin dTheta), (1 : ℝ)
        ∂(ProbabilityTheory.multivariateGaussian 0 S) := by simp
    _ ≤ ∫ τ : EuclideanSpace ℝ (Fin dTheta), (1 : ℝ) + ‖τ‖ ^ 2
        ∂(ProbabilityTheory.multivariateGaussian 0 S) :=
      integral_mono (integrable_const _) integral_one_add_norm_sq_gaussian
        fun τ ↦ le_add_of_nonneg_right (sq_nonneg _)

/-- Almost surely under $\mathfrak{P}^*$, for all sufficiently large $N$, the unnormalized
posterior mass is positive, $\mathsf{r}_N$ is integrable on $\Theta$, and
$\int_\Theta \mathsf{r}_N(\theta)\,\mathrm{d}\theta = 1$. -/
theorem ae_eventually_integral_markovPostDensity_eq_one
    {Z : Type*} [MeasurableSpace Z]
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {h₁ : Z → EuclideanSpace ℝ (Fin dTheta) → ℝ}
    {h : Z → Z → EuclideanSpace ℝ (Fin dTheta) → ℝ}
    {r : EuclideanSpace ℝ (Fin dTheta) → ℝ}
    {PStar : Measure (ℕ → Z)} [IsProbabilityMeasure PStar]
    {I_mat : Matrix (Fin dTheta) (Fin dTheta) ℝ}
    {thetaHat : ℕ → (ℕ → Z) → EuclideanSpace ℝ (Fin dTheta)}
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar) :
    ∀ᵐ ω ∂PStar, ∀ᶠ N in atTop,
      IntegrableOn (markovPostDensity Theta h₁ h r ω N) Theta ∧
        ∫ θ in Theta, markovPostDensity Theta h₁ h r ω N θ = 1 := by
  filter_upwards [hbvm.local_bvm_l1] with ω hω
  filter_upwards [hω.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with N hN_lt _
  have hZ_ne : markovPostNorm Theta h₁ h r ω N ≠ 0 := by
    intro hZ0
    have h_post0 : ∀ θ, markovPostDensity Theta h₁ h r ω N θ = 0 := fun θ ↦ by
      simp [markovPostDensity_apply, hZ0]
    have h_loc0 : ∀ τ,
        localPostDensity Theta (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) N τ = 0 :=
      fun τ ↦ by rw [localPostDensity_apply, h_post0]; split_ifs <;> simp
    have h_ge : 1 ≤ ∫ τ : EuclideanSpace ℝ (Fin dTheta), (1 + ‖τ‖ ^ 2) *
        |localPostDensity Theta (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) N τ -
          TauCeti.Probability.multivariateGaussianPDFReal 0 I_mat⁻¹ τ| := by
      simp_rw [h_loc0, zero_sub, abs_neg,
        abs_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 I_mat⁻¹ _)]
      exact one_le_integral_one_add_norm_sq_mul_gaussianPDF hbvm.fisherInv_posDef
    linarith
  have h_int_num : IntegrableOn (fun θ ↦ markovLikelihood h₁ h ω N θ * r θ) Theta :=
    Integrable.of_integral_ne_zero (by simpa [markovPostNorm_def] using hZ_ne)
  exact ⟨by rw [markovPostDensity_def]; exact h_int_num.div_const _,
    by simp_rw [markovPostDensity_apply]; rw [integral_div, ← markovPostNorm_def, div_self hZ_ne]⟩

end ChangeOfVariablesAndNormalization

/-! ### 4. Measurability, Local Moments, and Taylor Remainder Estimates -/

section Helpers

variable {dTheta : ℕ} {Z : Type*} [MeasurableSpace Z]
  {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
  {h₁ : Z → EuclideanSpace ℝ (Fin dTheta) → ℝ}
  {h : Z → Z → EuclideanSpace ℝ (Fin dTheta) → ℝ}
  {r : EuclideanSpace ℝ (Fin dTheta) → ℝ}
  {PStar : Measure (ℕ → Z)} [IsProbabilityMeasure PStar]
  {I_mat : Matrix (Fin dTheta) (Fin dTheta) ℝ}
  {thetaHat : ℕ → (ℕ → Z) → EuclideanSpace ℝ (Fin dTheta)}
  {thetaStar : EuclideanSpace ℝ (Fin dTheta)}

private lemma measurable_markovLikelihood
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar) (N : ℕ) :
    Measurable (fun p : (ℕ → Z) × EuclideanSpace ℝ (Fin dTheta) ↦
      markovLikelihood h₁ h p.1 N p.2) := by
  simp_rw [markovLikelihood_apply]
  have hm₁ : Measurable (fun p : (ℕ → Z) × EuclideanSpace ℝ (Fin dTheta) ↦ h₁ (p.1 0) p.2) := by
    change Measurable
      (Function.uncurry h₁ ∘ fun p : (ℕ → Z) × EuclideanSpace ℝ (Fin dTheta) ↦ (p.1 0, p.2))
    exact hbvm.h₁_meas.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)
  have hm₂ : Measurable (fun p : (ℕ → Z) × EuclideanSpace ℝ (Fin dTheta) ↦
      ∏ i ∈ Finset.range (N - 1), h (p.1 i) (p.1 (i + 1)) p.2) :=
    Finset.measurable_prod (Finset.range (N - 1)) fun i _ ↦ by
      change Measurable ((fun q : (Z × Z) × EuclideanSpace ℝ (Fin dTheta) ↦ h q.1.1 q.1.2 q.2) ∘
        fun p : (ℕ → Z) × EuclideanSpace ℝ (Fin dTheta) ↦ ((p.1 i, p.1 (i + 1)), p.2))
      exact hbvm.h_meas.comp ((((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply (i + 1)).comp measurable_fst)).prodMk measurable_snd)
  exact hm₁.mul hm₂

private lemma measurable_markovPostNorm
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar) (N : ℕ) :
    Measurable (fun ω ↦ markovPostNorm Theta h₁ h r ω N) := by
  simp_rw [markovPostNorm_def]
  exact (((measurable_markovLikelihood hbvm N).comp (measurable_snd.prodMk measurable_fst)).mul
    (hbvm.r_meas.comp measurable_fst)).stronglyMeasurable.integral_prod_left'.measurable

private lemma measurable_markovPostDensity_prod
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar) (N : ℕ) :
    Measurable (fun p : (ℕ → Z) × EuclideanSpace ℝ (Fin dTheta) ↦
      markovPostDensity Theta h₁ h r p.1 N p.2) := by
  simp_rw [markovPostDensity_apply]
  exact ((measurable_markovLikelihood hbvm N).mul (hbvm.r_meas.comp measurable_snd)).div
    ((measurable_markovPostNorm hbvm N).comp measurable_fst)

private lemma measurable_integral_mul_markovPostDensity
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar)
    {φ : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hφ : Measurable φ) (N : ℕ) :
    Measurable (fun ω ↦ ∫ θ in Theta, φ θ * markovPostDensity Theta h₁ h r ω N θ) :=
  ((hφ.comp measurable_fst).mul ((measurable_markovPostDensity_prod hbvm N).comp
    (measurable_snd.prodMk measurable_fst))).stronglyMeasurable.integral_prod_left'.measurable

private lemma measurable_localPostDensity_prod
    (hTheta : MeasurableSet Theta)
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar) (N : ℕ) :
    Measurable (fun p : (ℕ → Z) × EuclideanSpace ℝ (Fin dTheta) ↦
      localPostDensity Theta (markovPostDensity Theta h₁ h r p.1 N) (thetaHat N p.1) N p.2) := by
  classical
  simp_rw [localPostDensity_apply]
  by_cases hN : 1 ≤ N
  · have hu : Measurable (fun p : (ℕ → Z) × EuclideanSpace ℝ (Fin dTheta) ↦
        thetaHat N p.1 + (Real.sqrt N)⁻¹ • p.2) :=
      ((hbvm.thetaHat_meas N).comp measurable_fst).add (measurable_snd.const_smul (Real.sqrt N)⁻¹)
    have hcomp : Measurable (fun p : (ℕ → Z) × EuclideanSpace ℝ (Fin dTheta) ↦
        (Real.sqrt N) ^ (-(dTheta : ℝ)) *
          markovPostDensity Theta h₁ h r p.1 N (thetaHat N p.1 + (Real.sqrt N)⁻¹ • p.2)) :=
      measurable_const.mul
        ((measurable_markovPostDensity_prod hbvm N).comp (measurable_fst.prodMk hu))
    simpa [hN] using @Measurable.ite _ _ _ _ _ _ _ (fun _ ↦ Classical.propDecidable _)
      (hTheta.preimage hu) hcomp measurable_const
  · simp [hN]

private lemma measurable_integral_smul_localPostDensity
    (hTheta : MeasurableSet Theta)
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar) (N : ℕ) :
    Measurable (fun ω ↦ ∫ τ : EuclideanSpace ℝ (Fin dTheta),
      localPostDensity Theta (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) N τ • τ) :=
  (((measurable_localPostDensity_prod hTheta hbvm N).comp
    (measurable_snd.prodMk measurable_fst)).smul
      measurable_fst).stronglyMeasurable.integral_prod_left'.measurable

private lemma measurable_integral_norm_sq_localPostDensity
    (hTheta : MeasurableSet Theta)
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar) (N : ℕ) :
    Measurable (fun ω ↦ ∫ τ : EuclideanSpace ℝ (Fin dTheta),
      ‖τ‖ ^ 2 * localPostDensity Theta
        (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) N τ) :=
  (((continuous_norm.pow 2).measurable.comp measurable_fst).mul
    ((measurable_localPostDensity_prod hTheta hbvm N).comp
      (measurable_snd.prodMk measurable_fst))).stronglyMeasurable.integral_prod_left'.measurable

private lemma integrable_localPostDensity_and_moments
    (hTheta_compact : IsCompact Theta)
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar)
    {ω : ℕ → Z} {N : ℕ} (hN : 1 ≤ N)
    (hint : IntegrableOn (markovPostDensity Theta h₁ h r ω N) Theta) :
    let rN := localPostDensity Theta (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) N
    Integrable rN ∧
      Integrable (fun τ ↦ (1 + ‖τ‖ ^ 2) * rN τ) ∧
      Integrable (fun τ ↦ ‖τ‖ ^ 2 * rN τ) ∧
      Integrable (fun τ ↦ rN τ • τ) ∧
      Integrable (fun τ ↦
        (1 + ‖τ‖ ^ 2) * |rN τ - TauCeti.Probability.multivariateGaussianPDFReal 0 I_mat⁻¹ τ|) := by
  intro rN
  have hsqrt_pos : 0 < Real.sqrt N :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (by omega))
  have h_comp := (((integrable_indicator_iff hTheta_compact.measurableSet).mpr hint).comp_add_left
    (thetaHat N ω)).comp_smul (inv_ne_zero hsqrt_pos.ne')
  have hrN_eq : rN = fun τ ↦ (Real.sqrt N) ^ (-(dTheta : ℝ)) *
      Theta.indicator (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω +
        (Real.sqrt N)⁻¹ • τ) := by
    ext τ; simp only [rN, localPostDensity_apply, Set.indicator]
    by_cases hmem : thetaHat N ω + (Real.sqrt N)⁻¹ • τ ∈ Theta <;> simp [hN, hmem]
  have hrN_int : Integrable rN := by
    simpa only [← hrN_eq] using h_comp.const_mul ((Real.sqrt N) ^ (-(dTheta : ℝ)))
  have hrN_nn : ∀ τ, 0 ≤ rN τ := fun τ ↦ localPostDensity_nonneg Theta
    (markovPostDensity_nonneg Theta hbvm.h₁_nonneg hbvm.h_nonneg hbvm.r_nonneg ω N) _ N τ
  obtain ⟨R, hR⟩ := hTheta_compact.isBounded.exists_norm_le
  let K : ℝ := Real.sqrt N * (R + ‖thetaHat N ω‖)
  have h_w_int : Integrable (fun τ ↦ (1 + ‖τ‖ ^ 2) * rN τ) := by
    refine (hrN_int.norm.const_mul (1 + K ^ 2)).mono'
      ((continuous_const.add (continuous_norm.pow 2)).aestronglyMeasurable.mul
        hrN_int.aestronglyMeasurable) (.of_forall fun τ ↦ ?_)
    by_cases hr0 : rN τ = 0
    · simp [hr0]
    · have hmem : thetaHat N ω + (Real.sqrt N)⁻¹ • τ ∈ Theta := by
        by_contra hnot; exact hr0 (localPostDensity_of_not_mem (fun h ↦ hnot h.2))
      have h1 : (Real.sqrt N)⁻¹ * ‖τ‖ ≤ R + ‖thetaHat N ω‖ := by
        have hsub := norm_sub_le (thetaHat N ω + (Real.sqrt N)⁻¹ • τ) (thetaHat N ω)
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hsqrt_pos)] at hsub
        exact hsub.trans (add_le_add (hR _ hmem) le_rfl)
      have h_le_norm : ‖τ‖ ≤ K := by
        calc ‖τ‖ = Real.sqrt N * ((Real.sqrt N)⁻¹ * ‖τ‖) := by field_simp [hsqrt_pos.ne']
          _ ≤ Real.sqrt N * (R + ‖thetaHat N ω‖) := mul_le_mul_of_nonneg_left h1 hsqrt_pos.le
      have hsq : ‖τ‖ ^ 2 ≤ K ^ 2 := by nlinarith [norm_nonneg τ]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hrN_nn τ)),
        Real.norm_eq_abs, abs_of_nonneg (hrN_nn τ)]
      exact mul_le_mul_of_nonneg_right (by linarith) (hrN_nn τ)
  have h_sq_int : Integrable (fun τ ↦ ‖τ‖ ^ 2 * rN τ) :=
    h_w_int.mono' ((continuous_norm.pow 2).aestronglyMeasurable.mul hrN_int.aestronglyMeasurable)
      (.of_forall fun τ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hrN_nn τ))]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (hrN_nn τ))
  have h_smul_int : Integrable (fun τ ↦ rN τ • τ) :=
    h_w_int.mono' (hrN_int.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable)
      (.of_forall fun τ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hrN_nn τ)]
        nlinarith [hrN_nn τ, sq_nonneg (‖τ‖ - 1)])
  have h_diff_int : Integrable (fun τ ↦
      (1 + ‖τ‖ ^ 2) * |rN τ - TauCeti.Probability.multivariateGaussianPDFReal 0 I_mat⁻¹ τ|) := by
    refine (h_w_int.add (integrable_one_add_norm_sq_mul_gaussianPDF hbvm.fisherInv_posDef)).mono'
      (((continuous_const.add (continuous_norm.pow 2)).aestronglyMeasurable).mul
        ((hrN_int.aestronglyMeasurable.sub
          (TauCeti.Probability.measurable_multivariateGaussianPDFReal
            0 I_mat⁻¹).aestronglyMeasurable).norm)) (.of_forall fun τ ↦ ?_)
    have hφ_nn := TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 I_mat⁻¹ τ
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
    have habs : |rN τ - TauCeti.Probability.multivariateGaussianPDFReal 0 I_mat⁻¹ τ| ≤
        rN τ + TauCeti.Probability.multivariateGaussianPDFReal 0 I_mat⁻¹ τ := by
      simpa [abs_of_nonneg (hrN_nn τ), abs_of_nonneg hφ_nn] using
        abs_sub (rN τ) (TauCeti.Probability.multivariateGaussianPDFReal 0 I_mat⁻¹ τ)
    nlinarith [mul_le_mul_of_nonneg_left habs (show (0 : ℝ) ≤ 1 + ‖τ‖ ^ 2 by positivity)]
  exact ⟨hrN_int, h_w_int, h_sq_int, h_smul_int, h_diff_int⟩

private lemma ae_tendsto_localPostDensity_moments
    (hTheta_compact : IsCompact Theta)
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar) :
    ∀ᵐ ω ∂PStar,
      Tendsto (fun N ↦ ∫ τ : EuclideanSpace ℝ (Fin dTheta),
        localPostDensity Theta (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) N τ • τ)
        atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ∫ τ : EuclideanSpace ℝ (Fin dTheta),
        ‖τ‖ ^ 2 * localPostDensity Theta
          (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) N τ)
        atTop (𝓝 (∫ τ : EuclideanSpace ℝ (Fin dTheta), ‖τ‖ ^ 2 *
          TauCeti.Probability.multivariateGaussianPDFReal 0 I_mat⁻¹ τ)) := by
  have hφ_smul_int : Integrable (fun τ : EuclideanSpace ℝ (Fin dTheta) ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 I_mat⁻¹ τ • τ) := by
    have h_id_int : Integrable (id : EuclideanSpace ℝ (Fin dTheta) → _)
        (ProbabilityTheory.multivariateGaussian 0 I_mat⁻¹) := IsGaussian.integrable_id
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hbvm.fisherInv_posDef 0,
      integrable_withDensity_iff_integrable_smul'
        (TauCeti.Probability.measurable_multivariateGaussianPDF 0 I_mat⁻¹)
        (.of_forall fun τ ↦
          TauCeti.Probability.multivariateGaussianPDF_lt_top 0 I_mat⁻¹ τ)] at h_id_int
    simpa [TauCeti.Probability.toReal_multivariateGaussianPDF] using h_id_int
  have hφ_smul_zero : ∫ τ : EuclideanSpace ℝ (Fin dTheta),
      TauCeti.Probability.multivariateGaussianPDFReal 0 I_mat⁻¹ τ • τ = 0 := by
    have h_eq : ∫ τ : EuclideanSpace ℝ (Fin dTheta),
        TauCeti.Probability.multivariateGaussianPDFReal 0 I_mat⁻¹ τ • τ =
        ∫ τ : EuclideanSpace ℝ (Fin dTheta), τ
          ∂(ProbabilityTheory.multivariateGaussian 0 I_mat⁻¹) := by
      rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hbvm.fisherInv_posDef 0,
        integral_withDensity_eq_integral_toReal_smul
          (TauCeti.Probability.measurable_multivariateGaussianPDF 0 I_mat⁻¹)
          (.of_forall fun τ ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top 0 I_mat⁻¹ τ)]
      exact integral_congr_ae (.of_forall fun τ ↦ by
        simp [TauCeti.Probability.toReal_multivariateGaussianPDF])
    rw [h_eq, ProbabilityTheory.integral_id_multivariateGaussian]
  have hφ_sq_int : Integrable (fun τ : EuclideanSpace ℝ (Fin dTheta) ↦
      ‖τ‖ ^ 2 * TauCeti.Probability.multivariateGaussianPDFReal 0 I_mat⁻¹ τ) :=
    (integrable_one_add_norm_sq_mul_gaussianPDF hbvm.fisherInv_posDef).mono'
      (((continuous_norm.pow 2).aestronglyMeasurable).mul
        (TauCeti.Probability.measurable_multivariateGaussianPDFReal
          0 I_mat⁻¹).aestronglyMeasurable) (.of_forall fun τ ↦ by
        have hnn := TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 I_mat⁻¹ τ
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hnn)
  filter_upwards [hbvm.local_bvm_l1, ae_eventually_integral_markovPostDensity_eq_one hbvm] with
    ω h_l1 h_norm
  have h_le1 : ∀ᶠ N in atTop,
      ‖∫ τ : EuclideanSpace ℝ (Fin dTheta),
        localPostDensity Theta (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) N τ • τ‖ ≤
      ∫ τ : EuclideanSpace ℝ (Fin dTheta), (1 + ‖τ‖ ^ 2) *
        |localPostDensity Theta (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) N τ -
          TauCeti.Probability.multivariateGaussianPDFReal 0 I_mat⁻¹ τ| := by
    filter_upwards [eventually_ge_atTop 1, h_norm] with N hN ⟨hint, _⟩
    have hm := integrable_localPostDensity_and_moments hTheta_compact hbvm hN hint
    rw [show ∫ τ, localPostDensity Theta (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) N τ •
          τ = ∫ τ, localPostDensity Theta (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) N τ •
            τ - TauCeti.Probability.multivariateGaussianPDFReal 0 I_mat⁻¹ τ • τ by
      rw [integral_sub hm.2.2.2.1 hφ_smul_int, hφ_smul_zero, sub_zero]]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (hm.2.2.2.1.sub hφ_smul_int).norm hm.2.2.2.2 fun τ ↦ ?_)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖τ‖ - 1)]) (abs_nonneg _)
  have h_le2 : ∀ᶠ N in atTop,
      |(∫ τ : EuclideanSpace ℝ (Fin dTheta),
        ‖τ‖ ^ 2 * localPostDensity Theta
          (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) N τ) -
       (∫ τ : EuclideanSpace ℝ (Fin dTheta),
        ‖τ‖ ^ 2 * TauCeti.Probability.multivariateGaussianPDFReal 0 I_mat⁻¹ τ)| ≤
      ∫ τ : EuclideanSpace ℝ (Fin dTheta), (1 + ‖τ‖ ^ 2) *
        |localPostDensity Theta (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) N τ -
          TauCeti.Probability.multivariateGaussianPDFReal 0 I_mat⁻¹ τ| := by
    filter_upwards [eventually_ge_atTop 1, h_norm] with N hN ⟨hint, _⟩
    have hm := integrable_localPostDensity_and_moments hTheta_compact hbvm hN hint
    rw [← integral_sub hm.2.2.1 hφ_sq_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (hm.2.2.1.sub hφ_sq_int).norm hm.2.2.2.2 fun τ ↦ ?_)
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      h_le1 h_l1), ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (h_le2.mono fun N hN ↦ by simpa only [Real.norm_eq_abs] using hN) h_l1

private lemma tendsto_measureReal_compl_of_ae_eventually
    {P_ev : ℕ → (ℕ → Z) → Prop}
    (hmeas : ∀ N, MeasurableSet {ω | P_ev N ω})
    (hae : ∀ᵐ ω ∂PStar, ∀ᶠ N in atTop, P_ev N ω) :
    Tendsto (fun N ↦ PStar.real {ω | ¬ P_ev N ω}) atTop (𝓝 0) := by
  classical
  let f : ℕ → (ℕ → Z) → ℝ := fun N ω ↦ if P_ev N ω then 0 else 1
  have ht : Tendsto (fun N ↦ ∫ ω, f N ω ∂PStar) atTop (𝓝 (∫ _ : ℕ → Z, (0 : ℝ) ∂PStar)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ : ℕ → Z ↦ (1 : ℝ))
      (fun N ↦ (measurable_const.ite (hmeas N) measurable_const).aestronglyMeasurable)
      (integrable_const _) (fun N ↦ .of_forall fun ω ↦ by dsimp only [f]; split_ifs <;> norm_num)
      (hae.mono fun ω hω ↦ tendsto_const_nhds.congr' (hω.mono fun N hN ↦ by simp [f, hN]))
  rw [integral_zero] at ht
  have heq : (fun N ↦ ∫ ω, f N ω ∂PStar) = fun N ↦ PStar.real {ω | P_ev N ω}ᶜ := by
    ext N
    have hind : f N = {ω | P_ev N ω}ᶜ.indicator (1 : (ℕ → Z) → ℝ) := by
      ext ω; dsimp [f, Set.indicator]; split_ifs with h1 <;> simp_all
    rw [hind, integral_indicator_one (hmeas N).compl]
  simpa [heq, Set.compl_ofPred] using ht

end Helpers

/-! ### 5. Stochastic Order, Metric Slutsky Perturbation, and CLT Boundedness -/

section StochasticOrderAndSlutsky

/-- Stochastic big-oh $R_i = O_P(a_i)$ along filter $l$: each $R_i$ is measurable and for every
$\varepsilon > 0$ there exists $M > 0$ such that
$P(\{\omega : M |a_i| < \|R_i(\omega)\|\}) \le \varepsilon$ eventually along $l$. -/
@[expose]
def IsStochasticBigO {ι Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [MeasurableSpace E]
    (l : Filter ι) (P : Measure Ω) (R : ι → Ω → E) (a : ι → ℝ) : Prop :=
  (∀ i, Measurable (R i)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ i in l, P {ω | M * |a i| < ‖R i ω‖} ≤ ENNReal.ofReal ε

/-- Definitional unfolding of `IsStochasticBigO`. -/
theorem isStochasticBigO_def {ι Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [MeasurableSpace E]
    (l : Filter ι) (P : Measure Ω) (R : ι → Ω → E) (a : ι → ℝ) :
    IsStochasticBigO l P R a = ((∀ i, Measurable (R i)) ∧ ∀ ε : ℝ, 0 < ε →
      ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in l, P {ω | M * |a i| < ‖R i ω‖} ≤ ENNReal.ofReal ε) := rfl

/-- Characterization of `IsStochasticBigO`. -/
@[simp]
theorem isStochasticBigO_iff {ι Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [MeasurableSpace E]
    (l : Filter ι) (P : Measure Ω) (R : ι → Ω → E) (a : ι → ℝ) :
    IsStochasticBigO l P R a ↔ (∀ i, Measurable (R i)) ∧ ∀ ε : ℝ, 0 < ε →
      ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in l, P {ω | M * |a i| < ‖R i ω‖} ≤ ENNReal.ofReal ε := Iff.rfl

/-- Finite-measure `Measure.real` characterization of `IsStochasticBigO`. -/
theorem isStochasticBigO_iff_measureReal {ι Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [MeasurableSpace E]
    (l : Filter ι) (P : Measure Ω) [IsFiniteMeasure P] (R : ι → Ω → E) (a : ι → ℝ) :
    IsStochasticBigO l P R a ↔
      (∀ i, Measurable (R i)) ∧ ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
        ∀ᶠ i in l, P.real {ω | M * |a i| < ‖R i ω‖} ≤ ε := by
  simp only [isStochasticBigO_iff, Measure.real_def]
  exact and_congr_right fun _ ↦ forall₂_congr fun ε hε ↦ exists_congr fun M ↦
    and_congr_right fun _ ↦ eventually_congr <| .of_forall fun _ ↦
      ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) hε.le

/-- Metric Slutsky perturbation on a fixed probability space (`Measure.real` form): if
$X_i \overset{P}{\rightsquigarrow} Z$, each $Y_i$ is $P$-a.e. measurable, and
$P(\{\omega : \varepsilon \le \mathrm{dist}(Y_i(\omega), X_i(\omega))\}) \to 0$ along $l$
for every $\varepsilon > 0$, then $Y_i \overset{P}{\rightsquigarrow} Z$. -/
theorem tendstoInDistribution_of_tendsto_measure_dist_ge
    {ι E Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X Y : ι → Ω → E} {Z : Ω' → E} {l : Filter ι} [l.IsCountablyGenerated]
    (hXZ : MeasureTheory.TendstoInDistribution X l Z (fun _ ↦ P) P')
    (hY : ∀ i, AEMeasurable (Y i) P)
    (hdist : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ P.real {ω | ε ≤ dist (Y i ω) (X i ω)}) l (𝓝 0)) :
    MeasureTheory.TendstoInDistribution Y l Z (fun _ ↦ P) P' := by
  refine MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub Y Z hXZ ?_ hY
  rw [MeasureTheory.tendstoInMeasure_iff_dist]
  intro ε hε
  have h_eq : (fun i ↦ P {ω | ε ≤ dist ((Y - X) i ω) ((0 : Ω → E) ω)}) =
      fun i ↦ ENNReal.ofReal (P.real {ω | ε ≤ dist (Y i ω) (X i ω)}) := by
    ext i
    rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    congr 1; ext ω; simp [Pi.sub_apply, dist_eq_norm]
  rw [h_eq]
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp (hdist ε hε)

private lemma isStochasticBigO_one_of_tendstoInDistribution
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E]
    {X : ℕ → Ω → E} {μ' : Measure E} [IsProbabilityMeasure μ']
    (hX_meas : ∀ N, Measurable (X N))
    (hXZ : MeasureTheory.TendstoInDistribution X atTop id (fun _ ↦ P) μ') :
    IsStochasticBigO atTop P X (fun _ ↦ 1) := by
  refine ⟨hX_meas, fun ε hε ↦ ?_⟩
  let F : ℕ → Set E := fun n ↦ {x : E | (n : ℝ) ≤ ‖x‖}
  have hF_closed : ∀ n, IsClosed (F n) := fun _ ↦ isClosed_Ici.preimage continuous_norm
  have hF_anti : Antitone F := fun _ _ hmn _ (hx : (_ : ℝ) ≤ _) ↦
    (Nat.cast_le.mpr hmn).trans hx
  have hF_inter : (⋂ n : ℕ, F n) = ∅ := by
    ext x; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall,
      Set.mem_ofPred_eq, not_le, F]; exact exists_nat_gt ‖x‖
  have hF_tendsto : Tendsto (fun n : ℕ ↦ μ' (F n)) atTop (𝓝 0) := by
    have h := MeasureTheory.tendsto_measure_iInter_atTop (μ := μ')
      (fun n ↦ (hF_closed n).measurableSet.nullMeasurableSet) hF_anti ⟨0, measure_ne_top μ' _⟩
    simpa only [Function.comp_def, hF_inter, measure_empty] using h
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    (hF_tendsto.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)))
  let n : ℕ := max n₀ 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < max n₀ 1)
  have h_limsup : atTop.limsup (fun N ↦ (P.map (X N)) (F n)) ≤ μ' (F n) := by
    simpa using MeasureTheory.ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
      hXZ.tendsto (hF_closed n)
  have hev_lt : ∀ᶠ N in atTop, (P.map (X N)) (F n) < ENNReal.ofReal ε :=
    Filter.eventually_lt_of_limsup_lt (h_limsup.trans_lt (hn₀ n (le_max_left n₀ 1)))
  refine ⟨(n : ℝ), hn_pos, hev_lt.mono fun N hN ↦ (measure_mono ?_).trans
    ((Measure.map_apply (hX_meas N) (hF_closed n).measurableSet).symm ▸ hN.le)⟩
  intro ω hω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_one, mul_one, F] at hω ⊢
  exact hω.le

end StochasticOrderAndSlutsky

section MarkovPosteriorHelpers

variable {dTheta : ℕ} {Z : Type*} [MeasurableSpace Z]
  {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
  {h₁ : Z → EuclideanSpace ℝ (Fin dTheta) → ℝ}
  {h : Z → Z → EuclideanSpace ℝ (Fin dTheta) → ℝ}
  {r : EuclideanSpace ℝ (Fin dTheta) → ℝ}
  {PStar : Measure (ℕ → Z)} [IsProbabilityMeasure PStar]
  {I_mat : Matrix (Fin dTheta) (Fin dTheta) ℝ}
  {thetaHat : ℕ → (ℕ → Z) → EuclideanSpace ℝ (Fin dTheta)}
  {thetaStar : EuclideanSpace ℝ (Fin dTheta)}

omit [MeasurableSpace Z] in
private lemma integrableOn_markovPostDensity_and_integral_eq_one_of_norm_ne_zero
    {ω : ℕ → Z} {N : ℕ} (hZ_ne : markovPostNorm Theta h₁ h r ω N ≠ 0) :
    IntegrableOn (markovPostDensity Theta h₁ h r ω N) Theta ∧
      ∫ θ in Theta, markovPostDensity Theta h₁ h r ω N θ = 1 := by
  have h_int_num : IntegrableOn (fun θ ↦ markovLikelihood h₁ h ω N θ * r θ) Theta :=
    Integrable.of_integral_ne_zero (by simpa [markovPostNorm_def] using hZ_ne)
  refine ⟨?_, ?_⟩
  · rw [markovPostDensity_def]
    exact h_int_num.div_const (markovPostNorm Theta h₁ h r ω N)
  · simp_rw [markovPostDensity_apply]
    rw [integral_div, ← markovPostNorm_def, div_self hZ_ne]

private lemma ae_eventually_markovPostNorm_ne_zero
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar) :
    ∀ᵐ ω ∂PStar, ∀ᶠ N in atTop, markovPostNorm Theta h₁ h r ω N ≠ 0 := by
  filter_upwards [ae_eventually_integral_markovPostDensity_eq_one hbvm] with ω hω
  filter_upwards [hω] with N ⟨_, h1⟩ h0
  have hzero : ∫ θ in Theta, markovPostDensity Theta h₁ h r ω N θ = 0 := by
    simp [markovPostDensity_apply, h0]
  linarith

private lemma clt_thetaHat_isStochasticBigO
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar) :
    IsStochasticBigO atTop PStar
      (fun (N : ℕ) ω ↦ Real.sqrt N • (thetaHat N ω - thetaStar)) (fun _ ↦ 1) :=
  isStochasticBigO_one_of_tendstoInDistribution
    (fun N ↦ ((hbvm.thetaHat_meas N).sub measurable_const).const_smul (Real.sqrt N))
    hbvm.clt_thetaHat

end MarkovPosteriorHelpers

/-! ### 6. Posterior Delta Method -/

section PosteriorDeltaMethod

variable {dTheta : ℕ} {Z : Type*} [MeasurableSpace Z]

section HelpersDelta

variable {Theta : Set (EuclideanSpace ℝ (Fin dTheta))} {h₁ : Z → EuclideanSpace ℝ (Fin dTheta) → ℝ}
  {h : Z → Z → EuclideanSpace ℝ (Fin dTheta) → ℝ} {r : EuclideanSpace ℝ (Fin dTheta) → ℝ}
  {PStar : Measure (ℕ → Z)} [IsProbabilityMeasure PStar]
  {I_mat : Matrix (Fin dTheta) (Fin dTheta) ℝ} {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
  {thetaHat : ℕ → (ℕ → Z) → EuclideanSpace ℝ (Fin dTheta)}

private lemma tendstoInDistribution_inner_grad_clt
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar)
    (v : EuclideanSpace ℝ (Fin dTheta)) (avar : ℝ≥0)
    (h_avar : (avar : ℝ) = dotProduct v.ofLp (I_mat⁻¹.mulVec v.ofLp)) :
    MeasureTheory.TendstoInDistribution
      (fun (N : ℕ) (ω : ℕ → Z) ↦ ⟪v, Real.sqrt N • (thetaHat N ω - thetaStar)⟫)
      atTop id (fun _ ↦ PStar) (ProbabilityTheory.gaussianReal 0 avar) := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin dTheta)) := innerSL ℝ v
  have h_clt_L := hbvm.clt_thetaHat.continuous_comp L.continuous
  have hL_map : (ProbabilityTheory.multivariateGaussian 0 I_mat⁻¹).map L =
      ProbabilityTheory.gaussianReal 0 avar := by
    rw [ProbabilityTheory.IsGaussian.map_eq_gaussianReal L]
    have hmean : ∫ x, L x ∂ProbabilityTheory.multivariateGaussian 0 I_mat⁻¹ = 0 := by
      rw [L.integral_comp_id_comm ProbabilityTheory.IsGaussian.integrable_id,
        ProbabilityTheory.integral_id_multivariateGaussian, map_zero]
    have hvar : Var[L; ProbabilityTheory.multivariateGaussian 0 I_mat⁻¹] = (avar : ℝ) := by
      have hL_eq : (L : EuclideanSpace ℝ (Fin dTheta) → ℝ) = fun u ↦ ⟪v, u⟫ := funext fun _ ↦ rfl
      rw [hL_eq, ← ProbabilityTheory.covariance_self (Measurable.aemeasurable (by fun_prop)),
        ← ProbabilityTheory.covarianceBilin_apply_eq_cov
          ProbabilityTheory.IsGaussian.memLp_two_id v v,
        ProbabilityTheory.covarianceBilin_multivariateGaussian hbvm.fisherInv_posSemidef]
      exact h_avar.symm
    rw [hmean, hvar, Real.toNNReal_coe]
  refine ⟨h_clt_L.forall_aemeasurable, aemeasurable_id, ?_⟩
  have hpm :
      (⟨(ProbabilityTheory.multivariateGaussian 0 I_mat⁻¹).map (fun x ↦ L (id x)),
        (Measure.isProbabilityMeasure_map_iff L.continuous.measurable.aemeasurable).mpr
          inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(ProbabilityTheory.gaussianReal 0 avar).map id,
        (Measure.isProbabilityMeasure_map_iff aemeasurable_id).mpr inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (by simp [hL_map])
  have h_lhs :
      (fun n : ℕ ↦ (⟨PStar.map (fun x ↦ L (Real.sqrt n • (thetaHat n x - thetaStar))),
        (Measure.isProbabilityMeasure_map_iff
          (L.continuous.measurable.comp_aemeasurable
            (((hbvm.thetaHat_meas n).sub measurable_const).const_smul
              (Real.sqrt n)).aemeasurable)).mpr inferInstance⟩ : ProbabilityMeasure ℝ)) =
      fun n : ℕ ↦ ⟨PStar.map (fun ω ↦ ⟪v, Real.sqrt n • (thetaHat n ω - thetaStar)⟫),
        (Measure.isProbabilityMeasure_map_iff
          ((innerSL ℝ v).continuous.measurable.comp_aemeasurable
            (((hbvm.thetaHat_meas n).sub measurable_const).const_smul
              (Real.sqrt n)).aemeasurable)).mpr inferInstance⟩ :=
    funext fun _ ↦ ProbabilityMeasure.toMeasure_injective rfl
  change Tendsto _ atTop (𝓝 _); rw [← h_lhs, ← hpm]; exact h_clt_L.tendsto

private lemma postMean_diff_sub_inner_bound
    (hTheta_compact : IsCompact Theta)
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar)
    {g : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hg_meas : Measurable g)
    {C : ℝ} (hg_bdd : ∀ θ ∈ Theta, |g θ| ≤ C)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (h_taylor : ∀ θ, ‖θ - thetaStar‖ ≤ δ →
      |g θ - g thetaStar - ⟪gradient g thetaStar, θ - thetaStar⟫| ≤ ε * ‖θ - thetaStar‖)
    {M : ℝ} (hM : 1 ≤ M) {ω : ℕ → Z} {N : ℕ} (hN : 1 ≤ N)
    (hnorm_ne : markovPostNorm Theta h₁ h r ω N ≠ 0)
    (hB_le : ‖Real.sqrt N • (thetaHat N ω - thetaStar)‖ ≤ M)
    (hm2_le : (∫ τ : EuclideanSpace ℝ (Fin dTheta), ‖τ‖ ^ 2 *
      localPostDensity Theta (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) N τ) ≤ M)
    (h_sqrt_le : (Real.sqrt N)⁻¹ * M ≤ δ / 2) :
    |Real.sqrt N * ((∫ θ in Theta, g θ * markovPostDensity Theta h₁ h r ω N θ) - g thetaStar) -
      (⟪gradient g thetaStar, Real.sqrt N • (thetaHat N ω - thetaStar)⟫ +
        ⟪gradient g thetaStar, ∫ τ : EuclideanSpace ℝ (Fin dTheta),
          localPostDensity Theta (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) N τ •
            τ⟫)| ≤
      ε * (M + Real.sqrt M) +
        ((2 * C * Real.sqrt N + ‖gradient g thetaStar‖ * M) * (4 / (δ ^ 2 * N)) +
          ‖gradient g thetaStar‖ * (2 / (δ * Real.sqrt N))) * M := by
  obtain ⟨hint, h_norm1⟩ :=
    integrableOn_markovPostDensity_and_integral_eq_one_of_norm_ne_zero hnorm_ne
  have hm := integrable_localPostDensity_and_moments hTheta_compact hbvm hN hint
  set rN := localPostDensity Theta (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) N
  set B : EuclideanSpace ℝ (Fin dTheta) := Real.sqrt N • (thetaHat N ω - thetaStar)
  set grad : EuclideanSpace ℝ (Fin dTheta) := gradient g thetaStar
  let θτ : EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dTheta) :=
    fun τ ↦ thetaHat N ω + (Real.sqrt N)⁻¹ • τ
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hrN_nn : ∀ τ, 0 ≤ rN τ := fun τ ↦ localPostDensity_nonneg Theta
    (markovPostDensity_nonneg Theta hbvm.h₁_nonneg hbvm.h_nonneg hbvm.r_nonneg ω N) _ N τ
  have hrN_int1 : ∫ τ, rN τ = 1 := by
    have h1 := integral_localPostDensity_mul_eq Theta hTheta_compact.measurableSet
      (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) hN (fun _ ↦ (1 : ℝ))
    simp_rw [one_mul] at h1; exact h1.symm.trans h_norm1
  have h_g_int : Integrable (fun τ ↦ g (θτ τ) * rN τ) := by
    refine (hm.1.norm.const_mul C).mono'
      ((hg_meas.comp ((measurable_const_add _).comp
        (measurable_id.const_smul (Real.sqrt N)⁻¹))).aestronglyMeasurable.mul
        hm.1.aestronglyMeasurable) (.of_forall fun τ ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hrN_nn τ)]
    by_cases hr0 : rN τ = 0
    · simp [hr0]
    · have hmem : θτ τ ∈ Theta := by
        by_contra hnot; exact hr0 (localPostDensity_of_not_mem (fun h ↦ hnot h.2))
      exact mul_le_mul_of_nonneg_right (hg_bdd _ hmem) (hrN_nn τ)
  have h_inner_tau_int : Integrable (fun τ ↦ ⟪grad, τ⟫ * rN τ) := by
    rw [show (fun τ ↦ ⟪grad, τ⟫ * rN τ) = fun τ ↦ (innerSL ℝ grad) (rN τ • τ) by
      ext τ; simp [innerSL_apply_apply, mul_comm]]
    exact (innerSL ℝ grad).integrable_comp hm.2.2.2.1
  let phi : EuclideanSpace ℝ (Fin dTheta) → ℝ := fun τ ↦
    Real.sqrt N * (g (θτ τ) - g thetaStar) - ⟪grad, B + τ⟫
  have h_phi_eq : (fun τ ↦ phi τ * rN τ) = fun τ ↦
      (Real.sqrt N * (g (θτ τ) * rN τ) - (Real.sqrt N * g thetaStar) * rN τ) -
        (⟪grad, B⟫ * rN τ + ⟪grad, τ⟫ * rN τ) := by
    ext τ; dsimp only [phi]; rw [inner_add_right]; ring
  have h_phi_int : Integrable (fun τ ↦ phi τ * rN τ) := by
    rw [h_phi_eq]
    exact ((h_g_int.const_mul _).sub (hm.1.const_mul _)).sub
      ((hm.1.const_mul _).add h_inner_tau_int)
  have h_rem_eq :
      Real.sqrt N * ((∫ θ in Theta, g θ * markovPostDensity Theta h₁ h r ω N θ) - g thetaStar) -
        (⟪grad, B⟫ + ⟪grad, ∫ τ, rN τ • τ⟫) = ∫ τ, phi τ * rN τ := by
    have hcov_g := integral_localPostDensity_mul_eq Theta hTheta_compact.measurableSet
      (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) hN g
    have h_m1_inner : ⟪grad, ∫ τ, rN τ • τ⟫ = ∫ τ, ⟪grad, τ⟫ * rN τ := by
      simpa [innerSL_apply_apply, mul_comm] using
        ((innerSL ℝ grad).integral_comp_comm hm.2.2.2.1).symm
    rw [hcov_g, h_m1_inner]
    have h_int_a : Integrable (fun τ ↦
        Real.sqrt N * (g (θτ τ) * rN τ) - (Real.sqrt N * g thetaStar) * rN τ) :=
      (h_g_int.const_mul _).sub (hm.1.const_mul _)
    have h_int_b : Integrable (fun τ ↦ ⟪grad, B⟫ * rN τ + ⟪grad, τ⟫ * rN τ) :=
      (hm.1.const_mul _).add h_inner_tau_int
    calc Real.sqrt N * ((∫ τ, g (θτ τ) * rN τ) - g thetaStar) -
          (⟪grad, B⟫ + ∫ τ, ⟪grad, τ⟫ * rN τ)
        = (∫ τ, Real.sqrt N * (g (θτ τ) * rN τ)) - (∫ τ, (Real.sqrt N * g thetaStar) * rN τ) -
            ((∫ τ, ⟪grad, B⟫ * rN τ) + ∫ τ, ⟪grad, τ⟫ * rN τ) := by
            simp only [mul_sub, integral_const_mul, hrN_int1, mul_one]
      _ = ∫ τ, (Real.sqrt N * (g (θτ τ) * rN τ) - (Real.sqrt N * g thetaStar) * rN τ) -
            (⟪grad, B⟫ * rN τ + ⟪grad, τ⟫ * rN τ) := by
            rw [← integral_sub (h_g_int.const_mul _) (hm.1.const_mul _),
              ← integral_add (hm.1.const_mul _) h_inner_tau_int,
              ← integral_sub h_int_a h_int_b]
      _ = ∫ τ, phi τ * rN τ := by simp_rw [← h_phi_eq]
  have h_abs_int : Integrable (fun τ ↦ |phi τ| * rN τ) := by
    rw [show (fun τ ↦ |phi τ| * rN τ) = fun τ ↦ ‖phi τ * rN τ‖ by
      ext τ; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hrN_nn τ)]]
    exact h_phi_int.norm
  let S : Set (EuclideanSpace ℝ (Fin dTheta)) := {τ | (Real.sqrt N)⁻¹ * ‖B + τ‖ ≤ δ}
  have hS_meas : MeasurableSet S :=
    measurableSet_le (measurable_const.mul (continuous_const.add continuous_id).norm.measurable)
      measurable_const
  have h_shift (τ : EuclideanSpace ℝ (Fin dTheta)) :
      θτ τ = thetaStar + (Real.sqrt N)⁻¹ • (B + τ) := by
    simp only [θτ, B, smul_add, smul_smul, inv_mul_cancel₀ hsqrt_pos.ne', one_smul]; abel
  have h_norm_int : Integrable (fun τ ↦ ‖τ‖ * rN τ) := by
    rw [show (fun τ ↦ ‖τ‖ * rN τ) = fun τ ↦ ‖rN τ • τ‖ by
      ext τ; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hrN_nn τ), mul_comm]]
    exact hm.2.2.2.1.norm
  have h_int_norm_le : ∫ τ, ‖τ‖ * rN τ ≤ Real.sqrt M := by
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
    have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
    have h_dom : Integrable (fun τ ↦ (2 * Real.sqrt M)⁻¹ * (M * rN τ + ‖τ‖ ^ 2 * rN τ)) :=
      ((hm.1.const_mul M).add hm.2.2.1).const_mul _
    calc ∫ τ, ‖τ‖ * rN τ ≤ ∫ τ, (2 * Real.sqrt M)⁻¹ * (M * rN τ + ‖τ‖ ^ 2 * rN τ) := by
          refine integral_mono h_norm_int h_dom fun τ ↦ ?_
          have h_amgm : 2 * Real.sqrt M * ‖τ‖ ≤ M + ‖τ‖ ^ 2 := by
            have := sq_nonneg (Real.sqrt M - ‖τ‖); nlinarith [Real.sq_sqrt hM_pos.le]
          rw [show ‖τ‖ * rN τ = (2 * Real.sqrt M)⁻¹ * (2 * Real.sqrt M * (‖τ‖ * rN τ)) by
            field_simp [hsqrtM_pos.ne']]
          exact mul_le_mul_of_nonneg_left (by nlinarith [hrN_nn τ]) (by positivity)
      _ = (2 * Real.sqrt M)⁻¹ * (M * (∫ τ, rN τ) + ∫ τ, ‖τ‖ ^ 2 * rN τ) := by
          rw [integral_const_mul, integral_add (hm.1.const_mul M) hm.2.2.1, integral_const_mul]
      _ ≤ (2 * Real.sqrt M)⁻¹ * (M * 1 + M) := by
          rw [hrN_int1]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hm2_le) (by positivity)
      _ = Real.sqrt M := by
          have hsq := Real.mul_self_sqrt hM_pos.le; field_simp [hsqrtM_pos.ne']; linarith
  have hS_bound : ∫ τ in S, |phi τ| * rN τ ≤ ε * (M + Real.sqrt M) := by
    have h_domS : Integrable (fun τ ↦ ε * (M * rN τ + ‖τ‖ * rN τ)) :=
      ((hm.1.const_mul M).add h_norm_int).const_mul ε
    calc ∫ τ in S, |phi τ| * rN τ ≤ ∫ τ in S, ε * (M * rN τ + ‖τ‖ * rN τ) := by
          refine setIntegral_mono_on h_abs_int.integrableOn h_domS.integrableOn hS_meas
            fun τ hτ ↦ ?_
          have h_tay := h_taylor (θτ τ) (by
            simpa only [Set.mem_ofPred_eq, h_shift, add_sub_cancel_left, norm_smul,
              Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos), S] using hτ)
          have h_abs_phi : |phi τ| = Real.sqrt N *
              |g (θτ τ) - g thetaStar - ⟪grad, θτ τ - thetaStar⟫| := by
            rw [← abs_of_pos hsqrt_pos, ← abs_mul]; congr 1
            dsimp only [phi]; rw [h_shift, add_sub_cancel_left, real_inner_smul_right]
            field_simp [hsqrt_pos.ne']
          have h_norm_sum : ‖θτ τ - thetaStar‖ ≤ (Real.sqrt N)⁻¹ * (M + ‖τ‖) := by
            rw [h_shift, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hsqrt_pos)]
            exact mul_le_mul_of_nonneg_left ((norm_add_le B τ).trans (add_le_add hB_le le_rfl))
              (inv_nonneg.mpr hsqrt_pos.le)
          have h_phi_le : |phi τ| ≤ ε * (M + ‖τ‖) := by
            rw [h_abs_phi]
            calc Real.sqrt N * |g (θτ τ) - g thetaStar - ⟪grad, θτ τ - thetaStar⟫|
                ≤ Real.sqrt N * (ε * ((Real.sqrt N)⁻¹ * (M + ‖τ‖))) :=
                  mul_le_mul_of_nonneg_left
                    (h_tay.trans (mul_le_mul_of_nonneg_left h_norm_sum hε.le))
                    hsqrt_pos.le
              _ = ε * (M + ‖τ‖) := by field_simp [hsqrt_pos.ne']
          nlinarith [hrN_nn τ]
      _ ≤ ∫ τ, ε * (M * rN τ + ‖τ‖ * rN τ) := setIntegral_le_integral h_domS (.of_forall fun τ ↦
          mul_nonneg hε.le (add_nonneg (mul_nonneg (by linarith) (hrN_nn τ))
            (mul_nonneg (norm_nonneg _) (hrN_nn τ))))
      _ = ε * (M * (∫ τ, rN τ) + ∫ τ, ‖τ‖ * rN τ) := by
          rw [integral_const_mul, integral_add (hm.1.const_mul M) h_norm_int, integral_const_mul]
      _ ≤ ε * (M + Real.sqrt M) := by
          rw [hrN_int1, mul_one]
          exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h_int_norm_le) hε.le
  have hSc_bound : ∫ τ in Sᶜ, |phi τ| * rN τ ≤
      ((2 * C * Real.sqrt N + ‖grad‖ * M) * (4 / (δ ^ 2 * N)) +
        ‖grad‖ * (2 / (δ * Real.sqrt N))) * M := by
    let c_tail : ℝ := (2 * C * Real.sqrt N + ‖grad‖ * M) * (4 / (δ ^ 2 * N)) +
      ‖grad‖ * (2 / (δ * Real.sqrt N))
    have hθstar : thetaStar ∈ Theta := interior_subset hbvm.thetaStar_mem_interior
    have hC_nn : 0 ≤ C := (abs_nonneg (g thetaStar)).trans (hg_bdd _ hθstar)
    have hc_nn : 0 ≤ c_tail := by positivity
    have h_domSc : Integrable (fun τ ↦ c_tail * (‖τ‖ ^ 2 * rN τ)) := hm.2.2.1.const_mul c_tail
    calc ∫ τ in Sᶜ, |phi τ| * rN τ ≤ ∫ τ in Sᶜ, c_tail * (‖τ‖ ^ 2 * rN τ) := by
          refine setIntegral_mono_on h_abs_int.integrableOn h_domSc.integrableOn hS_meas.compl
            fun τ hτ ↦ ?_
          by_cases hr0 : rN τ = 0
          · simp [hr0]
          · have hmem : θτ τ ∈ Theta := by
              by_contra hnot; exact hr0 (localPostDensity_of_not_mem (fun h ↦ hnot h.2))
            have h_gt_a : (δ / 2) * Real.sqrt N < ‖τ‖ := by
              have h_not : δ < (Real.sqrt N)⁻¹ * ‖B + τ‖ := by
                simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, S] using hτ
              have h_mul : δ * Real.sqrt N < ‖B + τ‖ := by
                calc δ * Real.sqrt N < ((Real.sqrt N)⁻¹ * ‖B + τ‖) * Real.sqrt N :=
                      mul_lt_mul_of_pos_right h_not hsqrt_pos
                  _ = ‖B + τ‖ := by field_simp [hsqrt_pos.ne']
              have hM_half : M ≤ (δ / 2) * Real.sqrt N := by
                calc M = Real.sqrt N * ((Real.sqrt N)⁻¹ * M) := by field_simp [hsqrt_pos.ne']
                  _ ≤ (δ / 2) * Real.sqrt N := by
                      nlinarith [mul_le_mul_of_nonneg_left h_sqrt_le hsqrt_pos.le]
              linarith [norm_add_le B τ]
            have ha_pos : 0 < (δ / 2) * Real.sqrt N := by positivity
            have h_one_le : 1 ≤ (4 / (δ ^ 2 * N)) * ‖τ‖ ^ 2 := by
              have hsq : δ ^ 2 * N / 4 < ‖τ‖ ^ 2 := by
                have h1 : ((δ / 2) * Real.sqrt N) ^ 2 < ‖τ‖ ^ 2 := by nlinarith [norm_nonneg τ]
                rwa [mul_pow, div_pow, Real.sq_sqrt hN_pos.le,
                  show δ ^ 2 / 2 ^ 2 * N = δ ^ 2 * N / 4 by ring] at h1
              calc (1 : ℝ) = (4 / (δ ^ 2 * N)) * (δ ^ 2 * N / 4) := by
                    field_simp [(by positivity : 0 < δ ^ 2 * N).ne']
                _ ≤ (4 / (δ ^ 2 * N)) * ‖τ‖ ^ 2 := mul_le_mul_of_nonneg_left hsq.le (by positivity)
            have h_norm_le_sq : ‖τ‖ ≤ (2 / (δ * Real.sqrt N)) * ‖τ‖ ^ 2 := by
              have hmul : ((δ / 2) * Real.sqrt N) * ‖τ‖ ≤ ‖τ‖ ^ 2 := by nlinarith [norm_nonneg τ]
              calc ‖τ‖ = (2 / (δ * Real.sqrt N)) * (((δ / 2) * Real.sqrt N) * ‖τ‖) := by
                    field_simp [(by positivity : 0 < δ * Real.sqrt N).ne']
                _ ≤ (2 / (δ * Real.sqrt N)) * ‖τ‖ ^ 2 :=
                    mul_le_mul_of_nonneg_left hmul (by positivity)
            have h_phi_le : |phi τ| ≤ 2 * C * Real.sqrt N + ‖grad‖ * M + ‖grad‖ * ‖τ‖ := by
              have h_diff_le : |g (θτ τ) - g thetaStar| ≤ 2 * C := by
                linarith [abs_sub (g (θτ τ)) (g thetaStar), hg_bdd _ hmem, hg_bdd _ hθstar]
              have h_inner_le : |⟪grad, B + τ⟫| ≤ ‖grad‖ * M + ‖grad‖ * ‖τ‖ :=
                (abs_real_inner_le_norm grad (B + τ)).trans
                  ((mul_le_mul_of_nonneg_left ((norm_add_le B τ).trans (add_le_add hB_le le_rfl))
                    (norm_nonneg _)).trans_eq (by ring))
              calc |phi τ| ≤ Real.sqrt N * |g (θτ τ) - g thetaStar| + |⟪grad, B + τ⟫| := by
                      simpa [abs_mul, abs_of_pos hsqrt_pos] using
                        abs_sub (Real.sqrt N * (g (θτ τ) - g thetaStar)) ⟪grad, B + τ⟫
                _ ≤ 2 * C * Real.sqrt N + ‖grad‖ * M + ‖grad‖ * ‖τ‖ := by
                      nlinarith [mul_le_mul_of_nonneg_left h_diff_le hsqrt_pos.le]
            have h1 := mul_le_mul_of_nonneg_left h_one_le
              (show 0 ≤ 2 * C * Real.sqrt N + ‖grad‖ * M by positivity)
            have h2 := mul_le_mul_of_nonneg_left h_norm_le_sq (norm_nonneg grad)
            have h_phi_c : |phi τ| ≤ c_tail * ‖τ‖ ^ 2 := by dsimp only [c_tail]; nlinarith
            nlinarith [hrN_nn τ]
      _ ≤ ∫ τ, c_tail * (‖τ‖ ^ 2 * rN τ) := setIntegral_le_integral h_domSc
          (.of_forall fun τ ↦ mul_nonneg hc_nn (mul_nonneg (sq_nonneg _) (hrN_nn τ)))
      _ = c_tail * ∫ τ, ‖τ‖ ^ 2 * rN τ := integral_const_mul _ _
      _ ≤ c_tail * M := mul_le_mul_of_nonneg_left hm2_le hc_nn
  rw [h_rem_eq, ← Real.norm_eq_abs]
  calc ‖∫ τ, phi τ * rN τ‖ ≤ ∫ τ, ‖phi τ * rN τ‖ := norm_integral_le_integral_norm _
    _ = ∫ τ, |phi τ| * rN τ := integral_congr_ae (.of_forall fun τ ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hrN_nn τ)])
    _ = (∫ τ in S, |phi τ| * rN τ) + ∫ τ in Sᶜ, |phi τ| * rN τ :=
        (integral_add_compl hS_meas h_abs_int).symm
    _ ≤ ε * (M + Real.sqrt M) +
          ((2 * C * Real.sqrt N + ‖grad‖ * M) * (4 / (δ ^ 2 * N)) +
            ‖grad‖ * (2 / (δ * Real.sqrt N))) * M := add_le_add hS_bound hSc_bound

end HelpersDelta

/-- **Posterior delta method**:
under compact $\Theta$, weighted local Bernstein--von Mises approximation
(`WeightedBvMAssumptions`), and a measurable function $g : \mathbb{R}^d \to \mathbb{R}$ bounded on
$\Theta$ and differentiable at $\theta^* \in \mathrm{int}(\Theta)$,
$$N^{1/2}\big(\mathbb{E}_{\theta \sim \mathsf{r}_N}[g(\theta)] - g(\theta^*)\big)
\overset{\mathfrak{P}^*}{\rightsquigarrow}
\mathcal{N}\big(0, \nabla g(\theta^*)^\top \mathfrak{I}(\theta^*)^{-1} \nabla g(\theta^*)\big),$$
parameterized by an explicit nonnegative asymptotic variance `avar : ℝ≥0`. -/
theorem tendstoInDistribution_postMean_of_weightedBvM_of_avar
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))} (hTheta_compact : IsCompact Theta)
    {h₁ : Z → EuclideanSpace ℝ (Fin dTheta) → ℝ} {h : Z → Z → EuclideanSpace ℝ (Fin dTheta) → ℝ}
    {r : EuclideanSpace ℝ (Fin dTheta) → ℝ} {PStar : Measure (ℕ → Z)} [IsProbabilityMeasure PStar]
    {I_mat : Matrix (Fin dTheta) (Fin dTheta) ℝ}
    {thetaHat : ℕ → (ℕ → Z) → EuclideanSpace ℝ (Fin dTheta)}
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar)
    {g : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ θ ∈ Theta, |g θ| ≤ C) (hg_diff : DifferentiableAt ℝ g thetaStar)
    (avar : ℝ≥0)
    (h_avar : (avar : ℝ) =
      dotProduct (gradient g thetaStar).ofLp (I_mat⁻¹.mulVec (gradient g thetaStar).ofLp)) :
    MeasureTheory.TendstoInDistribution
      (fun (N : ℕ) (ω : ℕ → Z) ↦
        Real.sqrt N * ((∫ θ in Theta, g θ * markovPostDensity Theta h₁ h r ω N θ) - g thetaStar))
      atTop id (fun _ ↦ PStar) (ProbabilityTheory.gaussianReal 0 avar) := by
  refine tendstoInDistribution_of_tendsto_measure_dist_ge
    (tendstoInDistribution_inner_grad_clt hbvm (gradient g thetaStar) avar h_avar)
    (fun N ↦ (((measurable_integral_mul_markovPostDensity hbvm hg_meas N).sub
      measurable_const).const_mul (Real.sqrt N)).aemeasurable) ?_
  intro ε_tail hε_tail; rw [Metric.tendsto_nhds]; intro ε_prob hε_prob
  obtain ⟨M₀, _, hB_ev⟩ := ((isStochasticBigO_iff_measureReal _ _ _ _).mp
    (clt_thetaHat_isStochasticBigO hbvm)).2 (ε_prob / 3) (by positivity)
  let c₂ : ℝ := ∫ τ : EuclideanSpace ℝ (Fin dTheta), ‖τ‖ ^ 2 *
    TauCeti.Probability.multivariateGaussianPDFReal 0 I_mat⁻¹ τ
  let M : ℝ := max M₀ (c₂ + 1)
  have hc₂_nn : 0 ≤ c₂ :=
    integral_nonneg (μ := (volume : Measure (EuclideanSpace ℝ (Fin dTheta)))) fun τ ↦
      mul_nonneg (sq_nonneg ‖τ‖)
        (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 I_mat⁻¹ τ)
  have hM_ge1 : 1 ≤ M := le_trans (by linarith) (le_max_right M₀ (c₂ + 1))
  have hc₂_lt : c₂ < M := lt_of_lt_of_le (lt_add_one c₂) (le_max_right M₀ (c₂ + 1))
  have hM₀_le : M₀ ≤ M := le_max_left M₀ (c₂ + 1)
  obtain ⟨C₀, hC₀⟩ := hg_bdd
  let C : ℝ := max C₀ 1
  have hg_bdd' : ∀ θ ∈ Theta, |g θ| ≤ C := fun θ hθ ↦ (hC₀ θ hθ).trans (le_max_left C₀ 1)
  have h_denom_pos : 0 < M + Real.sqrt M := by positivity
  let ε : ℝ := (ε_tail / 5) / (M + Real.sqrt M)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨r_tay, hr_tay_pos, hr_tay⟩ := Metric.mem_nhds_iff.mp
    ((hasGradientAt_iff_isLittleO.mp hg_diff.hasGradientAt).bound hε_pos)
  let δ : ℝ := r_tay / 2; have hδ_pos : 0 < δ := half_pos hr_tay_pos
  have h_taylor : ∀ θ, ‖θ - thetaStar‖ ≤ δ →
      |g θ - g thetaStar - ⟪gradient g thetaStar, θ - thetaStar⟫| ≤ ε * ‖θ - thetaStar‖ := by
    intro θ hθ
    have hmem : θ ∈ Metric.ball thetaStar r_tay := by
      rw [Metric.mem_ball, dist_eq_norm]; dsimp only [δ] at hθ; linarith
    simpa only [Real.norm_eq_abs, Set.mem_ofPred_eq] using hr_tay hmem
  let m1 : ℕ → (ℕ → Z) → EuclideanSpace ℝ (Fin dTheta) := fun N ω ↦
    ∫ τ, localPostDensity Theta (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) N τ • τ
  let m2 : ℕ → (ℕ → Z) → ℝ := fun N ω ↦
    ∫ τ, ‖τ‖ ^ 2 * localPostDensity Theta (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) N τ
  let P_ev : ℕ → (ℕ → Z) → Prop := fun N ω ↦
    1 ≤ N ∧ markovPostNorm Theta h₁ h r ω N ≠ 0 ∧
      ‖gradient g thetaStar‖ * ‖m1 N ω‖ < ε_tail / 2 ∧ m2 N ω ≤ M
  have hP_meas : ∀ N, MeasurableSet {ω | P_ev N ω} := fun N ↦
    (show MeasurableSet {ω : ℕ → Z | 1 ≤ N} from by by_cases hN : 1 ≤ N <;> simp [hN]).inter
      (((measurableSet_singleton 0).compl.preimage (measurable_markovPostNorm hbvm N)).inter
        ((measurableSet_lt (measurable_const.mul
          (measurable_integral_smul_localPostDensity hTheta_compact.measurableSet hbvm N).norm)
          measurable_const).inter
          (measurableSet_le (measurable_integral_norm_sq_localPostDensity
            hTheta_compact.measurableSet hbvm N) measurable_const)))
  have hP_ae : ∀ᵐ ω ∂PStar, ∀ᶠ N in atTop, P_ev N ω := by
    filter_upwards [ae_eventually_markovPostNorm_ne_zero hbvm,
      ae_tendsto_localPostDensity_moments hTheta_compact hbvm] with ω h_ne ⟨hm1_lim, hm2_lim⟩
    have hm1_norm : Tendsto (fun N ↦ ‖gradient g thetaStar‖ * ‖m1 N ω‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hm1_lim.norm)
    filter_upwards [eventually_ge_atTop 1, h_ne,
      hm1_norm.eventually (gt_mem_nhds (half_pos hε_tail)),
      hm2_lim.eventually (ge_mem_nhds hc₂_lt)] with N hN hne hm1_lt hm2_le
    exact ⟨hN, hne, hm1_lt, hm2_le⟩
  have hP_compl_ev := (tendsto_measureReal_compl_of_ae_eventually hP_meas hP_ae).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < ε_prob / 3))
  have h_inv_sqrt : Tendsto (fun N : ℕ ↦ (Real.sqrt N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h_sqrt_ev : ∀ᶠ N : ℕ in atTop, (Real.sqrt N)⁻¹ * M ≤ δ / 2 :=
    (((by simpa using h_inv_sqrt.mul tendsto_const_nhds :
      Tendsto (fun N : ℕ ↦ (Real.sqrt N)⁻¹ * M) atTop (𝓝 0)).eventually
      (gt_mem_nhds (half_pos hδ_pos))).mono fun _ h ↦ h.le)
  have h_rem_ev : ∀ᶠ N : ℕ in atTop,
      ((2 * C * Real.sqrt N + ‖gradient g thetaStar‖ * M) * (4 / (δ ^ 2 * N)) +
        ‖gradient g thetaStar‖ * (2 / (δ * Real.sqrt N))) * M < ε_tail / 4 := by
    have h_sqrt_div_N : Tendsto (fun N : ℕ ↦ Real.sqrt N / (N : ℝ)) atTop (𝓝 0) :=
      h_inv_sqrt.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ by
        have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
        field_simp [hN_pos.ne', (Real.sqrt_pos.mpr hN_pos).ne']
        exact (Real.sq_sqrt hN_pos.le).symm)
    have h0 : Tendsto (fun N : ℕ ↦ ((8 * C / δ ^ 2) * (Real.sqrt N / (N : ℝ)) +
        (4 * ‖gradient g thetaStar‖ * M / δ ^ 2) * (N : ℝ)⁻¹ +
        (2 * ‖gradient g thetaStar‖ / δ) * (Real.sqrt N)⁻¹) * M) atTop (𝓝 0) := by
      simpa using ((((tendsto_const_nhds.mul h_sqrt_div_N).add (tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))).add
        (tendsto_const_nhds.mul h_inv_sqrt)).mul tendsto_const_nhds)
    exact (h0.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ by
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
      field_simp [hδ_pos.ne', hN_pos.ne', (Real.sqrt_pos.mpr hN_pos).ne']; ring)).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < ε_tail / 4))
  filter_upwards [hB_ev, hP_compl_ev, h_sqrt_ev, h_rem_ev] with N hB_p hP_p h_sq h_rem
  simp only [abs_one, mul_one] at hB_p
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have h_sub : {ω | ε_tail ≤ dist
      (Real.sqrt N * ((∫ θ in Theta, g θ * markovPostDensity Theta h₁ h r ω N θ) - g thetaStar))
      ⟪gradient g thetaStar, Real.sqrt N • (thetaHat N ω - thetaStar)⟫} ⊆
      {ω | ¬ P_ev N ω} ∪ {ω | M₀ < ‖Real.sqrt N • (thetaHat N ω - thetaStar)‖} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hnot
    rcases hnot with ⟨⟨hN1, hnorm_ne, hm1_lt, hm2_le⟩, hB_le₀⟩
    have h_bd := postMean_diff_sub_inner_bound hTheta_compact hbvm hg_meas hg_bdd'
      hε_pos hδ_pos h_taylor hM_ge1 hN1 hnorm_ne (hB_le₀.trans hM₀_le) hm2_le h_sq
    have h_eps_eq : ε * (M + Real.sqrt M) = ε_tail / 5 := by
      dsimp only [ε]; field_simp [h_denom_pos.ne']
    have h_m1_inner := abs_real_inner_le_norm (gradient g thetaStar) (m1 N ω)
    have h_eq : Real.sqrt N * ((∫ θ in Theta, g θ * markovPostDensity Theta h₁ h r ω N θ) -
          g thetaStar) - ⟪gradient g thetaStar, Real.sqrt N • (thetaHat N ω - thetaStar)⟫ =
        (Real.sqrt N * ((∫ θ in Theta, g θ * markovPostDensity Theta h₁ h r ω N θ) -
          g thetaStar) - (⟪gradient g thetaStar, Real.sqrt N • (thetaHat N ω - thetaStar)⟫ +
            ⟪gradient g thetaStar, m1 N ω⟫)) + ⟪gradient g thetaStar, m1 N ω⟫ := by ring
    have h_tri := h_eq ▸ abs_add_le _ ⟪gradient g thetaStar, m1 N ω⟫
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω; linarith
  have h_le := (measureReal_mono h_sub (measure_ne_top PStar _)).trans (measureReal_union_le _ _)
  linarith

/-- **Posterior delta method**:
canonical-variance form of `tendstoInDistribution_postMean_of_weightedBvM_of_avar`. -/
theorem tendstoInDistribution_postMean_of_weightedBvM {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (hTheta_compact : IsCompact Theta) {h₁ : Z → EuclideanSpace ℝ (Fin dTheta) → ℝ}
    {h : Z → Z → EuclideanSpace ℝ (Fin dTheta) → ℝ} {r : EuclideanSpace ℝ (Fin dTheta) → ℝ}
    {PStar : Measure (ℕ → Z)} [IsProbabilityMeasure PStar]
    {I_mat : Matrix (Fin dTheta) (Fin dTheta) ℝ}
    {thetaHat : ℕ → (ℕ → Z) → EuclideanSpace ℝ (Fin dTheta)}
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar)
    {g : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ θ ∈ Theta, |g θ| ≤ C) (hg_diff : DifferentiableAt ℝ g thetaStar) :
    let avar : ℝ≥0 :=
      ⟨dotProduct (gradient g thetaStar).ofLp (I_mat⁻¹.mulVec (gradient g thetaStar).ofLp),
        hbvm.dotProduct_fisherInv_mulVec_nonneg (gradient g thetaStar)⟩
    MeasureTheory.TendstoInDistribution
      (fun (N : ℕ) (ω : ℕ → Z) ↦
        Real.sqrt N * ((∫ θ in Theta, g θ * markovPostDensity Theta h₁ h r ω N θ) - g thetaStar))
      atTop id (fun _ ↦ PStar) (ProbabilityTheory.gaussianReal 0 avar) :=
  tendstoInDistribution_postMean_of_weightedBvM_of_avar hTheta_compact hbvm hg_meas hg_bdd hg_diff
    _ rfl

end PosteriorDeltaMethod

/-! ### 7. Posterior Second-Moment Rate -/

section PosteriorSecondMoment

variable {dTheta : ℕ} {Z : Type*} [MeasurableSpace Z]

section HelpersSecondMoment

variable {Theta : Set (EuclideanSpace ℝ (Fin dTheta))} {h₁ : Z → EuclideanSpace ℝ (Fin dTheta) → ℝ}
  {h : Z → Z → EuclideanSpace ℝ (Fin dTheta) → ℝ} {r : EuclideanSpace ℝ (Fin dTheta) → ℝ}
  {PStar : Measure (ℕ → Z)} [IsProbabilityMeasure PStar]
  {I_mat : Matrix (Fin dTheta) (Fin dTheta) ℝ}
  {thetaHat : ℕ → (ℕ → Z) → EuclideanSpace ℝ (Fin dTheta)}
  {thetaStar : EuclideanSpace ℝ (Fin dTheta)}

/-- Measurability of the posterior squared-distance expectation
$\omega \mapsto \mathbb{E}_{\theta \sim \mathsf{r}_N}[\|\theta - \theta^*\|_2^2]$. -/
lemma measurable_postMean_sq_dist
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar) (N : ℕ) :
    Measurable (fun ω : ℕ → Z ↦
      ∫ θ in Theta, ‖θ - thetaStar‖ ^ 2 * markovPostDensity Theta h₁ h r ω N θ) :=
  measurable_integral_mul_markovPostDensity hbvm
    ((continuous_id.sub continuous_const).norm.pow 2).measurable N

private lemma postMean_sq_dist_le_of_bounds (hTheta_compact : IsCompact Theta)
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar)
    {ω : ℕ → Z} {N : ℕ} (hN : 1 ≤ N) (hnorm_ne : markovPostNorm Theta h₁ h r ω N ≠ 0)
    {K M₀ : ℝ} (hK_pos : 0 < K) (hB_le : ‖Real.sqrt N • (thetaHat N ω - thetaStar)‖ ≤ K)
    (hm2_le : (∫ τ : EuclideanSpace ℝ (Fin dTheta), ‖τ‖ ^ 2 *
      localPostDensity Theta (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) N τ) ≤ M₀) :
    ∫ θ in Theta, ‖θ - thetaStar‖ ^ 2 * markovPostDensity Theta h₁ h r ω N θ ≤
      (2 * K ^ 2 + 2 * M₀) * (N : ℝ)⁻¹ := by
  obtain ⟨hint, h_norm1⟩ :=
    integrableOn_markovPostDensity_and_integral_eq_one_of_norm_ne_zero hnorm_ne
  have hm := integrable_localPostDensity_and_moments hTheta_compact hbvm hN hint
  set rN := localPostDensity Theta (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) N
  set B : EuclideanSpace ℝ (Fin dTheta) := Real.sqrt N • (thetaHat N ω - thetaStar)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hrN_nn : ∀ τ, 0 ≤ rN τ := fun τ ↦ localPostDensity_nonneg Theta
    (markovPostDensity_nonneg Theta hbvm.h₁_nonneg hbvm.h_nonneg hbvm.r_nonneg ω N) _ N τ
  have hrN_int1 : ∫ τ, rN τ = 1 := by
    have h1 := integral_localPostDensity_mul_eq Theta hTheta_compact.measurableSet
      (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) hN (fun _ ↦ (1 : ℝ))
    simp_rw [one_mul] at h1; exact h1.symm.trans h_norm1
  have h_pt (τ : EuclideanSpace ℝ (Fin dTheta)) :
      ‖(thetaHat N ω + (Real.sqrt N)⁻¹ • τ) - thetaStar‖ ^ 2 * rN τ ≤
        (N : ℝ)⁻¹ * (2 * ‖B‖ ^ 2 * rN τ + 2 * (‖τ‖ ^ 2 * rN τ)) := by
    have h_shift : (thetaHat N ω + (Real.sqrt N)⁻¹ • τ) - thetaStar =
        (Real.sqrt N)⁻¹ • (B + τ) := by
      simp only [B, smul_add, smul_smul, inv_mul_cancel₀ hsqrt_pos.ne', one_smul]; abel
    have h_sq : ‖(thetaHat N ω + (Real.sqrt N)⁻¹ • τ) - thetaStar‖ ^ 2 ≤
        (N : ℝ)⁻¹ * (2 * ‖B‖ ^ 2 + 2 * ‖τ‖ ^ 2) := by
      rw [h_shift, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos), mul_pow,
        inv_pow, Real.sq_sqrt hN_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
      have h1 : ‖B + τ‖ ^ 2 ≤ (‖B‖ + ‖τ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le B τ) 2
      nlinarith [sq_nonneg (‖B‖ - ‖τ‖)]
    nlinarith [hrN_nn τ]
  have h_dom : Integrable (fun τ ↦ (N : ℝ)⁻¹ * (2 * ‖B‖ ^ 2 * rN τ + 2 * (‖τ‖ ^ 2 * rN τ))) :=
    ((hm.1.const_mul (2 * ‖B‖ ^ 2)).add (hm.2.2.1.const_mul 2)).const_mul (N : ℝ)⁻¹
  have h_int_sq :
      Integrable (fun τ ↦ ‖(thetaHat N ω + (Real.sqrt N)⁻¹ • τ) - thetaStar‖ ^ 2 * rN τ) :=
    h_dom.mono' ((((continuous_const.add
      (continuous_id.const_smul (Real.sqrt N)⁻¹)).sub continuous_const).norm.pow
        2).aestronglyMeasurable.mul hm.1.aestronglyMeasurable) (.of_forall fun τ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hrN_nn τ))]
      exact h_pt τ)
  rw [integral_localPostDensity_mul_eq Theta hTheta_compact.measurableSet
    (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) hN (fun θ ↦ ‖θ - thetaStar‖ ^ 2)]
  calc ∫ τ, ‖(thetaHat N ω + (Real.sqrt N)⁻¹ • τ) - thetaStar‖ ^ 2 * rN τ
      ≤ ∫ τ, (N : ℝ)⁻¹ * (2 * ‖B‖ ^ 2 * rN τ + 2 * (‖τ‖ ^ 2 * rN τ)) :=
        integral_mono h_int_sq h_dom h_pt
    _ = (N : ℝ)⁻¹ * (2 * ‖B‖ ^ 2 * (∫ τ, rN τ) + 2 * ∫ τ, ‖τ‖ ^ 2 * rN τ) := by
        rw [integral_const_mul, integral_add (hm.1.const_mul _) (hm.2.2.1.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ (N : ℝ)⁻¹ * (2 * K ^ 2 * 1 + 2 * M₀) := by
        rw [hrN_int1]; refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
        have hBsq : ‖B‖ ^ 2 ≤ K ^ 2 := by nlinarith [norm_nonneg B, hK_pos]
        linarith
    _ = (2 * K ^ 2 + 2 * M₀) * (N : ℝ)⁻¹ := by ring

end HelpersSecondMoment

/-- Tail-bound form of the posterior second-moment rate:
for every $\varepsilon > 0$ there exists $M > 0$ such that for all sufficiently large $N$,
$\mathfrak{P}^*(\{\mathbb{E}_{\theta \sim \mathsf{r}_N}[\|\theta - \theta^*\|_2^2] > M N^{-1}\})
< \varepsilon$. -/
theorem eventually_measureReal_postMean_sq_dist_gt_lt {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (hTheta_compact : IsCompact Theta) {h₁ : Z → EuclideanSpace ℝ (Fin dTheta) → ℝ}
    {h : Z → Z → EuclideanSpace ℝ (Fin dTheta) → ℝ} {r : EuclideanSpace ℝ (Fin dTheta) → ℝ}
    {PStar : Measure (ℕ → Z)} [IsProbabilityMeasure PStar]
    {I_mat : Matrix (Fin dTheta) (Fin dTheta) ℝ}
    {thetaHat : ℕ → (ℕ → Z) → EuclideanSpace ℝ (Fin dTheta)}
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop,
      PStar.real {ω | M * (N : ℝ)⁻¹ <
        ∫ θ in Theta, ‖θ - thetaStar‖ ^ 2 * markovPostDensity Theta h₁ h r ω N θ} < ε := by
  obtain ⟨K, hK_pos, hB_ev⟩ := ((isStochasticBigO_iff_measureReal _ _ _ _).mp
    (clt_thetaHat_isStochasticBigO hbvm)).2 (ε / 2) (half_pos hε)
  let c₂ : ℝ := ∫ τ : EuclideanSpace ℝ (Fin dTheta), ‖τ‖ ^ 2 *
    TauCeti.Probability.multivariateGaussianPDFReal 0 I_mat⁻¹ τ
  let M₀ : ℝ := c₂ + 1
  have hc₂_nn : 0 ≤ c₂ :=
    integral_nonneg (μ := (volume : Measure (EuclideanSpace ℝ (Fin dTheta)))) fun τ ↦
      mul_nonneg (sq_nonneg ‖τ‖)
        (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 I_mat⁻¹ τ)
  have hM₀_pos : 0 < M₀ := by linarith
  let m2 : ℕ → (ℕ → Z) → ℝ := fun N ω ↦
    ∫ τ, ‖τ‖ ^ 2 * localPostDensity Theta (markovPostDensity Theta h₁ h r ω N) (thetaHat N ω) N τ
  let P_ev : ℕ → (ℕ → Z) → Prop := fun N ω ↦
    1 ≤ N ∧ markovPostNorm Theta h₁ h r ω N ≠ 0 ∧ m2 N ω ≤ M₀
  have hP_meas : ∀ N, MeasurableSet {ω | P_ev N ω} := fun N ↦
    (show MeasurableSet {ω : ℕ → Z | 1 ≤ N} from by by_cases hN : 1 ≤ N <;> simp [hN]).inter
      (((measurableSet_singleton 0).compl.preimage (measurable_markovPostNorm hbvm N)).inter
        (measurableSet_le
          (measurable_integral_norm_sq_localPostDensity hTheta_compact.measurableSet hbvm N)
          measurable_const))
  have hP_ae : ∀ᵐ ω ∂PStar, ∀ᶠ N in atTop, P_ev N ω := by
    filter_upwards [ae_eventually_markovPostNorm_ne_zero hbvm,
      ae_tendsto_localPostDensity_moments hTheta_compact hbvm] with ω h_ne ⟨_, hm2_lim⟩
    filter_upwards [eventually_ge_atTop 1, h_ne,
      hm2_lim.eventually (ge_mem_nhds (lt_add_one c₂))] with N hN hne hm2_le
    exact ⟨hN, hne, hm2_le⟩
  have hP_compl_ev := (tendsto_measureReal_compl_of_ae_eventually hP_meas hP_ae).eventually
    (gt_mem_nhds (half_pos hε))
  refine ⟨2 * K ^ 2 + 2 * M₀, by positivity, ?_⟩
  filter_upwards [hB_ev, hP_compl_ev] with N hB_p hP_p
  have h_sub : {ω | (2 * K ^ 2 + 2 * M₀) * (N : ℝ)⁻¹ <
      ∫ θ in Theta, ‖θ - thetaStar‖ ^ 2 * markovPostDensity Theta h₁ h r ω N θ} ⊆
      {ω | ¬ P_ev N ω} ∪ {ω | K * |(1 : ℝ)| < ‖Real.sqrt N • (thetaHat N ω - thetaStar)‖} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt, abs_one, mul_one] at hnot
    rcases hnot with ⟨⟨hN1, hnorm_ne, hm2_le⟩, hB_le⟩
    exact not_lt_of_ge
      (postMean_sq_dist_le_of_bounds hTheta_compact hbvm hN1 hnorm_ne hK_pos hB_le hm2_le) hω
  have h_le := (measureReal_mono h_sub (measure_ne_top PStar _)).trans (measureReal_union_le _ _)
  linarith

/-- **Posterior second-moment rate**:
under compact $\Theta$ and weighted local Bernstein--von Mises approximation
(`WeightedBvMAssumptions`),
$$\mathbb{E}_{\theta \sim \mathsf{r}_N}[\|\theta - \theta^*\|_2^2] =
  O_{\mathfrak{P}^*}(N^{-1}).$$ -/
theorem isStochasticBigO_postMean_sq_dist_of_weightedBvM
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))} (hTheta_compact : IsCompact Theta)
    {h₁ : Z → EuclideanSpace ℝ (Fin dTheta) → ℝ}
    {h : Z → Z → EuclideanSpace ℝ (Fin dTheta) → ℝ} {r : EuclideanSpace ℝ (Fin dTheta) → ℝ}
    {PStar : Measure (ℕ → Z)} [IsProbabilityMeasure PStar]
    {I_mat : Matrix (Fin dTheta) (Fin dTheta) ℝ}
    {thetaHat : ℕ → (ℕ → Z) → EuclideanSpace ℝ (Fin dTheta)}
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (hbvm : WeightedBvMAssumptions Theta h₁ h r PStar I_mat thetaHat thetaStar) :
    IsStochasticBigO atTop PStar
      (fun (N : ℕ) (ω : ℕ → Z) ↦
        ∫ θ in Theta, ‖θ - thetaStar‖ ^ 2 * markovPostDensity Theta h₁ h r ω N θ)
      (fun N ↦ (N : ℝ)⁻¹) := by
  refine (isStochasticBigO_iff_measureReal atTop PStar _ _).mpr
    ⟨measurable_postMean_sq_dist hbvm, fun ε hε ↦ ?_⟩
  obtain ⟨M, hM_pos, hev⟩ := eventually_measureReal_postMean_sq_dist_gt_lt hTheta_compact hbvm hε
  refine ⟨M, hM_pos, hev.mono fun N hN ↦
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top PStar _)).trans hN.le⟩
  have hnn : 0 ≤ ∫ θ in Theta, ‖θ - thetaStar‖ ^ 2 * markovPostDensity Theta h₁ h r ω N θ :=
    setIntegral_nonneg hTheta_compact.measurableSet fun θ _ ↦ mul_nonneg (sq_nonneg _)
      (markovPostDensity_nonneg Theta hbvm.h₁_nonneg hbvm.h_nonneg hbvm.r_nonneg ω N θ)
  simpa only [Set.mem_ofPred_eq, Real.norm_of_nonneg hnn,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N))] using hω

end PosteriorSecondMoment

end Papers.arxiv_2602_22047
