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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2602_22047.PosteriorAndValueConsistency
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Regularity Assumptions for Asymptotics and Linear-Gaussian Regression Example

Formalization of Section 4.2 (`\label{assume:infinite-horizon-2}`, Example 2) of Johannes Milz,
Alexander Shapiro, and
Enlu Zhou, *Stochastic Optimal Control with Side Information and Bayesian Learning*
(`arXiv:2602.22047v2`).

## Main declarations

* `Papers.arxiv_2602_22047.paramProcessLaw`: path-space probability law $\mathbb{P}_\theta$
  under parameter $\theta \in \Theta$.
* `Papers.arxiv_2602_22047.scoreVec`: score vector $s(\xi \mid \eta, \theta) =
  \nabla_\theta \log f(\xi \mid \eta, \theta)$.
* `Papers.arxiv_2602_22047.condFisherMatrix`, `Papers.arxiv_2602_22047.fisherMatrix`:
  conditional Fisher information $I(\theta; \eta)$ and stationary-averaged Fisher information
  $I(\theta) = \sum_{h \in \mathcal{H}} \nu_\eta(h) I(\theta; h)$.
* `BvMAssumptions`: Assumption 4.2 regularity assumptions for Bernstein--von Mises asymptotic
  normality.
* `Papers.arxiv_2602_22047.linGaussMean`, `Papers.arxiv_2602_22047.linGaussDensity`,
  `Papers.arxiv_2602_22047.isParamDensityFamily_linGaussDensity`,
  `Papers.arxiv_2602_22047.contDiff_linGaussDensity`,
  `Papers.arxiv_2602_22047.scoreVec_linGaussDensity_components`,
  `Papers.arxiv_2602_22047.linGauss_score_sq_integrable`,
  `Papers.arxiv_2602_22047.linGauss_score_sq_uniform_bound`,
  `Papers.arxiv_2602_22047.linGaussDensity_dominated_ball`,
  `linGauss_score_sq_density_dominated_closedBall`: Example 2 linear-Gaussian regression model
  and verification of Assumption 4.2(i)--(ii)
  and local integrable domination.

## Source correspondence

Corresponds to `ContextBayes-arXiv-v2.tex` (`arXiv:2602.22047v2`):
* `\label{assume:infinite-horizon-2}` (lines 1238--1262), `\label{score}` (line 1254): `scoreVec`,
  `BvMAssumptions`.
* `\label{cont-1}` (line 1280), Example 2 (lines 1266--1315): `linGaussMean`, `linGaussDensity`,
  `isParamDensityFamily_linGaussDensity`, `contDiff_linGaussDensity`,
  `scoreVec_linGaussDensity_components`, `linGauss_score_sq_integrable`,
  `linGauss_score_sq_uniform_bound`, `linGaussDensity_dominated_ball`,
  `linGauss_score_sq_density_dominated_closedBall`.
* `\label{eq:fisher-matrices}` (lines 1547--1559): `condFisherMatrix`, `fisherMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_22047

/-! ### 1. Parametric Process Law $\mathbb{P}_\theta$, Score, Fisher Matrix, and Assumption 4.2 -/

section AsymptoticAssumptions

variable {dX dU dXi dTheta : ℕ} {H : Type*}

/-- The path-space probability law $\mathbb{P}_\theta$ of $\{(\xi_t, \eta_t)\}_{t \ge 0}$ under
parameter $\theta \in \Theta$ and initial context $\eta_0 = \eta_{\mathrm{init}}$. -/
def paramProcessLaw [Fintype H] [DecidableEq H]
    (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    (eta_init : H) (θ : EuclideanSpace ℝ (Fin dTheta)) :
    let _ : MeasurableSpace H := ⊤
    Measure (ℕ → EuclideanSpace ℝ (Fin dXi) × H) :=
  trueProcessLaw Xi (fun h ξ ↦ f h θ ξ) hw eta_init

/-- Definitional unfolding of `paramProcessLaw`. -/
lemma paramProcessLaw_def [Fintype H] [DecidableEq H]
    (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    (eta_init : H) (θ : EuclideanSpace ℝ (Fin dTheta)) :
    let _ : MeasurableSpace H := ⊤
    paramProcessLaw Xi f hw eta_init θ =
      trueProcessLaw Xi (fun h ξ ↦ f h θ ξ) hw eta_init := rfl

/-- Under correct specification $f(\cdot \mid h, \theta^*) = q(\cdot \mid h)$, the parametric
process law $\mathbb{P}_{\theta^*}$ coincides with the true process law $\mathbb{P}^*$. -/
lemma paramProcessLaw_eq_trueProcessLaw [Fintype H] [DecidableEq H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    (eta_init : H) {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (hcs : ∀ h, ∀ ξ ∈ Xi, f h thetaStar ξ = q h ξ) :
    let _ : MeasurableSpace H := ⊤
    paramProcessLaw Xi f hw eta_init thetaStar = trueProcessLaw Xi q hw eta_init := by
  let _ : MeasurableSpace H := ⊤
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have _ : IsMarkovKernel (contextKernel hw) := by
    rw [contextKernel_def]; infer_instance
  rw [paramProcessLaw_def, trueProcessLaw_def]
  refine congrArg (fun P_grid ↦ Measure.map realizePath
    ((markovChainLaw (Measure.dirac eta_init) (contextKernel hw)).prod P_grid)) ?_
  refine congrArg Measure.infinitePi (funext fun idx : H × ℕ ↦ ?_)
  simp only [condRandMeasure_def]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem hXi] with ξ hξ
  rw [hcs idx.1 ξ hξ]

/-- The score vector $s(\xi \mid \eta, \theta) = \nabla_\theta \log f(\xi \mid \eta, \theta)$. -/
def scoreVec (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (h : H) (θ : EuclideanSpace ℝ (Fin dTheta)) (ξ : EuclideanSpace ℝ (Fin dXi)) :
    EuclideanSpace ℝ (Fin dTheta) :=
  gradient (fun θ' ↦ Real.log (f h θ' ξ)) θ

/-- Definitional unfolding of `scoreVec`. -/
lemma scoreVec_def (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (h : H) (θ : EuclideanSpace ℝ (Fin dTheta)) (ξ : EuclideanSpace ℝ (Fin dXi)) :
    scoreVec f h θ ξ = gradient (fun θ' ↦ Real.log (f h θ' ξ)) θ := rfl

/-- The conditional Fisher information matrix
$I(\theta; \eta) = \mathbb{E}_{\xi \sim f(\cdot \mid \eta, \theta)}[s(\xi \mid \eta, \theta)
s(\xi \mid \eta, \theta)^\top]$. -/
def condFisherMatrix (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (θ : EuclideanSpace ℝ (Fin dTheta)) (h : H) :
    Matrix (Fin dTheta) (Fin dTheta) ℝ :=
  Matrix.of fun i j ↦
    ∫ ξ in Xi, (scoreVec f h θ ξ).ofLp i * (scoreVec f h θ ξ).ofLp j * f h θ ξ

/-- Definitional unfolding of `condFisherMatrix`. -/
lemma condFisherMatrix_def (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (θ : EuclideanSpace ℝ (Fin dTheta)) (h : H) :
    condFisherMatrix Xi f θ h =
      Matrix.of fun i j ↦
        ∫ ξ in Xi, (scoreVec f h θ ξ).ofLp i * (scoreVec f h θ ξ).ofLp j * f h θ ξ := rfl

/-- The stationary-averaged Fisher information matrix
$I(\theta) = \sum_{h \in \mathcal{H}} \nu_\eta(h) I(\theta; h)$. -/
def fisherMatrix [Fintype H] (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (nu : H → ℝ) (θ : EuclideanSpace ℝ (Fin dTheta)) :
    Matrix (Fin dTheta) (Fin dTheta) ℝ :=
  ∑ h : H, nu h • condFisherMatrix Xi f θ h

/-- Definitional unfolding of `fisherMatrix`. -/
lemma fisherMatrix_def [Fintype H] (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (nu : H → ℝ) (θ : EuclideanSpace ℝ (Fin dTheta)) :
    fisherMatrix Xi f nu θ = ∑ h : H, nu h • condFisherMatrix Xi f θ h := rfl

/-- Assumption 4.2: local $C^1$ smoothness of the parametric
density family on $B_\epsilon(\theta^*) \subseteq \Theta$, integrable domination of
$\|s(\cdot \mid \eta, \theta)\|_2^2 f(\cdot \mid \eta, \theta)$ over $\theta \in
\overline{B}_{\epsilon/2}(\theta^*)$, and uniqueness of the optimal stationary policy $\pi^*$. -/
structure BvMAssumptions [Fintype H] [DecidableEq H]
    {X : Set (EuclideanSpace ℝ (Fin dX))}
    {U : Set (EuclideanSpace ℝ (Fin dU))}
    (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (q : H → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    (γ : ℝ) (VStar : BoundedContextFun X H)
    (piStar : X → H → U) (thetaStar : EuclideanSpace ℝ (Fin dTheta)) where
  /-- Neighborhood radius $\epsilon > 0$. -/
  eps : ℝ
  /-- Positivity $\epsilon > 0$. -/
  eps_pos : 0 < eps
  /-- `(i)` $B_\epsilon(\theta^*) \subseteq \Theta$. -/
  ball_subset : Metric.ball thetaStar eps ⊆ Theta
  /-- `(i)` $\theta \mapsto f(\xi \mid \eta, \theta)$ is continuously differentiable on
  $B_\epsilon(\theta^*)$ for all $(\xi, \eta) \in \Xi \times \mathcal{H}$. -/
  contDiff_density : ∀ h, ∀ ξ ∈ Xi, ContDiffOn ℝ 1 (fun θ ↦ f h θ ξ) (Metric.ball thetaStar eps)
  /-- `(ii)` For every $\eta \in \mathcal{H}$, $\|s(\cdot \mid \eta, \theta)\|_2^2
  f(\cdot \mid \eta, \theta)$, $\theta \in \overline{B}_{\epsilon/2}(\theta^*)$, is dominated by a
  Lebesgue-integrable function on $\Xi$. -/
  score_sq_density_dom : ∃ g : H → EuclideanSpace ℝ (Fin dXi) → ℝ,
    (∀ h, IntegrableOn (g h) Xi volume) ∧
    ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.closedBall thetaStar (eps / 2),
      ‖scoreVec f h θ ξ‖ ^ 2 * f h θ ξ ≤ g h ξ
  /-- `(iii)` $\pi^*$ is the unique optimal stationary Markov policy attaining the Bellman infimum
  at $V^*$. -/
  unique_opt_policy : ∀ pi' : X → H → U,
    (∀ x h, bellmanActionVal (Xi := Xi) c F hF varpi q γ VStar x h (pi' x h) =
      ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ VStar x h u) →
    pi' = piStar

end AsymptoticAssumptions

/-! ### 2. Example 2: Linear-Gaussian Regression Model -/

section LinearGaussianExample

variable {d dCtx : ℕ} {H : Type*}

/-- Extract the regression matrix $A \in \mathbb{R}^{d \times d_{\mathrm{ctx}}}$ from the
flattened parameter vector $\theta \in \mathbb{R}^{d \cdot d_{\mathrm{ctx}} + d}$. -/
def unpackMat (θ : EuclideanSpace ℝ (Fin (d * dCtx + d))) : Matrix (Fin d) (Fin dCtx) ℝ :=
  Matrix.of fun i j ↦ θ.ofLp (Fin.castAdd d (finProdFinEquiv (i, j)))

/-- Extract the intercept vector $b \in \mathbb{R}^d$ from the flattened parameter vector
$\theta \in \mathbb{R}^{d \cdot d_{\mathrm{ctx}} + d}$. -/
def unpackVec (θ : EuclideanSpace ℝ (Fin (d * dCtx + d))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ θ.ofLp (Fin.natAdd (d * dCtx) i)

/-- Pack a regression matrix $A \in \mathbb{R}^{d \times d_{\mathrm{ctx}}}$ and intercept
$b \in \mathbb{R}^d$ into $\theta = (A, b) \in \mathbb{R}^{d \cdot d_{\mathrm{ctx}} + d}$. -/
def packParams (A : Matrix (Fin d) (Fin dCtx) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d * dCtx + d)) :=
  WithLp.toLp 2 fun k : Fin (d * dCtx + d) ↦
    Fin.addCases (fun ij ↦ A (finProdFinEquiv.symm ij).1 (finProdFinEquiv.symm ij).2)
      (fun i ↦ b.ofLp i) k

@[simp]
lemma unpackMat_packParams (A : Matrix (Fin d) (Fin dCtx) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    unpackMat (packParams A b) = A := by
  ext i j
  unfold unpackMat packParams
  simp only [Matrix.of_apply, Fin.addCases_left]
  have hpair := Equiv.symm_apply_apply finProdFinEquiv (i, j)
  rw [congrArg Prod.fst hpair, congrArg Prod.snd hpair]

@[simp]
lemma unpackVec_packParams (A : Matrix (Fin d) (Fin dCtx) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    unpackVec (packParams A b) = b := by
  ext i
  simp [unpackVec, packParams]

/-- The linear regression mean function $\chi(\eta, \theta) = A \eta + b$. -/
def linGaussMean (ctxVec : H → EuclideanSpace ℝ (Fin dCtx)) (h : H)
    (θ : EuclideanSpace ℝ (Fin (d * dCtx + d))) : EuclideanSpace ℝ (Fin d) :=
  (unpackMat θ).toEuclideanLin (ctxVec h) + unpackVec θ

/-- Definitional unfolding of `linGaussMean`. -/
lemma linGaussMean_def (ctxVec : H → EuclideanSpace ℝ (Fin dCtx)) (h : H)
    (θ : EuclideanSpace ℝ (Fin (d * dCtx + d))) :
    linGaussMean ctxVec h θ = (unpackMat θ).toEuclideanLin (ctxVec h) + unpackVec θ := rfl

/-- The conditional Gaussian density
$f(\xi \mid \eta, \theta) = \mathcal{N}(A\eta + b, \Sigma)(\xi)$ of Example 2. -/
def linGaussDensity (ctxVec : H → EuclideanSpace ℝ (Fin dCtx))
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (h : H)
    (θ : EuclideanSpace ℝ (Fin (d * dCtx + d))) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (linGaussMean ctxVec h θ) Sigma ξ

/-- Definitional unfolding of `linGaussDensity`. -/
lemma linGaussDensity_def (ctxVec : H → EuclideanSpace ℝ (Fin dCtx))
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (h : H)
    (θ : EuclideanSpace ℝ (Fin (d * dCtx + d))) (ξ : EuclideanSpace ℝ (Fin d)) :
    linGaussDensity ctxVec Sigma h θ ξ =
      TauCeti.Probability.multivariateGaussianPDFReal (linGaussMean ctxVec h θ) Sigma ξ := rfl

/-- Lebesgue integrability of the multivariate normal density $\mathcal{N}(m, \Sigma)$ for
$\Sigma \succ 0$. -/
private lemma integrable_multivariateGaussianPDFReal
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (m : EuclideanSpace ℝ (Fin d)) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal m S) volume := by
  have huniv : multivariateGaussian m S Set.univ = 1 := measure_univ
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  refine ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  have h_eq : (∫⁻ ξ, ‖TauCeti.Probability.multivariateGaussianPDFReal m S ξ‖ₑ) =
      ∫⁻ ξ, TauCeti.Probability.multivariateGaussianPDF m S ξ := by
    refine lintegral_congr fun ξ ↦ ?_
    rw [Real.eNorm_eq_ofReal (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S ξ),
      TauCeti.Probability.multivariateGaussianPDF_def]
  rw [h_eq, huniv]
  exact ENNReal.one_lt_top

/-- Example 2 defines a valid parametric density family on $\Xi = \mathbb{R}^d$
whenever $\Sigma$ is positive definite. -/
theorem isParamDensityFamily_linGaussDensity
    (ctxVec : H → EuclideanSpace ℝ (Fin dCtx))
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosDef)
    (Theta : Set (EuclideanSpace ℝ (Fin (d * dCtx + d)))) :
    IsParamDensityFamily Set.univ Theta (linGaussDensity ctxVec Sigma) := by
  refine ⟨fun h θ ↦ TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _,
    fun h θ ξ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _,
    fun h θ _ ↦ ?_⟩
  rw [Measure.restrict_univ]
  have huniv : multivariateGaussian (linGaussMean ctxVec h θ) Sigma Set.univ = 1 := measure_univ
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hSigma _,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  have hint : Integrable (linGaussDensity ctxVec Sigma h θ) volume :=
    integrable_multivariateGaussianPDFReal hSigma (linGaussMean ctxVec h θ)
  have hnonneg := fun ξ ↦
    TauCeti.Probability.multivariateGaussianPDFReal_nonneg (linGaussMean ctxVec h θ) Sigma ξ
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg)
  have h_lint : (∫⁻ ξ, ENNReal.ofReal (linGaussDensity ctxVec Sigma h θ ξ)) = 1 := by
    simpa only [multivariateGaussianPDF_def, linGaussDensity] using huniv
  rw [h_lint, ENNReal.ofReal_eq_one] at hofReal
  exact hofReal

/-- Positivity of `linGaussDensity` everywhere on $\mathbb{R}^d$ when $\Sigma \succ 0$. -/
lemma linGaussDensity_pos (ctxVec : H → EuclideanSpace ℝ (Fin dCtx))
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosDef) (h : H)
    (θ : EuclideanSpace ℝ (Fin (d * dCtx + d))) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 < linGaussDensity ctxVec Sigma h θ ξ :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos hSigma.det_pos _ _

/-- Continuous linear map $\theta \mapsto A\eta(h) + b$ on
$\mathbb{R}^{d \cdot d_{\mathrm{ctx}} + d}$. -/
private def linGaussMeanCLM (ctxVec : H → EuclideanSpace ℝ (Fin dCtx)) (h : H) :
    EuclideanSpace ℝ (Fin (d * dCtx + d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δ ↦ linGaussMean ctxVec h δ
      map_add' := fun δ₁ δ₂ ↦ by
        ext i
        simp [linGaussMean, Matrix.mulVec, dotProduct, unpackMat, unpackVec,
          Finset.sum_add_distrib, add_mul]
        abel
      map_smul' := fun r δ ↦ by
        ext i
        simp [linGaussMean, Matrix.mulVec, dotProduct, unpackMat, unpackVec,
          Finset.mul_sum, mul_assoc] }

/-- Smoothness (`ContDiff ℝ ⊤`, hence Assumption 4.2(i)) of
$\theta \mapsto f(\xi \mid \eta, \theta)$ in Example 2. -/
theorem contDiff_linGaussDensity (ctxVec : H → EuclideanSpace ℝ (Fin dCtx))
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (h : H) (ξ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ⊤ (fun θ ↦ linGaussDensity ctxVec Sigma h θ ξ) := by
  unfold linGaussDensity
  simp_rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  let T_inv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin Sigma⁻¹).toContinuousLinearMap
  have h_diff : ContDiff ℝ ⊤ (fun θ ↦ ξ - linGaussMeanCLM ctxVec h θ) :=
    contDiff_const.sub (linGaussMeanCLM ctxVec h).contDiff
  have h_quad : ContDiff ℝ ⊤ (fun θ ↦
      -⟪ξ - linGaussMeanCLM ctxVec h θ, T_inv (ξ - linGaussMeanCLM ctxVec h θ)⟫ / 2) :=
    ((ContDiff.inner ℝ h_diff (T_inv.contDiff.comp h_diff)).neg).div_const 2
  exact contDiff_const.mul (Real.contDiff_exp.comp h_quad)

/-- Closed-form log-density of Example 2 when $\Sigma \succ 0$. -/
theorem log_linGaussDensity_eq (ctxVec : H → EuclideanSpace ℝ (Fin dCtx))
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosDef) (h : H)
    (θ : EuclideanSpace ℝ (Fin (d * dCtx + d))) (ξ : EuclideanSpace ℝ (Fin d)) :
    Real.log (linGaussDensity ctxVec Sigma h θ ξ) =
      Real.log ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * Sigma.det ^ (-(1 : ℝ) / 2)) -
        ⟪ξ - linGaussMean ctxVec h θ,
          Sigma⁻¹.toEuclideanLin (ξ - linGaussMean ctxVec h θ)⟫ / 2 := by
  unfold linGaussDensity
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hpos : 0 < (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
      Sigma.det ^ (-(1 : ℝ) / 2) := by
    have := hSigma.det_pos
    positivity
  rw [Real.log_mul hpos.ne' (Real.exp_ne_zero _), Real.log_exp]
  ring

/-- Exact score vector components (`\nabla_b \log f = \Sigma^{-1}(\xi - A\eta - b)` and
`\nabla_A \log f = \Sigma^{-1}(\xi - A\eta - b) \eta^\top`) for Example 2
when $\Sigma$ is symmetric positive definite. -/
theorem scoreVec_linGaussDensity_components (ctxVec : H → EuclideanSpace ℝ (Fin dCtx))
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosDef) (h : H)
    (θ : EuclideanSpace ℝ (Fin (d * dCtx + d))) (ξ : EuclideanSpace ℝ (Fin d)) :
    let ell := ξ - linGaussMean ctxVec h θ
    let v := Sigma⁻¹.toEuclideanLin ell
    (∀ i : Fin d,
      (scoreVec (linGaussDensity ctxVec Sigma) h θ ξ).ofLp (Fin.natAdd (d * dCtx) i) = v.ofLp i) ∧
    (∀ (i : Fin d) (j : Fin dCtx),
      (scoreVec (linGaussDensity ctxVec Sigma) h θ ξ).ofLp
        (Fin.castAdd d (finProdFinEquiv (i, j))) = v.ofLp i * (ctxVec h).ofLp j) := by
  intro ell v
  have hSymmInv : Sigma⁻¹.IsSymm := hSigma.inv.isHermitian.isSymm
  let T_inv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin Sigma⁻¹).toContinuousLinearMap
  have hT_inv_apply (e : EuclideanSpace ℝ (Fin d)) : T_inv e = Sigma⁻¹.toEuclideanLin e := rfl
  let L_mean : EuclideanSpace ℝ (Fin (d * dCtx + d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    linGaussMeanCLM (d := d) (dCtx := dCtx) ctxVec h
  have hL_mean_apply (δ : EuclideanSpace ℝ (Fin (d * dCtx + d))) :
      L_mean δ = linGaussMean ctxVec h δ := rfl
  have h_log_eq : (fun θ' ↦ Real.log (linGaussDensity ctxVec Sigma h θ' ξ)) =
      fun θ' ↦
        Real.log ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * Sigma.det ^ (-(1 : ℝ) / 2)) -
          (2 : ℝ)⁻¹ * ⟪ξ - L_mean θ', T_inv (ξ - L_mean θ')⟫ := by
    ext θ'
    rw [log_linGaussDensity_eq ctxVec hSigma h θ' ξ]
    simp only [hL_mean_apply, hT_inv_apply]
    ring
  have h_fderiv : HasFDerivAt (fun θ' ↦ Real.log (linGaussDensity ctxVec Sigma h θ' ξ))
      (innerSL ℝ v ∘L L_mean) θ := by
    rw [h_log_eq]
    have h_aff : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin (d * dCtx + d)) ↦ ξ - L_mean θ')
        (-L_mean) θ := by
      simpa using (L_mean.hasFDerivAt (x := θ)).const_sub ξ
    have h_inner := h_aff.inner ℝ (T_inv.hasFDerivAt.comp θ h_aff)
    have h_scale := (hasFDerivAt_const
      (Real.log ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
        Sigma.det ^ (-(1 : ℝ) / 2))) θ).sub (h_inner.const_mul (2 : ℝ)⁻¹)
    refine h_scale.congr_fderiv ?_
    ext δ
    simp only [Function.comp_apply, map_sub, ContinuousLinearMap.comp_neg, zero_sub, neg_apply,
      smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, inner_neg_right, inner_neg_left, smul_eq_mul,
      innerSL_apply_apply, hL_mean_apply, hT_inv_apply]
    have h_term1 :
        ⟪ξ - linGaussMean ctxVec h θ,
            (Matrix.toEuclideanLin Sigma⁻¹) (linGaussMean ctxVec h δ)⟫ =
          ⟪v, linGaussMean ctxVec h δ⟫ := by
      change ⟪ell, (Matrix.toEuclideanLin Sigma⁻¹) (linGaussMean ctxVec h δ)⟫ =
        ⟪(Matrix.toEuclideanLin Sigma⁻¹) ell, linGaussMean ctxVec h δ⟫
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      have h_entry (x : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
          ((Matrix.toEuclideanLin Sigma⁻¹) y).ofLp x = ∑ j : Fin d, Sigma⁻¹ x j * y.ofLp j := rfl
      simp_rw [h_entry, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hSymmInv.apply i j]
      ring
    have h_term2 :
        ⟪linGaussMean ctxVec h δ,
            (Matrix.toEuclideanLin Sigma⁻¹) ξ -
              (Matrix.toEuclideanLin Sigma⁻¹) (linGaussMean ctxVec h θ)⟫ =
          ⟪v, linGaussMean ctxVec h δ⟫ := by
      rw [← map_sub, real_inner_comm]
    rw [h_term1, h_term2]
    ring
  have hgrad : scoreVec (linGaussDensity ctxVec Sigma) h θ ξ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d * dCtx + d)))).symm
        (innerSL ℝ v ∘L L_mean) :=
    h_fderiv.hasGradientAt.gradient
  have h_coord (k : Fin (d * dCtx + d)) :
      (scoreVec (linGaussDensity ctxVec Sigma) h θ ξ).ofLp k =
        ⟪v, L_mean (EuclideanSpace.single k 1)⟫ := by
    have h1 : ⟪scoreVec (linGaussDensity ctxVec Sigma) h θ ξ, EuclideanSpace.single k 1⟫ =
        (scoreVec (linGaussDensity ctxVec Sigma) h θ ξ).ofLp k := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [← h1, hgrad, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply]
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [h_coord]
    have h_single : L_mean (EuclideanSpace.single (Fin.natAdd (d * dCtx) i) 1) =
        EuclideanSpace.single i 1 := by
      rw [hL_mean_apply]
      ext r
      simp only [linGaussMean, PiLp.add_apply, unpackMat, unpackVec, PiLp.single_apply,
        Fin.natAdd_inj]
      change (∑ x : Fin dCtx,
          (if Fin.castAdd d (finProdFinEquiv (r, x)) = Fin.natAdd (d * dCtx) i
            then (1 : ℝ) else 0) * (ctxVec h).ofLp x) + (if r = i then (1 : ℝ) else 0) =
        if r = i then (1 : ℝ) else 0
      have h_cast_ne (x : Fin dCtx) :
          Fin.castAdd d (finProdFinEquiv (r, x)) ≠ Fin.natAdd (d * dCtx) i := by
        intro heq
        have hlt := (finProdFinEquiv (r, x)).isLt
        have hval := congrArg Fin.val heq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
      simp only [h_cast_ne, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add]
    rw [h_single, EuclideanSpace.inner_single_right]
    simp
  · rw [h_coord]
    have h_single : L_mean (EuclideanSpace.single (Fin.castAdd d (finProdFinEquiv (i, j))) 1) =
        (ctxVec h).ofLp j • EuclideanSpace.single i 1 := by
      rw [hL_mean_apply]
      ext r
      simp only [linGaussMean, PiLp.add_apply, unpackMat, unpackVec, PiLp.smul_apply,
        PiLp.single_apply, smul_eq_mul]
      have h_b0 :
          (if (Fin.natAdd (d * dCtx) r : Fin (d * dCtx + d)) =
              Fin.castAdd d (finProdFinEquiv (i, j)) then (1 : ℝ) else 0) = 0 := by
        have hne : (Fin.natAdd (d * dCtx) r : Fin (d * dCtx + d)) ≠
            Fin.castAdd d (finProdFinEquiv (i, j)) := by
          intro heq
          have hlt := (finProdFinEquiv (i, j)).isLt
          have hval := congrArg Fin.val heq
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
          omega
        simp only [hne, ↓reduceIte]
      rw [h_b0, add_zero]
      change (∑ x : Fin dCtx,
          (if Fin.castAdd d (finProdFinEquiv (r, x)) = Fin.castAdd d (finProdFinEquiv (i, j))
            then (1 : ℝ) else 0) * (ctxVec h).ofLp x) =
        (ctxVec h).ofLp j * if r = i then (1 : ℝ) else 0
      by_cases hri : r = i
      · subst hri
        simp only [Fin.castAdd_inj, Equiv.apply_eq_iff_eq, Prod.mk.injEq, true_and, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
      · simp only [hri, ↓reduceIte, Fin.castAdd_inj, Equiv.apply_eq_iff_eq, Prod.mk.injEq,
          false_and, zero_mul, Finset.sum_const_zero, mul_zero]
    rw [h_single, inner_smul_right, EuclideanSpace.inner_single_right]
    simp [mul_comm]

/-- Pointwise norm-squared bound on the score vector of Example 2:
$\|s(\xi \mid h, \theta)\|_2^2 \le (1 + \|\eta(h)\|_2^2)
\|\Sigma^{-1}(\xi - A\eta(h) - b)\|_2^2$. -/
lemma norm_scoreVec_linGaussDensity_sq_le (ctxVec : H → EuclideanSpace ℝ (Fin dCtx))
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosDef) (h : H)
    (θ : EuclideanSpace ℝ (Fin (d * dCtx + d))) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖scoreVec (linGaussDensity ctxVec Sigma) h θ ξ‖ ^ 2 ≤
      (1 + ‖ctxVec h‖ ^ 2) *
        ‖Sigma⁻¹.toEuclideanLin (ξ - linGaussMean ctxVec h θ)‖ ^ 2 := by
  obtain ⟨hb, hA⟩ := scoreVec_linGaussDensity_components ctxVec hSigma h θ ξ
  set v := Sigma⁻¹.toEuclideanLin (ξ - linGaussMean ctxVec h θ)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  rw [Fin.sum_univ_add]
  have h_sum_A : (∑ k : Fin (d * dCtx),
      ((scoreVec (linGaussDensity ctxVec Sigma) h θ ξ).ofLp (Fin.castAdd d k)) ^ 2) =
      (∑ i : Fin d, (v.ofLp i) ^ 2) * ∑ j : Fin dCtx, ((ctxVec h).ofLp j) ^ 2 := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp_rw [hA, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  have h_sum_b : (∑ i : Fin d,
      ((scoreVec (linGaussDensity ctxVec Sigma) h θ ξ).ofLp (Fin.natAdd (d * dCtx) i)) ^ 2) =
      ∑ i : Fin d, (v.ofLp i) ^ 2 := by
    simp_rw [hb]
  rw [h_sum_A, h_sum_b]
  ring_nf
  exact le_rfl

/-- Joint integrability and uniform $L^2$ bound for the score vector of Example 2 under
$\mathbb{P}_\theta$. -/
private lemma linGauss_score_sq_integrable_and_le [Fintype H] [DecidableEq H]
    (ctxVec : H → EuclideanSpace ℝ (Fin dCtx))
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosDef)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (eta_init : H)
    (θ : EuclideanSpace ℝ (Fin (d * dCtx + d))) (t : ℕ) :
    let _ : MeasurableSpace H := ⊤
    Integrable (fun ω : ℕ → EuclideanSpace ℝ (Fin d) × H ↦
      ‖scoreVec (linGaussDensity ctxVec Sigma) (ω t).2 θ (ω t).1‖ ^ 2)
      (paramProcessLaw Set.univ (linGaussDensity ctxVec Sigma) hw eta_init θ) ∧
    ∫ ω : ℕ → EuclideanSpace ℝ (Fin d) × H,
      ‖scoreVec (linGaussDensity ctxVec Sigma) (ω t).2 θ (ω t).1‖ ^ 2
      ∂(paramProcessLaw Set.univ (linGaussDensity ctxVec Sigma) hw eta_init θ) ≤
      (1 + ∑ h : H, ‖ctxVec h‖ ^ 2) *
        ∫ e, ‖Sigma⁻¹.toEuclideanLin e‖ ^ 2 ∂(multivariateGaussian 0 Sigma) := by
  let _ : MeasurableSpace H := ⊤
  let M_ctx : ℝ := 1 + ∑ h : H, ‖ctxVec h‖ ^ 2
  have hM_ctx_nn : 0 ≤ M_ctx := by positivity
  let μ₀ : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 Sigma
  have _ : IsProbabilityMeasure μ₀ := by unfold μ₀; infer_instance
  let V_err : ℝ := ∫ e, ‖Sigma⁻¹.toEuclideanLin e‖ ^ 2 ∂μ₀
  have hV_err_nn : 0 ≤ V_err := integral_nonneg fun _ ↦ sq_nonneg _
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have _ : IsMarkovKernel (contextKernel hw) := by
    rw [contextKernel_def]; infer_instance
  have hf_fam := isParamDensityFamily_linGaussDensity ctxVec hSigma Set.univ
  have hq_θ : IsCondDensity Set.univ (fun h ξ ↦ linGaussDensity ctxVec Sigma h θ ξ) :=
    ⟨fun h ↦ hf_fam.1 h θ, fun h ξ ↦ hf_fam.2.1 h θ ξ, fun h ↦ hf_fam.2.2 h θ (Set.mem_univ _)⟩
  have _ : ∀ idx : H × ℕ, IsProbabilityMeasure
      (condRandMeasure Set.univ (fun h ξ ↦ linGaussDensity ctxVec Sigma h θ ξ) idx.1) :=
    fun idx ↦ isProbabilityMeasure_condRandMeasure hq_θ idx.1
  let P_H : Measure (ℕ → H) := markovChainLaw (Measure.dirac eta_init) (contextKernel hw)
  let P_grid : Measure (H × ℕ → EuclideanSpace ℝ (Fin d)) :=
    Measure.infinitePi (fun idx : H × ℕ ↦
      condRandMeasure Set.univ (fun h ξ ↦ linGaussDensity ctxVec Sigma h θ ξ) idx.1)
  have _ : IsProbabilityMeasure P_H := by unfold P_H; infer_instance
  have _ : IsProbabilityMeasure P_grid := by unfold P_grid; infer_instance
  let T_inv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin Sigma⁻¹).toContinuousLinearMap
  have hT_inv_apply (e : EuclideanSpace ℝ (Fin d)) : T_inv e = Sigma⁻¹.toEuclideanLin e := rfl
  have h_marginal_law (h : H) (k : ℕ) :
      P_grid.map (fun ξ_grid : H × ℕ → EuclideanSpace ℝ (Fin d) ↦ ξ_grid (h, k)) =
        multivariateGaussian (linGaussMean ctxVec h θ) Sigma := by
    rw [Measure.infinitePi_map_eval _ (h, k), condRandMeasure_def, Measure.restrict_univ,
      multivariateGaussian_eq_withDensity hSigma]
    simp [multivariateGaussianPDF_def, linGaussDensity]
  have hcont_g (h : H) : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ‖Sigma⁻¹.toEuclideanLin (ξ - linGaussMean ctxVec h θ)‖ ^ 2) := by
    simp_rw [← hT_inv_apply]
    exact (T_inv.continuous.comp (continuous_id.sub continuous_const)).norm.pow 2
  have h_grid_eq (h : H) (k : ℕ) :
      ∫ ξ_grid, ‖Sigma⁻¹.toEuclideanLin (ξ_grid (h, k) - linGaussMean ctxVec h θ)‖ ^ 2 ∂P_grid =
        V_err := by
    rw [← integral_map (φ := fun ξ_grid : H × ℕ → EuclideanSpace ℝ (Fin d) ↦ ξ_grid (h, k))
      (measurable_pi_apply (h, k)).aemeasurable (hcont_g h).aestronglyMeasurable, h_marginal_law]
    have h_trans : (multivariateGaussian (linGaussMean ctxVec h θ) Sigma).map
        (fun ξ ↦ ξ - linGaussMean ctxVec h θ) = μ₀ := by
      dsimp only [μ₀]
      rw [multivariateGaussian_eq_withDensity hSigma, multivariateGaussian_eq_withDensity hSigma]
      let m := linGaussMean ctxVec h θ
      let e := (Homeomorph.subRight m).toMeasurableEquiv
      have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))).map e = volume :=
        (measurePreserving_sub_right volume m).map_eq
      change ((volume.withDensity (multivariateGaussianPDF m Sigma)).map e) =
        volume.withDensity (multivariateGaussianPDF 0 Sigma)
      rw [e.map_withDensity, hvol]
      refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp [e, multivariateGaussianPDF_def, multivariateGaussianPDFReal_def, m]
    have hcont_norm : Continuous (fun e : EuclideanSpace ℝ (Fin d) ↦
        ‖Sigma⁻¹.toEuclideanLin e‖ ^ 2) := by
      simp_rw [← hT_inv_apply]
      exact T_inv.continuous.norm.pow 2
    dsimp only [V_err]
    rw [← h_trans, integral_map (by fun_prop) hcont_norm.aestronglyMeasurable]
  have h_grid_int (h : H) (k : ℕ) :
      Integrable (fun ξ_grid : H × ℕ → EuclideanSpace ℝ (Fin d) ↦
        ‖Sigma⁻¹.toEuclideanLin (ξ_grid (h, k) - linGaussMean ctxVec h θ)‖ ^ 2) P_grid := by
    refine (integrable_map_measure (hcont_g h).aestronglyMeasurable
      (measurable_pi_apply (h, k)).aemeasurable).mp ?_
    rw [h_marginal_law]
    have hmem : MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        T_inv (ξ - linGaussMean ctxVec h θ)) 2
        (multivariateGaussian (linGaussMean ctxVec h θ) Sigma) :=
      T_inv.comp_memLp'
        ((IsGaussian.memLp_two_id
          (μ := multivariateGaussian (linGaussMean ctxVec h θ) Sigma)).sub (memLp_const _))
    simpa only [hT_inv_apply] using hmem.integrable_norm_pow (by norm_num)
  have h_vis_fixed (h : H) (k : ℕ) : Measurable fun η : ℕ → H ↦ visitCount η h k := by
    induction k with
    | zero =>
      simp_rw [visitCount_zero]
      exact measurable_const
    | succ m ih =>
      simp_rw [visitCount_succ]
      exact Measurable.ite ((measurableSet_singleton h).preimage (measurable_pi_apply m))
        (ih.add measurable_const) ih
  have h_visit_meas : Measurable fun η : ℕ → H ↦ visitCount η (η t) t := by
    have h_eq : (fun η : ℕ → H ↦ visitCount η (η t) t) =
        fun η ↦ ∑ h : H, if η t = h then visitCount η h t else 0 := by
      ext η; simp
    rw [h_eq]
    refine Finset.measurable_sum Finset.univ fun h _ ↦ Measurable.ite
      ((measurableSet_singleton h).preimage (measurable_pi_apply t))
      (h_vis_fixed h t) measurable_const
  let G : (ℕ → H) × (H × ℕ → EuclideanSpace ℝ (Fin d)) → ℝ := fun p ↦
    (1 + ‖ctxVec (p.1 t)‖ ^ 2) *
      ‖Sigma⁻¹.toEuclideanLin (p.2 (p.1 t, visitCount p.1 (p.1 t) t) -
        linGaussMean ctxVec (p.1 t) θ)‖ ^ 2
  have hG_meas : Measurable G := by
    have h_et : Measurable fun p : (ℕ → H) × (H × ℕ → EuclideanSpace ℝ (Fin d)) ↦ p.1 t :=
      (measurable_pi_apply t).comp measurable_fst
    have hidx : Measurable fun p : (ℕ → H) × (H × ℕ → EuclideanSpace ℝ (Fin d)) ↦
        (p.1 t, visitCount p.1 (p.1 t) t) :=
      h_et.prodMk (h_visit_meas.comp measurable_fst)
    have hev_meas : Measurable fun p : (ℕ → H) × (H × ℕ → EuclideanSpace ℝ (Fin d)) ↦
        p.2 (p.1 t, visitCount p.1 (p.1 t) t) := by
      intro s hs
      have hpre : (fun p : (ℕ → H) × (H × ℕ → EuclideanSpace ℝ (Fin d)) ↦
          p.2 (p.1 t, visitCount p.1 (p.1 t) t)) ⁻¹' s =
          ⋃ j : H × ℕ, {p | (p.1 t, visitCount p.1 (p.1 t) t) = j} ∩ {p | p.2 j ∈ s} := by
        ext p; simp
      rw [hpre]
      exact MeasurableSet.iUnion fun j ↦
        ((measurableSet_singleton j).preimage hidx).inter
          (hs.preimage ((measurable_pi_apply j).comp measurable_snd))
    have h_f1 : Measurable fun p : (ℕ → H) × (H × ℕ → EuclideanSpace ℝ (Fin d)) ↦
        1 + ‖ctxVec (p.1 t)‖ ^ 2 :=
      measurable_const.add (((measurable_of_countable ctxVec).comp h_et).norm.pow_const 2)
    have h_f2 : Measurable fun p : (ℕ → H) × (H × ℕ → EuclideanSpace ℝ (Fin d)) ↦
        ‖Sigma⁻¹.toEuclideanLin (p.2 (p.1 t, visitCount p.1 (p.1 t) t) -
          linGaussMean ctxVec (p.1 t) θ)‖ ^ 2 := by
      simp_rw [← hT_inv_apply]
      exact (T_inv.measurable.comp
        (hev_meas.sub ((measurable_of_countable fun h ↦ linGaussMean ctxVec h θ).comp
          h_et))).norm.pow_const 2
    exact h_f1.mul h_f2
  have hG_int : Integrable G (P_H.prod P_grid) := by
    rw [integrable_prod_iff hG_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun η ↦
      (h_grid_int (η t) (visitCount η (η t) t)).const_mul (1 + ‖ctxVec (η t)‖ ^ 2), ?_⟩
    have h_inner_eq (η : ℕ → H) :
        ∫ ξ_grid, ‖G (η, ξ_grid)‖ ∂P_grid = (1 + ‖ctxVec (η t)‖ ^ 2) * V_err := by
      have h_abs (ξ_grid : H × ℕ → EuclideanSpace ℝ (Fin d)) :
          ‖G (η, ξ_grid)‖ = (1 + ‖ctxVec (η t)‖ ^ 2) *
            ‖Sigma⁻¹.toEuclideanLin (ξ_grid (η t, visitCount η (η t) t) -
              linGaussMean ctxVec (η t) θ)‖ ^ 2 := by
        dsimp only [G]
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ 1 + ‖ctxVec (η t)‖ ^ 2),
          abs_of_nonneg (sq_nonneg _)]
      simp_rw [h_abs, integral_const_mul, h_grid_eq]
    simp_rw [h_inner_eq]
    have h_outer_meas : Measurable fun η : ℕ → H ↦ (1 + ‖ctxVec (η t)‖ ^ 2) * V_err :=
      (measurable_const.add
        (((measurable_of_countable ctxVec).comp (measurable_pi_apply t)).norm.pow_const 2)).mul
        measurable_const
    refine (integrable_const (M_ctx * V_err)).mono'
      h_outer_meas.aestronglyMeasurable (ae_of_all _ fun η ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 1 + ‖ctxVec (η t)‖ ^ 2), abs_of_nonneg hV_err_nn]
    refine mul_le_mul_of_nonneg_right ?_ hV_err_nn
    dsimp only [M_ctx]
    linarith [Finset.single_le_sum (fun h _ ↦ sq_nonneg ‖ctxVec h‖) (Finset.mem_univ (η t))]
  have h_score_meas : Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin d) × H ↦
      ‖scoreVec (linGaussDensity ctxVec Sigma) (ω t).2 θ (ω t).1‖ ^ 2 := by
    have h_inner_meas (h : H) : Measurable fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ‖scoreVec (linGaussDensity ctxVec Sigma) h θ ξ‖ ^ 2 := by
      have h_eq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          ‖scoreVec (linGaussDensity ctxVec Sigma) h θ ξ‖ ^ 2) =
          fun ξ ↦ ∑ k : Fin (d * dCtx + d),
            ((scoreVec (linGaussDensity ctxVec Sigma) h θ ξ).ofLp k) ^ 2 := by
        ext ξ; exact EuclideanSpace.real_norm_sq_eq _
      rw [h_eq]
      refine Finset.measurable_sum Finset.univ fun k _ ↦ (Measurable.pow_const ?_ 2)
      refine Fin.addCases (fun ij ↦ ?_) (fun i ↦ ?_) k
      · rcases h_ij : finProdFinEquiv.symm ij with ⟨i, j⟩
        have h_bij : Fin.castAdd d ij = Fin.castAdd d (finProdFinEquiv (i, j)) := by
          rw [← (Equiv.symm_apply_eq finProdFinEquiv).mp h_ij]
        rw [h_bij]
        simp_rw [(scoreVec_linGaussDensity_components ctxVec hSigma h θ _).2 i j, ← hT_inv_apply]
        exact ((EuclideanSpace.proj i).measurable.comp
          (T_inv.measurable.comp (measurable_id.sub measurable_const))).mul measurable_const
      · simp_rw [(scoreVec_linGaussDensity_components ctxVec hSigma h θ _).1 i, ← hT_inv_apply]
        exact (EuclideanSpace.proj i).measurable.comp
          (T_inv.measurable.comp (measurable_id.sub measurable_const))
    have h_eval : Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin d) × H ↦ (ω t).1 :=
      measurable_fst.comp (measurable_pi_apply t)
    have h_ctx : Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin d) × H ↦ (ω t).2 :=
      measurable_snd.comp (measurable_pi_apply t)
    have h_decomp : (fun ω : ℕ → EuclideanSpace ℝ (Fin d) × H ↦
        ‖scoreVec (linGaussDensity ctxVec Sigma) (ω t).2 θ (ω t).1‖ ^ 2) =
        fun ω ↦ ∑ h : H, if (ω t).2 = h then
          ‖scoreVec (linGaussDensity ctxVec Sigma) h θ (ω t).1‖ ^ 2 else 0 := by
      ext ω; simp
    rw [h_decomp]
    refine Finset.measurable_sum Finset.univ fun h _ ↦ Measurable.ite
      ((measurableSet_singleton h).preimage h_ctx)
      ((h_inner_meas h).comp h_eval) measurable_const
  have h_ptwise (p : (ℕ → H) × (H × ℕ → EuclideanSpace ℝ (Fin d))) :
      ‖scoreVec (linGaussDensity ctxVec Sigma) (realizePath p t).2 θ (realizePath p t).1‖ ^ 2 ≤
        G p :=
    norm_scoreVec_linGaussDensity_sq_le ctxVec hSigma (p.1 t) θ
      (p.2 (p.1 t, visitCount p.1 (p.1 t) t))
  have h_comp_int : Integrable (fun p : (ℕ → H) × (H × ℕ → EuclideanSpace ℝ (Fin d)) ↦
      ‖scoreVec (linGaussDensity ctxVec Sigma) (realizePath p t).2 θ (realizePath p t).1‖ ^ 2)
      (P_H.prod P_grid) := by
    refine hG_int.mono' (h_score_meas.comp measurable_realizePath).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h_ptwise p
  unfold paramProcessLaw
  rw [trueProcessLaw_def]
  refine ⟨(integrable_map_measure h_score_meas.aestronglyMeasurable
    measurable_realizePath.aemeasurable).mpr h_comp_int, ?_⟩
  rw [integral_map measurable_realizePath.aemeasurable h_score_meas.aestronglyMeasurable]
  calc
    ∫ p, ‖scoreVec (linGaussDensity ctxVec Sigma) (realizePath p t).2 θ (realizePath p t).1‖ ^ 2
        ∂(P_H.prod P_grid)
      ≤ ∫ p, G p ∂(P_H.prod P_grid) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hG_int (ae_of_all _ h_ptwise)
    _ = ∫ η, ∫ ξ_grid, G (η, ξ_grid) ∂P_grid ∂P_H := integral_prod G hG_int
    _ = ∫ η, (1 + ‖ctxVec (η t)‖ ^ 2) * V_err ∂P_H := by
        refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
        simp_rw [G, integral_const_mul, h_grid_eq]
    _ ≤ ∫ _ : ℕ → H, M_ctx * V_err ∂P_H := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ mul_nonneg (by positivity) hV_err_nn)
          (integrable_const _) (ae_of_all _ fun η ↦ ?_)
        refine mul_le_mul_of_nonneg_right ?_ hV_err_nn
        dsimp only [M_ctx]
        linarith [Finset.single_le_sum (fun h _ ↦ sq_nonneg ‖ctxVec h‖) (Finset.mem_univ (η t))]
    _ = M_ctx * V_err := by simp

/-- Square-integrability of the score process $\omega \mapsto \|s(\xi_t \mid \eta_t, \theta)\|_2^2$
under $\mathbb{P}_\theta$ for Example 2. -/
theorem linGauss_score_sq_integrable [Fintype H] [DecidableEq H]
    (ctxVec : H → EuclideanSpace ℝ (Fin dCtx))
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosDef)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (eta_init : H)
    (θ : EuclideanSpace ℝ (Fin (d * dCtx + d))) (t : ℕ) :
    let _ : MeasurableSpace H := ⊤
    Integrable (fun ω : ℕ → EuclideanSpace ℝ (Fin d) × H ↦
      ‖scoreVec (linGaussDensity ctxVec Sigma) (ω t).2 θ (ω t).1‖ ^ 2)
      (paramProcessLaw Set.univ (linGaussDensity ctxVec Sigma) hw eta_init θ) :=
  (linGauss_score_sq_integrable_and_le ctxVec hSigma hw eta_init θ t).1

/-- Uniform $L^2$ score bound for Example 2:
$\sup_{\theta} \sup_{t \ge 0} \mathbb{E}_{\mathbb{P}_\theta}[\|s(\xi_t \mid \eta_t, \theta)\|_2^2]
< \infty$. -/
theorem linGauss_score_sq_uniform_bound [Fintype H] [DecidableEq H]
    (ctxVec : H → EuclideanSpace ℝ (Fin dCtx))
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosDef)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi) (eta_init : H) :
    let _ : MeasurableSpace H := ⊤
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ : EuclideanSpace ℝ (Fin (d * dCtx + d)), ∀ t : ℕ,
      ∫ ω : ℕ → EuclideanSpace ℝ (Fin d) × H,
        ‖scoreVec (linGaussDensity ctxVec Sigma) (ω t).2 θ (ω t).1‖ ^ 2
        ∂(paramProcessLaw Set.univ (linGaussDensity ctxVec Sigma) hw eta_init θ) ≤ B := by
  let _ : MeasurableSpace H := ⊤
  refine ⟨(1 + ∑ h : H, ‖ctxVec h‖ ^ 2) *
      ∫ e, ‖Sigma⁻¹.toEuclideanLin e‖ ^ 2 ∂(multivariateGaussian 0 Sigma),
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _),
    fun θ t ↦ (linGauss_score_sq_integrable_and_le ctxVec hSigma hw eta_init θ t).2⟩

/-- Strict coercivity of the precision quadratic form $v \mapsto \langle v, \Sigma^{-1} v \rangle$
for $\Sigma \succ 0$. -/
private lemma exists_pos_inv_quad_lower_bound
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosDef) :
    ∃ c_low : ℝ, 0 < c_low ∧
      ∀ v : EuclideanSpace ℝ (Fin d),
        c_low * ‖v‖ ^ 2 ≤ ⟪v, Sigma⁻¹.toEuclideanLin v⟫ := by
  by_cases hd : d = 0
  · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    have hv : v = 0 := by ext i; exact Fin.elim0 (hd ▸ i)
    subst hv; simp
  · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
    let T_inv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (Matrix.toEuclideanLin Sigma⁻¹).toContinuousLinearMap
    let q : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ⟪u, Sigma⁻¹.toEuclideanLin u⟫
    have hq_cont : Continuous q := continuous_id.inner T_inv.continuous
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn
        (NormedSpace.sphere_nonempty.mpr zero_le_one) hq_cont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀_mem
    have hu₀_ne : u₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm
    have hu₀_pos : 0 < q u₀ := by
      have hu₀_ofLp : u₀.ofLp ≠ 0 := fun h0 ↦ hu₀_ne (by ext i; exact congr_fun h0 i)
      have hpos : 0 < u₀.ofLp ⬝ᵥ Sigma⁻¹ *ᵥ u₀.ofLp :=
        hSigma.inv.dotProduct_mulVec_pos hu₀_ofLp
      simpa [q, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hpos
    refine ⟨q u₀, hu₀_pos, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
      have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
      have hmin_u : q u₀ ≤ q u := hu₀_min hu_mem
      have hqu_eq : q u = ‖v‖⁻¹ * (‖v‖⁻¹ * ⟪v, Sigma⁻¹.toEuclideanLin v⟫) := by
        simp [q, u, map_smul, inner_smul_left, inner_smul_right]
      rw [hqu_eq] at hmin_u
      calc
        q u₀ * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ * (‖v‖⁻¹ * ⟪v, Sigma⁻¹.toEuclideanLin v⟫)) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmin_u (sq_nonneg _)
        _ = ⟪v, Sigma⁻¹.toEuclideanLin v⟫ := by field_simp [hv_pos.ne']

/-- Integrability of scaled centered isotropic Gaussian tails
$\xi \mapsto C \exp(-a \|\xi\|_2^2)$ on $\mathbb{R}^d$ with respect to Lebesgue measure. -/
private lemma integrable_const_mul_exp_neg_mul_norm_sq
    {a : ℝ} (ha : 0 < a) (C : ℝ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ C * Real.exp (-a * ‖ξ‖ ^ 2)) volume := by
  let S : Matrix (Fin d) (Fin d) ℝ := (2 * a)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS : S.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr (by positivity))
  have hS_inv : S⁻¹ = (2 * a) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [S]
    rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ (by positivity : (2 * a) ≠ 0), one_smul]
  let c₀ : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hc₀_pos : 0 < c₀ := by have := hS.det_pos; positivity
  have h_fun_eq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ C * Real.exp (-a * ‖ξ‖ ^ 2)) =
      fun ξ ↦ (C / c₀) * TauCeti.Probability.multivariateGaussianPDFReal 0 S ξ := by
    ext ξ
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    have hS_lin : S⁻¹.toEuclideanLin ξ = (2 * a) • ξ := by
      rw [hS_inv]; ext i; simp [Matrix.toEuclideanLin]
    have hquad : -⟪ξ - 0, S⁻¹.toEuclideanLin (ξ - 0)⟫ / 2 = -a * ‖ξ‖ ^ 2 := by
      rw [sub_zero, hS_lin, inner_smul_right, real_inner_self_eq_norm_sq]; ring
    rw [hquad]
    dsimp only [c₀]
    field_simp [hc₀_pos.ne']
    exact (mul_div_cancel_right₀ C (Real.rpow_pos_of_pos hS.det_pos _).ne').symm
  rw [h_fun_eq]
  exact (integrable_multivariateGaussianPDFReal hS 0).const_mul (C / c₀)

/-- Local integrable domination of the density $f(\xi \mid h, \theta)$ and its parameter gradient
$\nabla_\theta f(\xi \mid h, \theta)$ on $B_\epsilon(\theta^*)$ for Example 2. -/
theorem linGaussDensity_dominated_ball [Finite H]
    (ctxVec : H → EuclideanSpace ℝ (Fin dCtx))
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosDef)
    (thetaStar : EuclideanSpace ℝ (Fin (d * dCtx + d))) {eps : ℝ} (heps : 0 < eps) :
    (∃ D₀ : EuclideanSpace ℝ (Fin d) → ℝ,
      IntegrableOn D₀ Set.univ volume ∧
      ∀ h, ∀ ξ : EuclideanSpace ℝ (Fin d), ∀ θ ∈ Metric.ball thetaStar eps,
        linGaussDensity ctxVec Sigma h θ ξ ≤ D₀ ξ) ∧
    (∃ D₁ : EuclideanSpace ℝ (Fin d) → ℝ,
      IntegrableOn D₁ Set.univ volume ∧
      ∀ h, ∀ ξ : EuclideanSpace ℝ (Fin d), ∀ θ ∈ Metric.ball thetaStar eps,
        ‖gradient (fun θ' ↦ linGaussDensity ctxVec Sigma h θ' ξ) θ‖ ≤ D₁ ξ) := by
  let _ := Fintype.ofFinite H
  obtain ⟨c_low, hc_low_pos, hc_low⟩ := exists_pos_inv_quad_lower_bound hSigma
  let M_mean : ℝ :=
    ∑ h : H, ‖linGaussMeanCLM (d := d) (dCtx := dCtx) ctxVec h‖ * (‖thetaStar‖ + eps)
  have hM_mean_nn : 0 ≤ M_mean :=
    Finset.sum_nonneg fun h _ ↦ mul_nonneg (norm_nonneg _) (by positivity)
  have hmean_bound (h : H) {θ : EuclideanSpace ℝ (Fin (d * dCtx + d))}
      (hθ : θ ∈ Metric.ball thetaStar eps) :
      ‖linGaussMean ctxVec h θ‖ ≤ M_mean := by
    have hθ_norm : ‖θ‖ ≤ ‖thetaStar‖ + eps := by
      have hdist : ‖θ - thetaStar‖ < eps := by simpa [dist_eq_norm] using hθ
      calc
        ‖θ‖ = ‖(θ - thetaStar) + thetaStar‖ := by simp
        _ ≤ ‖θ - thetaStar‖ + ‖thetaStar‖ := norm_add_le _ _
        _ ≤ ‖thetaStar‖ + eps := by linarith
    have hle_single : ‖linGaussMean ctxVec h θ‖ ≤
        ‖linGaussMeanCLM (d := d) (dCtx := dCtx) ctxVec h‖ * (‖thetaStar‖ + eps) :=
      ((linGaussMeanCLM (d := d) (dCtx := dCtx) ctxVec h).le_opNorm θ).trans
        (mul_le_mul_of_nonneg_left hθ_norm (norm_nonneg _))
    exact hle_single.trans (Finset.single_le_sum
      (fun h' _ ↦ mul_nonneg (norm_nonneg _) (by positivity)) (Finset.mem_univ h))
  let C_norm : ℝ :=
    (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * Sigma.det ^ (-(1 : ℝ) / 2)
  have hC_norm_pos : 0 < C_norm := by have := hSigma.det_pos; positivity
  let C₀ : ℝ := C_norm * Real.exp ((c_low / 2) * M_mean ^ 2)
  have hC₀_pos : 0 < C₀ := by positivity
  have h_dens_bound (h : H) (ξ : EuclideanSpace ℝ (Fin d))
      {θ : EuclideanSpace ℝ (Fin (d * dCtx + d))} (hθ : θ ∈ Metric.ball thetaStar eps) :
      linGaussDensity ctxVec Sigma h θ ξ ≤ C₀ * Real.exp (-(c_low / 4) * ‖ξ‖ ^ 2) := by
    let m := linGaussMean ctxVec h θ
    have hm : ‖m‖ ≤ M_mean := hmean_bound h hθ
    have hξ_tri : ‖ξ‖ ≤ ‖ξ - m‖ + M_mean := by
      calc
        ‖ξ‖ = ‖(ξ - m) + m‖ := by simp
        _ ≤ ‖ξ - m‖ + ‖m‖ := norm_add_le _ _
        _ ≤ ‖ξ - m‖ + M_mean := by linarith
    have hsq_tri : ‖ξ‖ ^ 2 ≤ 2 * ‖ξ - m‖ ^ 2 + 2 * M_mean ^ 2 := by
      have h1 : ‖ξ‖ ^ 2 ≤ (‖ξ - m‖ + M_mean) ^ 2 := by
        nlinarith [norm_nonneg ξ, norm_nonneg (ξ - m)]
      nlinarith [sq_nonneg (‖ξ - m‖ - M_mean)]
    have hquad_low : c_low * (‖ξ‖ ^ 2 / 2 - M_mean ^ 2) ≤
        ⟪ξ - m, Sigma⁻¹.toEuclideanLin (ξ - m)⟫ :=
      (mul_le_mul_of_nonneg_left (by linarith) hc_low_pos.le).trans (hc_low (ξ - m))
    have hexp_arg : -⟪ξ - m, Sigma⁻¹.toEuclideanLin (ξ - m)⟫ / 2 ≤
        (c_low / 2) * M_mean ^ 2 + -(c_low / 4) * ‖ξ‖ ^ 2 := by linarith
    rw [linGaussDensity_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
    change C_norm * Real.exp (-⟪ξ - m, Sigma⁻¹.toEuclideanLin (ξ - m)⟫ / 2) ≤
      C₀ * Real.exp (-(c_low / 4) * ‖ξ‖ ^ 2)
    calc
      C_norm * Real.exp (-⟪ξ - m, Sigma⁻¹.toEuclideanLin (ξ - m)⟫ / 2)
        ≤ C_norm * Real.exp ((c_low / 2) * M_mean ^ 2 + -(c_low / 4) * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hC_norm_pos.le
      _ = C₀ * Real.exp (-(c_low / 4) * ‖ξ‖ ^ 2) := by
          rw [Real.exp_add]; dsimp only [C₀]; ring
  refine ⟨⟨fun ξ ↦ C₀ * Real.exp (-(c_low / 4) * ‖ξ‖ ^ 2),
    integrableOn_univ.mpr (integrable_const_mul_exp_neg_mul_norm_sq (by positivity) C₀),
    fun h ξ θ hθ ↦ h_dens_bound h ξ hθ⟩, ?_⟩
  let M_ctx : ℝ := 1 + ∑ h : H, ‖ctxVec h‖ ^ 2
  have hM_ctx_pos : 0 < M_ctx := by positivity
  let K_inv : ℝ := ‖(Matrix.toEuclideanLin Sigma⁻¹).toContinuousLinearMap‖
  let C_poly : ℝ := Real.sqrt M_ctx * K_inv * ((1 + M_mean) + (c_low / 8)⁻¹)
  let C₁ : ℝ := C₀ * C_poly
  refine ⟨fun ξ ↦ C₁ * Real.exp (-(c_low / 8) * ‖ξ‖ ^ 2),
    integrableOn_univ.mpr (integrable_const_mul_exp_neg_mul_norm_sq (by positivity) C₁),
    fun h ξ θ hθ ↦ ?_⟩
  have hf_pos : 0 < linGaussDensity ctxVec Sigma h θ ξ :=
    linGaussDensity_pos ctxVec hSigma h θ ξ
  have hf_diff : DifferentiableAt ℝ (fun θ' ↦ linGaussDensity ctxVec Sigma h θ' ξ) θ :=
    (contDiff_linGaussDensity ctxVec Sigma h ξ).differentiable (by simp) θ
  have hlog_fderiv : HasFDerivAt (fun θ' ↦ Real.log (linGaussDensity ctxVec Sigma h θ' ξ))
      (innerSL ℝ ((linGaussDensity ctxVec Sigma h θ ξ)⁻¹ •
        gradient (fun θ' ↦ linGaussDensity ctxVec Sigma h θ' ξ) θ)) θ := by
    refine ((Real.hasDerivAt_log hf_pos.ne').comp_hasFDerivAt θ
      (hasGradientAt_iff_hasFDerivAt.mp hf_diff.hasGradientAt)).congr_fderiv ?_
    ext δ; simp [innerSL_apply_apply]
  have hscore_eq : scoreVec (linGaussDensity ctxVec Sigma) h θ ξ =
      (linGaussDensity ctxVec Sigma h θ ξ)⁻¹ •
        gradient (fun θ' ↦ linGaussDensity ctxVec Sigma h θ' ξ) θ :=
    (hasGradientAt_iff_hasFDerivAt.mpr hlog_fderiv).gradient
  have hgrad_norm : ‖gradient (fun θ' ↦ linGaussDensity ctxVec Sigma h θ' ξ) θ‖ =
      linGaussDensity ctxVec Sigma h θ ξ *
        ‖scoreVec (linGaussDensity ctxVec Sigma) h θ ξ‖ := by
    have hgrad_eq : gradient (fun θ' ↦ linGaussDensity ctxVec Sigma h θ' ξ) θ =
        linGaussDensity ctxVec Sigma h θ ξ •
          scoreVec (linGaussDensity ctxVec Sigma) h θ ξ := by
      rw [hscore_eq, smul_smul, mul_inv_cancel₀ hf_pos.ne', one_smul]
    rw [hgrad_eq, norm_smul, Real.norm_of_nonneg hf_pos.le]
  have hctx_le : 1 + ‖ctxVec h‖ ^ 2 ≤ M_ctx := by
    dsimp only [M_ctx]
    linarith [Finset.single_le_sum (fun h' _ ↦ sq_nonneg ‖ctxVec h'‖) (Finset.mem_univ h)]
  have hT_norm : ‖Sigma⁻¹.toEuclideanLin (ξ - linGaussMean ctxVec h θ)‖ ≤
      K_inv * (‖ξ‖ + M_mean) := by
    have hell_norm : ‖ξ - linGaussMean ctxVec h θ‖ ≤ ‖ξ‖ + M_mean :=
      (norm_sub_le _ _).trans (by linarith [hmean_bound h hθ])
    exact ((Matrix.toEuclideanLin Sigma⁻¹).toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hell_norm (norm_nonneg _))
  have hscore_sq : ‖scoreVec (linGaussDensity ctxVec Sigma) h θ ξ‖ ^ 2 ≤
      (Real.sqrt M_ctx * (K_inv * (‖ξ‖ + M_mean))) ^ 2 := by
    calc
      ‖scoreVec (linGaussDensity ctxVec Sigma) h θ ξ‖ ^ 2
        ≤ (1 + ‖ctxVec h‖ ^ 2) *
            ‖Sigma⁻¹.toEuclideanLin (ξ - linGaussMean ctxVec h θ)‖ ^ 2 :=
          norm_scoreVec_linGaussDensity_sq_le ctxVec hSigma h θ ξ
      _ ≤ M_ctx * (K_inv * (‖ξ‖ + M_mean)) ^ 2 :=
          mul_le_mul hctx_le (pow_le_pow_left₀ (norm_nonneg _) hT_norm 2)
            (sq_nonneg _) hM_ctx_pos.le
      _ = (Real.sqrt M_ctx * (K_inv * (‖ξ‖ + M_mean))) ^ 2 := by
          have hsq : (Real.sqrt M_ctx * (K_inv * (‖ξ‖ + M_mean))) ^ 2 =
              (Real.sqrt M_ctx) ^ 2 * (K_inv * (‖ξ‖ + M_mean)) ^ 2 := mul_pow _ _ 2
          rw [hsq, Real.sq_sqrt hM_ctx_pos.le]
  have hscore_norm : ‖scoreVec (linGaussDensity ctxVec Sigma) h θ ξ‖ ≤
      Real.sqrt M_ctx * (K_inv * (‖ξ‖ + M_mean)) := by
    have hrhs_nn : 0 ≤ Real.sqrt M_ctx * (K_inv * (‖ξ‖ + M_mean)) := by
      have : 0 ≤ K_inv := norm_nonneg _; positivity
    nlinarith [norm_nonneg (scoreVec (linGaussDensity ctxVec Sigma) h θ ξ)]
  have hc8_pos : 0 < c_low / 8 := by positivity
  have hexp_sq : ‖ξ‖ ^ 2 ≤ (c_low / 8)⁻¹ * Real.exp ((c_low / 8) * ‖ξ‖ ^ 2) := by
    have h1 : (c_low / 8) * ‖ξ‖ ^ 2 ≤ Real.exp ((c_low / 8) * ‖ξ‖ ^ 2) := by
      linarith [Real.add_one_le_exp ((c_low / 8) * ‖ξ‖ ^ 2)]
    calc
      ‖ξ‖ ^ 2 = (c_low / 8)⁻¹ * ((c_low / 8) * ‖ξ‖ ^ 2) := by field_simp [hc8_pos.ne']
      _ ≤ (c_low / 8)⁻¹ * Real.exp ((c_low / 8) * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc8_pos.le)
  have hlin_exp : ‖ξ‖ + M_mean ≤
      ((1 + M_mean) + (c_low / 8)⁻¹) * Real.exp ((c_low / 8) * ‖ξ‖ ^ 2) := by
    have hlin_sq : ‖ξ‖ + M_mean ≤ (1 + M_mean) + ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg (‖ξ‖ - 1)]
    have hexp_one : (1 : ℝ) ≤ Real.exp ((c_low / 8) * ‖ξ‖ ^ 2) := Real.one_le_exp (by positivity)
    calc
      ‖ξ‖ + M_mean ≤ (1 + M_mean) * 1 + ‖ξ‖ ^ 2 := by linarith
      _ ≤ (1 + M_mean) * Real.exp ((c_low / 8) * ‖ξ‖ ^ 2) +
            (c_low / 8)⁻¹ * Real.exp ((c_low / 8) * ‖ξ‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hexp_one (by positivity)) hexp_sq
      _ = ((1 + M_mean) + (c_low / 8)⁻¹) * Real.exp ((c_low / 8) * ‖ξ‖ ^ 2) := by ring
  have hscore_exp : ‖scoreVec (linGaussDensity ctxVec Sigma) h θ ξ‖ ≤
      C_poly * Real.exp ((c_low / 8) * ‖ξ‖ ^ 2) := by
    have hsk_nn : 0 ≤ Real.sqrt M_ctx * K_inv := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    calc
      ‖scoreVec (linGaussDensity ctxVec Sigma) h θ ξ‖
        ≤ (Real.sqrt M_ctx * K_inv) * (‖ξ‖ + M_mean) := by linarith
      _ ≤ (Real.sqrt M_ctx * K_inv) *
            (((1 + M_mean) + (c_low / 8)⁻¹) * Real.exp ((c_low / 8) * ‖ξ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hlin_exp hsk_nn
      _ = C_poly * Real.exp ((c_low / 8) * ‖ξ‖ ^ 2) := by dsimp only [C_poly]; ring
  rw [hgrad_norm]
  calc
    linGaussDensity ctxVec Sigma h θ ξ * ‖scoreVec (linGaussDensity ctxVec Sigma) h θ ξ‖
      ≤ (C₀ * Real.exp (-(c_low / 4) * ‖ξ‖ ^ 2)) *
          (C_poly * Real.exp ((c_low / 8) * ‖ξ‖ ^ 2)) :=
        mul_le_mul (h_dens_bound h ξ hθ) hscore_exp (norm_nonneg _) (by positivity)
    _ = C₁ * Real.exp (-(c_low / 8) * ‖ξ‖ ^ 2) := by
        have hexp_comb : Real.exp (-(c_low / 4) * ‖ξ‖ ^ 2) *
            Real.exp ((c_low / 8) * ‖ξ‖ ^ 2) = Real.exp (-(c_low / 8) * ‖ξ‖ ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          (C₀ * Real.exp (-(c_low / 4) * ‖ξ‖ ^ 2)) *
              (C_poly * Real.exp ((c_low / 8) * ‖ξ‖ ^ 2))
            = C₁ * (Real.exp (-(c_low / 4) * ‖ξ‖ ^ 2) *
                Real.exp ((c_low / 8) * ‖ξ‖ ^ 2)) := by dsimp only [C₁]; ring
          _ = C₁ * Real.exp (-(c_low / 8) * ‖ξ‖ ^ 2) := by rw [hexp_comb]

/-- Integrable domination of $\|s(\cdot \mid \eta, \theta)\|_2^2 f(\cdot \mid \eta, \theta)$ on
$\overline{B}_{\epsilon/2}(\theta^*)$ (Assumption 4.2(ii)) for Example 2 (`\label{cont-1}`, lines
1302--1314): there exists $C > 0$ such that $\xi \mapsto C(1 + \|\xi\|_2^2)\exp(-\|\xi\|_2^2 / C)$
is Lebesgue integrable on $\mathbb{R}^d$ and bounds $\|s(\xi \mid \eta, \theta)\|_2^2
f(\xi \mid \eta, \theta)$ uniformly over $\eta \in \mathcal{H}$ and $\theta \in
\overline{B}_{\epsilon/2}(\theta^*)$. -/
theorem linGauss_score_sq_density_dominated_closedBall [Finite H]
    (ctxVec : H → EuclideanSpace ℝ (Fin dCtx))
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosDef)
    (thetaStar : EuclideanSpace ℝ (Fin (d * dCtx + d))) {eps : ℝ} (heps : 0 < eps) :
    ∃ C : ℝ, 0 < C ∧
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        C * (1 + ‖ξ‖ ^ 2) * Real.exp (-(‖ξ‖ ^ 2 / C))) Set.univ volume ∧
      ∀ h, ∀ ξ : EuclideanSpace ℝ (Fin d), ∀ θ ∈ Metric.closedBall thetaStar (eps / 2),
        ‖scoreVec (linGaussDensity ctxVec Sigma) h θ ξ‖ ^ 2 *
          linGaussDensity ctxVec Sigma h θ ξ ≤
            C * (1 + ‖ξ‖ ^ 2) * Real.exp (-(‖ξ‖ ^ 2 / C)) := by
  let _ := Fintype.ofFinite H
  obtain ⟨c_low, hc_low_pos, hc_low⟩ := exists_pos_inv_quad_lower_bound hSigma
  have heps2_nonneg : 0 ≤ eps / 2 := (half_pos heps).le
  let M_mean : ℝ :=
    ∑ h : H, ‖linGaussMeanCLM (d := d) (dCtx := dCtx) ctxVec h‖ * (‖thetaStar‖ + eps / 2)
  have hM_mean_nn : 0 ≤ M_mean :=
    Finset.sum_nonneg fun h _ ↦ mul_nonneg (norm_nonneg _) (by positivity)
  have hmean_bound (h : H) {θ : EuclideanSpace ℝ (Fin (d * dCtx + d))}
      (hθ : θ ∈ Metric.closedBall thetaStar (eps / 2)) :
      ‖linGaussMean ctxVec h θ‖ ≤ M_mean := by
    have hθ_norm : ‖θ‖ ≤ ‖thetaStar‖ + eps / 2 := by
      have hdist : ‖θ - thetaStar‖ ≤ eps / 2 := by simpa [dist_eq_norm] using hθ
      calc
        ‖θ‖ = ‖(θ - thetaStar) + thetaStar‖ := by simp
        _ ≤ ‖θ - thetaStar‖ + ‖thetaStar‖ := norm_add_le _ _
        _ ≤ ‖thetaStar‖ + eps / 2 := by linarith
    have hle_single : ‖linGaussMean ctxVec h θ‖ ≤
        ‖linGaussMeanCLM (d := d) (dCtx := dCtx) ctxVec h‖ * (‖thetaStar‖ + eps / 2) :=
      ((linGaussMeanCLM (d := d) (dCtx := dCtx) ctxVec h).le_opNorm θ).trans
        (mul_le_mul_of_nonneg_left hθ_norm (norm_nonneg _))
    exact hle_single.trans (Finset.single_le_sum
      (fun h' _ ↦ mul_nonneg (norm_nonneg _) (by positivity)) (Finset.mem_univ h))
  let C_norm : ℝ :=
    (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * Sigma.det ^ (-(1 : ℝ) / 2)
  have hC_norm_pos : 0 < C_norm := by have := hSigma.det_pos; positivity
  let C₀ : ℝ := C_norm * Real.exp ((c_low / 2) * M_mean ^ 2)
  have hC₀_pos : 0 < C₀ := by positivity
  have h_dens_bound (h : H) (ξ : EuclideanSpace ℝ (Fin d))
      {θ : EuclideanSpace ℝ (Fin (d * dCtx + d))}
      (hθ : θ ∈ Metric.closedBall thetaStar (eps / 2)) :
      linGaussDensity ctxVec Sigma h θ ξ ≤ C₀ * Real.exp (-(c_low / 4) * ‖ξ‖ ^ 2) := by
    let m := linGaussMean ctxVec h θ
    have hm : ‖m‖ ≤ M_mean := hmean_bound h hθ
    have hξ_tri : ‖ξ‖ ≤ ‖ξ - m‖ + M_mean := by
      calc
        ‖ξ‖ = ‖(ξ - m) + m‖ := by simp
        _ ≤ ‖ξ - m‖ + ‖m‖ := norm_add_le _ _
        _ ≤ ‖ξ - m‖ + M_mean := by linarith
    have hsq_tri : ‖ξ‖ ^ 2 ≤ 2 * ‖ξ - m‖ ^ 2 + 2 * M_mean ^ 2 := by
      have h1 : ‖ξ‖ ^ 2 ≤ (‖ξ - m‖ + M_mean) ^ 2 := by
        nlinarith [norm_nonneg ξ, norm_nonneg (ξ - m)]
      nlinarith [sq_nonneg (‖ξ - m‖ - M_mean)]
    have hquad_low : c_low * (‖ξ‖ ^ 2 / 2 - M_mean ^ 2) ≤
        ⟪ξ - m, Sigma⁻¹.toEuclideanLin (ξ - m)⟫ :=
      (mul_le_mul_of_nonneg_left (by linarith) hc_low_pos.le).trans (hc_low (ξ - m))
    have hexp_arg : -⟪ξ - m, Sigma⁻¹.toEuclideanLin (ξ - m)⟫ / 2 ≤
        (c_low / 2) * M_mean ^ 2 + -(c_low / 4) * ‖ξ‖ ^ 2 := by linarith
    rw [linGaussDensity_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
    change C_norm * Real.exp (-⟪ξ - m, Sigma⁻¹.toEuclideanLin (ξ - m)⟫ / 2) ≤
      C₀ * Real.exp (-(c_low / 4) * ‖ξ‖ ^ 2)
    calc
      C_norm * Real.exp (-⟪ξ - m, Sigma⁻¹.toEuclideanLin (ξ - m)⟫ / 2)
        ≤ C_norm * Real.exp ((c_low / 2) * M_mean ^ 2 + -(c_low / 4) * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hC_norm_pos.le
      _ = C₀ * Real.exp (-(c_low / 4) * ‖ξ‖ ^ 2) := by
          rw [Real.exp_add]; dsimp only [C₀]; ring
  let M_ctx : ℝ := 1 + ∑ h : H, ‖ctxVec h‖ ^ 2
  have hM_ctx_pos : 0 < M_ctx := by positivity
  let K_inv : ℝ := ‖(Matrix.toEuclideanLin Sigma⁻¹).toContinuousLinearMap‖
  let C_score : ℝ := M_ctx * K_inv ^ 2 * (2 * (1 + M_mean ^ 2))
  have hC_score_nn : 0 ≤ C_score := by have : 0 ≤ K_inv := norm_nonneg _; positivity
  let C : ℝ := max (max 1 (C_score * C₀)) (4 / c_low)
  have hC_ge_one : 1 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge_one
  have hC_prod : C_score * C₀ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC_exp : 4 / c_low ≤ C := le_max_right _ _
  refine ⟨C, hC_pos, ?_, fun h ξ θ hθ ↦ ?_⟩
  · rw [integrableOn_univ]
    let a : ℝ := (2 * C)⁻¹
    have ha_pos : 0 < a := by positivity
    have hdom_int : Integrable
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (C * (1 + a⁻¹)) * Real.exp (-a * ‖ξ‖ ^ 2))
        volume :=
      integrable_const_mul_exp_neg_mul_norm_sq ha_pos (C * (1 + a⁻¹))
    have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        C * (1 + ‖ξ‖ ^ 2) * Real.exp (-(‖ξ‖ ^ 2 / C))) :=
      (continuous_const.mul (continuous_const.add (continuous_norm.pow 2))).mul
        (Real.continuous_exp.comp ((continuous_norm.pow 2).div_const C).neg)
    refine hdom_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    have hnonneg : 0 ≤ C * (1 + ‖ξ‖ ^ 2) * Real.exp (-(‖ξ‖ ^ 2 / C)) := by positivity
    rw [Real.norm_of_nonneg hnonneg]
    have hexp_sq : ‖ξ‖ ^ 2 ≤ a⁻¹ * Real.exp (a * ‖ξ‖ ^ 2) := by
      have h1 : a * ‖ξ‖ ^ 2 ≤ Real.exp (a * ‖ξ‖ ^ 2) := by
        linarith [Real.add_one_le_exp (a * ‖ξ‖ ^ 2)]
      calc
        ‖ξ‖ ^ 2 = a⁻¹ * (a * ‖ξ‖ ^ 2) := by field_simp [ha_pos.ne']
        _ ≤ a⁻¹ * Real.exp (a * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ha_pos.le)
    have hone_le : (1 : ℝ) ≤ Real.exp (a * ‖ξ‖ ^ 2) := Real.one_le_exp (by positivity)
    have hpoly : 1 + ‖ξ‖ ^ 2 ≤ (1 + a⁻¹) * Real.exp (a * ‖ξ‖ ^ 2) := by
      calc
        1 + ‖ξ‖ ^ 2 ≤ 1 * Real.exp (a * ‖ξ‖ ^ 2) + a⁻¹ * Real.exp (a * ‖ξ‖ ^ 2) := by
          linarith
        _ = (1 + a⁻¹) * Real.exp (a * ‖ξ‖ ^ 2) := by ring
    have hexp_comb : Real.exp (a * ‖ξ‖ ^ 2) * Real.exp (-(‖ξ‖ ^ 2 / C)) =
        Real.exp (-a * ‖ξ‖ ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [a]
      field_simp [hC_pos.ne']
      ring
    calc
      C * (1 + ‖ξ‖ ^ 2) * Real.exp (-(‖ξ‖ ^ 2 / C))
        ≤ C * ((1 + a⁻¹) * Real.exp (a * ‖ξ‖ ^ 2)) * Real.exp (-(‖ξ‖ ^ 2 / C)) := by
          gcongr
      _ = (C * (1 + a⁻¹)) * (Real.exp (a * ‖ξ‖ ^ 2) * Real.exp (-(‖ξ‖ ^ 2 / C))) := by ring
      _ = (C * (1 + a⁻¹)) * Real.exp (-a * ‖ξ‖ ^ 2) := by rw [hexp_comb]
  · have hctx_le : 1 + ‖ctxVec h‖ ^ 2 ≤ M_ctx := by
      dsimp only [M_ctx]
      linarith [Finset.single_le_sum (fun h' _ ↦ sq_nonneg ‖ctxVec h'‖) (Finset.mem_univ h)]
    have hT_norm : ‖Sigma⁻¹.toEuclideanLin (ξ - linGaussMean ctxVec h θ)‖ ≤
        K_inv * (‖ξ‖ + M_mean) := by
      have hell_norm : ‖ξ - linGaussMean ctxVec h θ‖ ≤ ‖ξ‖ + M_mean :=
        (norm_sub_le _ _).trans (by linarith [hmean_bound h hθ])
      exact ((Matrix.toEuclideanLin Sigma⁻¹).toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hell_norm (norm_nonneg _))
    have hquad_poly : (‖ξ‖ + M_mean) ^ 2 ≤ 2 * (1 + M_mean ^ 2) * (1 + ‖ξ‖ ^ 2) := by
      nlinarith [sq_nonneg (‖ξ‖ - M_mean), sq_nonneg (M_mean * ‖ξ‖)]
    have hscore_sq : ‖scoreVec (linGaussDensity ctxVec Sigma) h θ ξ‖ ^ 2 ≤
        C_score * (1 + ‖ξ‖ ^ 2) := by
      calc
        ‖scoreVec (linGaussDensity ctxVec Sigma) h θ ξ‖ ^ 2
          ≤ (1 + ‖ctxVec h‖ ^ 2) *
              ‖Sigma⁻¹.toEuclideanLin (ξ - linGaussMean ctxVec h θ)‖ ^ 2 :=
            norm_scoreVec_linGaussDensity_sq_le ctxVec hSigma h θ ξ
        _ ≤ M_ctx * (K_inv * (‖ξ‖ + M_mean)) ^ 2 :=
            mul_le_mul hctx_le (pow_le_pow_left₀ (norm_nonneg _) hT_norm 2)
              (sq_nonneg _) hM_ctx_pos.le
        _ = M_ctx * K_inv ^ 2 * (‖ξ‖ + M_mean) ^ 2 := by ring
        _ ≤ M_ctx * K_inv ^ 2 * (2 * (1 + M_mean ^ 2) * (1 + ‖ξ‖ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left hquad_poly ?_
            have : 0 ≤ K_inv := norm_nonneg _
            positivity
        _ = C_score * (1 + ‖ξ‖ ^ 2) := by dsimp only [C_score]; ring
    have hf_nn : 0 ≤ linGaussDensity ctxVec Sigma h θ ξ :=
      (linGaussDensity_pos ctxVec hSigma h θ ξ).le
    have hexp_le : Real.exp (-(c_low / 4) * ‖ξ‖ ^ 2) ≤ Real.exp (-(‖ξ‖ ^ 2 / C)) := by
      refine Real.exp_le_exp.mpr ?_
      have hrate : ‖ξ‖ ^ 2 / C ≤ (c_low / 4) * ‖ξ‖ ^ 2 := by
        have hinv : C⁻¹ ≤ c_low / 4 := by
          rw [inv_le_iff_one_le_mul₀ hC_pos]
          have hmul : 1 ≤ (c_low / 4) * C := by
            have h1 : 1 = (c_low / 4) * (4 / c_low) := by field_simp [hc_low_pos.ne']
            rw [h1]
            exact mul_le_mul_of_nonneg_left hC_exp (by positivity)
          linarith
        calc
          ‖ξ‖ ^ 2 / C = C⁻¹ * ‖ξ‖ ^ 2 := by ring
          _ ≤ (c_low / 4) * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
      linarith
    calc
      ‖scoreVec (linGaussDensity ctxVec Sigma) h θ ξ‖ ^ 2 *
          linGaussDensity ctxVec Sigma h θ ξ
        ≤ (C_score * (1 + ‖ξ‖ ^ 2)) * (C₀ * Real.exp (-(c_low / 4) * ‖ξ‖ ^ 2)) :=
          mul_le_mul hscore_sq (h_dens_bound h ξ hθ) hf_nn (by positivity)
      _ = (C_score * C₀) * (1 + ‖ξ‖ ^ 2) * Real.exp (-(c_low / 4) * ‖ξ‖ ^ 2) := by ring
      _ ≤ C * (1 + ‖ξ‖ ^ 2) * Real.exp (-(‖ξ‖ ^ 2 / C)) := by
          have h0 : 0 ≤ (C_score * C₀) * (1 + ‖ξ‖ ^ 2) := by positivity
          have h1 : (C_score * C₀) * (1 + ‖ξ‖ ^ 2) ≤ C * (1 + ‖ξ‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hC_prod (by positivity)
          exact mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)

end LinearGaussianExample

end Papers.arxiv_2602_22047
