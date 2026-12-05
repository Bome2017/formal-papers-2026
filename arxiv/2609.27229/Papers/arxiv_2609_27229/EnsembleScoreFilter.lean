module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Hu, Feng Bao, Zezhong Zhang, Yanzhao
   Cao, Guannan Zhang, "Data-Assimilation-Assisted Reinforcement Learning for Power Grid Control
   under Load Uncertainty", arXiv:2609.27229 (v1), https://arxiv.org/abs/2609.27229. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   equations, and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.Filtering.EnsembleFilter
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Bayesian Filtering and the Ensemble Score Filter

Formalization of the nonlinear Bayesian data assimilation framework and the score-based Ensemble
Score Filter (EnSF) from Hu, Bao, Zhang, Cao, and Zhang (`arXiv:2609.27229v1`), establishing:
1. **Discrete-time Bayesian filtering and MMSE conditional expectation**: stochastic state
   dynamics `stochasticStateSeq`, additive-noise observations `noisyObsSeq`, observation
   $\sigma$-algebra filtrations `obsSigmaAlgebra`, conditional-expectation state estimators
   `optimalFilterEstimate` with exact Hilbert-space Pythagorean decomposition and minimum
   mean-square error ($L^2$) optimality, Chapman–Kolmogorov prediction `chapmanKolmogorovPrior`
   with Fubini mass conservation, and Bayes' rule updates `bayesPosteriorDensity` with unit
   normalization and positive scale invariance for unnormalized Gaussian observation likelihoods
   (`ProbabilityTheory.gaussianObsLikelihood`).
2. **EnSF linear pseudo-time diffusion schedule and moment ODEs**: linear schedules `ensfAlpha`
   ($\alpha_\tau = 1 - \tau$) and `ensfBetaSq` ($\beta_\tau^2 = \tau$), logarithmic drift and
   diffusion-squared operators `sdeDriftFromAlpha` and `sdeDiffSqFromSchedule`, closed-form
   coefficients `ensfDrift` and `ensfDiffusionSq`, strict positivity on $[0, 1)$, and exact
   mean and variance ordinary differential equations on $[0, 1)$.
3. **Isotropic Gaussian transition density and unconditional score integral formula**: transition
   kernels `ensfTransitionDensity` on `EuclideanSpace ℝ (Fin d)`, coordinatewise factorization
   into `ProbabilityTheory.gaussianPDFReal`, exact unit Lebesgue integral via volume-preserving
   $L^2$-product equivalence, exact Fréchet gradient, diffused marginal density
   `ensfMarginalDensity`, logarithmic score `ensfScore`, importance weight `ensfWeight`,
   reverse-time drift `ensfReverseDrift`, and the unconditional integral score representation
   `ensfScore_eq_integral` for arbitrary probability densities $Q_0$ without moment assumptions.
4. **Monte Carlo score approximation, sequential prediction, damped Bayes score, and ensemble
   mean**: mini-batch normalized weights `ensfMcWeight` (via
   `ProbabilityTheory.normalizeWeights` and `ProbabilityTheory.IsProbDist`), prefactor-cancelled
   softmax weights, empirical Gaussian-mixture log-gradient identity for `ensfMcScore`, terminal
   standard-Gaussian convergence as $\tau \to 1^-$, ensemble propagation `ensfPropagateEnsemble`,
   prior score `ensfPriorScore`, likelihood damping `IsEnsfDamping` and `ensfDamping`, damped
   posterior score `ensfPosteriorScore` with exact Bayes boundary identities at $\tau = 1$ and
   $\tau = 0$, filtered ensemble mean `ensfStateEstimate` bridged to
   `ProbabilityTheory.ensembleMean`, and non-degenerate standard-Gaussian witnesses on
   `EuclideanSpace ℝ (Fin d)`.

## Main declarations
* `ProbabilityTheory.stochasticStateSeq`, `ProbabilityTheory.noisyObsSeq`,
  `ProbabilityTheory.obsSigmaAlgebra`, `ProbabilityTheory.optimalFilterEstimate`,
  `ProbabilityTheory.integral_norm_sub_optimalFilterEstimate_sq_le`,
  `ProbabilityTheory.chapmanKolmogorovPrior`,
  `ProbabilityTheory.integral_chapmanKolmogorovPrior_eq_one`,
  `ProbabilityTheory.bayesPosteriorDensity`,
  `ProbabilityTheory.integral_bayesPosteriorDensity_eq_one`,
  `ProbabilityTheory.bayesPosteriorDensity_const_mul`.
* `ProbabilityTheory.ensfAlpha`, `ProbabilityTheory.ensfBetaSq`,
  `ProbabilityTheory.sdeDriftFromAlpha`, `ProbabilityTheory.sdeDiffSqFromSchedule`,
  `ProbabilityTheory.ensfDrift`, `ProbabilityTheory.ensfDiffusionSq`,
  `ProbabilityTheory.sdeDriftFromAlpha_ensfAlpha`, `ProbabilityTheory.sdeDiffSqFromSchedule_ensf`,
  `ProbabilityTheory.hasDerivAt_ensfAlpha_smul`, `ProbabilityTheory.hasDerivAt_ensfBetaSq_ode`.
* `ProbabilityTheory.ensfTransitionDensity`,
  `ProbabilityTheory.integral_ensfTransitionDensity_eq_one`,
  `ProbabilityTheory.hasGradientAt_ensfTransitionDensity`,
  `ProbabilityTheory.ensfMarginalDensity`, `ProbabilityTheory.ensfMarginalDensity_pos`,
  `ProbabilityTheory.integral_ensfMarginalDensity_eq_one`, `ProbabilityTheory.ensfScore`,
  `ProbabilityTheory.ensfWeight`, `ProbabilityTheory.integral_ensfWeight_mul_eq_one`,
  `ProbabilityTheory.ensfScore_eq_integral`, `ProbabilityTheory.ensfScore_one`,
  `ProbabilityTheory.ensfReverseDrift`.
* `ProbabilityTheory.ensfMcWeight`, `ProbabilityTheory.ensfMcScore`,
  `ProbabilityTheory.isProbDist_ensfMcWeight`, `ProbabilityTheory.ensfMcWeight_eq_softmax`,
  `ProbabilityTheory.gradient_log_empiricalMixture_eq_ensfMcScore`,
  `ProbabilityTheory.tendsto_ensfMcScore_nhdsWithin_one`,
  `ProbabilityTheory.ensfPropagateEnsemble`, `ProbabilityTheory.ensfPriorScore`,
  `ProbabilityTheory.IsEnsfDamping`, `ProbabilityTheory.ensfDamping`,
  `ProbabilityTheory.ensfPosteriorScore`, `ProbabilityTheory.gradient_log_bayesPosteriorDensity_eq`,
  `ProbabilityTheory.ensfStateEstimate`, `ProbabilityTheory.exists_stdGaussian_ensfScore_witness`.

## Source correspondence
* `main.tex`, `\label{sec:data_assimilation}`:
  * `\label{sec:da_bayesian_filtering}`:
    * `\label{eq:da_state}`: `stochasticStateSeq`, `stochasticStateSeq_zero`,
      `stochasticStateSeq_succ`.
    * `\label{eq:da_observation}`: `noisyObsSeq`, `noisyObsSeq_def`, `noisyObsSeq_apply`.
    * `\label{eq:da_observation_noise}`, `\label{eq:da_likelihood}`:
      `bayesPosteriorDensity_mul_gaussianObsLikelihood` (reusing
      `ProbabilityTheory.obsQuadraticForm` and `ProbabilityTheory.gaussianObsLikelihood` from
      `PaperLib.Probability.Filtering.EnsembleFilter`).
    * `\label{eq:da_observation_filtration}`: `obsSigmaAlgebra`, `obsSigmaAlgebra_def`,
      `obsSigmaAlgebra_zero`, `obsSigmaAlgebra_succ`, `obsSigmaAlgebra_mono`,
      `measurable_obs_of_le`, `obsSigmaAlgebra_le`.
    * `\label{eq:da_optimal_estimate}`, `\label{eq:da_filtering_density}`:
      `optimalFilterEstimate`, `optimalFilterEstimate_def`, `optimalFilterEstimate_apply`,
      `stronglyMeasurable_optimalFilterEstimate`,
      `integral_norm_sub_eq_add_optimalFilterEstimate_sq`,
      `integral_norm_sub_optimalFilterEstimate_sq_le`.
    * `\label{eq:da_prediction}`: `chapmanKolmogorovPrior`, `chapmanKolmogorovPrior_def`,
      `chapmanKolmogorovPrior_apply`, `chapmanKolmogorovPrior_nonneg`,
      `integral_chapmanKolmogorovPrior_eq_one`.
    * `\label{eq:da_likelihood_definition}`, `\label{eq:da_update}`: `bayesPosteriorDensity`,
      `bayesPosteriorDensity_def`, `bayesPosteriorDensity_apply`, `bayesPosteriorDensity_nonneg`,
      `integral_bayesPosteriorDensity_eq_one`, `bayesPosteriorDensity_const_mul`.
  * `\label{sec:ensf}`:
    * `\label{eq:ensf_forward_sde}`, `\label{eq:ensf_coefficients}`, `\label{eq:ensf_schedule}`:
      `ensfAlpha`, `ensfBetaSq`, `sdeDriftFromAlpha`, `sdeDiffSqFromSchedule`, `ensfDrift`,
      `ensfDiffusionSq`, `hasDerivAt_log_ensfAlpha`, `sdeDriftFromAlpha_ensfAlpha`,
      `sdeDiffSqFromSchedule_ensf`, `ensfDiffusionSq_pos`, `hasDerivAt_ensfAlpha_smul`,
      `hasDerivAt_ensfBetaSq_ode`, `tendsto_ensfAlpha_one`, `tendsto_ensfBetaSq_one`.
    * `\label{eq:ensf_transition_density}`: `ensfTransitionDensity`, `ensfTransitionDensity_pos`,
      `ensfTransitionDensity_le`, `ensfTransitionDensity_one`,
      `ensfTransitionDensity_eq_prod_gaussianPDFReal`, `integrable_ensfTransitionDensity`,
      `integral_ensfTransitionDensity_eq_one`, `hasGradientAt_ensfTransitionDensity`.
    * `\label{eq:ensf_score}`, `\label{eq:ensf_reverse_sde}`,
      `\label{eq:ensf_marginal_density}`, `\label{eq:ensf_score_integral}`,
      `\label{eq:ensf_weight}`, `\label{eq:ensf_weight_normalization}`:
      `ensfMarginalDensity`, `ensfScore`, `ensfWeight`, `ensfReverseDrift`,
      `ensfMarginalDensity_pos`, `integral_ensfMarginalDensity_eq_one`,
      `integral_ensfWeight_mul_eq_one`, `hasGradientAt_ensfMarginalDensity`,
      `ensfScore_eq_integral`, `ensfMarginalDensity_one`, `ensfScore_one`,
      `exists_stdGaussian_ensfScore_witness`.
    * `\label{eq:ensf_mc_score}`, `\label{eq:ensf_mc_weight}`: `ensfMcWeight`, `ensfMcScore`,
      `ensfMcWeight_pos`, `sum_ensfMcWeight_eq_one`, `isProbDist_ensfMcWeight`,
      `ensfMcWeight_eq_softmax`, `hasGradientAt_log_empiricalMixture_ensfMcScore`,
      `gradient_log_empiricalMixture_eq_ensfMcScore`, `ensfMcScore_fin_one`, `ensfMcScore_one`,
      `tendsto_ensfMcScore_nhdsWithin_one`.
    * `\label{eq:ensf_prediction}`, `\label{eq:ensf_prior_score}`,
      `\label{eq:ensf_posterior_score}`, `\label{eq:ensf_damping_conditions}`,
      `\label{eq:ensf_damping}`, `\label{eq:ensf_state_estimate}`:
      `ensfPropagateEnsemble`, `ensfPriorScore`, `IsEnsfDamping`, `ensfDamping`,
      `isEnsfDamping_ensfDamping`, `not_isEnsfDamping_const`, `ensfPosteriorScore`,
      `ensfPosteriorScore_one`, `ensfPosteriorScore_zero`,
      `gradient_log_bayesPosteriorDensity_eq`, `ensfPosteriorScore_zero_eq_bayes_score`,
      `ensfStateEstimate`, `ensfStateEstimate_ofLp_eq_ensembleMean`,
      `ensfStateEstimate_eq_toLp_ensembleMean`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2609_27229

namespace ProbabilityTheory

/-! ### Section 3.1: State-Observation Rollout, Filtration, MMSE, and Recursive Bayes Filtering -/

section DiscreteStateAndObservation

/-- Recursive discrete-time state trajectory $X_{t_{n+1}} = f_n(X_{t_n}, \omega_{t_n})$ starting
from $X_{t_0} = x_0$. -/
def stochasticStateSeq {X W : Type*} (f : ℕ → X → W → X) (x₀ : X) (ω : ℕ → W) : ℕ → X
  | 0 => x₀
  | n + 1 => f n (stochasticStateSeq f x₀ ω n) (ω n)
@[simp, grind =] lemma stochasticStateSeq_zero {X W : Type*} (f : ℕ → X → W → X) (x₀ : X)
    (ω : ℕ → W) : stochasticStateSeq f x₀ ω 0 = x₀ := rfl
@[simp, grind =] lemma stochasticStateSeq_succ {X W : Type*} (f : ℕ → X → W → X) (x₀ : X)
    (ω : ℕ → W) (n : ℕ) :
    stochasticStateSeq f x₀ ω (n + 1) = f n (stochasticStateSeq f x₀ ω n) (ω n) := rfl

/-- Additive-noise observation sequence $Y_{t_n} = h_n(X_{t_n}) + \epsilon_{t_n}$. -/
def noisyObsSeq {X Y : Type*} [Add Y] (h : ℕ → X → Y) (Xseq : ℕ → X) (ε : ℕ → Y) (n : ℕ) : Y :=
  h n (Xseq n) + ε n
lemma noisyObsSeq_def {X Y : Type*} [Add Y] (h : ℕ → X → Y) (Xseq : ℕ → X) (ε : ℕ → Y) :
    noisyObsSeq h Xseq ε = fun n ↦ h n (Xseq n) + ε n := rfl
@[simp, grind =] lemma noisyObsSeq_apply {X Y : Type*} [Add Y] (h : ℕ → X → Y) (Xseq : ℕ → X)
    (ε : ℕ → Y) (n : ℕ) : noisyObsSeq h Xseq ε n = h n (Xseq n) + ε n := rfl

end DiscreteStateAndObservation

section ObservationFiltrationAndOptimalEstimate

/-- Observation $\sigma$-algebra $\mathcal{Y}_n = \sigma(Y_{t_1}, \dots, Y_{t_n})$ generated by
observations $Y_{t_1}, \dots, Y_{t_n}$. -/
@[instance_reducible]
def obsSigmaAlgebra {Ω Y : Type*} [MeasurableSpace Y] (obs : ℕ → Ω → Y) (n : ℕ) :
    MeasurableSpace Ω :=
  ⨆ k : Fin n, MeasurableSpace.comap (obs (k.1 + 1)) inferInstance
lemma obsSigmaAlgebra_def {Ω Y : Type*} [MeasurableSpace Y] (obs : ℕ → Ω → Y) (n : ℕ) :
    obsSigmaAlgebra obs n =
      ⨆ k : Fin n, MeasurableSpace.comap (obs (k.1 + 1)) inferInstance := rfl

/-- Before any observations arrive ($n = 0$), $\mathcal{Y}_0$ is the trivial $\sigma$-algebra. -/
@[simp, grind =]
theorem obsSigmaAlgebra_zero {Ω Y : Type*} [MeasurableSpace Y] (obs : ℕ → Ω → Y) :
    obsSigmaAlgebra obs 0 = ⊥ := by simp [obsSigmaAlgebra]

/-- One-step recursion $\mathcal{Y}_{n+1} = \mathcal{Y}_n \vee \sigma(Y_{t_{n+1}})$. -/
theorem obsSigmaAlgebra_succ {Ω Y : Type*} [MeasurableSpace Y] (obs : ℕ → Ω → Y) (n : ℕ) :
    obsSigmaAlgebra obs (n + 1) =
      obsSigmaAlgebra obs n ⊔ MeasurableSpace.comap (obs (n + 1)) inferInstance := by
  apply le_antisymm
  · refine iSup_le fun k ↦ ?_
    rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
    · exact le_sup_of_le_left (le_iSup (fun j : Fin n ↦
        MeasurableSpace.comap (obs (j.1 + 1)) inferInstance) j)
    · exact le_sup_right
  · refine sup_le (iSup_le fun j ↦ ?_) ?_
    · exact le_iSup (fun k : Fin (n + 1) ↦
        MeasurableSpace.comap (obs (k.1 + 1)) inferInstance) j.castSucc
    · exact le_iSup (fun k : Fin (n + 1) ↦
        MeasurableSpace.comap (obs (k.1 + 1)) inferInstance) (Fin.last n)

/-- Monotonicity of the observation filtration $n \mapsto \mathcal{Y}_n$. -/
theorem obsSigmaAlgebra_mono {Ω Y : Type*} [MeasurableSpace Y] (obs : ℕ → Ω → Y) :
    Monotone (obsSigmaAlgebra obs) := fun _ n hmn ↦
  iSup_le fun k ↦ le_iSup (fun j : Fin n ↦ MeasurableSpace.comap (obs (j.1 + 1)) inferInstance)
    (Fin.castLE hmn k)

/-- Every observation $Y_{t_k}$ with $1 \le k \le n$ is measurable with respect to
$\mathcal{Y}_n$. -/
theorem measurable_obs_of_le {Ω Y : Type*} [MeasurableSpace Y] (obs : ℕ → Ω → Y) {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) : Measurable[obsSigmaAlgebra obs n] (obs k) := by
  let idx : Fin n := ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk Nat.one_pos) hkn⟩
  have hidx : idx.1 + 1 = k := Nat.sub_add_cancel hk
  have hle : MeasurableSpace.comap (obs k) inferInstance ≤ obsSigmaAlgebra obs n := by
    rw [← hidx]
    exact le_iSup (fun j : Fin n ↦ MeasurableSpace.comap (obs (j.1 + 1)) inferInstance) idx
  exact Measurable.of_comap_le hle

/-- If each observation $Y_{t_k}$ ($1 \le k \le n$) is measurable on $(\Omega, m_0)$, then
$\mathcal{Y}_n$ is a sub-$\sigma$-algebra of $m_0$. -/
theorem obsSigmaAlgebra_le {Ω Y : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace Y]
    {obs : ℕ → Ω → Y} {n : ℕ} (hobs : ∀ k, 1 ≤ k → k ≤ n → Measurable (obs k)) :
    obsSigmaAlgebra obs n ≤ m₀ :=
  iSup_le fun k ↦
    (hobs (k.1 + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_of_lt k.2)).comap_le

/-- Optimal conditional-expectation state estimate
$\widehat{X}_{t_{n+1}} = \mathbb{E}[X_{t_{n+1}} \mid \mathcal{Y}_{n+1}]$. -/
noncomputable def optimalFilterEstimate {Ω Y E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (obs : ℕ → Ω → Y) (X : ℕ → Ω → E) (n : ℕ) : Ω → E :=
  μ[X (n + 1) | obsSigmaAlgebra obs (n + 1)]
lemma optimalFilterEstimate_def {Ω Y E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (obs : ℕ → Ω → Y) (X : ℕ → Ω → E) (n : ℕ) :
    optimalFilterEstimate μ obs X n = μ[X (n + 1) | obsSigmaAlgebra obs (n + 1)] := rfl
@[simp, grind =] lemma optimalFilterEstimate_apply {Ω Y E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (obs : ℕ → Ω → Y) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    optimalFilterEstimate μ obs X n ω = μ[X (n + 1) | obsSigmaAlgebra obs (n + 1)] ω := rfl

/-- Strong measurability of `optimalFilterEstimate μ obs X n` relative to $\mathcal{Y}_{n+1}$. -/
theorem stronglyMeasurable_optimalFilterEstimate {Ω Y E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (obs : ℕ → Ω → Y) (X : ℕ → Ω → E) (n : ℕ) :
    StronglyMeasurable[obsSigmaAlgebra obs (n + 1)] (optimalFilterEstimate μ obs X n) :=
  stronglyMeasurable_condExp

private lemma lp_norm_sq_eq_integral {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : Lp E 2 μ) :
    ‖g‖ ^ 2 = ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ real_inner_self_eq_norm_sq (g ω))

/-- Exact Hilbert-space Pythagorean identity decomposing the mean-square error of any
$\mathcal{Y}_{n+1}$-measurable $L^2$ estimator $Z$ into the conditional-expectation error plus
the squared $L^2$ discrepancy from `optimalFilterEstimate`. -/
theorem integral_norm_sub_eq_add_optimalFilterEstimate_sq {Ω Y E : Type*}
    [m₀ : MeasurableSpace Ω] [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {obs : ℕ → Ω → Y} {X : ℕ → Ω → E} {n : ℕ}
    (hm : obsSigmaAlgebra obs (n + 1) ≤ m₀) (hX : MemLp (X (n + 1)) 2 μ) {Z : Ω → E}
    (hZ_meas : AEStronglyMeasurable[obsSigmaAlgebra obs (n + 1)] Z μ) (hZ : MemLp Z 2 μ) :
    ∫ ω, ‖X (n + 1) ω - Z ω‖ ^ 2 ∂μ =
      (∫ ω, ‖X (n + 1) ω - optimalFilterEstimate μ obs X n ω‖ ^ 2 ∂μ) +
        ∫ ω, ‖optimalFilterEstimate μ obs X n ω - Z ω‖ ^ 2 ∂μ := by
  let fLp : Lp E 2 μ := hX.toLp (X (n + 1))
  let zLp : Lp E 2 μ := hZ.toLp Z
  let cLp : Lp E 2 μ := ↑(condExpL2 E ℝ hm fLp)
  have hz_meas' : AEStronglyMeasurable[obsSigmaAlgebra obs (n + 1)] zLp μ :=
    hZ_meas.congr hZ.coeFn_toLp.symm
  have hdiff_meas : AEStronglyMeasurable[obsSigmaAlgebra obs (n + 1)] (cLp - zLp : Lp E 2 μ) μ :=
    ((aestronglyMeasurable_condExpL2 hm fLp).sub hz_meas').congr (Lp.coeFn_sub cLp zLp).symm
  have horth : ⟪fLp - cLp, cLp - zLp⟫ = 0 := by
    rw [inner_sub_left, inner_condExpL2_eq_inner_fun hm fLp (cLp - zLp) hdiff_meas, sub_self]
  have hpyth : ‖fLp - zLp‖ ^ 2 = ‖fLp - cLp‖ ^ 2 + ‖cLp - zLp‖ ^ 2 := by
    have hsplit : fLp - zLp = (fLp - cLp) + (cLp - zLp) := by abel
    rw [hsplit, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
  have hc_ae : (cLp : Ω → E) =ᵐ[μ] optimalFilterEstimate μ obs X n :=
    hX.condExpL2_ae_eq_condExp hm
  have h1 : ‖fLp - zLp‖ ^ 2 = ∫ ω, ‖X (n + 1) ω - Z ω‖ ^ 2 ∂μ := by
    rw [lp_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub fLp zLp, hX.coeFn_toLp, hZ.coeFn_toLp] with ω hsub hf hz
    dsimp only [fLp, zLp] at hsub hf hz ⊢
    rw [hsub, Pi.sub_apply, hf, hz]
  have h2 : ‖fLp - cLp‖ ^ 2 =
      ∫ ω, ‖X (n + 1) ω - optimalFilterEstimate μ obs X n ω‖ ^ 2 ∂μ := by
    rw [lp_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub fLp cLp, hX.coeFn_toLp, hc_ae] with ω hsub hf hc
    dsimp only [fLp, cLp] at hsub hf hc ⊢
    rw [hsub, Pi.sub_apply, hf, hc]
  have h3 : ‖cLp - zLp‖ ^ 2 =
      ∫ ω, ‖optimalFilterEstimate μ obs X n ω - Z ω‖ ^ 2 ∂μ := by
    rw [lp_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub cLp zLp, hc_ae, hZ.coeFn_toLp] with ω hsub hc hz
    dsimp only [cLp, zLp] at hsub hc hz ⊢
    rw [hsub, Pi.sub_apply, hc, hz]
  linarith

/-- Minimum mean-square error ($L^2$) optimality of the conditional expectation
$\widehat{X}_{t_{n+1}} = \mathbb{E}[X_{t_{n+1}} \mid \mathcal{Y}_{n+1}]$ among all
$\mathcal{Y}_{n+1}$-measurable square-integrable state estimators. -/
theorem integral_norm_sub_optimalFilterEstimate_sq_le {Ω Y E : Type*}
    [m₀ : MeasurableSpace Ω] [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {obs : ℕ → Ω → Y} {X : ℕ → Ω → E} {n : ℕ}
    (hm : obsSigmaAlgebra obs (n + 1) ≤ m₀) (hX : MemLp (X (n + 1)) 2 μ) {Z : Ω → E}
    (hZ_meas : AEStronglyMeasurable[obsSigmaAlgebra obs (n + 1)] Z μ) (hZ : MemLp Z 2 μ) :
    ∫ ω, ‖X (n + 1) ω - optimalFilterEstimate μ obs X n ω‖ ^ 2 ∂μ ≤
      ∫ ω, ‖X (n + 1) ω - Z ω‖ ^ 2 ∂μ := by
  rw [integral_norm_sub_eq_add_optimalFilterEstimate_sq hm hX hZ_meas hZ]
  have hnn : 0 ≤ ∫ ω, ‖optimalFilterEstimate μ obs X n ω - Z ω‖ ^ 2 ∂μ :=
    integral_nonneg fun ω ↦ sq_nonneg _
  linarith

end ObservationFiltrationAndOptimalEstimate

section ChapmanKolmogorovAndBayesUpdate

/-- Chapman–Kolmogorov prior filtering density
$\pi_{n+1|n}(x) = \int p(x \mid x')\,\pi_{n|n}(x')\,d\nu(x')$. -/
noncomputable def chapmanKolmogorovPrior {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (pTrans : X → X → ℝ) (πPost : X → ℝ) (x : X) : ℝ :=
  ∫ x', pTrans x x' * πPost x' ∂ν
lemma chapmanKolmogorovPrior_def {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (pTrans : X → X → ℝ) (πPost : X → ℝ) :
    chapmanKolmogorovPrior ν pTrans πPost = fun x ↦ ∫ x', pTrans x x' * πPost x' ∂ν := rfl
@[simp, grind =] lemma chapmanKolmogorovPrior_apply {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (pTrans : X → X → ℝ) (πPost : X → ℝ) (x : X) :
    chapmanKolmogorovPrior ν pTrans πPost x = ∫ x', pTrans x x' * πPost x' ∂ν := rfl

/-- Nonnegativity of `chapmanKolmogorovPrior` for nonnegative transition kernels and posteriors. -/
theorem chapmanKolmogorovPrior_nonneg {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {pTrans : X → X → ℝ} {πPost : X → ℝ} {x : X} (hp : ∀ x', 0 ≤ pTrans x x')
    (hπ : ∀ x', 0 ≤ πPost x') : 0 ≤ chapmanKolmogorovPrior ν pTrans πPost x :=
  integral_nonneg fun x' ↦ mul_nonneg (hp x') (hπ x')

/-- Total probability mass $1$ of the Chapman–Kolmogorov predicted prior density when each
transition kernel $x \mapsto p(x \mid x')$ and the posterior $\pi_{n|n}$ integrate to $1$. -/
theorem integral_chapmanKolmogorovPrior_eq_one {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [SFinite ν] {pTrans : X → X → ℝ} {πPost : X → ℝ}
    (hint : Integrable (Function.uncurry fun x x' ↦ pTrans x x' * πPost x') (ν.prod ν))
    (hp_mass : ∀ x', ∫ x, pTrans x x' ∂ν = 1) (hπ_mass : ∫ x', πPost x' ∂ν = 1) :
    ∫ x, chapmanKolmogorovPrior ν pTrans πPost x ∂ν = 1 := by
  calc ∫ x, chapmanKolmogorovPrior ν pTrans πPost x ∂ν
      = ∫ x, (∫ x', pTrans x x' * πPost x' ∂ν) ∂ν := rfl
    _ = ∫ x', (∫ x, pTrans x x' * πPost x' ∂ν) ∂ν := integral_integral_swap hint
    _ = ∫ x', (∫ x, pTrans x x' ∂ν) * πPost x' ∂ν :=
        integral_congr_ae (Filter.Eventually.of_forall fun x' ↦
          integral_mul_const (πPost x') (fun x ↦ pTrans x x'))
    _ = ∫ x', πPost x' ∂ν := by simp_rw [hp_mass, one_mul]
    _ = 1 := hπ_mass

/-- Bayes' rule posterior filtering density
$\pi_{n+1|n+1}(x) = \ell_{n+1}(x)\pi_{n+1|n}(x) / \int \ell_{n+1}(x')\pi_{n+1|n}(x')\,d\nu(x')$. -/
noncomputable def bayesPosteriorDensity {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (likelihood πPrior : X → ℝ) (x : X) : ℝ :=
  likelihood x * πPrior x / ∫ x', likelihood x' * πPrior x' ∂ν
lemma bayesPosteriorDensity_def {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (likelihood πPrior : X → ℝ) :
    bayesPosteriorDensity ν likelihood πPrior =
      fun x ↦ likelihood x * πPrior x / ∫ x', likelihood x' * πPrior x' ∂ν := rfl
@[simp, grind =] lemma bayesPosteriorDensity_apply {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (likelihood πPrior : X → ℝ) (x : X) :
    bayesPosteriorDensity ν likelihood πPrior x =
      likelihood x * πPrior x / ∫ x', likelihood x' * πPrior x' ∂ν := rfl

/-- Nonnegativity of `bayesPosteriorDensity` for nonnegative likelihoods and priors. -/
theorem bayesPosteriorDensity_nonneg {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {likelihood πPrior : X → ℝ} (hℓ : ∀ x', 0 ≤ likelihood x') (hπ : ∀ x', 0 ≤ πPrior x')
    (x : X) : 0 ≤ bayesPosteriorDensity ν likelihood πPrior x :=
  div_nonneg (mul_nonneg (hℓ x) (hπ x)) (integral_nonneg fun x' ↦ mul_nonneg (hℓ x') (hπ x'))

/-- Unit normalization $\int \pi_{n+1|n+1}(x)\,d\nu(x) = 1$ whenever the marginal evidence
$\int \ell_{n+1}(x')\pi_{n+1|n}(x')\,d\nu(x')$ is strictly positive. -/
theorem integral_bayesPosteriorDensity_eq_one {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {likelihood πPrior : X → ℝ} (hZ : 0 < ∫ x', likelihood x' * πPrior x' ∂ν) :
    ∫ x, bayesPosteriorDensity ν likelihood πPrior x ∂ν = 1 := by
  simp only [bayesPosteriorDensity_apply]
  rw [integral_div, div_self hZ.ne']

/-- Invariance of `bayesPosteriorDensity` under rescaling the likelihood by any positive constant
$c > 0$. -/
theorem bayesPosteriorDensity_const_mul {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {likelihood πPrior : X → ℝ} {c : ℝ} (hc : 0 < c) (x : X) :
    bayesPosteriorDensity ν (fun x' ↦ c * likelihood x') πPrior x =
      bayesPosteriorDensity ν likelihood πPrior x := by
  simp only [bayesPosteriorDensity_apply, mul_assoc]
  rw [integral_const_mul, mul_div_mul_left _ _ hc.ne']

/-- Bayes' rule with a normalized Gaussian observation likelihood `c * gaussianObsLikelihood`
coincides identically with Bayes' rule driven by the unnormalized quadratic-form likelihood
`gaussianObsLikelihood`. -/
theorem bayesPosteriorDensity_mul_gaussianObsLikelihood {X ny : Type*} [MeasurableSpace X]
    [Fintype ny] (ν : Measure X) (Rinv : Matrix ny ny ℝ) (h : X → ny → ℝ) (y : ny → ℝ)
    (πPrior : X → ℝ) {c : ℝ} (hc : 0 < c) :
    bayesPosteriorDensity ν (fun x ↦ c * gaussianObsLikelihood Rinv h y x) πPrior =
      bayesPosteriorDensity ν (gaussianObsLikelihood Rinv h y) πPrior := by
  ext x
  exact bayesPosteriorDensity_const_mul ν hc x

end ChapmanKolmogorovAndBayesUpdate

/-! ### Section 3.2: EnSF Pseudo-Time Schedule, SDE Coefficients, and Moment ODEs -/

section EnsfScheduleAndCoefficients

/-- Linear EnSF mean-scaling schedule $\alpha_\tau = 1 - \tau$ on pseudo-time $\tau \in [0, 1]$. -/
def ensfAlpha (τ : ℝ) : ℝ := 1 - τ
lemma ensfAlpha_def : ensfAlpha = fun τ ↦ 1 - τ := rfl
@[simp, grind =] lemma ensfAlpha_apply (τ : ℝ) : ensfAlpha τ = 1 - τ := rfl

/-- Linear EnSF variance schedule $\beta_\tau^2 = \tau$ on pseudo-time $\tau \in [0, 1]$. -/
def ensfBetaSq (τ : ℝ) : ℝ := τ
lemma ensfBetaSq_def : ensfBetaSq = fun τ ↦ τ := rfl
@[simp, grind =] lemma ensfBetaSq_apply (τ : ℝ) : ensfBetaSq τ = τ := rfl

/-- At $\tau = 0$, $\alpha_0 = 1$. -/
theorem ensfAlpha_zero : ensfAlpha 0 = 1 := by simp

/-- At $\tau = 1$, $\alpha_1 = 0$. -/
theorem ensfAlpha_one : ensfAlpha 1 = 0 := by simp

/-- At $\tau = 0$, $\beta_0^2 = 0$. -/
@[simp] theorem ensfBetaSq_zero : ensfBetaSq 0 = 0 := by simp

/-- At $\tau = 1$, $\beta_1^2 = 1$. -/
@[simp] theorem ensfBetaSq_one : ensfBetaSq 1 = 1 := by simp

/-- Strict positivity $\alpha_\tau > 0$ for $\tau < 1$. -/
theorem ensfAlpha_pos {τ : ℝ} (hτ : τ < 1) : 0 < ensfAlpha τ := sub_pos.mpr hτ

/-- Strict positivity $\beta_\tau^2 > 0$ for $\tau > 0$. -/
theorem ensfBetaSq_pos {τ : ℝ} (hτ : 0 < τ) : 0 < ensfBetaSq τ := hτ

/-- Limit $\lim_{\tau \to 1} \alpha_\tau = 0$. -/
theorem tendsto_ensfAlpha_one : Tendsto ensfAlpha (𝓝 1) (𝓝 0) := by
  have h : Tendsto (fun τ : ℝ ↦ 1 - τ) (𝓝 1) (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub tendsto_id
  rwa [sub_self] at h

/-- Limit $\lim_{\tau \to 1} \beta_\tau^2 = 1$. -/
theorem tendsto_ensfBetaSq_one : Tendsto ensfBetaSq (𝓝 1) (𝓝 1) := tendsto_id

/-- Forward-diffusion drift functional $b(\tau) = \frac{d}{d\tau}\log \alpha_\tau$ associated with
a mean-scaling schedule $\alpha$. -/
noncomputable def sdeDriftFromAlpha (α : ℝ → ℝ) (τ : ℝ) : ℝ :=
  deriv (fun s ↦ Real.log (α s)) τ
lemma sdeDriftFromAlpha_def (α : ℝ → ℝ) :
    sdeDriftFromAlpha α = fun τ ↦ deriv (fun s ↦ Real.log (α s)) τ := rfl
@[simp, grind =] lemma sdeDriftFromAlpha_apply (α : ℝ → ℝ) (τ : ℝ) :
    sdeDriftFromAlpha α τ = deriv (fun s ↦ Real.log (α s)) τ := rfl

/-- Forward-diffusion squared volatility functional
$\sigma^2(\tau) = \frac{d\beta_\tau^2}{d\tau} - 2\,\frac{d\log\alpha_\tau}{d\tau}\,\beta_\tau^2$. -/
noncomputable def sdeDiffSqFromSchedule (α βSq : ℝ → ℝ) (τ : ℝ) : ℝ :=
  deriv βSq τ - 2 * sdeDriftFromAlpha α τ * βSq τ
lemma sdeDiffSqFromSchedule_def (α βSq : ℝ → ℝ) :
    sdeDiffSqFromSchedule α βSq =
      fun τ ↦ deriv βSq τ - 2 * sdeDriftFromAlpha α τ * βSq τ := rfl
@[simp, grind =] lemma sdeDiffSqFromSchedule_apply (α βSq : ℝ → ℝ) (τ : ℝ) :
    sdeDiffSqFromSchedule α βSq τ = deriv βSq τ - 2 * sdeDriftFromAlpha α τ * βSq τ := rfl

/-- Closed-form EnSF forward drift $b(\tau) = -(1 - \tau)^{-1}$. -/
noncomputable def ensfDrift (τ : ℝ) : ℝ := -(1 - τ)⁻¹
lemma ensfDrift_def : ensfDrift = fun τ ↦ -(1 - τ)⁻¹ := rfl
@[simp, grind =] lemma ensfDrift_apply (τ : ℝ) : ensfDrift τ = -(1 - τ)⁻¹ := rfl

/-- Closed-form EnSF squared diffusion coefficient $\sigma^2(\tau) = (1 + \tau) / (1 - \tau)$. -/
noncomputable def ensfDiffusionSq (τ : ℝ) : ℝ := (1 + τ) / (1 - τ)
lemma ensfDiffusionSq_def : ensfDiffusionSq = fun τ ↦ (1 + τ) / (1 - τ) := rfl
@[simp, grind =] lemma ensfDiffusionSq_apply (τ : ℝ) : ensfDiffusionSq τ = (1 + τ) / (1 - τ) := rfl

/-- Exact derivative $\frac{d}{d\tau}\log(1 - \tau) = -(1 - \tau)^{-1}$ on $\tau < 1$. -/
theorem hasDerivAt_log_ensfAlpha {τ : ℝ} (hτ : τ < 1) :
    HasDerivAt (fun s ↦ Real.log (ensfAlpha s)) (ensfDrift τ) τ := by
  have hα : HasDerivAt ensfAlpha (-1) τ := (hasDerivAt_id' τ).const_sub (1 : ℝ)
  have hlog := hα.log (ensfAlpha_pos hτ).ne'
  simpa [ensfDrift_apply, ensfAlpha_apply, neg_div, one_div] using hlog

/-- For $\tau < 1$, `sdeDriftFromAlpha ensfAlpha τ` equals the closed form `ensfDrift τ`. -/
theorem sdeDriftFromAlpha_ensfAlpha {τ : ℝ} (hτ : τ < 1) :
    sdeDriftFromAlpha ensfAlpha τ = ensfDrift τ :=
  (hasDerivAt_log_ensfAlpha hτ).deriv

/-- For $\tau < 1$, `sdeDiffSqFromSchedule ensfAlpha ensfBetaSq τ` equals the closed form
`ensfDiffusionSq τ = (1 + τ) / (1 - τ)`. -/
theorem sdeDiffSqFromSchedule_ensf {τ : ℝ} (hτ : τ < 1) :
    sdeDiffSqFromSchedule ensfAlpha ensfBetaSq τ = ensfDiffusionSq τ := by
  have hne : 1 - τ ≠ 0 := (sub_pos.mpr hτ).ne'
  have hβ : deriv ensfBetaSq τ = 1 := deriv_id τ
  rw [sdeDiffSqFromSchedule_apply, hβ, sdeDriftFromAlpha_ensfAlpha hτ, ensfDrift_apply,
    ensfBetaSq_apply, ensfDiffusionSq_apply]
  field_simp
  ring

/-- Strict positivity $\sigma^2(\tau) > 0$ on the half-open diffusion interval $[0, 1)$. -/
theorem ensfDiffusionSq_pos {τ : ℝ} (hτ : τ ∈ Set.Ico (0 : ℝ) 1) : 0 < ensfDiffusionSq τ := by
  rw [ensfDiffusionSq_apply]
  exact div_pos (by linarith [hτ.1]) (sub_pos.mpr hτ.2)

/-- Exact linear mean ODE $\frac{d}{d\tau}(\alpha_\tau z_0) = b(\tau)(\alpha_\tau z_0)$ for
$\tau < 1$. -/
theorem hasDerivAt_ensfAlpha_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z₀ : E) {τ : ℝ} (hτ : τ < 1) :
    HasDerivAt (fun s ↦ ensfAlpha s • z₀) (ensfDrift τ • (ensfAlpha τ • z₀)) τ := by
  have hne : 1 - τ ≠ 0 := (sub_pos.mpr hτ).ne'
  have hα : HasDerivAt ensfAlpha (-1) τ := (hasDerivAt_id' τ).const_sub (1 : ℝ)
  have hsmul : HasDerivAt (fun s ↦ ensfAlpha s • z₀) ((-1 : ℝ) • z₀) τ := hα.smul_const z₀
  have hcoeff : ensfDrift τ • (ensfAlpha τ • z₀) = (-1 : ℝ) • z₀ := by
    rw [smul_smul, ensfDrift_apply, ensfAlpha_apply, neg_mul, inv_mul_cancel₀ hne]
  rwa [hcoeff]

/-- Exact linear variance ODE $\frac{d}{d\tau}\beta_\tau^2 = 2 b(\tau)\beta_\tau^2 + \sigma^2(\tau)$
for $\tau < 1$. -/
theorem hasDerivAt_ensfBetaSq_ode {τ : ℝ} (hτ : τ < 1) :
    HasDerivAt ensfBetaSq (2 * ensfDrift τ * ensfBetaSq τ + ensfDiffusionSq τ) τ := by
  have hne : 1 - τ ≠ 0 := (sub_pos.mpr hτ).ne'
  have hrhs : 2 * ensfDrift τ * ensfBetaSq τ + ensfDiffusionSq τ = 1 := by
    rw [ensfDrift_apply, ensfBetaSq_apply, ensfDiffusionSq_apply]
    field_simp
    ring
  rw [hrhs, ensfBetaSq_def]
  exact hasDerivAt_id τ

end EnsfScheduleAndCoefficients

/-! ### Isotropic Gaussian Transition Density and Unconditional Score Integral Theorem -/

section TransitionDensityAndScoreIntegral

/-- Isotropic Gaussian forward transition density
$Q_\tau(z \mid z_0) = \mathcal{N}(z; \alpha_\tau z_0, \beta_\tau^2 I_d)$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def ensfTransitionDensity (d : ℕ) (τ : ℝ)
    (z₀ z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi * ensfBetaSq τ) ^ (-(d : ℝ) / 2) *
    Real.exp (-‖z - ensfAlpha τ • z₀‖ ^ 2 / (2 * ensfBetaSq τ))
lemma ensfTransitionDensity_def (d : ℕ) (τ : ℝ) (z₀ : EuclideanSpace ℝ (Fin d)) :
    ensfTransitionDensity d τ z₀ = fun z ↦
      (2 * Real.pi * ensfBetaSq τ) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖z - ensfAlpha τ • z₀‖ ^ 2 / (2 * ensfBetaSq τ)) := rfl
@[simp, grind =] lemma ensfTransitionDensity_apply (d : ℕ) (τ : ℝ)
    (z₀ z : EuclideanSpace ℝ (Fin d)) :
    ensfTransitionDensity d τ z₀ z =
      (2 * Real.pi * ensfBetaSq τ) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖z - ensfAlpha τ • z₀‖ ^ 2 / (2 * ensfBetaSq τ)) := rfl

/-- Strict positivity $Q_\tau(z \mid z_0) > 0$ for all $\tau > 0$ and $z_0, z \in \mathbb{R}^d$. -/
theorem ensfTransitionDensity_pos (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (z₀ z : EuclideanSpace ℝ (Fin d)) : 0 < ensfTransitionDensity d τ z₀ z := by
  rw [ensfTransitionDensity_apply]
  have hbase : 0 < 2 * Real.pi * ensfBetaSq τ :=
    mul_pos (mul_pos two_pos Real.pi_pos) (ensfBetaSq_pos hτ)
  exact mul_pos (Real.rpow_pos_of_pos hbase _) (Real.exp_pos _)

/-- Uniform upper bound $Q_\tau(z \mid z_0) \le (2\pi\beta_\tau^2)^{-d/2}$ for $\tau > 0$. -/
theorem ensfTransitionDensity_le (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (z₀ z : EuclideanSpace ℝ (Fin d)) :
    ensfTransitionDensity d τ z₀ z ≤ (2 * Real.pi * ensfBetaSq τ) ^ (-(d : ℝ) / 2) := by
  rw [ensfTransitionDensity_apply]
  have hbase : 0 ≤ (2 * Real.pi * ensfBetaSq τ) ^ (-(d : ℝ) / 2) :=
    Real.rpow_nonneg (mul_pos (mul_pos two_pos Real.pi_pos) (ensfBetaSq_pos hτ)).le _
  have hexp : Real.exp (-‖z - ensfAlpha τ • z₀‖ ^ 2 / (2 * ensfBetaSq τ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (mul_pos two_pos (ensfBetaSq_pos hτ)).le
  exact mul_le_of_le_one_right hbase hexp

/-- At $\tau = 1$, $Q_1(z \mid z_0)$ equals the standard $d$-dimensional Gaussian density
$(2\pi)^{-d/2}\exp(-\|z\|^2/2)$ independent of $z_0$. -/
theorem ensfTransitionDensity_one (d : ℕ) (z₀ z : EuclideanSpace ℝ (Fin d)) :
    ensfTransitionDensity d 1 z₀ z =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2) := by
  simp [ensfTransitionDensity_apply]

/-- Coordinatewise factorization of `ensfTransitionDensity` into $d$ independent one-dimensional
Gaussian densities `gaussianPDFReal` for $\tau > 0$. -/
theorem ensfTransitionDensity_eq_prod_gaussianPDFReal (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (z₀ z : EuclideanSpace ℝ (Fin d)) :
    ensfTransitionDensity d τ z₀ z =
      ∏ i : Fin d, gaussianPDFReal (ensfAlpha τ * z₀.ofLp i) (Real.toNNReal τ) (z.ofLp i) := by
  have hc : 0 < 2 * Real.pi * τ := mul_pos (mul_pos two_pos Real.pi_pos) hτ
  have hpref : ((√(2 * Real.pi * τ))⁻¹) ^ d = (2 * Real.pi * τ) ^ (-(d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hc.le, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    congr 1
    ring
  have hnorm : ‖z - ensfAlpha τ • z₀‖ ^ 2 =
      ∑ i : Fin d, (z.ofLp i - ensfAlpha τ * z₀.ofLp i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hpdf : ∀ i : Fin d,
      gaussianPDFReal (ensfAlpha τ * z₀.ofLp i) (Real.toNNReal τ) (z.ofLp i) =
        (√(2 * Real.pi * τ))⁻¹ * Real.exp (-(z.ofLp i - ensfAlpha τ * z₀.ofLp i) ^ 2 / (2 * τ)) :=
    fun i ↦ by rw [gaussianPDFReal_def, Real.coe_toNNReal τ hτ.le]
  simp_rw [hpdf]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, hpref, ensfTransitionDensity_apply, ensfBetaSq_apply, hnorm]
  congr 2
  rw [← Finset.sum_neg_distrib, Finset.sum_div]

/-- Lebesgue integrability of $z \mapsto Q_\tau(z \mid z_0)$ on `EuclideanSpace ℝ (Fin d)` for
$\tau > 0$. -/
theorem integrable_ensfTransitionDensity (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (z₀ : EuclideanSpace ℝ (Fin d)) : Integrable (ensfTransitionDensity d τ z₀) := by
  let f : Fin d → ℝ → ℝ := fun i u ↦ gaussianPDFReal (ensfAlpha τ * z₀.ofLp i) (Real.toNNReal τ) u
  have hprod : Integrable (fun x : Fin d → ℝ ↦ ∏ i : Fin d, f i (x i)) volume := by
    rw [volume_pi]
    exact Integrable.fintype_prod fun i ↦ integrable_gaussianPDFReal _ _
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have heq : ensfTransitionDensity d τ z₀ = (fun x : Fin d → ℝ ↦ ∏ i : Fin d, f i (x i)) ∘ e := by
    ext z
    exact ensfTransitionDensity_eq_prod_gaussianPDFReal d hτ z₀ z
  rw [heq]
  exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod

/-- Exact unit total mass $\int_{\mathbb{R}^d} Q_\tau(z \mid z_0)\,dz = 1$ for every $\tau > 0$ and
$z_0 \in \mathbb{R}^d$. -/
theorem integral_ensfTransitionDensity_eq_one (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d), ensfTransitionDensity d τ z₀ z = 1 := by
  have hv : Real.toNNReal τ ≠ 0 := (Real.toNNReal_pos.mpr hτ).ne'
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin d)
  rw [← hmp.integral_comp']
  have hcongr : (fun x : Fin d → ℝ ↦
        ensfTransitionDensity d τ z₀ (MeasurableEquiv.toLp 2 (Fin d → ℝ) x)) =
      fun x : Fin d → ℝ ↦
        ∏ i : Fin d, gaussianPDFReal (ensfAlpha τ * z₀.ofLp i) (Real.toNNReal τ) (x i) := by
    ext x
    exact ensfTransitionDensity_eq_prod_gaussianPDFReal d hτ z₀ (WithLp.toLp 2 x)
  rw [hcongr, integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_eq_one fun i _ ↦ integral_gaussianPDFReal_eq_one _ hv

/-- Exact Fréchet derivative of $z \mapsto Q_\tau(z \mid z_0)$ for $\tau > 0$. -/
theorem hasFDerivAt_ensfTransitionDensity (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (z₀ z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (ensfTransitionDensity d τ z₀)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((-(ensfTransitionDensity d τ z₀ z / ensfBetaSq τ)) • (z - ensfAlpha τ • z₀))) z := by
  have hb : ensfBetaSq τ ≠ 0 := (ensfBetaSq_pos hτ).ne'
  have hnorm : HasFDerivAt (fun z' : EuclideanSpace ℝ (Fin d) ↦ ‖z' - ensfAlpha τ • z₀‖ ^ 2)
      (2 • innerSL ℝ (z - ensfAlpha τ • z₀)) z :=
    ((hasFDerivAt_id z).sub_const (ensfAlpha τ • z₀)).norm_sq
  have hquad : HasFDerivAt
      (fun z' : EuclideanSpace ℝ (Fin d) ↦ -‖z' - ensfAlpha τ • z₀‖ ^ 2 / (2 * ensfBetaSq τ))
      ((-(2 * ensfBetaSq τ)⁻¹) • (2 • innerSL ℝ (z - ensfAlpha τ • z₀))) z :=
    (hnorm.const_mul (-(2 * ensfBetaSq τ)⁻¹)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z' ↦ by dsimp; ring)
  have hexp := (hquad.exp).const_mul ((2 * Real.pi * ensfBetaSq τ) ^ (-(d : ℝ) / 2))
  have hscalar : -(2 * ensfBetaSq τ)⁻¹ * (2 : ℝ) = -(ensfBetaSq τ)⁻¹ := by field_simp [hb]
  refine hexp.congr_fderiv ?_
  ext h
  simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    inner_smul_left, RCLike.conj_to_real, ensfTransitionDensity_apply, smul_eq_mul, div_eq_mul_inv]
  linear_combination
    (2 * Real.pi * ensfBetaSq τ) ^ (-(d : ℝ) / 2) *
      Real.exp (-(‖z - ensfAlpha τ • z₀‖ ^ 2 * (2 * ensfBetaSq τ)⁻¹)) *
        ⟪z - ensfAlpha τ • z₀, h⟫ * hscalar

/-- Exact Euclidean gradient
$\nabla_z Q_\tau(z \mid z_0) = -(Q_\tau(z \mid z_0) / \beta_\tau^2)(z - \alpha_\tau z_0)$ for
$\tau > 0$. -/
theorem hasGradientAt_ensfTransitionDensity (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (z₀ z : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (ensfTransitionDensity d τ z₀)
      ((-(ensfTransitionDensity d τ z₀ z / ensfBetaSq τ)) • (z - ensfAlpha τ • z₀)) z :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_ensfTransitionDensity d hτ z₀ z)

/-- Diffused marginal density $Q_\tau(z) = \int_{\mathbb{R}^d} Q_\tau(z \mid z_0)\,Q_0(z_0)\,dz_0$
at pseudo-time $\tau$. -/
noncomputable def ensfMarginalDensity (d : ℕ) (τ : ℝ)
    (Q₀ : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z₀, ensfTransitionDensity d τ z₀ z * Q₀ z₀
lemma ensfMarginalDensity_def (d : ℕ) (τ : ℝ) (Q₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ensfMarginalDensity d τ Q₀ = fun z ↦ ∫ z₀, ensfTransitionDensity d τ z₀ z * Q₀ z₀ := rfl
@[simp, grind =] lemma ensfMarginalDensity_apply (d : ℕ) (τ : ℝ)
    (Q₀ : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ensfMarginalDensity d τ Q₀ z = ∫ z₀, ensfTransitionDensity d τ z₀ z * Q₀ z₀ := rfl

/-- Logarithmic score function $\mathcal{S}(z, \tau) = \nabla_z \log Q_\tau(z)$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def ensfScore (d : ℕ) (τ : ℝ) (Q₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient (fun z' ↦ Real.log (ensfMarginalDensity d τ Q₀ z')) z
lemma ensfScore_def (d : ℕ) (τ : ℝ) (Q₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ensfScore d τ Q₀ =
      fun z ↦ gradient (fun z' ↦ Real.log (ensfMarginalDensity d τ Q₀ z')) z := rfl
@[simp, grind =] lemma ensfScore_apply (d : ℕ) (τ : ℝ) (Q₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ensfScore d τ Q₀ z = gradient (fun z' ↦ Real.log (ensfMarginalDensity d τ Q₀ z')) z := rfl

/-- EnSF conditional importance weight $w_\tau(z, z_0) = Q_\tau(z \mid z_0) / Q_\tau(z)$. -/
noncomputable def ensfWeight (d : ℕ) (τ : ℝ) (Q₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z z₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ensfTransitionDensity d τ z₀ z / ensfMarginalDensity d τ Q₀ z
lemma ensfWeight_def (d : ℕ) (τ : ℝ) (Q₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ensfWeight d τ Q₀ =
      fun z z₀ ↦ ensfTransitionDensity d τ z₀ z / ensfMarginalDensity d τ Q₀ z := rfl
@[simp, grind =] lemma ensfWeight_apply (d : ℕ) (τ : ℝ) (Q₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z z₀ : EuclideanSpace ℝ (Fin d)) :
    ensfWeight d τ Q₀ z z₀ =
      ensfTransitionDensity d τ z₀ z / ensfMarginalDensity d τ Q₀ z := rfl

/-- Reverse-time diffusion drift $b(\tau) z - \sigma^2(\tau)\,\mathcal{S}(z, \tau)$. -/
noncomputable def ensfReverseDrift {E : Type*} [AddCommGroup E] [Module ℝ E]
    (score : E → ℝ → E) (τ : ℝ) (z : E) : E :=
  ensfDrift τ • z - ensfDiffusionSq τ • score z τ
lemma ensfReverseDrift_def {E : Type*} [AddCommGroup E] [Module ℝ E] (score : E → ℝ → E)
    (τ : ℝ) : ensfReverseDrift score τ = fun z ↦ ensfDrift τ • z - ensfDiffusionSq τ • score z τ :=
  rfl
@[simp, grind =] lemma ensfReverseDrift_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (score : E → ℝ → E) (τ : ℝ) (z : E) :
    ensfReverseDrift score τ z = ensfDrift τ • z - ensfDiffusionSq τ • score z τ := rfl

private lemma integrable_transition_mul_target (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {Q₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hQ₀_nonneg : ∀ z₀, 0 ≤ Q₀ z₀)
    (hQ₀_int : Integrable Q₀) (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z₀ ↦ ensfTransitionDensity d τ z₀ z * Q₀ z₀) := by
  have hcont : Continuous (fun z₀ ↦ ensfTransitionDensity d τ z₀ z) := by
    simp only [ensfTransitionDensity_apply]
    fun_prop
  refine (hQ₀_int.const_mul ((2 * Real.pi * ensfBetaSq τ) ^ (-(d : ℝ) / 2))).mono'
    (hcont.aestronglyMeasurable.mul hQ₀_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z₀ ↦ ?_)
  have hpos := (ensfTransitionDensity_pos d hτ z₀ z).le
  rw [Real.norm_of_nonneg (mul_nonneg hpos (hQ₀_nonneg z₀))]
  exact mul_le_mul_of_nonneg_right (ensfTransitionDensity_le d hτ z₀ z) (hQ₀_nonneg z₀)

/-- Strict positivity $Q_\tau(z) > 0$ at every $z \in \mathbb{R}^d$ for any $\tau > 0$ and any
nonnegative integrable probability density $Q_0$. -/
theorem ensfMarginalDensity_pos (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {Q₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hQ₀_nonneg : ∀ z₀, 0 ≤ Q₀ z₀)
    (hQ₀_int : Integrable Q₀) (hQ₀_mass : ∫ z₀, Q₀ z₀ = 1)
    (z : EuclideanSpace ℝ (Fin d)) : 0 < ensfMarginalDensity d τ Q₀ z := by
  have hint := integrable_transition_mul_target d hτ hQ₀_nonneg hQ₀_int z
  have hnonneg : 0 ≤ᶠ[ae volume] fun z₀ ↦ ensfTransitionDensity d τ z₀ z * Q₀ z₀ :=
    Filter.Eventually.of_forall fun z₀ ↦
      mul_nonneg (ensfTransitionDensity_pos d hτ z₀ z).le (hQ₀_nonneg z₀)
  have hge : 0 ≤ ensfMarginalDensity d τ Q₀ z := integral_nonneg_of_ae hnonneg
  refine lt_of_le_of_ne hge fun hzero ↦ ?_
  have hae : (fun z₀ ↦ ensfTransitionDensity d τ z₀ z * Q₀ z₀) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hzero.symm
  have hQ₀_ae : Q₀ =ᵐ[volume] 0 := by
    filter_upwards [hae] with z₀ hz₀
    exact (mul_eq_zero.mp hz₀).resolve_left (ensfTransitionDensity_pos d hτ z₀ z).ne'
  exact one_ne_zero (hQ₀_mass.symm.trans (integral_eq_zero_of_ae hQ₀_ae))

/-- Total probability mass $\int_{\mathbb{R}^d} Q_\tau(z)\,dz = 1$ for any $\tau > 0$ and any
nonnegative integrable probability density $Q_0$. -/
theorem integral_ensfMarginalDensity_eq_one (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {Q₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hQ₀_nonneg : ∀ z₀, 0 ≤ Q₀ z₀)
    (hQ₀_int : Integrable Q₀) (hQ₀_mass : ∫ z₀, Q₀ z₀ = 1) :
    ∫ z, ensfMarginalDensity d τ Q₀ z = 1 := by
  have hcont : Continuous
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ensfTransitionDensity d τ p.2 p.1) := by
    simp only [ensfTransitionDensity_apply]
    fun_prop
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun z z₀ ↦ ensfTransitionDensity d τ z₀ z * Q₀ z₀)
      (volume.prod volume) :=
    hcont.aestronglyMeasurable.mul hQ₀_int.aestronglyMeasurable.comp_snd
  have hprod_int : Integrable
      (Function.uncurry fun z z₀ ↦ ensfTransitionDensity d τ z₀ z * Q₀ z₀)
      (volume.prod volume) := by
    rw [integrable_prod_iff' hmeas]
    refine ⟨Filter.Eventually.of_forall fun z₀ ↦
      (integrable_ensfTransitionDensity d hτ z₀).mul_const (Q₀ z₀), ?_⟩
    have hnorm_eq : (fun z₀ ↦ ∫ z, ‖ensfTransitionDensity d τ z₀ z * Q₀ z₀‖) = Q₀ := by
      ext z₀
      have hnn : ∀ z, ‖ensfTransitionDensity d τ z₀ z * Q₀ z₀‖ =
          ensfTransitionDensity d τ z₀ z * Q₀ z₀ := fun z ↦
        Real.norm_of_nonneg (mul_nonneg (ensfTransitionDensity_pos d hτ z₀ z).le (hQ₀_nonneg z₀))
      simp_rw [hnn, integral_mul_const, integral_ensfTransitionDensity_eq_one d hτ z₀, one_mul]
    dsimp only [Function.uncurry]
    rwa [hnorm_eq]
  exact integral_chapmanKolmogorovPrior_eq_one hprod_int
    (integral_ensfTransitionDensity_eq_one d hτ) hQ₀_mass

/-- Exact normalization $\int_{\mathbb{R}^d} w_\tau(z, z_0)\,Q_0(z_0)\,dz_0 = 1$ for every
$z \in \mathbb{R}^d$, $\tau > 0$, and probability density $Q_0$. -/
theorem integral_ensfWeight_mul_eq_one (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {Q₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hQ₀_nonneg : ∀ z₀, 0 ≤ Q₀ z₀)
    (hQ₀_int : Integrable Q₀) (hQ₀_mass : ∫ z₀, Q₀ z₀ = 1)
    (z : EuclideanSpace ℝ (Fin d)) :
    ∫ z₀, ensfWeight d τ Q₀ z z₀ * Q₀ z₀ = 1 := by
  have hpos := ensfMarginalDensity_pos d hτ hQ₀_nonneg hQ₀_int hQ₀_mass z
  have hcongr : (fun z₀ ↦ ensfWeight d τ Q₀ z z₀ * Q₀ z₀) =
      fun z₀ ↦ (ensfTransitionDensity d τ z₀ z * Q₀ z₀) / ensfMarginalDensity d τ Q₀ z := by
    ext z₀
    rw [ensfWeight_apply, div_mul_eq_mul_div]
  rw [hcongr, integral_div, ← ensfMarginalDensity_apply, div_self hpos.ne']

private lemma mul_exp_neg_half_sq_le_one (r : ℝ) : r * Real.exp (-(r ^ 2 / 2)) ≤ 1 := by
  have hr : r ≤ 1 + r ^ 2 / 2 := by nlinarith [sq_nonneg (r - 1)]
  have hexp : r ≤ Real.exp (r ^ 2 / 2) :=
    hr.trans (by linarith [Real.add_one_le_exp (r ^ 2 / 2)])
  calc r * Real.exp (-(r ^ 2 / 2))
      ≤ Real.exp (r ^ 2 / 2) * Real.exp (-(r ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma norm_grad_transition_mul_le (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {Q₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hQ₀_nonneg : ∀ z₀, 0 ≤ Q₀ z₀)
    (z' z₀ : EuclideanSpace ℝ (Fin d)) :
    ‖(-(ensfTransitionDensity d τ z₀ z' * Q₀ z₀ / ensfBetaSq τ)) •
        (z' - ensfAlpha τ • z₀)‖ ≤
      ((2 * Real.pi * ensfBetaSq τ) ^ (-(d : ℝ) / 2) / Real.sqrt (ensfBetaSq τ)) * Q₀ z₀ := by
  have hb : 0 < ensfBetaSq τ := ensfBetaSq_pos hτ
  have hsqrt : 0 < Real.sqrt (ensfBetaSq τ) := Real.sqrt_pos.mpr hb
  have hc : 0 ≤ (2 * Real.pi * ensfBetaSq τ) ^ (-(d : ℝ) / 2) :=
    Real.rpow_nonneg (mul_pos (mul_pos two_pos Real.pi_pos) hb).le _
  let r : ℝ := ‖z' - ensfAlpha τ • z₀‖ / Real.sqrt (ensfBetaSq τ)
  have hr_sq : -(r ^ 2 / 2) = -‖z' - ensfAlpha τ • z₀‖ ^ 2 / (2 * ensfBetaSq τ) := by
    dsimp only [r]
    rw [div_pow, Real.sq_sqrt hb.le]
    ring
  have hdiv (c e q u : ℝ) : c * e * q / ensfBetaSq τ * u =
      c / Real.sqrt (ensfBetaSq τ) * q * (u / Real.sqrt (ensfBetaSq τ) * e) := by
    have hne := hsqrt.ne'
    field_simp [hne, hb.ne']
    rw [Real.sq_sqrt hb.le]
    ring
  have hnorm_eq :
      ‖(-(ensfTransitionDensity d τ z₀ z' * Q₀ z₀ / ensfBetaSq τ)) •
          (z' - ensfAlpha τ • z₀)‖ =
        ((2 * Real.pi * ensfBetaSq τ) ^ (-(d : ℝ) / 2) / Real.sqrt (ensfBetaSq τ)) * Q₀ z₀ *
          (r * Real.exp (-(r ^ 2 / 2))) := by
    have hpos := (ensfTransitionDensity_pos d hτ z₀ z').le
    rw [norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (div_nonneg (mul_nonneg hpos (hQ₀_nonneg z₀)) hb.le),
      ensfTransitionDensity_apply, ← hr_sq]
    exact hdiv _ _ _ _
  rw [hnorm_eq]
  exact mul_le_of_le_one_right (mul_nonneg (div_nonneg hc hsqrt.le) (hQ₀_nonneg z₀))
    (mul_exp_neg_half_sq_le_one r)

/-- Differentiation under the integral sign for the diffused marginal density $Q_\tau(z)$ under
arbitrary nonnegative integrable $Q_0$ and $\tau > 0$. -/
theorem hasGradientAt_ensfMarginalDensity (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {Q₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hQ₀_nonneg : ∀ z₀, 0 ≤ Q₀ z₀)
    (hQ₀_int : Integrable Q₀) (z : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (ensfMarginalDensity d τ Q₀)
      (∫ z₀, (-(ensfTransitionDensity d τ z₀ z * Q₀ z₀ / ensfBetaSq τ)) •
        (z - ensfAlpha τ • z₀)) z := by
  let E := EuclideanSpace ℝ (Fin d)
  let g : E → E → E := fun z' z₀ ↦
    (-(ensfTransitionDensity d τ z₀ z' * Q₀ z₀ / ensfBetaSq τ)) • (z' - ensfAlpha τ • z₀)
  let F' : E → E → E →L[ℝ] ℝ := fun z' z₀ ↦ InnerProductSpace.toDual ℝ E (g z' z₀)
  let bound : E → ℝ := fun z₀ ↦
    ((2 * Real.pi * ensfBetaSq τ) ^ (-(d : ℝ) / 2) / Real.sqrt (ensfBetaSq τ)) * Q₀ z₀
  have hbound_int : Integrable bound := hQ₀_int.const_mul _
  have hF_meas : ∀ᶠ z' in 𝓝 z,
      AEStronglyMeasurable (fun z₀ ↦ ensfTransitionDensity d τ z₀ z' * Q₀ z₀) volume :=
    Filter.Eventually.of_forall fun z' ↦
      (integrable_transition_mul_target d hτ hQ₀_nonneg hQ₀_int z').aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable (g z) volume := by
    have hcont1 : Continuous (fun z₀ : E ↦ ensfTransitionDensity d τ z₀ z) := by
      simp only [ensfTransitionDensity_apply]
      fun_prop
    have hcont2 : Continuous (fun z₀ : E ↦ z - ensfAlpha τ • z₀) := by fun_prop
    have hscal : AEStronglyMeasurable
        (fun z₀ : E ↦ -(ensfTransitionDensity d τ z₀ z * Q₀ z₀ / ensfBetaSq τ)) volume := by
      simp_rw [div_eq_mul_inv]
      exact ((hcont1.aestronglyMeasurable.mul hQ₀_int.aestronglyMeasurable).mul_const
        (ensfBetaSq τ)⁻¹).neg
    exact hscal.smul hcont2.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z) volume :=
    (InnerProductSpace.toDual ℝ E).continuous.comp_aestronglyMeasurable hg_meas
  have h_bound : ∀ᵐ z₀ ∂volume, ∀ z' ∈ (Set.univ : Set E), ‖F' z' z₀‖ ≤ bound z₀ :=
    Filter.Eventually.of_forall fun z₀ z' _ ↦ by
      rw [LinearIsometryEquiv.norm_map]
      exact norm_grad_transition_mul_le d hτ hQ₀_nonneg z' z₀
  have h_diff : ∀ᵐ z₀ ∂volume, ∀ z' ∈ (Set.univ : Set E),
      HasFDerivAt (fun w ↦ ensfTransitionDensity d τ z₀ w * Q₀ z₀) (F' z' z₀) z' :=
    Filter.Eventually.of_forall fun z₀ z' _ ↦ by
      have hd0 := (hasFDerivAt_ensfTransitionDensity d hτ z₀ z').mul_const (Q₀ z₀)
      refine hd0.congr_fderiv ?_
      ext v
      dsimp only [E, F', g]
      simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
        inner_smul_left, RCLike.conj_to_real, smul_eq_mul, div_eq_mul_inv]
      ring
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem hF_meas
    (integrable_transition_mul_target d hτ hQ₀_nonneg hQ₀_int z) hF'_meas h_bound hbound_int h_diff
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomm : ∫ z₀, F' z z₀ = InnerProductSpace.toDual ℝ E (∫ z₀, g z z₀) :=
    (InnerProductSpace.toDual ℝ E).toLinearIsometry.integral_comp_comm (g z)
  rwa [hcomm] at hfderiv

/-- **Unconditional EnSF Score Integral Representation**: for any $\tau > 0$ and any probability
density $Q_0$ on `EuclideanSpace ℝ (Fin d)` (with zero moment assumptions on $Q_0$),
$\mathcal{S}(z, \tau) = \int_{\mathbb{R}^d} (w_\tau(z, z_0) Q_0(z_0)) \cdot
(-(z - \alpha_\tau z_0) / \beta_\tau^2)\,dz_0$. -/
theorem ensfScore_eq_integral (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {Q₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hQ₀_nonneg : ∀ z₀, 0 ≤ Q₀ z₀)
    (hQ₀_int : Integrable Q₀) (hQ₀_mass : ∫ z₀, Q₀ z₀ = 1)
    (z : EuclideanSpace ℝ (Fin d)) :
    ensfScore d τ Q₀ z =
      ∫ z₀, (ensfWeight d τ Q₀ z z₀ * Q₀ z₀) •
        (-(ensfBetaSq τ)⁻¹ • (z - ensfAlpha τ • z₀)) := by
  have hpos := ensfMarginalDensity_pos d hτ hQ₀_nonneg hQ₀_int hQ₀_mass z
  have hgradM := hasGradientAt_ensfMarginalDensity d hτ hQ₀_nonneg hQ₀_int z
  have hlog : HasFDerivAt (fun z' ↦ Real.log (ensfMarginalDensity d τ Q₀ z'))
      ((ensfMarginalDensity d τ Q₀ z)⁻¹ •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (∫ z₀, (-(ensfTransitionDensity d τ z₀ z * Q₀ z₀ / ensfBetaSq τ)) •
            (z - ensfAlpha τ • z₀))) z := by
    simpa [div_eq_inv_mul] using (hasGradientAt_iff_hasFDerivAt.mp hgradM).log hpos.ne'
  have hgradLog : HasGradientAt (fun z' ↦ Real.log (ensfMarginalDensity d τ Q₀ z'))
      ((ensfMarginalDensity d τ Q₀ z)⁻¹ •
        ∫ z₀, (-(ensfTransitionDensity d τ z₀ z * Q₀ z₀ / ensfBetaSq τ)) •
          (z - ensfAlpha τ • z₀)) z := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact hlog
  rw [ensfScore_apply, hgradLog.gradient, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z₀ ↦ ?_)
  dsimp only
  rw [smul_smul, smul_smul, ensfWeight_apply]
  congr 1
  ring

/-- At terminal pseudo-time $\tau = 1$, the diffused marginal density $Q_1(z)$ equals the standard
Gaussian density $(2\pi)^{-d/2}\exp(-\|z\|^2/2)$ for every probability density $Q_0$. -/
theorem ensfMarginalDensity_one (d : ℕ) {Q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hQ₀_mass : ∫ z₀, Q₀ z₀ = 1) (z : EuclideanSpace ℝ (Fin d)) :
    ensfMarginalDensity d 1 Q₀ z =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2) := by
  simp_rw [ensfMarginalDensity_apply, ensfTransitionDensity_one, integral_const_mul, hQ₀_mass,
    mul_one]

/-- At terminal pseudo-time $\tau = 1$, the exact EnSF score $\mathcal{S}(z, 1)$ equals the
standard Gaussian score $-z$ for every probability density $Q_0$. -/
theorem ensfScore_one (d : ℕ) {Q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hQ₀_nonneg : ∀ z₀, 0 ≤ Q₀ z₀) (hQ₀_int : Integrable Q₀)
    (hQ₀_mass : ∫ z₀, Q₀ z₀ = 1) (z : EuclideanSpace ℝ (Fin d)) :
    ensfScore d 1 Q₀ z = -z := by
  rw [ensfScore_eq_integral d zero_lt_one hQ₀_nonneg hQ₀_int hQ₀_mass z]
  have hw : ∀ z₀, ensfWeight d 1 Q₀ z z₀ = 1 := fun z₀ ↦ by
    rw [ensfWeight_apply, ensfTransitionDensity_one, ensfMarginalDensity_one d hQ₀_mass z]
    exact div_self (by simpa [ensfTransitionDensity_one] using
      (ensfTransitionDensity_pos d zero_lt_one z₀ z).ne')
  have hsimp : (fun z₀ ↦ (ensfWeight d 1 Q₀ z z₀ * Q₀ z₀) •
      (-(ensfBetaSq 1)⁻¹ • (z - ensfAlpha 1 • z₀))) = fun z₀ ↦ Q₀ z₀ • (-z) := by
    ext z₀
    rw [hw z₀]
    simp
  rw [hsimp, integral_smul_const, hQ₀_mass, one_smul]

end TransitionDensityAndScoreIntegral

/-! ### Monte Carlo Score Estimator, Sequential Prediction, Damped Bayes Score, and Mean -/

section MonteCarloScoreAndFilteringUpdate

/-- Normalized Monte Carlo importance weight
$\overline{w}_\tau(z, z^{(j)}) = Q_\tau(z \mid z^{(j)}) / \sum_{\ell=1}^J Q_\tau(z \mid z^{(\ell)})$
reusing `ProbabilityTheory.normalizeWeights`. -/
noncomputable def ensfMcWeight (d : ℕ) {J : ℕ} (τ : ℝ)
    (zBatch : Fin J → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) (j : Fin J) : ℝ :=
  normalizeWeights (fun ℓ ↦ ensfTransitionDensity d τ (zBatch ℓ) z) j
lemma ensfMcWeight_def (d : ℕ) {J : ℕ} (τ : ℝ) (zBatch : Fin J → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    ensfMcWeight d τ zBatch z =
      normalizeWeights (fun ℓ ↦ ensfTransitionDensity d τ (zBatch ℓ) z) := rfl
@[simp, grind =] lemma ensfMcWeight_apply (d : ℕ) {J : ℕ} (τ : ℝ)
    (zBatch : Fin J → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) (j : Fin J) :
    ensfMcWeight d τ zBatch z j =
      ensfTransitionDensity d τ (zBatch j) z /
        ∑ ℓ : Fin J, ensfTransitionDensity d τ (zBatch ℓ) z := rfl

/-- Monte Carlo score estimator
$\overline{\mathcal{S}}(z, \tau) = \sum_{j=1}^J \overline{w}_\tau(z, z^{(j)}) \cdot
(-(z - \alpha_\tau z^{(j)}) / \beta_\tau^2)$. -/
noncomputable def ensfMcScore (d : ℕ) {J : ℕ} (τ : ℝ)
    (zBatch : Fin J → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin J, ensfMcWeight d τ zBatch z j • (-(ensfBetaSq τ)⁻¹ • (z - ensfAlpha τ • zBatch j))
lemma ensfMcScore_def (d : ℕ) {J : ℕ} (τ : ℝ) (zBatch : Fin J → EuclideanSpace ℝ (Fin d)) :
    ensfMcScore d τ zBatch = fun z ↦ ∑ j : Fin J,
      ensfMcWeight d τ zBatch z j • (-(ensfBetaSq τ)⁻¹ • (z - ensfAlpha τ • zBatch j)) := rfl
@[simp, grind =] lemma ensfMcScore_apply (d : ℕ) {J : ℕ} (τ : ℝ)
    (zBatch : Fin J → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    ensfMcScore d τ zBatch z = ∑ j : Fin J,
      ensfMcWeight d τ zBatch z j • (-(ensfBetaSq τ)⁻¹ • (z - ensfAlpha τ • zBatch j)) := rfl

/-- Strict positivity $\overline{w}_\tau(z, z^{(j)}) > 0$ of every mini-batch weight for
$\tau > 0$. -/
theorem ensfMcWeight_pos (d : ℕ) {J : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (zBatch : Fin J → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) (j : Fin J) :
    0 < ensfMcWeight d τ zBatch z j :=
  normalizeWeights_pos (fun ℓ ↦ ensfTransitionDensity_pos d hτ (zBatch ℓ) z) j

/-- Unit sum $\sum_{j=1}^J \overline{w}_\tau(z, z^{(j)}) = 1$ for $J \ge 1$ and $\tau > 0$. -/
theorem sum_ensfMcWeight_eq_one (d : ℕ) {J : ℕ} (hJ : 0 < J) {τ : ℝ} (hτ : 0 < τ)
    (zBatch : Fin J → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin J, ensfMcWeight d τ zBatch z j = 1 := by
  have hsum : 0 < ∑ ℓ : Fin J, ensfTransitionDensity d τ (zBatch ℓ) z :=
    Finset.sum_pos (fun ℓ _ ↦ ensfTransitionDensity_pos d hτ (zBatch ℓ) z)
      ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  exact sum_normalizeWeights_eq_one hsum.ne'

/-- For $J \ge 1$ and $\tau > 0$, `ensfMcWeight d τ zBatch z` forms a finite probability
distribution (`ProbabilityTheory.IsProbDist`). -/
theorem isProbDist_ensfMcWeight (d : ℕ) {J : ℕ} (hJ : 0 < J) {τ : ℝ} (hτ : 0 < τ)
    (zBatch : Fin J → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    IsProbDist (ensfMcWeight d τ zBatch z) :=
  isProbDist_normalizeWeights (fun ℓ ↦ (ensfTransitionDensity_pos d hτ (zBatch ℓ) z).le)
    ⟨⟨0, hJ⟩, ensfTransitionDensity_pos d hτ (zBatch ⟨0, hJ⟩) z⟩

/-- Cancellation of the dimension-dependent prefactor $(2\pi\beta_\tau^2)^{-d/2}$ in
`ensfMcWeight`, yielding pure quadratic-softmax weights for $\tau > 0$. -/
theorem ensfMcWeight_eq_softmax (d : ℕ) {J : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (zBatch : Fin J → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) (j : Fin J) :
    ensfMcWeight d τ zBatch z j =
      normalizeWeights
        (fun ℓ ↦ Real.exp (-‖z - ensfAlpha τ • zBatch ℓ‖ ^ 2 / (2 * ensfBetaSq τ))) j := by
  have hc : (2 * Real.pi * ensfBetaSq τ) ^ (-(d : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) (ensfBetaSq_pos hτ)) _).ne'
  simp only [ensfMcWeight_apply, normalizeWeights_apply, ensfTransitionDensity_apply,
    ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc

/-- `ensfMcScore` is the exact Euclidean gradient of the log empirical Gaussian mixture
$z' \mapsto \log(J^{-1}\sum_{j=1}^J Q_\tau(z' \mid z^{(j)}))$ for $J \ge 1$ and $\tau > 0$. -/
theorem hasGradientAt_log_empiricalMixture_ensfMcScore (d : ℕ) {J : ℕ} (hJ : 0 < J) {τ : ℝ}
    (hτ : 0 < τ) (zBatch : Fin J → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt
      (fun z' ↦ Real.log ((J : ℝ)⁻¹ * ∑ j : Fin J, ensfTransitionDensity d τ (zBatch j) z'))
      (ensfMcScore d τ zBatch z) z := by
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  let S : ℝ := ∑ ℓ : Fin J, ensfTransitionDensity d τ (zBatch ℓ) z
  have hsum_pos : 0 < S :=
    Finset.sum_pos (fun j _ ↦ ensfTransitionDensity_pos d hτ (zBatch j) z)
      ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  have hsum_fderiv : HasFDerivAt
      (fun z' ↦ ∑ j : Fin J, ensfTransitionDensity d τ (zBatch j) z')
      (∑ j : Fin J, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((-(ensfTransitionDensity d τ (zBatch j) z / ensfBetaSq τ)) •
          (z - ensfAlpha τ • zBatch j))) z :=
    HasFDerivAt.fun_sum fun j _ ↦ hasFDerivAt_ensfTransitionDensity d hτ (zBatch j) z
  have hmix_fderiv := hsum_fderiv.const_mul (J : ℝ)⁻¹
  have hmix_pos : 0 < (J : ℝ)⁻¹ * S := mul_pos (inv_pos.mpr hJpos) hsum_pos
  have hlog := hmix_fderiv.log hmix_pos.ne'
  have hscalar (q a : ℝ) :
      ((J : ℝ)⁻¹ * S)⁻¹ * ((J : ℝ)⁻¹ * (-(q / ensfBetaSq τ) * a)) =
        (q / S) * (-(ensfBetaSq τ)⁻¹ * a) := by
    have hneJ := hJpos.ne'
    have hneS := hsum_pos.ne'
    field_simp [hneJ, hneS]
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hlog.congr_fderiv ?_
  ext h
  dsimp only [S] at hscalar ⊢
  simp only [ensfMcScore_apply, ensfMcWeight_apply, map_sum, sum_apply, smul_apply,
    InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc]
  exact hscalar _ _

/-- Pointwise identity $\nabla_z \log(J^{-1}\sum_{j=1}^J Q_\tau(z \mid z^{(j)})) =
\overline{\mathcal{S}}(z, \tau)$ for $J \ge 1$ and $\tau > 0$. -/
theorem gradient_log_empiricalMixture_eq_ensfMcScore (d : ℕ) {J : ℕ} (hJ : 0 < J) {τ : ℝ}
    (hτ : 0 < τ) (zBatch : Fin J → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    gradient
      (fun z' ↦ Real.log ((J : ℝ)⁻¹ * ∑ j : Fin J, ensfTransitionDensity d τ (zBatch j) z')) z =
      ensfMcScore d τ zBatch z :=
  (hasGradientAt_log_empiricalMixture_ensfMcScore d hJ hτ zBatch z).gradient

/-- For a single-particle mini-batch ($J = 1$) and $\tau > 0$, `ensfMcScore` collapses to the
single Gaussian transition score $-(z - \alpha_\tau z^{(0)}) / \beta_\tau^2$. -/
theorem ensfMcScore_fin_one (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (zBatch : Fin 1 → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    ensfMcScore d τ zBatch z = -(ensfBetaSq τ)⁻¹ • (z - ensfAlpha τ • zBatch 0) := by
  rw [ensfMcScore_apply, Fin.sum_univ_one, ensfMcWeight_apply, Fin.sum_univ_one,
    div_self (ensfTransitionDensity_pos d hτ (zBatch 0) z).ne', one_smul]

/-- At terminal pseudo-time $\tau = 1$, `ensfMcScore` equals $-z$ for any nonempty mini-batch
($J \ge 1$). -/
theorem ensfMcScore_one (d : ℕ) {J : ℕ} (hJ : 0 < J)
    (zBatch : Fin J → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    ensfMcScore d 1 zBatch z = -z := by
  have hw := sum_ensfMcWeight_eq_one d hJ zero_lt_one zBatch z
  rw [ensfMcScore_apply]
  have hcongr : ∀ j : Fin J,
      ensfMcWeight d 1 zBatch z j • (-(ensfBetaSq 1)⁻¹ • (z - ensfAlpha 1 • zBatch j)) =
        ensfMcWeight d 1 zBatch z j • (-z) := fun j ↦ by simp
  simp_rw [hcongr, ← Finset.sum_smul, hw, one_smul]

private lemma tendsto_finset_sum_nhds {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {ι : Type*} (s : Finset ι) {f : ι → ℝ → E} {g : ι → E} {x : ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) (𝓝 x) (𝓝 (g i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) (𝓝 x) (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_ensfTransitionDensity_one (d : ℕ) (z₀ z : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun τ ↦ ensfTransitionDensity d τ z₀ z) (𝓝 1)
      (𝓝 (ensfTransitionDensity d 1 z₀ z)) := by
  have hα : Tendsto ensfAlpha (𝓝 1) (𝓝 (ensfAlpha 1)) := by
    rw [ensfAlpha_one]
    exact tendsto_ensfAlpha_one
  have hβ : Tendsto ensfBetaSq (𝓝 1) (𝓝 (ensfBetaSq 1)) := tendsto_id
  have hbase : Tendsto (fun τ ↦ 2 * Real.pi * ensfBetaSq τ) (𝓝 1)
      (𝓝 (2 * Real.pi * ensfBetaSq 1)) := tendsto_const_nhds.mul hβ
  have hc1 := hbase.rpow (tendsto_const_nhds (x := -(d : ℝ) / 2))
    (Or.inl (by simp [Real.pi_pos.ne']))
  have hsmul : Tendsto (fun τ ↦ ensfAlpha τ • z₀) (𝓝 1) (𝓝 (ensfAlpha 1 • z₀)) :=
    hα.smul_const z₀
  have hnorm : Tendsto (fun τ ↦ -‖z - ensfAlpha τ • z₀‖ ^ 2) (𝓝 1)
      (𝓝 (-‖z - ensfAlpha 1 • z₀‖ ^ 2)) := (((tendsto_const_nhds.sub hsmul).norm).pow 2).neg
  have harg := hnorm.div ((tendsto_const_nhds (x := (2 : ℝ))).mul hβ) (by simp)
  exact hc1.mul ((Real.continuous_exp.tendsto _).comp harg)

/-- As $\tau \to 1^-$, the Monte Carlo score $\overline{\mathcal{S}}(z, \tau)$ converges to the
reference standard-Gaussian score $-z$ for $J \ge 1$. -/
theorem tendsto_ensfMcScore_nhdsWithin_one (d : ℕ) {J : ℕ} (hJ : 0 < J)
    (zBatch : Fin J → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun τ ↦ ensfMcScore d τ zBatch z) (𝓝[<] 1) (𝓝 (-z)) := by
  have hden_pos : 0 < ∑ ℓ : Fin J, ensfTransitionDensity d 1 (zBatch ℓ) z :=
    Finset.sum_pos (fun ℓ _ ↦ ensfTransitionDensity_pos d zero_lt_one (zBatch ℓ) z)
      ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  have hden : Tendsto (fun τ ↦ ∑ ℓ : Fin J, ensfTransitionDensity d τ (zBatch ℓ) z) (𝓝 1)
      (𝓝 (∑ ℓ : Fin J, ensfTransitionDensity d 1 (zBatch ℓ) z)) :=
    tendsto_finset_sum_nhds Finset.univ fun ℓ _ ↦
      tendsto_ensfTransitionDensity_one d (zBatch ℓ) z
  have hα : Tendsto ensfAlpha (𝓝 1) (𝓝 (ensfAlpha 1)) := by
    rw [ensfAlpha_one]
    exact tendsto_ensfAlpha_one
  have hinv : Tendsto (fun τ : ℝ ↦ -(ensfBetaSq τ)⁻¹) (𝓝 1) (𝓝 (-(ensfBetaSq 1)⁻¹)) :=
    (tendsto_id.inv₀ (by norm_num : (1 : ℝ) ≠ 0)).neg
  have hscore : Tendsto (fun τ ↦ ensfMcScore d τ zBatch z) (𝓝 1)
      (𝓝 (ensfMcScore d 1 zBatch z)) := by
    rw [ensfMcScore_def]
    refine tendsto_finset_sum_nhds Finset.univ fun j _ ↦ ?_
    have hw := (tendsto_ensfTransitionDensity_one d (zBatch j) z).div hden hden_pos.ne'
    have hv := hinv.smul ((tendsto_const_nhds (x := z)).sub (hα.smul_const (zBatch j)))
    exact hw.smul hv
  rw [ensfMcScore_one d hJ zBatch z] at hscore
  exact tendsto_nhdsWithin_of_tendsto_nhds hscore

/-- Ensemble prediction step $x_{n+1|n}^{(m)} = f_n(x_{n|n}^{(m)}, \omega_{t_n}^{(m)})$ propagating
each posterior ensemble member through the forward state model. -/
def ensfPropagateEnsemble {X W : Type*} {M : ℕ} (f_n : X → W → X) (xPost : Fin M → X)
    (ω : Fin M → W) (m : Fin M) : X :=
  f_n (xPost m) (ω m)
lemma ensfPropagateEnsemble_def {X W : Type*} {M : ℕ} (f_n : X → W → X) (xPost : Fin M → X)
    (ω : Fin M → W) : ensfPropagateEnsemble f_n xPost ω = fun m ↦ f_n (xPost m) (ω m) := rfl
@[simp, grind =] lemma ensfPropagateEnsemble_apply {X W : Type*} {M : ℕ} (f_n : X → W → X)
    (xPost : Fin M → X) (ω : Fin M → W) (m : Fin M) :
    ensfPropagateEnsemble f_n xPost ω m = f_n (xPost m) (ω m) := rfl

/-- Prior Monte Carlo score $\overline{\mathcal{S}}_{n+1|n}(z, \tau)$ evaluated on a mini-batch
`batch : Fin J → Fin M` of a predicted prior ensemble `xPred`. -/
noncomputable def ensfPriorScore (d : ℕ) {M J : ℕ} (τ : ℝ)
    (xPred : Fin M → EuclideanSpace ℝ (Fin d)) (batch : Fin J → Fin M)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ensfMcScore d τ (xPred ∘ batch) z
lemma ensfPriorScore_def (d : ℕ) {M J : ℕ} (τ : ℝ)
    (xPred : Fin M → EuclideanSpace ℝ (Fin d)) (batch : Fin J → Fin M) :
    ensfPriorScore d τ xPred batch = ensfMcScore d τ (xPred ∘ batch) := rfl
@[simp, grind =] lemma ensfPriorScore_apply (d : ℕ) {M J : ℕ} (τ : ℝ)
    (xPred : Fin M → EuclideanSpace ℝ (Fin d)) (batch : Fin J → Fin M)
    (z : EuclideanSpace ℝ (Fin d)) :
    ensfPriorScore d τ xPred batch z = ensfMcScore d τ (xPred ∘ batch) z := rfl

/-- Boundary conditions $g(0) = 1$ and $g(1) = 0$ for an EnSF likelihood damping function $g$. -/
def IsEnsfDamping (g : ℝ → ℝ) : Prop := g 0 = 1 ∧ g 1 = 0
@[simp, grind =] lemma isEnsfDamping_iff (g : ℝ → ℝ) : IsEnsfDamping g ↔ g 0 = 1 ∧ g 1 = 0 :=
  Iff.rfl

/-- Canonical linear EnSF likelihood damping schedule $g(\tau) = 1 - \tau$. -/
def ensfDamping (τ : ℝ) : ℝ := 1 - τ
lemma ensfDamping_def : ensfDamping = fun τ ↦ 1 - τ := rfl
@[simp, grind =] lemma ensfDamping_apply (τ : ℝ) : ensfDamping τ = 1 - τ := rfl

/-- `ensfDamping` coincides with `ensfAlpha`. -/
theorem ensfDamping_eq_ensfAlpha : ensfDamping = ensfAlpha := rfl

/-- `ensfDamping` satisfies the boundary conditions $g(0) = 1$ and $g(1) = 0$. -/
theorem isEnsfDamping_ensfDamping : IsEnsfDamping ensfDamping := by simp

/-- No constant function satisfies `IsEnsfDamping`. -/
theorem not_isEnsfDamping_const (c : ℝ) : ¬ IsEnsfDamping (fun _ ↦ c) := by
  rintro ⟨rfl, h0⟩
  exact one_ne_zero h0

/-- Damped posterior score approximation
$\overline{\mathcal{S}}_{n+1|n+1}(z, \tau) = \overline{\mathcal{S}}_{n+1|n}(z, \tau) +
g(\tau)\,\nabla_z \log \ell_{n+1}(z)$. -/
noncomputable def ensfPosteriorScore {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (priorScore : E → ℝ → E) (g : ℝ → ℝ) (likelihood : E → ℝ) (z : E)
    (τ : ℝ) : E :=
  priorScore z τ + g τ • gradient (fun z' ↦ Real.log (likelihood z')) z
lemma ensfPosteriorScore_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (priorScore : E → ℝ → E) (g : ℝ → ℝ) (likelihood : E → ℝ) :
    ensfPosteriorScore priorScore g likelihood =
      fun z τ ↦ priorScore z τ + g τ • gradient (fun z' ↦ Real.log (likelihood z')) z := rfl
@[simp, grind =] lemma ensfPosteriorScore_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (priorScore : E → ℝ → E) (g : ℝ → ℝ)
    (likelihood : E → ℝ) (z : E) (τ : ℝ) :
    ensfPosteriorScore priorScore g likelihood z τ =
      priorScore z τ + g τ • gradient (fun z' ↦ Real.log (likelihood z')) z := rfl

/-- At terminal pseudo-time $\tau = 1$, any damping function satisfying `IsEnsfDamping g` turns off
the likelihood term, leaving the pure diffused prior score. -/
theorem ensfPosteriorScore_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (priorScore : E → ℝ → E) {g : ℝ → ℝ} (hg : IsEnsfDamping g)
    (likelihood : E → ℝ) (z : E) :
    ensfPosteriorScore priorScore g likelihood z 1 = priorScore z 1 := by simp [hg.2]

/-- At initial pseudo-time $\tau = 0$, any damping function satisfying `IsEnsfDamping g` gives
unit weight to the log-likelihood gradient $\nabla_z \log \ell_{n+1}(z)$. -/
theorem ensfPosteriorScore_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (priorScore : E → ℝ → E) {g : ℝ → ℝ} (hg : IsEnsfDamping g)
    (likelihood : E → ℝ) (z : E) :
    ensfPosteriorScore priorScore g likelihood z 0 =
      priorScore z 0 + gradient (fun z' ↦ Real.log (likelihood z')) z := by simp [hg.1]

/-- Exact Bayes log-posterior score decomposition
$\nabla \log \pi_{\mathrm{post}}(z) = \nabla \log \pi_{\mathrm{prior}}(z) +
\nabla \log \ell(z)$ whenever $\pi_{\mathrm{prior}}(z) > 0$, $\ell(z) > 0$, both are
Fréchet-differentiable at $z$, and the marginal normalizing constant is positive. -/
theorem gradient_log_bayesPosteriorDensity_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] (ν : Measure E)
    {likelihood πPrior : E → ℝ} {z : E}
    (hZ : 0 < ∫ x', likelihood x' * πPrior x' ∂ν)
    (hℓ_pos : 0 < likelihood z) (hπ_pos : 0 < πPrior z)
    (hℓ_diff : DifferentiableAt ℝ likelihood z) (hπ_diff : DifferentiableAt ℝ πPrior z) :
    gradient (fun z' ↦ Real.log (bayesPosteriorDensity ν likelihood πPrior z')) z =
      gradient (fun z' ↦ Real.log (πPrior z')) z +
        gradient (fun z' ↦ Real.log (likelihood z')) z := by
  let Z : ℝ := ∫ x', likelihood x' * πPrior x' ∂ν
  have hpost_pos : 0 < bayesPosteriorDensity ν likelihood πPrior z :=
    div_pos (mul_pos hℓ_pos hπ_pos) hZ
  have hℓ_log := hℓ_diff.hasFDerivAt.log hℓ_pos.ne'
  have hπ_log := hπ_diff.hasFDerivAt.log hπ_pos.ne'
  have hpost_fderiv : HasFDerivAt (bayesPosteriorDensity ν likelihood πPrior)
      (Z⁻¹ • (likelihood z • fderiv ℝ πPrior z + πPrior z • fderiv ℝ likelihood z)) z := by
    have hmul := (hℓ_diff.hasFDerivAt.mul hπ_diff.hasFDerivAt).const_mul Z⁻¹
    refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [bayesPosteriorDensity_apply, Z]
    rw [Pi.mul_apply]
    ring
  have hpost_log := hpost_fderiv.log hpost_pos.ne'
  have hscalar (a b : ℝ) :
      (likelihood z * πPrior z / Z)⁻¹ * (Z⁻¹ * (likelihood z * b + πPrior z * a)) =
        (πPrior z)⁻¹ * b + (likelihood z)⁻¹ * a := by
    have hZne : Z ≠ 0 := hZ.ne'
    have hℓne := hℓ_pos.ne'
    have hπne := hπ_pos.ne'
    field_simp [hZne, hℓne, hπne]
  have hsum : HasFDerivAt (fun z' ↦ Real.log (bayesPosteriorDensity ν likelihood πPrior z'))
      (fderiv ℝ (fun z' ↦ Real.log (πPrior z')) z +
        fderiv ℝ (fun z' ↦ Real.log (likelihood z')) z) z := by
    rw [hπ_log.fderiv, hℓ_log.fderiv]
    refine hpost_log.congr_fderiv ?_
    ext v
    dsimp only [Z] at hscalar ⊢
    simp only [bayesPosteriorDensity_apply, add_apply, smul_apply, smul_eq_mul] at hscalar ⊢
    exact hscalar _ _
  have hgrad := hasFDerivAt_iff_hasGradientAt.mp hsum
  rw [map_add] at hgrad
  exact hgrad.gradient

/-- When `priorScore z 0` matches the exact prior score $\nabla \log \pi_{\mathrm{prior}}(z)$ and
`IsEnsfDamping g` holds, `ensfPosteriorScore` at $\tau = 0$ equals the exact Bayes posterior score
$\nabla \log \pi_{\mathrm{post}}(z)$. -/
theorem ensfPosteriorScore_zero_eq_bayes_score {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] (ν : Measure E)
    {priorScore : E → ℝ → E} {g : ℝ → ℝ} (hg : IsEnsfDamping g)
    {likelihood πPrior : E → ℝ} {z : E}
    (hprior : priorScore z 0 = gradient (fun z' ↦ Real.log (πPrior z')) z)
    (hZ : 0 < ∫ x', likelihood x' * πPrior x' ∂ν)
    (hℓ_pos : 0 < likelihood z) (hπ_pos : 0 < πPrior z)
    (hℓ_diff : DifferentiableAt ℝ likelihood z) (hπ_diff : DifferentiableAt ℝ πPrior z) :
    ensfPosteriorScore priorScore g likelihood z 0 =
      gradient (fun z' ↦ Real.log (bayesPosteriorDensity ν likelihood πPrior z')) z := by
  rw [ensfPosteriorScore_zero priorScore hg likelihood z, hprior,
    gradient_log_bayesPosteriorDensity_eq ν hZ hℓ_pos hπ_pos hℓ_diff hπ_diff]

/-- Filtered posterior state estimate
$\widehat{X}_{t_{n+1}} = M^{-1}\sum_{m=1}^M x_{n+1|n+1}^{(m)}$. -/
noncomputable def ensfStateEstimate {E : Type*} [AddCommMonoid E] [Module ℝ E] {M : ℕ}
    (xPost : Fin M → E) : E :=
  (M : ℝ)⁻¹ • ∑ m : Fin M, xPost m
lemma ensfStateEstimate_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {M : ℕ}
    (xPost : Fin M → E) : ensfStateEstimate xPost = (M : ℝ)⁻¹ • ∑ m : Fin M, xPost m := rfl
@[simp, grind =] lemma ensfStateEstimate_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] {M : ℕ}
    (xPost : Fin M → E) : ensfStateEstimate xPost = (M : ℝ)⁻¹ • ∑ m : Fin M, xPost m := rfl

/-- Coordinatewise agreement between `ensfStateEstimate` on `EuclideanSpace ℝ (Fin d)` and
`ProbabilityTheory.ensembleMean` from `PaperLib.Probability.Filtering.EnsembleFilter`. -/
theorem ensfStateEstimate_ofLp_eq_ensembleMean {d M : ℕ}
    (xPost : Fin M → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (ensfStateEstimate xPost).ofLp i = ensembleMean (fun m j ↦ (xPost m).ofLp j) i := by
  simp [ensembleMean_apply]

/-- Identification of `ensfStateEstimate` on `EuclideanSpace ℝ (Fin d)` with the $L^2$ lift of
`ProbabilityTheory.ensembleMean`. -/
theorem ensfStateEstimate_eq_toLp_ensembleMean {d M : ℕ}
    (xPost : Fin M → EuclideanSpace ℝ (Fin d)) :
    ensfStateEstimate xPost = WithLp.toLp 2 (ensembleMean fun m j ↦ (xPost m).ofLp j) := by
  ext i
  exact ensfStateEstimate_ofLp_eq_ensembleMean xPost i

/-- Non-degenerate intended-domain witness on `EuclideanSpace ℝ (Fin d)` ($d \ge 1$) verifying
simultaneously all hypotheses and conclusions of `ensfMarginalDensity_pos`,
`integral_ensfMarginalDensity_eq_one`, `integral_ensfWeight_mul_eq_one`, and
`ensfScore_eq_integral` with nonzero score vector. -/
theorem exists_stdGaussian_ensfScore_witness {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (Q₀ : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)),
      (∀ z₀, 0 < Q₀ z₀) ∧ Integrable Q₀ ∧ (∫ z₀, Q₀ z₀ = 1) ∧
      0 < ensfMarginalDensity d τ Q₀ z ∧
      (∫ z₀, ensfMarginalDensity d τ Q₀ z₀ = 1) ∧
      (∫ z₀, ensfWeight d τ Q₀ z z₀ * Q₀ z₀ = 1) ∧
      ensfScore d τ Q₀ z =
        (∫ z₀, (ensfWeight d τ Q₀ z z₀ * Q₀ z₀) •
          (-(ensfBetaSq τ)⁻¹ • (z - ensfAlpha τ • z₀))) ∧
      ensfScore d 1 Q₀ z ≠ 0 := by
  let Q₀ : EuclideanSpace ℝ (Fin d) → ℝ := ensfTransitionDensity d 1 0
  let z : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  have hQ₀_pos : ∀ z₀, 0 < Q₀ z₀ := ensfTransitionDensity_pos d zero_lt_one 0
  have hQ₀_nn : ∀ z₀, 0 ≤ Q₀ z₀ := fun z₀ ↦ (hQ₀_pos z₀).le
  have hQ₀_int : Integrable Q₀ := integrable_ensfTransitionDensity d zero_lt_one 0
  have hQ₀_mass : ∫ z₀, Q₀ z₀ = 1 := integral_ensfTransitionDensity_eq_one d zero_lt_one 0
  refine ⟨Q₀, z, hQ₀_pos, hQ₀_int, hQ₀_mass,
    ensfMarginalDensity_pos d hτ hQ₀_nn hQ₀_int hQ₀_mass z,
    integral_ensfMarginalDensity_eq_one d hτ hQ₀_nn hQ₀_int hQ₀_mass,
    integral_ensfWeight_mul_eq_one d hτ hQ₀_nn hQ₀_int hQ₀_mass z,
    ensfScore_eq_integral d hτ hQ₀_nn hQ₀_int hQ₀_mass z, ?_⟩
  rw [ensfScore_one d hQ₀_nn hQ₀_int hQ₀_mass z, neg_ne_zero]
  intro hz
  have h0 : z.ofLp ⟨0, hd⟩ = 0 := by simp [hz]
  exact one_ne_zero h0

end MonteCarloScoreAndFilteringUpdate

end ProbabilityTheory

end Papers.arxiv_2609_27229
