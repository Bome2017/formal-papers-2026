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

public import Papers.arxiv_2602_22047.MarkovPosteriorBvM
public import Papers.arxiv_2602_22047.PolicyGradient

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint Chain Fisher Matrix and Bernstein--von Mises Asymptotic Normality

Formalization of Section 4.2 of Johannes Milz, Alexander
Shapiro, and Enlu Zhou, *Stochastic Optimal Control with Side Information and Bayesian Learning*
(`arXiv:2602.22047v2`), combining the policy-gradient formula
with the weighted Markov-chain posterior delta method and joint
Markov chain Fisher matrix identification under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_22047.jointMarkovChain_fisherMatrix_eq`: equality between the joint Markov
  chain Fisher information $\mathfrak{I}(\theta^*)$ and the stationary-averaged conditional Fisher
  information $I(\theta^*)$.
* `Papers.arxiv_2602_22047.ContextualWeightedBvMAssumptions`: contextual weighted local
  Bernstein--von Mises approximation.
* `Papers.arxiv_2602_22047.fisherMatrix_posSemidef`,
  `Papers.arxiv_2602_22047.markovPostDensity_contextual_eq`,
  `Papers.arxiv_2602_22047.ContextualWeightedBvMAssumptions.toWeightedBvMAssumptions`: reduction
  from contextual weighted Bernstein--von Mises assumptions to `WeightedBvMAssumptions`.
* `Papers.arxiv_2602_22047.measurable_indicator_policyValue`: measurability of
  $\mathbf{1}_\Theta(\theta) V_\theta^{\pi^*}(x_1, \eta_1)$ via Bellman iteration.
* `Papers.arxiv_2602_22047.bvm_contextual_optimal_value`: Bernstein--von Mises asymptotic
  normality $N^{1/2}(V_N^*(x_1, \eta_1) - V^*(x_1, \eta_1)) \overset{\mathbb{P}^*}{\rightsquigarrow}
  \mathcal{N}(0, \mathbb{E}_{\mathbb{P}_{\theta^*}}[H_{\theta^*}]^\top I(\theta^*)^{-1}
  \mathbb{E}_{\mathbb{P}_{\theta^*}}[H_{\theta^*}])$.
* `Papers.arxiv_2602_22047.bvm_contextual_optimal_value_bayesOptValue`: concrete instantiation
  of `bvm_contextual_optimal_value` at `bayesOptValue` and the canonical fixed-policy value
  family `policyValue`.

## Source correspondence

Corresponds to `ContextBayes-arXiv-v2.tex` (`arXiv:2602.22047v2`):
* Eqs. 1547--1559, 1741--1827: `jointMarkovChain_fisherMatrix_eq`, `fisherMatrix_posSemidef`,
  `markovPostDensity_contextual_eq`, `ContextualWeightedBvMAssumptions.toWeightedBvMAssumptions`.
* `\label{assump:contextual-weighted-bvm}` (lines 1569--1591):
  `ContextualWeightedBvMAssumptions`.
* `\label{thm:BvM-contextual-optimal-value}` (lines 1598--1636, proof lines 1741--1912):
  `measurable_indicator_policyValue`, `bvm_contextual_optimal_value`,
  `bvm_contextual_optimal_value_bayesOptValue`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_22047

/-! ### 1. Joint Chain Fisher Matrix and Contextual Weighted BvM Assumptions -/

section ContextualBvMSetup

variable {dX dU dXi dTheta : ℕ} {H : Type*}
  {X : Set (EuclideanSpace ℝ (Fin dX))}
  {U : Set (EuclideanSpace ℝ (Fin dU))}

/-- **Joint Markov chain score and Fisher matrix identification**:
for the joint Markov chain $Z_t = (\xi_t, \eta_t)$ with transition density
$h((\xi', \eta') \mid (\xi, \eta), \theta) = \varpi_{\eta, \eta'} f(\xi' \mid \eta', \theta)$,
whenever $\varpi_{\eta, \eta'} > 0$ and $f(\xi' \mid \eta', \theta) > 0$,
$\nabla_\theta \log h((\xi', \eta') \mid (\xi, \eta), \theta) = s(\xi' \mid \eta', \theta)$, and
the stationary-averaged joint Fisher information matrix $\mathfrak{I}(\theta^*)$ equals
$I(\theta^*) = \sum_{h \in \mathcal{H}} \nu_\eta(h) I(\theta^*; h)$. -/
theorem jointMarkovChain_fisherMatrix_eq [Fintype H]
    (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (varpi : Matrix H H ℝ)
    (nu : H → ℝ) (hnu : IsStationaryDist varpi nu)
    (θ : EuclideanSpace ℝ (Fin dTheta)) :
    (∀ h h' ξ', 0 < varpi h h' → (∀ θ', 0 < f h' θ' ξ') → ξ' ∈ Xi →
      gradient (fun θ' ↦ Real.log (varpi h h' * f h' θ' ξ')) θ = scoreVec f h' θ ξ') ∧
    Matrix.of (fun i j : Fin dTheta ↦
      ∑ h : H, ∑ h' : H, nu h * varpi h h' *
        ∫ ξ' in Xi, (scoreVec f h' θ ξ').ofLp i * (scoreVec f h' θ ξ').ofLp j * f h' θ ξ') =
      fisherMatrix Xi f nu θ := by
  refine ⟨fun h h' ξ' hw_pos hf_pos _ ↦ ?_, ?_⟩
  · have h_log_eq : (fun θ' ↦ Real.log (varpi h h' * f h' θ' ξ')) =
        fun θ' ↦ Real.log (varpi h h') + Real.log (f h' θ' ξ') := by
      ext θ'
      exact Real.log_mul hw_pos.ne' (hf_pos θ').ne'
    rw [h_log_eq, scoreVec_def]
    simp only [gradient, fderiv_const_add]
  · ext i j
    simp only [fisherMatrix_def, condFisherMatrix_def, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h' _ ↦ ?_
    have h_factor : (∑ h : H, nu h * varpi h h' *
        ∫ ξ' in Xi, (scoreVec f h' θ ξ').ofLp i * (scoreVec f h' θ ξ').ofLp j * f h' θ ξ') =
        (∑ h : H, nu h * varpi h h') *
          ∫ ξ' in Xi, (scoreVec f h' θ ξ').ofLp i * (scoreVec f h' θ ξ').ofLp j * f h' θ ξ' := by
      rw [Finset.sum_mul]
    rw [h_factor, hnu.2.2 h']

/-- The true path-space process law $\mathbb{P}^*$ is a probability measure. -/
lemma isProbabilityMeasure_trueProcessLaw_aux [Fintype H] [DecidableEq H]
    (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    (eta₁ : H) :
    let _ : MeasurableSpace H := ⊤
    IsProbabilityMeasure (trueProcessLaw Xi q hw eta₁) := by
  let _ : MeasurableSpace H := ⊤
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have _ : IsMarkovKernel (contextKernel hw) := by
    rw [contextKernel_def]; infer_instance
  have _ : ∀ idx : H × ℕ, IsProbabilityMeasure (condRandMeasure Xi q idx.1) :=
    fun idx ↦ isProbabilityMeasure_condRandMeasure hq idx.1
  have _ : AEMeasurable (realizePath (dXi := dXi) (H := H))
      ((markovChainLaw (Measure.dirac eta₁) (contextKernel hw)).prod
        (Measure.infinitePi (fun idx : H × ℕ ↦ condRandMeasure Xi q idx.1))) :=
    measurable_realizePath.aemeasurable
  rw [trueProcessLaw_def]
  infer_instance

/-- Contextual weighted Bernstein--von Mises approximation assumptions: nonsingularity of the
stationary-averaged Fisher
information matrix $I(\theta^*)$, asymptotic normality of $\hat{\theta}_N$, and weighted $L^1$
local posterior convergence `\eqref{eq:BvM-contextual-local-posterior}`. -/
structure ContextualWeightedBvMAssumptions [Fintype H] [DecidableEq H]
    (Xi : Set (EuclideanSpace ℝ (Fin dXi)))
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    (f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    (nu : H → ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ) (eta₁ : H)
    (thetaHat : ℕ → (ℕ → EuclideanSpace ℝ (Fin dXi) × H) → EuclideanSpace ℝ (Fin dTheta))
    (thetaStar : EuclideanSpace ℝ (Fin dTheta)) : Prop where
  /-- Nonsingularity of $I(\theta^*)$. -/
  fisher_nonsingular : IsUnit (fisherMatrix Xi f nu thetaStar).det
  /-- Measurability of the estimator $\hat{\theta}_N$ for each $N$. -/
  thetaHat_meas :
    let _ : MeasurableSpace H := ⊤
    ∀ N : ℕ, Measurable (thetaHat N)
  /-- Asymptotic normality $N^{1/2}(\hat{\theta}_N - \theta^*)
  \overset{\mathbb{P}^*}{\rightsquigarrow} \mathcal{N}(0, I(\theta^*)^{-1})$. -/
  clt_thetaHat :
    let _ : MeasurableSpace H := ⊤
    have _ : IsProbabilityMeasure (trueProcessLaw Xi q hw eta₁) :=
      isProbabilityMeasure_trueProcessLaw_aux Xi hq hw eta₁
    MeasureTheory.TendstoInDistribution
      (fun (N : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) ↦
        Real.sqrt N • (thetaHat N ω - thetaStar))
      atTop id (fun _ ↦ trueProcessLaw Xi q hw eta₁)
      (ProbabilityTheory.multivariateGaussian 0 (fisherMatrix Xi f nu thetaStar)⁻¹)
  /-- Weighted $L^1$ local Bernstein--von Mises convergence
  (`\eqref{eq:BvM-contextual-local-posterior}`). -/
  local_bvm_l1 :
    let _ : MeasurableSpace H := ⊤
    ∀ᵐ ω ∂(trueProcessLaw Xi q hw eta₁), Tendsto (fun N : ℕ ↦
      ∫ τ : EuclideanSpace ℝ (Fin dTheta),
        (1 + ‖τ‖ ^ 2) *
          |localPostDensity Theta
            (postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N)
            (thetaHat N ω) N τ -
            TauCeti.Probability.multivariateGaussianPDFReal 0
              (fisherMatrix Xi f nu thetaStar)⁻¹ τ|)
      atTop (𝓝 0)

/-- Positive semidefiniteness of the stationary-averaged Fisher information matrix
$I(\theta^*) =
  \sum_{h \in \mathcal{H}} \nu_\eta(h) I(\theta^*; h)$ under Assumption 4.2(i)--(ii). -/
theorem fisherMatrix_posSemidef [Fintype H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {varpi : Matrix H H ℝ} {nu : H → ℝ} (hnu : IsStationaryDist varpi nu)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} {eps : ℝ} (heps : 0 < eps)
    (hcont : ∀ h, ∀ ξ ∈ Xi, ContDiffOn ℝ 1 (fun θ ↦ f h θ ξ) (Metric.ball thetaStar eps))
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar eps, 0 < f h θ ξ)
    {g : H → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hg_int : ∀ h, IntegrableOn (g h) Xi volume)
    (hg_le : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.closedBall thetaStar (eps / 2),
      ‖scoreVec f h θ ξ‖ ^ 2 * f h θ ξ ≤ g h ξ) :
    (fisherMatrix Xi f nu thetaStar).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian]
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, fisherMatrix_def, condFisherMatrix_def,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun h _ ↦ congrArg (nu h * ·) ?_
    refine setIntegral_congr_fun hXi fun ξ _ ↦ ?_
    ring
  · have hθ_ball : thetaStar ∈ Metric.ball thetaStar eps := Metric.mem_ball_self heps
    have hθ_cb : thetaStar ∈ Metric.closedBall thetaStar (eps / 2) :=
      Metric.mem_closedBall_self (half_pos heps).le
    have h_int_entry : ∀ (h : H) (i j : Fin dTheta),
        IntegrableOn (fun ξ ↦ (scoreVec f h thetaStar ξ).ofLp i *
          (scoreVec f h thetaStar ξ).ofLp j * f h thetaStar ξ) Xi volume := by
      intro h i j
      have hs_meas := aestronglyMeasurable_scoreVec_restrict hXi hf hcont hpos h hθ_ball
      have h_aem : AEStronglyMeasurable
          (fun ξ ↦ (scoreVec f h thetaStar ξ).ofLp i *
            (scoreVec f h thetaStar ξ).ofLp j * f h thetaStar ξ)
          (volume.restrict Xi) :=
        (((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hs_meas).mul
          ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hs_meas)).mul
          (hf.1 h thetaStar).aestronglyMeasurable
      refine (hg_int h).mono' h_aem ?_
      filter_upwards [ae_restrict_mem hXi] with ξ hξ
      have hf_nn := hf.2.1 h thetaStar ξ
      have hi : |(scoreVec f h thetaStar ξ).ofLp i| ≤ ‖scoreVec f h thetaStar ξ‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (scoreVec f h thetaStar ξ) i
      have hj : |(scoreVec f h thetaStar ξ).ofLp j| ≤ ‖scoreVec f h thetaStar ξ‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (scoreVec f h thetaStar ξ) j
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hf_nn]
      calc |(scoreVec f h thetaStar ξ).ofLp i| * |(scoreVec f h thetaStar ξ).ofLp j| *
            f h thetaStar ξ
          ≤ ‖scoreVec f h thetaStar ξ‖ * ‖scoreVec f h thetaStar ξ‖ * f h thetaStar ξ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)) hf_nn
        _ = ‖scoreVec f h thetaStar ξ‖ ^ 2 * f h thetaStar ξ := by ring
        _ ≤ g h ξ := hg_le h ξ hξ thetaStar hθ_cb
    have h_quad_eq : star x ⬝ᵥ (fisherMatrix Xi f nu thetaStar *ᵥ x) =
        ∑ h : H, nu h * ∫ ξ in Xi,
          (∑ i : Fin dTheta, x i * (scoreVec f h thetaStar ξ).ofLp i) ^ 2 *
            f h thetaStar ξ := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, fisherMatrix_def, condFisherMatrix_def,
        Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      have h_swap1 :
          (∑ i : Fin dTheta, x i * ∑ j : Fin dTheta,
            (∑ h : H, nu h * ∫ ξ in Xi, (scoreVec f h thetaStar ξ).ofLp i *
              (scoreVec f h thetaStar ξ).ofLp j * f h thetaStar ξ) * x j) =
          ∑ h : H, nu h * ∑ i : Fin dTheta, ∑ j : Fin dTheta,
            ∫ ξ in Xi, (x i * (scoreVec f h thetaStar ξ).ofLp i) *
              (x j * (scoreVec f h thetaStar ξ).ofLp j) * f h thetaStar ξ := by
        calc
          (∑ i : Fin dTheta, x i * ∑ j : Fin dTheta,
              (∑ h : H, nu h * ∫ ξ in Xi, (scoreVec f h thetaStar ξ).ofLp i *
                (scoreVec f h thetaStar ξ).ofLp j * f h thetaStar ξ) * x j)
            = ∑ i : Fin dTheta, ∑ j : Fin dTheta, ∑ h : H,
                x i * (nu h * (∫ ξ in Xi, (scoreVec f h thetaStar ξ).ofLp i *
                  (scoreVec f h thetaStar ξ).ofLp j * f h thetaStar ξ) * x j) := by
              simp only [Finset.mul_sum, Finset.sum_mul]
          _ = ∑ i : Fin dTheta, ∑ h : H, ∑ j : Fin dTheta,
                x i * (nu h * (∫ ξ in Xi, (scoreVec f h thetaStar ξ).ofLp i *
                  (scoreVec f h thetaStar ξ).ofLp j * f h thetaStar ξ) * x j) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = ∑ h : H, ∑ i : Fin dTheta, ∑ j : Fin dTheta,
                x i * (nu h * (∫ ξ in Xi, (scoreVec f h thetaStar ξ).ofLp i *
                  (scoreVec f h thetaStar ξ).ofLp j * f h thetaStar ξ) * x j) :=
              Finset.sum_comm
          _ = ∑ h : H, nu h * ∑ i : Fin dTheta, ∑ j : Fin dTheta,
                ∫ ξ in Xi, (x i * (scoreVec f h thetaStar ξ).ofLp i) *
                  (x j * (scoreVec f h thetaStar ξ).ofLp j) * f h thetaStar ξ := by
              refine Finset.sum_congr rfl fun h _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have h_c := integral_const_mul (x i * x j) (fun ξ ↦
                (scoreVec f h thetaStar ξ).ofLp i * (scoreVec f h thetaStar ξ).ofLp j *
                  f h thetaStar ξ) (μ := volume.restrict Xi)
              have h_eq_fn : (fun ξ ↦ (x i * (scoreVec f h thetaStar ξ).ofLp i) *
                  (x j * (scoreVec f h thetaStar ξ).ofLp j) * f h thetaStar ξ) =
                  fun ξ ↦ (x i * x j) * ((scoreVec f h thetaStar ξ).ofLp i *
                    (scoreVec f h thetaStar ξ).ofLp j * f h thetaStar ξ) := by
                ext ξ; ring
              rw [h_eq_fn, h_c]
              ring
      rw [h_swap1]
      refine Finset.sum_congr rfl fun h _ ↦ congrArg (nu h * ·) ?_
      have h_int_ij : ∀ i j : Fin dTheta, IntegrableOn (fun ξ ↦
          (x i * (scoreVec f h thetaStar ξ).ofLp i) *
            (x j * (scoreVec f h thetaStar ξ).ofLp j) * f h thetaStar ξ) Xi volume := by
        intro i j
        have h_eq_fn : (fun ξ ↦ (x i * (scoreVec f h thetaStar ξ).ofLp i) *
            (x j * (scoreVec f h thetaStar ξ).ofLp j) * f h thetaStar ξ) =
            fun ξ ↦ (x i * x j) * ((scoreVec f h thetaStar ξ).ofLp i *
              (scoreVec f h thetaStar ξ).ofLp j * f h thetaStar ξ) := by
          ext ξ; ring
        rw [h_eq_fn]
        exact (h_int_entry h i j).const_mul (x i * x j)
      have h_sum1 : ∀ i : Fin dTheta,
          (∑ j : Fin dTheta, ∫ ξ in Xi,
            (x i * (scoreVec f h thetaStar ξ).ofLp i) *
              (x j * (scoreVec f h thetaStar ξ).ofLp j) * f h thetaStar ξ) =
          ∫ ξ in Xi, ∑ j : Fin dTheta,
            (x i * (scoreVec f h thetaStar ξ).ofLp i) *
              (x j * (scoreVec f h thetaStar ξ).ofLp j) * f h thetaStar ξ :=
        fun i ↦ (integral_finset_sum Finset.univ fun j _ ↦ h_int_ij i j).symm
      simp_rw [h_sum1]
      rw [← integral_finset_sum Finset.univ fun i _ ↦
        integrable_finset_sum Finset.univ fun j _ ↦ h_int_ij i j]
      refine setIntegral_congr_fun hXi fun ξ _ ↦ ?_
      rw [sq, Finset.sum_mul_sum]
      simp_rw [Finset.sum_mul]
    rw [h_quad_eq]
    refine Finset.sum_nonneg fun h _ ↦ mul_nonneg (hnu.1 h) ?_
    exact setIntegral_nonneg hXi fun ξ _ ↦ mul_nonneg (sq_nonneg _) (hf.2.1 h thetaStar ξ)

/-- Nonnegativity of the quadratic form $v^\top I(\theta^*)^{-1} v$ when $I(\theta^*)$ is
nonsingular under Assumption 4.2(i)--(ii). -/
lemma fisherMatrix_inv_dotProduct_nonneg [Fintype H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {varpi : Matrix H H ℝ} {nu : H → ℝ} (hnu : IsStationaryDist varpi nu)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} {eps : ℝ} (heps : 0 < eps)
    (hcont : ∀ h, ∀ ξ ∈ Xi, ContDiffOn ℝ 1 (fun θ ↦ f h θ ξ) (Metric.ball thetaStar eps))
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar eps, 0 < f h θ ξ)
    (hdom : ∃ g : H → EuclideanSpace ℝ (Fin dXi) → ℝ,
      (∀ h, IntegrableOn (g h) Xi volume) ∧
      ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.closedBall thetaStar (eps / 2),
        ‖scoreVec f h θ ξ‖ ^ 2 * f h θ ξ ≤ g h ξ)
    (hnonsing : IsUnit (fisherMatrix Xi f nu thetaStar).det)
    (v : EuclideanSpace ℝ (Fin dTheta)) :
    0 ≤ dotProduct v.ofLp ((fisherMatrix Xi f nu thetaStar)⁻¹.mulVec v.ofLp) := by
  obtain ⟨g, hg_int, hg_le⟩ := hdom
  have hI_psd := fisherMatrix_posSemidef hXi hf hnu heps hcont hpos hg_int hg_le
  simpa using
    ((hI_psd.posDef_iff_det_ne_zero.mpr
      hnonsing.ne_zero).inv.posSemidef.dotProduct_mulVec_nonneg v.ofLp)

/-- For $N \ge 1$, the generic Markov-chain likelihood $\mathsf{h}_N(\theta)$ with
$h_1((\xi, h); \theta) = f(\xi \mid h, \theta)$ and
$h((\xi, h), (\xi', h'); \theta) = \varpi_{h, h'} f(\xi' \mid h', \theta)$ coincides with `likN`. -/
lemma markovLikelihood_contextual_eq
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (varpi : Matrix H H ℝ)
    (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) {N : ℕ} (hN : 1 ≤ N)
    (θ : EuclideanSpace ℝ (Fin dTheta)) :
    markovLikelihood (fun (z : EuclideanSpace ℝ (Fin dXi) × H) θ' ↦ f z.2 θ' z.1)
      (fun (z z' : EuclideanSpace ℝ (Fin dXi) × H) θ' ↦ varpi z.2 z'.2 * f z'.2 θ' z'.1)
      ω N θ =
      likN f varpi (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ := by
  cases N with
  | zero => omega
  | succ m =>
    simp only [markovLikelihood_apply, likN_def, Nat.succ_sub_one, Finset.prod_mul_distrib,
      Finset.prod_range_succ' (fun i ↦ f (ω i).2 θ (ω i).1) m]
    ring

/-- For $N \ge 1$, the generic Markov-chain posterior density $\mathsf{r}_N$ coincides with the
contextual posterior density `postDensityN`. -/
theorem markovPostDensity_contextual_eq
    (Theta : Set (EuclideanSpace ℝ (Fin dTheta)))
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (varpi : Matrix H H ℝ) (p : EuclideanSpace ℝ (Fin dTheta) → ℝ)
    (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) {N : ℕ} (hN : 1 ≤ N)
    (θ : EuclideanSpace ℝ (Fin dTheta)) :
    markovPostDensity Theta (fun (z : EuclideanSpace ℝ (Fin dXi) × H) θ' ↦ f z.2 θ' z.1)
      (fun (z z' : EuclideanSpace ℝ (Fin dXi) × H) θ' ↦ varpi z.2 z'.2 * f z'.2 θ' z'.1)
      p ω N θ =
      postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ := by
  simp only [markovPostDensity_apply, markovPostNorm_def, postDensityN_def, postNormN_def]
  have h_lik_eq : (fun θ' ↦ markovLikelihood
      (fun (z : EuclideanSpace ℝ (Fin dXi) × H) θ'' ↦ f z.2 θ'' z.1)
      (fun (z z' : EuclideanSpace ℝ (Fin dXi) × H) θ'' ↦ varpi z.2 z'.2 * f z'.2 θ'' z'.1)
      ω (N) θ') =
      likN f varpi (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N :=
    funext fun θ' ↦ markovLikelihood_contextual_eq varpi ω hN θ'
  simp_rw [h_lik_eq]

/-- Specialize `ContextualWeightedBvMAssumptions` to `WeightedBvMAssumptions` on the joint
context-randomness chain $Z_t = (\xi_t, \eta_t)$. -/
theorem ContextualWeightedBvMAssumptions.toWeightedBvMAssumptions [Fintype H] [DecidableEq H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))}
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} {hq : IsCondDensity Xi q}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {varpi : Matrix H H ℝ} {hw : IsMarkovTransition varpi}
    {nu : H → ℝ} {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} {eta₁ : H}
    {thetaHat : ℕ → (ℕ → EuclideanSpace ℝ (Fin dXi) × H) → EuclideanSpace ℝ (Fin dTheta)}
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (hcbvm : ContextualWeightedBvMAssumptions Xi Theta hq f hw nu p eta₁ thetaHat thetaStar)
    (hXi : MeasurableSet Xi) (hnu : IsStationaryDist varpi nu)
    (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h : H, Measurable (Function.uncurry (f h)))
    (hp : IsPriorDensity Theta p)
    {c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    {F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX)}
    {hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X}
    {γ : ℝ} {VStar : BoundedContextFun X H} {piStar : X → H → U}
    (hbvm : BvMAssumptions (dX := dX) (dU := dU) (dXi := dXi) (dTheta := dTheta)
      (X := X) (U := U) Xi Theta c F hF q f hw γ VStar piStar thetaStar)
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar hbvm.eps, 0 < f h θ ξ) :
    let _ : MeasurableSpace H := ⊤
    have _ : IsProbabilityMeasure (trueProcessLaw Xi q hw eta₁) :=
      isProbabilityMeasure_trueProcessLaw_aux Xi hq hw eta₁
    WeightedBvMAssumptions Theta
      (fun (z : EuclideanSpace ℝ (Fin dXi) × H) θ ↦ f z.2 θ z.1)
      (fun (z z' : EuclideanSpace ℝ (Fin dXi) × H) θ ↦ varpi z.2 z'.2 * f z'.2 θ z'.1)
      p (trueProcessLaw Xi q hw eta₁) (fisherMatrix Xi f nu thetaStar) thetaHat thetaStar := by
  let _ : MeasurableSpace H := ⊤
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (trueProcessLaw Xi q hw eta₁) :=
    isProbabilityMeasure_trueProcessLaw_aux Xi hq hw eta₁
  classical
  obtain ⟨g_dom, hg_int, hg_le⟩ := hbvm.score_sq_density_dom
  have h₁_meas : Measurable (Function.uncurry
      (fun (z : EuclideanSpace ℝ (Fin dXi) × H) θ ↦ f z.2 θ z.1)) := by
    have h_eq : Function.uncurry
        (fun (z : EuclideanSpace ℝ (Fin dXi) × H) θ ↦ f z.2 θ z.1) =
        fun q_p ↦ ∑ h : H, if q_p.1.2 = h then Function.uncurry (f h) (q_p.2, q_p.1.1) else 0 := by
      ext q_p; simp [Function.uncurry]
    rw [h_eq]
    refine Finset.measurable_sum Finset.univ fun h _ ↦ Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_singleton h).preimage (measurable_snd.comp measurable_fst)
    · exact (hf_joint h).comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  have h_tr_meas : Measurable (fun q_p :
      ((EuclideanSpace ℝ (Fin dXi) × H) × (EuclideanSpace ℝ (Fin dXi) × H)) ×
        EuclideanSpace ℝ (Fin dTheta) ↦
      varpi q_p.1.1.2 q_p.1.2.2 * f q_p.1.2.2 q_p.2 q_p.1.2.1) := by
    have hw_meas : Measurable (fun q_p :
        ((EuclideanSpace ℝ (Fin dXi) × H) × (EuclideanSpace ℝ (Fin dXi) × H)) ×
          EuclideanSpace ℝ (Fin dTheta) ↦
        varpi q_p.1.1.2 q_p.1.2.2) := by
      have h_eq : (fun q_p : ((EuclideanSpace ℝ (Fin dXi) × H) ×
            (EuclideanSpace ℝ (Fin dXi) × H)) × EuclideanSpace ℝ (Fin dTheta) ↦
          varpi q_p.1.1.2 q_p.1.2.2) =
          fun q_p ↦ ∑ a : H, ∑ b : H,
            if q_p.1.1.2 = a then if q_p.1.2.2 = b then varpi a b else 0 else 0 := by
        ext q_p; simp
      rw [h_eq]
      refine Finset.measurable_sum Finset.univ fun a _ ↦
        Finset.measurable_sum Finset.univ fun b _ ↦
          Measurable.ite ?_ (Measurable.ite ?_ measurable_const measurable_const) measurable_const
      · exact (measurableSet_singleton a).preimage
          (measurable_snd.comp (measurable_fst.comp measurable_fst))
      · exact (measurableSet_singleton b).preimage
          (measurable_snd.comp (measurable_snd.comp measurable_fst))
    have hf_meas' : Measurable (fun q_p :
        ((EuclideanSpace ℝ (Fin dXi) × H) × (EuclideanSpace ℝ (Fin dXi) × H)) ×
          EuclideanSpace ℝ (Fin dTheta) ↦
        f q_p.1.2.2 q_p.2 q_p.1.2.1) :=
      h₁_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact hw_meas.mul hf_meas'
  refine
    { thetaStar_mem_interior :=
        interior_maximal hbvm.ball_subset Metric.isOpen_ball (Metric.mem_ball_self hbvm.eps_pos)
      fisher_posSemidef := fisherMatrix_posSemidef hXi hf hnu hbvm.eps_pos hbvm.contDiff_density
        hpos hg_int hg_le
      fisher_nonsingular := hcbvm.fisher_nonsingular
      h₁_nonneg := fun z θ ↦ hf.2.1 z.2 θ z.1
      h_nonneg := fun z z' θ ↦ mul_nonneg (hw.1 z.2 z'.2) (hf.2.1 z'.2 θ z'.1)
      r_nonneg := hp.2.1
      h₁_meas := h₁_meas
      h_meas := h_tr_meas
      r_meas := hp.1
      thetaHat_meas := hcbvm.thetaHat_meas
      clt_thetaHat := hcbvm.clt_thetaHat
      local_bvm_l1 := ?_ }
  filter_upwards [hcbvm.local_bvm_l1] with ω hω
  refine hω.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  dsimp only
  refine congrArg (fun d ↦ ∫ τ : EuclideanSpace ℝ (Fin dTheta), (1 + ‖τ‖ ^ 2) *
      |localPostDensity Theta d (thetaHat N ω) N τ -
        TauCeti.Probability.multivariateGaussianPDFReal 0
          (fisherMatrix Xi f nu thetaStar)⁻¹ τ|) ?_
  exact funext fun θ ↦ (markovPostDensity_contextual_eq (f := f) Theta varpi p ω hN θ).symm

end ContextualBvMSetup

/-! ### 2. Measurability of Policy Value across Parameters -/

section PolicyValueMeasurability

variable {dX dU dXi dTheta : ℕ} {H : Type*} [Fintype H]
  {X : Set (EuclideanSpace ℝ (Fin dX))}
  {U : Set (EuclideanSpace ℝ (Fin dU))}
  {Xi : Set (EuclideanSpace ℝ (Fin dXi))}

/-- Joint measurability of `Theta.indicator fun θ ↦ (VTheta θ).1 (DiscreteSpace.mk (x₁, eta₁))`
established via Banach iteration `ContractingWith.tendsto_iterate_fixedPoint` and
`StronglyMeasurable.integral_prod_right'`. -/
theorem measurable_indicator_policyValue
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))} (hTheta : MeasurableSet Theta)
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h : H, Measurable (Function.uncurry (f h)))
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (piStar : X → H → U) (hpi_meas : ∀ h : H, Measurable (fun x : X ↦ (piStar x h).1))
    (VTheta : EuclideanSpace ℝ (Fin dTheta) → BoundedContextFun X H)
    (hVTheta_eq : ∀ θ (hθ : θ ∈ Theta)
      (hpol_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
        Measurable fun x : X ↦
          bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' θ ξ) γ V x h (piStar x h)),
      VTheta θ = policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas
        piStar hθ hpol_meas)
    (x₁ : X) (eta₁ : H) :
    Measurable (Theta.indicator fun θ ↦ (VTheta θ).1 (DiscreteSpace.mk (x₁, eta₁))) := by
  classical
  let W : ℕ → H → EuclideanSpace ℝ (Fin dTheta) × X → ℝ := fun k ↦
    Nat.rec (fun _ _ ↦ 0)
      (fun _ Wk h q ↦
        ∫ ξ in Xi,
          (c q.2.1 (piStar q.2 h).1 ξ +
            γ * ∑ h' : H, varpi h h' *
              Wk h' (q.1, nextState (Xi := Xi) F hF q.2 (piStar q.2 h) ξ)) * f h q.1 ξ) k
  have hW_meas : ∀ k h, Measurable (W k h) := by
    intro k
    induction k with
    | zero => intro h; exact measurable_const
    | succ k ih =>
      intro h
      have hpi_q : Measurable fun p : (EuclideanSpace ℝ (Fin dTheta) × X) ×
          EuclideanSpace ℝ (Fin dXi) ↦ (piStar p.1.2 h).1 :=
        (hpi_meas h).comp (measurable_snd.comp measurable_fst)
      have htriple : Measurable fun p : (EuclideanSpace ℝ (Fin dTheta) × X) ×
          EuclideanSpace ℝ (Fin dXi) ↦ (p.1.2.1, (piStar p.1.2 h).1, p.2) :=
        (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)).prodMk
          (hpi_q.prodMk measurable_snd)
      have hc_prod := hc_joint.comp htriple
      have hF_prod := hF_joint.comp htriple
      have hnext_meas : Measurable fun p : (EuclideanSpace ℝ (Fin dTheta) × X) ×
          EuclideanSpace ℝ (Fin dXi) ↦
          nextState (Xi := Xi) F hF p.1.2 (piStar p.1.2 h) p.2 := by
        have heq : (fun p : (EuclideanSpace ℝ (Fin dTheta) × X) × EuclideanSpace ℝ (Fin dXi) ↦
            nextState (Xi := Xi) F hF p.1.2 (piStar p.1.2 h) p.2) =
            fun p ↦ if hξ : p.2 ∈ Xi then
              ⟨F p.1.2.1 (piStar p.1.2 h).1 p.2, hF _ p.1.2.2 _ (piStar p.1.2 h).2 _ hξ⟩
            else p.1.2 := by
          ext p; simp only [nextState_def]
        rw [heq]
        have hset : MeasurableSet {p : (EuclideanSpace ℝ (Fin dTheta) × X) ×
            EuclideanSpace ℝ (Fin dXi) | p.2 ∈ Xi} := measurable_snd hXi
        have hsub : Measurable (fun p : (EuclideanSpace ℝ (Fin dTheta) × X) ×
            EuclideanSpace ℝ (Fin dXi) ↦
            (⟨if p.2 ∈ Xi then F p.1.2.1 (piStar p.1.2 h).1 p.2 else p.1.2.1, by
              split_ifs with hξ
              · exact hF _ p.1.2.2 _ (piStar p.1.2 h).2 _ hξ
              · exact p.1.2.2⟩ : X)) :=
          (Measurable.ite hset hF_prod
            (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))).subtype_mk
        have hfun : (fun p : (EuclideanSpace ℝ (Fin dTheta) × X) × EuclideanSpace ℝ (Fin dXi) ↦
            (⟨if p.2 ∈ Xi then F p.1.2.1 (piStar p.1.2 h).1 p.2 else p.1.2.1, by
              split_ifs with hξ
              · exact hF _ p.1.2.2 _ (piStar p.1.2 h).2 _ hξ
              · exact p.1.2.2⟩ : X)) =
            fun p ↦ if hξ : p.2 ∈ Xi then
              ⟨F p.1.2.1 (piStar p.1.2 h).1 p.2, hF _ p.1.2.2 _ (piStar p.1.2 h).2 _ hξ⟩
            else p.1.2 := by
          ext p; split_ifs <;> rfl
        rwa [← hfun]
      have hsum_meas : Measurable fun p : (EuclideanSpace ℝ (Fin dTheta) × X) ×
          EuclideanSpace ℝ (Fin dXi) ↦
          ∑ h' : H, varpi h h' *
            W k h' (p.1.1, nextState (Xi := Xi) F hF p.1.2 (piStar p.1.2 h) p.2) :=
        Finset.measurable_sum Finset.univ fun h' _ ↦
          measurable_const.mul
            ((ih h').comp ((measurable_fst.comp measurable_fst).prodMk hnext_meas))
      have hf_prod : Measurable fun p : (EuclideanSpace ℝ (Fin dTheta) × X) ×
          EuclideanSpace ℝ (Fin dXi) ↦ f h p.1.1 p.2 :=
        (hf_joint h).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      have hG_meas : Measurable fun p : (EuclideanSpace ℝ (Fin dTheta) × X) ×
          EuclideanSpace ℝ (Fin dXi) ↦
          (c p.1.2.1 (piStar p.1.2 h).1 p.2 + γ * ∑ h' : H, varpi h h' *
            W k h' (p.1.1, nextState (Xi := Xi) F hF p.1.2 (piStar p.1.2 h) p.2)) *
            f h p.1.1 p.2 :=
        (hc_prod.add (measurable_const.mul hsum_meas)).mul hf_prod
      exact (StronglyMeasurable.integral_prod_right' (ν := volume.restrict Xi)
        hG_meas.stronglyMeasurable).measurable
  let z₀ : BoundedContextFun X H := ⟨0, fun _ ↦ measurable_const⟩
  have hpol_meas : ∀ θ, ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦
        bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' θ ξ) γ V x h (piStar x h) :=
    fun θ V h ↦ measurable_bellmanActionVal_policy c hc_joint F hF hF_joint hXi varpi
      (fun h' ↦ hf.1 h' θ) γ piStar hpi_meas V h
  have h_iter_eq : ∀ (θ : EuclideanSpace ℝ (Fin dTheta)) (hθ : θ ∈ Theta) (k : ℕ) (x : X)
      (h : H),
      (((policyBellmanOp (Xi := Xi) c F hF varpi hw f hf γ C hγ₀ hC piStar hθ
        (hpol_meas θ))^[k] z₀).1 (DiscreteSpace.mk (x, h))) = W k h (θ, x) := by
    intro θ hθ k
    induction k with
    | zero => intro x h; rfl
    | succ k ih =>
      intro x h
      rw [Function.iterate_succ_apply', policyBellmanOp_apply, bellmanActionVal_def]
      refine setIntegral_congr_fun hXi fun ξ _ ↦ ?_
      dsimp only
      rw [stageContinuation_def]
      congr 2; congr 1
      refine Finset.sum_congr rfl fun h' _ ↦ ?_
      rw [ih (nextState (Xi := Xi) F hF x (piStar x h) ξ) h']
  refine measurable_of_tendsto_metrizable
    (f := fun k ↦ Theta.indicator fun θ ↦ W k eta₁ (θ, x₁))
    (fun k ↦ ((hW_meas k eta₁).comp (measurable_id.prodMk measurable_const)).indicator hTheta)
    (tendsto_pi_nhds.mpr fun θ ↦ ?_)
  by_cases hθ : θ ∈ Theta
  · simp only [Set.indicator_of_mem hθ]
    have hcontr := contractingWith_policyBellmanOp c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC
      hc_meas hF_meas piStar hθ (hpol_meas θ)
    have ht_op := (continuous_subtype_val.tendsto _).comp (hcontr.tendsto_iterate_fixedPoint z₀)
    have ht_pt : Tendsto (fun k ↦
        ((policyBellmanOp (Xi := Xi) c F hF varpi hw f hf γ C hγ₀ hC piStar hθ
          (hpol_meas θ))^[k] z₀).1 (DiscreteSpace.mk (x₁, eta₁)))
        atTop (𝓝 ((policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas
          piStar hθ (hpol_meas θ)).1 (DiscreteSpace.mk (x₁, eta₁)))) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ BoundedContinuousFunction.dist_coe_le_dist (DiscreteSpace.mk (x₁, eta₁)))
        (tendsto_iff_dist_tendsto_zero.mp ht_op)
    rw [← hVTheta_eq θ hθ (hpol_meas θ)] at ht_pt
    exact ht_pt.congr fun k ↦ h_iter_eq θ hθ k x₁ eta₁
  · simp only [Set.indicator_of_notMem hθ]
    exact tendsto_const_nhds

end PolicyValueMeasurability

/-! ### 3. Bernstein--von Mises Asymptotic Normality for Optimal Value -/

section BvMContextualOptimalValue

variable {dX dU dXi dTheta : ℕ} {H : Type*} [Fintype H]
  {X : Set (EuclideanSpace ℝ (Fin dX))}
  {U : Set (EuclideanSpace ℝ (Fin dU))}
  {Xi : Set (EuclideanSpace ℝ (Fin dXi))}

/-- **Bernstein--von Mises asymptotic normality for the contextual optimal value**:
under compact $\Theta$, Assumptions 3.1, 3.2, 4.2, and the contextual weighted Bernstein--von Mises
approximation (`hbvm` and `hcbvm`), combined with the $N^{-1/2}$-scale asymptotic equivalence
`\eqref{eq:asymptotic-expansion}` between $V_N^*(x_1, \eta_1)$ and
$\mathbb{E}_{\theta \sim \mathsf{p}_N}[V_\theta^{\pi^*}(x_1, \eta_1)]$,
$$N^{1/2}\big(V_N^*(x_1, \eta_1) - V^*(x_1, \eta_1)\big) \overset{\mathbb{P}^*}{\rightsquigarrow}
\mathcal{N}\Big(0,\; \mathbb{E}_{\mathbb{P}_{\theta^*}}[H_{\theta^*}(x_1, \eta_1)]^\top
I(\theta^*)^{-1} \mathbb{E}_{\mathbb{P}_{\theta^*}}[H_{\theta^*}(x_1, \eta_1)]\Big).$$ -/
theorem bvm_contextual_optimal_value [DecidableEq H]
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))} (hTheta_compact : IsCompact Theta)
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h : H, Measurable (Function.uncurry (f h)))
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    (nu : H → ℝ) (hnu : IsStationaryDist varpi nu)
    {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp : IsPriorDensity Theta p)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (hcs : ∀ h, ∀ ξ ∈ Xi, f h thetaStar ξ = q h ξ)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hU : U.Nonempty)
    (hT_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦ ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ V x h u)
    (piStar : X → H → U) (hpi_meas : ∀ h : H, Measurable (fun x : X ↦ (piStar x h).1))
    (hpiStar : ∀ x h,
      bellmanActionVal (Xi := Xi) c F hF varpi q γ
        (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas)
        x h (piStar x h) =
      ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ
        (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas) x h u)
    (x₁ : X) (eta₁ : H)
    (hbvm : BvMAssumptions (dX := dX) (dU := dU) (dXi := dXi) (dTheta := dTheta)
      (X := X) (U := U) Xi Theta c F hF q f hw γ
      (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas)
      piStar thetaStar)
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar hbvm.eps, 0 < f h θ ξ)
    (VTheta : EuclideanSpace ℝ (Fin dTheta) → BoundedContextFun X H)
    (hVTheta_eq : ∀ θ (hθ : θ ∈ Theta)
      (hpol_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
        Measurable fun x : X ↦
          bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' θ ξ) γ V x h (piStar x h)),
      VTheta θ = policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas
        piStar hθ hpol_meas)
    {thetaHat : ℕ → (ℕ → EuclideanSpace ℝ (Fin dXi) × H) → EuclideanSpace ℝ (Fin dTheta)}
    (hcbvm : ContextualWeightedBvMAssumptions Xi Theta hq f hw nu p eta₁ thetaHat thetaStar)
    (VN : ℕ → (ℕ → EuclideanSpace ℝ (Fin dXi) × H) → BoundedContextFun X H)
    (hVN_aem :
      let _ : MeasurableSpace H := ⊤
      ∀ N : ℕ, AEMeasurable
        (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
          Real.sqrt N * ((VN N ω).1 (DiscreteSpace.mk (x₁, eta₁)) -
            (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas).1
              (DiscreteSpace.mk (x₁, eta₁))))
        (trueProcessLaw Xi q hw eta₁))
    (h_asymp_exp :
      let _ : MeasurableSpace H := ⊤
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun N : ℕ ↦
          (trueProcessLaw Xi q hw eta₁).real
            {ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H |
              δ ≤ |Real.sqrt N *
                ((VN N ω).1 (DiscreteSpace.mk (x₁, eta₁)) -
                  ∫ θ in Theta, (VTheta θ).1 (DiscreteSpace.mk (x₁, eta₁)) *
                    postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ)|})
          atTop (𝓝 0)) :
    let _ : MeasurableSpace H := ⊤
    have _ : IsProbabilityMeasure (trueProcessLaw Xi q hw eta₁) :=
      isProbabilityMeasure_trueProcessLaw_aux Xi hq hw eta₁
    let v : EuclideanSpace ℝ (Fin dTheta) :=
      ∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
        sensitivityTerm (Xi := Xi) c F hF f piStar γ x₁ thetaStar ω
        ∂(paramProcessLaw Xi f hw eta₁ thetaStar)
    let avar_fisher : ℝ≥0 :=
      ⟨dotProduct v.ofLp ((fisherMatrix Xi f nu thetaStar)⁻¹.mulVec v.ofLp),
        fisherMatrix_inv_dotProduct_nonneg hXi hf hnu hbvm.eps_pos hbvm.contDiff_density hpos
          hbvm.score_sq_density_dom hcbvm.fisher_nonsingular v⟩
    MeasureTheory.TendstoInDistribution
      (fun (N : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) ↦
        Real.sqrt N *
          ((VN N ω).1 (DiscreteSpace.mk (x₁, eta₁)) -
            (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas).1
              (DiscreteSpace.mk (x₁, eta₁))))
      atTop id
      (fun _ ↦ trueProcessLaw Xi q hw eta₁)
      (ProbabilityTheory.gaussianReal 0 avar_fisher) := by
  intro _ _ v avar_fisher
  have hthetaStar_ball : thetaStar ∈ Metric.ball thetaStar (hbvm.eps / 2) :=
    Metric.mem_ball_self (half_pos hbvm.eps_pos)
  have h_sub_half : Metric.ball thetaStar (hbvm.eps / 2) ⊆ Theta :=
    (Metric.ball_subset_ball (half_le_self hbvm.eps_pos.le)).trans hbvm.ball_subset
  have hthetaStar_Theta : thetaStar ∈ Theta := h_sub_half hthetaStar_ball
  have hpol_meas : ∀ θ, ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦
        bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' θ ξ) γ V x h (piStar x h) :=
    fun θ V h ↦ measurable_bellmanActionVal_policy c hc_joint F hF hF_joint hXi varpi
      (fun h' ↦ hf.1 h' θ) γ piStar hpi_meas V h
  have hVStar_eq :
      (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas).1
        (DiscreteSpace.mk (x₁, eta₁)) =
      (VTheta thetaStar).1 (DiscreteSpace.mk (x₁, eta₁)) := by
    rw [hVTheta_eq thetaStar hthetaStar_Theta (hpol_meas thetaStar),
      optValue_eq_policyValue_at_thetaStar c F hF hXi varpi hw hq hf
        γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas hthetaStar_Theta
        hcs piStar hpiStar (hpol_meas thetaStar)]
  let g : EuclideanSpace ℝ (Fin dTheta) → ℝ :=
    Theta.indicator fun θ ↦ (VTheta θ).1 (DiscreteSpace.mk (x₁, eta₁))
  have hg_meas : Measurable g :=
    measurable_indicator_policyValue hTheta_compact.measurableSet c hc_joint F hF hF_joint
      hXi varpi hw hf hf_joint γ C hγ₀ hγ₁ hC hc_meas hF_meas piStar hpi_meas VTheta hVTheta_eq
      x₁ eta₁
  have hg_bdd : ∃ M : ℝ, ∀ θ ∈ Theta, |g θ| ≤ M := by
    refine ⟨max C 0 / (1 - γ), fun θ hθ ↦ ?_⟩
    simp only [g, Set.indicator_of_mem hθ]
    rw [hVTheta_eq θ hθ (hpol_meas θ)]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ (DiscreteSpace.mk (x₁, eta₁))).trans
      (norm_policyValue_le c F hF hXi varpi hw hf γ C hγ₀ hγ₁ hC hc_meas hF_meas
        piStar hθ (hpol_meas θ))
  have h_grad_VTheta :=
    grad_policyValue_eq c hc_joint F hF hF_joint hXi varpi hw hf
      γ C hγ₀ hγ₁ hC hc_meas hF_meas piStar hpi_meas x₁ eta₁ hbvm hpos VTheta
      (fun θ _ hθ_T hpm ↦ hVTheta_eq θ hθ_T hpm) hthetaStar_ball
  have hg_eq_nhds : g =ᶠ[𝓝 thetaStar] fun θ ↦ (VTheta θ).1 (DiscreteSpace.mk (x₁, eta₁)) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hthetaStar_ball) fun θ hθ ↦
      Set.indicator_of_mem (h_sub_half hθ) _
  have hg_diff : DifferentiableAt ℝ g thetaStar :=
    h_grad_VTheta.1.congr_of_eventuallyEq hg_eq_nhds
  have hg_grad : gradient g thetaStar = v := by
    have h_fderiv : fderiv ℝ g thetaStar =
        fderiv ℝ (fun θ ↦ (VTheta θ).1 (DiscreteSpace.mk (x₁, eta₁))) thetaStar :=
      hg_eq_nhds.fderiv_eq
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dTheta))).symm
        (fderiv ℝ g thetaStar) = v
    rw [h_fderiv]
    exact h_grad_VTheta.2
  have hwbm := hcbvm.toWeightedBvMAssumptions hXi hnu hf hf_joint hp hbvm hpos
  have h_delta := tendstoInDistribution_postMean_of_weightedBvM hTheta_compact hwbm
    hg_meas hg_bdd hg_diff
  have h_avar_eq :
      (⟨dotProduct (gradient g thetaStar).ofLp
          ((fisherMatrix Xi f nu thetaStar)⁻¹.mulVec (gradient g thetaStar).ofLp),
        hwbm.dotProduct_fisherInv_mulVec_nonneg (gradient g thetaStar)⟩ : ℝ≥0) = avar_fisher := by
    apply NNReal.eq
    simp only [avar_fisher, hg_grad]
  rw [h_avar_eq] at h_delta
  refine tendstoInDistribution_of_tendsto_measure_dist_ge h_delta hVN_aem ?_
  intro δ hδ
  refine (h_asymp_exp δ hδ).congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  congr 1; ext ω
  have h_int_eq :
      (∫ θ in Theta, g θ *
        markovPostDensity Theta (fun (z : EuclideanSpace ℝ (Fin dXi) × H) θ' ↦ f z.2 θ' z.1)
          (fun (z z' : EuclideanSpace ℝ (Fin dXi) × H) θ' ↦ varpi z.2 z'.2 * f z'.2 θ' z'.1)
          p ω N θ) =
      ∫ θ in Theta, (VTheta θ).1 (DiscreteSpace.mk (x₁, eta₁)) *
        postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ := by
    refine setIntegral_congr_fun hTheta_compact.measurableSet fun θ hθ ↦ ?_
    dsimp only [g]
    rw [Set.indicator_of_mem hθ]
    exact congrArg (_ * ·) (markovPostDensity_contextual_eq Theta varpi p ω hN θ)
  have hg_star : g thetaStar = (VTheta thetaStar).1 (DiscreteSpace.mk (x₁, eta₁)) :=
    Set.indicator_of_mem hthetaStar_Theta _
  simp only [Set.mem_ofPred_eq, Real.dist_eq, hVStar_eq, h_int_eq, hg_star]
  ring_nf

/-- **Bernstein--von Mises asymptotic normality for `bayesOptValue`**:
specialization of `bvm_contextual_optimal_value` to the Bayesian optimal value function
$V_N^* = \mathrm{bayesOptValue}$ and the canonical fixed-policy value family
$\theta \mapsto V_\theta^{\pi^*}$ on $\Theta$. -/
theorem bvm_contextual_optimal_value_bayesOptValue [DecidableEq H]
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))} (hTheta_compact : IsCompact Theta)
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    {q : H → EuclideanSpace ℝ (Fin dXi) → ℝ} (hq : IsCondDensity Xi q)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (hf_joint : ∀ h : H, Measurable (Function.uncurry (f h)))
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    (nu : H → ℝ) (hnu : IsStationaryDist varpi nu)
    {p : EuclideanSpace ℝ (Fin dTheta) → ℝ} (hp : IsPriorDensity Theta p)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)}
    (hcs : ∀ h, ∀ ξ ∈ Xi, f h thetaStar ξ = q h ξ)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC₀ : 0 ≤ C)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (hc_meas : ∀ x u, Measurable (fun ξ ↦ c x u ξ))
    (hF_meas : ∀ x u, Measurable (fun ξ ↦ F x u ξ))
    (hU : U.Nonempty)
    (hT_meas : ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦ ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ V x h u)
    (hTN_meas : ∀ (xi : ℕ → EuclideanSpace ℝ (Fin dXi)) (eta : ℕ → H) (N : ℕ),
      IsBayesBellmanMeasurable (X := X) (U := U) (Xi := Xi) c F hF Theta f varpi p xi eta N γ)
    (piStar : X → H → U) (hpi_meas : ∀ h : H, Measurable (fun x : X ↦ (piStar x h).1))
    (hpiStar : ∀ x h,
      bellmanActionVal (Xi := Xi) c F hF varpi q γ
        (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas)
        x h (piStar x h) =
      ⨅ u : U, bellmanActionVal (Xi := Xi) c F hF varpi q γ
        (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas) x h u)
    (x₁ : X) (eta₁ : H)
    (hbvm : BvMAssumptions (dX := dX) (dU := dU) (dXi := dXi) (dTheta := dTheta)
      (X := X) (U := U) Xi Theta c F hF q f hw γ
      (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas)
      piStar thetaStar)
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar hbvm.eps, 0 < f h θ ξ)
    {thetaHat : ℕ → (ℕ → EuclideanSpace ℝ (Fin dXi) × H) → EuclideanSpace ℝ (Fin dTheta)}
    (hcbvm : ContextualWeightedBvMAssumptions Xi Theta hq f hw nu p eta₁ thetaHat thetaStar)
    (hVN_aem :
      let _ : MeasurableSpace H := ⊤
      ∀ N : ℕ, AEMeasurable
        (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
          Real.sqrt N *
            ((bayesOptValue (X := X) (U := U) (Xi := Xi) (Theta := Theta)
                c F hF hXi hTheta_compact.measurableSet f hf varpi hw p hp
                (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N
                γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hf_joint hU (hTN_meas _ _ N)).1
                (DiscreteSpace.mk (x₁, eta₁)) -
              (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas).1
                (DiscreteSpace.mk (x₁, eta₁))))
        (trueProcessLaw Xi q hw eta₁))
    (h_asymp_exp :
      let _ : MeasurableSpace H := ⊤
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun N : ℕ ↦
          (trueProcessLaw Xi q hw eta₁).real
            {ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H |
              δ ≤ |Real.sqrt N *
                ((bayesOptValue (X := X) (U := U) (Xi := Xi) (Theta := Theta)
                    c F hF hXi hTheta_compact.measurableSet f hf varpi hw p hp
                    (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N
                    γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hf_joint hU (hTN_meas _ _ N)).1
                    (DiscreteSpace.mk (x₁, eta₁)) -
                  ∫ θ in Theta,
                    (@dite _ (θ ∈ Theta) (Classical.propDecidable _)
                      (fun hθ ↦
                        (policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas
                          piStar hθ (fun V h ↦ measurable_bellmanActionVal_policy c hc_joint F hF
                            hF_joint hXi varpi (fun h' ↦ hf.1 h' θ) γ piStar hpi_meas V h)).1
                          (DiscreteSpace.mk (x₁, eta₁)))
                      (fun _ ↦ 0)) *
                    postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ)|})
          atTop (𝓝 0)) :
    let _ : MeasurableSpace H := ⊤
    have _ : IsProbabilityMeasure (trueProcessLaw Xi q hw eta₁) :=
      isProbabilityMeasure_trueProcessLaw_aux Xi hq hw eta₁
    let v : EuclideanSpace ℝ (Fin dTheta) :=
      ∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
        sensitivityTerm (Xi := Xi) c F hF f piStar γ x₁ thetaStar ω
        ∂(paramProcessLaw Xi f hw eta₁ thetaStar)
    let avar_fisher : ℝ≥0 :=
      ⟨dotProduct v.ofLp ((fisherMatrix Xi f nu thetaStar)⁻¹.mulVec v.ofLp),
        fisherMatrix_inv_dotProduct_nonneg hXi hf hnu hbvm.eps_pos hbvm.contDiff_density hpos
          hbvm.score_sq_density_dom hcbvm.fisher_nonsingular v⟩
    MeasureTheory.TendstoInDistribution
      (fun (N : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H) ↦
        Real.sqrt N *
          ((bayesOptValue (X := X) (U := U) (Xi := Xi) (Theta := Theta)
              c F hF hXi hTheta_compact.measurableSet f hf varpi hw p hp
              (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N
              γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hf_joint hU (hTN_meas _ _ N)).1
              (DiscreteSpace.mk (x₁, eta₁)) -
            (optValue c F hF hXi varpi hw q hq γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas).1
              (DiscreteSpace.mk (x₁, eta₁))))
      atTop id
      (fun _ ↦ trueProcessLaw Xi q hw eta₁)
      (ProbabilityTheory.gaussianReal 0 avar_fisher) := by
  let hpol_meas : ∀ θ, ∀ V : BoundedContextFun X H, ∀ h : H,
      Measurable fun x : X ↦
        bellmanActionVal (Xi := Xi) c F hF varpi (fun h' ξ ↦ f h' θ ξ) γ V x h (piStar x h) :=
    fun θ V h ↦ measurable_bellmanActionVal_policy c hc_joint F hF hF_joint hXi varpi
      (fun h' ↦ hf.1 h' θ) γ piStar hpi_meas V h
  let VTheta : EuclideanSpace ℝ (Fin dTheta) → BoundedContextFun X H :=
    fun θ ↦ @dite _ (θ ∈ Theta) (Classical.propDecidable _)
      (fun hθ ↦ policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas
        piStar hθ (hpol_meas θ))
      (fun _ ↦ ⟨0, fun _ ↦ measurable_const⟩)
  let VN : ℕ → (ℕ → EuclideanSpace ℝ (Fin dXi) × H) → BoundedContextFun X H :=
    fun N ω ↦ bayesOptValue (X := X) (U := U) (Xi := Xi) (Theta := Theta)
      c F hF hXi hTheta_compact.measurableSet f hf varpi hw p hp
      (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N
      γ C hγ₀ hγ₁ hC₀ hC hc_meas hF_meas hf_joint hU (hTN_meas _ _ N)
  refine bvm_contextual_optimal_value hTheta_compact c hc_joint F hF hF_joint hXi
    hq hf hf_joint hw nu hnu hp hcs γ C hγ₀ hγ₁ hC hc_meas hF_meas hU hT_meas
    piStar hpi_meas hpiStar x₁ eta₁ hbvm hpos VTheta ?_ hcbvm VN hVN_aem ?_
  · intro θ hθ hpm
    simp only [VTheta, dite_eq_left hθ]
  · intro _ δ hδ
    refine (h_asymp_exp δ hδ).congr fun N ↦ ?_
    refine congrArg (Measure.real (trueProcessLaw Xi q hw eta₁)) (Set.ext fun ω ↦ ?_)
    have h_int_eq :
        (∫ θ in Theta, (VTheta θ).1 (DiscreteSpace.mk (x₁, eta₁)) *
          postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ) =
        ∫ θ in Theta,
          (@dite _ (θ ∈ Theta) (Classical.propDecidable _)
            (fun hθ ↦ (policyValue c F hF hXi varpi hw f hf γ C hγ₀ hγ₁ hC hc_meas hF_meas
              piStar hθ (hpol_meas θ)).1 (DiscreteSpace.mk (x₁, eta₁)))
            (fun _ ↦ 0)) *
          postDensityN Theta f varpi p (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) N θ := by
      refine setIntegral_congr_fun hTheta_compact.measurableSet fun θ hθ ↦ ?_
      simp only [VTheta, dite_eq_left hθ]
    simp only [Set.mem_ofPred_eq, VN, h_int_eq]

end BvMContextualOptimalValue

end Papers.arxiv_2602_22047
