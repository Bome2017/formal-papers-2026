module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, Luc Brogat-Motte, Silvia
   Villa, Lorenzo Rosasco, "Markov Chain Convergence in Kernel-Induced Geometry",
   arXiv:2610.13916 (v1), https://arxiv.org/abs/2610.13916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.SpectralGapBernstein.JiangBernstein
public import Papers.arxiv_2610_13916.HilbertScaleContraction
public import Papers.arxiv_2610_13916.KernelRidgeDeterministic
public import Papers.arxiv_2610_13916.OccupationConvergence
public import TauCeti.Probability.MarkovChain.MarkovProperty

import PaperLib.Probability.Martingale.PinelisBernstein.Concentration

/-!
# Learning Assumptions, Stability, and Stochastic Residual Bounds for Trajectory KRR

This module formalizes the learning assumptions, structural remarks, preconditioned covariance
stability concentration (`eq:delta-lambda-bound`, `eq:t-lower-bound`), and martingale-difference
stochastic residual concentration (`eq:g-lambda-sum-bound`, `eq:t3-quad-var-bound`, `eq:t3-bound`)
from Section 4 (`learning_guarantees.tex`) and Appendix D.1 (`error_bounds_proof.tex`) of
Kachaiev, Brogat-Motte, Villa, and Rosasco (`arXiv:2610.13916v1`).

## Main declarations

- `memLp_norm_rkhsFeature_of_norm_le`, `memLp_covFeature_of_norm_le`,
  `isPositive_covOp_of_norm_le`, `memLp_rkhs_coe`, `continuous_covFeature`,
  `KRRMarkovAssumptions`, `KRRFeatureAssumptions`,
  `KRRFeatureAssumptions.of_continuous_isOpenPosMeasure`, `KRRLearningAssumptions`,
  `minNormTargetVec`, `norm_minNormTargetVec_le`, `popTargetVec_eq_covOp_minNormTargetVec`,
  `ae_abs_resp_eval_succ_le`.
- `isUniformMMDRelaxed_precondCovFeature`,
  `measureReal_hilbertSchmidtNorm_precondCovFluct_gt_le`, `krrSampleLowerBound`,
  `measureReal_norm_precondCovFluct_gt_half_le`.
- `precondMartingaleDiff`, `condExp_precondMartingaleDiff`, `condExp_norm_precondMartingaleDiff_sq`,
  `measureReal_sum_precondFeature_norm_sq_gt_le`, `krrStochasticErrorBound`,
  `measureReal_norm_precondEmpiricalResidual_gt_le`,
  `measureReal_norm_precondEmpiricalResidual_gt_half_le`.

## Source correspondence

- `learning_guarantees.tex`:
  - `\label{ass:markov-chain}`: `KRRMarkovAssumptions`.
  - `\label{ass:feature-map}`: `KRRFeatureAssumptions`,
    `KRRFeatureAssumptions.of_continuous_isOpenPosMeasure`.
  - `\label{ass:learning-problem}`: `KRRLearningAssumptions`.
  - Lines 90–113: `minNormTargetVec`, `norm_minNormTargetVec_le`, `ae_abs_resp_eval_succ_le`.
  - `\label{eq:t-lower-bound}`: `krrSampleLowerBound`.
- `error_bounds_proof.tex`:
  - `\label{eq:delta-lambda-bound}`: `isUniformMMDRelaxed_precondCovFeature`,
    `measureReal_hilbertSchmidtNorm_precondCovFluct_gt_le`,
    `measureReal_norm_precondCovFluct_gt_half_le`.
  - `\label{eq:g-lambda-sum-bound}`, `\label{eq:t3-quad-var-bound}`, `\label{eq:t3-bound}`:
    `measureReal_sum_precondFeature_norm_sq_gt_le`, `krrStochasticErrorBound`,
    `measureReal_norm_precondEmpiricalResidual_gt_le`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Finset InnerProductSpace ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2610_13916

open MeasureTheory

/-! ### 1. Learning assumptions, minimum-norm projection, and bounded domain -/

section Assumptions

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]

/-- $L^2(\pi)$ integrability of `x ↦ ‖rkhsFeature H x‖` from strong measurability and a
uniform bound `‖rkhsFeature H x‖ ≤ κ`. -/
theorem memLp_norm_rkhsFeature_of_norm_le {π : Measure X} [IsFiniteMeasure π]
    (hϕ : StronglyMeasurable (rkhsFeature H)) {κ : ℝ} (hκ_bdd : ∀ x : X, ‖rkhsFeature H x‖ ≤ κ) :
    MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π :=
  MemLp.of_bound hϕ.norm.aestronglyMeasurable (max κ 0) (.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (hκ_bdd x).trans (le_max_left κ 0))

/-- $L^2(\pi)$ integrability of the rank-one covariance feature `covFeature H` from strong
measurability and a uniform bound `‖rkhsFeature H x‖ ≤ κ`. -/
theorem memLp_covFeature_of_norm_le {π : Measure X} [IsFiniteMeasure π]
    (hϕ : StronglyMeasurable (rkhsFeature H)) {κ : ℝ} (hκ_bdd : ∀ x : X, ‖rkhsFeature H x‖ ≤ κ) :
    MemLp (covFeature H) 2 π :=
  MemLp.of_bound (stronglyMeasurable_covFeature H hϕ).aestronglyMeasurable (max κ 0 ^ 2)
    (.of_forall fun x ↦ by
      rw [norm_covFeature]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hκ_bdd x).trans (le_max_left κ 0)) 2)

/-- Positivity of `RKHS.covOp H π` under strong measurability and uniform boundedness of
`rkhsFeature H`. -/
theorem isPositive_covOp_of_norm_le {π : Measure X} [IsFiniteMeasure π]
    (hϕ : StronglyMeasurable (rkhsFeature H)) {κ : ℝ} (hκ_bdd : ∀ x : X, ‖rkhsFeature H x‖ ≤ κ) :
    (RKHS.covOp H π).IsPositive :=
  RKHS.isPositive_covOp H
    (integrable_kerFun_comp_eval H hϕ (memLp_norm_rkhsFeature_of_norm_le H hϕ hκ_bdd))

/-- Every element `w : H` yields an $L^2(\pi)$ function under strong measurability and $L^2(\pi)$
norm integrability of `rkhsFeature H`. -/
theorem memLp_rkhs_coe {π : Measure X} (hϕ : StronglyMeasurable (rkhsFeature H))
    (hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π) (w : H) : MemLp (⇑w) 2 π :=
  (Lp.memLp (rkhsToL2 H π w)).ae_eq (coeFn_rkhsToL2 H hϕ hϕ_l2 w)

omit [MeasurableSpace X] in
/-- Continuity of `covFeature H` when `rkhsFeature H` is continuous. -/
theorem continuous_covFeature [TopologicalSpace X] (hcϕ : Continuous (rkhsFeature H)) :
    Continuous (covFeature H) := by
  rw [show covFeature H =
      fun x ↦ TauCeti.HilbertSchmidtOp.rankOne (rkhsFeature H x) (rkhsFeature H x) from
    funext fun x ↦ covFeature_def H x]
  exact TauCeti.HilbertSchmidtOp.continuous_rankOne.comp (hcϕ.prodMk hcϕ)

end Assumptions

section AssumptionStructures

/-- **Assumption 4.1 (`ass:markov-chain`)**: stationary Markov chain on `(X, π)` with
positive absolute $L^2(\pi)$ spectral gap and $P$-a.s. bounded, variance-bounded one-step
innovations relative to `oneStepTarget P resp`. -/
structure KRRMarkovAssumptions {X : Type*} [MeasurableSpace X]
    (P : Kernel X X) [IsMarkovKernel P] (π : Measure X) [IsProbabilityMeasure π]
    (resp : X → ℝ) (M sigma : ℝ) : Prop where
  invariant : P.Invariant π
  measurable_resp : Measurable resp
  memLp_resp : MemLp resp 2 π
  spectralGap : markovSpectralRadius P invariant < 1
  M_nonneg : 0 ≤ M
  sigma_nonneg : 0 ≤ sigma
  ae_abs_innov_le : ∀ x : X, ∀ᵐ x' ∂(P x), |resp x' - oneStepTarget P resp x| ≤ M
  integral_sq_innov_le : ∀ x : X, ∫ x', |resp x' - oneStepTarget P resp x| ^ 2 ∂(P x) ≤ sigma ^ 2

/-- **Assumption 4.2 (`ass:feature-map`)**: bounded strongly measurable RKHS feature map whose
unregularized covariance feature `covFeature H` admits a compatible pointwise Hilbert-scale
realization satisfying `IsHilbertScaleContracted` at scale `α ∈ (0, 1]`. -/
structure KRRFeatureAssumptions (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    (P : Kernel X X) [IsMarkovKernel P] (π : Measure X) [IsProbabilityMeasure π]
    (κ α ρ_α κ_α : ℝ) : Prop where
  stronglyMeasurable_feature : StronglyMeasurable (rkhsFeature H)
  kappa_nonneg : 0 ≤ κ
  norm_feature_le : ∀ x : X, ‖rkhsFeature H x‖ ≤ κ
  alpha_pos : 0 < α
  alpha_le_one : α ≤ 1
  exists_hilbertScaleContracted :
    let hΦ := memLp_covFeature_of_norm_le H stronglyMeasurable_feature norm_feature_le
    ∃ R : PowerSpaceRealization hΦ α,
      IsCompatiblePowerRealization R alpha_pos alpha_le_one ∧
        IsHilbertScaleContracted P π hΦ α R ρ_α κ_α

/-- Full-support continuous constructor for `KRRFeatureAssumptions`. -/
theorem KRRFeatureAssumptions.of_continuous_isOpenPosMeasure
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [RKHS ℝ H X ℝ]
    (P : Kernel X X) [IsMarkovKernel P] (π : Measure X) [IsProbabilityMeasure π]
    [π.IsOpenPosMeasure] {κ α ρ_α κ_α : ℝ}
    (hϕ_sm : StronglyMeasurable (rkhsFeature H)) (hcϕ : Continuous (rkhsFeature H))
    (hκ : 0 ≤ κ) (hbdd : ∀ x : X, ‖rkhsFeature H x‖ ≤ κ)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (R : PowerSpaceRealization (memLp_covFeature_of_norm_le H hϕ_sm hbdd) α)
    (hcR : ∀ f : CenteredPowerSpace (memLp_covFeature_of_norm_le H hϕ_sm hbdd) α,
      Continuous (R.evalFun f))
    (hcon : IsHilbertScaleContracted P π (memLp_covFeature_of_norm_le H hϕ_sm hbdd) α R ρ_α κ_α) :
    KRRFeatureAssumptions H P π κ α ρ_α κ_α :=
  ⟨hϕ_sm, hκ, hbdd, hα0, hα1, R,
    IsCompatiblePowerRealization.of_continuous_isOpenPosMeasure R hα0 hα1
      (continuous_covFeature H hcϕ) hcR,
    hcon⟩

/-- **Assumption 4.3 (`ass:learning-problem`)**: well-specified source condition
$w_\star = \Sigma^{r - 1/2} g_\star$ ($r \in [1/2, 1]$) with $f_\star = S w_\star$ in $L^2(\pi)$,
together with polynomial singular-value decay $s_j(\Sigma) \le B (j + 1)^{-b}$ ($B > 0$, $b > 1$).
-/
structure KRRLearningAssumptions (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    (P : Kernel X X) (π : Measure X) (resp : X → ℝ) (r B b : ℝ) (w_star g_star : H) : Prop where
  r_ge_half : 1 / 2 ≤ r
  r_le_one : r ≤ 1
  source_eq : w_star = posOpPow (RKHS.covOp H π) (r - 1 / 2) g_star
  wellSpecified : oneStepTarget P resp =ᵐ[π] ⇑w_star
  B_pos : 0 < B
  b_gt_one : 1 < b
  singularValue_le :
    ∀ j : ℕ, ((RKHS.covOp H π).singularValue j : ℝ) ≤ B * ((j + 1 : ℕ) : ℝ) ^ (-b)

end AssumptionStructures

section StructuralNotes

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]

/-- Orthogonal projection of `w_star` onto $(\ker S)^\perp = \overline{\mathrm{Ran}(\Sigma)}$,
producing the minimum-$\mathcal{H}$-norm representer of $f_\star$ (`learning_guarantees.tex:90-99`).
-/
def minNormTargetVec (π : Measure X) (w_star : H) : H :=
  let K : Submodule ℝ H := LinearMap.ker (rkhsToL2 H π).toLinearMap
  have : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  Kᗮ.starProjection w_star

theorem minNormTargetVec_def (π : Measure X) (w_star : H) :
    minNormTargetVec H π w_star =
      let K : Submodule ℝ H := LinearMap.ker (rkhsToL2 H π).toLinearMap
      have : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
      Kᗮ.starProjection w_star := by rfl

theorem minNormTargetVec_mem_orthogonal_ker (π : Measure X) (w_star : H) :
    minNormTargetVec H π w_star ∈ (LinearMap.ker (rkhsToL2 H π).toLinearMap)ᗮ := by
  let K : Submodule ℝ H := LinearMap.ker (rkhsToL2 H π).toLinearMap
  have : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  exact Kᗮ.starProjection_apply_mem w_star

theorem coe_minNormTargetVec_ae_eq {π : Measure X} (hϕ : StronglyMeasurable (rkhsFeature H))
    (hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π) (w_star : H) :
    (⇑(minNormTargetVec H π w_star) : X → ℝ) =ᵐ[π] ⇑w_star := by
  let K : Submodule ℝ H := LinearMap.ker (rkhsToL2 H π).toLinearMap
  have hK_closed : IsClosed (K : Set H) :=
    IsClosed.preimage (rkhsToL2 H π).continuous isClosed_singleton
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  have hdiff_mem : w_star - minNormTargetVec H π w_star ∈ K := by
    rw [← K.orthogonal_orthogonal]
    exact Kᗮ.sub_starProjection_mem_orthogonal w_star
  have hker : rkhsToL2 H π (w_star - minNormTargetVec H π w_star) = 0 := hdiff_mem
  have hL2_eq : rkhsToL2 H π (minNormTargetVec H π w_star) = rkhsToL2 H π w_star := by
    rw [← sub_eq_zero, ← map_sub, ← neg_sub w_star (minNormTargetVec H π w_star), map_neg, hker,
      neg_zero]
  refine (coeFn_rkhsToL2 H hϕ hϕ_l2 (minNormTargetVec H π w_star)).symm.trans ?_
  rw [hL2_eq]
  exact coeFn_rkhsToL2 H hϕ hϕ_l2 w_star

/-- **Minimum-$\mathcal{H}$-norm property (`learning_guarantees.tex:92-98`)**:
`minNormTargetVec H π w_star` agrees with `oneStepTarget P resp` $\pi$-a.e. and has minimal RKHS
norm among all representers of $f_\star$ in $L^2(\pi)$. -/
theorem norm_minNormTargetVec_le {P : Kernel X X} {π : Measure X} {resp : X → ℝ}
    (hϕ : StronglyMeasurable (rkhsFeature H)) (hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π)
    {w_star : H} (hf_star : oneStepTarget P resp =ᵐ[π] ⇑w_star) {w : H}
    (hw : (⇑w : X → ℝ) =ᵐ[π] oneStepTarget P resp) :
    ‖minNormTargetVec H π w_star‖ ≤ ‖w‖ :=
  norm_le_of_mem_orthogonal_ker_rkhsToL2 hϕ hϕ_l2
    (minNormTargetVec_mem_orthogonal_ker H π w_star)
    ((hw.trans hf_star).trans (coe_minNormTargetVec_ae_eq H hϕ hϕ_l2 w_star).symm)

/-- Under well-specifiedness, $h = \Sigma w_\star = \Sigma w_{\star, \min}$. -/
theorem popTargetVec_eq_covOp_minNormTargetVec {P : Kernel X X} {π : Measure X} {resp : X → ℝ}
    (hϕ : StronglyMeasurable (rkhsFeature H)) (hϕ_l2 : MemLp (fun x ↦ ‖rkhsFeature H x‖) 2 π)
    {w_star : H} (hf_star : oneStepTarget P resp =ᵐ[π] ⇑w_star) :
    popTargetVec H P π resp = RKHS.covOp H π w_star ∧
      popTargetVec H P π resp = RKHS.covOp H π (minNormTargetVec H π w_star) :=
  ⟨popTargetVec_eq_covOp_apply H hϕ hϕ_l2 hf_star,
    popTargetVec_eq_covOp_apply H hϕ hϕ_l2
      (hf_star.trans (coe_minNormTargetVec_ae_eq H hϕ hϕ_l2 w_star).symm)⟩

/-- **Bounded domain along a stationary Markov trajectory (`learning_guarantees.tex:105-113`)**:
under `KRRMarkovAssumptions`, `KRRFeatureAssumptions`, and well-specifiedness
`oneStepTarget P resp =ᵐ[π] ⇑w_star`, every step $Y_{t+1}$ satisfies
$|\mathrm{resp}(Y_{t+1})| \le \kappa \|w_\star\| + M$ almost surely. -/
theorem ae_abs_resp_eval_succ_le {Ω : Type*} [MeasurableSpace Ω] {P : Kernel X X}
    [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π] {resp : X → ℝ} {M sigma : ℝ}
    (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {w_star : H} (hw_star : oneStepTarget P resp =ᵐ[π] ⇑w_star)
    {μ : Measure Ω} {Y : ℕ → Ω → X} (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw π P) μ)
    (t : ℕ) :
    ∀ᵐ ω ∂μ, |resp (Y (t + 1) ω)| ≤ κ * ‖w_star‖ + M := by
  let S : Set X := {x | |resp x| ≤ κ * ‖w_star‖ + M}
  have hS : MeasurableSet S :=
    measurableSet_le (continuous_abs.measurable.comp hmarkov.measurable_resp) measurable_const
  have hπ1 : π S = 1 :=
    invariant_measure_abs_resp_le_eq_one hmarkov.invariant hmarkov.measurable_resp
      hfeat.norm_feature_le hw_star hmarkov.ae_abs_innov_le
  have hπ_compl : π Sᶜ = 0 := (prob_compl_eq_zero_iff hS).mpr hπ1
  rw [ae_iff]
  have hpre : (fun ω ↦ Y (t + 1) ω) ⁻¹' Sᶜ =
      (fun ω n ↦ Y n ω) ⁻¹' ((fun η : ℕ → X ↦ η (t + 1)) ⁻¹' Sᶜ) := rfl
  change μ ((fun ω ↦ Y (t + 1) ω) ⁻¹' Sᶜ) = 0
  rw [hpre, ← Measure.map_apply_of_aemeasurable hY.aemeasurable
      (hS.compl.preimage (measurable_pi_apply (t + 1))),
    hY.map_eq, ← Measure.map_apply (measurable_pi_apply (t + 1)) hS.compl,
    Measure.markovChainLaw_map_eval, hmarkov.invariant.pow_comp, hπ_compl]

end StructuralNotes

/-! ### 2. Stability term concentration (`eq:delta-lambda-bound`, `eq:t-lower-bound`) -/

section StabilityTerm

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]

/-- **Preconditioned covariance MMD relaxation (`error_bounds_proof.tex:124-137`)**:
Hilbert-scale contraction for `covFeature H` transfers to uniform geometric MMD relaxation of the
preconditioned covariance feature `precondCovFeature H π lam` with scale
$\kappa^{2(1-\alpha)} \kappa_\alpha / \lambda$ and rate $\rho_\alpha$. -/
theorem isUniformMMDRelaxed_precondCovFeature {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {lam : ℝ} (hlam : 0 < lam) :
    IsUniformMMDRelaxed P π (precondCovFeature H π lam)
      (κ ^ (2 * (1 - α)) * κ_α / lam) ρ_α := by
  obtain ⟨R, hcomp, hcon⟩ := hfeat.exists_hilbertScaleContracted
  have hcov_bdd : ∀ x : X, ‖covFeature H x‖ ≤ κ ^ 2 := fun x ↦ by
    rw [norm_covFeature]
    exact pow_le_pow_left₀ (norm_nonneg _) (hfeat.norm_feature_le x) 2
  have hrel_cov := hcon.isUniformMMDRelaxed_feature hπ hfeat.alpha_pos hfeat.alpha_le_one hcomp
    (sq_nonneg κ) (stronglyMeasurable_covFeature H hfeat.stronglyMeasurable_feature) hcov_bdd
  have hrpow_eq : (κ ^ 2) ^ (1 - α) = κ ^ (2 * (1 - α)) := by
    rw [← Real.rpow_natCast κ 2, ← Real.rpow_mul hfeat.kappa_nonneg, Nat.cast_two]
  rw [hrpow_eq] at hrel_cov
  obtain ⟨hC, hρ₀, hρ₁, hint_pow, hint_π, hmmd⟩ := hrel_cov
  have hcov : (RKHS.covOp H π).IsPositive :=
    isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le
  refine IsUniformMMDRelaxed.of_norm_le
    (stronglyMeasurable_precondCovFeature H π lam hfeat.stronglyMeasurable_feature)
    (norm_precondCovFeature_le H hcov hlam hfeat.norm_feature_le)
    (div_nonneg hC hlam.le) hρ₀ hρ₁ fun n x ↦ ?_
  calc mmd (precondCovFeature H π lam) ((P ^ n) x) π
      ≤ lam⁻¹ * mmd (covFeature H) ((P ^ n) x) π :=
        mmd_precondCovFeature_le H hcov hlam (hint_pow n x) hint_π
    _ ≤ lam⁻¹ * (κ ^ (2 * (1 - α)) * κ_α * ρ_α ^ n) :=
        mul_le_mul_of_nonneg_left (hmmd n x) (inv_nonneg.mpr hlam.le)
    _ = (κ ^ (2 * (1 - α)) * κ_α / lam) * ρ_α ^ n := by ring

/-- **Preconditioned covariance fluctuation tail bound (`eq:delta-lambda-bound`)**:
for any stationary trajectory with positive spectral gap and Hilbert-scale feature assumptions,
$\|\Delta_\lambda\|_{\mathcal{L}_2(\mathcal{H})} \le
2 \sqrt{\frac{\kappa^2 \mathcal{N}(\lambda) \tau_{\mathrm{rel}} \log(4 / \delta)}{\lambda T}} +
\frac{12 B_\alpha \sqrt{\tau_{\mathrm{rel}}} \log(4 / \delta)}{(1 - \rho_\alpha) \lambda T}$
with probability at least $1 - \delta$. -/
theorem measureReal_hilbertSchmidtNorm_precondCovFluct_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    {resp : X → ℝ} {M sigma : ℝ} (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw π P) μ)
    {T : ℕ} (hT : 1 ≤ T) {lam δ : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let τ_rel := markovRelaxationTime P hmarkov.invariant
    let effDim := (RKHS.covOp H π).effectiveDim
      (isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le) hlam
    let B_α := κ ^ (2 * (1 - α)) * κ_α
    let L_δ := Real.log (4 / δ)
    μ.real {ω |
      2 * Real.sqrt (κ ^ 2 * effDim * τ_rel * L_δ / (lam * T)) +
          12 * B_α * Real.sqrt τ_rel * L_δ / ((1 - ρ_α) * lam * T) <
        (precondCovFluct H π (fun n ↦ Y n ω) T lam).hilbertSchmidtNorm} ≤ δ := by
  intro τ_rel effDim B_α L_δ
  have hϕ_l2 := memLp_norm_rkhsFeature_of_norm_le (π := π) H
    hfeat.stronglyMeasurable_feature hfeat.norm_feature_le
  have hcov :=
    isPositive_covOp_of_norm_le (π := π) H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le
  have hrel := isUniformMMDRelaxed_precondCovFeature H hmarkov.invariant hfeat hlam
  have hΦ_sm := stronglyMeasurable_precondCovFeature H π lam hfeat.stronglyMeasurable_feature
  have hmmd := measureReal_mmd_empiricalOccupationMeasure_gt_le P hY hmarkov.invariant
    hmarkov.spectralGap hrel hΦ_sm hT hδ0 hδ1
  have hρ₁ : ρ_α < 1 := (isUniformMMDRelaxed_iff.mp hrel).2.2.1
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hL_nonneg : 0 ≤ L_δ := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hτ_nonneg : 0 ≤ τ_rel := (markovRelaxationTime_pos hmarkov.spectralGap).le
  have heff_nonneg : 0 ≤ effDim := ContinuousLinearMap.effectiveDim_nonneg _ hcov hlam
  have hu_le : Real.sqrt (∫ x, ‖precondCovFeature H π lam x‖ ^ 2 ∂π) ≤
      Real.sqrt (κ ^ 2 * effDim / lam) :=
    Real.sqrt_le_sqrt
      (integral_norm_precondCovFeature_sq_le H hfeat.stronglyMeasurable_feature
        hfeat.norm_feature_le hlam)
  have hsqrt_prod :
      Real.sqrt (κ ^ 2 * effDim / lam) * Real.sqrt (τ_rel * L_δ / T) =
        Real.sqrt (κ ^ 2 * effDim * τ_rel * L_δ / (lam * T)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have hrem_eq :
      12 * mmdRelaxationScale (B_α / lam) ρ_α * Real.sqrt τ_rel * L_δ / T =
        12 * B_α * Real.sqrt τ_rel * L_δ / ((1 - ρ_α) * lam * T) := by
    rw [mmdRelaxationScale_def]
    have h1ρ : 1 - ρ_α ≠ 0 := sub_ne_zero.mpr hρ₁.ne'
    field_simp [h1ρ, hlam.ne', hT_pos.ne']
  refine (measureReal_mono fun ω hω ↦ ?_).trans hmmd
  rw [Set.mem_ofPred_eq] at hω ⊢
  rw [hilbertSchmidtNorm_precondCovFluct_eq_mmd H hfeat.stronglyMeasurable_feature hϕ_l2 hlam]
    at hω
  have hlead :
      2 * Real.sqrt (∫ x, ‖precondCovFeature H π lam x‖ ^ 2 ∂π) * Real.sqrt (τ_rel * L_δ / T) ≤
        2 * Real.sqrt (κ ^ 2 * effDim * τ_rel * L_δ / (lam * T)) := by
    rw [← hsqrt_prod, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_le zero_le_two)
      (Real.sqrt_nonneg _)
  change _ < _ at hω
  linarith [hrem_eq]

/-- Minimum trajectory horizon required by \eqref{eq:t-lower-bound} so that
$\|\Delta_\lambda\| \le \|\Delta_\lambda\|_{\mathcal{L}_2(\mathcal{H})} \le 1 / 2$ with
probability at least $1 - \delta / 2$. -/
def krrSampleLowerBound (κ ρ_α κ_α α τ_rel effDim lam δ : ℝ) : ℝ :=
  let B_α := κ ^ (2 * (1 - α)) * κ_α
  let L_δ := Real.log (8 / δ)
  max (64 * κ ^ 2 * τ_rel * effDim * L_δ / lam)
    (48 * B_α * Real.sqrt τ_rel * L_δ / ((1 - ρ_α) * lam))

theorem krrSampleLowerBound_def (κ ρ_α κ_α α τ_rel effDim lam δ : ℝ) :
    krrSampleLowerBound κ ρ_α κ_α α τ_rel effDim lam δ =
      max (64 * κ ^ 2 * τ_rel * effDim * Real.log (8 / δ) / lam)
        (48 * (κ ^ (2 * (1 - α)) * κ_α) * Real.sqrt τ_rel * Real.log (8 / δ) /
          ((1 - ρ_α) * lam)) := by rfl

theorem krrSampleLowerBound_nonneg {κ ρ_α κ_α α τ_rel effDim lam δ : ℝ}
    (hτ : 0 ≤ τ_rel) (heff : 0 ≤ effDim) (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ krrSampleLowerBound κ ρ_α κ_α α τ_rel effDim lam δ := by
  have hL : 0 ≤ Real.log (8 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  exact le_max_of_le_left (by positivity)

/-- **Stability event probability bound (`error_bounds_proof.tex:276-286`)**: under the sample-size
condition `krrSampleLowerBound ... ≤ T`, the instability event `{ω | 1 / 2 < ‖Δ_λ‖}` has
probability at most `δ / 2`. -/
theorem measureReal_norm_precondCovFluct_gt_half_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    {resp : X → ℝ} {M sigma : ℝ} (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw π P) μ)
    {T : ℕ} (hT : 1 ≤ T) {lam δ : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT_lb :
      krrSampleLowerBound κ ρ_α κ_α α (markovRelaxationTime P hmarkov.invariant)
          ((RKHS.covOp H π).effectiveDim
            (isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le)
            hlam)
          lam δ ≤
        (T : ℝ)) :
    μ.real {ω | 1 / 2 < ‖precondCovFluct H π (fun n ↦ Y n ω) T lam‖} ≤ δ / 2 := by
  have hϕ_l2 := memLp_norm_rkhsFeature_of_norm_le (π := π) H
    hfeat.stronglyMeasurable_feature hfeat.norm_feature_le
  have hhs := measureReal_hilbertSchmidtNorm_precondCovFluct_gt_le H hmarkov hfeat hY hT hlam
    (by linarith : 0 < δ / 2) (by linarith : δ / 2 < 1)
  have hlog : Real.log (4 / (δ / 2)) = Real.log (8 / δ) := by congr 1; ring
  rw [hlog] at hhs
  set τ_rel := markovRelaxationTime P hmarkov.invariant
  set hcov := RKHS.isPositive_covOp H (integrable_kerFun_comp_eval H
    hfeat.stronglyMeasurable_feature hϕ_l2)
  set effDim := (RKHS.covOp H π).effectiveDim hcov hlam
  set B_α := κ ^ (2 * (1 - α)) * κ_α
  set L_δ := Real.log (8 / δ)
  have hrel := isUniformMMDRelaxed_precondCovFeature H hmarkov.invariant hfeat hlam
  have hρ₁ : ρ_α < 1 := (isUniformMMDRelaxed_iff.mp hrel).2.2.1
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have h1ρ_pos : 0 < 1 - ρ_α := sub_pos.mpr hρ₁
  have hlb1 : 64 * κ ^ 2 * τ_rel * effDim * L_δ / lam ≤ (T : ℝ) :=
    (le_max_left _ _).trans hT_lb
  have hlb2 : 48 * B_α * Real.sqrt τ_rel * L_δ / ((1 - ρ_α) * lam) ≤ (T : ℝ) :=
    (le_max_right _ _).trans hT_lb
  have hlead_le : 2 * Real.sqrt (κ ^ 2 * effDim * τ_rel * L_δ / (lam * T)) ≤ 1 / 4 := by
    have hden : 0 < lam * (T : ℝ) := mul_pos hlam hT_pos
    have hmul : κ ^ 2 * effDim * τ_rel * L_δ / (lam * (T : ℝ)) ≤ 1 / 64 := by
      rw [div_le_div_iff₀ hden (by norm_num)]
      have h64 : 64 * κ ^ 2 * τ_rel * effDim * L_δ ≤ lam * (T : ℝ) := by
        simpa only [mul_comm (T : ℝ) lam] using (div_le_iff₀ hlam).mp hlb1
      linarith
    have hsqrt : Real.sqrt (κ ^ 2 * effDim * τ_rel * L_δ / (lam * (T : ℝ))) ≤ 1 / 8 :=
      (Real.sqrt_le_sqrt hmul).trans_eq (by
        rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    linarith
  have hrem_le : 12 * B_α * Real.sqrt τ_rel * L_δ / ((1 - ρ_α) * lam * T) ≤ 1 / 4 := by
    have hden : 0 < (1 - ρ_α) * lam * (T : ℝ) := by positivity
    rw [div_le_div_iff₀ hden (by norm_num)]
    have h48 : 48 * B_α * Real.sqrt τ_rel * L_δ ≤ (1 - ρ_α) * lam * (T : ℝ) := by
      have h' := (div_le_iff₀ (mul_pos h1ρ_pos hlam)).mp hlb2
      linarith [show (T : ℝ) * ((1 - ρ_α) * lam) = (1 - ρ_α) * lam * (T : ℝ) by ring]
    linarith
  refine (measureReal_mono fun ω hω ↦ ?_).trans hhs
  rw [Set.mem_ofPred_eq] at hω ⊢
  have hnorm_le := norm_precondCovFluct_le_hilbertSchmidtNorm H hfeat.stronglyMeasurable_feature
    hϕ_l2 hlam (fun n ↦ Y n ω) T
  change _ < _
  linarith

end StabilityTerm

/-! ### 3. Martingale-difference stochastic term (`eq:g-lambda-sum-bound`, `eq:t3-bound`) -/

section StochasticTerm

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]

/-- Two-step stationary marginal of `markovChainLaw π P`: for any invariant probability measure
`π` and any `k : ℕ`, `(η k, η (k + 1))` has joint law `π ⊗ₘ P`. -/
theorem markovChainLaw_map_pair_succ_invariant {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} [IsProbabilityMeasure π] (hπ : P.Invariant π) (k : ℕ) :
    (markovChainLaw π P).map (fun η : ℕ → X ↦ (η k, η (k + 1))) = π ⊗ₘ P := by
  rw [TauCeti.Probability.markovChainLaw_map_pair_succ, Measure.markovChainLaw_map_eval,
    hπ.pow_comp k]

/-- Pointwise norm bound `‖φ_λ(x)‖ ≤ κ / √λ` for `0 < lam` when `‖φ(x)‖ ≤ κ`. -/
theorem norm_precondFeature_le {π : Measure X} (hcov : (RKHS.covOp H π).IsPositive) {lam : ℝ}
    (hlam : 0 < lam) {κ : ℝ} (hκ : ∀ x : X, ‖rkhsFeature H x‖ ≤ κ) (x : X) :
    ‖precondFeature H π lam x‖ ≤ κ / Real.sqrt lam := by
  rw [precondFeature_def, div_eq_inv_mul]
  refine ((regInvSqrt (RKHS.covOp H π) lam).le_opNorm (rkhsFeature H x)).trans ?_
  have hreg := norm_regInvSqrt_le hcov hlam
  rw [one_div] at hreg
  exact mul_le_mul hreg (hκ x) (norm_nonneg _) (by positivity)

/-- Preconditioned one-step regression martingale difference
$d_k(\eta) := (\mathrm{resp}(\eta_{k+1}) - f_\star(\eta_k))\,\phi_\lambda(\eta_k)$. -/
def precondMartingaleDiff (P : Kernel X X) (π : Measure X) (resp : X → ℝ) (lam : ℝ) (k : ℕ)
    (η : ℕ → X) : H :=
  (resp (η (k + 1)) - oneStepTarget P resp (η k)) • precondFeature H π lam (η k)

theorem precondMartingaleDiff_def (P : Kernel X X) (π : Measure X) (resp : X → ℝ) (lam : ℝ)
    (k : ℕ) :
    precondMartingaleDiff H P π resp lam k = fun η ↦
      (resp (η (k + 1)) - oneStepTarget P resp (η k)) • precondFeature H π lam (η k) := by rfl

@[simp, grind =]
theorem precondMartingaleDiff_apply (P : Kernel X X) (π : Measure X) (resp : X → ℝ) (lam : ℝ)
    (k : ℕ) (η : ℕ → X) :
    precondMartingaleDiff H P π resp lam k η =
      (resp (η (k + 1)) - oneStepTarget P resp (η k)) • precondFeature H π lam (η k) := by rfl

private lemma measurable_oneStepTarget {P : Kernel X X} {resp : X → ℝ}
    (hresp : Measurable resp) : Measurable (oneStepTarget P resp) := by
  rw [oneStepTarget_def]
  exact hresp.stronglyMeasurable.integral_kernel.measurable

theorem stronglyMeasurable_precondMartingaleDiff {P : Kernel X X}
    (π : Measure X) {resp : X → ℝ} (hresp : Measurable resp)
    (hϕ : StronglyMeasurable (rkhsFeature H)) (lam : ℝ) (k : ℕ) :
    StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ X) (k + 1)]
      (precondMartingaleDiff H P π resp lam k) := by
  have hm1 : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ X) (k + 1)]
      (fun η : ℕ → X ↦ η (k + 1)) := Filtration.adapted_piLE (X := fun _ : ℕ ↦ X) (k + 1)
  have hm0 : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ X) (k + 1)]
      (fun η : ℕ → X ↦ η k) :=
    (Filtration.adapted_piLE (X := fun _ : ℕ ↦ X) k).mono
      (Filtration.mono _ (Nat.le_succ k)) le_rfl
  have hf_meas : Measurable (oneStepTarget P resp) := measurable_oneStepTarget hresp
  have hsc : StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ X) (k + 1)]
      (fun η : ℕ → X ↦ resp (η (k + 1)) - oneStepTarget P resp (η k)) :=
    ((hresp.comp hm1).sub (hf_meas.comp hm0)).stronglyMeasurable
  have hvec : StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ X) (k + 1)]
      (fun η : ℕ → X ↦ precondFeature H π lam (η k)) :=
    (stronglyMeasurable_precondFeature H π lam hϕ).comp_measurable hm0
  exact hsc.smul hvec

private lemma ae_compProd_of_forall_ae {P : Kernel X X}
    [IsMarkovKernel P] (ν : Measure X) [IsFiniteMeasure ν] {S : Set (X × X)}
    (hS : MeasurableSet S) (hP : ∀ x : X, ∀ᵐ y ∂(P x), (x, y) ∈ S) :
    ∀ᵐ p ∂(ν ⊗ₘ P), p ∈ S := by
  rw [ae_iff]
  change (ν ⊗ₘ P) Sᶜ = 0
  rw [Measure.compProd_apply hS.compl]
  refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun x ↦ ?_)
  exact ae_iff.mp (hP x)

private lemma ae_abs_innov_markovChainLaw_le {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} [IsProbabilityMeasure π] {resp : X → ℝ} {M sigma : ℝ}
    (hmarkov : KRRMarkovAssumptions P π resp M sigma) (k : ℕ) :
    ∀ᵐ η ∂(markovChainLaw π P), |resp (η (k + 1)) - oneStepTarget P resp (η k)| ≤ M := by
  let S : Set (X × X) := {p | |resp p.2 - oneStepTarget P resp p.1| ≤ M}
  have hf_meas : Measurable (oneStepTarget P resp) :=
    measurable_oneStepTarget hmarkov.measurable_resp
  have hS : MeasurableSet S := measurableSet_le
    (continuous_abs.measurable.comp ((hmarkov.measurable_resp.comp measurable_snd).sub
      (hf_meas.comp measurable_fst))) measurable_const
  have hae_comp : ∀ᵐ p ∂(π ⊗ₘ P), p ∈ S := ae_compProd_of_forall_ae π hS hmarkov.ae_abs_innov_le
  have hpair_meas : Measurable (fun η : ℕ → X ↦ (η k, η (k + 1))) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
  rw [ae_iff]
  have hpre : {η : ℕ → X | ¬ |resp (η (k + 1)) - oneStepTarget P resp (η k)| ≤ M} =
      (fun η : ℕ → X ↦ (η k, η (k + 1))) ⁻¹' Sᶜ := rfl
  rw [hpre, ← Measure.map_apply hpair_meas hS.compl,
    markovChainLaw_map_pair_succ_invariant hmarkov.invariant k]
  exact ae_iff.mp hae_comp

theorem ae_norm_precondMartingaleDiff_le {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} [IsProbabilityMeasure π] {resp : X → ℝ} {M sigma : ℝ}
    (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    ∀ᵐ η ∂(markovChainLaw π P),
      ‖precondMartingaleDiff H P π resp lam k η‖ ≤ κ * M / Real.sqrt lam := by
  have hcov : (RKHS.covOp H π).IsPositive :=
    isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le
  filter_upwards [ae_abs_innov_markovChainLaw_le hmarkov k] with η hη
  rw [precondMartingaleDiff_apply, norm_smul, Real.norm_eq_abs]
  have hφ := norm_precondFeature_le H hcov hlam hfeat.norm_feature_le (η k)
  exact (mul_le_mul hη hφ (norm_nonneg _) hmarkov.M_nonneg).trans_eq (by ring)

private lemma integrable_resp_kernel {P : Kernel X X} [IsMarkovKernel P] {π : Measure X}
    [IsProbabilityMeasure π] {resp : X → ℝ} {M sigma : ℝ}
    (hmarkov : KRRMarkovAssumptions P π resp M sigma) (x : X) :
    Integrable resp (P x) := by
  have hsub : Integrable (fun x' ↦ resp x' - oneStepTarget P resp x) (P x) :=
    Integrable.of_bound (hmarkov.measurable_resp.sub measurable_const).aestronglyMeasurable M
      (by
        filter_upwards [hmarkov.ae_abs_innov_le x] with x' hx'
        simpa [Real.norm_eq_abs] using hx')
  have heq : resp = (fun x' ↦ resp x' - oneStepTarget P resp x) +
      fun _ ↦ oneStepTarget P resp x := by ext x'; simp
  rw [heq]
  exact hsub.add (integrable_const _)

private lemma condExp_shift_pair_markovChainLaw {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {g : X × X → E} (hg_sm : StronglyMeasurable g) {C : ℝ}
    (hg_bdd : ∀ x : X, ∀ᵐ y ∂(P x), ‖g (x, y)‖ ≤ C) (k : ℕ) :
    (markovChainLaw π P)[fun η ↦ g (η k, η (k + 1)) | Filtration.piLE k] =ᵐ[markovChainLaw π P]
      fun η ↦ ∫ y', g (η k, y') ∂(P (η k)) := by
  let S : Set (X × X) := {p | ‖g p‖ ≤ C}
  have hS : MeasurableSet S := measurableSet_le hg_sm.norm.measurable measurable_const
  let f : (ℕ → X) → E := fun z ↦ g (z 0, z 1)
  have hpair : Measurable (fun z : ℕ → X ↦ (z 0, z 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hf_sm : StronglyMeasurable f := hg_sm.comp_measurable hpair
  have hf_bdd_π : ∀ᵐ z ∂(markovChainLaw π P), ‖f z‖ ≤ C := by
    have hae_cp := ae_compProd_of_forall_ae π hS hg_bdd
    rw [ae_iff] at hae_cp ⊢
    have hpre : {z : ℕ → X | ¬ ‖f z‖ ≤ C} = (fun z : ℕ → X ↦ (z 0, z 1)) ⁻¹' Sᶜ := rfl
    rw [hpre, ← Measure.map_apply hpair hS.compl, markovChainLaw_map_pair_succ_invariant hπ 0]
    exact hae_cp
  have hf_int : Integrable f (markovChainLaw ((P ^ k : Kernel X X) ∘ₘ π) P) := by
    rw [hπ.pow_comp k]
    exact Integrable.of_bound hf_sm.aestronglyMeasurable C hf_bdd_π
  have hshift_eq : (fun η : ℕ → X ↦ g (η k, η (k + 1))) = fun η ↦ f ((shift X)^[k] η) := by
    ext η; simp [f, shift_iterate_apply, Nat.add_comm]
  rw [hshift_eq]
  refine (Measure.condExp_shift_iterate_markovChainLaw π P k hf_int).trans (.of_forall fun η ↦ ?_)
  set x := η k
  set μx := markovChainLaw (Measure.dirac x) P
  have hmap_x : μx.map (fun z : ℕ → X ↦ (z 0, z 1)) = (Measure.dirac x) ⊗ₘ P := by
    rw [TauCeti.Probability.markovChainLaw_map_pair_succ,
      TauCeti.Probability.markovChainLaw_map_eval_zero]
  have hg_int_x : Integrable g ((Measure.dirac x) ⊗ₘ P) :=
    Integrable.of_bound hg_sm.aestronglyMeasurable C
      (ae_compProd_of_forall_ae (Measure.dirac x) hS hg_bdd)
  have houter_sm : StronglyMeasurable (fun y ↦ ∫ y', g (y, y') ∂(P y)) :=
    (hg_sm.comp_measurable (measurable_fst.prodMk measurable_snd)).integral_kernel_prod_right'
  calc ∫ z, g (z 0, z 1) ∂μx
      = ∫ p, g p ∂(μx.map (fun z : ℕ → X ↦ (z 0, z 1))) :=
        (integral_map hpair.aemeasurable (hmap_x ▸ hg_int_x.aestronglyMeasurable)).symm
    _ = ∫ p, g p ∂((Measure.dirac x) ⊗ₘ P) := by rw [hmap_x]
    _ = ∫ y, (∫ y', g (y, y') ∂(P y)) ∂(Measure.dirac x) := Measure.integral_compProd hg_int_x
    _ = ∫ y', g (x, y') ∂(P x) := integral_dirac' _ x houter_sm

/-- **Martingale-difference property (`eq:dt-martingale-exp`)**:
$\mathbb{E}[d_k \mid \mathcal{F}_k] = 0$ almost surely under `markovChainLaw π P`. -/
theorem condExp_precondMartingaleDiff {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} [IsProbabilityMeasure π] {resp : X → ℝ} {M sigma : ℝ}
    (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    (markovChainLaw π P)[precondMartingaleDiff H P π resp lam k | Filtration.piLE k]
      =ᵐ[markovChainLaw π P] 0 := by
  have hcov : (RKHS.covOp H π).IsPositive :=
    isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le
  let g : X × X → H := fun p ↦ (resp p.2 - oneStepTarget P resp p.1) • precondFeature H π lam p.1
  have hf_meas : Measurable (oneStepTarget P resp) :=
    measurable_oneStepTarget hmarkov.measurable_resp
  have hg_sm : StronglyMeasurable g :=
    ((hmarkov.measurable_resp.comp measurable_snd).sub
      (hf_meas.comp measurable_fst)).stronglyMeasurable.smul
      ((stronglyMeasurable_precondFeature H π lam hfeat.stronglyMeasurable_feature).comp_measurable
        measurable_fst)
  have hg_bdd : ∀ x : X, ∀ᵐ y ∂(P x), ‖g (x, y)‖ ≤ κ * M / Real.sqrt lam := fun x ↦ by
    filter_upwards [hmarkov.ae_abs_innov_le x] with y hy
    dsimp only [g]
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hy (norm_precondFeature_le H hcov hlam hfeat.norm_feature_le x)
      (norm_nonneg _) hmarkov.M_nonneg).trans_eq (by ring)
  have hcond := condExp_shift_pair_markovChainLaw hmarkov.invariant hg_sm hg_bdd k
  refine hcond.trans (.of_forall fun η ↦ ?_)
  exact integral_sub_oneStepTarget_smul_precondFeature H π lam (η k)
    (integrable_resp_kernel hmarkov (η k))

/-- **Predictable conditional variance bound (`eq:m-t-pre-bound`)**:
$\mathbb{E}[\|d_k\|^2 \mid \mathcal{F}_k] \le \sigma^2 \|\phi_\lambda(\eta_k)\|^2$ a.s. under
`markovChainLaw π P`. -/
theorem condExp_norm_precondMartingaleDiff_sq {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} [IsProbabilityMeasure π] {resp : X → ℝ} {M sigma : ℝ}
    (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    (markovChainLaw π P)[fun η' ↦ ‖precondMartingaleDiff H P π resp lam k η'‖ ^ 2 |
        Filtration.piLE k] ≤ᵐ[markovChainLaw π P]
      fun η ↦ sigma ^ 2 * ‖precondFeature H π lam (η k)‖ ^ 2 := by
  have hcov : (RKHS.covOp H π).IsPositive :=
    isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le
  let g₂ : X × X → ℝ := fun p ↦
    ‖(resp p.2 - oneStepTarget P resp p.1) • precondFeature H π lam p.1‖ ^ 2
  have hf_meas : Measurable (oneStepTarget P resp) :=
    measurable_oneStepTarget hmarkov.measurable_resp
  have hg₂_sm : StronglyMeasurable g₂ :=
    (((hmarkov.measurable_resp.comp measurable_snd).sub
      (hf_meas.comp measurable_fst)).stronglyMeasurable.smul
      ((stronglyMeasurable_precondFeature H π lam hfeat.stronglyMeasurable_feature).comp_measurable
        measurable_fst)).norm.pow 2
  have hg₂_bdd : ∀ x : X, ∀ᵐ y ∂(P x), ‖g₂ (x, y)‖ ≤ (κ * M / Real.sqrt lam) ^ 2 := fun x ↦ by
    filter_upwards [hmarkov.ae_abs_innov_le x] with y hy
    dsimp only [g₂]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hy (norm_precondFeature_le H hcov hlam hfeat.norm_feature_le x)
      (norm_nonneg _) hmarkov.M_nonneg).trans_eq (by ring)
  have hcond := condExp_shift_pair_markovChainLaw hmarkov.invariant hg₂_sm hg₂_bdd k
  refine hcond.le.trans (.of_forall fun η ↦ ?_)
  have hfun : (fun y' : X ↦ g₂ (η k, y')) =
      fun y' ↦ |resp y' - oneStepTarget P resp (η k)| ^ 2 * ‖precondFeature H π lam (η k)‖ ^ 2 := by
    ext y'; dsimp only [g₂]; rw [norm_smul, Real.norm_eq_abs, mul_pow]
  dsimp only
  rw [hfun, integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hmarkov.integral_sq_innov_le (η k)) (sq_nonneg _)

/-- **Jiang–Sun–Fan concentration for $g_\lambda(x) = \|\phi_\lambda(x)\|^2$
(`eq:g-lambda-sum-bound`)**: for any $\delta \in (0, 1)$, with $L_\delta := \log(4 / \delta)$, with
probability at least $1 - \delta / 2$, $\sum_{t=0}^{T-1} \|\phi_\lambda(Y_t)\|^2 \le
T \mathcal{N}(\lambda) + 2\kappa \sqrt{T \mathcal{N}(\lambda) \tau_{\mathrm{rel}} L_\delta /
\lambda} + \frac{10 \tau_{\mathrm{rel}} \kappa^2 L_\delta}{\lambda}$. -/
theorem measureReal_sum_precondFeature_norm_sq_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    {resp : X → ℝ} {M sigma : ℝ} (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw π P) μ)
    {T : ℕ} (hT : 1 ≤ T) {lam δ : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let τ_rel := markovRelaxationTime P hmarkov.invariant
    let effDim := (RKHS.covOp H π).effectiveDim
      (isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le) hlam
    let L_δ := Real.log (4 / δ)
    μ.real {ω |
      (T : ℝ) * effDim + 2 * κ * Real.sqrt (τ_rel * (T : ℝ) * effDim * L_δ / lam) +
          10 * τ_rel * κ ^ 2 * L_δ / lam <
        ∑ t ∈ Finset.range T, ‖precondFeature H π lam (Y t ω)‖ ^ 2} ≤ δ / 2 := by
  intro τ_rel effDim L_δ
  have hϕ_l2 := memLp_norm_rkhsFeature_of_norm_le (π := π) H
    hfeat.stronglyMeasurable_feature hfeat.norm_feature_le
  have hcov :=
    isPositive_covOp_of_norm_le (π := π) H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le
  have hτ_pos : 0 < τ_rel := markovRelaxationTime_pos hmarkov.spectralGap
  have heff_nonneg : 0 ≤ effDim := ContinuousLinearMap.effectiveDim_nonneg _ hcov hlam
  have hL_nonneg : 0 ≤ L_δ := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  rcases eq_or_lt_of_le hfeat.kappa_nonneg with hκ0 | hκ_pos
  · have hfeat0 : ∀ x : X, rkhsFeature H x = 0 := fun x ↦
      norm_le_zero_iff.mp (hκ0 ▸ hfeat.norm_feature_le x)
    have hpre0 : ∀ x : X, precondFeature H π lam x = 0 := fun x ↦ by
      rw [precondFeature_def, hfeat0 x, map_zero]
    have hempty : {ω : Ω |
        (T : ℝ) * effDim + 2 * κ * Real.sqrt (τ_rel * (T : ℝ) * effDim * L_δ / lam) +
            10 * τ_rel * κ ^ 2 * L_δ / lam <
          ∑ t ∈ Finset.range T, ‖precondFeature H π lam (Y t ω)‖ ^ 2} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      simp_rw [hpre0, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
      rw [← hκ0]; positivity
    rw [hempty, measureReal_empty]; linarith
  · let g : X → ℝ := fun x ↦ ‖precondFeature H π lam x‖ ^ 2
    let f : ℕ → X → ℝ := fun _ x ↦ g x - effDim
    let c : ℝ := κ ^ 2 / lam
    have hc_pos : 0 < c := by positivity
    have hg_sm : StronglyMeasurable g :=
      (stronglyMeasurable_precondFeature H π lam hfeat.stronglyMeasurable_feature).norm.pow 2
    have hg_bdd : ∀ x : X, 0 ≤ g x ∧ g x ≤ c := fun x ↦ by
      refine ⟨sq_nonneg _, ?_⟩
      change ‖precondFeature H π lam x‖ ^ 2 ≤ κ ^ 2 / lam
      rw [← norm_precondCovFeature H π lam x]
      exact norm_precondCovFeature_le H hcov hlam hfeat.norm_feature_le x
    have hg_int_eq : ∫ x, g x ∂π = effDim :=
      (integral_norm_precondCovFeature_eq_effectiveDim H hfeat.stronglyMeasurable_feature hϕ_l2
        hlam).2
    have heff_le_c : effDim ≤ c := by
      rw [← hg_int_eq]
      have hg_int : Integrable g π :=
        Integrable.of_bound hg_sm.aestronglyMeasurable c
          (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hg_bdd x).1]; exact (hg_bdd x).2)
      exact (integral_mono hg_int (integrable_const c) fun x ↦ (hg_bdd x).2).trans_eq (by simp)
    have hf_meas : ∀ t < T, Measurable (f t) := fun _ _ ↦ hg_sm.measurable.sub measurable_const
    have hf_mean : ∀ t < T, ∫ x, f t x ∂π = 0 := fun _ _ ↦ by
      dsimp only [f]
      have hg_int : Integrable g π :=
        Integrable.of_bound hg_sm.aestronglyMeasurable c
          (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hg_bdd x).1]; exact (hg_bdd x).2)
      rw [integral_sub hg_int (integrable_const effDim), hg_int_eq, integral_const,
        probReal_univ, one_smul, sub_self]
    have hf_bdd : ∀ t < T, ∀ x, |f t x| ≤ c := fun _ _ x ↦ by
      dsimp only [f]; rw [abs_le]
      exact ⟨by linarith [(hg_bdd x).1], by linarith [(hg_bdd x).2]⟩
    have hJiang := measureReal_sum_gt_quantile_le_jiangBernstein_stationary P hY hmarkov.invariant
      hmarkov.spectralGap hT hc_pos hf_meas hf_mean hf_bdd (by linarith : 0 < δ / 2)
      (by linarith : δ / 2 < 1)
    set ρ := markovSpectralRadius P hmarkov.invariant
    have hρ0 : 0 ≤ ρ := markovSpectralRadius_nonneg P hmarkov.invariant
    have hα1_le : jiangAlpha1 ρ ≤ 2 * τ_rel := by
      rw [jiangAlpha1_def, show τ_rel = (1 - ρ)⁻¹ from markovRelaxationTime_def P hmarkov.invariant,
        div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by linarith [hmarkov.spectralGap]) hτ_pos.le
    have hα2_le : jiangAlpha2 ρ ≤ 5 * τ_rel := by
      rw [show τ_rel = (1 - ρ)⁻¹ from markovRelaxationTime_def P hmarkov.invariant]
      by_cases h0 : ρ = 0
      · rw [h0, jiangAlpha2_zero]; norm_num
      · rw [jiangAlpha2_of_ne_zero h0, div_eq_mul_inv]
    have hσ_le : (∑ _t ∈ Finset.range T, ∫ x, f 0 x ^ 2 ∂π) / (T : ℝ) ≤ κ ^ 2 * effDim / lam := by
      have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hT_pos.ne']
      have hg_mem : MemLp g 2 π :=
        MemLp.of_bound hg_sm.aestronglyMeasurable c
          (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hg_bdd x).1]; exact (hg_bdd x).2)
      have hcent : ∫ x, (g x - effDim) ^ 2 ∂π ≤ ∫ x, g x ^ 2 ∂π := by
        have h := integral_norm_sub_meanEmbedding_sq_le (H := ℝ) hg_mem
        simpa only [meanEmbedding_def, hg_int_eq, Real.norm_eq_abs, sq_abs] using h
      refine hcent.trans ?_
      have hsq_eq : (fun x ↦ g x ^ 2) = fun x ↦ ‖precondCovFeature H π lam x‖ ^ 2 := by
        ext x; dsimp only [g]; rw [norm_precondCovFeature]
      rw [hsq_eq]
      exact integral_norm_precondCovFeature_sq_le H hfeat.stronglyMeasurable_feature
        hfeat.norm_feature_le hlam
    have hL_le : Real.log (1 / (δ / 2)) ≤ L_δ :=
      Real.log_le_log (by positivity) (by rw [div_le_div_iff₀ (by positivity) hδ0]; linarith)
    have hlog_nn : 0 ≤ Real.log (1 / (δ / 2)) :=
      Real.log_nonneg (by rw [one_le_div (by linarith : 0 < δ / 2)]; linarith)
    refine (measureReal_mono fun ω hω ↦ ?_).trans hJiang
    rw [Set.mem_ofPred_eq] at hω ⊢
    have hsum_f : ∑ t ∈ Finset.range T, f t (Y t ω) =
        (∑ t ∈ Finset.range T, g (Y t ω)) - (T : ℝ) * effDim := by
      dsimp only [f]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hlead :
        Real.sqrt (2 * (T : ℝ) * jiangAlpha1 ρ *
            ((∑ t ∈ Finset.range T, ∫ x, f t x ^ 2 ∂π) / (T : ℝ)) * Real.log (1 / (δ / 2))) ≤
          2 * κ * Real.sqrt (τ_rel * (T : ℝ) * effDim * L_δ / lam) := by
      have h2κ : 2 * κ * Real.sqrt (τ_rel * (T : ℝ) * effDim * L_δ / lam) =
          Real.sqrt (4 * κ ^ 2 * τ_rel * (T : ℝ) * effDim * L_δ / lam) := by
        rw [show (2 * κ : ℝ) = Real.sqrt (4 * κ ^ 2) from by
          rw [show 4 * κ ^ 2 = (2 * κ) ^ 2 by ring, Real.sqrt_sq (by positivity)],
          ← Real.sqrt_mul (by positivity)]
        congr 1; ring
      rw [h2κ]
      refine Real.sqrt_le_sqrt ?_
      have hσ_eq : (∑ t ∈ Finset.range T, ∫ x, f t x ^ 2 ∂π) / (T : ℝ) =
          (∑ _t ∈ Finset.range T, ∫ x, f 0 x ^ 2 ∂π) / (T : ℝ) := rfl
      rw [hσ_eq]
      have h1 : 2 * (T : ℝ) * jiangAlpha1 ρ ≤ 2 * (T : ℝ) * (2 * τ_rel) :=
        mul_le_mul_of_nonneg_left hα1_le (by positivity)
      have hσ_nn : 0 ≤ (∑ _t ∈ Finset.range T, ∫ x, f 0 x ^ 2 ∂π) / (T : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (Nat.cast_nonneg T)
      have h2 := mul_le_mul h1 hσ_le hσ_nn (by positivity)
      have h3 := mul_le_mul h2 hL_le hlog_nn (by positivity)
      exact h3.trans_eq (by ring)
    have hrem : 2 * jiangAlpha2 ρ * c * Real.log (1 / (δ / 2)) ≤
        10 * τ_rel * κ ^ 2 * L_δ / lam := by
      have h1 : 2 * jiangAlpha2 ρ * c ≤ 2 * (5 * τ_rel) * c :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα2_le zero_le_two) hc_pos.le
      have h2 := mul_le_mul h1 hL_le hlog_nn (by positivity)
      exact h2.trans_eq (by dsimp only [c]; ring)
    rw [hsum_f]
    change _ < _ at hω ⊢
    linarith

/-- Explicit stochastic error quantile bound appearing in \eqref{eq:t3-bound} at confidence
level `L_delta`. -/
def krrStochasticErrorBound (sigma kappa tau_rel effDim lam M L_delta : ℝ) (T : ℕ) : ℝ :=
  sigma * Real.sqrt (2 * effDim * L_delta / T) +
    2 * sigma * (kappa ^ 2 * tau_rel * effDim / lam) ^ (1 / 4 : ℝ) *
      L_delta ^ (3 / 4 : ℝ) / (T : ℝ) ^ (3 / 4 : ℝ) +
    2 * Real.sqrt (5 * tau_rel) * sigma * kappa * L_delta / (Real.sqrt lam * T) +
    2 * kappa * M * L_delta / (3 * Real.sqrt lam * T)

theorem krrStochasticErrorBound_def (sigma kappa tau_rel effDim lam M L_delta : ℝ) (T : ℕ) :
    krrStochasticErrorBound sigma kappa tau_rel effDim lam M L_delta T =
      sigma * Real.sqrt (2 * effDim * L_delta / T) +
        2 * sigma * (kappa ^ 2 * tau_rel * effDim / lam) ^ (1 / 4 : ℝ) *
          L_delta ^ (3 / 4 : ℝ) / (T : ℝ) ^ (3 / 4 : ℝ) +
        2 * Real.sqrt (5 * tau_rel) * sigma * kappa * L_delta / (Real.sqrt lam * T) +
        2 * kappa * M * L_delta / (3 * Real.sqrt lam * T) := by rfl

theorem krrStochasticErrorBound_nonneg {sigma kappa tau_rel effDim lam M L_delta : ℝ}
    (hsigma : 0 ≤ sigma) (hκ : 0 ≤ kappa) (hτ : 0 ≤ tau_rel) (heff : 0 ≤ effDim)
    (hlam : 0 < lam) (hM : 0 ≤ M) (hL : 0 ≤ L_delta) (T : ℕ) :
    0 ≤ krrStochasticErrorBound sigma kappa tau_rel effDim lam M L_delta T := by
  dsimp only [krrStochasticErrorBound]
  positivity

private lemma sqrt_add_three_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : a + b + c ≤ Real.sqrt a ^ 2 + Real.sqrt b ^ 2 + Real.sqrt c ^ 2 := by
    rw [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sqrt_nonneg c]

private lemma measurable_norm_precondEmpiricalResidual (π : Measure X) {resp : X → ℝ}
    (hresp : Measurable resp) (hϕ : StronglyMeasurable (rkhsFeature H))
    (T : ℕ) (lam : ℝ) (w_star : H) :
    Measurable fun η : ℕ → X ↦
      ‖regInvSqrt (RKHS.covOp H π) lam
        (trajEmpiricalRHS H η resp T - trajEmpiricalCov H η T w_star)‖ := by
  have heq : (fun η : ℕ → X ↦ ‖regInvSqrt (RKHS.covOp H π) lam
        (trajEmpiricalRHS H η resp T - trajEmpiricalCov H η T w_star)‖) =
      fun η ↦ ‖(T : ℝ)⁻¹ • ∑ t ∈ Finset.range T,
        (resp (η (t + 1)) - w_star (η t)) • precondFeature H π lam (η t)‖ := by
    ext η; rw [regInvSqrt_trajEmpiricalRHS_sub_trajEmpiricalCov]
  rw [heq]
  have hw_meas : Measurable (⇑w_star : X → ℝ) := by
    have hev : (⇑w_star : X → ℝ) = fun x ↦ (innerSL ℝ w_star) (rkhsFeature H x) :=
      funext fun x ↦ (inner_rkhsFeature_right w_star x).symm
    exact hev ▸ ((innerSL ℝ w_star).continuous.comp_stronglyMeasurable hϕ).measurable
  have hterm_sm : ∀ t : ℕ, StronglyMeasurable fun η : ℕ → X ↦
      (resp (η (t + 1)) - w_star (η t)) • precondFeature H π lam (η t) := fun t ↦
    ((hresp.comp (measurable_pi_apply (t + 1))).sub
      (hw_meas.comp (measurable_pi_apply t))).stronglyMeasurable.smul
      ((stronglyMeasurable_precondFeature H π lam hϕ).comp_measurable (measurable_pi_apply t))
  have hsum_sm : StronglyMeasurable fun η : ℕ → X ↦ ∑ t ∈ Finset.range T,
      (resp (η (t + 1)) - w_star (η t)) • precondFeature H π lam (η t) := by
    have hfn : (fun η : ℕ → X ↦ ∑ t ∈ Finset.range T,
        (resp (η (t + 1)) - w_star (η t)) • precondFeature H π lam (η t)) =
        ∑ t ∈ Finset.range T, fun η : ℕ → X ↦
          (resp (η (t + 1)) - w_star (η t)) • precondFeature H π lam (η t) := by ext η; simp
    rw [hfn]
    exact Finset.stronglyMeasurable_sum _ fun t _ ↦ hterm_sm t
  exact (hsum_sm.const_smul (T : ℝ)⁻¹).norm.measurable

/-- **Stochastic residual concentration (`eq:t3-bound`)**: for any stationary Markov trajectory
with `δ ∈ (0, 1)` and `L_δ = Real.log (4 / δ)`,
$\|\Sigma_\lambda^{-1/2}(\hat{h} - \hat{\Sigma} w_\star)\|_{\mathcal{H}} \le
\mathrm{krrStochasticErrorBound}\,\sigma\,\kappa\,\tau_{\mathrm{rel}}\,\mathcal{N}(\lambda)\,
\lambda\,M\,L_\delta\,T$ with probability at least `1 - δ`. -/
theorem measureReal_norm_precondEmpiricalResidual_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    {resp : X → ℝ} {M sigma : ℝ} (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {w_star : H} (hw_star : oneStepTarget P resp =ᵐ[π] ⇑w_star)
    {μ : Measure Ω} {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw π P) μ)
    {T : ℕ} (hT : 1 ≤ T) {lam δ : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let τ_rel := markovRelaxationTime P hmarkov.invariant
    let effDim := (RKHS.covOp H π).effectiveDim
      (isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le) hlam
    let L_δ := Real.log (4 / δ)
    μ.real {ω |
      krrStochasticErrorBound sigma κ τ_rel effDim lam M L_δ T <
        ‖regInvSqrt (RKHS.covOp H π) lam
          (trajEmpiricalRHS H (fun n ↦ Y n ω) resp T -
            trajEmpiricalCov H (fun n ↦ Y n ω) T w_star)‖} ≤ δ := by
  intro τ_rel effDim L_δ
  have hcov :=
    isPositive_covOp_of_norm_le (π := π) H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le
  let B := krrStochasticErrorBound sigma κ τ_rel effDim lam M L_δ T
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hL_pos : 0 < L_δ := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hτ_pos : 0 < τ_rel := markovRelaxationTime_pos hmarkov.spectralGap
  have hσ_nn : 0 ≤ sigma := hmarkov.sigma_nonneg
  have hκ_nn : 0 ≤ κ := hfeat.kappa_nonneg
  have hM_nn : 0 ≤ M := hmarkov.M_nonneg
  have heff_nonneg : 0 ≤ effDim := ContinuousLinearMap.effectiveDim_nonneg _ hcov hlam
  have hB_nonneg : 0 ≤ B := krrStochasticErrorBound_nonneg hσ_nn hκ_nn hτ_pos.le heff_nonneg hlam
    hM_nn hL_pos.le T
  let P_law : Measure (ℕ → X) := markovChainLaw π P
  have hres_meas := measurable_norm_precondEmpiricalResidual H π hmarkov.measurable_resp
    hfeat.stronglyMeasurable_feature T lam w_star
  have hprob_eq : μ.real {ω | B < ‖regInvSqrt (RKHS.covOp H π) lam
        (trajEmpiricalRHS H (fun n ↦ Y n ω) resp T -
          trajEmpiricalCov H (fun n ↦ Y n ω) T w_star)‖} =
      P_law.real {η | B < ‖regInvSqrt (RKHS.covOp H π) lam
        (trajEmpiricalRHS H η resp T - trajEmpiricalCov H η T w_star)‖} := by
    let E : Set (ℕ → X) := {η | B < ‖regInvSqrt (RKHS.covOp H π) lam
      (trajEmpiricalRHS H η resp T - trajEmpiricalCov H η T w_star)‖}
    have hE : MeasurableSet E := measurableSet_Ioi.preimage hres_meas
    have hpre : {ω | B < ‖regInvSqrt (RKHS.covOp H π) lam
        (trajEmpiricalRHS H (fun n ↦ Y n ω) resp T -
          trajEmpiricalCov H (fun n ↦ Y n ω) T w_star)‖} =
        (fun ω n ↦ Y n ω) ⁻¹' E := rfl
    rw [hpre, measureReal_def, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hY.aemeasurable hE, hY.map_eq]
  rw [hprob_eq]
  let Q_T : ℝ := (T : ℝ) * effDim + 2 * κ * Real.sqrt (τ_rel * (T : ℝ) * effDim * L_δ / lam) +
    10 * τ_rel * κ ^ 2 * L_δ / lam
  let V_T : ℝ := sigma ^ 2 * Q_T
  have hQT_nonneg : 0 ≤ Q_T := by dsimp only [Q_T]; positivity
  have hVT_nonneg : 0 ≤ V_T := by dsimp only [V_T]; positivity
  let R_lam : ℝ := κ * M / Real.sqrt lam
  have hR_nonneg : 0 ≤ R_lam := by dsimp only [R_lam]; positivity
  have hLaw_id : HasLaw (fun (η : ℕ → X) n ↦ η n) (markovChainLaw π P) P_law :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hJiang :=
    measureReal_sum_precondFeature_norm_sq_gt_le H hmarkov hfeat hLaw_id hT hlam hδ0 hδ1
  let d : ℕ → (ℕ → X) → H := precondMartingaleDiff H P π resp lam
  have hPB := measureReal_norm_sum_gt_and_quadVar_le_pinelisBernstein (μ := P_law)
    (ℱ := Filtration.piLE) (T := T) (R := R_lam) (V := V_T) (δ := δ / 2) (d := d)
    (fun k _ ↦ stronglyMeasurable_precondMartingaleDiff H π hmarkov.measurable_resp
      hfeat.stronglyMeasurable_feature lam k)
    hR_nonneg
    (fun k _ ↦ ae_norm_precondMartingaleDiff_le H hmarkov hfeat hlam k)
    (fun k _ ↦ condExp_precondMartingaleDiff H hmarkov hfeat hlam k)
    hVT_nonneg (by linarith : 0 < δ / 2) (by linarith : δ / 2 < 1)
  rw [show (2 : ℝ) / (δ / 2) = 4 / δ by ring] at hPB
  have hQV_ae : ∀ᵐ η ∂P_law,
      ∑ k ∈ Finset.range T, P_law[fun η' ↦ ‖d k η'‖ ^ 2 | Filtration.piLE k] η ≤
        sigma ^ 2 * ∑ k ∈ Finset.range T, ‖precondFeature H π lam (η k)‖ ^ 2 := by
    have hball := (ae_ball_iff (Finset.range T).countable_toSet).mpr
      fun k _ ↦ condExp_norm_precondMartingaleDiff_sq H hmarkov hfeat hlam k
    filter_upwards [hball] with η hη
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ hη k hk
  have hres_ae : ∀ᵐ η ∂P_law,
      ‖regInvSqrt (RKHS.covOp H π) lam
        (trajEmpiricalRHS H η resp T - trajEmpiricalCov H η T w_star)‖ =
      (T : ℝ)⁻¹ * ‖∑ k ∈ Finset.range T, d k η‖ := by
    have hball : ∀ᵐ η ∂P_law, ∀ k ∈ Finset.range T, oneStepTarget P resp (η k) = w_star (η k) := by
      refine (ae_ball_iff (Finset.range T).countable_toSet).mpr fun k _ ↦ ?_
      have hmap : P_law.map (fun η : ℕ → X ↦ η k) = π := by
        rw [Measure.markovChainLaw_map_eval, hmarkov.invariant.pow_comp]
      exact ae_of_ae_map (measurable_pi_apply k).aemeasurable (hmap ▸ hw_star)
    filter_upwards [hball] with η hη
    rw [regInvSqrt_trajEmpiricalRHS_sub_trajEmpiricalCov, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    congr 2
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp only [d]; rw [precondMartingaleDiff_apply, hη k hk]
  have hPB_le : (Real.sqrt (2 * V_T * L_δ) + 2 * R_lam * L_δ / 3) / T ≤ B := by
    have h2VL : 2 * V_T * L_δ =
        2 * (T : ℝ) * sigma ^ 2 * effDim * L_δ +
          4 * sigma ^ 2 * κ * Real.sqrt (τ_rel * (T : ℝ) * effDim * L_δ / lam) * L_δ +
          20 * sigma ^ 2 * τ_rel * κ ^ 2 * L_δ ^ 2 / lam := by
      dsimp only [V_T, Q_T]; ring
    have hsqrt_le : Real.sqrt (2 * V_T * L_δ) ≤
        Real.sqrt (2 * (T : ℝ) * sigma ^ 2 * effDim * L_δ) +
          Real.sqrt (4 * sigma ^ 2 * κ * Real.sqrt (τ_rel * (T : ℝ) * effDim * L_δ / lam) * L_δ) +
          Real.sqrt (20 * sigma ^ 2 * τ_rel * κ ^ 2 * L_δ ^ 2 / lam) := by
      rw [h2VL]
      exact sqrt_add_three_le (by positivity) (by positivity) (by positivity)
    have ht1 : Real.sqrt (2 * (T : ℝ) * sigma ^ 2 * effDim * L_δ) / T =
        sigma * Real.sqrt (2 * effDim * L_δ / T) := by
      have hsq_eq : (Real.sqrt (2 * (T : ℝ) * sigma ^ 2 * effDim * L_δ) / T) ^ 2 =
          (sigma * Real.sqrt (2 * effDim * L_δ / T)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hT_pos.ne']
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq_eq
    have ht2 :
        Real.sqrt (4 * sigma ^ 2 * κ * Real.sqrt (τ_rel * (T : ℝ) * effDim * L_δ / lam) * L_δ) /
            T =
          2 * sigma * (κ ^ 2 * τ_rel * effDim / lam) ^ (1 / 4 : ℝ) *
            L_δ ^ (3 / 4 : ℝ) / (T : ℝ) ^ (3 / 4 : ℝ) := by
      by_cases hκ0 : κ = 0
      · simp [hκ0]
      · have hκ_pos : 0 < κ := lt_of_le_of_ne hκ_nn (Ne.symm hκ0)
        have h_inner : κ * Real.sqrt (τ_rel * (T : ℝ) * effDim * L_δ / lam) =
            Real.sqrt (κ ^ 2 * τ_rel * effDim / lam) * Real.sqrt T * Real.sqrt L_δ := by
          calc κ * Real.sqrt (τ_rel * (T : ℝ) * effDim * L_δ / lam)
              = Real.sqrt (κ ^ 2) * Real.sqrt (τ_rel * (T : ℝ) * effDim * L_δ / lam) := by
                rw [Real.sqrt_sq hκ_pos.le]
            _ = Real.sqrt (κ ^ 2 * (τ_rel * (T : ℝ) * effDim * L_δ / lam)) :=
                (Real.sqrt_mul (sq_nonneg κ) _).symm
            _ = Real.sqrt ((κ ^ 2 * τ_rel * effDim / lam) * T * L_δ) := by congr 1; ring
            _ = Real.sqrt (κ ^ 2 * τ_rel * effDim / lam) * Real.sqrt T * Real.sqrt L_δ := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        have h14 : ((κ ^ 2 * τ_rel * effDim / lam) ^ (1 / 4 : ℝ)) ^ 2 =
            Real.sqrt (κ ^ 2 * τ_rel * effDim / lam) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
            show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
        have h34 : (L_δ ^ (3 / 4 : ℝ)) ^ 2 = L_δ * Real.sqrt L_δ := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL_pos.le,
            show (3 / 4 : ℝ) * (2 : ℕ) = 1 + 1 / 2 by norm_num,
            Real.rpow_add hL_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
        have hT34 : ((T : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (T : ℝ) * Real.sqrt T := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hT_pos.le,
            show (3 / 4 : ℝ) * (2 : ℕ) = 1 + 1 / 2 by norm_num,
            Real.rpow_add hT_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
        have hden : (T : ℝ) ^ 2 = ((T : ℝ) * Real.sqrt T) * Real.sqrt T := by
          calc (T : ℝ) ^ 2 = (T : ℝ) * (T : ℝ) := sq (T : ℝ)
            _ = (T : ℝ) * (Real.sqrt T * Real.sqrt T) := by rw [Real.mul_self_sqrt hT_pos.le]
            _ = ((T : ℝ) * Real.sqrt T) * Real.sqrt T := by ring
        have hsq_eq :
            (Real.sqrt (4 * sigma ^ 2 * κ * Real.sqrt (τ_rel * (T : ℝ) * effDim * L_δ / lam) *
                L_δ) / T) ^ 2 =
              (2 * sigma * (κ ^ 2 * τ_rel * effDim / lam) ^ (1 / 4 : ℝ) *
                L_δ ^ (3 / 4 : ℝ) / (T : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by positivity), div_pow, mul_pow, mul_pow, mul_pow,
            h14, h34, hT34]
          calc 4 * sigma ^ 2 * κ * Real.sqrt (τ_rel * (T : ℝ) * effDim * L_δ / lam) * L_δ / T ^ 2
              = 4 * sigma ^ 2 * (κ * Real.sqrt (τ_rel * (T : ℝ) * effDim * L_δ / lam)) *
                  L_δ / T ^ 2 := by ring
            _ = 4 * sigma ^ 2 * (Real.sqrt (κ ^ 2 * τ_rel * effDim / lam) * Real.sqrt T *
                  Real.sqrt L_δ) * L_δ / (((T : ℝ) * Real.sqrt T) * Real.sqrt T) := by
                rw [h_inner, hden]
            _ = (4 * sigma ^ 2 * Real.sqrt (κ ^ 2 * τ_rel * effDim / lam) *
                  (L_δ * Real.sqrt L_δ)) * Real.sqrt T /
                  (((T : ℝ) * Real.sqrt T) * Real.sqrt T) := by ring
            _ = (4 * sigma ^ 2 * Real.sqrt (κ ^ 2 * τ_rel * effDim / lam) *
                  (L_δ * Real.sqrt L_δ)) / ((T : ℝ) * Real.sqrt T) :=
                mul_div_mul_right _ _ (Real.sqrt_pos.mpr hT_pos).ne'
            _ = _ := by ring
        exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq_eq
    have ht3 : Real.sqrt (20 * sigma ^ 2 * τ_rel * κ ^ 2 * L_δ ^ 2 / lam) / T =
        2 * Real.sqrt (5 * τ_rel) * sigma * κ * L_δ / (Real.sqrt lam * T) := by
      have hsq_eq :
          (Real.sqrt (20 * sigma ^ 2 * τ_rel * κ ^ 2 * L_δ ^ 2 / lam) / T) ^ 2 =
            (2 * Real.sqrt (5 * τ_rel) * sigma * κ * L_δ / (Real.sqrt lam * T)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity), div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
          mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hlam.le]
        ring
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq_eq
    have ht4 : (2 * R_lam * L_δ / 3) / T = 2 * κ * M * L_δ / (3 * Real.sqrt lam * T) := by
      dsimp only [R_lam]; ring
    have hdiv_add : (Real.sqrt (2 * V_T * L_δ) + 2 * R_lam * L_δ / 3) / T ≤
        (Real.sqrt (2 * (T : ℝ) * sigma ^ 2 * effDim * L_δ) +
            Real.sqrt (4 * sigma ^ 2 * κ * Real.sqrt (τ_rel * (T : ℝ) * effDim * L_δ / lam) *
              L_δ) +
            Real.sqrt (20 * sigma ^ 2 * τ_rel * κ ^ 2 * L_δ ^ 2 / lam) +
          2 * R_lam * L_δ / 3) / T :=
      div_le_div_of_nonneg_right (add_le_add hsqrt_le le_rfl) hT_pos.le
    refine hdiv_add.trans_eq ?_
    simp only [add_div]
    rw [ht1, ht2, ht3, ht4]
    dsimp only [B, krrStochasticErrorBound]
  have hae_sub :
      ({η : ℕ → X | B < ‖regInvSqrt (RKHS.covOp H π) lam
          (trajEmpiricalRHS H η resp T - trajEmpiricalCov H η T w_star)‖} : Set (ℕ → X)) ≤ᵐ[P_law]
        {η | Real.sqrt (2 * V_T * L_δ) + 2 * R_lam * L_δ / 3 <
            ‖∑ k ∈ Finset.range T, d k η‖ ∧
            ∑ k ∈ Finset.range T, P_law[fun η' ↦ ‖d k η'‖ ^ 2 | Filtration.piLE k] η ≤ V_T} ∪
          {η | Q_T < ∑ t ∈ Finset.range T, ‖precondFeature H π lam (η t)‖ ^ 2} := by
    filter_upwards [hQV_ae, hres_ae] with η hQV hres hB_lt
    rcases le_or_gt (∑ t ∈ Finset.range T, ‖precondFeature H π lam (η t)‖ ^ 2) Q_T with
      hQ_le | hQ_gt
    · left
      refine ⟨?_, hQV.trans (mul_le_mul_of_nonneg_left hQ_le (sq_nonneg sigma))⟩
      rw [hres] at hB_lt
      have hmul : (T : ℝ) * B < ‖∑ k ∈ Finset.range T, d k η‖ := by
        have := mul_lt_mul_of_pos_left hB_lt hT_pos
        rwa [← mul_assoc, mul_inv_cancel₀ hT_pos.ne', one_mul] at this
      have hq_lt : Real.sqrt (2 * V_T * L_δ) + 2 * R_lam * L_δ / 3 ≤ (T : ℝ) * B := by
        have := mul_le_mul_of_nonneg_left hPB_le hT_pos.le
        rwa [mul_div_cancel₀ _ hT_pos.ne'] at this
      linarith
    · exact Or.inr hQ_gt
  have hmono : P_law.real {η | B < ‖regInvSqrt (RKHS.covOp H π) lam
        (trajEmpiricalRHS H η resp T - trajEmpiricalCov H η T w_star)‖} ≤
      P_law.real ({η | Real.sqrt (2 * V_T * L_δ) + 2 * R_lam * L_δ / 3 <
            ‖∑ k ∈ Finset.range T, d k η‖ ∧
            ∑ k ∈ Finset.range T, P_law[fun η' ↦ ‖d k η'‖ ^ 2 | Filtration.piLE k] η ≤ V_T} ∪
          {η | Q_T < ∑ t ∈ Finset.range T, ‖precondFeature H π lam (η t)‖ ^ 2}) :=
    ENNReal.toReal_mono (measure_ne_top P_law _) (measure_mono_ae hae_sub)
  have hunion := hmono.trans (measureReal_union_le _ _)
  linarith

/-- Specialization of `measureReal_norm_precondEmpiricalResidual_gt_le` at confidence level `δ / 2`
with $L_\delta = \log(8 / \delta)$. -/
theorem measureReal_norm_precondEmpiricalResidual_gt_half_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    {resp : X → ℝ} {M sigma : ℝ} (hmarkov : KRRMarkovAssumptions P π resp M sigma)
    {κ α ρ_α κ_α : ℝ} (hfeat : KRRFeatureAssumptions H P π κ α ρ_α κ_α)
    {w_star : H} (hw_star : oneStepTarget P resp =ᵐ[π] ⇑w_star)
    {μ : Measure Ω} {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw π P) μ)
    {T : ℕ} (hT : 1 ≤ T) {lam δ : ℝ} (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let τ_rel := markovRelaxationTime P hmarkov.invariant
    let effDim := (RKHS.covOp H π).effectiveDim
      (isPositive_covOp_of_norm_le H hfeat.stronglyMeasurable_feature hfeat.norm_feature_le) hlam
    let L_δ := Real.log (8 / δ)
    μ.real {ω |
      krrStochasticErrorBound sigma κ τ_rel effDim lam M L_δ T <
        ‖regInvSqrt (RKHS.covOp H π) lam
          (trajEmpiricalRHS H (fun n ↦ Y n ω) resp T -
            trajEmpiricalCov H (fun n ↦ Y n ω) T w_star)‖} ≤ δ / 2 := by
  have h := measureReal_norm_precondEmpiricalResidual_gt_le H hmarkov hfeat hw_star hY hT hlam
    (by linarith : 0 < δ / 2) (by linarith : δ / 2 < 1)
  have hlog : Real.log (4 / (δ / 2)) = Real.log (8 / δ) := by congr 1; ring
  simpa only [hlog] using h

end StochasticTerm

end Papers.arxiv_2610_13916
