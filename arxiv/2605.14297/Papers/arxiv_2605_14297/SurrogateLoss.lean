module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvo, Daniel Russo, Yash Kanoria,
   "Policy Optimization in Hybrid Discrete-Continuous Action Spaces via Mixed Gradients",
   arXiv:2605.14297 (v1), https://arxiv.org/abs/2605.14297. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14297.MixedGradient

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Calculus.Gradient

/-!
# Surrogate Loss (`alg:hpo-loss`) and Purely Continuous Pathwise Special Case

Formalizes the purely continuous (`Unique X`) pathwise gradient special case (Section 2.2, lines
357--365) and the stop-grad surrogate expected loss `HPO_loss` (`\label{alg:hpo-loss}`, lines
418--455), proving that `HPOFull` (`dropCross = false`) recovers the exact mixed policy gradients
wrt both $\phi$ and $\kappa$ at anchor $\theta_0 = (\phi_0, \kappa_0)$, while `HPONoCross`
(`dropCross = true`) retains the discrete score gradient wrt $\phi$ and only the pathwise term
wrt $\kappa$.

## Main declarations

- `Papers.«arxiv-2605.14297».discretePolicyGrad_eq_zero_of_unique`,
  `Papers.«arxiv-2605.14297».crossTermContGrad_eq_zero_of_unique`,
  `Papers.«arxiv-2605.14297».hasGradientAt_objectiveJ_kappa_of_unique`: purely continuous
  (`Unique X`) pathwise special case.
- `Papers.«arxiv-2605.14297».hpoSurrogateExpectedLoss`: `alg:hpo-loss` expected surrogate loss at
  anchor $\theta_0 = (\phi_0, \kappa_0)$ with `dropCross : Bool`.
- `Papers.«arxiv-2605.14297».hasGradientAt_hpoSurrogateExpectedLoss_phi`,
  `Papers.«arxiv-2605.14297».hasGradientAt_hpoSurrogateExpectedLoss_kappa_full`,
  `Papers.«arxiv-2605.14297».hasGradientAt_hpoSurrogateExpectedLoss_kappa_noCross`: exact gradient
  identities at $\theta_0$ for `HPOFull` and `HPONoCross`.

## Source correspondence

Corresponds to `neurips_2026.tex` (`arXiv:2605.14297v1`):
Section 2.2, pathwise gradient estimation (lines 357--365) and Listing `alg:hpo-loss` (lines
418--455).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_14297

open Filter Function InnerProductSpace MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology ENNReal NNReal Papers.arxiv_2605_14297

/-! ### 1. Purely Continuous (`Unique X`) Pathwise Special Case -/

section UniqueDiscrete
variable {Φ K : Type*} {dS p : ℕ} {X : Type*} [Fintype X] [Unique X]
  (P : ParamHybridPolicy Φ K dS p X)

private lemma disc_prob_eq_one_of_unique (πX : DiscretePolicy dS X)
    (s : EuclideanSpace ℝ (Fin dS)) (x : X) : πX.prob s x = 1 := by
  have h1 := πX.prob_sum_one s
  rw [Fintype.sum_unique, Subsingleton.elim default x] at h1
  exact h1

lemma discLogScorePhi_eq_zero_of_unique [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ]
    [CompleteSpace Φ] (φ : Φ) (s : EuclideanSpace ℝ (Fin dS)) (x : X) :
    discLogScorePhi P φ s x = 0 := by
  have h : (fun φ' : Φ ↦ Real.log ((P.disc φ').prob s x)) = Function.const Φ (0 : ℝ) :=
    funext fun φ' ↦ by
      change Real.log ((P.disc φ').prob s x) = 0
      rw [disc_prob_eq_one_of_unique _ s x, Real.log_one]
  rw [discLogScorePhi_apply, h, gradient_const]

lemma trajLogScoreKappa_eq_zero_of_unique {Ξ : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (M : HybridMDP dS p X Ξ) (s₀ : EuclideanSpace ℝ (Fin dS))
    (φ : Φ) (κ : K) (ω : ℕ → X × Ξ) (t : ℕ) :
    trajLogScoreKappa M P φ κ s₀ ω t = 0 := by
  have h : (fun κ' : K ↦ Real.log ((P.disc φ).prob (trajState M (P.cont κ') s₀ ω t) (ω t).1)) =
      Function.const K (0 : ℝ) :=
    funext fun κ' ↦ by
      change Real.log ((P.disc φ).prob (trajState M (P.cont κ') s₀ ω t) (ω t).1) = 0
      rw [disc_prob_eq_one_of_unique _ _ _, Real.log_one]
  rw [trajLogScoreKappa_apply, h, gradient_const]

variable [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {Ξ : Type*} [MeasurableSpace Ξ] (M : HybridMDP dS p X Ξ) (γ : ℝ)
  (s₀ : EuclideanSpace ℝ (Fin dS)) [MeasurableSpace X] [DiscreteMeasurableSpace X]

omit [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] in
/-- When `Unique X`, `discretePolicyGrad` vanishes identically. -/
theorem discretePolicyGrad_eq_zero_of_unique (θ : Φ × K) :
    discretePolicyGrad M P γ s₀ θ = 0 := by
  rw [discretePolicyGrad_def]
  have h0 : (fun ω : ℕ → X × Ξ ↦ ∑' t : ℕ, (γ ^ t * actionValueFn M γ (P.disc θ.1)
      (P.cont θ.2) (trajState M (P.cont θ.2) s₀ ω t) (trajAction M (P.cont θ.2) s₀ ω t)) •
      discLogScorePhi P θ.1 (trajState M (P.cont θ.2) s₀ ω t) (ω t).1) = fun _ ↦ 0 :=
    funext fun ω ↦ by
      simp_rw [discLogScorePhi_eq_zero_of_unique P θ.1 _ _, smul_zero, tsum_zero]
  rw [h0, integral_zero]

omit [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ] in
/-- When `Unique X`, `crossTermContGrad` vanishes identically (Section 2.2, lines 357--365). -/
theorem crossTermContGrad_eq_zero_of_unique (θ : Φ × K) :
    crossTermContGrad M P γ s₀ θ = 0 := by
  rw [crossTermContGrad_def]
  have h0 : (fun ω : ℕ → X × Ξ ↦ ∑' t : ℕ, (γ ^ t * actionValueFn M γ (P.disc θ.1)
      (P.cont θ.2) (trajState M (P.cont θ.2) s₀ ω t) (trajAction M (P.cont θ.2) s₀ ω t)) •
      trajLogScoreKappa M P θ.1 θ.2 s₀ ω t) = fun _ ↦ 0 :=
    funext fun ω ↦ by
      simp_rw [trajLogScoreKappa_eq_zero_of_unique P M s₀ θ.1 θ.2 ω _, smul_zero, tsum_zero]
  rw [h0, integral_zero]

omit [Unique X] in
private lemma measurable_trajCostGradKappa [SeparableSpace K] {U_Φ : Set Φ} {U_K : Set K}
    {φ₀ : Φ} {κ₀ : K} {B_c B_phi B_kappa B_grad_c : ℝ}
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    (t : ℕ) :
    AEStronglyMeasurable (fun ω ↦ trajCostGradKappa M P κ₀ s₀ ω t)
      (hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀) := by
  let μ := hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  have hae_diff : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (fun κ' ↦ trajStepCost M (P.cont κ') s₀ ω t) κ₀ := by
    filter_upwards [ae_prefix_of_ae_noiseLaw M (P.disc φ₀) (P.cont κ₀) s₀ (t + 1)
      (fun x ↦ hReg.ae_regular_kappa t x)] with ω hω
    have hd := (hω φ₀ hReg.mem_U_phi κ₀ hReg.mem_U_kappa).2.1
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun κ' ↦ ?_)
    simp [trajStepCost_apply, prefixState_eq_trajState M (P.cont κ') s₀ ω t (Nat.le_succ t)]
  simpa only [trajCostGradKappa_apply] using aestronglyMeasurable_gradient_of_ae_diff (μ := μ)
    (g := fun ω κ' ↦ trajStepCost M (P.cont κ') s₀ ω t)
    (fun κ' ↦ (measurable_trajStepCost M (P.cont κ') t).comp
      ((measurable_const (a := s₀)).prodMk measurable_id)) hae_diff

omit [Unique X] in
private lemma tsum_stagePWKappa_eq_local [SeparableSpace K] {U_Φ : Set Φ} {U_K : Set K}
    {φ₀ : Φ} {κ₀ : K} {B_c B_phi B_kappa B_grad_c : ℝ}
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c) :
    (∑' t : ℕ, γ ^ t • stagePWKappa M P s₀ t φ₀ κ₀) =
      pathwiseContGrad M P γ s₀ (φ₀, κ₀) := by
  let μ := hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  let F : ℕ → (ℕ → X × Ξ) → K := fun t ω ↦ γ ^ t • trajCostGradKappa M P κ₀ s₀ ω t
  have hF_bd : ∀ t : ℕ, ∀ᵐ ω ∂μ, ‖F t ω‖ ≤ γ ^ t * B_grad_c := fun t ↦ by
    filter_upwards [ae_prefix_of_ae_noiseLaw M (P.disc φ₀) (P.cont κ₀) s₀ (t + 1)
      (fun x ↦ hReg.ae_regular_kappa t x)] with ω hω
    have hb := (hω φ₀ hReg.mem_U_phi κ₀ hReg.mem_U_kappa).2.2
    have heq : (fun κ' ↦ trajStepCost M (P.cont κ') s₀ ω t) = fun κ' ↦ M.cost
        (prefixState M (P.cont κ') s₀ (fun k : Fin (t + 1) ↦ (ω k.1).1)
          (fun k : Fin (t + 1) ↦ (ω k.1).2) t (Nat.le_succ t))
        ((ω t).1, (P.cont κ').act (prefixState M (P.cont κ') s₀ (fun k : Fin (t + 1) ↦ (ω k.1).1)
          (fun k : Fin (t + 1) ↦ (ω k.1).2) t (Nat.le_succ t)) (ω t).1) (ω t).2 :=
      funext fun κ' ↦ by
        simp [trajStepCost_apply, prefixState_eq_trajState M (P.cont κ') s₀ ω t (Nat.le_succ t)]
    dsimp only [F]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t),
      trajCostGradKappa_apply, TauCeti.norm_gradient_eq_norm_fderiv, heq]
    exact mul_le_mul_of_nonneg_left hb (pow_nonneg hReg.gamma_nonneg t)
  have hF_int : ∀ t : ℕ, Integrable (F t) μ := fun t ↦
    Integrable.of_bound ((measurable_trajCostGradKappa P M γ s₀ hReg t).const_smul (γ ^ t))
      (γ ^ t * B_grad_c) (hF_bd t)
  have hF_sum : Summable (fun t : ℕ ↦ ∫ ω, ‖F t ω‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun t ↦ (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const (γ ^ t * B_grad_c)) (hF_bd t)).trans (by simp [probReal_univ]))
      ((summable_geometric_of_lt_one hReg.gamma_nonneg hReg.gamma_lt_one).mul_right B_grad_c)
  simp_rw [stagePWKappa_def, ← integral_smul]
  rw [show (∑' t : ℕ, ∫ ω, F t ω ∂μ) = ∫ ω, ∑' t : ℕ, F t ω ∂μ from
    MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum, pathwiseContGrad_def]

/-- Purely continuous pathwise policy gradient special case (`Unique X`, lines 357--365):
$\nabla_\kappa J(\phi_0, \kappa_0) = \nabla_\kappa^{\mathrm{PW}} J(\phi_0, \kappa_0)$. -/
theorem hasGradientAt_objectiveJ_kappa_of_unique [SeparableSpace Φ] [SeparableSpace K]
    {U_Φ : Set Φ} {U_K : Set K} {φ₀ : Φ} {κ₀ : K} {B_c B_phi B_kappa B_grad_c : ℝ}
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c) :
    HasGradientAt (fun κ' ↦ P.objectiveJ M γ s₀ (φ₀, κ'))
      (pathwiseContGrad M P γ s₀ (φ₀, κ₀)) κ₀ := by
  let inrL : K →L[ℝ] WithLp 2 (Φ × K) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ Φ K).symm.toContinuousLinearMap.comp (.inr ℝ Φ K)
  have hκ_inj : ∀ κ' : K, HasFDerivAt (fun κ'' ↦ WithLp.toLp 2 (φ₀, κ'')) inrL κ' := fun κ' ↦ by
    rw [show (fun κ'' ↦ WithLp.toLp 2 (φ₀, κ'')) = fun κ'' ↦ WithLp.toLp 2 (φ₀, 0) + inrL κ'' from
      funext fun _ ↦ WithLp.ofLp_injective (p := 2) (by ext <;> simp [inrL])]
    exact inrL.hasFDerivAt.const_add _
  let f : ℕ → K → ℝ := fun t κ' ↦ γ ^ t * stageExpectedCost M (P.disc φ₀) (P.cont κ') s₀ t
  let f' : ℕ → K → StrongDual ℝ K := fun t κ' ↦
    toDual ℝ K (γ ^ t • stagePWKappa M P s₀ t φ₀ κ')
  have hf_diff : ∀ t κ', κ' ∈ U_K → HasFDerivAt (f t) (f' t κ') κ' := fun t κ' hκ' ↦ by
    have hst := (hasFDerivAt_stageExpectedCost_eq hReg t hReg.mem_U_phi hκ').comp κ' (hκ_inj κ')
    have hsc0 : stageCrossKappa M P s₀ t φ₀ κ' = 0 := by
      rw [stageCrossKappa_def]
      have h0 : (fun ω : ℕ → X × Ξ ↦ (trajStepCost M (P.cont κ') s₀ ω t) •
          ∑ u : Fin (t + 1), trajLogScoreKappa M P φ₀ κ' s₀ ω u.1) = fun _ ↦ 0 :=
        funext fun ω ↦ by
          simp_rw [trajLogScoreKappa_eq_zero_of_unique P M s₀ φ₀ κ' ω _, Finset.sum_const_zero,
            smul_zero]
      rw [h0, integral_zero]
    have hsm := hst.const_mul (γ ^ t)
    refine hsm.congr_fderiv ?_
    ext1 w
    have hinr : inrL w = WithLp.toLp 2 ((0 : Φ), w) :=
      WithLp.ofLp_injective (p := 2) (by ext <;> simp [inrL])
    simp only [f', ContinuousLinearMap.comp_apply, smul_apply, toDual_apply_apply, hinr,
      WithLp.prod_inner_apply, inner_zero_right, zero_add, hsc0, inner_smul_left, smul_eq_mul,
      starRingEnd_apply, star_trivial]
  have hf_bd : ∀ t κ', κ' ∈ U_K → ‖f' t κ'‖ ≤ γ ^ t * B_grad_c := fun t κ' hκ' ↦ by
    dsimp only [f']
    rw [(toDual ℝ K).norm_map, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
    exact mul_le_mul_of_nonneg_left (stageGrad_bounds hReg hReg.mem_U_phi hκ' t).2.2
      (pow_nonneg hReg.gamma_nonneg t)
  have hu : Summable (fun t : ℕ ↦ γ ^ t * B_grad_c) :=
    (summable_geometric_of_lt_one hReg.gamma_nonneg hReg.gamma_lt_one).mul_right B_grad_c
  have hf0 : Summable (fun t ↦ f t κ₀) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hReg.gamma_nonneg
      hReg.gamma_lt_one).mul_right B_c) fun t ↦ by
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
      exact mul_le_mul_of_nonneg_left (abs_stageExpectedCost_le hReg.hasBoundedCost _ _ _ _)
        (pow_nonneg hReg.gamma_nonneg t)
  have hts := hasFDerivAt_tsum_of_isPreconnected hu hReg.isOpen_U_kappa hReg.isPreconnected_U_kappa
    hf_diff hf_bd hReg.mem_U_kappa hf0 hReg.mem_U_kappa
  have hobj : (fun κ' ↦ P.objectiveJ M γ s₀ (φ₀, κ')) = fun κ' ↦ ∑' t : ℕ, f t κ' :=
    funext fun κ' ↦ by
      rw [ParamHybridPolicy.objectiveJ_apply]
      exact valueFn_eq_tsum_stageExpectedCost hReg.hasBoundedCost hReg.gamma_nonneg
        hReg.gamma_lt_one _ _ s₀
  rw [← hobj] at hts
  refine hts.congr_fderiv ?_
  let D : K →L[ℝ] StrongDual ℝ K := (toDual ℝ K).toContinuousLinearEquiv.toContinuousLinearMap
  have hs_pw : Summable (fun t : ℕ ↦ γ ^ t • stagePWKappa M P s₀ t φ₀ κ₀) :=
    Summable.of_norm_bounded hu fun t ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
      exact mul_le_mul_of_nonneg_left
        (stageGrad_bounds hReg hReg.mem_U_phi hReg.mem_U_kappa t).2.2
        (pow_nonneg hReg.gamma_nonneg t)
  change ∑' t : ℕ, D (γ ^ t • stagePWKappa M P s₀ t φ₀ κ₀) = D (pathwiseContGrad M P γ s₀ (φ₀, κ₀))
  rw [← D.map_tsum hs_pw, tsum_stagePWKappa_eq_local P M γ s₀ hReg]

end UniqueDiscrete

/-! ### 2. `alg:hpo-loss` Expected Surrogate Loss (`HPOFull` vs `HPONoCross`) -/

section HPOApply
variable {Φ K : Type*} {dS p : ℕ} {X Ξ : Type*} [Fintype X] [MeasurableSpace X]
  [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]

/-- Expected infinite-horizon surrogate loss (`\label{alg:hpo-loss}`, lines 418--455) at
anchor $\theta_0 = (\phi_0, \kappa_0)$ evaluated at parameter $\theta = (\phi, \kappa)$:
$$\mathcal{L}^{\mathrm{HPO}}_{\theta_0}(\theta; \mathrm{dropCross})
= \mathbb{E}_{\theta_0}\!\left[\sum_{t=0}^\infty \gamma^t \Bigl(
  c(s_t(\kappa), (x_t, b_t(\kappa)), \xi_t)
  + Q_{\pi_{\theta_0}}(s_t(\kappa_0), a_t(\kappa_0)) \log \pi^{\mathcal{X}}_\phi(x_t \mid
    s_t(\mathrm{if\ dropCross\ then}\ \kappa_0\ \mathrm{else}\ \kappa))
\Bigr)\right],$$
modeling PyTorch `stop_grad` on the trajectory law $\mathbb{E}_{\theta_0}$, the $Q$/advantage
weight (detaching $-V_{\pi_{\theta_0}}(s_t(\kappa_0))$ adds a zero-expectation score baseline via
`discretePolicyGrad_eq_sub_valueFn` and `crossTermContGrad_eq_sub_valueFn`), and
`s_score = stop_grad(s)` when `dropCross = true`. -/
def hpoSurrogateExpectedLoss (M : HybridMDP dS p X Ξ) (P : ParamHybridPolicy Φ K dS p X)
    (γ : ℝ) (s₀ : EuclideanSpace ℝ (Fin dS)) (θ₀ : Φ × K) (dropCross : Bool)
    (θ : Φ × K) : ℝ :=
  ∫ ω, (∑' t : ℕ, γ ^ t * (trajStepCost M (P.cont θ.2) s₀ ω t +
    actionValueFn M γ (P.disc θ₀.1) (P.cont θ₀.2) (trajState M (P.cont θ₀.2) s₀ ω t)
      (trajAction M (P.cont θ₀.2) s₀ ω t) *
    Real.log ((P.disc θ.1).prob
      (trajState M (P.cont (if dropCross then θ₀.2 else θ.2)) s₀ ω t) (ω t).1)))
    ∂(hybridTrajMeasure M (P.disc θ₀.1) (P.cont θ₀.2) s₀)

lemma hpoSurrogateExpectedLoss_def (M : HybridMDP dS p X Ξ) (P : ParamHybridPolicy Φ K dS p X)
    (γ : ℝ) (s₀ : EuclideanSpace ℝ (Fin dS)) (θ₀ : Φ × K) (dropCross : Bool) (θ : Φ × K) :
    hpoSurrogateExpectedLoss M P γ s₀ θ₀ dropCross θ =
      ∫ ω, (∑' t : ℕ, γ ^ t * (trajStepCost M (P.cont θ.2) s₀ ω t +
        actionValueFn M γ (P.disc θ₀.1) (P.cont θ₀.2) (trajState M (P.cont θ₀.2) s₀ ω t)
          (trajAction M (P.cont θ₀.2) s₀ ω t) *
        Real.log ((P.disc θ.1).prob
          (trajState M (P.cont (if dropCross then θ₀.2 else θ.2)) s₀ ω t) (ω t).1)))
        ∂(hybridTrajMeasure M (P.disc θ₀.1) (P.cont θ₀.2) s₀) := by rfl

@[simp]
lemma hpoSurrogateExpectedLoss_apply (M : HybridMDP dS p X Ξ) (P : ParamHybridPolicy Φ K dS p X)
    (γ : ℝ) (s₀ : EuclideanSpace ℝ (Fin dS)) (θ₀ : Φ × K) (dropCross : Bool) (θ : Φ × K) :
    hpoSurrogateExpectedLoss M P γ s₀ θ₀ dropCross θ =
      ∫ ω, (∑' t : ℕ, γ ^ t * (trajStepCost M (P.cont θ.2) s₀ ω t +
        actionValueFn M γ (P.disc θ₀.1) (P.cont θ₀.2) (trajState M (P.cont θ₀.2) s₀ ω t)
          (trajAction M (P.cont θ₀.2) s₀ ω t) *
        Real.log ((P.disc θ.1).prob
          (trajState M (P.cont (if dropCross then θ₀.2 else θ.2)) s₀ ω t) (ω t).1)))
        ∂(hybridTrajMeasure M (P.disc θ₀.1) (P.cont θ₀.2) s₀) := by rfl

private lemma measurable_log_prob_traj (M : HybridMDP dS p X Ξ) (P : ParamHybridPolicy Φ K dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (φ : Φ) (κ : K) (t : ℕ) :
    Measurable (fun ω : ℕ → X × Ξ ↦
      Real.log ((P.disc φ).prob (trajState M (P.cont κ) s₀ ω t) (ω t).1)) := by
  classical
  have hxt : Measurable (fun ω : ℕ → X × Ξ ↦ (ω t).1) := measurable_fst.comp (measurable_pi_apply t)
  have hst : Measurable (fun ω : ℕ → X × Ξ ↦ trajState M (P.cont κ) s₀ ω t) :=
    (measurable_trajState M (P.cont κ) t).comp ((measurable_const (a := s₀)).prodMk measurable_id)
  rw [show (fun ω : ℕ → X × Ξ ↦
        Real.log ((P.disc φ).prob (trajState M (P.cont κ) s₀ ω t) (ω t).1)) =
      fun ω ↦ ∑ x : X, (if (ω t).1 = x then (1 : ℝ) else 0) *
        Real.log ((P.disc φ).prob (trajState M (P.cont κ) s₀ ω t) x) from
    funext fun _ ↦ by simp]
  exact Finset.measurable_sum Finset.univ fun x _ ↦
    (Measurable.ite (hxt (measurableSet_singleton x)) measurable_const measurable_const).mul
      (((P.disc φ).measurable_prob x |>.comp hst).log)

end HPOApply

private lemma fun_log_prob_traj_eq_prefixState {Φ K : Type*} {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace Ξ] (M : HybridMDP dS p X Ξ) (P : ParamHybridPolicy Φ K dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (φ : Φ) (ω : ℕ → X × Ξ) (t : ℕ) :
    (fun κ'' ↦ Real.log ((P.disc φ).prob (trajState M (P.cont κ'') s₀ ω t) (ω t).1)) =
      fun κ'' ↦ Real.log ((P.disc φ).prob (prefixState M (P.cont κ'') s₀
        (fun k : Fin (t + 1) ↦ (ω k.1).1) (fun k : Fin (t + 1) ↦ (ω k.1).2) t
        (Nat.le_of_lt (Fin.last t).2)) (ω t).1) :=
  funext fun κ'' ↦ by
    rw [prefixState_eq_trajState M (P.cont κ'') s₀ ω t (Nat.le_of_lt (Fin.last t).2)]

private lemma fun_trajStepCost_eq_prefixState {Φ K : Type*} {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace Ξ] (M : HybridMDP dS p X Ξ) (P : ParamHybridPolicy Φ K dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ω : ℕ → X × Ξ) (t : ℕ) :
    (fun κ'' ↦ trajStepCost M (P.cont κ'') s₀ ω t) = fun κ'' ↦ M.cost
      (prefixState M (P.cont κ'') s₀ (fun k : Fin (t + 1) ↦ (ω k.1).1)
        (fun k : Fin (t + 1) ↦ (ω k.1).2) t (Nat.le_succ t))
      ((ω t).1, (P.cont κ'').act (prefixState M (P.cont κ'') s₀
        (fun k : Fin (t + 1) ↦ (ω k.1).1) (fun k : Fin (t + 1) ↦ (ω k.1).2) t
        (Nat.le_succ t)) (ω t).1) (ω t).2 :=
  funext fun κ'' ↦ by
    simp [trajStepCost_apply, prefixState_eq_trajState M (P.cont κ'') s₀ ω t (Nat.le_succ t)]

section SurrogateProofs
variable {Φ K : Type*} [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {dS p : ℕ} {X Ξ : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
  [MeasurableSpace Ξ] {M : HybridMDP dS p X Ξ} {P : ParamHybridPolicy Φ K dS p X} {γ : ℝ}
  {s₀ : EuclideanSpace ℝ (Fin dS)} {U_Φ : Set Φ} {U_K : Set K} {φ₀ : Φ} {κ₀ : K}
  {B_c B_phi B_kappa B_grad_c : ℝ}

private lemma measurable_traj_actionValueFn_loc
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    (t : ℕ) :
    Measurable (fun ω : ℕ → X × Ξ ↦ actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
      (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) := by
  classical
  have hxt : Measurable (fun ω : ℕ → X × Ξ ↦ (ω t).1) := measurable_fst.comp (measurable_pi_apply t)
  have hst : Measurable (fun ω : ℕ → X × Ξ ↦ trajState M (P.cont κ₀) s₀ ω t) :=
    (measurable_trajState M (P.cont κ₀) t).comp ((measurable_const (a := s₀)).prodMk measurable_id)
  rw [show (fun ω : ℕ → X × Ξ ↦ actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
        (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) =
      fun ω ↦ ∑ x : X, (if (ω t).1 = x then (1 : ℝ) else 0) *
        postDiscreteQ M γ (P.disc φ₀) (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t) x from
    funext fun _ ↦ by simp [trajAction_apply, postDiscreteQ_apply]]
  refine Finset.measurable_sum Finset.univ fun x _ ↦ ?_
  have hQ : Measurable (fun s ↦ postDiscreteQ M γ (P.disc φ₀) (P.cont κ₀) s x) := by
    simp_rw [postDiscreteQ_def]
    exact (measurable_actionValueFn hReg.hasBoundedCost hReg.gamma_nonneg hReg.gamma_lt_one
      (P.disc φ₀) (P.cont κ₀) x).comp (measurable_id.prodMk ((P.cont κ₀).measurable_act x))
  exact (Measurable.ite (hxt (measurableSet_singleton x)) measurable_const measurable_const).mul
    (hQ.comp hst)

omit [MeasurableSpace X] [DiscreteMeasurableSpace X] in
private lemma mul_abs_log_le_exp_neg_one
    (πX : DiscretePolicy dS X) (hpos : ∀ s x, 0 < πX.prob s x)
    (s : EuclideanSpace ℝ (Fin dS)) (x : X) :
    πX.prob s x * |Real.log (πX.prob s x)| ≤ Real.exp (-1) := by
  have hp0 : 0 < πX.prob s x := hpos s x
  have hp1 : πX.prob s x ≤ 1 := πX.prob_le_one s x
  have hlog_np : Real.log (πX.prob s x) ≤ 0 := Real.log_nonpos hp0.le hp1
  rw [abs_of_nonpos hlog_np, mul_neg]
  have hm : -Real.log (πX.prob s x) ≤ Real.exp (-1) / πX.prob s x := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-1)) hp0)
    rw [Real.log_div (Real.exp_pos (-1)).ne' hp0.ne', Real.log_exp] at hlog
    linarith
  calc
    -(πX.prob s x * Real.log (πX.prob s x))
      = πX.prob s x * -Real.log (πX.prob s x) := by ring
    _ ≤ πX.prob s x * (Real.exp (-1) / πX.prob s x) :=
        mul_le_mul_of_nonneg_left hm hp0.le
    _ = Real.exp (-1) := mul_div_cancel₀ _ hp0.ne'

omit [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] in
private lemma prefixState_congr_loc (πB : ContPolicy dS p X) {t₁ t₂ : ℕ}
    {x₁ : Fin t₁ → X} {x₂ : Fin t₂ → X} {ξ₁ : Fin t₁ → Ξ} {ξ₂ : Fin t₂ → Ξ} :
    ∀ (u : ℕ) (h₁ : u ≤ t₁) (h₂ : u ≤ t₂),
      (∀ (k : ℕ) (hk₁ : k < t₁) (hk₂ : k < t₂), k < u →
        x₁ ⟨k, hk₁⟩ = x₂ ⟨k, hk₂⟩ ∧ ξ₁ ⟨k, hk₁⟩ = ξ₂ ⟨k, hk₂⟩) →
      prefixState M πB s₀ x₁ ξ₁ u h₁ = prefixState M πB s₀ x₂ ξ₂ u h₂
  | 0, h₁, h₂, _ => by rw [prefixState_zero, prefixState_zero]
  | u + 1, h₁, h₂, hq => by
    have ih := prefixState_congr_loc πB u (Nat.le_of_succ_le h₁) (Nat.le_of_succ_le h₂)
      fun k hk₁ hk₂ hk ↦ hq k hk₁ hk₂ (Nat.lt_succ_of_lt hk)
    have hcur := hq u h₁ h₂ (Nat.lt_succ_self u)
    rw [prefixState_succ, prefixState_succ, ih, hcur.1, hcur.2]

private lemma abs_log_prob_traj_self_integrable_and_le
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    (t : ℕ) :
    Integrable (fun ω ↦ |Real.log ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1)|)
      (hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀) ∧
    ∫ ω, |Real.log ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1)|
      ∂(hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀) ≤
      (Fintype.card X : ℝ) * Real.exp (-1) := by
  let μ := hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  let g : (Fin (t + 1) → X) → (Fin (t + 1) → Ξ) → ℝ := fun x ξ ↦
    |Real.log ((P.disc φ₀).prob (prefixState M (P.cont κ₀) s₀ x ξ t (Nat.le_succ t))
      (x (Fin.last t)))|
  have hcongr : (fun ω : ℕ → X × Ξ ↦ |Real.log ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t)
      (ω t).1)|) = fun ω ↦ g (fun k : Fin (t + 1) ↦ (ω k.1).1)
        (fun k : Fin (t + 1) ↦ (ω k.1).2) :=
    funext fun ω ↦ by simp [g, prefixState_eq_trajState M (P.cont κ₀) s₀ ω t (Nat.le_succ t)]
  have hslice_m : ∀ x : Fin (t + 1) → X, Measurable (fun ξ : Fin (t + 1) → Ξ ↦
      (∏ u : Fin (t + 1), (P.disc φ₀).prob
        (prefixState M (P.cont κ₀) s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) * g x ξ) := fun x ↦
    (Finset.measurable_prod Finset.univ fun u _ ↦ ((P.disc φ₀).measurable_prob (x u)).comp
      ((measurable_prefixState M (P.cont κ₀) x u.1 (Nat.le_of_lt u.2)).comp
        ((measurable_const (a := s₀)).prodMk measurable_id))).mul
      (continuous_abs.measurable.comp ((((P.disc φ₀).measurable_prob (x (Fin.last t))).comp
        ((measurable_prefixState M (P.cont κ₀) x t (Nat.le_succ t)).comp
          ((measurable_const (a := s₀)).prodMk measurable_id))).log))
  have hslice_bd : ∀ (x : Fin (t + 1) → X) (ξ : Fin (t + 1) → Ξ),
      ‖(∏ u : Fin (t + 1), (P.disc φ₀).prob
          (prefixState M (P.cont κ₀) s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) * g x ξ‖ ≤
        (∏ u : Fin t, (P.disc φ₀).prob
          (prefixState M (P.cont κ₀) s₀ (Fin.init x) (Fin.init ξ) u.1 (Nat.le_of_lt u.2))
          (Fin.init x u)) * Real.exp (-1) := fun x ξ ↦ by
    have hp0 : 0 ≤ ∏ u : Fin (t + 1), (P.disc φ₀).prob
        (prefixState M (P.cont κ₀) s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u) :=
      Finset.prod_nonneg fun _ _ ↦ (P.disc φ₀).prob_nonneg _ _
    have hprod_eq : (∏ u : Fin (t + 1), (P.disc φ₀).prob
        (prefixState M (P.cont κ₀) s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) =
        (∏ u : Fin t, (P.disc φ₀).prob
          (prefixState M (P.cont κ₀) s₀ (Fin.init x) (Fin.init ξ) u.1 (Nat.le_of_lt u.2))
          (Fin.init x u)) *
        (P.disc φ₀).prob (prefixState M (P.cont κ₀) s₀ x ξ t (Nat.le_succ t)) (x (Fin.last t)) := by
      rw [Fin.prod_univ_castSucc]; congr 1
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      have hst : prefixState M (P.cont κ₀) s₀ x ξ (u.castSucc : Fin (t + 1)).1
          (Nat.le_of_lt u.castSucc.2) =
          prefixState M (P.cont κ₀) s₀ (Fin.init x) (Fin.init ξ) u.1 (Nat.le_of_lt u.2) :=
        prefixState_congr_loc (P.cont κ₀) u.1 (Nat.le_of_lt u.castSucc.2) (Nat.le_of_lt u.2)
          fun _ _ _ _ ↦ ⟨rfl, rfl⟩
      rw [hst]
      rfl
    have hpre0 : 0 ≤ ∏ u : Fin t, (P.disc φ₀).prob
        (prefixState M (P.cont κ₀) s₀ (Fin.init x) (Fin.init ξ) u.1 (Nat.le_of_lt u.2))
        (Fin.init x u) := Finset.prod_nonneg fun _ _ ↦ (P.disc φ₀).prob_nonneg _ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp0, abs_abs, hprod_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_abs_log_le_exp_neg_one (P.disc φ₀)
      (hReg.prob_pos φ₀ hReg.mem_U_phi) _ _) hpre0
  have hslice_int : ∀ x : Fin (t + 1) → X, Integrable (fun ξ : Fin (t + 1) → Ξ ↦
      (∏ u : Fin (t + 1), (P.disc φ₀).prob
        (prefixState M (P.cont κ₀) s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) • g x ξ)
      (Measure.pi (fun _ : Fin (t + 1) ↦ M.noiseLaw)) := fun x ↦ by
    refine Integrable.of_bound (hslice_m x).aestronglyMeasurable (Real.exp (-1))
      (Eventually.of_forall fun ξ ↦ (hslice_bd x ξ).trans ?_)
    have hpre1 : (∏ u : Fin t, (P.disc φ₀).prob
        (prefixState M (P.cont κ₀) s₀ (Fin.init x) (Fin.init ξ) u.1 (Nat.le_of_lt u.2))
        (Fin.init x u)) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ (P.disc φ₀).prob_nonneg _ _)
        fun _ _ ↦ (P.disc φ₀).prob_le_one _ _
    exact mul_le_of_le_one_left (Real.exp_pos (-1)).le hpre1
  have hint : Integrable (fun ω ↦ |Real.log ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t)
      (ω t).1)|) μ := by
    rw [hcongr]
    exact integrable_hybridTrajMeasure_prefix M (P.disc φ₀) (P.cont κ₀) s₀ (t + 1) hslice_int
  refine ⟨hint, ?_⟩
  rw [hcongr, integral_hybridTrajMeasure_prefix M (P.disc φ₀) (P.cont κ₀) s₀ (t + 1) hslice_int]
  let ν₀ : Measure (Fin t → Ξ) := Measure.pi (fun _ : Fin t ↦ M.noiseLaw)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ Ξ) (Fin.last t)).symm
  have hmp : MeasurePreserving e (M.noiseLaw.prod ν₀)
      (Measure.pi (fun _ : Fin (t + 1) ↦ M.noiseLaw)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ M.noiseLaw) (Fin.last t)).symm
  have he_init : ∀ ξ₀ ξl, Fin.init (e (ξl, ξ₀)) = ξ₀ := fun ξ₀ ξl ↦ by
    ext k; simp [Fin.init, e, MeasurableEquiv.piFinSuccAbove]
  have hpre_int : ∀ x₀ : Fin t → X, Integrable (fun ξ₀ : Fin t → Ξ ↦
      (∏ u : Fin t, (P.disc φ₀).prob (prefixState M (P.cont κ₀) s₀ x₀ ξ₀ u.1 (Nat.le_of_lt u.2))
        (x₀ u)) * Real.exp (-1)) ν₀ := fun x₀ ↦ by
    have hm : Measurable (fun ξ₀ : Fin t → Ξ ↦ (∏ u : Fin t, (P.disc φ₀).prob
        (prefixState M (P.cont κ₀) s₀ x₀ ξ₀ u.1 (Nat.le_of_lt u.2)) (x₀ u)) * Real.exp (-1)) :=
      (Finset.measurable_prod Finset.univ fun u _ ↦ ((P.disc φ₀).measurable_prob (x₀ u)).comp
        ((measurable_prefixState M (P.cont κ₀) x₀ u.1 (Nat.le_of_lt u.2)).comp
          ((measurable_const (a := s₀)).prodMk measurable_id))).mul measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (-1))
      (Eventually.of_forall fun ξ₀ ↦ ?_)
    have h0 : 0 ≤ ∏ u : Fin t, (P.disc φ₀).prob
        (prefixState M (P.cont κ₀) s₀ x₀ ξ₀ u.1 (Nat.le_of_lt u.2)) (x₀ u) :=
      Finset.prod_nonneg fun _ _ ↦ (P.disc φ₀).prob_nonneg _ _
    have h1 : (∏ u : Fin t, (P.disc φ₀).prob
        (prefixState M (P.cont κ₀) s₀ x₀ ξ₀ u.1 (Nat.le_of_lt u.2)) (x₀ u)) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ (P.disc φ₀).prob_nonneg _ _)
        fun _ _ ↦ (P.disc φ₀).prob_le_one _ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, abs_of_pos (Real.exp_pos (-1))]
    exact mul_le_of_le_one_left (Real.exp_pos (-1)).le h1
  have hpre_full : ∀ x : Fin (t + 1) → X, Integrable (fun ξ : Fin (t + 1) → Ξ ↦
      (∏ u : Fin t, (P.disc φ₀).prob (prefixState M (P.cont κ₀) s₀ (Fin.init x) (Fin.init ξ) u.1
        (Nat.le_of_lt u.2)) (Fin.init x u)) * Real.exp (-1))
      (Measure.pi (fun _ : Fin (t + 1) ↦ M.noiseLaw)) := fun x ↦ by
    have hm : Measurable (fun ξ : Fin (t + 1) → Ξ ↦
        (∏ u : Fin t, (P.disc φ₀).prob (prefixState M (P.cont κ₀) s₀ (Fin.init x) (Fin.init ξ)
          u.1 (Nat.le_of_lt u.2)) (Fin.init x u)) * Real.exp (-1)) :=
      (Finset.measurable_prod Finset.univ fun u _ ↦
        ((P.disc φ₀).measurable_prob (Fin.init x u)).comp
          ((measurable_prefixState M (P.cont κ₀) (Fin.init x) u.1 (Nat.le_of_lt u.2)).comp
            ((measurable_const (a := s₀)).prodMk
              (Measurable.of_eval fun k ↦ measurable_pi_apply k.castSucc)))).mul measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (-1))
      (Eventually.of_forall fun ξ ↦ ?_)
    have h0 : 0 ≤ ∏ u : Fin t, (P.disc φ₀).prob
        (prefixState M (P.cont κ₀) s₀ (Fin.init x) (Fin.init ξ) u.1 (Nat.le_of_lt u.2))
        (Fin.init x u) := Finset.prod_nonneg fun _ _ ↦ (P.disc φ₀).prob_nonneg _ _
    have h1 : (∏ u : Fin t, (P.disc φ₀).prob
        (prefixState M (P.cont κ₀) s₀ (Fin.init x) (Fin.init ξ) u.1 (Nat.le_of_lt u.2))
        (Fin.init x u)) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ (P.disc φ₀).prob_nonneg _ _)
        fun _ _ ↦ (P.disc φ₀).prob_le_one _ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, abs_of_pos (Real.exp_pos (-1))]
    exact mul_le_of_le_one_left (Real.exp_pos (-1)).le h1
  have hterm_le : ∀ x : Fin (t + 1) → X, ∫ ξ : Fin (t + 1) → Ξ,
      (∏ u : Fin (t + 1), (P.disc φ₀).prob
        (prefixState M (P.cont κ₀) s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) • g x ξ
      ∂(Measure.pi (fun _ : Fin (t + 1) ↦ M.noiseLaw)) ≤
      ∫ ξ₀ : Fin t → Ξ, (∏ u : Fin t, (P.disc φ₀).prob
        (prefixState M (P.cont κ₀) s₀ (Fin.init x) ξ₀ u.1 (Nat.le_of_lt u.2))
        (Fin.init x u)) * Real.exp (-1) ∂ν₀ := fun x ↦ by
    have hm_le := integral_mono (hslice_int x) (hpre_full x) fun ξ ↦ by
      have h0 : 0 ≤ (∏ u : Fin (t + 1), (P.disc φ₀).prob
          (prefixState M (P.cont κ₀) s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) * g x ξ :=
        mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (P.disc φ₀).prob_nonneg _ _) (abs_nonneg _)
      simpa only [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg h0] using hslice_bd x ξ
    refine hm_le.trans_eq ?_
    rw [← hmp.integral_comp']
    have hint_p : Integrable (fun p : Ξ × (Fin t → Ξ) ↦ (∏ u : Fin t, (P.disc φ₀).prob
        (prefixState M (P.cont κ₀) s₀ (Fin.init x) (Fin.init (e p)) u.1 (Nat.le_of_lt u.2))
        (Fin.init x u)) * Real.exp (-1)) (M.noiseLaw.prod ν₀) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).2 (hpre_full x)
    rw [MeasureTheory.integral_prod_symm _ hint_p]
    refine integral_congr_ae (Eventually.of_forall fun ξ₀ ↦ ?_)
    simp [he_init, integral_const, probReal_univ]
  refine (Finset.sum_le_sum fun x _ ↦ hterm_le x).trans_eq ?_
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (t + 1) ↦ X)), Fintype.sum_prod_type]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.init_snoc]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    ← integral_finsetSum Finset.univ fun x₀ _ ↦ hpre_int x₀]
  have hsum_one : ∫ ξ₀ : Fin t → Ξ, ∑ x₀ : Fin t → X, (∏ u : Fin t, (P.disc φ₀).prob
      (prefixState M (P.cont κ₀) s₀ x₀ ξ₀ u.1 (Nat.le_of_lt u.2)) (x₀ u)) * Real.exp (-1) ∂ν₀ =
      Real.exp (-1) := by
    have hprob_sum : ∀ (t : ℕ) (ξ₀ : Fin t → Ξ),
        (∑ x₀ : Fin t → X, ∏ u : Fin t, (P.disc φ₀).prob
          (prefixState M (P.cont κ₀) s₀ x₀ ξ₀ u.1 (Nat.le_of_lt u.2)) (x₀ u)) = 1 := by
      clear hslice_m hslice_bd hslice_int hint hpre_int hpre_full hterm_le
      intro m
      induction m with
      | zero =>
        intro _
        simp
      | succ n ih =>
        intro ξ₀
        rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ X)), Fintype.sum_prod_type]
        have hsnoc_eq : ∀ p : X × (Fin n → X), Fin.snocEquiv (fun _ : Fin (n + 1) ↦ X) p =
            Fin.snoc (α := fun _ ↦ X) p.2 p.1 := fun _ ↦ rfl
        simp_rw [hsnoc_eq]
        rw [Finset.sum_comm]
        have hstep : ∀ (x₀ : Fin n → X) (xl : X),
            (∏ u : Fin (n + 1), (P.disc φ₀).prob (prefixState M (P.cont κ₀) s₀
              (Fin.snoc (α := fun _ ↦ X) x₀ xl) ξ₀ u.1 (Nat.le_of_lt u.2))
              (Fin.snoc (α := fun _ ↦ X) x₀ xl u)) =
            (∏ u : Fin n, (P.disc φ₀).prob (prefixState M (P.cont κ₀) s₀ x₀ (Fin.init ξ₀) u.1
              (Nat.le_of_lt u.2)) (x₀ u)) *
            (P.disc φ₀).prob (prefixState M (P.cont κ₀) s₀ x₀ (Fin.init ξ₀) n le_rfl) xl :=
          fun x₀ xl ↦ by
            rw [Fin.prod_univ_castSucc]; congr 1
            · refine Finset.prod_congr rfl fun u _ ↦ ?_
              have h1 : prefixState M (P.cont κ₀) s₀ (Fin.snoc (α := fun _ ↦ X) x₀ xl) ξ₀
                  (u.castSucc : Fin (n + 1)).1 (Nat.le_of_lt u.castSucc.2) =
                  prefixState M (P.cont κ₀) s₀ x₀ (Fin.init ξ₀) u.1 (Nat.le_of_lt u.2) :=
                prefixState_congr_loc (P.cont κ₀) u.1 (Nat.le_of_lt u.castSucc.2)
                  (Nat.le_of_lt u.2) fun k hk₁ hk₂ _ ↦
                    ⟨@Fin.snoc_castSucc n (fun _ ↦ X) xl x₀ ⟨k, hk₂⟩, rfl⟩
              rw [h1]; congr 1; exact @Fin.snoc_castSucc n (fun _ ↦ X) xl x₀ u
            · have h2 : prefixState M (P.cont κ₀) s₀ (Fin.snoc (α := fun _ ↦ X) x₀ xl) ξ₀
                  (Fin.last n).1 (Nat.le_of_lt (Fin.last n).2) =
                  prefixState M (P.cont κ₀) s₀ x₀ (Fin.init ξ₀) n le_rfl :=
                prefixState_congr_loc (P.cont κ₀) n (Nat.le_of_lt (Fin.last n).2) le_rfl
                  fun k hk₁ hk₂ _ ↦ ⟨@Fin.snoc_castSucc n (fun _ ↦ X) xl x₀ ⟨k, hk₂⟩, rfl⟩
              have h2' : (P.disc φ₀).prob (prefixState M (P.cont κ₀) s₀
                  (Fin.snoc (α := fun _ ↦ X) x₀ xl) ξ₀ (Fin.last n).1
                  (Nat.le_of_lt (Fin.last n).2)) (Fin.snoc (α := fun _ ↦ X) x₀ xl (Fin.last n)) =
                  (P.disc φ₀).prob (prefixState M (P.cont κ₀) s₀ x₀ (Fin.init ξ₀) n le_rfl) xl := by
                rw [h2, @Fin.snoc_last n (fun _ ↦ X) xl x₀]
              exact h2'
        simp_rw [hstep, ← Finset.mul_sum, (P.disc φ₀).prob_sum_one, mul_one]
        exact ih (Fin.init ξ₀)
    simp_rw [← Finset.sum_mul, hprob_sum t, one_mul, integral_const, probReal_univ, one_smul]
  rw [hsum_one]

private lemma integrable_log_prob_traj_self
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    (t : ℕ) :
    Integrable (fun ω ↦ Real.log ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1))
      (hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀) :=
  (abs_log_prob_traj_self_integrable_and_le hReg t).1.mono'
    (measurable_log_prob_traj M P s₀ φ₀ κ₀ t).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs])

private lemma log_prob_traj_ball_diff_bound
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    {rΦ : ℝ} (hrΦ : 0 < rΦ) (hballΦ : Metric.ball φ₀ rΦ ⊆ U_Φ)
    {rK : ℝ} (hrK : 0 < rK) (hballK : Metric.ball κ₀ rK ⊆ U_K)
    (t : ℕ) (dropCross : Bool) {φ : Φ} (hφ : φ ∈ Metric.ball φ₀ rΦ)
    {κ : K} (hκ : κ ∈ Metric.ball κ₀ rK) :
    ∀ᵐ ω ∂(hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀),
      |Real.log ((P.disc φ).prob (trajState M (P.cont (if dropCross then κ₀ else κ)) s₀ ω t)
          (ω t).1) -
        Real.log ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1)| ≤
        B_phi * rΦ + B_kappa * rK := by
  let κ' := if dropCross then κ₀ else κ
  have hκ' : κ' ∈ Metric.ball κ₀ rK := by
    by_cases hc : dropCross <;> simp [κ', hc, hκ, Metric.mem_ball_self hrK]
  have hae_reg := ae_prefix_of_ae_noiseLaw M (P.disc φ₀) (P.cont κ₀) s₀ (t + 1)
    (fun x ↦ hReg.ae_regular_kappa t x)
  filter_upwards [hae_reg] with ω hω
  have h1 : |Real.log ((P.disc φ).prob (trajState M (P.cont κ') s₀ ω t) (ω t).1) -
      Real.log ((P.disc φ₀).prob (trajState M (P.cont κ') s₀ ω t) (ω t).1)| ≤ B_phi * rΦ := by
    let s' := trajState M (P.cont κ') s₀ ω t
    have hd : ∀ φ₁ ∈ Metric.ball φ₀ rΦ, DifferentiableAt ℝ
        (fun φ'' ↦ Real.log ((P.disc φ'').prob s' (ω t).1)) φ₁ := fun φ₁ hφ₁ ↦
      (hReg.differentiableAt_prob_phi φ₁ (hballΦ hφ₁) _ _).log
        (hReg.prob_pos φ₁ (hballΦ hφ₁) _ _).ne'
    have hbd : ∀ φ₁ ∈ Metric.ball φ₀ rΦ, ‖fderiv ℝ
        (fun φ'' ↦ Real.log ((P.disc φ'').prob s' (ω t).1)) φ₁‖ ≤ B_phi := fun φ₁ hφ₁ ↦
      hReg.norm_fderiv_log_prob_phi_le φ₁ (hballΦ hφ₁) _ _
    have hmv := (convex_ball φ₀ rΦ).norm_image_sub_le_of_norm_fderiv_le hd hbd
      (Metric.mem_ball_self hrΦ) hφ
    rw [Real.norm_eq_abs, ← dist_eq_norm] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.1 hφ).le hReg.score_phi_nonneg)
  have h2 : |Real.log ((P.disc φ₀).prob (trajState M (P.cont κ') s₀ ω t) (ω t).1) -
      Real.log ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1)| ≤ B_kappa * rK := by
    have hd : ∀ κ₁ ∈ Metric.ball κ₀ rK, DifferentiableAt ℝ
        (fun κ'' ↦ Real.log ((P.disc φ₀).prob (trajState M (P.cont κ'') s₀ ω t) (ω t).1)) κ₁ :=
      fun κ₁ hκ₁ ↦ by
        have hd0 := ((hω φ₀ hReg.mem_U_phi κ₁ (hballK hκ₁)).1 (Fin.last t)).1.comp κ₁
          ((differentiableAt_const φ₀).prodMk differentiableAt_id)
        have hlog := hd0.log (hReg.prob_pos φ₀ hReg.mem_U_phi _ _).ne'
        refine hlog.congr_of_eventuallyEq (Eventually.of_forall fun κ'' ↦ ?_)
        simp only [Function.comp_apply, Fin.val_last,
          prefixState_eq_trajState M (P.cont κ'') s₀ ω t (Nat.le_succ t)]
    have hbd : ∀ κ₁ ∈ Metric.ball κ₀ rK, ‖fderiv ℝ
        (fun κ'' ↦ Real.log ((P.disc φ₀).prob (trajState M (P.cont κ'') s₀ ω t) (ω t).1)) κ₁‖ ≤
        B_kappa := fun κ₁ hκ₁ ↦ by
      rw [fun_log_prob_traj_eq_prefixState]
      exact ((hω φ₀ hReg.mem_U_phi κ₁ (hballK hκ₁)).1 (Fin.last t)).2
    have hmv := (convex_ball κ₀ rK).norm_image_sub_le_of_norm_fderiv_le hd hbd
      (Metric.mem_ball_self hrK) hκ'
    rw [Real.norm_eq_abs, ← dist_eq_norm] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.1 hκ').le hReg.score_kappa_nonneg)
  calc
    |Real.log ((P.disc φ).prob (trajState M (P.cont κ') s₀ ω t) (ω t).1) -
        Real.log ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1)|
      = |(Real.log ((P.disc φ).prob (trajState M (P.cont κ') s₀ ω t) (ω t).1) -
          Real.log ((P.disc φ₀).prob (trajState M (P.cont κ') s₀ ω t) (ω t).1)) +
         (Real.log ((P.disc φ₀).prob (trajState M (P.cont κ') s₀ ω t) (ω t).1) -
          Real.log ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1))| := by
        ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma integrable_log_prob_traj_ball
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    {rΦ : ℝ} (hrΦ : 0 < rΦ) (hballΦ : Metric.ball φ₀ rΦ ⊆ U_Φ)
    {rK : ℝ} (hrK : 0 < rK) (hballK : Metric.ball κ₀ rK ⊆ U_K)
    (t : ℕ) (dropCross : Bool) {φ : Φ} (hφ : φ ∈ Metric.ball φ₀ rΦ)
    {κ : K} (hκ : κ ∈ Metric.ball κ₀ rK) :
    Integrable (fun ω ↦ Real.log ((P.disc φ).prob
        (trajState M (P.cont (if dropCross then κ₀ else κ)) s₀ ω t) (ω t).1))
      (hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀) := by
  let μ := hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  let κ' := if dropCross then κ₀ else κ
  have hdiff_diff : Integrable (fun ω ↦ Real.log ((P.disc φ).prob (trajState M (P.cont κ') s₀ ω t)
      (ω t).1) - Real.log ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1)) μ :=
    Integrable.of_bound
      ((measurable_log_prob_traj M P s₀ φ κ' t).sub
        (measurable_log_prob_traj M P s₀ φ₀ κ₀ t)).aestronglyMeasurable
      (B_phi * rΦ + B_kappa * rK)
      (log_prob_traj_ball_diff_bound hReg hrΦ hballΦ hrK hballK t dropCross hφ hκ)
  exact (hdiff_diff.add (integrable_log_prob_traj_self hReg t)).congr
    (Eventually.of_forall fun ω ↦ by simp [Pi.add_apply, κ'])

private lemma hpoStage_integrable
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    {rΦ : ℝ} (hrΦ : 0 < rΦ) (hballΦ : Metric.ball φ₀ rΦ ⊆ U_Φ)
    {rK : ℝ} (hrK : 0 < rK) (hballK : Metric.ball κ₀ rK ⊆ U_K)
    (dropCross : Bool) (t : ℕ) {φ : Φ} (hφ : φ ∈ Metric.ball φ₀ rΦ)
    {κ : K} (hκ : κ ∈ Metric.ball κ₀ rK) :
    Integrable (fun ω ↦ γ ^ t * (trajStepCost M (P.cont κ) s₀ ω t +
      actionValueFn M γ (P.disc φ₀) (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t)
        (trajAction M (P.cont κ₀) s₀ ω t) *
      Real.log ((P.disc φ).prob (trajState M (P.cont (if dropCross then κ₀ else κ)) s₀ ω t)
        (ω t).1))) (hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀) := by
  let μ := hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  have h1 : Integrable (fun ω ↦ trajStepCost M (P.cont κ) s₀ ω t) μ :=
    Integrable.of_bound ((measurable_trajStepCost M (P.cont κ) t).comp
      ((measurable_const (a := s₀)).prodMk measurable_id)).aestronglyMeasurable B_c
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_trajStepCost_le hReg.hasBoundedCost _ _ _ _)
  have hlog := integrable_log_prob_traj_ball hReg hrΦ hballΦ hrK hballK t dropCross hφ hκ
  have hQ_m : AEStronglyMeasurable (fun ω ↦ actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
      (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) μ :=
    (measurable_traj_actionValueFn_loc hReg t).aestronglyMeasurable
  have h2 := hlog.bdd_mul hQ_m (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]
    exact abs_actionValueFn_le hReg.hasBoundedCost hReg.gamma_nonneg hReg.gamma_lt_one _ _ _ _)
  exact (h1.add h2).const_mul (γ ^ t)

private lemma hpoSurrogateExpectedLoss_eq_tsum
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    {rΦ : ℝ} (hrΦ : 0 < rΦ) (hballΦ : Metric.ball φ₀ rΦ ⊆ U_Φ)
    {rK : ℝ} (hrK : 0 < rK) (hballK : Metric.ball κ₀ rK ⊆ U_K)
    (dropCross : Bool) {φ : Φ} (hφ : φ ∈ Metric.ball φ₀ rΦ)
    {κ : K} (hκ : κ ∈ Metric.ball κ₀ rK) :
    hpoSurrogateExpectedLoss M P γ s₀ (φ₀, κ₀) dropCross (φ, κ) =
      ∑' t : ℕ, ∫ ω, γ ^ t * (trajStepCost M (P.cont κ) s₀ ω t +
        actionValueFn M γ (P.disc φ₀) (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t)
          (trajAction M (P.cont κ₀) s₀ ω t) *
        Real.log ((P.disc φ).prob (trajState M (P.cont (if dropCross then κ₀ else κ)) s₀ ω t)
          (ω t).1)) ∂(hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀) := by
  let μ := hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  let κ' := if dropCross then κ₀ else κ
  let f : ℕ → (ℕ → X × Ξ) → ℝ := fun t ω ↦ γ ^ t * (trajStepCost M (P.cont κ) s₀ ω t +
    actionValueFn M γ (P.disc φ₀) (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t)
      (trajAction M (P.cont κ₀) s₀ ω t) *
    Real.log ((P.disc φ).prob (trajState M (P.cont κ') s₀ ω t) (ω t).1))
  have hint : ∀ t : ℕ, Integrable (f t) μ :=
    fun t ↦ hpoStage_integrable hReg hrΦ hballΦ hrK hballK dropCross t hφ hκ
  let C : ℝ := B_c + (B_c / (1 - γ)) * ((Fintype.card X : ℝ) * Real.exp (-1) +
    (B_phi * rΦ + B_kappa * rK))
  have hsum_norm : Summable (fun t : ℕ ↦ ∫ ω, ‖f t ω‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      ((summable_geometric_of_lt_one hReg.gamma_nonneg hReg.gamma_lt_one).mul_right C)
    obtain ⟨habs_int, habs_le⟩ := abs_log_prob_traj_self_integrable_and_le hReg t
    let dom : (ℕ → X × Ξ) → ℝ := fun ω ↦ γ ^ t * (B_c + (B_c / (1 - γ)) *
      (|Real.log ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1)| +
        (B_phi * rΦ + B_kappa * rK)))
    have hdom_int : Integrable dom μ :=
      ((integrable_const B_c).add ((habs_int.add (integrable_const _)).const_mul _)).const_mul _
    have hmono : ∫ ω, ‖f t ω‖ ∂μ ≤ ∫ ω, dom ω ∂μ := by
      refine integral_mono_ae (hint t).norm hdom_int ?_
      filter_upwards [log_prob_traj_ball_diff_bound hReg hrΦ hballΦ hrK hballK t dropCross hφ hκ]
        with ω hω
      dsimp only [f, dom]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
        (abs_trajStepCost_le hReg.hasBoundedCost _ _ _ _) ?_)) (pow_nonneg hReg.gamma_nonneg t)
      rw [abs_mul]
      refine mul_le_mul (abs_actionValueFn_le hReg.hasBoundedCost hReg.gamma_nonneg
        hReg.gamma_lt_one _ _ _ _) ?_ (abs_nonneg _)
        (div_nonneg hReg.hasBoundedCost.nonneg (sub_nonneg.2 hReg.gamma_lt_one.le))
      have htri : |Real.log ((P.disc φ).prob (trajState M (P.cont κ') s₀ ω t) (ω t).1)| ≤
          |Real.log ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1)| +
          |Real.log ((P.disc φ).prob (trajState M (P.cont κ') s₀ ω t) (ω t).1) -
            Real.log ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1)| := by
        simpa [sub_eq_add_neg] using abs_add_le
          (Real.log ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1))
          (Real.log ((P.disc φ).prob (trajState M (P.cont κ') s₀ ω t) (ω t).1) -
            Real.log ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1))
      exact htri.trans (add_le_add_right hω _)
    refine hmono.trans ?_
    have hint_tail : Integrable (fun ω ↦ (B_c / (1 - γ)) *
        (|Real.log ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1)| +
          (B_phi * rΦ + B_kappa * rK))) μ :=
      (habs_int.add (integrable_const _)).const_mul _
    have hdom_eval : ∫ ω, dom ω ∂μ = γ ^ t * (B_c + (B_c / (1 - γ)) *
        (∫ ω, |Real.log ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1)| ∂μ +
          (B_phi * rΦ + B_kappa * rK))) := by
      dsimp only [dom]
      rw [integral_const_mul, integral_add (integrable_const _) hint_tail,
        integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_add habs_int (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [hdom_eval]
    have h_mul : B_c / (1 - γ) * (∫ ω, |Real.log ((P.disc φ₀).prob
        (trajState M (P.cont κ₀) s₀ ω t) (ω t).1)| ∂μ + (B_phi * rΦ + B_kappa * rK)) ≤
        B_c / (1 - γ) * ((Fintype.card X : ℝ) * Real.exp (-1) + (B_phi * rΦ + B_kappa * rK)) :=
      mul_le_mul_of_nonneg_left (add_le_add habs_le le_rfl)
        (div_nonneg hReg.hasBoundedCost.nonneg (sub_nonneg.2 hReg.gamma_lt_one.le))
    have h_inner : B_c + B_c / (1 - γ) * (∫ ω, |Real.log ((P.disc φ₀).prob
        (trajState M (P.cont κ₀) s₀ ω t) (ω t).1)| ∂μ + (B_phi * rΦ + B_kappa * rK)) ≤ C :=
      add_le_add le_rfl h_mul
    exact mul_le_mul_of_nonneg_left h_inner (pow_nonneg hReg.gamma_nonneg t)
  rw [hpoSurrogateExpectedLoss_apply]
  exact (MeasureTheory.integral_tsum_of_summable_integral_norm hint hsum_norm).symm

private lemma hpoStage_kappa_ae_reg
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    (t : ℕ) :
    ∀ᵐ ω ∂(hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀), ∀ κ' ∈ U_K,
      (∀ u : Fin (t + 1), DifferentiableAt ℝ (fun θ' : Φ × K ↦ (P.disc θ'.1).prob
          (prefixState M (P.cont θ'.2) s₀ (fun k ↦ (ω k.1).1) (fun k ↦ (ω k.1).2) u.1
            (Nat.le_of_lt u.2)) (ω u.1).1) (φ₀, κ') ∧
        ‖fderiv ℝ (fun κ'' ↦ Real.log ((P.disc φ₀).prob
          (prefixState M (P.cont κ'') s₀ (fun k ↦ (ω k.1).1) (fun k ↦ (ω k.1).2) u.1
            (Nat.le_of_lt u.2)) (ω u.1).1)) κ'‖ ≤ B_kappa) ∧
      DifferentiableAt ℝ (fun κ'' ↦ M.cost (prefixState M (P.cont κ'') s₀
          (fun k ↦ (ω k.1).1) (fun k ↦ (ω k.1).2) t (Nat.le_succ t))
        ((ω t).1, (P.cont κ'').act (prefixState M (P.cont κ'') s₀
          (fun k ↦ (ω k.1).1) (fun k ↦ (ω k.1).2) t (Nat.le_succ t)) (ω t).1) (ω t).2) κ' ∧
      ‖fderiv ℝ (fun κ'' ↦ M.cost (prefixState M (P.cont κ'') s₀
          (fun k ↦ (ω k.1).1) (fun k ↦ (ω k.1).2) t (Nat.le_succ t))
        ((ω t).1, (P.cont κ'').act (prefixState M (P.cont κ'') s₀
          (fun k ↦ (ω k.1).1) (fun k ↦ (ω k.1).2) t (Nat.le_succ t)) (ω t).1) (ω t).2) κ'‖ ≤
        B_grad_c := by
  filter_upwards [ae_prefix_of_ae_noiseLaw M (P.disc φ₀) (P.cont κ₀) s₀ (t + 1)
    (fun x ↦ hReg.ae_regular_kappa t x)] with ω hω κ' hκ'
  exact hω φ₀ hReg.mem_U_phi κ' hκ'

private lemma hpoStage_self_summable
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    {rΦ : ℝ} (hrΦ : 0 < rΦ) (hballΦ : Metric.ball φ₀ rΦ ⊆ U_Φ)
    {rK : ℝ} (hrK : 0 < rK) (hballK : Metric.ball κ₀ rK ⊆ U_K) :
    Summable (fun t : ℕ ↦ ∫ ω, γ ^ t * (trajStepCost M (P.cont κ₀) s₀ ω t +
        actionValueFn M γ (P.disc φ₀) (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t)
          (trajAction M (P.cont κ₀) s₀ ω t) *
        Real.log ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1))
      ∂(hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀)) := by
  let μ := hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hReg.gamma_nonneg
    hReg.gamma_lt_one).mul_right (B_c + (B_c / (1 - γ)) *
      ((Fintype.card X : ℝ) * Real.exp (-1)))) fun t ↦ ?_
  obtain ⟨habs_int, habs_le⟩ := abs_log_prob_traj_self_integrable_and_le hReg t
  have hint0 := hpoStage_integrable hReg hrΦ hballΦ hrK hballK true t
    (Metric.mem_ball_self hrΦ) (Metric.mem_ball_self hrK)
  have hint' : Integrable (fun ω ↦ γ ^ t * (trajStepCost M (P.cont κ₀) s₀ ω t +
      actionValueFn M γ (P.disc φ₀) (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t)
        (trajAction M (P.cont κ₀) s₀ ω t) *
      Real.log ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1))) μ := by
    simpa using hint0
  have hdom_int : Integrable (fun ω ↦ γ ^ t * (B_c + (B_c / (1 - γ)) *
      |Real.log ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1)|)) μ :=
    ((integrable_const B_c).add (habs_int.const_mul _)).const_mul _
  have hmono : ∫ ω, ‖γ ^ t * (trajStepCost M (P.cont κ₀) s₀ ω t +
      actionValueFn M γ (P.disc φ₀) (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t)
        (trajAction M (P.cont κ₀) s₀ ω t) *
      Real.log ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1))‖ ∂μ ≤
      ∫ ω, γ ^ t * (B_c + (B_c / (1 - γ)) *
      |Real.log ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1)|) ∂μ :=
    integral_mono hint'.norm hdom_int fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
        (abs_trajStepCost_le hReg.hasBoundedCost _ _ _ _) ?_)) (pow_nonneg hReg.gamma_nonneg t)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_actionValueFn_le hReg.hasBoundedCost
        hReg.gamma_nonneg hReg.gamma_lt_one _ _ _ _) (abs_nonneg _)
  have h_inner : B_c + B_c / (1 - γ) * ∫ ω, |Real.log ((P.disc φ₀).prob
      (trajState M (P.cont κ₀) s₀ ω t) (ω t).1)| ∂μ ≤
      B_c + (B_c / (1 - γ)) * ((Fintype.card X : ℝ) * Real.exp (-1)) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left habs_le
      (div_nonneg hReg.hasBoundedCost.nonneg (sub_nonneg.2 hReg.gamma_lt_one.le)))
  refine (norm_integral_le_integral_norm _).trans (hmono.trans ?_)
  rw [integral_const_mul, integral_add (integrable_const _) (habs_int.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left h_inner (pow_nonneg hReg.gamma_nonneg t)

private lemma hasFDerivAt_hpoStage_phi [SeparableSpace Φ]
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    {rΦ : ℝ} (hrΦ : 0 < rΦ) (hballΦ : Metric.ball φ₀ rΦ ⊆ U_Φ)
    (t : ℕ) {φ : Φ} (hφ : φ ∈ Metric.ball φ₀ rΦ) :
    HasFDerivAt (fun φ' ↦ ∫ ω, γ ^ t * (trajStepCost M (P.cont κ₀) s₀ ω t +
        actionValueFn M γ (P.disc φ₀) (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t)
          (trajAction M (P.cont κ₀) s₀ ω t) *
        Real.log ((P.disc φ').prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1))
        ∂(hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀))
      (toDual ℝ Φ (∫ ω, (γ ^ t * actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
        (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) •
        discLogScorePhi P φ (trajState M (P.cont κ₀) s₀ ω t) (ω t).1
        ∂(hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀))) φ := by
  let μ := hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  let F : Φ → (ℕ → X × Ξ) → ℝ := fun φ' ω ↦ γ ^ t * (trajStepCost M (P.cont κ₀) s₀ ω t +
    actionValueFn M γ (P.disc φ₀) (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t)
      (trajAction M (P.cont κ₀) s₀ ω t) *
    Real.log ((P.disc φ').prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1))
  let G : Φ → (ℕ → X × Ξ) → Φ := fun φ' ω ↦ (γ ^ t * actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
    (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) •
    discLogScorePhi P φ' (trajState M (P.cont κ₀) s₀ ω t) (ω t).1
  let D : Φ →L[ℝ] StrongDual ℝ Φ := (toDual ℝ Φ).toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨rK, hrK, hballK⟩ := Metric.isOpen_iff.1 hReg.isOpen_U_kappa κ₀ hReg.mem_U_kappa
  have hF_m : ∀ φ' : Φ, AEStronglyMeasurable (F φ') μ := fun φ' ↦
    ((measurable_const (a := γ ^ t)).mul (((measurable_trajStepCost M (P.cont κ₀) t).comp
      ((measurable_const (a := s₀)).prodMk measurable_id)).add
      ((measurable_traj_actionValueFn_loc hReg t).mul
        (measurable_log_prob_traj M P s₀ φ' κ₀ t)))).aestronglyMeasurable
  have hF_int : Integrable (F φ) μ := by
    have hs := hpoStage_integrable hReg hrΦ hballΦ hrK hballK true t hφ
      (Metric.mem_ball_self hrK)
    simpa [F] using hs
  have hG_m : AEStronglyMeasurable (G φ) μ := by
    have hsc := aestronglyMeasurable_gradient_of_ae_diff (μ := μ)
      (fun φ' ↦ measurable_log_prob_traj M P s₀ φ' κ₀ t)
      (Eventually.of_forall fun ω ↦ (hReg.differentiableAt_prob_phi φ (hballΦ hφ) _ _).log
        (hReg.prob_pos φ (hballΦ hφ) _ _).ne')
    have hQ : AEStronglyMeasurable (fun ω ↦ γ ^ t * actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
        (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) μ :=
      ((measurable_const (a := γ ^ t)).mul
        (measurable_traj_actionValueFn_loc hReg t)).aestronglyMeasurable
    exact hQ.smul (by simpa [discLogScorePhi_apply] using hsc)
  have h_pt : ∀ (ω : ℕ → X × Ξ) (φ' : Φ), φ' ∈ Metric.ball φ₀ rΦ →
      HasFDerivAt (fun φ'' ↦ F φ'' ω) (D (G φ' ω)) φ' ∧
      ‖D (G φ' ω)‖ ≤ γ ^ t * (B_c / (1 - γ) * B_phi) := fun ω φ' hφ' ↦ by
    have hd_log : HasFDerivAt
        (fun φ'' ↦ Real.log ((P.disc φ'').prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1))
        (toDual ℝ Φ (discLogScorePhi P φ' (trajState M (P.cont κ₀) s₀ ω t) (ω t).1)) φ' := by
      have hd := (hReg.differentiableAt_prob_phi φ' (hballΦ hφ')
        (trajState M (P.cont κ₀) s₀ ω t) (ω t).1).log
        (hReg.prob_pos φ' (hballΦ hφ') _ _).ne'
      have hfd := hd.hasFDerivAt
      rw [discLogScorePhi_apply, toDual_gradient]
      exact hfd
    have hd_F : HasFDerivAt (fun φ'' ↦ F φ'' ω)
        ((γ ^ t * actionValueFn M γ (P.disc φ₀) (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t)
          (trajAction M (P.cont κ₀) s₀ ω t)) •
          toDual ℝ Φ (discLogScorePhi P φ' (trajState M (P.cont κ₀) s₀ ω t) (ω t).1)) φ' := by
      dsimp only [F]
      exact (((hd_log.const_mul _).const_add _).const_mul _).congr_fderiv (by
        ext1 v; simp [smul_eq_mul]; ring)
    have hD_eq : (γ ^ t * actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
        (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) •
        toDual ℝ Φ (discLogScorePhi P φ' (trajState M (P.cont κ₀) s₀ ω t) (ω t).1) =
        D (G φ' ω) := by
      simp [D, G, map_smul]
    rw [hD_eq] at hd_F
    refine ⟨hd_F, ?_⟩
    change ‖toDual ℝ Φ (G φ' ω)‖ ≤ _
    rw [(toDual ℝ Φ).norm_map]
    dsimp only [G]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t),
      discLogScorePhi_apply, TauCeti.norm_gradient_eq_norm_fderiv]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_actionValueFn_le hReg.hasBoundedCost
        hReg.gamma_nonneg hReg.gamma_lt_one _ _ _ _) (pow_nonneg hReg.gamma_nonneg t))
      (hReg.norm_fderiv_log_prob_phi_le φ' (hballΦ hφ') _ _) (norm_nonneg _)
      (mul_nonneg (pow_nonneg hReg.gamma_nonneg t)
        (div_nonneg hReg.hasBoundedCost.nonneg (sub_nonneg.2 hReg.gamma_lt_one.le)))).trans_eq
      (by ring)
  have hder := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F)
    (F' := fun φ' ω ↦ D (G φ' ω)) (s := Metric.ball φ₀ rΦ)
    (Metric.isOpen_ball.mem_nhds hφ) (Eventually.of_forall hF_m)
    hF_int (D.continuous.comp_aestronglyMeasurable hG_m)
    (Eventually.of_forall fun ω φ' hφ' ↦ (h_pt ω φ' hφ').2) (integrable_const _)
    (Eventually.of_forall fun ω φ' hφ' ↦ (h_pt ω φ' hφ').1)
  have hG_int : Integrable (G φ) μ := Integrable.of_bound hG_m (γ ^ t * (B_c / (1 - γ) * B_phi))
    (Eventually.of_forall fun ω ↦ by
      have h2 := (h_pt ω φ hφ).2
      change ‖toDual ℝ Φ (G φ ω)‖ ≤ _ at h2
      rwa [(toDual ℝ Φ).norm_map] at h2)
  refine hder.congr_fderiv ?_
  change ∫ ω, D (G φ ω) ∂μ = D (∫ ω, G φ ω ∂μ)
  exact D.integral_comp_comm hG_int

/-- Exact discrete-parameter gradient of the HPO surrogate loss (`\label{alg:hpo-loss}`, lines
418--455) at anchor $\theta_0 = (\phi_0, \kappa_0)$ for both `HPOFull` (`dropCross = false`) and
`HPONoCross` (`dropCross = true`). -/
theorem hasGradientAt_hpoSurrogateExpectedLoss_phi [SeparableSpace Φ]
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    (dropCross : Bool) :
    HasGradientAt (fun φ' ↦ hpoSurrogateExpectedLoss M P γ s₀ (φ₀, κ₀) dropCross (φ', κ₀))
      (discretePolicyGrad M P γ s₀ (φ₀, κ₀)) φ₀ := by
  obtain ⟨rΦ, hrΦ, hballΦ⟩ := Metric.isOpen_iff.1 hReg.isOpen_U_phi φ₀ hReg.mem_U_phi
  obtain ⟨rK, hrK, hballK⟩ := Metric.isOpen_iff.1 hReg.isOpen_U_kappa κ₀ hReg.mem_U_kappa
  let μ := hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  let f : ℕ → Φ → ℝ := fun t φ' ↦ ∫ ω, γ ^ t * (trajStepCost M (P.cont κ₀) s₀ ω t +
    actionValueFn M γ (P.disc φ₀) (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t)
      (trajAction M (P.cont κ₀) s₀ ω t) *
    Real.log ((P.disc φ').prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1)) ∂μ
  let gvec : ℕ → Φ → Φ := fun t φ' ↦ ∫ ω, (γ ^ t * actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
    (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) •
    discLogScorePhi P φ' (trajState M (P.cont κ₀) s₀ ω t) (ω t).1 ∂μ
  let f' : ℕ → Φ → StrongDual ℝ Φ := fun t φ' ↦ toDual ℝ Φ (gvec t φ')
  have hf_diff : ∀ t φ', φ' ∈ Metric.ball φ₀ rΦ → HasFDerivAt (f t) (f' t φ') φ' :=
    fun t φ' hφ' ↦ hasFDerivAt_hpoStage_phi hReg hrΦ hballΦ t hφ'
  have hg_bd : ∀ t φ', φ' ∈ Metric.ball φ₀ rΦ → ‖gvec t φ'‖ ≤ γ ^ t * (B_c / (1 - γ) * B_phi) :=
    fun t φ' hφ' ↦ by
      dsimp only [gvec]
      refine (norm_integral_le_of_norm_le_const (C := γ ^ t * (B_c / (1 - γ) * B_phi))
        (Eventually.of_forall fun ω ↦ ?_)).trans (by simp)
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t),
        discLogScorePhi_apply, TauCeti.norm_gradient_eq_norm_fderiv]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_actionValueFn_le hReg.hasBoundedCost
          hReg.gamma_nonneg hReg.gamma_lt_one _ _ _ _) (pow_nonneg hReg.gamma_nonneg t))
        (hReg.norm_fderiv_log_prob_phi_le φ' (hballΦ hφ') _ _) (norm_nonneg _)
        (mul_nonneg (pow_nonneg hReg.gamma_nonneg t)
          (div_nonneg hReg.hasBoundedCost.nonneg (sub_nonneg.2 hReg.gamma_lt_one.le)))).trans_eq
        (by ring)
  have hf_bd : ∀ t φ', φ' ∈ Metric.ball φ₀ rΦ → ‖f' t φ'‖ ≤ γ ^ t * (B_c / (1 - γ) * B_phi) :=
    fun t φ' hφ' ↦ by dsimp only [f']; rw [(toDual ℝ Φ).norm_map]; exact hg_bd t φ' hφ'
  have hu : Summable (fun t : ℕ ↦ γ ^ t * (B_c / (1 - γ) * B_phi)) :=
    (summable_geometric_of_lt_one hReg.gamma_nonneg hReg.gamma_lt_one).mul_right _
  have hf0 : Summable (fun t : ℕ ↦ f t φ₀) :=
    hpoStage_self_summable hReg hrΦ hballΦ hrK hballK
  have hts := hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball φ₀ rΦ).isPreconnected hf_diff hf_bd (Metric.mem_ball_self hrΦ) hf0
    (Metric.mem_ball_self hrΦ)
  have hloc : (fun φ' ↦ hpoSurrogateExpectedLoss M P γ s₀ (φ₀, κ₀) dropCross (φ', κ₀)) =ᶠ[𝓝 φ₀]
      fun φ' ↦ ∑' t : ℕ, f t φ' := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrΦ)] with φ' hφ'
    simpa only [f, Bool.cond_eq_ite, ite_self] using hpoSurrogateExpectedLoss_eq_tsum hReg hrΦ
      hballΦ hrK hballK dropCross hφ' (Metric.mem_ball_self hrK)
  have hder : HasFDerivAt
      (fun φ' ↦ hpoSurrogateExpectedLoss M P γ s₀ (φ₀, κ₀) dropCross (φ', κ₀))
      (∑' t : ℕ, f' t φ₀) φ₀ := hts.congr_of_eventuallyEq hloc
  refine hder.congr_fderiv ?_
  let D : Φ →L[ℝ] StrongDual ℝ Φ := (toDual ℝ Φ).toContinuousLinearEquiv.toContinuousLinearMap
  have hsum_g : Summable (fun t : ℕ ↦ gvec t φ₀) :=
    Summable.of_norm_bounded hu fun t ↦ hg_bd t φ₀ (Metric.mem_ball_self hrΦ)
  change ∑' t : ℕ, D (gvec t φ₀) = D (discretePolicyGrad M P γ s₀ (φ₀, κ₀))
  rw [← D.map_tsum hsum_g]
  congr 1
  let Fω : ℕ → (ℕ → X × Ξ) → Φ := fun t ω ↦ (γ ^ t * actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
    (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) •
    discLogScorePhi P φ₀ (trajState M (P.cont κ₀) s₀ ω t) (ω t).1
  have hF_bd : ∀ t : ℕ, ∀ ω, ‖Fω t ω‖ ≤ γ ^ t * (B_c / (1 - γ) * B_phi) := fun t ω ↦ by
    dsimp only [Fω]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t),
      discLogScorePhi_apply, TauCeti.norm_gradient_eq_norm_fderiv]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_actionValueFn_le hReg.hasBoundedCost
        hReg.gamma_nonneg hReg.gamma_lt_one _ _ _ _) (pow_nonneg hReg.gamma_nonneg t))
      (hReg.norm_fderiv_log_prob_phi_le φ₀ hReg.mem_U_phi _ _) (norm_nonneg _)
      (mul_nonneg (pow_nonneg hReg.gamma_nonneg t)
        (div_nonneg hReg.hasBoundedCost.nonneg (sub_nonneg.2 hReg.gamma_lt_one.le)))).trans_eq
      (by ring)
  have hF_int : ∀ t : ℕ, Integrable (Fω t) μ := fun t ↦ by
    have hsc := aestronglyMeasurable_gradient_of_ae_diff (μ := μ)
      (fun φ' ↦ measurable_log_prob_traj M P s₀ φ' κ₀ t)
      (Eventually.of_forall fun ω ↦ (hReg.differentiableAt_prob_phi φ₀ hReg.mem_U_phi _ _).log
        (hReg.prob_pos φ₀ hReg.mem_U_phi _ _).ne')
    have hQ : AEStronglyMeasurable (fun ω ↦ γ ^ t * actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
        (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) μ :=
      ((measurable_const (a := γ ^ t)).mul
        (measurable_traj_actionValueFn_loc hReg t)).aestronglyMeasurable
    exact Integrable.of_bound (hQ.smul (by simpa [discLogScorePhi_apply] using hsc))
      (γ ^ t * (B_c / (1 - γ) * B_phi)) (Eventually.of_forall (hF_bd t))
  have hF_sum : Summable (fun t : ℕ ↦ ∫ ω, ‖Fω t ω‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun t ↦ (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const (γ ^ t * (B_c / (1 - γ) * B_phi)))
        (Eventually.of_forall (hF_bd t))).trans (by simp [probReal_univ])) hu
  have hg_eq : (fun t : ℕ ↦ gvec t φ₀) = fun t ↦ ∫ ω, Fω t ω ∂μ := rfl
  rw [hg_eq]
  exact (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum).trans
    (discretePolicyGrad_def M P γ s₀ (φ₀, κ₀)).symm

private lemma hasFDerivAt_hpoStage_kappa [SeparableSpace K]
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    {rK : ℝ} (hrK : 0 < rK) (hballK : Metric.ball κ₀ rK ⊆ U_K)
    (dropCross : Bool) (t : ℕ) {κ : K} (hκ : κ ∈ Metric.ball κ₀ rK) :
    HasFDerivAt (fun κ' ↦ ∫ ω, γ ^ t * (trajStepCost M (P.cont κ') s₀ ω t +
        actionValueFn M γ (P.disc φ₀) (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t)
          (trajAction M (P.cont κ₀) s₀ ω t) *
        Real.log ((P.disc φ₀).prob (trajState M (P.cont (if dropCross then κ₀ else κ')) s₀ ω t)
          (ω t).1)) ∂(hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀))
      (toDual ℝ K (∫ ω, (γ ^ t • trajCostGradKappa M P κ s₀ ω t +
        (if dropCross then 0 else (γ ^ t * actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
          (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) •
          trajLogScoreKappa M P φ₀ κ s₀ ω t))
        ∂(hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀))) κ := by
  let μ := hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  let F : K → (ℕ → X × Ξ) → ℝ := fun κ' ω ↦ γ ^ t * (trajStepCost M (P.cont κ') s₀ ω t +
    actionValueFn M γ (P.disc φ₀) (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t)
      (trajAction M (P.cont κ₀) s₀ ω t) *
    Real.log ((P.disc φ₀).prob (trajState M (P.cont (if dropCross then κ₀ else κ')) s₀ ω t)
      (ω t).1))
  let G : K → (ℕ → X × Ξ) → K := fun κ' ω ↦ γ ^ t • trajCostGradKappa M P κ' s₀ ω t +
    (if dropCross then 0 else (γ ^ t * actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
      (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) •
      trajLogScoreKappa M P φ₀ κ' s₀ ω t)
  let D : K →L[ℝ] StrongDual ℝ K := (toDual ℝ K).toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨rΦ, hrΦ, hballΦ⟩ := Metric.isOpen_iff.1 hReg.isOpen_U_phi φ₀ hReg.mem_U_phi
  have hF_m : ∀ κ' : K, AEStronglyMeasurable (F κ') μ := fun κ' ↦
    ((measurable_const (a := γ ^ t)).mul (((measurable_trajStepCost M (P.cont κ') t).comp
      ((measurable_const (a := s₀)).prodMk measurable_id)).add
      ((measurable_traj_actionValueFn_loc hReg t).mul (measurable_log_prob_traj M P s₀ φ₀
        (if dropCross then κ₀ else κ') t)))).aestronglyMeasurable
  have hF_int : Integrable (F κ) μ :=
    hpoStage_integrable hReg hrΦ hballΦ hrK hballK dropCross t (Metric.mem_ball_self hrΦ) hκ
  have hae_reg := hpoStage_kappa_ae_reg hReg t
  have hG_m : AEStronglyMeasurable (G κ) μ := by
    have hae_c : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (fun κ' ↦ trajStepCost M (P.cont κ') s₀ ω t) κ := by
      filter_upwards [hae_reg] with ω hω
      refine (hω κ (hballK hκ)).2.1.congr_of_eventuallyEq (Eventually.of_forall fun κ' ↦ ?_)
      simp [trajStepCost_apply, prefixState_eq_trajState M (P.cont κ') s₀ ω t (Nat.le_succ t)]
    have hc_sm := aestronglyMeasurable_gradient_of_ae_diff (μ := μ)
      (fun κ' ↦ (measurable_trajStepCost M (P.cont κ') t).comp
        ((measurable_const (a := s₀)).prodMk measurable_id)) hae_c
    have hc_sm' : AEStronglyMeasurable (fun ω ↦ γ ^ t • trajCostGradKappa M P κ s₀ ω t) μ :=
      (hc_sm.const_smul (γ ^ t)).congr (Eventually.of_forall fun ω ↦ by
        simp [trajCostGradKappa_apply])
    by_cases hc : dropCross
    · simpa [G, hc] using hc_sm'
    · have hae_l : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (fun κ' ↦ Real.log ((P.disc φ₀).prob
          (trajState M (P.cont κ') s₀ ω t) (ω t).1)) κ := by
        filter_upwards [hae_reg] with ω hω
        have hd0 := ((hω κ (hballK hκ)).1 (Fin.last t)).1.comp κ
          ((differentiableAt_const φ₀).prodMk differentiableAt_id)
        have hlog := hd0.log (hReg.prob_pos φ₀ hReg.mem_U_phi _ _).ne'
        refine hlog.congr_of_eventuallyEq (Eventually.of_forall fun κ' ↦ ?_)
        simp only [Function.comp_apply, Fin.val_last,
          prefixState_eq_trajState M (P.cont κ') s₀ ω t (Nat.le_succ t)]
      have hl_sm := aestronglyMeasurable_gradient_of_ae_diff (μ := μ)
        (fun κ' ↦ measurable_log_prob_traj M P s₀ φ₀ κ' t) hae_l
      have hQ : AEStronglyMeasurable (fun ω ↦ γ ^ t * actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
          (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) μ :=
        ((measurable_const (a := γ ^ t)).mul
          (measurable_traj_actionValueFn_loc hReg t)).aestronglyMeasurable
      have hl_sm' : AEStronglyMeasurable (fun ω ↦ (γ ^ t * actionValueFn M γ (P.disc φ₀)
          (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) •
          trajLogScoreKappa M P φ₀ κ s₀ ω t) μ :=
        hQ.smul (by simpa [trajLogScoreKappa_apply] using hl_sm)
      exact (hc_sm'.add hl_sm').congr (Eventually.of_forall fun ω ↦ by simp [G, hc])
  let C : ℝ := γ ^ t * (B_grad_c + B_c / (1 - γ) * B_kappa)
  have h_pt : ∀ᵐ ω ∂μ, ∀ κ' ∈ Metric.ball κ₀ rK,
      HasFDerivAt (fun κ'' ↦ F κ'' ω) (D (G κ' ω)) κ' ∧ ‖D (G κ' ω)‖ ≤ C := by
    filter_upwards [hae_reg] with ω hω
    intro κ' hκ'
    have hreg := hω κ' (hballK hκ')
    have hc_fd : HasFDerivAt (fun κ'' ↦ trajStepCost M (P.cont κ'') s₀ ω t)
        (toDual ℝ K (trajCostGradKappa M P κ' s₀ ω t)) κ' := by
      have hd : DifferentiableAt ℝ (fun κ'' ↦ trajStepCost M (P.cont κ'') s₀ ω t) κ' :=
        hreg.2.1.congr_of_eventuallyEq (Eventually.of_forall
          (congrFun (fun_trajStepCost_eq_prefixState M P s₀ ω t)))
      rw [trajCostGradKappa_apply, toDual_gradient]
      exact hd.hasFDerivAt
    have hc_bd : ‖trajCostGradKappa M P κ' s₀ ω t‖ ≤ B_grad_c := by
      rw [trajCostGradKappa_apply, TauCeti.norm_gradient_eq_norm_fderiv,
        fun_trajStepCost_eq_prefixState]
      exact hreg.2.2
    have hl_fd : HasFDerivAt
        (fun κ'' ↦ Real.log ((P.disc φ₀).prob (trajState M (P.cont κ'') s₀ ω t) (ω t).1))
        (toDual ℝ K (trajLogScoreKappa M P φ₀ κ' s₀ ω t)) κ' := by
      have hd := (hreg.1 (Fin.last t)).1.comp κ'
        ((differentiableAt_const φ₀).prodMk differentiableAt_id)
      have hlog := hd.log (hReg.prob_pos φ₀ hReg.mem_U_phi _ _).ne'
      have hlog' : DifferentiableAt ℝ
          (fun κ'' ↦ Real.log ((P.disc φ₀).prob (trajState M (P.cont κ'') s₀ ω t) (ω t).1)) κ' :=
        hlog.congr_of_eventuallyEq (Eventually.of_forall fun κ'' ↦ by
          simp [prefixState_eq_trajState M (P.cont κ'') s₀ ω t (Nat.le_succ t)])
      rw [trajLogScoreKappa_apply, toDual_gradient]
      exact hlog'.hasFDerivAt
    have hl_bd : ‖trajLogScoreKappa M P φ₀ κ' s₀ ω t‖ ≤ B_kappa := by
      rw [trajLogScoreKappa_apply, TauCeti.norm_gradient_eq_norm_fderiv,
        fun_log_prob_traj_eq_prefixState]
      exact (hreg.1 (Fin.last t)).2
    have hlog_fd : HasFDerivAt (fun κ'' ↦ actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
        (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t) *
        Real.log ((P.disc φ₀).prob (trajState M (P.cont (if dropCross then κ₀ else κ'')) s₀ ω t)
          (ω t).1))
        (if dropCross then 0 else actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
          (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t) •
          toDual ℝ K (trajLogScoreKappa M P φ₀ κ' s₀ ω t)) κ' := by
      by_cases hc : dropCross
      · simp [hc, hasFDerivAt_const]
      · simp only [hc, Bool.false_eq_true, ite_false]
        exact hl_fd.const_mul (actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
          (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t))
    have hF_fd : HasFDerivAt (fun κ'' ↦ F κ'' ω) (D (G κ' ω)) κ' := by
      have hadd := (hc_fd.add hlog_fd).const_mul (γ ^ t)
      refine hadd.congr_fderiv ?_
      by_cases hc : dropCross <;> ext1 v <;> simp [D, G, hc, smul_eq_mul]
      ring
    refine ⟨hF_fd, ?_⟩
    change ‖toDual ℝ K (G κ' ω)‖ ≤ C
    rw [(toDual ℝ K).norm_map]
    dsimp only [G, C]
    have h1 : ‖γ ^ t • trajCostGradKappa M P κ' s₀ ω t‖ ≤ γ ^ t * B_grad_c := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
      exact mul_le_mul_of_nonneg_left hc_bd (pow_nonneg hReg.gamma_nonneg t)
    have h2 : ‖if dropCross = true then (0 : K) else (γ ^ t * actionValueFn M γ (P.disc φ₀)
        (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) •
        trajLogScoreKappa M P φ₀ κ' s₀ ω t‖ ≤ γ ^ t * (B_c / (1 - γ) * B_kappa) := by
      by_cases hc : dropCross
      · simp only [hc, ↓reduceIte, norm_zero]
        exact mul_nonneg (pow_nonneg hReg.gamma_nonneg t) (mul_nonneg
          (div_nonneg hReg.hasBoundedCost.nonneg (sub_nonneg.2 hReg.gamma_lt_one.le))
          hReg.score_kappa_nonneg)
      · have hif : (if dropCross = true then (0 : K) else (γ ^ t * actionValueFn M γ (P.disc φ₀)
            (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) •
            trajLogScoreKappa M P φ₀ κ' s₀ ω t) = (γ ^ t * actionValueFn M γ (P.disc φ₀)
            (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) •
            trajLogScoreKappa M P φ₀ κ' s₀ ω t := by simp [hc]
        rw [hif, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_actionValueFn_le hReg.hasBoundedCost
          hReg.gamma_nonneg hReg.gamma_lt_one _ _ _ _) (pow_nonneg hReg.gamma_nonneg t))
          hl_bd (norm_nonneg _) (mul_nonneg (pow_nonneg hReg.gamma_nonneg t)
            (div_nonneg hReg.hasBoundedCost.nonneg (sub_nonneg.2 hReg.gamma_lt_one.le)))).trans_eq
          (by ring)
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hder := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F)
    (F' := fun κ' ω ↦ D (G κ' ω)) (s := Metric.ball κ₀ rK)
    (Metric.isOpen_ball.mem_nhds hκ) (Eventually.of_forall hF_m)
    hF_int (D.continuous.comp_aestronglyMeasurable hG_m)
    (h_pt.mono fun ω hω κ' hκ' ↦ (hω κ' hκ').2) (integrable_const _)
    (h_pt.mono fun ω hω κ' hκ' ↦ (hω κ' hκ').1)
  have hG_int : Integrable (G κ) μ := Integrable.of_bound hG_m C (h_pt.mono fun ω hω ↦ by
    have h2 := (hω κ hκ).2
    change ‖toDual ℝ K (G κ ω)‖ ≤ C at h2
    rwa [(toDual ℝ K).norm_map] at h2)
  refine hder.congr_fderiv ?_
  change ∫ ω, D (G κ ω) ∂μ = D (∫ ω, G κ ω ∂μ)
  exact D.integral_comp_comm hG_int

private lemma integrable_pathwiseStageTerm [SeparableSpace K]
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    (t : ℕ) :
    Integrable (fun ω ↦ γ ^ t • trajCostGradKappa M P κ₀ s₀ ω t)
      (hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀) ∧
    (∀ᵐ ω ∂(hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀),
      ‖γ ^ t • trajCostGradKappa M P κ₀ s₀ ω t‖ ≤ γ ^ t * B_grad_c) := by
  let μ := hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  have hae_reg := hpoStage_kappa_ae_reg hReg t
  have hae_c : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (fun κ' ↦ trajStepCost M (P.cont κ') s₀ ω t) κ₀ := by
    filter_upwards [hae_reg] with ω hω
    refine (hω κ₀ hReg.mem_U_kappa).2.1.congr_of_eventuallyEq (Eventually.of_forall fun κ' ↦ ?_)
    simp [trajStepCost_apply, prefixState_eq_trajState M (P.cont κ') s₀ ω t (Nat.le_succ t)]
  have hsm := aestronglyMeasurable_gradient_of_ae_diff (μ := μ)
    (fun κ' ↦ (measurable_trajStepCost M (P.cont κ') t).comp
      ((measurable_const (a := s₀)).prodMk measurable_id)) hae_c
  have hsm' : AEStronglyMeasurable (fun ω ↦ γ ^ t • trajCostGradKappa M P κ₀ s₀ ω t) μ :=
    (hsm.const_smul (γ ^ t)).congr (Eventually.of_forall fun ω ↦ by
      simp [trajCostGradKappa_apply])
  have hae_bd : ∀ᵐ ω ∂μ, ‖γ ^ t • trajCostGradKappa M P κ₀ s₀ ω t‖ ≤ γ ^ t * B_grad_c := by
    filter_upwards [hae_reg] with ω hω
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t),
      trajCostGradKappa_apply, TauCeti.norm_gradient_eq_norm_fderiv,
      fun_trajStepCost_eq_prefixState]
    exact mul_le_mul_of_nonneg_left (hω κ₀ hReg.mem_U_kappa).2.2 (pow_nonneg hReg.gamma_nonneg t)
  exact ⟨Integrable.of_bound hsm' (γ ^ t * B_grad_c) hae_bd, hae_bd⟩

private lemma integrable_crossStageTerm [SeparableSpace K]
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    (t : ℕ) :
    Integrable (fun ω ↦ (γ ^ t * actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
        (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) •
        trajLogScoreKappa M P φ₀ κ₀ s₀ ω t)
      (hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀) ∧
    (∀ᵐ ω ∂(hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀),
      ‖(γ ^ t * actionValueFn M γ (P.disc φ₀) (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t)
          (trajAction M (P.cont κ₀) s₀ ω t)) • trajLogScoreKappa M P φ₀ κ₀ s₀ ω t‖ ≤
        γ ^ t * (B_c / (1 - γ) * B_kappa)) := by
  let μ := hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  have hae_reg := hpoStage_kappa_ae_reg hReg t
  have hae_l : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (fun κ' ↦ Real.log ((P.disc φ₀).prob
        (trajState M (P.cont κ') s₀ ω t) (ω t).1)) κ₀ := by
    filter_upwards [hae_reg] with ω hω
    have hd0 := ((hω κ₀ hReg.mem_U_kappa).1 (Fin.last t)).1.comp κ₀
      ((differentiableAt_const φ₀).prodMk differentiableAt_id)
    have hlog := hd0.log (hReg.prob_pos φ₀ hReg.mem_U_phi _ _).ne'
    refine hlog.congr_of_eventuallyEq (Eventually.of_forall fun κ' ↦ ?_)
    simp only [Function.comp_apply, Fin.val_last,
      prefixState_eq_trajState M (P.cont κ') s₀ ω t (Nat.le_succ t)]
  have hsm := aestronglyMeasurable_gradient_of_ae_diff (μ := μ)
    (fun κ' ↦ measurable_log_prob_traj M P s₀ φ₀ κ' t) hae_l
  have hQ : AEStronglyMeasurable (fun ω ↦ γ ^ t * actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
      (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) μ :=
    ((measurable_const (a := γ ^ t)).mul
      (measurable_traj_actionValueFn_loc hReg t)).aestronglyMeasurable
  have hae_bd : ∀ᵐ ω ∂μ,
      ‖(γ ^ t * actionValueFn M γ (P.disc φ₀) (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t)
          (trajAction M (P.cont κ₀) s₀ ω t)) • trajLogScoreKappa M P φ₀ κ₀ s₀ ω t‖ ≤
        γ ^ t * (B_c / (1 - γ) * B_kappa) := by
    filter_upwards [hae_reg] with ω hω
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t),
      trajLogScoreKappa_apply, TauCeti.norm_gradient_eq_norm_fderiv,
      fun_log_prob_traj_eq_prefixState]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_actionValueFn_le hReg.hasBoundedCost
        hReg.gamma_nonneg hReg.gamma_lt_one _ _ _ _) (pow_nonneg hReg.gamma_nonneg t))
      ((hω κ₀ hReg.mem_U_kappa).1 (Fin.last t)).2 (norm_nonneg _)
      (mul_nonneg (pow_nonneg hReg.gamma_nonneg t)
        (div_nonneg hReg.hasBoundedCost.nonneg (sub_nonneg.2 hReg.gamma_lt_one.le)))).trans_eq
      (by ring)
  exact ⟨Integrable.of_bound (hQ.smul (by simpa [trajLogScoreKappa_apply] using hsm))
    (γ ^ t * (B_c / (1 - γ) * B_kappa)) hae_bd, hae_bd⟩

private lemma hasGradientAt_hpoSurrogateExpectedLoss_kappa_aux [SeparableSpace K]
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c)
    (dropCross : Bool) :
    HasGradientAt (fun κ' ↦ hpoSurrogateExpectedLoss M P γ s₀ (φ₀, κ₀) dropCross (φ₀, κ'))
      (pathwiseContGrad M P γ s₀ (φ₀, κ₀) +
        (if dropCross then 0 else crossTermContGrad M P γ s₀ (φ₀, κ₀))) κ₀ := by
  obtain ⟨rΦ, hrΦ, hballΦ⟩ := Metric.isOpen_iff.1 hReg.isOpen_U_phi φ₀ hReg.mem_U_phi
  obtain ⟨rK, hrK, hballK⟩ := Metric.isOpen_iff.1 hReg.isOpen_U_kappa κ₀ hReg.mem_U_kappa
  let μ := hybridTrajMeasure M (P.disc φ₀) (P.cont κ₀) s₀
  let f : ℕ → K → ℝ := fun t κ' ↦ ∫ ω, γ ^ t * (trajStepCost M (P.cont κ') s₀ ω t +
    actionValueFn M γ (P.disc φ₀) (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t)
      (trajAction M (P.cont κ₀) s₀ ω t) *
    Real.log ((P.disc φ₀).prob (trajState M (P.cont (if dropCross then κ₀ else κ')) s₀ ω t)
      (ω t).1)) ∂μ
  let gvec : ℕ → K → K := fun t κ' ↦ ∫ ω, (γ ^ t • trajCostGradKappa M P κ' s₀ ω t +
    (if dropCross then 0 else (γ ^ t * actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
      (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) •
      trajLogScoreKappa M P φ₀ κ' s₀ ω t)) ∂μ
  let f' : ℕ → K → StrongDual ℝ K := fun t κ' ↦ toDual ℝ K (gvec t κ')
  let C : ℕ → ℝ := fun t ↦ γ ^ t * (B_grad_c + B_c / (1 - γ) * B_kappa)
  have hf_diff : ∀ t κ', κ' ∈ Metric.ball κ₀ rK → HasFDerivAt (f t) (f' t κ') κ' :=
    fun t κ' hκ' ↦ hasFDerivAt_hpoStage_kappa hReg hrK hballK dropCross t hκ'
  have hg_bd : ∀ t κ', κ' ∈ Metric.ball κ₀ rK → ‖gvec t κ'‖ ≤ C t := fun t κ' hκ' ↦ by
    dsimp only [gvec, C]
    refine (norm_integral_le_of_norm_le_const (C := γ ^ t * (B_grad_c + B_c / (1 - γ) * B_kappa))
      ?_).trans (by simp)
    filter_upwards [hpoStage_kappa_ae_reg hReg t] with ω hω
    have hreg := hω κ' (hballK hκ')
    have hc_bd : ‖trajCostGradKappa M P κ' s₀ ω t‖ ≤ B_grad_c := by
      rw [trajCostGradKappa_apply, TauCeti.norm_gradient_eq_norm_fderiv,
        fun_trajStepCost_eq_prefixState]
      exact hreg.2.2
    have hl_bd : ‖trajLogScoreKappa M P φ₀ κ' s₀ ω t‖ ≤ B_kappa := by
      rw [trajLogScoreKappa_apply, TauCeti.norm_gradient_eq_norm_fderiv,
        fun_log_prob_traj_eq_prefixState]
      exact (hreg.1 (Fin.last t)).2
    have h1 : ‖γ ^ t • trajCostGradKappa M P κ' s₀ ω t‖ ≤ γ ^ t * B_grad_c := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
      exact mul_le_mul_of_nonneg_left hc_bd (pow_nonneg hReg.gamma_nonneg t)
    have h2 : ‖if dropCross = true then (0 : K) else (γ ^ t * actionValueFn M γ (P.disc φ₀)
        (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) •
        trajLogScoreKappa M P φ₀ κ' s₀ ω t‖ ≤ γ ^ t * (B_c / (1 - γ) * B_kappa) := by
      by_cases hc : dropCross
      · simp only [hc, ↓reduceIte, norm_zero]
        exact mul_nonneg (pow_nonneg hReg.gamma_nonneg t) (mul_nonneg
          (div_nonneg hReg.hasBoundedCost.nonneg (sub_nonneg.2 hReg.gamma_lt_one.le))
          hReg.score_kappa_nonneg)
      · have hif : (if dropCross = true then (0 : K) else (γ ^ t * actionValueFn M γ (P.disc φ₀)
            (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) •
            trajLogScoreKappa M P φ₀ κ' s₀ ω t) = (γ ^ t * actionValueFn M γ (P.disc φ₀)
            (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) •
            trajLogScoreKappa M P φ₀ κ' s₀ ω t := by simp [hc]
        rw [hif, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (pow_nonneg hReg.gamma_nonneg t)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_actionValueFn_le hReg.hasBoundedCost
          hReg.gamma_nonneg hReg.gamma_lt_one _ _ _ _) (pow_nonneg hReg.gamma_nonneg t))
          hl_bd (norm_nonneg _) (mul_nonneg (pow_nonneg hReg.gamma_nonneg t)
            (div_nonneg hReg.hasBoundedCost.nonneg (sub_nonneg.2 hReg.gamma_lt_one.le)))).trans_eq
          (by ring)
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hf_bd : ∀ t κ', κ' ∈ Metric.ball κ₀ rK → ‖f' t κ'‖ ≤ C t :=
    fun t κ' hκ' ↦ by dsimp only [f']; rw [(toDual ℝ K).norm_map]; exact hg_bd t κ' hκ'
  have hu : Summable C :=
    (summable_geometric_of_lt_one hReg.gamma_nonneg hReg.gamma_lt_one).mul_right _
  have hf0 : Summable (fun t : ℕ ↦ f t κ₀) := by
    have heq : (fun t : ℕ ↦ f t κ₀) = fun t ↦ ∫ ω, γ ^ t * (trajStepCost M (P.cont κ₀) s₀ ω t +
        actionValueFn M γ (P.disc φ₀) (P.cont κ₀) (trajState M (P.cont κ₀) s₀ ω t)
          (trajAction M (P.cont κ₀) s₀ ω t) *
        Real.log ((P.disc φ₀).prob (trajState M (P.cont κ₀) s₀ ω t) (ω t).1)) ∂μ :=
      funext fun t ↦ by dsimp only [f]; simp
    rw [heq]
    exact hpoStage_self_summable hReg hrΦ hballΦ hrK hballK
  have hts := hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball κ₀ rK).isPreconnected hf_diff hf_bd (Metric.mem_ball_self hrK) hf0
    (Metric.mem_ball_self hrK)
  have hloc : (fun κ' ↦ hpoSurrogateExpectedLoss M P γ s₀ (φ₀, κ₀) dropCross (φ₀, κ')) =ᶠ[𝓝 κ₀]
      fun κ' ↦ ∑' t : ℕ, f t κ' := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrK)] with κ' hκ'
    exact hpoSurrogateExpectedLoss_eq_tsum hReg hrΦ hballΦ hrK hballK dropCross
      (Metric.mem_ball_self hrΦ) hκ'
  have hder : HasFDerivAt
      (fun κ' ↦ hpoSurrogateExpectedLoss M P γ s₀ (φ₀, κ₀) dropCross (φ₀, κ'))
      (∑' t : ℕ, f' t κ₀) κ₀ := hts.congr_of_eventuallyEq hloc
  refine hder.congr_fderiv ?_
  let D : K →L[ℝ] StrongDual ℝ K := (toDual ℝ K).toContinuousLinearEquiv.toContinuousLinearMap
  have hsum_g : Summable (fun t : ℕ ↦ gvec t κ₀) :=
    Summable.of_norm_bounded hu fun t ↦ hg_bd t κ₀ (Metric.mem_ball_self hrK)
  change ∑' t : ℕ, D (gvec t κ₀) = D _
  rw [← D.map_tsum hsum_g]
  congr 1
  let F1 : ℕ → (ℕ → X × Ξ) → K := fun t ω ↦ γ ^ t • trajCostGradKappa M P κ₀ s₀ ω t
  let F2 : ℕ → (ℕ → X × Ξ) → K := fun t ω ↦ (γ ^ t * actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
    (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) •
    trajLogScoreKappa M P φ₀ κ₀ s₀ ω t
  have hF1_int : ∀ t : ℕ, Integrable (F1 t) μ := fun t ↦ (integrable_pathwiseStageTerm hReg t).1
  have hF1_sum : Summable (fun t : ℕ ↦ ∫ ω, ‖F1 t ω‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun t ↦ (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const (γ ^ t * B_grad_c))
        (integrable_pathwiseStageTerm hReg t).2).trans (by simp [probReal_univ]))
      ((summable_geometric_of_lt_one hReg.gamma_nonneg hReg.gamma_lt_one).mul_right B_grad_c)
  have hpw := (MeasureTheory.integral_tsum_of_summable_integral_norm hF1_int hF1_sum).trans
    (pathwiseContGrad_def M P γ s₀ (φ₀, κ₀)).symm
  by_cases hc : dropCross
  · have hg_eq : (fun t : ℕ ↦ gvec t κ₀) = fun t ↦ ∫ ω, F1 t ω ∂μ := funext fun t ↦ by
      dsimp only [gvec, F1]; simp [hc]
    rw [hg_eq, hpw]; simp [hc]
  · have hF2_int : ∀ t : ℕ, Integrable (F2 t) μ := fun t ↦ (integrable_crossStageTerm hReg t).1
    have hF2_sum : Summable (fun t : ℕ ↦ ∫ ω, ‖F2 t ω‖ ∂μ) :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun t ↦ (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const (γ ^ t * (B_c / (1 - γ) * B_kappa)))
          (integrable_crossStageTerm hReg t).2).trans (by simp [probReal_univ]))
        ((summable_geometric_of_lt_one hReg.gamma_nonneg hReg.gamma_lt_one).mul_right
          (B_c / (1 - γ) * B_kappa))
    have hcr := (MeasureTheory.integral_tsum_of_summable_integral_norm hF2_int hF2_sum).trans
      (crossTermContGrad_def M P γ s₀ (φ₀, κ₀)).symm
    have hsum1 : Summable (fun t ↦ ∫ ω, F1 t ω ∂μ) :=
      Summable.of_norm_bounded hF1_sum fun t ↦ norm_integral_le_integral_norm (F1 t)
    have hsum2 : Summable (fun t ↦ ∫ ω, F2 t ω ∂μ) :=
      Summable.of_norm_bounded hF2_sum fun t ↦ norm_integral_le_integral_norm (F2 t)
    have hg_eq : (fun t : ℕ ↦ gvec t κ₀) = fun t ↦ (∫ ω, F1 t ω ∂μ) + ∫ ω, F2 t ω ∂μ := by
      funext t
      have hcon : (fun ω ↦ γ ^ t • trajCostGradKappa M P κ₀ s₀ ω t +
          (if dropCross = true then 0 else (γ ^ t * actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
            (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) •
            trajLogScoreKappa M P φ₀ κ₀ s₀ ω t)) = fun ω ↦ F1 t ω + F2 t ω := by
        funext ω; simp [F1, F2, hc]
      change (∫ ω, (γ ^ t • trajCostGradKappa M P κ₀ s₀ ω t +
          (if dropCross = true then 0 else (γ ^ t * actionValueFn M γ (P.disc φ₀) (P.cont κ₀)
            (trajState M (P.cont κ₀) s₀ ω t) (trajAction M (P.cont κ₀) s₀ ω t)) •
            trajLogScoreKappa M P φ₀ κ₀ s₀ ω t)) ∂μ) = _
      rw [hcon]
      exact integral_add (hF1_int t) (hF2_int t)
    have hrhs_if : pathwiseContGrad M P γ s₀ (φ₀, κ₀) + (if dropCross = true then (0 : K) else
        crossTermContGrad M P γ s₀ (φ₀, κ₀)) =
        pathwiseContGrad M P γ s₀ (φ₀, κ₀) + crossTermContGrad M P γ s₀ (φ₀, κ₀) := by simp [hc]
    rw [hg_eq, hsum1.tsum_add hsum2, hpw, hcr, hrhs_if]

/-- Exact continuous-parameter gradient of the `HPOFull` (`dropCross = false`) surrogate loss
(`\label{alg:hpo-loss}`, lines 418--455): equals `pathwiseContGrad + crossTermContGrad` at
$\kappa_0$. -/
theorem hasGradientAt_hpoSurrogateExpectedLoss_kappa_full [SeparableSpace K]
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c) :
    HasGradientAt (fun κ' ↦ hpoSurrogateExpectedLoss M P γ s₀ (φ₀, κ₀) false (φ₀, κ'))
      (pathwiseContGrad M P γ s₀ (φ₀, κ₀) + crossTermContGrad M P γ s₀ (φ₀, κ₀)) κ₀ := by
  simpa using hasGradientAt_hpoSurrogateExpectedLoss_kappa_aux hReg false

/-- Exact continuous-parameter gradient of the `HPONoCross` (`dropCross = true`) surrogate loss
(`alg:hpo-loss`, lines 418--455): drops the cross term and retains only `pathwiseContGrad`
at $\kappa_0$. -/
theorem hasGradientAt_hpoSurrogateExpectedLoss_kappa_noCross [SeparableSpace K]
    (hReg : HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀ B_c B_phi B_kappa B_grad_c) :
    HasGradientAt (fun κ' ↦ hpoSurrogateExpectedLoss M P γ s₀ (φ₀, κ₀) true (φ₀, κ'))
      (pathwiseContGrad M P γ s₀ (φ₀, κ₀)) κ₀ := by
  simpa using hasGradientAt_hpoSurrogateExpectedLoss_kappa_aux hReg true

end SurrogateProofs

end Papers.arxiv_2605_14297
