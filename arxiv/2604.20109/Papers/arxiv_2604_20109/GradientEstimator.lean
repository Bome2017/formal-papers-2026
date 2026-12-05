module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicheng Pan, Ruisong Zhou, Haijun Zou,
   Tianyou Li, Zaiwen Wen, "Learning to Solve the Quadratic Assignment Problem with Warm-Started
   MCMC Finetuning", arXiv:2604.20109 (v1), https://arxiv.org/abs/2604.20109. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20109.QAP
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Probability.StrongLaw
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Unbiased and Consistent EBM Policy-Gradient Estimator

Formalization under standard Lean axioms of the score-function gradient identity, covariance
representation, and unbiased and almost-surely consistent leave-mean-out Monte Carlo gradient
estimator for additive energy-based models on permutations (`Theorem 2` and its supplementary
proof). Also includes `Measure.infinitePi` instantiations and a concrete `Fin 2`, `Θ = ℝ`
non-vacuity witness.
-/

public section

namespace Papers.arxiv_2604_20109

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Function Topology Papers.arxiv_2604_20109

/-! ### Score and expected objective gradients -/

section ScoreAndObjectiveGradients

/-- Vector-valued expectation $\sum_\pi p_\varphi(\pi) v(\pi)$ under `ebmProb φ`. -/
noncomputable def ebmVecExpectation {ι Θ : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid Θ] [Module ℝ Θ] (φ : Matrix ι ι ℝ) (v : Equiv.Perm ι → Θ) : Θ :=
  ∑ π : Equiv.Perm ι, ebmProb φ π • v π

/-- Function-level definition of `ebmVecExpectation`. -/
theorem ebmVecExpectation_def {ι Θ : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid Θ] [Module ℝ Θ] (φ : Matrix ι ι ℝ) :
    ebmVecExpectation φ = fun v : Equiv.Perm ι → Θ ↦
      ∑ π : Equiv.Perm ι, ebmProb φ π • v π := by
  rfl

/-- Evaluation formula for `ebmVecExpectation`. -/
@[simp, grind =]
theorem ebmVecExpectation_apply {ι Θ : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid Θ] [Module ℝ Θ] (φ : Matrix ι ι ℝ) (v : Equiv.Perm ι → Θ) :
    ebmVecExpectation φ v = ∑ π : Equiv.Perm ι, ebmProb φ π • v π := by
  rfl

/-- Expected objective $\mathbb{E}_{\pi \sim p_{\varphi(\theta)}}[g(\pi)]$ as a function of
parameter $\theta$. -/
noncomputable def ebmExpectedObjective {ι Θ : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Θ → Matrix ι ι ℝ) (g : Equiv.Perm ι → ℝ) (θ : Θ) : ℝ :=
  ebmExpectation (φ θ) g

/-- Function-level definition of `ebmExpectedObjective`. -/
theorem ebmExpectedObjective_def {ι Θ : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Θ → Matrix ι ι ℝ) (g : Equiv.Perm ι → ℝ) :
    ebmExpectedObjective φ g = fun θ ↦ ebmExpectation (φ θ) g := by
  rfl

/-- Evaluation formula for `ebmExpectedObjective`. -/
@[simp, grind =]
theorem ebmExpectedObjective_apply {ι Θ : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Θ → Matrix ι ι ℝ) (g : Equiv.Perm ι → ℝ) (θ : Θ) :
    ebmExpectedObjective φ g θ = ebmExpectation (φ θ) g := by
  rfl

/-- Entrywise differentiability of the score matrix `φ` at `θ` implies differentiability of
`θ' ↦ ebmScore (φ θ') π` for every permutation `π`. -/
theorem differentiableAt_ebmScore_of_entrywise {ι Θ : Type*} [Fintype ι]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {φ : Θ → Matrix ι ι ℝ} {θ : Θ}
    (hφ : ∀ i j : ι, DifferentiableAt ℝ (fun θ' ↦ φ θ' i j) θ) :
    ∀ π : Equiv.Perm ι, DifferentiableAt ℝ (fun θ' ↦ ebmScore (φ θ') π) θ := by
  intro π
  simp only [ebmScore_apply]
  exact DifferentiableAt.fun_sum fun i _ ↦ hφ i (π i)

section GradientRules

variable {ι Θ : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]

/-- Gradient of the partition function $\theta' \mapsto Z(\varphi(\theta'))$. -/
theorem hasGradientAt_ebmPartition {φ : Θ → Matrix ι ι ℝ} {θ : Θ}
    (hφ : ∀ π : Equiv.Perm ι, DifferentiableAt ℝ (fun θ' ↦ ebmScore (φ θ') π) θ) :
    HasGradientAt (fun θ' ↦ ebmPartition (φ θ'))
      (∑ π : Equiv.Perm ι,
        Real.exp (ebmScore (φ θ) π) • gradient (fun θ' ↦ ebmScore (φ θ') π) θ) θ := by
  have hexp : ∀ π : Equiv.Perm ι,
      HasGradientAt (fun θ' ↦ Real.exp (ebmScore (φ θ') π))
        (Real.exp (ebmScore (φ θ) π) • gradient (fun θ' ↦ ebmScore (φ θ') π) θ) θ := fun π ↦
    (Real.hasDerivAt_exp (ebmScore (φ θ) π)).comp_hasGradientAt
      (g := fun θ' ↦ ebmScore (φ θ') π) (hφ π).hasGradientAt
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf : (fun θ' ↦ ebmPartition (φ θ')) =
      fun θ' ↦ ∑ π : Equiv.Perm ι, Real.exp (ebmScore (φ θ') π) := by
    funext θ'; rw [ebmPartition_apply]
  rw [hf, map_sum]
  exact HasFDerivAt.fun_sum fun π _ ↦ (hexp π).hasFDerivAt

/-- Gradient formula for the partition function. -/
theorem gradient_ebmPartition {φ : Θ → Matrix ι ι ℝ} {θ : Θ}
    (hφ : ∀ π : Equiv.Perm ι, DifferentiableAt ℝ (fun θ' ↦ ebmScore (φ θ') π) θ) :
    gradient (fun θ' ↦ ebmPartition (φ θ')) θ =
      ∑ π : Equiv.Perm ι,
        Real.exp (ebmScore (φ θ) π) • gradient (fun θ' ↦ ebmScore (φ θ') π) θ :=
  (hasGradientAt_ebmPartition hφ).gradient

/-- The gradient of $\log Z(\varphi(\theta'))$ equals the EBM expectation of
$\nabla_\theta \Phi_\theta(\pi)$. -/
theorem hasGradientAt_log_ebmPartition {φ : Θ → Matrix ι ι ℝ} {θ : Θ}
    (hφ : ∀ π : Equiv.Perm ι, DifferentiableAt ℝ (fun θ' ↦ ebmScore (φ θ') π) θ) :
    HasGradientAt (fun θ' ↦ Real.log (ebmPartition (φ θ')))
      (ebmVecExpectation (φ θ) (fun π ↦ gradient (fun θ' ↦ ebmScore (φ θ') π) θ)) θ := by
  have hlog :
      HasGradientAt (fun θ' ↦ Real.log (ebmPartition (φ θ')))
        ((ebmPartition (φ θ))⁻¹ •
          ∑ π : Equiv.Perm ι,
            Real.exp (ebmScore (φ θ) π) • gradient (fun θ' ↦ ebmScore (φ θ') π) θ) θ :=
    (Real.hasDerivAt_log (ebmPartition_ne_zero (φ θ))).comp_hasGradientAt
      (g := fun θ' ↦ ebmPartition (φ θ')) (hasGradientAt_ebmPartition hφ)
  have hvec :
      (ebmPartition (φ θ))⁻¹ •
          (∑ π : Equiv.Perm ι,
            Real.exp (ebmScore (φ θ) π) • gradient (fun θ' ↦ ebmScore (φ θ') π) θ) =
        ebmVecExpectation (φ θ) (fun π ↦ gradient (fun θ' ↦ ebmScore (φ θ') π) θ) := by
    rw [Finset.smul_sum, ebmVecExpectation_apply]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [smul_smul, inv_mul_eq_div, ebmProb_apply]
  simpa only [hvec] using hlog

/-- Explicit formula for $\nabla_\theta \log Z(\varphi(\theta))$. -/
theorem gradient_log_ebmPartition {φ : Θ → Matrix ι ι ℝ} {θ : Θ}
    (hφ : ∀ π : Equiv.Perm ι, DifferentiableAt ℝ (fun θ' ↦ ebmScore (φ θ') π) θ) :
    gradient (fun θ' ↦ Real.log (ebmPartition (φ θ'))) θ =
      ebmVecExpectation (φ θ) (fun π ↦ gradient (fun θ' ↦ ebmScore (φ θ') π) θ) :=
  (hasGradientAt_log_ebmPartition hφ).gradient

/-- Gradient of the log-probability $\theta' \mapsto \log p_{\varphi(\theta')}(\pi)$. -/
theorem hasGradientAt_log_ebmProb {φ : Θ → Matrix ι ι ℝ} {θ : Θ}
    (hφ : ∀ π : Equiv.Perm ι, DifferentiableAt ℝ (fun θ' ↦ ebmScore (φ θ') π) θ)
    (π : Equiv.Perm ι) :
    HasGradientAt (fun θ' ↦ Real.log (ebmProb (φ θ') π))
      (gradient (fun θ' ↦ ebmScore (φ θ') π) θ -
        ebmVecExpectation (φ θ) (fun σ ↦ gradient (fun θ' ↦ ebmScore (φ θ') σ) θ)) θ := by
  have heq : (fun θ' ↦ Real.log (ebmProb (φ θ') π)) =
      fun θ' ↦ ebmScore (φ θ') π - Real.log (ebmPartition (φ θ')) := by
    funext θ'
    rw [ebmProb_apply, Real.log_div (Real.exp_ne_zero _) (ebmPartition_ne_zero _), Real.log_exp]
  rw [heq, hasGradientAt_iff_hasFDerivAt, map_sub]
  exact (hφ π).hasGradientAt.hasFDerivAt.sub (hasGradientAt_log_ebmPartition hφ).hasFDerivAt

/-- Explicit formula for $\nabla_\theta \log p_{\varphi(\theta)}(\pi)$. -/
theorem gradient_log_ebmProb {φ : Θ → Matrix ι ι ℝ} {θ : Θ}
    (hφ : ∀ π : Equiv.Perm ι, DifferentiableAt ℝ (fun θ' ↦ ebmScore (φ θ') π) θ)
    (π : Equiv.Perm ι) :
    gradient (fun θ' ↦ Real.log (ebmProb (φ θ') π)) θ =
      gradient (fun θ' ↦ ebmScore (φ θ') π) θ -
        ebmVecExpectation (φ θ) (fun σ ↦ gradient (fun θ' ↦ ebmScore (φ θ') σ) θ) :=
  (hasGradientAt_log_ebmProb hφ π).gradient

/-- Log-derivative relation $\nabla_\theta p_\theta(\pi) =
p_\theta(\pi) \nabla_\theta \log p_\theta(\pi)$. -/
theorem hasGradientAt_ebmProb {φ : Θ → Matrix ι ι ℝ} {θ : Θ}
    (hφ : ∀ π : Equiv.Perm ι, DifferentiableAt ℝ (fun θ' ↦ ebmScore (φ θ') π) θ)
    (π : Equiv.Perm ι) :
    HasGradientAt (fun θ' ↦ ebmProb (φ θ') π)
      (ebmProb (φ θ) π • gradient (fun θ' ↦ Real.log (ebmProb (φ θ') π)) θ) θ := by
  have heq : (fun θ' ↦ ebmProb (φ θ') π) =
      fun θ' ↦ Real.exp (Real.log (ebmProb (φ θ') π)) := by
    funext θ'
    exact (Real.exp_log (ebmProb_pos (φ θ') π)).symm
  rw [heq]
  have hcomp := (Real.hasDerivAt_exp (Real.log (ebmProb (φ θ) π))).comp_hasGradientAt
    (g := fun θ' ↦ Real.log (ebmProb (φ θ') π)) (hasGradientAt_log_ebmProb hφ π)
  rw [Real.exp_log (ebmProb_pos (φ θ) π), ← gradient_log_ebmProb hφ π] at hcomp
  exact hcomp

/-- Score-function identity for `ebmExpectedObjective` (`eq:sketch-score`). -/
theorem hasGradientAt_ebmExpectedObjective_score {φ : Θ → Matrix ι ι ℝ}
    (g : Equiv.Perm ι → ℝ) {θ : Θ}
    (hφ : ∀ π : Equiv.Perm ι, DifferentiableAt ℝ (fun θ' ↦ ebmScore (φ θ') π) θ) :
    HasGradientAt (ebmExpectedObjective φ g)
      (ebmVecExpectation (φ θ)
        (fun π ↦ g π • gradient (fun θ' ↦ Real.log (ebmProb (φ θ') π)) θ)) θ := by
  have hterm : ∀ π : Equiv.Perm ι,
      HasGradientAt (fun θ' ↦ g π * ebmProb (φ θ') π)
        (ebmProb (φ θ) π •
          (g π • gradient (fun θ' ↦ Real.log (ebmProb (φ θ') π)) θ)) θ := by
    intro π
    rw [hasGradientAt_iff_hasFDerivAt, smul_comm, map_smul]
    exact (hasGradientAt_ebmProb hφ π).hasFDerivAt.const_mul (g π)
  have hf : ebmExpectedObjective φ g = fun θ' ↦ ∑ π : Equiv.Perm ι, g π * ebmProb (φ θ') π := by
    funext θ'; rw [ebmExpectedObjective_apply, ebmExpectation_apply]
  rw [hf, hasGradientAt_iff_hasFDerivAt, ebmVecExpectation_apply, map_sum]
  exact HasFDerivAt.fun_sum fun π _ ↦ (hterm π).hasFDerivAt

/-- Gradient identity in score-function form (`eq:sketch-score`). -/
theorem gradient_ebmExpectedObjective_eq_score {φ : Θ → Matrix ι ι ℝ}
    (g : Equiv.Perm ι → ℝ) {θ : Θ}
    (hφ : ∀ π : Equiv.Perm ι, DifferentiableAt ℝ (fun θ' ↦ ebmScore (φ θ') π) θ) :
    gradient (ebmExpectedObjective φ g) θ =
      ebmVecExpectation (φ θ)
        (fun π ↦ g π • gradient (fun θ' ↦ Real.log (ebmProb (φ θ') π)) θ) :=
  (hasGradientAt_ebmExpectedObjective_score g hφ).gradient

end GradientRules

/-- Covariance algebraic expansion:
$\mathbb{E}[(g(\pi) - \mathbb{E}[g]) v(\pi)] = \mathbb{E}[g(\pi) v(\pi)] -
\mathbb{E}[g] \mathbb{E}[v(\pi)]$. -/
theorem ebmExpectedObjective_cov_eq_sub {ι Θ : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup Θ] [Module ℝ Θ]
    (φ : Θ → Matrix ι ι ℝ) (g : Equiv.Perm ι → ℝ) (θ : Θ) (gradPhi : Equiv.Perm ι → Θ) :
    ebmVecExpectation (φ θ) (fun π ↦ (g π - ebmExpectation (φ θ) g) • gradPhi π) =
      ebmVecExpectation (φ θ) (fun π ↦ g π • gradPhi π) -
        ebmExpectation (φ θ) g • ebmVecExpectation (φ θ) gradPhi := by
  simp only [ebmVecExpectation_apply, sub_smul, smul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [smul_comm]

/-- Covariance representation of the expected objective gradient (`eq:sketch-cov`). -/
theorem gradient_ebmExpectedObjective_eq_cov {ι Θ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {φ : Θ → Matrix ι ι ℝ} (g : Equiv.Perm ι → ℝ) {θ : Θ}
    (hφ : ∀ π : Equiv.Perm ι, DifferentiableAt ℝ (fun θ' ↦ ebmScore (φ θ') π) θ) :
    gradient (ebmExpectedObjective φ g) θ =
      ebmVecExpectation (φ θ)
        (fun π ↦ (g π - ebmExpectation (φ θ) g) •
          gradient (fun θ' ↦ ebmScore (φ θ') π) θ) := by
  let gradPhi : Equiv.Perm ι → Θ := fun π ↦ gradient (fun θ' ↦ ebmScore (φ θ') π) θ
  have hlog : ∀ π : Equiv.Perm ι,
      gradient (fun θ' ↦ Real.log (ebmProb (φ θ') π)) θ =
        gradPhi π - ebmVecExpectation (φ θ) gradPhi := fun π ↦
    gradient_log_ebmProb hφ π
  rw [gradient_ebmExpectedObjective_eq_score g hφ, ebmExpectedObjective_cov_eq_sub]
  simp_rw [hlog, smul_sub, ebmVecExpectation_apply, smul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [ebmExpectation_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [smul_smul, mul_comm]

end ScoreAndObjectiveGradients

/-! ### Empirical gradient estimator and algebraic identity -/

section Estimator

/-- Leave-mean-out Monte Carlo gradient estimator $\hat{G}_N$ (`eq:gd-est`). -/
noncomputable def gradientEstimator {ι Θ : Type*} [Fintype ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (φ : Θ → Matrix ι ι ℝ) (g : Equiv.Perm ι → ℝ) (θ : Θ) (N : ℕ)
    (samples : ℕ → Equiv.Perm ι) : Θ :=
  ((N : ℝ) - 1)⁻¹ •
    ∑ i ∈ Finset.range N,
      (g (samples i) - (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, g (samples j)) •
        gradient (fun θ' ↦ ebmScore (φ θ') (samples i)) θ

/-- Function-level definition of `gradientEstimator`. -/
theorem gradientEstimator_def {ι Θ : Type*} [Fintype ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (φ : Θ → Matrix ι ι ℝ) (g : Equiv.Perm ι → ℝ) (θ : Θ) (N : ℕ) :
    gradientEstimator φ g θ N = fun samples ↦
      ((N : ℝ) - 1)⁻¹ •
        ∑ i ∈ Finset.range N,
          (g (samples i) - (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, g (samples j)) •
            gradient (fun θ' ↦ ebmScore (φ θ') (samples i)) θ := by
  rfl

/-- Evaluation formula for `gradientEstimator`. -/
@[simp, grind =]
theorem gradientEstimator_apply {ι Θ : Type*} [Fintype ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (φ : Θ → Matrix ι ι ℝ) (g : Equiv.Perm ι → ℝ) (θ : Θ) (N : ℕ)
    (samples : ℕ → Equiv.Perm ι) :
    gradientEstimator φ g θ N samples =
      ((N : ℝ) - 1)⁻¹ •
        ∑ i ∈ Finset.range N,
          (g (samples i) - (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, g (samples j)) •
            gradient (fun θ' ↦ ebmScore (φ θ') (samples i)) θ := by
  rfl

/-- Empirical covariance rewrite of `gradientEstimator` (`eq:sketch-est`), valid for all
`N : ℕ`. -/
theorem gradientEstimator_eq_cov_empirical {ι Θ : Type*} [Fintype ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (φ : Θ → Matrix ι ι ℝ) (g : Equiv.Perm ι → ℝ) (θ : Θ) (N : ℕ)
    (samples : ℕ → Equiv.Perm ι) :
    gradientEstimator φ g θ N samples =
      ((N : ℝ) / ((N : ℝ) - 1)) •
        ((N : ℝ)⁻¹ •
            ∑ i ∈ Finset.range N,
              g (samples i) • gradient (fun θ' ↦ ebmScore (φ θ') (samples i)) θ -
          ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, g (samples i)) •
            ((N : ℝ)⁻¹ •
              ∑ i ∈ Finset.range N,
                gradient (fun θ' ↦ ebmScore (φ θ') (samples i)) θ)) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    let gradPhi : ℕ → Θ := fun i ↦ gradient (fun θ' ↦ ebmScore (φ θ') (samples i)) θ
    let gBar : ℝ := (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, g (samples j)
    rw [gradientEstimator_apply]
    have hsum :
        (∑ i ∈ Finset.range N, (g (samples i) - gBar) • gradPhi i) =
          (∑ i ∈ Finset.range N, g (samples i) • gradPhi i) -
            gBar • ∑ i ∈ Finset.range N, gradPhi i := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
    have hrhs :
        ((N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, g (samples i) • gradPhi i) -
            gBar • ((N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, gradPhi i) =
          (N : ℝ)⁻¹ •
            ((∑ i ∈ Finset.range N, g (samples i) • gradPhi i) -
              gBar • ∑ i ∈ Finset.range N, gradPhi i) := by
      rw [smul_sub, smul_comm gBar (N : ℝ)⁻¹]
    rw [hsum, hrhs, smul_smul, div_eq_mul_inv, mul_comm (N : ℝ), mul_assoc,
      mul_inv_cancel₀ hN0, mul_one]

end Estimator

/-! ### Measure and expectation bridges for `ebmPMF` -/

section MeasureBridges

/-- Bochner integral against `(ebmPMF φ).toMeasure` equals `ebmExpectation φ`. -/
theorem integral_ebmPMF_eq_ebmExpectation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Matrix ι ι ℝ) (f : Equiv.Perm ι → ℝ) :
    ∫ π, f π ∂(ebmPMF φ).toMeasure = ebmExpectation φ f := by
  rw [PMF.integral_eq_sum, ebmExpectation_apply]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [ebmPMF_apply, ENNReal.toReal_ofReal (ebmProb_pos φ π).le, smul_eq_mul, mul_comm]

/-- Vector-valued Bochner integral against `(ebmPMF φ).toMeasure` equals
`ebmVecExpectation φ`. -/
theorem integral_ebmPMF_vec {ι Θ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [CompleteSpace Θ]
    (φ : Matrix ι ι ℝ) (v : Equiv.Perm ι → Θ) :
    ∫ π, v π ∂(ebmPMF φ).toMeasure = ebmVecExpectation φ v := by
  rw [PMF.integral_eq_sum, ebmVecExpectation_apply]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [ebmPMF_apply, ENNReal.toReal_ofReal (ebmProb_pos φ π).le]

end MeasureBridges

/-! ### Theorem 2: Unbiasedness and almost-sure consistency -/

section Theorem2

/-- Mutual independence `iIndepFun X μ` implies pairwise independence. -/
theorem pairwise_indepFun_of_iIndepFun {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {X : ℕ → Ω → α} (h : iIndepFun X μ) :
    Pairwise ((· ⟂ᵢ[μ] ·) on X) :=
  fun _ _ hij ↦ h.indepFun hij

private lemma integrable_comp_ebmPMF {ι E Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E]
    {φ : Matrix ι ι ℝ} {X : Ω → Equiv.Perm ι}
    (hX_meas : Measurable X) (hX_law : μ.map X = (ebmPMF φ).toMeasure)
    (f : Equiv.Perm ι → E) :
    Integrable (fun ω ↦ f (X ω)) μ :=
  (integrable_map_measure StronglyMeasurable.of_discrete.aestronglyMeasurable
    hX_meas.aemeasurable).mp (by rw [hX_law]; exact Integrable.of_finite)

private lemma integral_comp_ebmPMF_real {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : Matrix ι ι ℝ} {X : Ω → Equiv.Perm ι}
    (hX_meas : Measurable X) (hX_law : μ.map X = (ebmPMF φ).toMeasure)
    (f : Equiv.Perm ι → ℝ) :
    ∫ ω, f (X ω) ∂μ = ebmExpectation φ f := by
  rw [← integral_map hX_meas.aemeasurable StronglyMeasurable.of_discrete.aestronglyMeasurable,
    hX_law, integral_ebmPMF_eq_ebmExpectation]

private lemma integral_comp_ebmPMF_vec {ι Θ Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [CompleteSpace Θ]
    {φ : Matrix ι ι ℝ} {X : Ω → Equiv.Perm ι}
    (hX_meas : Measurable X) (hX_law : μ.map X = (ebmPMF φ).toMeasure)
    (v : Equiv.Perm ι → Θ) :
    ∫ ω, v (X ω) ∂μ = ebmVecExpectation φ v := by
  rw [← integral_map hX_meas.aemeasurable StronglyMeasurable.of_discrete.aestronglyMeasurable,
    hX_law, integral_ebmPMF_vec]

/-- Unbiasedness of `gradientEstimator` for `2 ≤ N` (`thm:unbiased-gradient-estimator`). -/
theorem thm_unbiased_gradient_estimator_unbiased {ι Θ Ω : Type*}
    [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : Θ → Matrix ι ι ℝ} (g : Equiv.Perm ι → ℝ) {θ : Θ} {X : ℕ → Ω → Equiv.Perm ι}
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : Pairwise ((· ⟂ᵢ[μ] ·) on X))
    (hX_law : ∀ i, μ.map (X i) = (ebmPMF (φ θ)).toMeasure)
    (hφ : ∀ π : Equiv.Perm ι, DifferentiableAt ℝ (fun θ' ↦ ebmScore (φ θ') π) θ)
    {N : ℕ} (hN : 2 ≤ N) :
    ∫ ω, gradientEstimator φ g θ N (fun i ↦ X i ω) ∂μ =
      gradient (ebmExpectedObjective φ g) θ := by
  let _ : MeasurableSpace Θ := borel Θ
  have _ : BorelSpace Θ := ⟨rfl⟩
  let gradPhi : Equiv.Perm ι → Θ := fun π ↦ gradient (fun θ' ↦ ebmScore (φ θ') π) θ
  let A : Θ := ebmVecExpectation (φ θ) (fun π ↦ g π • gradPhi π)
  let B : Θ := ebmExpectation (φ θ) g • ebmVecExpectation (φ θ) gradPhi
  have hint_prod : ∀ i j : ℕ, Integrable (fun ω ↦ g (X j ω) • gradPhi (X i ω)) μ := by
    intro i j
    rcases eq_or_ne j i with rfl | hji
    · exact integrable_comp_ebmPMF (hX_meas j) (hX_law j) (fun π ↦ g π • gradPhi π)
    · have hindep : (fun ω ↦ g (X j ω)) ⟂ᵢ[μ] (fun ω ↦ gradPhi (X i ω)) :=
        (hX_indep hji).comp (measurable_of_finite g) (measurable_of_finite gradPhi)
      exact hindep.integrable_smul
        (integrable_comp_ebmPMF (hX_meas j) (hX_law j) g)
        (integrable_comp_ebmPMF (hX_meas i) (hX_law i) gradPhi)
  have hest : ∀ ω : Ω,
      gradientEstimator φ g θ N (fun i ↦ X i ω) =
        ((N : ℝ) - 1)⁻¹ • ∑ i ∈ Finset.range N,
          (g (X i ω) • gradPhi (X i ω) -
            (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, g (X j ω) • gradPhi (X i ω)) := by
    intro ω
    rw [gradientEstimator_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_smul, mul_smul, Finset.sum_smul, Finset.smul_sum]
  have hint_sum : ∀ i : ℕ,
      Integrable (fun ω ↦ (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, g (X j ω) • gradPhi (X i ω)) μ :=
    fun i ↦ (integrable_finsetSum (Finset.range N) fun j _ ↦ hint_prod i j).smul (N : ℝ)⁻¹
  have hint_i : ∀ i : ℕ,
      Integrable (fun ω ↦ g (X i ω) • gradPhi (X i ω) -
        (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, g (X j ω) • gradPhi (X i ω)) μ := fun i ↦
    (hint_prod i i).sub (hint_sum i)
  have hterm : ∀ i ∈ Finset.range N,
      (∫ ω, (g (X i ω) • gradPhi (X i ω) -
        (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, g (X j ω) • gradPhi (X i ω)) ∂μ) =
          (((N : ℝ) - 1) / (N : ℝ)) • (A - B) := by
    intro i hi
    have hdiag : ∫ ω, g (X i ω) • gradPhi (X i ω) ∂μ = A :=
      integral_comp_ebmPMF_vec (hX_meas i) (hX_law i) (fun π ↦ g π • gradPhi π)
    have hoff : ∀ j ∈ (Finset.range N).erase i,
        ∫ ω, g (X j ω) • gradPhi (X i ω) ∂μ = B := by
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hindep : (fun ω ↦ g (X j ω)) ⟂ᵢ[μ] (fun ω ↦ gradPhi (X i ω)) :=
        (hX_indep hji).comp (measurable_of_finite g) (measurable_of_finite gradPhi)
      rw [hindep.integral_fun_smul_eq_smul_integral
        (integrable_comp_ebmPMF (hX_meas j) (hX_law j) g).aestronglyMeasurable
        (integrable_comp_ebmPMF (hX_meas i) (hX_law i) gradPhi).aestronglyMeasurable,
        integral_comp_ebmPMF_real (hX_meas j) (hX_law j) g,
        integral_comp_ebmPMF_vec (hX_meas i) (hX_law i) gradPhi]
    have hsum_j :
        (∑ j ∈ Finset.range N, ∫ ω, g (X j ω) • gradPhi (X i ω) ∂μ) =
          A + ((N : ℝ) - 1) • B := by
      rw [← Finset.add_sum_erase _ _ hi, hdiag, Finset.sum_congr rfl hoff, Finset.sum_const,
        Finset.card_erase_of_mem hi, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
        Nat.cast_sub (by omega), Nat.cast_one]
    rw [integral_sub (hint_prod i i) (hint_sum i),
      integral_smul (N : ℝ)⁻¹ (fun ω ↦ ∑ j ∈ Finset.range N, g (X j ω) • gradPhi (X i ω)),
      integral_finsetSum _ (fun j _ ↦ hint_prod i j), hdiag, hsum_j]
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have h1 : (1 - (N : ℝ)⁻¹) • A = (((N : ℝ) - 1) / (N : ℝ)) • A := by
      congr 1; field_simp
    have h2 : ((N : ℝ)⁻¹ * ((N : ℝ) - 1)) • B = (((N : ℝ) - 1) / (N : ℝ)) • B := by
      congr 1; field_simp
    rw [smul_add, smul_smul, ← sub_sub, smul_sub, ← h2, ← h1, sub_smul, one_smul]
  simp_rw [hest]
  rw [integral_smul, integral_finsetSum _ (fun i _ ↦ hint_i i),
    Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, smul_smul]
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hcoef : ((N : ℝ) - 1)⁻¹ * (N : ℝ) * (((N : ℝ) - 1) / (N : ℝ)) = 1 := by
    field_simp
  rw [hcoef, one_smul, gradient_ebmExpectedObjective_eq_cov g hφ,
    ebmExpectedObjective_cov_eq_sub]

private lemma tendsto_gradientEstimator_of_tendsto {ι Θ : Type*}
    [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {φ : Θ → Matrix ι ι ℝ} (g : Equiv.Perm ι → ℝ) {θ : Θ}
    (hφ : ∀ π : Equiv.Perm ι, DifferentiableAt ℝ (fun θ' ↦ ebmScore (φ θ') π) θ)
    (samples : ℕ → Equiv.Perm ι)
    (hg : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, g (samples i))
      atTop (𝓝 (ebmExpectation (φ θ) g)))
    (hv : Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ •
        ∑ i ∈ Finset.range N, gradient (fun θ' ↦ ebmScore (φ θ') (samples i)) θ)
      atTop
      (𝓝 (ebmVecExpectation (φ θ) (fun π ↦ gradient (fun θ' ↦ ebmScore (φ θ') π) θ))))
    (hgv : Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ •
        ∑ i ∈ Finset.range N,
          g (samples i) • gradient (fun θ' ↦ ebmScore (φ θ') (samples i)) θ)
      atTop
      (𝓝 (ebmVecExpectation (φ θ)
        (fun π ↦ g π • gradient (fun θ' ↦ ebmScore (φ θ') π) θ)))) :
    Tendsto (fun N : ℕ ↦ gradientEstimator φ g θ N samples) atTop
      (𝓝 (gradient (ebmExpectedObjective φ g) θ)) := by
  have hpref : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) - 1)) atTop (𝓝 (1 : ℝ)) := by
    have hsub : Tendsto (fun N : ℕ ↦ (N : ℝ) - 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hdiv : Tendsto (fun N : ℕ ↦ (1 : ℝ) + 1 / ((N : ℝ) - 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsub)
    rw [add_zero] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hN1 : (N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    field_simp
    ring
  have hcomb := hpref.smul (hgv.sub (hg.smul hv))
  rw [one_smul, ← ebmExpectedObjective_cov_eq_sub,
    ← gradient_ebmExpectedObjective_eq_cov g hφ] at hcomb
  simpa only [← gradientEstimator_eq_cov_empirical] using hcomb

/-- Almost-sure consistency of `gradientEstimator` (`thm:unbiased-gradient-estimator`). -/
theorem thm_unbiased_gradient_estimator_consistent {ι Θ Ω : Type*}
    [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : Θ → Matrix ι ι ℝ} (g : Equiv.Perm ι → ℝ) {θ : Θ} {X : ℕ → Ω → Equiv.Perm ι}
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : Pairwise ((· ⟂ᵢ[μ] ·) on X))
    (hX_law : ∀ i, μ.map (X i) = (ebmPMF (φ θ)).toMeasure)
    (hφ : ∀ π : Equiv.Perm ι, DifferentiableAt ℝ (fun θ' ↦ ebmScore (φ θ') π) θ) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ gradientEstimator φ g θ N (fun i ↦ X i ω)) atTop
      (𝓝 (gradient (ebmExpectedObjective φ g) θ)) := by
  let _ : MeasurableSpace Θ := borel Θ
  have _ : BorelSpace Θ := ⟨rfl⟩
  let gradPhi : Equiv.Perm ι → Θ := fun π ↦ gradient (fun θ' ↦ ebmScore (φ θ') π) θ
  have hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) μ μ := fun i ↦
    ⟨(hX_meas i).aemeasurable, (hX_meas 0).aemeasurable, by rw [hX_law i, hX_law 0]⟩
  have hg_ae : ∀ᵐ ω ∂μ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, g (X i ω))
        atTop (𝓝 (ebmExpectation (φ θ) g)) := by
    have hslln := strong_law_ae_real (fun i ω ↦ g (X i ω))
      (integrable_comp_ebmPMF (hX_meas 0) (hX_law 0) g)
      (fun i j hij ↦ (hX_indep hij).comp (measurable_of_finite g) (measurable_of_finite g))
      (fun i ↦ (hident i).comp (measurable_of_finite g))
    rw [integral_comp_ebmPMF_real (hX_meas 0) (hX_law 0) g] at hslln
    filter_upwards [hslln] with ω hω
    simpa only [div_eq_inv_mul] using hω
  have hv_ae : ∀ᵐ ω ∂μ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, gradPhi (X i ω))
        atTop (𝓝 (ebmVecExpectation (φ θ) gradPhi)) := by
    have hslln := strong_law_ae (fun i ω ↦ gradPhi (X i ω))
      (integrable_comp_ebmPMF (hX_meas 0) (hX_law 0) gradPhi)
      (fun i j hij ↦
        (hX_indep hij).comp (measurable_of_finite gradPhi) (measurable_of_finite gradPhi))
      (fun i ↦ (hident i).comp (measurable_of_finite gradPhi))
    rwa [integral_comp_ebmPMF_vec (hX_meas 0) (hX_law 0) gradPhi] at hslln
  have hgv_ae : ∀ᵐ ω ∂μ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, g (X i ω) • gradPhi (X i ω))
        atTop (𝓝 (ebmVecExpectation (φ θ) (fun π ↦ g π • gradPhi π))) := by
    let f : Equiv.Perm ι → Θ := fun π ↦ g π • gradPhi π
    have hslln := strong_law_ae (fun i ω ↦ f (X i ω))
      (integrable_comp_ebmPMF (hX_meas 0) (hX_law 0) f)
      (fun i j hij ↦ (hX_indep hij).comp (measurable_of_finite f) (measurable_of_finite f))
      (fun i ↦ (hident i).comp (measurable_of_finite f))
    rwa [integral_comp_ebmPMF_vec (hX_meas 0) (hX_law 0) f] at hslln
  filter_upwards [hg_ae, hv_ae, hgv_ae] with ω hωg hωv hωgv
  exact tendsto_gradientEstimator_of_tendsto g hφ (fun i ↦ X i ω) hωg hωv hωgv

/-- Unbiasedness instantiated on the canonical countable product space `Measure.infinitePi`. -/
theorem thm_unbiased_gradient_estimator_unbiased_infinitePi {ι Θ : Type*}
    [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {φ : Θ → Matrix ι ι ℝ} (g : Equiv.Perm ι → ℝ) {θ : Θ}
    (hφ : ∀ π : Equiv.Perm ι, DifferentiableAt ℝ (fun θ' ↦ ebmScore (φ θ') π) θ)
    {N : ℕ} (hN : 2 ≤ N) :
    ∫ ω, gradientEstimator φ g θ N (fun i ↦ ω i)
        ∂(Measure.infinitePi fun _ : ℕ ↦ (ebmPMF (φ θ)).toMeasure) =
      gradient (ebmExpectedObjective φ g) θ :=
  thm_unbiased_gradient_estimator_unbiased g
    (X := fun i (ω : ℕ → Equiv.Perm ι) ↦ ω i)
    (fun i ↦ measurable_pi_apply i)
    (pairwise_indepFun_of_iIndepFun (TauCeti.Probability.iIndepFun_eval_infinitePi _))
    (fun i ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ (ebmPMF (φ θ)).toMeasure) i)
    hφ hN

/-- Almost-sure consistency instantiated on the canonical countable product space
`Measure.infinitePi` via `TauCeti.Probability.strong_law_ae_infinitePi`. -/
theorem thm_unbiased_gradient_estimator_consistent_infinitePi {ι Θ : Type*}
    [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {φ : Θ → Matrix ι ι ℝ} (g : Equiv.Perm ι → ℝ) {θ : Θ}
    (hφ : ∀ π : Equiv.Perm ι, DifferentiableAt ℝ (fun θ' ↦ ebmScore (φ θ') π) θ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (ebmPMF (φ θ)).toMeasure),
      Tendsto (fun N : ℕ ↦ gradientEstimator φ g θ N (fun i ↦ ω i)) atTop
        (𝓝 (gradient (ebmExpectedObjective φ g) θ)) := by
  let _ : MeasurableSpace Θ := borel Θ
  have _ : BorelSpace Θ := ⟨rfl⟩
  let Q : Measure (Equiv.Perm ι) := (ebmPMF (φ θ)).toMeasure
  let gradPhi : Equiv.Perm ι → Θ := fun π ↦ gradient (fun θ' ↦ ebmScore (φ θ') π) θ
  have hg_ae : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, g (ω i))
        atTop (𝓝 (ebmExpectation (φ θ) g)) := by
    have hslln := TauCeti.Probability.strong_law_ae_infinitePi Q (Integrable.of_finite (f := g))
    rw [integral_ebmPMF_eq_ebmExpectation] at hslln
    simpa only [smul_eq_mul] using hslln
  have hv_ae : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, gradPhi (ω i))
        atTop (𝓝 (ebmVecExpectation (φ θ) gradPhi)) := by
    have hslln :=
      TauCeti.Probability.strong_law_ae_infinitePi Q (Integrable.of_finite (f := gradPhi))
    rwa [integral_ebmPMF_vec] at hslln
  have hgv_ae : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, g (ω i) • gradPhi (ω i))
        atTop (𝓝 (ebmVecExpectation (φ θ) (fun π ↦ g π • gradPhi π))) := by
    have hslln := TauCeti.Probability.strong_law_ae_infinitePi Q
      (Integrable.of_finite (f := fun π ↦ g π • gradPhi π))
    rwa [integral_ebmPMF_vec] at hslln
  filter_upwards [hg_ae, hv_ae, hgv_ae] with ω hωg hωv hωgv
  exact tendsto_gradientEstimator_of_tendsto g hφ (fun i ↦ ω i) hωg hωv hωgv

end Theorem2

/-! ### Non-vacuity and concrete `Fin 2`, `Θ = ℝ` witness -/

section Witnesses

/-- Concrete `Fin 2`, `Θ = ℝ` non-vacuity witness verifying joint satisfiability of all
hypotheses of `thm_unbiased_gradient_estimator_unbiased` (at `N = 2`) and
`thm_unbiased_gradient_estimator_consistent`, and computing
`gradient (ebmExpectedObjective φ g) 0 = 1 / 4`. -/
theorem gradientEstimator_fin_two_witness :
    let φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun θ ↦ Matrix.of ![![θ, 0], ![0, 0]]
    let g : Equiv.Perm (Fin 2) → ℝ := fun π ↦ if π = 1 then 1 else 0
    (∀ i j : Fin 2, DifferentiableAt ℝ (fun θ' ↦ φ θ' i j) 0) ∧
      (∀ π : Equiv.Perm (Fin 2), DifferentiableAt ℝ (fun θ' ↦ ebmScore (φ θ') π) 0) ∧
      gradient (ebmExpectedObjective φ g) 0 = 1 / 4 ∧
      ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω)
          (_ : IsProbabilityMeasure μ) (X : ℕ → Ω → Equiv.Perm (Fin 2)),
        (∀ i, Measurable (X i)) ∧
          Pairwise ((· ⟂ᵢ[μ] ·) on X) ∧
          (∀ i, μ.map (X i) = (ebmPMF (φ 0)).toMeasure) ∧
          ∫ ω, gradientEstimator φ g 0 2 (fun i ↦ X i ω) ∂μ = 1 / 4 ∧
          ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ gradientEstimator φ g 0 N (fun i ↦ X i ω)) atTop
            (𝓝 (1 / 4)) := by
  intro φ g
  have hentry : ∀ i j : Fin 2, DifferentiableAt ℝ (fun θ' ↦ φ θ' i j) 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [φ]
  have hscore : ∀ π : Equiv.Perm (Fin 2), DifferentiableAt ℝ (fun θ' ↦ ebmScore (φ θ') π) 0 :=
    differentiableAt_ebmScore_of_entrywise hentry
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ s := by decide
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, s} := by
    refine (Finset.eq_univ_of_card ({1, s} : Finset (Equiv.Perm (Fin 2))) ?_).symm
    rw [Finset.card_pair hne, Fintype.card_perm, Fintype.card_fin]
    norm_num
  have hscore1 : ∀ θ' : ℝ, ebmScore (φ θ') 1 = θ' := fun θ' ↦ by
    simp [ebmScore_apply, Fin.sum_univ_two, φ]
  have hscores : ∀ θ' : ℝ, ebmScore (φ θ') s = 0 := fun θ' ↦ by
    simp [ebmScore_apply, Fin.sum_univ_two, φ, s]
  have hgrad1 : gradient (fun θ' ↦ ebmScore (φ θ') 1) 0 = 1 := by
    have : (fun θ' : ℝ ↦ ebmScore (φ θ') 1) = id := funext hscore1
    rw [this]
    exact (hasDerivAt_id (0 : ℝ)).hasGradientAt'.gradient
  have hgrads : gradient (fun θ' ↦ ebmScore (φ θ') s) 0 = 0 := by
    have : (fun θ' : ℝ ↦ ebmScore (φ θ') s) = fun _ ↦ (0 : ℝ) := funext hscores
    rw [this]
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasGradientAt'.gradient
  have hpart : ebmPartition (φ 0) = 2 := by
    rw [ebmPartition_apply, huniv, Finset.sum_pair hne, hscore1 0, hscores 0, Real.exp_zero]
    norm_num
  have hp1 : ebmProb (φ 0) 1 = 1 / 2 := by
    rw [ebmProb_apply, hscore1 0, Real.exp_zero, hpart]
  have hps : ebmProb (φ 0) s = 1 / 2 := by
    rw [ebmProb_apply, hscores 0, Real.exp_zero, hpart]
  have hexp_g : ebmExpectation (φ 0) g = 1 / 2 := by
    rw [ebmExpectation_apply, huniv, Finset.sum_pair hne, hp1, hps]
    simp [g, hne.symm]
  have hgrad_obj : gradient (ebmExpectedObjective φ g) 0 = 1 / 4 := by
    rw [gradient_ebmExpectedObjective_eq_cov g hscore, ebmVecExpectation_apply, huniv,
      Finset.sum_pair hne, hp1, hps, hexp_g, hgrad1, hgrads]
    simp [g, hne.symm]
    norm_num
  refine ⟨hentry, hscore, hgrad_obj, ?_⟩
  let Q : Measure (Equiv.Perm (Fin 2)) := (ebmPMF (φ 0)).toMeasure
  let μ : Measure (ℕ → Equiv.Perm (Fin 2)) := Measure.infinitePi fun _ : ℕ ↦ Q
  refine ⟨ℕ → Equiv.Perm (Fin 2), MeasurableSpace.pi, μ, inferInstance,
    fun i ω ↦ ω i, fun i ↦ measurable_pi_apply i,
    pairwise_indepFun_of_iIndepFun (TauCeti.Probability.iIndepFun_eval_infinitePi _),
    fun i ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ Q) i, ?_, ?_⟩
  · rw [← hgrad_obj]
    exact thm_unbiased_gradient_estimator_unbiased_infinitePi g hscore (N := 2) (by decide)
  · rw [← hgrad_obj]
    exact thm_unbiased_gradient_estimator_consistent_infinitePi g hscore

end Witnesses

end Papers.arxiv_2604_20109
