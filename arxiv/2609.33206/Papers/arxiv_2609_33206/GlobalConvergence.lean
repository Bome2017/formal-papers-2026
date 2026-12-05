module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Michael W. Mahoney, Sen Na, "An
   Adaptive, Parallel, and Inexact Newton Method for Large-scale Nonlinear Optimal Control",
   arXiv:2609.33206, https://arxiv.org/abs/2609.33206. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33206.Stabilization

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Global Convergence of the Adaptive Overlapping Temporal Decomposition Method

Formalizes Theorem 1 (`thm:global`, global convergence of the KKT residual and uniform lower bound
on the Armijo backtracking step sizes) of Luke Bhan, Michael W. Mahoney, and Sen Na, *An Adaptive,
Parallel, and Inexact Newton Method for Large-scale Nonlinear Optimal Control* (`arXiv:2609.33206`),
proved under standard Lean axioms.

## Main declarations

- `norm_dir_le_two_mul_globalKKTInvBound`: uniform bound on the inexact Newton step norm in terms
  of the exact KKT inverse bound and KKT gradient norm
- `theorem_global_convergence_stepSize_lower_bound`: uniform positive lower bound on all accepted
  Armijo backtracking step sizes and verification of the Armijo condition at every iteration
- `summable_sq_norm_gradL`: summability and explicit telescoping bound for the squared KKT
  residual norms after parameter stabilization
- `theorem_global_convergence`: global Armijo step-size existence in `(0, 1]` and convergence
  `‖ocp.gradL (E.w τ)‖ → 0`
- `exists_kkt_accumulation_point`: existence of a KKT accumulation point in the compact domain
-/

public section

namespace Papers.arxiv_2609_33206

open Filter
open scoped InnerProductSpace BigOperators

section StepSizeAndDescent

variable {N M n_x n_u : ℕ} [NeZero n_x]
variable {ocp : NonlinearOCP N n_x n_u} {P : HorizonPartition N M} {hM : 0 < M}
variable {T : AOTDTuning} {γ_RH γ_C Υ_U : ℝ} {t_C : ℕ}

/-- Uniform inexact-direction norm bound
`‖E.dir τ‖ ≤ 2 * globalKKTInvBound γ_RH γ_C t_C Υ_U * ‖ocp.gradL (E.w τ)‖` along an execution
satisfying the uniform reduced-Hessian, controllability, boundedness, and regularity hypotheses. -/
theorem norm_dir_le_two_mul_globalKKTInvBound
    (E : AOTDExecution ocp P hM T γ_RH) {D : CompactDomain N n_x n_u}
    (hRH : UniformReducedHessian ocp E.w E.B γ_RH)
    (hCtrl : UniformControllability ocp E.w γ_C t_C)
    (hBdd : UniformBoundedness ocp E.w E.B Υ_U)
    (hComp : CompactnessRegularity ocp E.w E.dir D Υ_U) (τ : ℕ) :
    ‖E.dir τ‖ ≤ 2 * globalKKTInvBound γ_RH γ_C t_C Υ_U * ‖ocp.gradL (E.w τ)‖ := by
  obtain ⟨hγRH, _⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, _⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  have hDyn := ((compactnessRegularity_iff _ _ _ _ _).mp hComp).2.2.2.1
  have hσ : 0 < (ocp.constraintJac (kktPrimal (E.w τ))).minRowSingularValue :=
    lt_of_lt_of_le (sigmaMinLower_pos hγC ht1 hΥ) (sigmaMinLower_le_constraintJac hCtrl hBdd hDyn τ)
  have hεlt : E.ε τ < 1 := E.ε_lt_one τ hγRH hσ
  have h1 := norm_le_one_add_mul_norm_exactNewtonDir hRH hCtrl hBdd hDyn τ (E.ε_nonneg τ)
    (E.accuracy_holds τ)
  have h2 := norm_exactNewtonDir_le_globalKKTInvBound hRH hCtrl hBdd hDyn τ
  set s := exactNewtonDir (blockDiagHessian (E.B τ)) (ocp.constraintJac (kktPrimal (E.w τ)))
    (ocp.gradL (E.w τ))
  calc
    ‖E.dir τ‖ ≤ (1 + E.ε τ) * ‖s‖ := h1
    _ ≤ 2 * ‖s‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg s)
    _ ≤ 2 * (globalKKTInvBound γ_RH γ_C t_C Υ_U * ‖ocp.gradL (E.w τ)‖) :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = 2 * globalKKTInvBound γ_RH γ_C t_C Υ_U * ‖ocp.gradL (E.w τ)‖ := by ring

private lemma exists_uniform_augL_taylor_bound
    (E : AOTDExecution ocp P hM T γ_RH) {D : CompactDomain N n_x n_u}
    (hComp : CompactnessRegularity ocp E.w E.dir D Υ_U) {τBar : ℕ}
    (hη₁_stab : ∀ τ ≥ τBar, E.η₁ τ = E.η₁ τBar)
    (hη₂_stab : ∀ τ ≥ τBar, E.η₂ τ = E.η₂ τBar) :
    ∃ Υ_η > 0, ∀ (τ : ℕ) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
      ocp.augLagrangian (E.η₁ τ) (E.η₂ τ) (E.w τ + α • E.dir τ) ≤
        ocp.augLagrangian (E.η₁ τ) (E.η₂ τ) (E.w τ) +
          α * ⟪ocp.gradAugL (E.η₁ τ) (E.η₂ τ) (E.w τ), E.dir τ⟫_ℝ +
          (α ^ 2 * Υ_η / 2) * ‖E.dir τ‖ ^ 2 := by
  obtain ⟨hSeg, hStage, hTerm, hDyn, _⟩ := (compactnessRegularity_iff _ _ _ _ _).mp hComp
  have hEach : ∀ k : Fin (τBar + 1), ∃ Υ > 0,
      ∀ (w d : EuclideanSpace ℝ (KKTIdx N n_x n_u)),
        (∀ t ∈ Set.Icc (0 : ℝ) 1, w + t • d ∈ D.toSet) →
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          ocp.augLagrangian (E.η₁ k.val) (E.η₂ k.val) (w + α • d) ≤
            ocp.augLagrangian (E.η₁ k.val) (E.η₂ k.val) w +
              α * ⟪ocp.gradAugL (E.η₁ k.val) (E.η₂ k.val) w, d⟫_ℝ +
              (α ^ 2 * Υ / 2) * ‖d‖ ^ 2 := fun k ↦
    ocp.exists_augL_taylor_bound_on_compact hStage hTerm hDyn D (E.η₁ k.val) (E.η₂ k.val)
  choose Υfn hΥpos hΥbound using hEach
  let Υ_η : ℝ := Finset.univ.sup' Finset.univ_nonempty Υfn
  have hΥ_ge : ∀ k : Fin (τBar + 1), Υfn k ≤ Υ_η := fun k ↦
    Finset.le_sup' Υfn (Finset.mem_univ k)
  have hΥ_η_pos : 0 < Υ_η :=
    lt_of_lt_of_le (hΥpos ⟨0, Nat.zero_lt_succ τBar⟩) (hΥ_ge ⟨0, Nat.zero_lt_succ τBar⟩)
  refine ⟨Υ_η, hΥ_η_pos, fun τ α hα ↦ ?_⟩
  let k : Fin (τBar + 1) := if h : τ ≤ τBar then ⟨τ, Nat.lt_succ_of_le h⟩ else Fin.last τBar
  have hη₁_eq : E.η₁ τ = E.η₁ k.val := by
    dsimp only [k]
    split_ifs with h
    · rfl
    · exact hη₁_stab τ (Nat.le_of_not_ge h)
  have hη₂_eq : E.η₂ τ = E.η₂ k.val := by
    dsimp only [k]
    split_ifs with h
    · rfl
    · exact hη₂_stab τ (Nat.le_of_not_ge h)
  rw [hη₁_eq, hη₂_eq]
  have hQuad := hΥbound k (E.w τ) (E.dir τ) (fun t ht ↦ hSeg τ t ht) α hα
  have hExtra : (α ^ 2 * Υfn k / 2) * ‖E.dir τ‖ ^ 2 ≤ (α ^ 2 * Υ_η / 2) * ‖E.dir τ‖ ^ 2 := by
    have hcoeff : α ^ 2 * Υfn k / 2 ≤ α ^ 2 * Υ_η / 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hΥ_ge k) (sq_nonneg α)) (by norm_num)
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  linarith

private lemma augL_quadratic_descent_bound
    (E : AOTDExecution ocp P hM T γ_RH) {D : CompactDomain N n_x n_u}
    (hRH : UniformReducedHessian ocp E.w E.B γ_RH)
    (hCtrl : UniformControllability ocp E.w γ_C t_C)
    (hBdd : UniformBoundedness ocp E.w E.B Υ_U)
    (hComp : CompactnessRegularity ocp E.w E.dir D Υ_U)
    {τBar : ℕ} {Υ_η : ℝ} (hΥ_η : 0 < Υ_η)
    (hη₂_ge : ∀ τ : ℕ, E.η₂ τBar ≤ E.η₂ τ)
    (hTaylor : ∀ (τ : ℕ) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
      ocp.augLagrangian (E.η₁ τ) (E.η₂ τ) (E.w τ + α • E.dir τ) ≤
        ocp.augLagrangian (E.η₁ τ) (E.η₂ τ) (E.w τ) +
          α * ⟪ocp.gradAugL (E.η₁ τ) (E.η₂ τ) (E.w τ), E.dir τ⟫_ℝ +
          (α ^ 2 * Υ_η / 2) * ‖E.dir τ‖ ^ 2)
    (τ : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ocp.augLagrangian (E.η₁ τ) (E.η₂ τ) (E.w τ + α • E.dir τ) ≤
      ocp.augLagrangian (E.η₁ τ) (E.η₂ τ) (E.w τ) +
        α * (1 - 4 * α * Υ_η * globalKKTInvBound γ_RH γ_C t_C Υ_U ^ 2 / E.η₂ τBar) *
          ⟪ocp.gradAugL (E.η₁ τ) (E.η₂ τ) (E.w τ), E.dir τ⟫_ℝ := by
  set Cinv := globalKKTInvBound γ_RH γ_C t_C Υ_U
  set gL := ocp.gradL (E.w τ)
  set Dτ := ⟪ocp.gradAugL (E.η₁ τ) (E.η₂ τ) (E.w τ), E.dir τ⟫_ℝ
  have hη₂Bar_pos : 0 < E.η₂ τBar := E.η₂_pos τBar
  have hDir := norm_dir_le_two_mul_globalKKTInvBound E hRH hCtrl hBdd hComp τ
  have hDirSq : ‖E.dir τ‖ ^ 2 ≤ 4 * Cinv ^ 2 * ‖gL‖ ^ 2 := by
    have hsq : ‖E.dir τ‖ ^ 2 ≤ (2 * Cinv * ‖gL‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hDir 2
    linarith [show (2 * Cinv * ‖gL‖) ^ 2 = 4 * Cinv ^ 2 * ‖gL‖ ^ 2 by ring]
  have hDesc : Dτ ≤ -(E.η₂ τ / 2) * ‖gL‖ ^ 2 :=
    (globalDescentCond_iff _ _ _ _ _).mp (E.descent_holds τ)
  have hDescBar : Dτ ≤ -(E.η₂ τBar / 2) * ‖gL‖ ^ 2 := by
    have hmono : -(E.η₂ τ / 2) * ‖gL‖ ^ 2 ≤ -(E.η₂ τBar / 2) * ‖gL‖ ^ 2 := by
      have h1 : E.η₂ τBar / 2 ≤ E.η₂ τ / 2 :=
        div_le_div_of_nonneg_right (hη₂_ge τ) (by norm_num)
      nlinarith [sq_nonneg ‖gL‖]
    exact hDesc.trans hmono
  have hGradSq : ‖gL‖ ^ 2 ≤ -(2 / E.η₂ τBar) * Dτ := by
    have hmul : E.η₂ τBar * ‖gL‖ ^ 2 ≤ -2 * Dτ := by linarith
    have hdiv : ‖gL‖ ^ 2 ≤ (-2 * Dτ) / E.η₂ τBar :=
      (le_div_iff₀' hη₂Bar_pos).mpr hmul
    linarith [show (-2 * Dτ) / E.η₂ τBar = -(2 / E.η₂ τBar) * Dτ by ring]
  have hCoeffNonneg : 0 ≤ 2 * α ^ 2 * Υ_η * Cinv ^ 2 := by positivity
  have hQuad1 : (α ^ 2 * Υ_η / 2) * ‖E.dir τ‖ ^ 2 ≤ 2 * α ^ 2 * Υ_η * Cinv ^ 2 * ‖gL‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hDirSq (by positivity : 0 ≤ α ^ 2 * Υ_η / 2)
    linarith [show (α ^ 2 * Υ_η / 2) * (4 * Cinv ^ 2 * ‖gL‖ ^ 2) =
        2 * α ^ 2 * Υ_η * Cinv ^ 2 * ‖gL‖ ^ 2 by ring]
  have hQuad2 : 2 * α ^ 2 * Υ_η * Cinv ^ 2 * ‖gL‖ ^ 2 ≤
      -(4 * α ^ 2 * Υ_η * Cinv ^ 2 / E.η₂ τBar) * Dτ := by
    have h := mul_le_mul_of_nonneg_left hGradSq hCoeffNonneg
    have heq : 2 * α ^ 2 * Υ_η * Cinv ^ 2 * (-(2 / E.η₂ τBar) * Dτ) =
        -(4 * α ^ 2 * Υ_η * Cinv ^ 2 / E.η₂ τBar) * Dτ := by ring
    linarith
  have hTay := hTaylor τ α hα
  have hAlg : α * Dτ + -(4 * α ^ 2 * Υ_η * Cinv ^ 2 / E.η₂ τBar) * Dτ =
      α * (1 - 4 * α * Υ_η * Cinv ^ 2 / E.η₂ τBar) * Dτ := by ring
  linarith

private lemma armijoCond_of_le_threshold
    (E : AOTDExecution ocp P hM T γ_RH) {D : CompactDomain N n_x n_u}
    (hRH : UniformReducedHessian ocp E.w E.B γ_RH)
    (hCtrl : UniformControllability ocp E.w γ_C t_C)
    (hBdd : UniformBoundedness ocp E.w E.B Υ_U)
    (hComp : CompactnessRegularity ocp E.w E.dir D Υ_U)
    {τBar : ℕ} {Υ_η : ℝ} (hΥ_η : 0 < Υ_η)
    (hη₂_ge : ∀ τ : ℕ, E.η₂ τBar ≤ E.η₂ τ)
    (hTaylor : ∀ (τ : ℕ) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
      ocp.augLagrangian (E.η₁ τ) (E.η₂ τ) (E.w τ + α • E.dir τ) ≤
        ocp.augLagrangian (E.η₁ τ) (E.η₂ τ) (E.w τ) +
          α * ⟪ocp.gradAugL (E.η₁ τ) (E.η₂ τ) (E.w τ), E.dir τ⟫_ℝ +
          (α ^ 2 * Υ_η / 2) * ‖E.dir τ‖ ^ 2)
    (τ : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hα_le : α ≤ (1 - T.β) * E.η₂ τBar /
      (4 * Υ_η * globalKKTInvBound γ_RH γ_C t_C Υ_U ^ 2)) :
    armijoCond ocp (E.η₁ τ) (E.η₂ τ) T.β (E.w τ) (E.dir τ) α := by
  obtain ⟨hγRH, _⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, _⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  set Cinv := globalKKTInvBound γ_RH γ_C t_C Υ_U
  set Dτ := ⟪ocp.gradAugL (E.η₁ τ) (E.η₂ τ) (E.w τ), E.dir τ⟫_ℝ
  have hCinvPos : 0 < Cinv := globalKKTInvBound_pos hγRH hγC ht1 hΥ
  have hη₂Bar_pos : 0 < E.η₂ τBar := E.η₂_pos τBar
  have hDenPos : 0 < 4 * Υ_η * Cinv ^ 2 := by positivity
  have hSlope : T.β ≤ 1 - 4 * α * Υ_η * Cinv ^ 2 / E.η₂ τBar := by
    have hmul : α * (4 * Υ_η * Cinv ^ 2) ≤ (1 - T.β) * E.η₂ τBar :=
      (le_div_iff₀ hDenPos).mp hα_le
    have hdiv : 4 * α * Υ_η * Cinv ^ 2 / E.η₂ τBar ≤ 1 - T.β := by
      rw [div_le_iff₀ hη₂Bar_pos]
      linarith [show 4 * α * Υ_η * Cinv ^ 2 = α * (4 * Υ_η * Cinv ^ 2) by ring]
    linarith
  have hDτ_nonpos : Dτ ≤ 0 := by
    have hDesc : Dτ ≤ -(E.η₂ τ / 2) * ‖ocp.gradL (E.w τ)‖ ^ 2 :=
      (globalDescentCond_iff _ _ _ _ _).mp (E.descent_holds τ)
    have hη₂_pos : 0 < E.η₂ τ := E.η₂_pos τ
    nlinarith [sq_nonneg ‖ocp.gradL (E.w τ)‖]
  have hQuad := augL_quadratic_descent_bound E hRH hCtrl hBdd hComp hΥ_η hη₂_ge hTaylor τ hα
  have hαD_nonpos : α * Dτ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα.1 hDτ_nonpos
  have hProd : α * (1 - 4 * α * Υ_η * Cinv ^ 2 / E.η₂ τBar) * Dτ ≤ α * T.β * Dτ := by
    have h := mul_le_mul_of_nonpos_left hSlope hαD_nonpos
    linarith [show (α * Dτ) * (1 - 4 * α * Υ_η * Cinv ^ 2 / E.η₂ τBar) =
        α * (1 - 4 * α * Υ_η * Cinv ^ 2 / E.η₂ τBar) * Dτ by ring,
      show (α * Dτ) * T.β = α * T.β * Dτ by ring]
  rw [armijoCond_iff]
  linarith

/-- Uniform positive lower bound on the backtracking Armijo step sizes: there exists `αMin > 0`
such that every iteration accepts a step size in `[αMin, 1]` satisfying the Armijo condition. -/
theorem theorem_global_convergence_stepSize_lower_bound
    (E : AOTDExecution ocp P hM T γ_RH) {D : CompactDomain N n_x n_u}
    (hRH : UniformReducedHessian ocp E.w E.B γ_RH)
    (hCtrl : UniformControllability ocp E.w γ_C t_C)
    (hBdd : UniformBoundedness ocp E.w E.B Υ_U)
    (hComp : CompactnessRegularity ocp E.w E.dir D Υ_U)
    (hμ : muBar γ_C t_C Υ_U ≤ T.μ) :
    ∃ αMin > 0, ∀ τ : ℕ,
      αMin ≤ E.stepSize τ ∧ E.stepSize τ ≤ 1 ∧
        armijoCond ocp (E.η₁ τ) (E.η₂ τ) T.β (E.w τ) (E.dir τ) (E.stepSize τ) := by
  obtain ⟨hγRH, _⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, _⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  obtain ⟨τBar, hStab, _, _⟩ := lemma_parameter_stabilization E hRH hCtrl hBdd hComp hμ
  have hη₁_stab : ∀ τ ≥ τBar, E.η₁ τ = E.η₁ τBar := fun τ hτ ↦ (hStab τ hτ).1
  have hη₂_stab : ∀ τ ≥ τBar, E.η₂ τ = E.η₂ τBar := fun τ hτ ↦ (hStab τ hτ).2.1
  have hη₂_ge : ∀ τ : ℕ, E.η₂ τBar ≤ E.η₂ τ := E.η₂_ge_stabilized hη₂_stab
  obtain ⟨Υ_η, hΥ_η, hTaylor⟩ :=
    exists_uniform_augL_taylor_bound E hComp hη₁_stab hη₂_stab
  set Cinv := globalKKTInvBound γ_RH γ_C t_C Υ_U
  have hCinvPos : 0 < Cinv := globalKKTInvBound_pos hγRH hγC ht1 hΥ
  have hη₂Bar_pos : 0 < E.η₂ τBar := E.η₂_pos τBar
  have hOneSubβ : 0 < 1 - T.β := by linarith [T.β_lt_half]
  set αStar : ℝ := min 1 ((1 - T.β) * E.η₂ τBar / (4 * Υ_η * Cinv ^ 2))
  have hαStar_pos : 0 < αStar :=
    lt_min zero_lt_one (div_pos (mul_pos hOneSubβ hη₂Bar_pos) (by positivity))
  have hαStar_le_one : αStar ≤ 1 := min_le_left _ _
  refine ⟨T.δ * αStar, mul_pos T.δ_pos hαStar_pos, fun τ ↦ ?_⟩
  let φ : ℝ → ℝ := fun α ↦ ocp.augLagrangian (E.η₁ τ) (E.η₂ τ) (E.w τ + α • E.dir τ)
  set Dτ := ⟪ocp.gradAugL (E.η₁ τ) (E.η₂ τ) (E.w τ), E.dir τ⟫_ℝ
  have hφ0 : φ 0 = ocp.augLagrangian (E.η₁ τ) (E.η₂ τ) (E.w τ) := by
    simp [φ]
  have hArm : ∀ α ∈ Set.Ioc (0 : ℝ) αStar, φ α ≤ φ 0 + T.β * α * Dτ := fun α hα ↦ by
    have hA := armijoCond_of_le_threshold E hRH hCtrl hBdd hComp hΥ_η hη₂_ge hTaylor τ
      ⟨hα.1.le, hα.2.trans hαStar_le_one⟩ (hα.2.trans (min_le_right _ _))
    rw [armijoCond_iff] at hA
    rw [hφ0]
    linarith [show T.β * α * Dτ = α * T.β * Dτ by ring]
  have hBack := Optimization.min_one_mul_le_pow_backtrackArmijoExp T.δ_pos T.δ_lt_one
    hαStar_pos hArm
  have hMin := Optimization.mul_le_pow_backtrackArmijoExp T.δ_pos T.δ_lt_one hαStar_pos
    hαStar_le_one hArm
  have hSpec := Optimization.backtrackArmijoExp_spec hBack.1
  have hStepEq : E.stepSize τ = T.δ ^ Optimization.backtrackArmijoExp φ T.δ T.β Dτ := by
    rw [E.stepSize_def, armijoStepSize_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [hStepEq]; exact hMin
  · rw [hStepEq]; exact pow_le_one₀ T.δ_pos.le T.δ_lt_one.le
  · rw [armijoCond_iff, hStepEq]
    change φ (T.δ ^ Optimization.backtrackArmijoExp φ T.δ T.β Dτ) ≤
      ocp.augLagrangian (E.η₁ τ) (E.η₂ τ) (E.w τ) +
        T.δ ^ Optimization.backtrackArmijoExp φ T.δ T.β Dτ * T.β * Dτ
    rw [← hφ0]
    linarith [show T.β * T.δ ^ Optimization.backtrackArmijoExp φ T.δ T.β Dτ * Dτ =
      T.δ ^ Optimization.backtrackArmijoExp φ T.δ T.β Dτ * T.β * Dτ by ring]

end StepSizeAndDescent

section GlobalConvergenceTheorem

variable {N M n_x n_u : ℕ} [NeZero n_x]
variable {ocp : NonlinearOCP N n_x n_u} {P : HorizonPartition N M} {hM : 0 < M}
variable {T : AOTDTuning} {γ_RH γ_C Υ_U : ℝ} {t_C : ℕ}

/-- Summability of the squared KKT residual norms after parameter stabilization, together with the
telescoping upper bound in terms of the stabilized merit function drop. -/
theorem summable_sq_norm_gradL
    (E : AOTDExecution ocp P hM T γ_RH) {D : CompactDomain N n_x n_u}
    (hRH : UniformReducedHessian ocp E.w E.B γ_RH)
    (hCtrl : UniformControllability ocp E.w γ_C t_C)
    (hBdd : UniformBoundedness ocp E.w E.B Υ_U)
    (hComp : CompactnessRegularity ocp E.w E.dir D Υ_U)
    (hμ : muBar γ_C t_C Υ_U ≤ T.μ) :
    ∃ (τBar : ℕ) (αMin LMin : ℝ),
      0 < αMin ∧
      (∀ w ∈ D.toSet, LMin ≤ ocp.augLagrangian (E.η₁ τBar) (E.η₂ τBar) w) ∧
      Summable (fun k : ℕ ↦ ‖ocp.gradL (E.w (τBar + k))‖ ^ 2) ∧
      ∑' k : ℕ, ‖ocp.gradL (E.w (τBar + k))‖ ^ 2 ≤
        2 / (E.η₂ τBar * αMin * T.β) *
          (ocp.augLagrangian (E.η₁ τBar) (E.η₂ τBar) (E.w τBar) - LMin) := by
  obtain ⟨hSeg, hStage, hTerm, hDyn, _⟩ := (compactnessRegularity_iff _ _ _ _ _).mp hComp
  obtain ⟨τBar, hStab, _, _⟩ := lemma_parameter_stabilization E hRH hCtrl hBdd hComp hμ
  obtain ⟨αMin, hαMin_pos, hStep⟩ :=
    theorem_global_convergence_stepSize_lower_bound E hRH hCtrl hBdd hComp hμ
  set η₁Star := E.η₁ τBar
  set η₂Star := E.η₂ τBar
  have hη₂Star_pos : 0 < η₂Star := E.η₂_pos τBar
  have hIterInD : ∀ τ : ℕ, E.w τ ∈ D.toSet := fun τ ↦ by
    simpa using hSeg τ 0 ⟨le_rfl, zero_le_one⟩
  have hDne : D.toSet.Nonempty := ⟨E.w 0, hIterInD 0⟩
  obtain ⟨LMin, hLMin⟩ :=
    ocp.exists_min_augL_on_compact hStage hTerm hDyn D hDne η₁Star η₂Star
  let Lseq : ℕ → ℝ := fun k ↦ ocp.augLagrangian η₁Star η₂Star (E.w (τBar + k))
  set c : ℝ := αMin * T.β * η₂Star / 2
  have hβ_pos : 0 < T.β := T.β_pos
  have hc_pos : 0 < c := by positivity
  have hDec : ∀ k : ℕ, c * ‖ocp.gradL (E.w (τBar + k))‖ ^ 2 ≤ Lseq k - Lseq (k + 1) := by
    intro k
    have hge : τBar + k ≥ τBar := Nat.le_add_right τBar k
    have hη₁ : E.η₁ (τBar + k) = η₁Star := (hStab (τBar + k) hge).1
    have hη₂ : E.η₂ (τBar + k) = η₂Star := (hStab (τBar + k) hge).2.1
    obtain ⟨hαMin_le, _, hArm⟩ := hStep (τBar + k)
    have hArm' : ocp.augLagrangian η₁Star η₂Star (E.w (τBar + k + 1)) ≤
        ocp.augLagrangian η₁Star η₂Star (E.w (τBar + k)) +
          E.stepSize (τBar + k) * T.β *
            ⟪ocp.gradAugL η₁Star η₂Star (E.w (τBar + k)), E.dir (τBar + k)⟫_ℝ := by
      rw [E.w_succ (τBar + k)]
      simpa [hη₁, hη₂] using (armijoCond_iff _ _ _ _ _ _ _).mp hArm
    have hDesc : ⟪ocp.gradAugL η₁Star η₂Star (E.w (τBar + k)), E.dir (τBar + k)⟫_ℝ ≤
        -(η₂Star / 2) * ‖ocp.gradL (E.w (τBar + k))‖ ^ 2 := by
      simpa [hη₁, hη₂] using (globalDescentCond_iff _ _ _ _ _).mp (E.descent_holds (τBar + k))
    have hDnonpos : ⟪ocp.gradAugL η₁Star η₂Star (E.w (τBar + k)), E.dir (τBar + k)⟫_ℝ ≤ 0 := by
      nlinarith [sq_nonneg ‖ocp.gradL (E.w (τBar + k))‖]
    have hProd1 : E.stepSize (τBar + k) * T.β *
        ⟪ocp.gradAugL η₁Star η₂Star (E.w (τBar + k)), E.dir (τBar + k)⟫_ℝ ≤
        αMin * T.β * ⟪ocp.gradAugL η₁Star η₂Star (E.w (τBar + k)), E.dir (τBar + k)⟫_ℝ :=
      mul_le_mul_of_nonpos_right
        (mul_le_mul_of_nonneg_right hαMin_le hβ_pos.le) hDnonpos
    have hProd2 : αMin * T.β *
        ⟪ocp.gradAugL η₁Star η₂Star (E.w (τBar + k)), E.dir (τBar + k)⟫_ℝ ≤
        -c * ‖ocp.gradL (E.w (τBar + k))‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hDesc (mul_pos hαMin_pos hβ_pos).le
      linarith [show αMin * T.β * (-(η₂Star / 2) * ‖ocp.gradL (E.w (τBar + k))‖ ^ 2) =
        -c * ‖ocp.gradL (E.w (τBar + k))‖ ^ 2 by ring]
    have hStepDrop : Lseq (k + 1) ≤ Lseq k - c * ‖ocp.gradL (E.w (τBar + k))‖ ^ 2 := by
      change ocp.augLagrangian η₁Star η₂Star (E.w (τBar + (k + 1))) ≤
        ocp.augLagrangian η₁Star η₂Star (E.w (τBar + k)) - c * ‖ocp.gradL (E.w (τBar + k))‖ ^ 2
      rw [← add_assoc]
      linarith
    linarith
  have hBound : ∀ K : ℕ, ∑ k ∈ Finset.range K, ‖ocp.gradL (E.w (τBar + k))‖ ^ 2 ≤
      2 / (η₂Star * αMin * T.β) * (ocp.augLagrangian η₁Star η₂Star (E.w τBar) - LMin) := by
    intro K
    have hSum : c * ∑ k ∈ Finset.range K, ‖ocp.gradL (E.w (τBar + k))‖ ^ 2 ≤
        Lseq 0 - Lseq K := by
      calc
        c * ∑ k ∈ Finset.range K, ‖ocp.gradL (E.w (τBar + k))‖ ^ 2
            = ∑ k ∈ Finset.range K, c * ‖ocp.gradL (E.w (τBar + k))‖ ^ 2 :=
              Finset.mul_sum _ _ _
        _ ≤ ∑ k ∈ Finset.range K, (Lseq k - Lseq (k + 1)) :=
              Finset.sum_le_sum fun k _ ↦ hDec k
        _ = Lseq 0 - Lseq K := by
              simpa using Finset.sum_range_sub' Lseq K
    have hLMinK : LMin ≤ Lseq K := hLMin (E.w (τBar + K)) (hIterInD (τBar + K))
    have hL0 : Lseq 0 = ocp.augLagrangian η₁Star η₂Star (E.w τBar) := by simp [Lseq]
    have hMul : c * ∑ k ∈ Finset.range K, ‖ocp.gradL (E.w (τBar + k))‖ ^ 2 ≤
        ocp.augLagrangian η₁Star η₂Star (E.w τBar) - LMin := by linarith
    have hDiv := (le_div_iff₀' hc_pos).mpr hMul
    have hEq : (ocp.augLagrangian η₁Star η₂Star (E.w τBar) - LMin) / c =
        2 / (η₂Star * αMin * T.β) * (ocp.augLagrangian η₁Star η₂Star (E.w τBar) - LMin) := by
      have hne : η₂Star * αMin * T.β ≠ 0 := by positivity
      dsimp only [c]
      field_simp [hne]
    linarith
  have hSummable : Summable (fun k : ℕ ↦ ‖ocp.gradL (E.w (τBar + k))‖ ^ 2) :=
    summable_of_sum_range_le (fun k ↦ sq_nonneg _) hBound
  refine ⟨τBar, αMin, LMin, hαMin_pos, hLMin, hSummable, ?_⟩
  exact hSummable.tsum_le_of_sum_range_le hBound

/-- Global convergence of the adaptive overlapping temporal decomposition method:
at every iteration, the backtracking Armijo step size lies in `(0, 1]` and satisfies the Armijo
line-search condition, and the KKT residual norm converges to zero as the iteration count tends to
infinity. -/
theorem theorem_global_convergence
    (E : AOTDExecution ocp P hM T γ_RH) {D : CompactDomain N n_x n_u}
    (hRH : UniformReducedHessian ocp E.w E.B γ_RH)
    (hCtrl : UniformControllability ocp E.w γ_C t_C)
    (hBdd : UniformBoundedness ocp E.w E.B Υ_U)
    (hComp : CompactnessRegularity ocp E.w E.dir D Υ_U)
    (hμ : muBar γ_C t_C Υ_U ≤ T.μ) :
    (∀ τ : ℕ, 0 < E.stepSize τ ∧ E.stepSize τ ≤ 1 ∧
      armijoCond ocp (E.η₁ τ) (E.η₂ τ) T.β (E.w τ) (E.dir τ) (E.stepSize τ)) ∧
    Tendsto (fun τ ↦ ‖ocp.gradL (E.w τ)‖) atTop (nhds 0) := by
  obtain ⟨αMin, hαMin_pos, hStep⟩ :=
    theorem_global_convergence_stepSize_lower_bound E hRH hCtrl hBdd hComp hμ
  obtain ⟨τBar, _, _, _, _, hSummable, _⟩ :=
    summable_sq_norm_gradL E hRH hCtrl hBdd hComp hμ
  refine ⟨fun τ ↦ ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hStep τ
    exact ⟨lt_of_lt_of_le hαMin_pos h1, h2, h3⟩
  · have hSqZero : Tendsto (fun k : ℕ ↦ ‖ocp.gradL (E.w (τBar + k))‖ ^ 2) atTop (nhds 0) :=
      hSummable.tendsto_atTop_zero
    have hShift : Tendsto (fun k : ℕ ↦ ‖ocp.gradL (E.w (τBar + k))‖) atTop (nhds 0) := by
      have hCompLim := (Real.continuous_sqrt.continuousAt.tendsto).comp hSqZero
      rw [Real.sqrt_zero] at hCompLim
      exact hCompLim.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
    have hShift' : Tendsto (fun k : ℕ ↦ ‖ocp.gradL (E.w (k + τBar))‖) atTop (nhds 0) :=
      hShift.congr fun k ↦ congrArg (fun n ↦ ‖ocp.gradL (E.w n)‖) (add_comm τBar k)
    exact (tendsto_add_atTop_iff_nat τBar).mp hShift'

/-- Existence of a KKT accumulation point in the compact domain: under the global convergence
hypotheses, the iterate sequence admits a convergent subsequence whose limit lies in `D.toSet` and
satisfies the first-order KKT stationarity condition `ocp.gradL wStar = 0`. -/
theorem exists_kkt_accumulation_point
    (E : AOTDExecution ocp P hM T γ_RH) {D : CompactDomain N n_x n_u}
    (hRH : UniformReducedHessian ocp E.w E.B γ_RH)
    (hCtrl : UniformControllability ocp E.w γ_C t_C)
    (hBdd : UniformBoundedness ocp E.w E.B Υ_U)
    (hComp : CompactnessRegularity ocp E.w E.dir D Υ_U)
    (hμ : muBar γ_C t_C Υ_U ≤ T.μ) :
    ∃ wStar ∈ D.toSet, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (E.w ∘ φ) atTop (nhds wStar) ∧ ocp.gradL wStar = 0 := by
  obtain ⟨hSeg, hStage, hTerm, hDyn, _⟩ := (compactnessRegularity_iff _ _ _ _ _).mp hComp
  have hGradZero := (theorem_global_convergence E hRH hCtrl hBdd hComp hμ).2
  have hInD : ∀ τ : ℕ, E.w τ ∈ D.toSet := fun τ ↦ by
    simpa using hSeg τ 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨wStar, hwStar_mem, φ, hφ_mono, hφ_lim⟩ := D.isCompact_toSet.tendsto_subseq hInD
  have hCont : Continuous (fun w ↦ ‖ocp.gradL w‖) :=
    continuous_norm.comp (ocp.continuous_gradL hStage hTerm hDyn)
  have hNormLim : Tendsto (fun k ↦ ‖ocp.gradL (E.w (φ k))‖) atTop (nhds ‖ocp.gradL wStar‖) :=
    (hCont.continuousAt.tendsto).comp hφ_lim
  have hNormZero : Tendsto (fun k ↦ ‖ocp.gradL (E.w (φ k))‖) atTop (nhds 0) :=
    hGradZero.comp hφ_mono.tendsto_atTop
  have hEq : ‖ocp.gradL wStar‖ = 0 := tendsto_nhds_unique hNormLim hNormZero
  exact ⟨wStar, hwStar_mem, φ, hφ_mono, hφ_lim, norm_eq_zero.mp hEq⟩

end GlobalConvergenceTheorem

end Papers.arxiv_2609_33206
