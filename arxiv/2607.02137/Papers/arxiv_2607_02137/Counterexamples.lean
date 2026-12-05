/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilie Huang, Wenpin Tang, Xun Yu Zhou,
   "Adaptive Reparametrized Time for Score-Based Diffusion Sampling", arXiv:2607.02137 (v1),
   https://arxiv.org/abs/2607.02137. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02137.ActorCritic
public import Papers.arxiv_2607_02137.ArtControl
public import Papers.arxiv_2607_02137.ExamplesAndSchedules

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Joint Non-Vacuity Witness, Theorem 3(ii) Counterexample, and Sharpness Results

Constructs a concrete 2D circle-score diffusion system on `EuclideanSpace ℝ (Fin 2)` jointly
inhabiting every major theorem and algorithm component of `arXiv:2607.02137v1`, proves a
standard-Lean-axioms counterexample showing that Theorem 3(ii) (`thm_martingale` part (ii)) fails
at `λ = 0` under the standing `λ ≥ 0` assumption of `main_v1.tex:400` (justifying the `0 < lam`
repair in `MartingaleCharacterization.lean`), and proves boundary sharpness lemmas for `oneDimQ`
and `logLinearResample`.

## Main declarations

- `circleF`, `circleG`, `circleShat`, `circleV`, `circleVbar₀`, `circleXStar`, `circlePsiStar`:
  2D circle-score system with unit stiffness `‖Q(x, ψ)‖ = 1` and exact quadratic HJB solution.
- `exists_joint_art_artRl_actorCritic_witness`: joint non-degenerate non-vacuity witness linking
  Theorems 1, 2, 3(i), 3(ii), and Algorithm 1 on `EuclideanSpace ℝ (Fin 2)`.
- `counterexample_thm3_ii_zero_lam`: source-erratum counterexample demonstrating that at `λ = 0`
  all hypotheses of Theorem 3(ii) except `0 < λ` hold while `μhat ≠ improvedPolicyMean`.
- `oneDimQ_zero_eq_zero`, `not_strictMono_logLinearResample_one`: boundary sharpness theorems.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set

open scoped Topology

namespace Papers.arxiv_2607_02137

/-! ### 1. Concrete 2D Circle-Score Diffusion System (`EuclideanSpace ℝ (Fin 2)`) -/

section CircleScoreSystem

/-- Forward drift coefficient `f(τ) = 0` for the 2D circle-score benchmark (`T = 1`). -/
@[expose] def circleF (_ : ℝ) : ℝ := 0

/-- Forward diffusion coefficient `g(τ) = √2` (`g(τ)^2 / 2 = 1`) for the 2D circle-score
system. -/
@[expose] noncomputable def circleG (_ : ℝ) : ℝ := Real.sqrt 2

/-- Learned 2D score model `Shat(τ, x) = cos(τ) e₀ + sin(τ) e₁` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def circleShat (τ : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  Real.cos τ • EuclideanSpace.single 0 1 + Real.sin τ • EuclideanSpace.single 1 1

/-- Closed-form HJB value function `V(t, x, ψ) = -1 - t` (`γ = -2`, `T = 1`) for the 2D
circle-score system. -/
@[expose] def circleV (t : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) : ℝ := -1 - t

/-- Constant baseline policy evaluation value `vbar₀(t, x, ψ) = -2` (`μ₀ ≡ 0`, `γ = -2`,
`T = 1`). -/
@[expose] def circleVbar₀ (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) : ℝ := -2

/-- Optimal trajectory state `x^*(t)` from initial state `y` and physical time `φ` at time `s`
under constant rate `μ^* ≡ 1`. -/
@[expose] noncomputable def circleXFrom (s : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (φ t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  y + (Real.sin (1 - φ) - Real.sin (1 - (φ + (t - s)))) • EuclideanSpace.single 0 1 +
    (Real.cos (1 - (φ + (t - s))) - Real.cos (1 - φ)) • EuclideanSpace.single 1 1

/-- Optimal trajectory physical-time coordinate `ψ^*(t) = φ + (t - s)` under constant rate `1`. -/
@[expose] def circlePsiFrom (s φ t : ℝ) : ℝ := φ + (t - s)

/-- Optimal trajectory state `x^*(t)` starting from `(0, 0)` at `s = 0`. -/
@[expose] noncomputable def circleXStar (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  circleXFrom 0 0 0 t

/-- Optimal trajectory physical-time coordinate `ψ^*(t) = t` starting from `0` at `s = 0`. -/
@[expose] def circlePsiStar (t : ℝ) : ℝ := circlePsiFrom 0 0 t

private lemma norm_basis2_sq (a b : ℝ) :
    ‖a • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        b • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
    Fin.isValue, smul_eq_mul, zero_ne_one, one_ne_zero, ↓reduceIte, mul_one, mul_zero,
    add_zero, zero_add]

private lemma norm_basis2_unit {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ‖a • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        b • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  let v : EuclideanSpace ℝ (Fin 2) :=
    a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1
  have hsq : ‖v‖ ^ 2 = 1 := (norm_basis2_sq a b).trans h
  change ‖v‖ = 1
  nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v]

private lemma norm_basis2_le (a b : ℝ) :
    ‖a • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        b • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ ≤ |a| + |b| := by
  have he0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simp [EuclideanSpace.single]
  have he1 : ‖(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simp [EuclideanSpace.single]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he0, he1, mul_one, mul_one]

/-- Exact formula for `probFlowField 1 circleF circleG circleShat`. -/
lemma probFlowField_circle (x : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ) :
    probFlowField 1 circleF circleG circleShat x ψ =
      Real.cos (1 - ψ) • EuclideanSpace.single 0 1 +
        Real.sin (1 - ψ) • EuclideanSpace.single 1 1 := by
  rw [probFlowField_apply]
  dsimp only [circleF, circleG, circleShat]
  rw [Real.sq_sqrt zero_le_two, zero_smul, zero_add, show ((1 / 2 : ℝ) * 2) = 1 by norm_num,
    one_smul]

/-- `probFlowField 1 circleF circleG circleShat` has unit norm everywhere. -/
theorem norm_probFlowField_circle (x : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ) :
    ‖probFlowField 1 circleF circleG circleShat x ψ‖ = 1 := by
  rw [probFlowField_circle]; exact norm_basis2_unit (Real.cos_sq_add_sin_sq _)

/-- `probFlowField 1 circleF circleG circleShat` is globally `2`-Lipschitz. -/
theorem probFlowField_circle_lip (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) (ψ₁ ψ₂ : ℝ) :
    ‖probFlowField 1 circleF circleG circleShat x₁ ψ₁ -
        probFlowField 1 circleF circleG circleShat x₂ ψ₂‖ ≤ 2 * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|) := by
  rw [probFlowField_circle, probFlowField_circle]
  have hdiff :
      (Real.cos (1 - ψ₁) • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
          Real.sin (1 - ψ₁) • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) -
        (Real.cos (1 - ψ₂) • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
          Real.sin (1 - ψ₂) • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) =
        (Real.cos (1 - ψ₁) - Real.cos (1 - ψ₂)) •
          (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        (Real.sin (1 - ψ₁) - Real.sin (1 - ψ₂)) •
          (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
    rw [sub_smul, sub_smul]; abel
  rw [hdiff]
  have hcos : |Real.cos (1 - ψ₁) - Real.cos (1 - ψ₂)| ≤ |ψ₁ - ψ₂| :=
    (Real.abs_cos_sub_cos_le _ _).trans_eq <| by
      rw [show (1 - ψ₁) - (1 - ψ₂) = -(ψ₁ - ψ₂) by ring, abs_neg]
  have hsin : |Real.sin (1 - ψ₁) - Real.sin (1 - ψ₂)| ≤ |ψ₁ - ψ₂| :=
    (Real.abs_sin_sub_sin_le _ _).trans_eq <| by
      rw [show (1 - ψ₁) - (1 - ψ₂) = -(ψ₁ - ψ₂) by ring, abs_neg]
  exact (norm_basis2_le _ _).trans (by linarith [norm_nonneg (x₁ - x₂)])

/-- Exact formula for `eulerErrorCoeff 1 circleF circleG circleShat`:
`Q(x, ψ) = sin(1 - ψ) e₀ - cos(1 - ψ) e₁`. -/
lemma eulerErrorCoeff_circle (x : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ) :
    eulerErrorCoeff 1 circleF circleG circleShat x ψ =
      Real.sin (1 - ψ) • EuclideanSpace.single 0 1 +
        (-Real.cos (1 - ψ)) • EuclideanSpace.single 1 1 := by
  rw [eulerErrorCoeff_apply]
  have hdf : deriv circleF (1 - ψ) = 0 := deriv_const _ _
  have hdg : deriv circleG (1 - ψ) = 0 := deriv_const _ _
  have hdfS : fderiv ℝ (circleShat (1 - ψ)) x = 0 :=
    (hasFDerivAt_const (circleShat (1 - ψ) x) x).fderiv
  have hdS_t : deriv (fun τ ↦ circleShat τ x) (1 - ψ) =
      (-Real.sin (1 - ψ)) • EuclideanSpace.single 0 1 +
        Real.cos (1 - ψ) • EuclideanSpace.single 1 1 := by
    have h1 := ((Real.hasDerivAt_cos (1 - ψ)).smul_const
      (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))).add
      ((Real.hasDerivAt_sin (1 - ψ)).smul_const
        (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
    exact h1.deriv
  rw [hdf, hdg, hdfS, hdS_t]
  dsimp only [circleF, circleG, circleShat]
  rw [Real.sq_sqrt zero_le_two, mul_zero, show ((1 / 2 : ℝ) * 2) = 1 by norm_num]
  simp only [zero_smul, smul_zero, add_zero, zero_apply, sub_zero, one_smul, zero_sub]
  module

/-- `eulerErrorCoeff 1 circleF circleG circleShat` has unit norm everywhere (`‖Q(x, ψ)‖ = 1`). -/
theorem norm_eulerErrorCoeff_circle (x : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ) :
    ‖eulerErrorCoeff 1 circleF circleG circleShat x ψ‖ = 1 := by
  rw [eulerErrorCoeff_circle]
  exact norm_basis2_unit (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq _)

/-- `eulerErrorCoeff 1 circleF circleG circleShat` is globally `2`-Lipschitz. -/
theorem eulerErrorCoeff_circle_lip (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) (ψ₁ ψ₂ : ℝ) :
    ‖eulerErrorCoeff 1 circleF circleG circleShat x₁ ψ₁ -
        eulerErrorCoeff 1 circleF circleG circleShat x₂ ψ₂‖ ≤ 2 * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|) := by
  rw [eulerErrorCoeff_circle, eulerErrorCoeff_circle]
  have hdiff :
      (Real.sin (1 - ψ₁) • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
          (-Real.cos (1 - ψ₁)) • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) -
        (Real.sin (1 - ψ₂) • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
          (-Real.cos (1 - ψ₂)) • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) =
        (Real.sin (1 - ψ₁) - Real.sin (1 - ψ₂)) •
          (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        (Real.cos (1 - ψ₂) - Real.cos (1 - ψ₁)) •
          (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
    rw [sub_smul, sub_smul, neg_smul, neg_smul]; abel
  rw [hdiff]
  have hsin : |Real.sin (1 - ψ₁) - Real.sin (1 - ψ₂)| ≤ |ψ₁ - ψ₂| :=
    (Real.abs_sin_sub_sin_le _ _).trans_eq <| by
      rw [show (1 - ψ₁) - (1 - ψ₂) = -(ψ₁ - ψ₂) by ring, abs_neg]
  have hcos : |Real.cos (1 - ψ₂) - Real.cos (1 - ψ₁)| ≤ |ψ₁ - ψ₂| :=
    (Real.abs_cos_sub_cos_le _ _).trans_eq <| by
      rw [show (1 - ψ₂) - (1 - ψ₁) = ψ₁ - ψ₂ by ring]
  exact (norm_basis2_le _ _).trans (by linarith [norm_nonneg (x₁ - x₂)])

private lemma gradient_fun_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) x = 0 := by
  rw [gradient, (hasFDerivAt_const c x).fderiv, map_zero]

private lemma isStateTimeC1_circleV : IsStateTimeC1 (0 : ℝ) 1 circleV := by
  rw [isStateTimeC1_iff]
  have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ ↦ circleV p.1 p.2.1 p.2.2) :=
    continuous_const.sub continuous_fst
  have hdt : ∀ t (x : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ),
      deriv (fun τ ↦ circleV τ x ψ) t = -1 := fun t _ _ ↦ by
    change deriv (fun τ : ℝ ↦ (-1 : ℝ) - τ) t = -1
    exact ((hasDerivAt_id' t).const_sub (-1 : ℝ)).deriv
  have hdx : ∀ t (x : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ),
      gradient (fun y ↦ circleV t y ψ) x = 0 := fun t x _ ↦ gradient_fun_const (-1 - t) x
  have hdψ : ∀ t (x : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ),
      deriv (fun ψ' ↦ circleV t x ψ') ψ = 0 := fun _ _ _ ↦ deriv_const _ _
  refine ⟨hcont.continuousOn, ?_, ?_, ?_, fun t _ x ψ ↦
    (differentiableAt_const (-1 : ℝ)).sub differentiableAt_fst⟩
  · simpa only [hdt] using continuousOn_const
  · simpa only [hdx] using continuousOn_const
  · simpa only [hdψ] using continuousOn_const

private lemma isStateTimeC1_circleVbar₀ : IsStateTimeC1 (0 : ℝ) 1 circleVbar₀ := by
  rw [isStateTimeC1_iff]
  refine ⟨continuousOn_const, ?_, ?_, ?_, fun _ _ _ _ ↦ differentiableAt_const _⟩
  · simpa only [circleVbar₀, deriv_const] using continuousOn_const
  · simpa only [circleVbar₀, gradient_fun_const] using continuousOn_const
  · simpa only [circleVbar₀, deriv_const] using continuousOn_const

/-- `circleV` is a classical solution to the unregularized ART HJB equation on `[0, 1]` with
`γ = -2`. -/
theorem circleV_isOriginalHJB :
    IsOriginalHJBSolution 1 circleF circleG circleShat (-2) 0 circleV := by
  have hV_c1 := isStateTimeC1_circleV
  have hhjb : IsHJBStateTimeC1 (0 : ℝ) 1 circleV := hV_c1
  refine isOriginalHJBSolution_iff.mpr ⟨hhjb, fun t _ x ψ ↦ ?_, fun _ _ ↦ by norm_num [circleV]⟩
  have hdt : deriv (fun τ ↦ circleV τ x ψ) t = -1 := by
    change deriv (fun τ : ℝ ↦ (-1 : ℝ) - τ) t = -1
    exact ((hasDerivAt_id' t).const_sub (-1 : ℝ)).deriv
  have hdx : gradient (fun y ↦ circleV t y ψ) x = 0 := gradient_fun_const (-1 - t) x
  have hdψ : deriv (fun ψ' ↦ circleV t x ψ') ψ = 0 := deriv_const _ _
  have hQ_ne : eulerErrorCoeff 1 circleF circleG circleShat x ψ ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_eulerErrorCoeff_circle]; exact one_ne_zero)
  rw [hdt, hdx, hdψ, originalHamiltonian_sup_eq _ _ _ _ _ _ _ _ _ hQ_ne,
    norm_eulerErrorCoeff_circle]
  simp only [inner_zero_left, zero_add, sub_neg_eq_add]
  norm_num

/-- `circleVbar₀` solves the linear policy-evaluation PDE on `[0, 1]` for `μ₀ ≡ 0` and
`γ = -2`. -/
theorem circleVbar₀_isPolicyEval :
    IsPolicyEvalPDESolution 1 circleF circleG circleShat (-2) (fun _ _ _ ↦ 0) 0 circleVbar₀ := by
  refine isPolicyEvalPDESolution_iff.mpr ⟨isStateTimeC1_circleVbar₀, fun t _ x ψ ↦ ?_,
    fun _ _ ↦ by norm_num [circleVbar₀]⟩
  simp only [circleVbar₀, deriv_const, mul_zero, sq, sub_zero, add_zero]

/-- Both `improvedPolicyMean` of `circleVbar₀` and `hjbOptimalMean` of `circleV` equal `1`
everywhere. -/
lemma circle_optimal_mean_eq_one (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ) :
    improvedPolicyMean 1 circleF circleG circleShat (-2) circleVbar₀ t x ψ = 1 ∧
      hjbOptimalMean 1 circleF circleG circleShat (-2) circleV t x ψ = 1 := by
  have h1 : improvedPolicyMean 1 circleF circleG circleShat (-2) circleVbar₀ t x ψ = 1 := by
    rw [improvedPolicyMean_apply]
    simp only [circleVbar₀, gradient_fun_const, inner_zero_left, deriv_const, add_zero,
      norm_eulerErrorCoeff_circle]
    norm_num
  have h2 : hjbOptimalMean 1 circleF circleG circleShat (-2) circleV t x ψ = 1 := by
    rw [hjbOptimalMean_apply]
    simp only [circleV, gradient_fun_const, inner_zero_left, deriv_const, add_zero,
      norm_eulerErrorCoeff_circle]
    norm_num
  exact ⟨h1, h2⟩

/-- `(circleXFrom s y φ, circlePsiFrom s φ)` is an exploratory trajectory for constant control
mean `μ ≡ 1` starting from `(s, y, φ)`. -/
theorem circleStar_isExploratory_from (s : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) :
    circleXFrom s y φ s = y ∧ circlePsiFrom s φ s = φ ∧
      IsExploratoryTrajectory 1 circleF circleG circleShat (fun _ _ _ ↦ 1) s
        (circleXFrom s y φ) (circlePsiFrom s φ) := by
  have hx0 : circleXFrom s y φ s = y := by simp [circleXFrom]
  have hψ0 : circlePsiFrom s φ s = φ := by simp [circlePsiFrom]
  refine ⟨hx0, hψ0, isExploratoryTrajectory_iff.mpr ?_⟩
  have hx_cont : Continuous (circleXFrom s y φ) := by
    unfold circleXFrom
    fun_prop
  have hψ_cont : Continuous (circlePsiFrom s φ) := by
    unfold circlePsiFrom
    fun_prop
  have hF_cont : Continuous (fun t ↦
      (1 : ℝ) • probFlowField 1 circleF circleG circleShat (circleXFrom s y φ t)
        (circlePsiFrom s φ t)) := by
    simp_rw [one_smul, probFlowField_circle]
    fun_prop
  have hderiv : ∀ t ∈ Ioo s (1 : ℝ),
      HasDerivAt (circleXFrom s y φ)
        ((1 : ℝ) • probFlowField 1 circleF circleG circleShat (circleXFrom s y φ t)
          (circlePsiFrom s φ t)) t ∧
        HasDerivAt (circlePsiFrom s φ) 1 t := by
    intro t _
    have hψ_d : HasDerivAt (circlePsiFrom s φ) 1 t :=
      ((hasDerivAt_id' t).sub_const s).const_add φ
    have harg_d : HasDerivAt (fun τ ↦ 1 - (φ + (τ - s))) (-1) t :=
      (((hasDerivAt_id' t).sub_const s).const_add φ).const_sub (1 : ℝ)
    have hx_d : HasDerivAt (circleXFrom s y φ)
        ((Real.cos (1 - (φ + (t - s)))) •
            (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
          (Real.sin (1 - (φ + (t - s)))) •
            (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) t := by
      have h1 := (((Real.hasDerivAt_sin (1 - (φ + (t - s)))).comp t harg_d).const_sub
        (Real.sin (1 - φ))).smul_const
        (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
      have h2 := (((Real.hasDerivAt_cos (1 - (φ + (t - s)))).comp t harg_d).sub_const
        (Real.cos (1 - φ))).smul_const
        (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
      have htot := ((hasDerivAt_const t y).fun_add h1).fun_add h2
      exact htot.congr_deriv (by simp only [zero_add, mul_neg, mul_one, neg_neg])
    rw [one_smul, probFlowField_circle]
    exact ⟨hx_d, hψ_d⟩
  exact isArtTrajectory_iff.mpr ⟨hx_cont.continuousOn, hψ_cont.continuousOn,
    hF_cont.intervalIntegrable s 1, intervalIntegrable_const, hderiv⟩

/-- Constant trajectory `(fun _ ↦ y, fun _ ↦ φ)` is exploratory for `μ ≡ 0`. -/
theorem circleZero_isExploratory_from (s : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) :
    IsExploratoryTrajectory 1 circleF circleG circleShat (fun _ _ _ ↦ 0) s
      (fun _ ↦ y) (fun _ ↦ φ) := by
  rw [isExploratoryTrajectory_iff, isArtTrajectory_iff]
  simp only [zero_smul]
  exact ⟨continuousOn_const, continuousOn_const, intervalIntegrable_const,
    intervalIntegrable_const, fun t _ ↦ ⟨hasDerivAt_const t y, hasDerivAt_const t φ⟩⟩

end CircleScoreSystem

/-! ### 2. Joint Non-Degenerate Non-Vacuity Witness and Case-1 Disproof -/

section NonVacuityAndCounterexamples

/-- **Joint non-degenerate non-vacuity witness** on `EuclideanSpace ℝ (Fin 2)`: the 2D
circle-score system (`T = 1`, `γ = -2`, `λ = 1`) simultaneously satisfies:
1. HJB equivalence and value attainment (`IsOriginalHJBSolution`, `IsAuxiliaryHJBSolution`, and
   exact ART/ART-RL value `-1` along `(circleXStar, circlePsiStar)`).
2. Policy evaluation and strict policy improvement (`IsPolicyEvalPDESolution` for `μ₀ ≡ 0` with
   `circleVbar₀`, and `-2 < -1` via `thm_policy_improvement_strict`).
3. Martingale policy evaluation (`tendsto_criticOrthogonalitySum_eq_zero_of_pde` and
   `thm_martingale_policy_eval`).
4. Martingale policy improvement (`tendsto_actorOrthogonalitySum` and
   `thm_martingale_policy_improvement` at `0 < λ = 1`).
5. Actor--critic parameterization (`twoLayerAnn` with `HasPosDims`, Robbins–Monro step sizes,
   and non-constant value evaluation). -/
theorem exists_joint_art_artRl_actorCritic_witness :
    let H := EuclideanSpace ℝ (Fin 2)
    let μ₀ : ℝ → H → ℝ → ℝ := fun _ _ _ ↦ 0
    let μStar : ℝ → H → ℝ → ℝ := fun _ _ _ ↦ 1
    IsOriginalHJBSolution 1 circleF circleG circleShat (-2) 0 circleV ∧
      IsAuxiliaryHJBSolution 1 circleF circleG circleShat (-2) 1 0
        (fun t x ψ ↦ circleV t x ψ + 1 * t) ∧
      circleV 0 0 0 + 1 * 0 = artRlValueFunction 1 circleF circleG circleShat (-2) 1 0 0 0 ∧
      circleV 0 0 0 = artValueFunction 1 circleF circleG circleShat (-2) 0 0 0 ∧
      IsPolicyEvalPDESolution 1 circleF circleG circleShat (-2) μ₀ 0 circleVbar₀ ∧
      artRlObjective 1 circleF circleG circleShat (-2) 1 μ₀ (fun _ ↦ 0) (fun _ ↦ 0) 0 <
        artRlObjective 1 circleF circleG circleShat (-2) 1
          (improvedPolicyMean 1 circleF circleG circleShat (-2) circleVbar₀)
          circleXStar circlePsiStar 0 ∧
      Tendsto (fun N : ℕ ↦ criticOrthogonalitySum 1 circleF circleG circleShat (-2) μ₀ 1
        (fun t x ψ ↦ circleVbar₀ t x ψ + 1 * t) (fun _ _ _ ↦ 1) 0 N 0 0) atTop (𝓝 0) ∧
      circleVbar₀ 0 0 0 + 1 * 0 =
        artRlObjective 1 circleF circleG circleShat (-2) 1 μ₀ (fun _ ↦ 0) (fun _ ↦ 0) 0 ∧
      (∀ (η : ℝ → H → ℝ → ℝ) (M_η L_η : ℝ),
        (∀ t (x : H) (ψ : ℝ), |η t x ψ| ≤ M_η) →
        (∀ t₁ t₂ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
          |η t₁ x₁ ψ₁ - η t₂ x₂ ψ₂| ≤ L_η * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|)) →
        ∀ s ∈ Ico (0 : ℝ) 1, ∀ (y : H) (φ : ℝ),
          Tendsto (fun N : ℕ ↦ actorOrthogonalitySum 1 circleF circleG circleShat (-2) μStar 1
            (fun t x ψ ↦ circleVbar₀ t x ψ + 1 * t) η s N y φ) atTop (𝓝 (0 : ℝ))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ (x : H) (ψ : ℝ),
        μStar t x ψ = improvedPolicyMean 1 circleF circleG circleShat (-2) circleVbar₀ t x ψ) ∧
      (∃ (L_c L_a : NeuralNetwork.AffineLayer 4 3) (a : ℕ → ℝ)
        (θc₀ θa₀ : EuclideanSpace ℝ (Fin 4)),
        θc₀ ≠ 0 ∧ θa₀ ≠ 0 ∧ ProbabilityTheory.IsRobbinsMonroStepSize a ∧
        (∀ θc, (twoLayerAnn L_c θc).HasPosDims) ∧ (∀ θa, (twoLayerAnn L_a θa).HasPosDims) ∧
        paramValue (fun θc t (x : H) ψ ↦
          annScalarEval (twoLayerAnn L_c θc) Real.tanh rfl rfl t x ψ) 1 θc₀ 0 0 0 = 1 ∧
        1 < paramValue (fun θc t (x : H) ψ ↦
          annScalarEval (twoLayerAnn L_c θc) Real.tanh rfl rfl t x ψ) 1 θc₀ 1 0 0 ∧
        IsProbabilityMeasure (paramPolicy 1 circleF circleG circleShat
          (fun θa t x ψ ↦ annScalarEval (twoLayerAnn L_a θa) Real.tanh rfl rfl t x ψ)
          1 θa₀ 0 0 0)) := by
  dsimp only
  have hQ_ne : ∀ (x : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ),
      eulerErrorCoeff 1 circleF circleG circleShat x ψ ≠ 0 := fun x ψ ↦
    norm_ne_zero_iff.mp (by rw [norm_eulerErrorCoeff_circle]; exact one_ne_zero)
  have hV := circleV_isOriginalHJB
  have hVlam := artRlValue_isAuxiliaryHJBSolution (lam := 1) hV hQ_ne
  obtain ⟨hxStar0, hψStar0, htrajStar1⟩ := circleStar_isExploratory_from 0 0 0
  have hmeanV : hjbOptimalMean 1 circleF circleG circleShat (-2) circleV = fun _ _ _ ↦ 1 := by
    funext t x ψ; exact (circle_optimal_mean_eq_one t x ψ).2
  have hmeanVbar :
      improvedPolicyMean 1 circleF circleG circleShat (-2) circleVbar₀ = fun _ _ _ ↦ 1 := by
    funext t x ψ; exact (circle_optimal_mean_eq_one t x ψ).1
  have htrajV : IsExploratoryTrajectory 1 circleF circleG circleShat
      (hjbOptimalMean 1 circleF circleG circleShat (-2) circleV) 0 circleXStar circlePsiStar := by
    rw [hmeanV]; exact htrajStar1
  have htrajVbar : IsExploratoryTrajectory 1 circleF circleG circleShat
      (improvedPolicyMean 1 circleF circleG circleShat (-2) circleVbar₀)
      0 circleXStar circlePsiStar := by
    rw [hmeanVbar]; exact htrajStar1
  have hrel_rl := thm_relationship_artRl_optimal (lam := 1) hV zero_le_one ⟨le_rfl, zero_le_one⟩
    (fun _ _ _ _ _ _ t _ ↦ hQ_ne _ _) ⟨circleXStar, circlePsiStar, hxStar0, hψStar0, htrajV⟩
  have hrel_orig := thm_relationship_art_optimal hV ⟨le_rfl, zero_le_one⟩
    (fun _ _ _ _ _ _ t _ ↦ hQ_ne _ _) ⟨circleXStar, circlePsiStar, hxStar0, hψStar0, htrajV⟩
  have hv0 := circleVbar₀_isPolicyEval
  have htraj0 := circleZero_isExploratory_from 0 0 0
  have himpr := thm_policy_improvement_strict (lam := 1) hv0 zero_le_one ⟨le_rfl, zero_le_one⟩
    htraj0 htrajVbar hxStar0 hψStar0 (fun t _ ↦ hQ_ne _ _) (fun t _ ↦ hQ_ne _ _)
    (continuousOn_const.congr fun t _ ↦ by rw [norm_eulerErrorCoeff_circle, hmeanVbar])
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp only [hmeanVbar]; norm_num⟩
  have hQ_m : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      eulerErrorCoeff 1 circleF circleG circleShat p.1 p.2) :=
    (continuous_of_lip_state eulerErrorCoeff_circle_lip).measurable
  have hF_m : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      probFlowField 1 circleF circleG circleShat p.1 p.2) :=
    (continuous_of_lip_state probFlowField_circle_lip).measurable
  have hQ_lb : ∀ (x : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ),
      (1 : ℝ) ≤ ‖eulerErrorCoeff 1 circleF circleG circleShat x ψ‖ :=
    fun x ψ ↦ (norm_eulerErrorCoeff_circle x ψ).ge
  have hQ_bd : ∀ (x : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ),
      ‖eulerErrorCoeff 1 circleF circleG circleShat x ψ‖ ≤ (1 : ℝ) :=
    fun x ψ ↦ (norm_eulerErrorCoeff_circle x ψ).le
  have hF_bd : ∀ (x : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ),
      ‖probFlowField 1 circleF circleG circleShat x ψ‖ ≤ (1 : ℝ) :=
    fun x ψ ↦ (norm_probFlowField_circle x ψ).le
  have hcrit := tendsto_criticOrthogonalitySum_eq_zero_of_pde (ξ := fun _ _ _ ↦ 1) (lam := 1)
    (s := 0) (y := 0) (φ := 0) (c_Q := 1) (M_Q := 1) (M_F := 1) (M_μ := 0) (M_vt := 0)
    (M_vx := 0) (M_vψ := 0) (L_vt := 0) (L_vx := 0) (L_vψ := 0) (L_t := 0) (M_ξ := 1)
    (L_ξ := 0) le_rfl zero_le_one zero_le_one hv0 zero_lt_one hQ_lb hQ_bd hQ_m hF_bd hF_m
    (fun _ _ _ ↦ by simp) (fun _ ↦ measurable_const) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp [circleVbar₀]) (fun _ _ _ _ ↦ by simp [circleVbar₀])
    (fun _ _ _ _ ↦ by simp [circleVbar₀])
    (fun _ _ _ _ _ _ _ _ ↦ by simp [circleVbar₀])
    (fun _ _ _ _ _ _ _ _ ↦ by simp [circleVbar₀])
    (fun _ _ _ _ _ _ _ _ ↦ by simp [circleVbar₀])
    (fun _ _ _ ↦ by norm_num) (fun _ _ _ _ _ _ ↦ by simp)
  have heval := thm_martingale_policy_eval (lam := 1) (s := 0) (y := 0) (φ := 0)
    (Vhat := fun t x ψ ↦ circleVbar₀ t x ψ + 1 * t)
    (c_Q := 1) (M_Q := 1) (L_Q := 2) (M_F := 1) (L_F := 2) (M_μ := 0) (L_μ := 0) (L_t := 0)
    zero_le_one zero_le_one rfl rfl htraj0 zero_lt_one hQ_lb hQ_bd eulerErrorCoeff_circle_lip
    hF_bd probFlowField_circle_lip (fun _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun x ψ ↦ by norm_num [circleVbar₀]) hcrit
  have hactor : ∀ (η : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (M_η L_η : ℝ),
      (∀ t (x : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ), |η t x ψ| ≤ M_η) →
      (∀ t₁ t₂ (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) (ψ₁ ψ₂ : ℝ),
        |η t₁ x₁ ψ₁ - η t₂ x₂ ψ₂| ≤ L_η * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|)) →
      ∀ s ∈ Ico (0 : ℝ) 1, ∀ (y : EuclideanSpace ℝ (Fin 2)) (φ : ℝ),
        Tendsto (fun N : ℕ ↦ actorOrthogonalitySum 1 circleF circleG circleShat (-2)
          (fun _ _ _ ↦ 1) 1 (fun t x ψ ↦ circleVbar₀ t x ψ + 1 * t) η s N y φ)
          atTop (𝓝 (0 : ℝ)) := by
    intro η M_η L_η hη_bd hη_lip s hs y φ
    obtain ⟨hx_s, hψ_s, htraj_s⟩ := circleStar_isExploratory_from s y φ
    have hlim := tendsto_actorOrthogonalitySum (γ := -2) (μhat := fun _ _ _ ↦ 1)
      (vbar := circleVbar₀) (η := η) (lam := 1) (s₀ := 0) (s := s) (y := y) (φ := φ)
      (c_Q := 1) (M_Q := 1) (L_Q := 2) (M_F := 1) (L_F := 2) (M_μ := 1) (L_μ := 0) (L_t := 0)
      (M_vt := 0) (M_vx := 0) (M_vψ := 0) (L_vt := 0) (L_vx := 0) (L_vψ := 0)
      (M_η := M_η) (L_η := L_η) hs.1 hs.2.le zero_le_one hx_s hψ_s htraj_s zero_lt_one
      hQ_lb hQ_bd eulerErrorCoeff_circle_lip hF_bd probFlowField_circle_lip
      (fun _ _ _ ↦ by norm_num) (fun _ _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
      isStateTimeC1_circleVbar₀ (fun _ _ _ _ ↦ by simp [circleVbar₀])
      (fun _ _ _ _ ↦ by simp [circleVbar₀]) (fun _ _ _ _ ↦ by simp [circleVbar₀])
      (fun _ _ _ _ _ _ _ _ ↦ by simp [circleVbar₀])
      (fun _ _ _ _ _ _ _ _ ↦ by simp [circleVbar₀])
      (fun _ _ _ _ _ _ _ _ ↦ by simp [circleVbar₀]) hη_bd hη_lip
    have hint0 : (∫ t in s..1, η t (circleXFrom s y φ t) (circlePsiFrom s φ t) *
        ((1 : ℝ) / ‖eulerErrorCoeff 1 circleF circleG circleShat
          (circleXFrom s y φ t) (circlePsiFrom s φ t)‖) *
        (inner ℝ (gradient (fun y' ↦ circleVbar₀ t y' (circlePsiFrom s φ t))
            (circleXFrom s y φ t))
          (probFlowField 1 circleF circleG circleShat
            (circleXFrom s y φ t) (circlePsiFrom s φ t)) +
          deriv (fun ψ' ↦ circleVbar₀ t (circleXFrom s y φ t) ψ') (circlePsiFrom s φ t) - (-2) -
          2 * ‖eulerErrorCoeff 1 circleF circleG circleShat
            (circleXFrom s y φ t) (circlePsiFrom s φ t)‖ * 1)) = 0 := by
      simp only [circleVbar₀, gradient_fun_const, inner_zero_left, deriv_const, add_zero,
        sub_neg_eq_add, norm_eulerErrorCoeff_circle, mul_one]
      have hcongr : ∀ t ∈ uIcc s (1 : ℝ),
          η t (circleXFrom s y φ t) (circlePsiFrom s φ t) * (1 / 1) * (0 + 2 - 2) = 0 :=
        fun t _ ↦ by ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    rwa [hint0] at hlim
  have himpr_eq := thm_martingale_policy_improvement (γ := -2) (μhat := fun _ _ _ ↦ 1)
    (vbar := circleVbar₀) (lam := 1) (s₀ := 0) (c_Q := 1) (M_Q := 1) (L_Q := 2) (M_F := 1)
    (L_F := 2) (M_μ := 1) (L_μ := 0) (L_t := 0) (M_vt := 0) (M_vx := 0) (M_vψ := 0)
    (L_vt := 0) (L_vx := 0) (L_vψ := 0) zero_lt_one zero_lt_one zero_lt_one hQ_lb hQ_bd
    eulerErrorCoeff_circle_lip hF_bd probFlowField_circle_lip (fun _ _ _ ↦ by norm_num)
    (fun _ _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) isStateTimeC1_circleVbar₀
    (fun _ _ _ _ ↦ by simp [circleVbar₀]) (fun _ _ _ _ ↦ by simp [circleVbar₀])
    (fun _ _ _ _ ↦ by simp [circleVbar₀]) (fun _ _ _ _ _ _ _ _ ↦ by simp [circleVbar₀])
    (fun _ _ _ _ _ _ _ _ ↦ by simp [circleVbar₀]) (fun _ _ _ _ _ _ _ _ ↦ by simp [circleVbar₀])
    (fun s _ y φ ↦ ⟨circleXFrom s y φ, circlePsiFrom s φ, circleStar_isExploratory_from s y φ⟩)
    hactor
  exact ⟨hV, hVlam, hrel_rl.1, hrel_orig.2.1, hv0, himpr, hcrit, heval, hactor, himpr_eq,
    exists_twoLayerAnn_actorCritic_witness⟩

/-- **Counterexample for martingale policy improvement at `λ = 0`**: under `λ ≥ 0` without
`0 < λ`, the 2D circle-score system with `λ = 0`, `μhat ≡ 0`, and `vbar = circleVbar₀ ≡ -2`
satisfies every regularity, lower-bound, trajectory-existence, and actor-orthogonality
hypothesis, yet `μhat 0 0 0 = 0 ≠ 1 = improvedPolicyMean ... 0 0 0`, proving that `0 < lam` is
indispensable. -/
theorem counterexample_thm3_ii_zero_lam :
    let H := EuclideanSpace ℝ (Fin 2)
    let μhat : ℝ → H → ℝ → ℝ := fun _ _ _ ↦ 0
    let vbar : ℝ → H → ℝ → ℝ := circleVbar₀
    (0 : ℝ) ≤ 0 ∧
      IsPolicyEvalPDESolution 1 circleF circleG circleShat (-2) μhat 0 vbar ∧
      (∀ (x : H) (ψ : ℝ), (1 : ℝ) ≤ ‖eulerErrorCoeff 1 circleF circleG circleShat x ψ‖ ∧
        ‖eulerErrorCoeff 1 circleF circleG circleShat x ψ‖ ≤ 1) ∧
      (∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
        ‖eulerErrorCoeff 1 circleF circleG circleShat x₁ ψ₁ -
          eulerErrorCoeff 1 circleF circleG circleShat x₂ ψ₂‖ ≤ 2 * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|)) ∧
      (∀ (x : H) (ψ : ℝ), ‖probFlowField 1 circleF circleG circleShat x ψ‖ ≤ 1) ∧
      (∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
        ‖probFlowField 1 circleF circleG circleShat x₁ ψ₁ -
          probFlowField 1 circleF circleG circleShat x₂ ψ₂‖ ≤ 2 * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|)) ∧
      IsStateTimeC1 (0 : ℝ) 1 vbar ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ (x : H) (ψ : ℝ),
        |deriv (fun τ ↦ vbar τ x ψ) t| ≤ 0 ∧
        ‖gradient (fun y ↦ vbar t y ψ) x‖ ≤ 0 ∧
        |deriv (fun ψ' ↦ vbar t x ψ') ψ| ≤ 0) ∧
      (∀ s ∈ Ico (0 : ℝ) 1, ∀ (y : H) (φ : ℝ),
        ∃ (xStar : ℝ → H) (ψStar : ℝ → ℝ), xStar s = y ∧ ψStar s = φ ∧
          IsExploratoryTrajectory 1 circleF circleG circleShat μhat s xStar ψStar) ∧
      (∀ (η : ℝ → H → ℝ → ℝ) (s : ℝ) (y : H) (φ : ℝ),
        Tendsto (fun N : ℕ ↦
          actorOrthogonalitySum 1 circleF circleG circleShat (-2) μhat 0
            (fun t x ψ ↦ vbar t x ψ + 0 * t) η s N y φ)
          atTop (𝓝 (0 : ℝ))) ∧
      μhat 0 0 0 ≠ improvedPolicyMean 1 circleF circleG circleShat (-2) vbar 0 0 0 := by
  refine ⟨le_rfl, circleVbar₀_isPolicyEval,
    fun x ψ ↦ ⟨(norm_eulerErrorCoeff_circle x ψ).ge, (norm_eulerErrorCoeff_circle x ψ).le⟩,
    eulerErrorCoeff_circle_lip, fun x ψ ↦ (norm_probFlowField_circle x ψ).le,
    probFlowField_circle_lip, isStateTimeC1_circleVbar₀,
    fun t _ x ψ ↦ ⟨by simp [circleVbar₀], by simp [circleVbar₀], by simp [circleVbar₀]⟩,
    fun s _ y φ ↦ ⟨fun _ ↦ y, fun _ ↦ φ, rfl, rfl, circleZero_isExploratory_from s y φ⟩,
    fun η s y φ ↦ by
      simp_rw [actorOrthogonalitySum_zero_lam]
      exact tendsto_const_nhds,
    ?_⟩
  rw [(circle_optimal_mean_eq_one 0 0 0).1]
  exact zero_ne_one

end NonVacuityAndCounterexamples

/-! ### 3. Boundary Sharpness Lemmas -/

section Sharpness

/-- **Stiffness degeneracy at `x = 0`**: in the 1D analytical VE example, `oneDimQ T 0 ψ = 0` for
all `T` and `ψ`, demonstrating why strict positivity of `‖Q‖` can fail at `x = 0`. -/
theorem oneDimQ_zero_eq_zero (T ψ : ℝ) : oneDimQ T 0 ψ = 0 := by
  rw [oneDimQ_apply, zero_div]

/-- **Sharpness of `2 ≤ K` in `strictMono_logLinearResample`**: for `K = 1` and `K' = 2`,
`logLinearResample T ψ 1 2` collapses at indices `0` and `1` and therefore fails to be strictly
monotone for every `T` and `ψ`. -/
theorem not_strictMono_logLinearResample_one (T : ℝ) (ψ : ℕ → ℝ) :
    ¬ StrictMono (fun j : Fin 3 ↦ logLinearResample T ψ 1 2 j) := by
  intro hmono
  have hlt := hmono (show (0 : Fin 3) < 1 by decide)
  have h01 : logLinearResample T ψ 1 2 0 = logLinearResample T ψ 1 2 1 := by
    simp [logLinearResample_def]
  exact hlt.ne h01

end Sharpness

end Papers.arxiv_2607_02137

end
