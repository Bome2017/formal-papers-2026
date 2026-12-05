module

/- Source paper attribution (adapted work):
   Adapted from Ao Xiao (https://arxiv.org/abs/2608.05711v1); copyright (c) 2026 the author(s), CC
   BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2608_05711/README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ao Xiao, "Positive solutions to semipositone
problems with mean curvature operator in Minkowski space", arXiv:2608.05711 (v1),
https://arxiv.org/abs/2608.05711v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2608_05711/README.md.
-/

public import Papers.arxiv_2608_05711.ConeOperator

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousOn
import TauCeti.Analysis.Matrix.Normed

/-!
# Example 3.1 and Outer-Sphere Slope Counterexample for Theorem 1.2

This module formalizes Example 3.1 (`(3.27)` and lines 682–779) and constructs a complete,
self-contained counterexample to the unguarded outer-sphere slope step `(3.22)` in the proof of
Theorem 1.2 of Ao Xiao, *Positive solutions to semipositone problems with mean curvature operator
in Minkowski space* (`arXiv:2608.05711v1`, https://arxiv.org/abs/2608.05711v1), under standard Lean
axioms.

## Main declarations

* Example 3.1 (`(3.27)`): `example31M`, `example31F`, `continuous_example31M`,
  `continuous_example31F`, `example31F_pos_witness`, `example31F_neg_witness`,
  `isSemipositoneNonlinearity_example31F`, `hasOriginSuperlinearBound_example31F`,
  `hasUnitSublinearBound_example31F`, `example31_eig_b0`, `example31_eig_b0_lt`,
  `example31_eig_b1`, `example31_eig_b1_gt`, `example31_integral_eigFun`,
  `example31_offset_bound`, `example31_ineq_15`.
* Counterexample to step `(3.22)` of Theorem 1.2: `theorem12CounterexampleF`,
  `continuousOn_theorem12CounterexampleF`, `theorem12_counterexample_outer_slope_fails`.

## Source correspondence

* Section 3, Example 3.1 and `(3.27)`: `example31M`, `example31F`,
  `isSemipositoneNonlinearity_example31F`, `hasOriginSuperlinearBound_example31F`,
  `hasUnitSublinearBound_example31F`, `example31_eig_b0`, `example31_eig_b0_lt`,
  `example31_eig_b1`, `example31_eig_b1_gt`, `example31_integral_eigFun`,
  `example31_offset_bound`, `example31_ineq_15`.
* Section 3, `(3.20)`–`(3.22)` in the proof of Theorem 1.2: `theorem12CounterexampleF`,
  `theorem12_counterexample_outer_slope_fails`.

## Formalization Notes

* In Section 3, `(3.22)` (proof of Theorem 1.2), the argument invokes `(1.4)` to infer
  `h(u₃') ≥ ρ³` for an element `u₃ ∈ K ∩ ∂Ω₂` satisfying `u₃ = A u₃ + τ₃ φ₁(b₃)` with
  `τ₃ ≥ 0`. Because `(1.4)` applies only to exact solutions (`τ₃ = 0`), a homotopy candidate `u₃`
  with `‖u₃‖ < 1` and `τ₃ > 0` can violate `h(u₃') ≥ ρ³`.
  `theorem12_counterexample_outer_slope_fails` exhibits an explicit continuous nonlinearity
  satisfying `(H1)`, `(H4)`, `(H5)`, `λ₁(b₂) > 1`, `λ₁(b₃) < ρ³`, and `(1.6)` together with
  `u₃ ∈ K` of norm `> γ` (`R₀_bar < 1`) and `τ₃ ≥ 0` such that `u₃ = A u₃ + τ₃ φ₁(b₃)` yet
  `h(u₃'(1)) < ρ³`.
-/

public section

namespace Papers.arxiv_2608_05711

open Filter Interval MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Operator

/-! ### 1. Example 3.1 (`(3.27)`) -/

/-- Piecewise linear coefficient function `m(u)` in Example 3.1. -/
noncomputable def example31M (u : ℝ) : ℝ :=
  if u ≤ 1 / 20 then 4 else if u < 1 / 10 then 81 / 10 - 82 * u else -1 / 10

/-- Definitional unfolding of `example31M`. -/
theorem example31M_def :
    example31M =
      fun u ↦ if u ≤ 1 / 20 then 4 else if u < 1 / 10 then 81 / 10 - 82 * u else -1 / 10 := by
  unfold example31M; rfl

/-- Pointwise evaluation of `example31M`. -/
theorem example31M_apply (u : ℝ) :
    example31M u =
      if u ≤ 1 / 20 then 4 else if u < 1 / 10 then 81 / 10 - 82 * u else -1 / 10 := by
  unfold example31M; rfl

private theorem example31M_eq_max_min (u : ℝ) :
    example31M u = max (-1 / 10) (min 4 (81 / 10 - 82 * u)) := by
  rw [example31M_apply]
  split_ifs with h1 h2
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  · push Not at h1
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · push Not at h1 h2
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private theorem example31M_ge_neg_one_tenth (u : ℝ) : -1 / 10 ≤ example31M u := by
  rw [example31M_eq_max_min]
  exact le_max_left _ _

private theorem example31M_mul_self_le (u : ℝ) : example31M u * u ≤ 1 / 5 := by
  rw [example31M_apply]
  split_ifs with h1 h2
  · nlinarith
  · push Not at h1
    nlinarith
  · push Not at h1 h2
    linarith

/-- Global continuity of `example31M` on `ℝ`. -/
theorem continuous_example31M : Continuous example31M := by
  rw [funext example31M_eq_max_min]
  fun_prop

/-- Sign-changing nonlinearity `f(t, u) = (1 + t / 10) m(u) u` in Example 3.1. -/
noncomputable def example31F (t u : ℝ) : ℝ := (1 + t / 10) * example31M u * u

/-- Function-level unfolding of `example31F`. -/
theorem example31F_def : example31F = fun t u ↦ (1 + t / 10) * example31M u * u := by
  unfold example31F; rfl

/-- Pointwise evaluation of `example31F`. -/
@[simp, grind =]
theorem example31F_apply (t u : ℝ) : example31F t u = (1 + t / 10) * example31M u * u := by
  unfold example31F; rfl

/-- Joint continuity of `example31F` on `ℝ × ℝ`. -/
theorem continuous_example31F : Continuous example31F.uncurry := by
  have heq : example31F.uncurry = fun p : ℝ × ℝ ↦ (1 + p.1 / 10) * example31M p.2 * p.2 := rfl
  rw [heq]
  have h1 : Continuous (fun p : ℝ × ℝ ↦ 1 + p.1 / 10) := by fun_prop
  have h2 : Continuous (fun p : ℝ × ℝ ↦ example31M p.2) :=
    continuous_example31M.comp continuous_snd
  exact (h1.mul h2).mul continuous_snd

/-- Positive value witness `0 < example31F 0 (1 / 20)` showing `example31F` takes positive
values. -/
theorem example31F_pos_witness : 0 < example31F 0 (1 / 20) := by
  rw [example31F_apply, example31M_apply]
  norm_num

/-- Negative value witness `example31F 0 (1 / 2) < 0` showing `example31F` changes sign. -/
theorem example31F_neg_witness : example31F 0 (1 / 2) < 0 := by
  rw [example31F_apply, example31M_apply]
  norm_num

/-- Verification of `(H1)` for `example31F` with `β(t) ≡ 1`. -/
theorem isSemipositoneNonlinearity_example31F :
    IsSemipositoneNonlinearity example31F (fun _ ↦ 1) := by
  refine ⟨continuous_example31F.continuousOn, fun t _ ↦ by simp, continuousOn_const,
    fun _ _ ↦ zero_le_one, fun t ht u hu ↦ ?_⟩
  rw [example31F_apply]
  have ht1 : 0 ≤ 1 + t / 10 := by linarith [ht.1]
  have ht2 : 1 + t / 10 ≤ 11 / 10 := by linarith [ht.2]
  have hm : -1 / 10 ≤ example31M u := example31M_ge_neg_one_tenth u
  have h1 : (1 + t / 10) * (-1 / 10) ≤ (1 + t / 10) * example31M u :=
    mul_le_mul_of_nonneg_left hm ht1
  have h2 : -1 ≤ (1 + t / 10) * (-1 / 10) := by nlinarith
  nlinarith [hu.1]

/-- Verification of `(H2)` for `example31F` with `σ = 1 / 20` and `b₀(t) ≡ 4`. -/
theorem hasOriginSuperlinearBound_example31F :
    HasOriginSuperlinearBound example31F (1 / 20) (fun _ ↦ 4) := by
  refine ⟨by norm_num,
    ⟨continuousOn_const, fun _ _ ↦ by norm_num, 0, left_mem_Icc.2 zero_le_one, by norm_num⟩,
    fun t ht u hu huσ ↦ ?_⟩
  rw [example31F_apply, example31M_apply, ite_eq_left_iff.mpr fun h ↦ (h huσ).elim]
  have ht1 : 1 ≤ 1 + t / 10 := by linarith [ht.1]
  nlinarith [hu.1]

/-- Verification of `(H3)` for `example31F` with `γ = 1 / 10` and `b₁(t) ≡ 1 / 10`. -/
theorem hasUnitSublinearBound_example31F :
    HasUnitSublinearBound example31F (1 / 10) (fun _ ↦ 1 / 10) := by
  refine ⟨⟨by norm_num, by norm_num⟩,
    ⟨continuousOn_const, fun _ _ ↦ by norm_num, 0, left_mem_Icc.2 zero_le_one, by norm_num⟩,
    fun t ht u hu ↦ ?_⟩
  have hnot1 : ¬u ≤ 1 / 20 := by linarith [hu.1]
  have hnot2 : ¬u < 1 / 10 := not_lt.2 hu.1
  rw [example31F_apply, example31M_apply,
    ite_eq_right_iff.mpr fun h ↦ (hnot1 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hnot2 h).elim]
  have hnonpos : (1 + t / 10) * (-1 / 10) * u ≤ 0 := by nlinarith [ht.1, hu.1]
  have hphi : 0 ≤ (1 / 10 : ℝ) * minkowskiPhi u :=
    mul_nonneg (by norm_num) (minkowskiPhi_nonneg (by linarith [hu.1]))
  linarith

/-- Closed-form principal eigenvalue `λ₁(b₀) = π² / 16` for `b₀(t) ≡ 4`. -/
theorem example31_eig_b0 : ODE.mixedBvpFirstEig (fun _ ↦ (4 : ℝ)) = Real.pi ^ 2 / 16 := by
  rw [ODE.mixedBvpFirstEig_const (by norm_num : (0 : ℝ) < 4)]
  ring

/-- Eigenvalue comparison `λ₁(b₀) < (9 / 10)³` in Example 3.1. -/
theorem example31_eig_b0_lt : ODE.mixedBvpFirstEig (fun _ ↦ (4 : ℝ)) < (9 / 10 : ℝ) ^ 3 := by
  rw [example31_eig_b0]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
  nlinarith

/-- Closed-form principal eigenvalue `λ₁(b₁) = 5 π² / 2` for `b₁(t) ≡ 1 / 10`. -/
theorem example31_eig_b1 :
    ODE.mixedBvpFirstEig (fun _ ↦ (1 / 10 : ℝ)) = 5 * Real.pi ^ 2 / 2 := by
  rw [ODE.mixedBvpFirstEig_const (by norm_num : (0 : ℝ) < 1 / 10)]
  ring

/-- Eigenvalue comparison `1 / (9 / 10) < λ₁(b₁)` in Example 3.1. -/
theorem example31_eig_b1_gt :
    1 / (9 / 10 : ℝ) < ODE.mixedBvpFirstEig (fun _ ↦ (1 / 10 : ℝ)) := by
  rw [example31_eig_b1]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  nlinarith

/-- Exact eigenfunction integral `∫₀¹ φ₁(b₁)(t) dt = 2 / π` for `b₁(t) ≡ 1 / 10`. -/
theorem example31_integral_eigFun :
    ∫ t in (0 : ℝ)..1, ODE.mixedBvpFirstEigFun (fun _ ↦ (1 / 10 : ℝ)) t = 2 / Real.pi := by
  have heq : (fun t : ℝ ↦ ODE.mixedBvpFirstEigFun (fun _ ↦ (1 / 10 : ℝ)) t) =
      fun t ↦ Real.cos (Real.pi * t / 2) :=
    funext fun t ↦ ODE.mixedBvpFirstEigFun_const (by norm_num : (0 : ℝ) < 1 / 10) t
  rw [heq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (2 / Real.pi) * Real.sin (Real.pi * s / 2))
        (Real.cos (Real.pi * t / 2)) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s / 2) (Real.pi / 2) t := by
      simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const (2 : ℝ)
    refine (((Real.hasDerivAt_sin (Real.pi * t / 2)).comp t hlin).const_mul
      (2 / Real.pi)).congr_deriv ?_
    field_simp [hpi]
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.cos (Real.pi * t / 2)) volume 0 1 :=
    (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp [Real.sin_zero, Real.sin_pi_div_two]

/-- Uniform offset bound `example31F t u ≤ (1 / 10) φ(u) + 231 / 1000` on `[0, 1] × [0, 1)`. -/
theorem example31_offset_bound :
    ∀ t ∈ I01, ∀ u ∈ Set.Ico (0 : ℝ) 1,
      example31F t u ≤ (1 / 10) * minkowskiPhi u + 231 / 1000 := by
  intro t ht u hu
  by_cases hu10 : 1 / 10 ≤ u
  · have hsub := hasUnitSublinearBound_example31F.2.2 t ht u ⟨hu10, hu.2⟩
    linarith
  · push Not at hu10
    rw [example31F_apply]
    have ht1 : 0 ≤ 1 + t / 10 := by linarith [ht.1]
    have ht2 : 1 + t / 10 ≤ 11 / 10 := by linarith [ht.2]
    have hm : example31M u * u ≤ 1 / 5 := example31M_mul_self_le u
    have hassoc : (1 + t / 10) * example31M u * u = (1 + t / 10) * (example31M u * u) := by ring
    rw [hassoc]
    have hprod : (1 + t / 10) * (example31M u * u) ≤ (11 / 10) * (1 / 5) := by
      nlinarith [ht1, ht2, hm]
    have hphi : 0 ≤ (1 / 10 : ℝ) * minkowskiPhi u :=
      mul_nonneg (by norm_num) (minkowskiPhi_nonneg hu.1)
    linarith

private theorem sinh_one_bounds : 0 < Real.sinh 1 ∧ Real.sinh 1 < 6 / 5 := by
  have hexp_lt : Real.exp 1 < 272 / 100 :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpos : 0 < Real.sinh 1 := Real.sinh_pos_iff.2 zero_lt_one
  have hinv_gt : 100 / 272 < Real.exp (-1) := by
    rw [Real.exp_neg]
    have h := one_div_lt_one_div_of_lt (Real.exp_pos 1) hexp_lt
    rw [one_div, one_div] at h
    linarith
  refine ⟨hpos, ?_⟩
  rw [Real.sinh_eq]
  linarith

private theorem cosh_one_bounds : 0 < Real.cosh 1 ∧ Real.cosh 1 < 5 / 3 := by
  have hexp_lt : Real.exp 1 < 272 / 100 :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_gt : 27 / 10 < Real.exp 1 :=
    lt_trans (by norm_num) Real.exp_one_gt_d9
  have hinv_lt : Real.exp (-1) < 10 / 27 := by
    rw [Real.exp_neg]
    have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 27 / 10) hexp_gt
    rw [one_div, one_div] at h
    linarith
  refine ⟨Real.cosh_pos 1, ?_⟩
  rw [Real.cosh_eq]
  linarith

private theorem self_le_sinh_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hmono : MonotoneOn (fun y : ℝ ↦ Real.sinh y - y) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_sinh.sub continuous_id).continuousOn
      (fun y _ ↦
        ((Real.hasDerivAt_sinh y).sub (hasDerivAt_id y)).differentiableAt.differentiableWithinAt)
      (fun y _ ↦ by
        change 0 ≤ deriv (Real.sinh - id) y
        rw [((Real.hasDerivAt_sinh y).sub (hasDerivAt_id y)).deriv]
        linarith [Real.one_le_cosh y])
  have h0 := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx hx
  simp only [Real.sinh_zero, sub_self] at h0
  linarith

private theorem integral_one_sub_sq : ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 = 1 / 3 := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ 3 / 3) ((1 - t) ^ 2) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    refine (((hlin.pow 3).neg).div_const (3 : ℝ)).congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ 2) volume 0 1 :=
    (Continuous.pow (by fun_prop) 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  norm_num

/-- Verification of the quantitative integral inequality `(1.5)` in Example 3.1. -/
theorem example31_ineq_15 :
    (231 / 1000 : ℝ) *
        (∫ t in (0 : ℝ)..1, ODE.mixedBvpFirstEigFun (fun _ ↦ (1 / 10 : ℝ)) t) <
      (ODE.mixedBvpFirstEig (fun _ ↦ (1 / 10 : ℝ)) - 1 / (9 / 10 : ℝ)) *
        ODE.mixedBvpDelta (fun _ ↦ (1 : ℝ)) ^ 2 *
        ∫ t in (0 : ℝ)..1, (1 / 10 : ℝ) * ODE.mixedBvpGreen (fun _ ↦ (1 : ℝ)) t t ^ 2 := by
  have hlhs :
      (231 / 1000 : ℝ) *
          (∫ t in (0 : ℝ)..1, ODE.mixedBvpFirstEigFun (fun _ ↦ (1 / 10 : ℝ)) t) <
        154 / 1000 := by
    rw [example31_integral_eigFun]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hdiv : 2 / Real.pi < 2 / 3 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi
    linarith
  have heig_diff :
      385 / 18 < ODE.mixedBvpFirstEig (fun _ ↦ (1 / 10 : ℝ)) - 1 / (9 / 10 : ℝ) := by
    rw [example31_eig_b1]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    nlinarith
  obtain ⟨hsinh_pos, hsinh_lt⟩ := sinh_one_bounds
  have hdelta_gt : 5 / 6 < ODE.mixedBvpDelta (fun _ ↦ (1 : ℝ)) := by
    rw [ODE.mixedBvpDelta_const_one]
    have h := one_div_lt_one_div_of_lt hsinh_pos hsinh_lt
    simpa [one_div] using h
  have hdelta_sq : 25 / 36 < ODE.mixedBvpDelta (fun _ ↦ (1 : ℝ)) ^ 2 := by
    nlinarith
  obtain ⟨hcosh_pos, hcosh_lt⟩ := cosh_one_bounds
  have hcosh_inv_gt : 3 / 5 < (Real.cosh 1)⁻¹ := by
    have h := one_div_lt_one_div_of_lt hcosh_pos hcosh_lt
    simpa [one_div] using h
  have hgreen_pt : ∀ t ∈ Icc (0 : ℝ) 1,
      ((Real.cosh 1)⁻¹) ^ 2 * (1 - t) ^ 2 ≤
        ODE.mixedBvpGreen (fun _ ↦ (1 : ℝ)) t t ^ 2 := by
    intro t ht
    rw [ODE.mixedBvpGreen_diag_const_one]
    have h1 : 1 ≤ Real.cosh t := Real.one_le_cosh t
    have h2 : 1 - t ≤ Real.sinh (1 - t) := self_le_sinh_of_nonneg (sub_nonneg.2 ht.2)
    have hprod : 1 - t ≤ Real.cosh t * Real.sinh (1 - t) := by
      nlinarith [sub_nonneg.2 ht.2]
    have hdiv : (Real.cosh 1)⁻¹ * (1 - t) ≤
        Real.cosh t * Real.sinh (1 - t) / Real.cosh 1 := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right hprod (inv_nonneg.2 hcosh_pos.le)
    have hnonneg : 0 ≤ (Real.cosh 1)⁻¹ * (1 - t) :=
      mul_nonneg (inv_nonneg.2 hcosh_pos.le) (sub_nonneg.2 ht.2)
    calc ((Real.cosh 1)⁻¹) ^ 2 * (1 - t) ^ 2
        = ((Real.cosh 1)⁻¹ * (1 - t)) ^ 2 := by ring
      _ ≤ (Real.cosh t * Real.sinh (1 - t) / Real.cosh 1) ^ 2 := by
          nlinarith
  have hint_lower :
      3 / 250 <
        ∫ t in (0 : ℝ)..1, (1 / 10 : ℝ) * ODE.mixedBvpGreen (fun _ ↦ (1 : ℝ)) t t ^ 2 := by
    have hcont_g : Continuous (fun t : ℝ ↦ ODE.mixedBvpGreen (fun _ ↦ (1 : ℝ)) t t) := by
      rw [show (fun t : ℝ ↦ ODE.mixedBvpGreen (fun _ ↦ (1 : ℝ)) t t) =
          fun t ↦ Real.cosh t * Real.sinh (1 - t) / Real.cosh 1 from
        funext ODE.mixedBvpGreen_diag_const_one]
      fun_prop
    have hint_lhs :
        IntervalIntegrable (fun t : ℝ ↦ (1 / 10 : ℝ) * (((Real.cosh 1)⁻¹) ^ 2 * (1 - t) ^ 2))
          volume 0 1 :=
      (Continuous.mul continuous_const
        (Continuous.mul continuous_const (Continuous.pow (by fun_prop) 2))).intervalIntegrable 0 1
    have hint_rhs :
        IntervalIntegrable
          (fun t : ℝ ↦ (1 / 10 : ℝ) * ODE.mixedBvpGreen (fun _ ↦ (1 : ℝ)) t t ^ 2) volume 0 1 :=
      (Continuous.mul continuous_const (hcont_g.pow 2)).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs
      fun t ht ↦ mul_le_mul_of_nonneg_left (hgreen_pt t ht) (by norm_num)
    have hconst_pull :
        ∫ t in (0 : ℝ)..1, (1 / 10 : ℝ) * (((Real.cosh 1)⁻¹) ^ 2 * (1 - t) ^ 2) =
          (1 / 10 : ℝ) * ((Real.cosh 1)⁻¹) ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 := by
      have heq :
          (fun t : ℝ ↦ (1 / 10 : ℝ) * (((Real.cosh 1)⁻¹) ^ 2 * (1 - t) ^ 2)) =
            fun t ↦ ((1 / 10 : ℝ) * ((Real.cosh 1)⁻¹) ^ 2) * (1 - t) ^ 2 := by
        ext t; ring
      rw [heq, intervalIntegral.integral_const_mul]
    rw [hconst_pull, integral_one_sub_sq] at hmono
    have hbound : (3 / 250 : ℝ) < (1 / 10 : ℝ) * ((Real.cosh 1)⁻¹) ^ 2 * (1 / 3) := by
      nlinarith
    exact hbound.trans_le hmono
  have h1 : 0 < ODE.mixedBvpFirstEig (fun _ ↦ (1 / 10 : ℝ)) - 1 / (9 / 10 : ℝ) := by linarith
  have h2 : 0 < ODE.mixedBvpDelta (fun _ ↦ (1 : ℝ)) ^ 2 := by positivity
  have h12 :
      (385 / 18 : ℝ) * (25 / 36) <
        (ODE.mixedBvpFirstEig (fun _ ↦ (1 / 10 : ℝ)) - 1 / (9 / 10 : ℝ)) *
          ODE.mixedBvpDelta (fun _ ↦ (1 : ℝ)) ^ 2 := by
    nlinarith
  have hrhs :
      385 / 2160 <
        (ODE.mixedBvpFirstEig (fun _ ↦ (1 / 10 : ℝ)) - 1 / (9 / 10 : ℝ)) *
          ODE.mixedBvpDelta (fun _ ↦ (1 : ℝ)) ^ 2 *
          ∫ t in (0 : ℝ)..1, (1 / 10 : ℝ) * ODE.mixedBvpGreen (fun _ ↦ (1 : ℝ)) t t ^ 2 := by
    nlinarith
  linarith

/-! ### 2. Counterexample to Unguarded Outer-Sphere Slope Step `(3.22)` in Theorem 1.2 -/

private def zeroBetaMat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (1 : ℝ) else if i = 0 ∧ j = 1 then t else 0

private theorem zeroBetaMat_apply (t : ℝ) (i j : Fin 2) :
    zeroBetaMat t i j = if i = j then 1 else if i = 0 ∧ j = 1 then t else 0 := by
  fin_cases i <;> fin_cases j <;> simp [zeroBetaMat]

private theorem zeroBetaMat_zero : zeroBetaMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zeroBetaMat_apply]

private theorem hasDerivAt_zeroBetaMat (t : ℝ) :
    HasDerivAt zeroBetaMat (ODE.mixedBvpGenMat (fun _ ↦ 0) t * zeroBetaMat t) t := by
  let E01 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0
  have heq : zeroBetaMat = fun s : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) + s • E01 := by
    ext s i j
    dsimp only [E01]
    fin_cases i <;> fin_cases j <;> simp [zeroBetaMat_apply]
  rw [heq]
  have hd : HasDerivAt (fun s : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) + s • E01)
      ((1 : ℝ) • E01) t :=
    ((hasDerivAt_id t).smul_const E01).const_add (1 : Matrix (Fin 2) (Fin 2) ℝ)
  refine hd.congr_deriv ?_
  ext i j
  dsimp only [E01]
  fin_cases i <;> fin_cases j <;>
    simp [ODE.mixedBvpGenMat_apply, Matrix.mul_apply]

private theorem mixedBvpFund_const_zero (t : ℝ) :
    ODE.mixedBvpFund (fun _ ↦ 0) t = zeroBetaMat t := by
  have hcont : Continuous (ODE.mixedBvpGenMat (fun _ : ℝ ↦ (0 : ℝ))) :=
    continuous_matrix fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [ODE.mixedBvpGenMat_apply, continuous_const]
  have h := TauCeti.eq_dysonSeriesLeft_mul (f := zeroBetaMat)
    hcont hasDerivAt_zeroBetaMat t
  have hext : TauCeti.extendIcc 0 1 zero_le_one (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
    funext fun s ↦ by rw [TauCeti.extendIcc_apply]
  rw [ODE.mixedBvpFund_apply, hext, h, zeroBetaMat_zero, mul_one]

private theorem mixedBvpEta_const_zero (t : ℝ) : ODE.mixedBvpEta (fun _ ↦ 0) t = 1 := by
  rw [ODE.mixedBvpEta_apply, mixedBvpFund_const_zero, zeroBetaMat_apply]; simp

private theorem mixedBvpZeta_const_zero (t : ℝ) : ODE.mixedBvpZeta (fun _ ↦ 0) t = 1 - t := by
  rw [ODE.mixedBvpZeta_apply, mixedBvpFund_const_zero, mixedBvpFund_const_zero,
    zeroBetaMat_apply, zeroBetaMat_apply, zeroBetaMat_apply, zeroBetaMat_apply]
  simp

private theorem mixedBvpDelta_const_zero : ODE.mixedBvpDelta (fun _ ↦ 0) = 1 := by
  rw [ODE.mixedBvpDelta_apply, mixedBvpZeta_const_zero]; norm_num

private theorem mixedBvpGreen_diag_const_zero (t : ℝ) :
    ODE.mixedBvpGreen (fun _ ↦ 0) t t = 1 - t := by
  rw [ODE.mixedBvpGreen_apply, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim,
    mixedBvpEta_const_zero, mixedBvpEta_const_zero, mixedBvpZeta_const_zero]
  ring

private noncomputable def ceKernel (t : ℝ) : ℝ :=
  max 0 (min 30 (30 * (2 - 10000 * t))) + max 0 (70 - 7000 * |t - 98 / 100|)

private theorem continuous_ceKernel : Continuous ceKernel := by
  unfold ceKernel
  fun_prop

private theorem ceKernel_nonneg (t : ℝ) : 0 ≤ ceKernel t :=
  add_nonneg (le_max_left _ _) (le_max_left _ _)

private theorem ceKernel_le_hundred (t : ℝ) : ceKernel t ≤ 100 := by
  dsimp only [ceKernel]
  have h1 : max 0 (min 30 (30 * (2 - 10000 * t))) ≤ 30 :=
    max_le (by norm_num) (min_le_left _ _)
  have h2 : max 0 (70 - 7000 * |t - 98 / 100|) ≤ 70 :=
    max_le (by norm_num) (by have := abs_nonneg (t - 98 / 100); linarith)
  linarith

private theorem ceKernel_of_le {t : ℝ} (ht : t ≤ 1 / 10000) : ceKernel t = 30 := by
  dsimp only [ceKernel]
  have habs : |t - 98 / 100| = 98 / 100 - t := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  rw [min_eq_left (by linarith), max_eq_right (by norm_num), habs,
    max_eq_left (by linarith), add_zero]

private theorem ceKernel_of_mid {t : ℝ} (ht1 : 1 / 5000 ≤ t) (ht2 : t ≤ 97 / 100) :
    ceKernel t = 0 := by
  dsimp only [ceKernel]
  have habs : |t - 98 / 100| = 98 / 100 - t := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  rw [min_eq_right (by linarith), max_eq_left (by linarith), habs,
    max_eq_left (by linarith), add_zero]

private theorem ceKernel_of_ge {t : ℝ} (ht : 99 / 100 ≤ t) : ceKernel t = 0 := by
  dsimp only [ceKernel]
  have habs : |t - 98 / 100| = t - 98 / 100 := abs_of_nonneg (by linarith)
  rw [min_eq_right (by linarith), max_eq_left (by linarith), habs,
    max_eq_left (by linarith), add_zero]

private noncomputable def ceVel (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, -ceKernel s

private theorem hasDerivAt_ceVel (t : ℝ) : HasDerivAt ceVel (-ceKernel t) t :=
  (continuous_ceKernel.neg.integral_hasStrictDerivAt 0 t).hasDerivAt

private theorem continuous_ceVel : Continuous ceVel :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_ceVel t).continuousAt

private noncomputable def cePos (t : ℝ) : ℝ :=
  -(∫ s in (0 : ℝ)..1, ceVel s) + ∫ s in (0 : ℝ)..t, ceVel s

private theorem hasDerivAt_cePos (t : ℝ) : HasDerivAt cePos (ceVel t) t :=
  (continuous_ceVel.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add
    (-(∫ s in (0 : ℝ)..1, ceVel s))

private theorem continuous_cePos : Continuous cePos :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_cePos t).continuousAt

private theorem contDiff_two_cePos : ContDiff ℝ 2 cePos := by
  have h2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) cePos := by
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_cePos t).differentiableAt, fun h ↦ (WithTop.coe_ne_top h).elim, ?_⟩
    have hd : deriv cePos = ceVel := funext fun t ↦ (hasDerivAt_cePos t).deriv
    rw [hd, contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_ceVel t).differentiableAt, ?_⟩
    have hd2 : deriv ceVel = fun t ↦ -ceKernel t := funext fun t ↦ (hasDerivAt_ceVel t).deriv
    rw [hd2]
    exact continuous_ceKernel.neg
  exact h2

private theorem cePos_one : cePos 1 = 0 := by
  dsimp only [cePos]
  ring

private theorem ceVel_zero : ceVel 0 = 0 := by
  dsimp only [ceVel]
  exact intervalIntegral.integral_same

private theorem integral_linear_sub {a b c x₀ : ℝ} :
    ∫ s in a..b, -(c * (x₀ - s)) = (c / 2) * ((x₀ - b) ^ 2 - (x₀ - a) ^ 2) := by
  have hd : ∀ s ∈ uIcc a b,
      HasDerivAt (fun x : ℝ ↦ (c / 2) * (x₀ - x) ^ 2) (-(c * (x₀ - s))) s := by
    intro s _
    have hlin : HasDerivAt (fun x : ℝ ↦ x₀ - x) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub x₀
    refine ((hlin.pow 2).const_mul (c / 2)).congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ -(c * (x₀ - s))) volume a b :=
    ((Continuous.mul continuous_const
      (Continuous.sub continuous_const continuous_id)).neg).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

private theorem ceVel_one_five_thousandth : ceVel (1 / 5000) = -9 / 2000 := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (continuous_ceKernel.neg.intervalIntegrable 0 (1 / 10000))
    (continuous_ceKernel.neg.intervalIntegrable (1 / 10000) (1 / 5000))
  simp only [Pi.neg_apply] at hsplit
  have h1 : ∫ s in (0 : ℝ)..(1 / 10000), -ceKernel s = -3 / 1000 := by
    have hcongr : EqOn (fun s : ℝ ↦ -ceKernel s) (fun _ ↦ (-30 : ℝ))
        (uIcc (0 : ℝ) (1 / 10000)) := by
      intro s hs
      dsimp only
      rw [uIcc_of_le (by norm_num)] at hs
      rw [ceKernel_of_le hs.2]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_const (a := (0 : ℝ)) (b := 1 / 10000)]
    simp only [smul_eq_mul]
    norm_num
  have h2 : ∫ s in (1 / 10000 : ℝ)..(1 / 5000), -ceKernel s = -3 / 2000 := by
    have hcongr : EqOn (fun s : ℝ ↦ -ceKernel s)
        (fun s ↦ -(300000 * (1 / 5000 - s))) (uIcc (1 / 10000 : ℝ) (1 / 5000)) := by
      intro s hs
      dsimp only
      rw [uIcc_of_le (by norm_num)] at hs
      dsimp only [ceKernel]
      have habs : |s - 98 / 100| = 98 / 100 - s := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
      rw [min_eq_right (by linarith [hs.1]), max_eq_right (by linarith [hs.2]), habs,
        max_eq_left (by linarith [hs.2]), add_zero]
      ring
    rw [intervalIntegral.integral_congr hcongr, integral_linear_sub]
    norm_num
  dsimp only [ceVel]
  linarith

private theorem ceVel_of_mid {t : ℝ} (ht1 : 1 / 5000 ≤ t) (ht2 : t ≤ 97 / 100) :
    ceVel t = -9 / 2000 := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (continuous_ceKernel.neg.intervalIntegrable 0 (1 / 5000))
    (continuous_ceKernel.neg.intervalIntegrable (1 / 5000) t)
  simp only [Pi.neg_apply] at hsplit
  have hcongr : EqOn (fun s : ℝ ↦ -ceKernel s) (fun _ ↦ (0 : ℝ))
      (uIcc (1 / 5000 : ℝ) t) := by
    intro s hs
    dsimp only
    rw [uIcc_of_le ht1] at hs
    rw [ceKernel_of_mid hs.1 (hs.2.trans ht2), neg_zero]
  have h2 : ∫ s in (1 / 5000 : ℝ)..t, -ceKernel s = 0 := by
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_const (a := (1 / 5000 : ℝ)) (b := t)]
    simp
  have h1 := ceVel_one_five_thousandth
  dsimp only [ceVel] at h1 ⊢
  linarith

private theorem ceVel_ninety_nine_hundredths : ceVel (99 / 100) = -1409 / 2000 := by
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (continuous_ceKernel.neg.intervalIntegrable 0 (97 / 100))
    (continuous_ceKernel.neg.intervalIntegrable (97 / 100) (99 / 100))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (continuous_ceKernel.neg.intervalIntegrable (97 / 100) (98 / 100))
    (continuous_ceKernel.neg.intervalIntegrable (98 / 100) (99 / 100))
  simp only [Pi.neg_apply] at hsplit1 hsplit2
  have h1 : ∫ s in (0 : ℝ)..(97 / 100), -ceKernel s = -9 / 2000 := by
    have h := ceVel_of_mid (by norm_num) le_rfl
    dsimp only [ceVel] at h
    exact h
  have h2a : ∫ s in (97 / 100 : ℝ)..(98 / 100), -ceKernel s = -7 / 20 := by
    have hcongr : EqOn (fun s : ℝ ↦ -ceKernel s)
        (fun s ↦ -((-7000) * (97 / 100 - s))) (uIcc (97 / 100 : ℝ) (98 / 100)) := by
      intro s hs
      dsimp only
      rw [uIcc_of_le (by norm_num)] at hs
      dsimp only [ceKernel]
      have habs : |s - 98 / 100| = 98 / 100 - s := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
      rw [min_eq_right (by linarith [hs.1]), max_eq_left (by linarith [hs.1]), zero_add, habs,
        max_eq_right (by linarith [hs.1])]
      ring
    rw [intervalIntegral.integral_congr hcongr, integral_linear_sub]
    norm_num
  have h2b : ∫ s in (98 / 100 : ℝ)..(99 / 100), -ceKernel s = -7 / 20 := by
    have hcongr : EqOn (fun s : ℝ ↦ -ceKernel s)
        (fun s ↦ -(7000 * (99 / 100 - s))) (uIcc (98 / 100 : ℝ) (99 / 100)) := by
      intro s hs
      dsimp only
      rw [uIcc_of_le (by norm_num)] at hs
      dsimp only [ceKernel]
      have habs : |s - 98 / 100| = s - 98 / 100 := abs_of_nonneg (by linarith [hs.1])
      rw [min_eq_right (by linarith [hs.1]), max_eq_left (by linarith [hs.1]), zero_add, habs,
        max_eq_right (by linarith [hs.2])]
      ring
    rw [intervalIntegral.integral_congr hcongr, integral_linear_sub]
    norm_num
  dsimp only [ceVel]
  linarith

private theorem ceVel_of_ge {t : ℝ} (ht : 99 / 100 ≤ t) : ceVel t = -1409 / 2000 := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (continuous_ceKernel.neg.intervalIntegrable 0 (99 / 100))
    (continuous_ceKernel.neg.intervalIntegrable (99 / 100) t)
  simp only [Pi.neg_apply] at hsplit
  have hcongr : EqOn (fun s : ℝ ↦ -ceKernel s) (fun _ ↦ (0 : ℝ)) (uIcc (99 / 100 : ℝ) t) := by
    intro s hs
    dsimp only
    rw [uIcc_of_le ht] at hs
    rw [ceKernel_of_ge hs.1, neg_zero]
  have h2 : ∫ s in (99 / 100 : ℝ)..t, -ceKernel s = 0 := by
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_const (a := (99 / 100 : ℝ)) (b := t)]
    simp
  have h1 := ceVel_ninety_nine_hundredths
  dsimp only [ceVel] at h1 ⊢
  linarith

private theorem ceVel_antitone : AntitoneOn ceVel (Ici 0) :=
  antitoneOn_of_deriv_nonpos (convex_Ici 0) continuous_ceVel.continuousOn
    (fun s _ ↦ (hasDerivAt_ceVel s).differentiableAt.differentiableWithinAt)
    (fun s _ ↦ by
      rw [(hasDerivAt_ceVel s).deriv]
      exact neg_nonpos.2 (ceKernel_nonneg s))

private theorem ceVel_nonpos {t : ℝ} (ht : 0 ≤ t) : ceVel t ≤ 0 := by
  have h := ceVel_antitone (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  rwa [ceVel_zero] at h

private theorem ceVel_ge_lower {t : ℝ} (ht : 0 ≤ t) : -1409 / 2000 ≤ ceVel t := by
  rcases le_total t (99 / 100) with hle | hge
  · have h := ceVel_antitone ht (by norm_num : (0 : ℝ) ≤ 99 / 100) hle
    rwa [ceVel_ninety_nine_hundredths] at h
  · rw [ceVel_of_ge hge]

private theorem cePos_of_ge {t : ℝ} (ht : 99 / 100 ≤ t) :
    cePos t = (1409 / 2000) * (1 - t) := by
  have hdiff : cePos 1 - cePos t = ∫ s in t..1, ceVel s := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (continuous_ceVel.intervalIntegrable 0 t)
      (continuous_ceVel.intervalIntegrable t 1)
    dsimp only [cePos]
    linarith
  have hcongr : EqOn ceVel (fun _ ↦ (-1409 / 2000 : ℝ)) (uIcc t 1) := by
    intro s hs
    rcases le_total t 1 with ht1 | ht1
    · rw [uIcc_of_le ht1] at hs
      exact ceVel_of_ge (ht.trans hs.1)
    · rw [uIcc_of_ge ht1] at hs
      exact ceVel_of_ge (by linarith [hs.1])
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_const (a := t) (b := 1)] at hdiff
  simp only [smul_eq_mul] at hdiff
  linarith [hdiff, cePos_one]

private theorem cePos_zero_bounds : 11 / 1000 < cePos 0 ∧ cePos 0 < 26 / 1000 := by
  have hzero : cePos 0 = -(∫ s in (0 : ℝ)..1, ceVel s) := by
    dsimp only [cePos]
    rw [intervalIntegral.integral_same]
    ring
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (continuous_ceVel.intervalIntegrable 0 (1 / 5000))
    (continuous_ceVel.intervalIntegrable (1 / 5000) 1)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (continuous_ceVel.intervalIntegrable (1 / 5000) (97 / 100))
    (continuous_ceVel.intervalIntegrable (97 / 100) 1)
  have h3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (continuous_ceVel.intervalIntegrable (97 / 100) (99 / 100))
    (continuous_ceVel.intervalIntegrable (99 / 100) 1)
  have hi0_le : ∫ s in (0 : ℝ)..(1 / 5000), ceVel s ≤ 0 := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume)
      (by norm_num : (0 : ℝ) ≤ 1 / 5000)
      (continuous_ceVel.intervalIntegrable 0 (1 / 5000))
      ((continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).intervalIntegrable 0 (1 / 5000))
      fun s hs ↦ ceVel_nonpos hs.1
    rw [intervalIntegral.integral_const (a := (0 : ℝ)) (b := 1 / 5000)] at hmono
    simp only [smul_eq_mul, mul_zero] at hmono
    exact hmono
  have hi0_ge : -(1409 / 2000) * (1 / 5000) ≤ ∫ s in (0 : ℝ)..(1 / 5000), ceVel s := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume)
      (by norm_num : (0 : ℝ) ≤ 1 / 5000)
      ((continuous_const : Continuous fun _ : ℝ ↦ (-1409 / 2000 : ℝ)).intervalIntegrable
        0 (1 / 5000))
      (continuous_ceVel.intervalIntegrable 0 (1 / 5000))
      fun s hs ↦ ceVel_ge_lower hs.1
    rw [intervalIntegral.integral_const (a := (0 : ℝ)) (b := 1 / 5000)] at hmono
    simp only [smul_eq_mul] at hmono
    linarith
  have hi1 : ∫ s in (1 / 5000 : ℝ)..(97 / 100), ceVel s = (-9 / 2000) * (97 / 100 - 1 / 5000) := by
    have hcongr : EqOn ceVel (fun _ ↦ (-9 / 2000 : ℝ)) (uIcc (1 / 5000 : ℝ) (97 / 100)) := by
      intro s hs
      rw [uIcc_of_le (by norm_num)] at hs
      exact ceVel_of_mid hs.1 hs.2
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_const (a := (1 / 5000 : ℝ)) (b := 97 / 100)]
    simp only [smul_eq_mul]
    ring
  have hi2_le : ∫ s in (97 / 100 : ℝ)..(99 / 100), ceVel s ≤ (-9 / 2000) * (2 / 100) := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume)
      (by norm_num : (97 / 100 : ℝ) ≤ 99 / 100)
      (continuous_ceVel.intervalIntegrable (97 / 100) (99 / 100))
      ((continuous_const : Continuous fun _ : ℝ ↦ (-9 / 2000 : ℝ)).intervalIntegrable
        (97 / 100) (99 / 100))
      fun s hs ↦ by
        have h := ceVel_antitone (by norm_num : (0 : ℝ) ≤ 97 / 100)
          (le_trans (by norm_num) hs.1) hs.1
        rwa [ceVel_of_mid (by norm_num) le_rfl] at h
    rw [intervalIntegral.integral_const (a := (97 / 100 : ℝ)) (b := 99 / 100)] at hmono
    simp only [smul_eq_mul] at hmono
    linarith
  have hi2_ge : -(1409 / 2000) * (2 / 100) ≤ ∫ s in (97 / 100 : ℝ)..(99 / 100), ceVel s := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume)
      (by norm_num : (97 / 100 : ℝ) ≤ 99 / 100)
      ((continuous_const : Continuous fun _ : ℝ ↦ (-1409 / 2000 : ℝ)).intervalIntegrable
        (97 / 100) (99 / 100))
      (continuous_ceVel.intervalIntegrable (97 / 100) (99 / 100))
      fun s hs ↦ ceVel_ge_lower (le_trans (by norm_num) hs.1)
    rw [intervalIntegral.integral_const (a := (97 / 100 : ℝ)) (b := 99 / 100)] at hmono
    simp only [smul_eq_mul] at hmono
    linarith
  have hi3 : ∫ s in (99 / 100 : ℝ)..1, ceVel s = (-1409 / 2000) * (1 / 100) := by
    have hcongr : EqOn ceVel (fun _ ↦ (-1409 / 2000 : ℝ)) (uIcc (99 / 100 : ℝ) 1) := by
      intro s hs
      rw [uIcc_of_le (by norm_num)] at hs
      exact ceVel_of_ge hs.1
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_const (a := (99 / 100 : ℝ)) (b := 1)]
    simp only [smul_eq_mul]
    norm_num
  rw [hzero]
  constructor <;> linarith

private noncomputable def ceCandidateFun (t : ℝ) : ℝ :=
  (1 / 10000 : ℝ) * Real.cos (Real.pi * t / 2) + cePos t

private noncomputable def ceCandidateDeriv (t : ℝ) : ℝ :=
  -(Real.pi / 20000) * Real.sin (Real.pi * t / 2) + ceVel t

private theorem hasDerivAt_ceCandidateFun (t : ℝ) :
    HasDerivAt ceCandidateFun (ceCandidateDeriv t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s / 2) (Real.pi / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const (2 : ℝ)
  have hcos : HasDerivAt (fun s : ℝ ↦ (1 / 10000 : ℝ) * Real.cos (Real.pi * s / 2))
      (-(Real.pi / 20000) * Real.sin (Real.pi * t / 2)) t := by
    refine (((Real.hasDerivAt_cos (Real.pi * t / 2)).comp t hlin).const_mul
      (1 / 10000 : ℝ)).congr_deriv ?_
    ring
  exact hcos.add (hasDerivAt_cePos t)

private theorem continuous_ceCandidateFun : Continuous ceCandidateFun :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_ceCandidateFun t).continuousAt

private theorem ceCandidateDeriv_neg_on_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ceCandidateDeriv t < 0 := by
  dsimp only [ceCandidateDeriv]
  have harg_pos : 0 < Real.pi * t / 2 := div_pos (mul_pos Real.pi_pos ht.1) zero_lt_two
  have hsin : 0 < Real.sin (Real.pi * t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi harg_pos (by have := Real.pi_pos; nlinarith [ht.2])
  have hd1 : ceVel t ≤ 0 := ceVel_nonpos ht.1.le
  have hpi : 0 < Real.pi / 20000 := div_pos Real.pi_pos (by norm_num)
  nlinarith

private theorem ceCandidateFun_strictAntiOn : StrictAntiOn ceCandidateFun I01 := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) continuous_ceCandidateFun.continuousOn ?_
  rw [interior_Icc]
  intro t ht
  rw [(hasDerivAt_ceCandidateFun t).deriv]
  exact ceCandidateDeriv_neg_on_Ioo ht

private theorem ceCandidateFun_one : ceCandidateFun 1 = 0 := by
  dsimp only [ceCandidateFun]
  rw [mul_one, Real.cos_pi_div_two, mul_zero, zero_add, cePos_one]

private theorem ceCandidateFun_zero_bounds :
    11 / 1000 < ceCandidateFun 0 ∧ ceCandidateFun 0 < 27 / 1000 := by
  dsimp only [ceCandidateFun]
  simp only [mul_zero, zero_div, Real.cos_zero, mul_one]
  obtain ⟨h1, h2⟩ := cePos_zero_bounds
  constructor <;> linarith

private theorem ceCandidateFun_ninety_nine_hundredths_gt :
    69 / 10000 < ceCandidateFun (99 / 100) := by
  dsimp only [ceCandidateFun]
  rw [cePos_of_ge le_rfl]
  have hcos : -1 ≤ Real.cos (Real.pi * (99 / 100) / 2) := Real.neg_one_le_cos _
  linarith

private theorem abs_ceCandidateDeriv_le {t : ℝ} (ht : t ∈ I01) :
    |ceCandidateDeriv t| ≤ 71 / 100 := by
  dsimp only [ceCandidateDeriv]
  have hsin : |Real.sin (Real.pi * t / 2)| ≤ 1 := Real.abs_sin_le_one _
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have h1 : |-(Real.pi / 20000) * Real.sin (Real.pi * t / 2)| ≤ 1 / 1000 := by
    rw [abs_mul, abs_neg, abs_of_pos (div_pos Real.pi_pos (by norm_num))]
    have hnonneg : 0 ≤ |Real.sin (Real.pi * t / 2)| := abs_nonneg _
    nlinarith
  have hd1_lo : -1409 / 2000 ≤ ceVel t := ceVel_ge_lower ht.1
  have hd1_hi : ceVel t ≤ 0 := ceVel_nonpos ht.1
  have h2 : |ceVel t| ≤ 705 / 1000 := abs_le.2 ⟨by linarith, by linarith⟩
  calc |-(Real.pi / 20000) * Real.sin (Real.pi * t / 2) + ceVel t|
      ≤ |-(Real.pi / 20000) * Real.sin (Real.pi * t / 2)| + |ceVel t| := abs_add_le _ _
    _ ≤ 1 / 1000 + 705 / 1000 := add_le_add h1 h2
    _ ≤ 71 / 100 := by norm_num

private noncomputable def ceInvFun (u : ℝ) : ℝ :=
  if h1 : u ≤ 0 then 1
  else if h2 : ceCandidateFun 0 ≤ u then 0
  else Classical.choose
    (intermediate_value_Icc' (a := (0 : ℝ)) (b := 1) zero_le_one
      continuous_ceCandidateFun.continuousOn
      (show u ∈ Icc (ceCandidateFun 1) (ceCandidateFun 0) by
        rw [ceCandidateFun_one]
        exact ⟨by linarith, by linarith⟩))

private theorem ceInvFun_mem (u : ℝ) : ceInvFun u ∈ I01 := by
  dsimp only [ceInvFun]
  split_ifs with h1 h2
  · exact right_mem_Icc.2 zero_le_one
  · exact left_mem_Icc.2 zero_le_one
  · exact (Classical.choose_spec
      (intermediate_value_Icc' (a := (0 : ℝ)) (b := 1) zero_le_one
        continuous_ceCandidateFun.continuousOn
        (show u ∈ Icc (ceCandidateFun 1) (ceCandidateFun 0) by
          rw [ceCandidateFun_one]; exact ⟨by linarith, by linarith⟩))).1

private theorem ceCandidateFun_ceInvFun {u : ℝ} (hu0 : 0 ≤ u) (huR : u ≤ ceCandidateFun 0) :
    ceCandidateFun (ceInvFun u) = u := by
  dsimp only [ceInvFun]
  split_ifs with h1 h2
  · have hu : u = 0 := le_antisymm h1 hu0
    rw [hu, ceCandidateFun_one]
  · exact le_antisymm h2 huR
  · exact (Classical.choose_spec
      (intermediate_value_Icc' (a := (0 : ℝ)) (b := 1) zero_le_one
        continuous_ceCandidateFun.continuousOn
        (show u ∈ Icc (ceCandidateFun 1) (ceCandidateFun 0) by
          rw [ceCandidateFun_one]; exact ⟨by linarith, by linarith⟩))).2

private theorem ceInvFun_ceCandidateFun {t : ℝ} (ht : t ∈ I01) :
    ceInvFun (ceCandidateFun t) = t := by
  have h0 : 0 ≤ ceCandidateFun t := by
    rw [← ceCandidateFun_one]
    exact ceCandidateFun_strictAntiOn.antitoneOn ht (right_mem_Icc.2 zero_le_one) ht.2
  have hR : ceCandidateFun t ≤ ceCandidateFun 0 :=
    ceCandidateFun_strictAntiOn.antitoneOn (left_mem_Icc.2 zero_le_one) ht ht.1
  exact ceCandidateFun_strictAntiOn.injOn (ceInvFun_mem _) ht
    (ceCandidateFun_ceInvFun h0 hR)

private theorem ceInvFun_of_nonpos {u : ℝ} (hu : u ≤ 0) : ceInvFun u = 1 := by
  unfold ceInvFun
  split_ifs
  rfl

private theorem ceInvFun_of_ge {u : ℝ} (hu : ceCandidateFun 0 ≤ u) : ceInvFun u = 0 := by
  unfold ceInvFun
  split_ifs with h1
  · linarith [ceCandidateFun_zero_bounds.1]
  · rfl

private theorem ceInvFun_antitone : Antitone ceInvFun := by
  intro u₁ u₂ hu
  have h0R : (0 : ℝ) ≤ ceCandidateFun 0 := by linarith [ceCandidateFun_zero_bounds.1]
  by_cases h1 : u₂ ≤ 0
  · rw [ceInvFun_of_nonpos (hu.trans h1), ceInvFun_of_nonpos h1]
  push Not at h1
  by_cases h2 : ceCandidateFun 0 ≤ u₁
  · rw [ceInvFun_of_ge h2, ceInvFun_of_ge (h2.trans hu)]
  push Not at h2
  let u₁' : ℝ := max 0 u₁
  let u₂' : ℝ := min (ceCandidateFun 0) u₂
  have heq1 : ceInvFun u₁ = ceInvFun u₁' := by
    by_cases hu1 : u₁ ≤ 0
    · rw [ceInvFun_of_nonpos hu1, show u₁' = 0 from max_eq_left hu1, ceInvFun_of_nonpos le_rfl]
    · push Not at hu1
      rw [show u₁' = u₁ from max_eq_right hu1.le]
  have heq2 : ceInvFun u₂ = ceInvFun u₂' := by
    by_cases hu2 : ceCandidateFun 0 ≤ u₂
    · rw [ceInvFun_of_ge hu2, show u₂' = ceCandidateFun 0 from min_eq_left hu2,
        ceInvFun_of_ge le_rfl]
    · push Not at hu2
      rw [show u₂' = u₂ from min_eq_right hu2.le]
  rw [heq1, heq2]
  have hu12 : u₁' ≤ u₂' := by
    dsimp only [u₁', u₂']
    exact max_le (le_min h0R h1.le) (le_min h2.le hu)
  have heval1 := ceCandidateFun_ceInvFun (le_max_left 0 u₁) (max_le h0R h2.le)
  have heval2 := ceCandidateFun_ceInvFun (le_min h0R h1.le) (min_le_left _ _)
  by_contra! hlt
  have hstrict := ceCandidateFun_strictAntiOn (ceInvFun_mem u₁') (ceInvFun_mem u₂') hlt
  rw [heval1, heval2] at hstrict
  linarith

private theorem continuous_ceInvFun : Continuous ceInvFun := by
  rw [Metric.continuous_iff]
  intro u₀ η hη
  set t₀ : ℝ := ceInvFun u₀
  have ht₀ : t₀ ∈ I01 := ceInvFun_mem u₀
  let t₁ : ℝ := max 0 (t₀ - η / 2)
  let t₂ : ℝ := min 1 (t₀ + η / 2)
  have ht₁ : t₁ ∈ I01 := ⟨le_max_left _ _, max_le zero_le_one (by linarith [ht₀.2])⟩
  have ht₂ : t₂ ∈ I01 :=
    ⟨le_min (by linarith [ht₀.1]) (by linarith [ht₀.1]), min_le_left (1 : ℝ) (t₀ + η / 2)⟩
  have ht₁_le : t₁ ≤ t₀ := max_le ht₀.1 (by linarith)
  have ht₀_le : t₀ ≤ t₂ := le_min ht₀.2 (by linarith)
  let δ₁ : ℝ := if t₁ < t₀ then ceCandidateFun t₁ - u₀ else 1
  let δ₂ : ℝ := if t₀ < t₂ then u₀ - ceCandidateFun t₂ else 1
  have hδ₁ : 0 < δ₁ := by
    dsimp only [δ₁]
    split_ifs with hlt
    · have hlt_f : ceCandidateFun t₀ < ceCandidateFun t₁ :=
        ceCandidateFun_strictAntiOn ht₁ ht₀ hlt
      have hu₀_le : u₀ ≤ ceCandidateFun t₀ := by
        by_cases hu : u₀ ≤ 0
        · rw [show t₀ = 1 from ceInvFun_of_nonpos hu, ceCandidateFun_one]; exact hu
        · push Not at hu
          have huR : u₀ ≤ ceCandidateFun 0 := by
            by_contra! hgt
            have ht0 : t₀ = 0 := ceInvFun_of_ge hgt.le
            linarith [ht₁.1]
          rw [ceCandidateFun_ceInvFun hu.le huR]
      linarith
    · exact zero_lt_one
  have hδ₂ : 0 < δ₂ := by
    dsimp only [δ₂]
    split_ifs with hlt
    · have hlt_f : ceCandidateFun t₂ < ceCandidateFun t₀ :=
        ceCandidateFun_strictAntiOn ht₀ ht₂ hlt
      have hfu₀_le : ceCandidateFun t₀ ≤ u₀ := by
        by_cases huR : ceCandidateFun 0 ≤ u₀
        · rw [show t₀ = 0 from ceInvFun_of_ge huR]; exact huR
        · push Not at huR
          have hu0 : 0 ≤ u₀ := by
            by_contra! hlt0
            have ht1 : t₀ = 1 := ceInvFun_of_nonpos hlt0.le
            linarith [ht₂.2]
          rw [ceCandidateFun_ceInvFun hu0 huR.le]
      linarith
    · exact zero_lt_one
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu ↦ ?_⟩
  rw [Real.dist_eq] at hu ⊢
  have hu_lo : u₀ - min δ₁ δ₂ < u := by linarith [(abs_lt.1 hu).1]
  have hu_hi : u < u₀ + min δ₁ δ₂ := by linarith [(abs_lt.1 hu).2]
  have hlo : t₁ ≤ ceInvFun u := by
    by_cases ht10 : t₁ = 0
    · rw [ht10]; exact (ceInvFun_mem u).1
    · have hlt : t₁ < t₀ := by
        rcases eq_or_lt_of_le ht₁_le with heq | hlt
        · exfalso; apply ht10
          rcases max_cases (0 : ℝ) (t₀ - η / 2) with ⟨hm, _⟩ | ⟨hm, _⟩
          · exact hm
          · have heq' : t₀ - η / 2 = t₀ := hm.symm.trans heq
            generalize t₀ = x at heq'
            have hpos : 0 < η / 2 := half_pos hη
            linarith [heq', hpos]
        · exact hlt
      have hδ : u < ceCandidateFun t₁ := by
        have h1 : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
        have h1' : δ₁ = ceCandidateFun t₁ - u₀ := ite_eq_left_iff.mpr fun h ↦ (h hlt).elim
        linarith
      rw [← ceInvFun_ceCandidateFun ht₁]
      exact ceInvFun_antitone hδ.le
  have hhi : ceInvFun u ≤ t₂ := by
    by_cases ht21 : t₂ = 1
    · rw [ht21]; exact (ceInvFun_mem u).2
    · have hlt : t₀ < t₂ := by
        rcases eq_or_lt_of_le ht₀_le with heq | hlt
        · exfalso; apply ht21
          have hge1 : (1 : ℝ) ≤ t₀ + η / 2 := by
            by_contra! hlt1
            have hm : min (1 : ℝ) (t₀ + η / 2) = t₀ + η / 2 := min_eq_right hlt1.le
            change t₀ = min (1 : ℝ) (t₀ + η / 2) at heq
            linarith
          exact min_eq_left hge1
        · exact hlt
      have hδ : ceCandidateFun t₂ < u := by
        have h2 : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
        have h2' : δ₂ = u₀ - ceCandidateFun t₂ := ite_eq_left_iff.mpr fun h ↦ (h hlt).elim
        linarith
      rw [← ceInvFun_ceCandidateFun ht₂]
      exact ceInvFun_antitone hδ.le
  rw [abs_lt]
  refine ⟨?_, ?_⟩
  · have : t₀ - η < t₁ := by
      dsimp only [t₁]
      exact lt_max_of_lt_right (by linarith)
    linarith
  · have : t₂ < t₀ + η := by
      dsimp only [t₂]
      exact min_lt_of_right_lt (by linarith)
    linarith

private theorem minkowskiAuxH_ceCandidateDeriv_bounds {t : ℝ} (ht : t ∈ I01) :
    1 / 3 < minkowskiAuxH (ceCandidateDeriv t) ∧ minkowskiAuxH (ceCandidateDeriv t) ≤ 1 := by
  refine ⟨?_, minkowskiAuxH_le_one _⟩
  have habs : |ceCandidateDeriv t| ≤ 71 / 100 := abs_ceCandidateDeriv_le ht
  have hsq : ceCandidateDeriv t ^ 2 ≤ (71 / 100 : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (ceCandidateDeriv t)]
  have hpow : (7 / 10 : ℝ) ^ 3 ≤ minkowskiAuxH (ceCandidateDeriv t) :=
    pow_three_le_minkowskiAuxH (ρ := 7 / 10) (by norm_num) (by linarith)
  linarith

private theorem minkowskiAuxH_ceCandidateDeriv_one_lt :
    minkowskiAuxH (ceCandidateDeriv 1) < (9 / 10 : ℝ) ^ 3 := by
  have hd1 : ceCandidateDeriv 1 < -7 / 10 := by
    dsimp only [ceCandidateDeriv]
    rw [mul_one, Real.sin_pi_div_two, mul_one, ceVel_of_ge (by norm_num : (99 / 100 : ℝ) ≤ 1)]
    have hpi : 0 < Real.pi := Real.pi_pos
    linarith
  have hsq : (7 / 10 : ℝ) ^ 2 ≤ ceCandidateDeriv 1 ^ 2 := by nlinarith
  have hval : 1 - ceCandidateDeriv 1 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by linarith
  have hsqrt : √(1 - ceCandidateDeriv 1 ^ 2) ≤ 3 / 4 :=
    (Real.sqrt_le_sqrt hval).trans_eq (Real.sqrt_sq (by norm_num))
  rw [minkowskiAuxH_def, ite_eq_left_iff.mpr fun h ↦ by
    have habs : |ceCandidateDeriv 1| ≤ 71 / 100 :=
      abs_ceCandidateDeriv_le (right_mem_Icc.2 zero_le_one)
    exact (h (by linarith)).elim]
  have hpow : √(1 - ceCandidateDeriv 1 ^ 2) ^ 3 ≤ (3 / 4 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 3
  linarith

private theorem scaledC1_ext_of_c1Fun_eqOn {ε : ℝ} {hε : 0 < ε} {p q : ScaledC1 ε hε}
    (h : EqOn (c1Fun p) (c1Fun q) I01) : p = q := by
  have hval : c1Val p = c1Val q := by
    ext t
    rw [← c1Fun_of_mem p t.2, ← c1Fun_of_mem q t.2]
    exact h t.2
  apply Subtype.ext
  apply Prod.ext
  · rw [← c1Val_apply, ← c1Val_apply]; exact hval
  · rw [← c1ScaledDeriv_apply, ← c1ScaledDeriv_apply]
    ext t
    have hd : derivWithin (c1Fun p) I01 t.1 = derivWithin (c1Fun q) I01 t.1 :=
      derivWithin_congr h (h t.2)
    rw [derivWithin_c1Fun_eq p t.2, derivWithin_c1Fun_eq q t.2,
      c1DerivFun_of_mem p t.2, c1DerivFun_of_mem q t.2] at hd
    have hmul := congrArg (fun x ↦ ε * x) hd
    simpa [← mul_assoc, mul_inv_cancel₀ hε.ne'] using hmul

/-- Explicit continuous nonlinearity providing a counterexample to the unguarded outer-sphere
slope step `(3.22)` in Theorem 1.2 of `arXiv:2608.05711v1`. -/
noncomputable def theorem12CounterexampleF (_t u : ℝ) : ℝ :=
  if u ≤ ceCandidateFun 0 then
    ceKernel (ceInvFun u) / minkowskiAuxH (ceCandidateDeriv (ceInvFun u))
  else
    30 + 1000 * minkowskiPhi u - 1000 * minkowskiPhi (ceCandidateFun 0)

/-- Joint continuity of `theorem12CounterexampleF` on `ℝ × (-1, 1)`. -/
theorem continuousOn_theorem12CounterexampleF :
    ContinuousOn theorem12CounterexampleF.uncurry (univ ×ˢ Ioo (-1 : ℝ) 1) := by
  let gL : ℝ → ℝ := fun u ↦
    ceKernel (ceInvFun u) / minkowskiAuxH (ceCandidateDeriv (ceInvFun u))
  let gR : ℝ → ℝ := fun u ↦
    30 + 1000 * minkowskiPhi u - 1000 * minkowskiPhi (ceCandidateFun 0)
  let g : ℝ → ℝ := fun u ↦ if u ≤ ceCandidateFun 0 then gL u else gR u
  have hgL_cont : Continuous gL := by
    have hnum : Continuous (fun u : ℝ ↦ ceKernel (ceInvFun u)) :=
      continuous_ceKernel.comp continuous_ceInvFun
    have hden : Continuous (fun u : ℝ ↦ minkowskiAuxH (ceCandidateDeriv (ceInvFun u))) := by
      have hd : Continuous ceCandidateDeriv :=
        (continuous_const.mul (Real.continuous_sin.comp (by fun_prop))).add continuous_ceVel
      exact continuous_minkowskiAuxH.comp (hd.comp continuous_ceInvFun)
    exact hnum.div hden fun u ↦
      (lt_trans (by norm_num) (minkowskiAuxH_ceCandidateDeriv_bounds (ceInvFun_mem u)).1).ne'
  have hgR_cont : ContinuousOn gR (Ioo (-1 : ℝ) 1) :=
    (continuousOn_const.add (continuousOn_const.mul continuousOn_minkowskiPhi)).sub
      continuousOn_const
  have hmatch : gL (ceCandidateFun 0) = gR (ceCandidateFun 0) := by
    have hinv0 : ceInvFun (ceCandidateFun 0) = 0 :=
      ceInvFun_ceCandidateFun (left_mem_Icc.2 zero_le_one)
    have hd0 : ceCandidateDeriv 0 = 0 := by
      dsimp only [ceCandidateDeriv]; simp [ceVel_zero]
    dsimp only [gL, gR]
    rw [hinv0, ceKernel_of_le (by norm_num : (0 : ℝ) ≤ 1 / 10000), hd0]
    simp
  have hg_cont : ContinuousOn g (Ioo (-1 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hgL_cont.comp continuous_subtype_val).if_le
      (continuousOn_iff_continuous_domRestrict.1 hgR_cont)
      continuous_subtype_val continuous_const fun x hx ↦ by
        change gL x.1 = gR x.1
        rw [show x.1 = ceCandidateFun 0 from hx, hmatch]
  have heq : EqOn theorem12CounterexampleF.uncurry (fun p : ℝ × ℝ ↦ g p.2)
      (univ ×ˢ Ioo (-1 : ℝ) 1) := fun _ _ ↦ rfl
  refine (hg_cont.comp (continuous_snd (X := ℝ) (Y := ℝ)).continuousOn
    (s := (univ : Set ℝ) ×ˢ Ioo (-1 : ℝ) 1) fun _ hp ↦ hp.2).congr heq

/-- Counterexample to step `(3.22)` in the proof of Theorem 1.2 of `arXiv:2608.05711v1`:
with `β ≡ 0`, `b₂ ≡ 1`, `b₃ ≡ 1000`, `ρ = 9 / 10`, `σ = 69 / 10000`, and `ε = 1 / 10`, all
standing and theorem hypotheses `(H1)`, `(H4)`, `(H5)`, `λ₁(b₂) > 1`, `λ₁(b₃) < ρ³`, and `(1.6)`
hold (`R₀_bar < 1`), and there exist `u₃ ∈ K` with `γ < ‖u₃‖ < 1` and `τ₃ ≥ 0` satisfying
`u₃ = A u₃ + τ₃ φ₁(b₃)`, yet `h(u₃'(1)) < ρ³`, refuting `(3.22)`. -/
theorem theorem12_counterexample_outer_slope_fails :
    let β : ℝ → ℝ := fun _ ↦ 0
    let b₂ : ℝ → ℝ := fun _ ↦ 1
    let b₃ : ℝ → ℝ := fun _ ↦ 1000
    let ρ : ℝ := 9 / 10
    let σ : ℝ := 69 / 10000
    let ε : ℝ := 1 / 10
    have hε : 0 < ε := by norm_num
    have hb₃ : IsNonzeroContinuousWeight b₃ :=
      ⟨continuousOn_const, fun _ _ ↦ by norm_num, 0, left_mem_Icc.2 zero_le_one, by norm_num⟩
    IsSemipositoneNonlinearity theorem12CounterexampleF β ∧
      HasOriginSublinearBound theorem12CounterexampleF σ b₂ ∧
      1 < ODE.mixedBvpFirstEig b₂ ∧
      ODE.mixedBvpFirstEig b₃ < ρ ^ 3 ∧
      ∃ γ ∈ Ioo (0 : ℝ) 1,
        HasUnitSuperlinearBound theorem12CounterexampleF γ b₃ ∧
        ∃ C₁ > 0,
          (∀ t ∈ I01, ∀ u ∈ Icc (0 : ℝ) γ,
            |theorem12CounterexampleF t u - b₃ t * minkowskiPhi u| ≤ C₁) ∧
          C₁ * (∫ t in (0 : ℝ)..1, ODE.mixedBvpFirstEigFun b₃ t) <
            (ρ ^ 3 - ODE.mixedBvpFirstEig b₃) * ODE.mixedBvpDelta β ^ 2 *
              ∫ t in (0 : ℝ)..1, b₃ t * ODE.mixedBvpGreen β t t ^ 2 ∧
          let R₀_bar : ℝ :=
            (C₁ * ∫ t in (0 : ℝ)..1, ODE.mixedBvpFirstEigFun b₃ t) /
              ((ρ ^ 3 - ODE.mixedBvpFirstEig b₃) * ODE.mixedBvpDelta β ^ 2 *
                ∫ t in (0 : ℝ)..1, b₃ t * ODE.mixedBvpGreen β t t ^ 2)
          R₀_bar < 1 ∧
          ∃ u₃ ∈ positiveCone β ε hε,
            γ < ‖u₃‖ ∧ ‖c1Val u₃‖ < 1 ∧
            (∃ τ₃ : ℝ, 0 ≤ τ₃ ∧
              u₃ = nonlinearOp theorem12CounterexampleF β ε hε u₃ +
                τ₃ • firstEigScaledC1 b₃ hb₃ ε hε) ∧
            minkowskiAuxH (c1DerivFun u₃ 1) < ρ ^ 3 := by
  intro β b₂ b₃ ρ σ ε hε hb₃
  let γ : ℝ := ceCandidateFun (1 / 10000)
  obtain ⟨hR_gt, hR_lt⟩ := ceCandidateFun_zero_bounds
  have hγ_lt_R : γ < ceCandidateFun 0 :=
    ceCandidateFun_strictAntiOn (left_mem_Icc.2 zero_le_one)
      (show (1 / 10000 : ℝ) ∈ I01 from ⟨by norm_num, by norm_num⟩) (by norm_num)
  have hγ_gt_zero : 0 < γ := by
    rw [← ceCandidateFun_one]
    exact ceCandidateFun_strictAntiOn
      (show (1 / 10000 : ℝ) ∈ I01 from ⟨by norm_num, by norm_num⟩)
      (right_mem_Icc.2 zero_le_one) (by norm_num)
  have hf_nonneg : ∀ t : ℝ, ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ theorem12CounterexampleF t u := by
    intro t u hu
    dsimp only [theorem12CounterexampleF]
    split_ifs with hle
    · exact div_nonneg (ceKernel_nonneg _) (minkowskiAuxH_nonneg _)
    · push Not at hle
      have hphi_mono : minkowskiPhi (ceCandidateFun 0) ≤ minkowskiPhi u :=
        strictMonoOn_minkowskiPhi.monotoneOn ⟨by linarith, by linarith⟩
          ⟨by linarith [hu.1], hu.2⟩ hle.le
      linarith
  have hf_zero_of_le_sigma : ∀ t : ℝ, ∀ u : ℝ, u ≤ σ → theorem12CounterexampleF t u = 0 := by
    intro t u hu
    dsimp only [σ] at hu
    have huR : u ≤ ceCandidateFun 0 := by linarith
    dsimp only [theorem12CounterexampleF]
    rw [ite_eq_left_iff.mpr fun h ↦ (h huR).elim]
    have hinv_ge : 99 / 100 ≤ ceInvFun u := by
      have h99 := ceCandidateFun_ninety_nine_hundredths_gt
      by_contra! hlt
      have hanti := ceCandidateFun_strictAntiOn (ceInvFun_mem u)
        (show (99 / 100 : ℝ) ∈ I01 from ⟨by norm_num, by norm_num⟩) hlt
      by_cases hu0 : u ≤ 0
      · have h1 : ceInvFun u = 1 := ceInvFun_of_nonpos hu0
        linarith
      · push Not at hu0
        rw [ceCandidateFun_ceInvFun hu0.le huR] at hanti
        linarith
    rw [ceKernel_of_ge hinv_ge, zero_div]
  have hh1 : IsSemipositoneNonlinearity theorem12CounterexampleF β := by
    refine ⟨continuousOn_theorem12CounterexampleF.mono (fun p hp ↦ ⟨trivial, ?_⟩),
      fun t _ ↦ hf_zero_of_le_sigma t 0 (by dsimp only [σ]; norm_num),
      continuousOn_const, fun _ _ ↦ le_rfl, fun t _ u hu ↦ ?_⟩
    · simp only [mem_Ioo]; exact ⟨by linarith [hp.2.1], hp.2.2⟩
    · simp only [β, neg_zero, zero_mul]; exact hf_nonneg t u hu
  have hh4 : HasOriginSublinearBound theorem12CounterexampleF σ b₂ := by
    refine ⟨by dsimp only [σ]; norm_num,
      ⟨continuousOn_const, fun _ _ ↦ by norm_num, 0, left_mem_Icc.2 zero_le_one, by norm_num⟩,
      fun t _ u hu huσ ↦ ?_⟩
    rw [hf_zero_of_le_sigma t u huσ]
    simp only [b₂, one_mul]
    exact hu.1
  have hphi_R_le : 1000 * minkowskiPhi (ceCandidateFun 0) ≤ 30 := by
    have hsq : ceCandidateFun 0 ^ 2 ≤ 1 - (9 / 10 : ℝ) ^ 2 := by nlinarith
    have hdiv := minkowskiPhi_le_div (by linarith : 0 ≤ ceCandidateFun 0)
      (by norm_num : (0 : ℝ) < 9 / 10) hsq
    have h1 : ceCandidateFun 0 / (9 / 10 : ℝ) ≤ (27 / 1000 : ℝ) / (9 / 10 : ℝ) :=
      div_le_div_of_nonneg_right hR_lt.le (by norm_num)
    linarith
  have hh5 : HasUnitSuperlinearBound theorem12CounterexampleF γ b₃ := by
    refine ⟨⟨hγ_gt_zero, by linarith⟩, hb₃, fun t _ u hu ↦ ?_⟩
    have hu_pos : 0 ≤ u := by linarith [hu.1]
    by_cases huR : u ≤ ceCandidateFun 0
    · dsimp only [theorem12CounterexampleF]
      rw [ite_eq_left_iff.mpr fun h ↦ (h huR).elim]
      have hinv_le : ceInvFun u ≤ 1 / 10000 := by
        by_contra! hgt
        have hanti := ceCandidateFun_strictAntiOn
          (show (1 / 10000 : ℝ) ∈ I01 from ⟨by norm_num, by norm_num⟩)
          (ceInvFun_mem u) hgt
        rw [ceCandidateFun_ceInvFun hu_pos huR] at hanti
        have hu1 : ceCandidateFun (1 / 10000) ≤ u := hu.1
        linarith
      rw [ceKernel_of_le hinv_le]
      have hH_pos : 0 < minkowskiAuxH (ceCandidateDeriv (ceInvFun u)) :=
        lt_trans (by norm_num) (minkowskiAuxH_ceCandidateDeriv_bounds (ceInvFun_mem u)).1
      have hH_le : minkowskiAuxH (ceCandidateDeriv (ceInvFun u)) ≤ 1 :=
        (minkowskiAuxH_ceCandidateDeriv_bounds (ceInvFun_mem u)).2
      have h30_le : 30 ≤ 30 / minkowskiAuxH (ceCandidateDeriv (ceInvFun u)) := by
        rw [le_div_iff₀ hH_pos]; linarith
      have hphi_mono : minkowskiPhi u ≤ minkowskiPhi (ceCandidateFun 0) :=
        strictMonoOn_minkowskiPhi.monotoneOn ⟨by linarith [hu_pos], hu.2⟩
          ⟨by linarith, by linarith⟩ huR
      dsimp only [b₃]; linarith
    · push Not at huR
      dsimp only [theorem12CounterexampleF]
      rw [ite_eq_right_iff.mpr fun h ↦ (not_le.2 huR h).elim]
      dsimp only [b₃]; linarith
  have heig2 : 1 < ODE.mixedBvpFirstEig b₂ := by
    dsimp only [b₂]; rw [ODE.mixedBvpFirstEig_const zero_lt_one]
    have hpi : 3 < Real.pi := Real.pi_gt_three; nlinarith
  have heig3_eq : ODE.mixedBvpFirstEig b₃ = Real.pi ^ 2 / 4000 := by
    dsimp only [b₃]; rw [ODE.mixedBvpFirstEig_const (by norm_num : (0 : ℝ) < 1000)]; ring
  have heig3 : ODE.mixedBvpFirstEig b₃ < ρ ^ 3 := by
    rw [heig3_eq]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
    dsimp only [ρ]; nlinarith
  have hint_phi : ∫ t in (0 : ℝ)..1, ODE.mixedBvpFirstEigFun b₃ t = 2 / Real.pi := by
    have heq : (fun t : ℝ ↦ ODE.mixedBvpFirstEigFun b₃ t) =
        fun t ↦ Real.cos (Real.pi * t / 2) :=
      funext fun t ↦ ODE.mixedBvpFirstEigFun_const (by norm_num : (0 : ℝ) < 1000) t
    rw [heq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (2 / Real.pi) * Real.sin (Real.pi * s / 2))
          (Real.cos (Real.pi * t / 2)) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s / 2) (Real.pi / 2) t := by
        simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const (2 : ℝ)
      refine (((Real.hasDerivAt_sin (Real.pi * t / 2)).comp t hlin).const_mul
        (2 / Real.pi)).congr_deriv ?_
      field_simp [hpi]
    have hint : IntervalIntegrable (fun t : ℝ ↦ Real.cos (Real.pi * t / 2)) volume 0 1 :=
      (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp [Real.sin_zero, Real.sin_pi_div_two]
  have hint_green : ∫ t in (0 : ℝ)..1, b₃ t * ODE.mixedBvpGreen β t t ^ 2 = 1000 / 3 := by
    have heq : (fun t : ℝ ↦ b₃ t * ODE.mixedBvpGreen β t t ^ 2) =
        fun t ↦ (1000 : ℝ) * (1 - t) ^ 2 :=
      funext fun t ↦ by dsimp only [b₃, β]; rw [mixedBvpGreen_diag_const_zero]
    rw [heq, intervalIntegral.integral_const_mul, integral_one_sub_sq]; norm_num
  have hC1_bound : ∀ t ∈ I01, ∀ u ∈ Icc (0 : ℝ) γ,
      |theorem12CounterexampleF t u - b₃ t * minkowskiPhi u| ≤ 300 := by
    intro t _ u hu
    have huR : u ≤ ceCandidateFun 0 := by linarith [hu.2]
    have hphi_mono : minkowskiPhi u ≤ minkowskiPhi (ceCandidateFun 0) :=
      strictMonoOn_minkowskiPhi.monotoneOn ⟨by linarith [hu.1], by linarith⟩
        ⟨by linarith, by linarith⟩ huR
    have hphi_le : b₃ t * minkowskiPhi u ≤ 30 := by dsimp only [b₃]; linarith
    have hphi_nonneg : 0 ≤ b₃ t * minkowskiPhi u :=
      mul_nonneg (by norm_num) (minkowskiPhi_nonneg hu.1)
    have hf_le : theorem12CounterexampleF t u ≤ 300 := by
      dsimp only [theorem12CounterexampleF]
      rw [ite_eq_left_iff.mpr fun h ↦ (h huR).elim]
      have hH_gt : 1 / 3 < minkowskiAuxH (ceCandidateDeriv (ceInvFun u)) :=
        (minkowskiAuxH_ceCandidateDeriv_bounds (ceInvFun_mem u)).1
      rw [div_le_iff₀ (by linarith)]; linarith [ceKernel_le_hundred (ceInvFun u)]
    rw [abs_le]
    refine ⟨by linarith [hf_nonneg t u ⟨hu.1, by linarith⟩], by linarith⟩
  have h16 : (300 : ℝ) * (∫ t in (0 : ℝ)..1, ODE.mixedBvpFirstEigFun b₃ t) <
      (ρ ^ 3 - ODE.mixedBvpFirstEig b₃) * ODE.mixedBvpDelta β ^ 2 *
        ∫ t in (0 : ℝ)..1, b₃ t * ODE.mixedBvpGreen β t t ^ 2 := by
    rw [hint_phi, hint_green]
    have hbeta : ODE.mixedBvpDelta β = 1 := by dsimp only [β]; exact mixedBvpDelta_const_zero
    rw [hbeta]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hpi_le : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
    have hlhs : (300 : ℝ) * (2 / Real.pi) < 200 := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; linarith
    have hrhs : 230 < (ρ ^ 3 - ODE.mixedBvpFirstEig b₃) * 1 ^ 2 * (1000 / 3) := by
      rw [heig3_eq]; dsimp only [ρ]; nlinarith
    linarith
  have hden_pos : 0 < (ρ ^ 3 - ODE.mixedBvpFirstEig b₃) * ODE.mixedBvpDelta β ^ 2 *
      ∫ t in (0 : ℝ)..1, b₃ t * ODE.mixedBvpGreen β t t ^ 2 := by
    have hnum_nonneg : 0 ≤ (300 : ℝ) * ∫ t in (0 : ℝ)..1, ODE.mixedBvpFirstEigFun b₃ t := by
      rw [hint_phi]; exact mul_nonneg (by norm_num) (div_nonneg (by norm_num) Real.pi_pos.le)
    linarith
  have hR0_lt : ((300 : ℝ) * ∫ t in (0 : ℝ)..1, ODE.mixedBvpFirstEigFun b₃ t) /
      ((ρ ^ 3 - ODE.mixedBvpFirstEig b₃) * ODE.mixedBvpDelta β ^ 2 *
        ∫ t in (0 : ℝ)..1, b₃ t * ODE.mixedBvpGreen β t t ^ 2) < 1 :=
    (div_lt_one hden_pos).2 h16
  have hce_c1 : ContDiffOn ℝ 1 ceCandidateFun I01 := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
    refine ⟨fun t _ ↦ (hasDerivAt_ceCandidateFun t).differentiableAt.differentiableWithinAt, ?_⟩
    have hd : Continuous ceCandidateDeriv :=
      (continuous_const.mul (Real.continuous_sin.comp (by fun_prop))).add continuous_ceVel
    exact hd.continuousOn.congr fun t ht ↦
      ((hasDerivAt_ceCandidateFun t).hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Icc zero_lt_one t ht)
  let u₃ : ScaledC1 ε hε := mkScaledC1 (hε := hε) hce_c1
  have hu₃_fun : ∀ t ∈ I01, c1Fun u₃ t = ceCandidateFun t := fun _ ht ↦
    c1Fun_mkScaledC1 hce_c1 ht
  have hu₃_deriv : ∀ t ∈ I01, c1DerivFun u₃ t = ceCandidateDeriv t := fun t ht ↦ by
    rw [c1DerivFun_mkScaledC1 hce_c1 ht]
    exact ((hasDerivAt_ceCandidateFun t).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)
  have hu₃_ico : ∀ t ∈ I01, c1Fun u₃ t ∈ Ico (0 : ℝ) 1 := by
    intro t ht; rw [hu₃_fun t ht]; refine ⟨?_, ?_⟩
    · rw [← ceCandidateFun_one]
      exact ceCandidateFun_strictAntiOn.antitoneOn ht (right_mem_Icc.2 zero_le_one) ht.2
    · have hle : ceCandidateFun t ≤ ceCandidateFun 0 :=
        ceCandidateFun_strictAntiOn.antitoneOn (left_mem_Icc.2 zero_le_one) ht ht.1
      linarith
  have hcePos_green : EqOn cePos (ODE.mixedBvpGreenOp β ceKernel) I01 := by
    refine ODE.mixedBvpGreenOp_unique continuousOn_const (fun _ _ ↦ le_rfl)
      continuous_ceKernel.continuousOn contDiff_two_cePos.contDiffOn ?_ ?_ cePos_one
    · intro t _
      have hd1 : deriv cePos = ceVel := funext fun s ↦ (hasDerivAt_cePos s).deriv
      have hd2 : deriv ceVel = fun s ↦ -ceKernel s := funext fun s ↦ (hasDerivAt_ceVel s).deriv
      rw [hd1, hd2]; dsimp only [β]; ring
    · rw [((hasDerivAt_cePos 0).hasDerivWithinAt (s := I01)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one)), ceVel_zero]
  have hterm_eq : EqOn (nonlinearityTerm theorem12CounterexampleF β ε hε u₃) ceKernel I01 := by
    intro s hs
    rw [nonlinearityTerm_apply, hu₃_fun s hs, hu₃_deriv s hs]
    have hle : ceCandidateFun s ≤ ceCandidateFun 0 :=
      ceCandidateFun_strictAntiOn.antitoneOn (left_mem_Icc.2 zero_le_one) hs hs.1
    have hH_ne : minkowskiAuxH (ceCandidateDeriv s) ≠ 0 :=
      (lt_trans (by norm_num) (minkowskiAuxH_ceCandidateDeriv_bounds hs).1).ne'
    dsimp only [theorem12CounterexampleF, β]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim, ceInvFun_ceCandidateFun hs, zero_mul, add_zero,
      div_mul_cancel₀ _ hH_ne]
  have hterm_cont : ContinuousOn (nonlinearityTerm theorem12CounterexampleF β ε hε u₃) I01 :=
    continuousOn_nonlinearityTerm hh1.1 continuousOn_const hu₃_ico
  have hgreen_eq :
      EqOn (ODE.mixedBvpGreenOp β (nonlinearityTerm theorem12CounterexampleF β ε hε u₃))
        (ODE.mixedBvpGreenOp β ceKernel) I01 := by
    refine ODE.mixedBvpGreenOp_unique continuousOn_const (fun _ _ ↦ le_rfl)
      continuous_ceKernel.continuousOn
      (ODE.contDiffOn_mixedBvpGreenOp continuousOn_const (fun _ _ ↦ le_rfl) hterm_cont) ?_ ?_ ?_
    · intro t ht
      rw [ODE.mixedBvpGreenOp_ode_Ioo continuousOn_const (fun _ _ ↦ le_rfl) hterm_cont ht,
        hterm_eq (Ioo_subset_Icc_self ht)]
    · exact ODE.derivWithin_mixedBvpGreenOp_zero continuousOn_const hterm_cont
    · exact ODE.mixedBvpGreenOp_one continuousOn_const hterm_cont
  have hu₃_fixed : u₃ = nonlinearOp theorem12CounterexampleF β ε hε u₃ +
      (1 / 10000 : ℝ) • firstEigScaledC1 b₃ hb₃ ε hε := by
    refine scaledC1_ext_of_c1Fun_eqOn fun t ht ↦ ?_
    rw [c1Fun_add, c1Fun_smul,
      c1Fun_nonlinearOp_eq_of_mem_Ico hh1 hu₃_ico ht, hgreen_eq ht, ← hcePos_green ht,
      c1Fun_firstEigScaledC1 hb₃ ε hε ht,
      ODE.mixedBvpFirstEigFun_const (by norm_num : (0 : ℝ) < 1000) t,
      hu₃_fun t ht]
    dsimp only [ceCandidateFun]; ring
  have hu₃_cone : u₃ ∈ positiveCone β ε hε := by
    have hd2_at : ∀ t : ℝ, HasDerivAt ceCandidateDeriv
        (-((Real.pi / 20000) * (Real.pi / 2) * Real.cos (Real.pi * t / 2)) - ceKernel t) t := by
      intro t
      have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s / 2) (Real.pi / 2) t := by
        simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const (2 : ℝ)
      have hsin : HasDerivAt (fun s : ℝ ↦ -(Real.pi / 20000) * Real.sin (Real.pi * s / 2))
          (-((Real.pi / 20000) * (Real.pi / 2) * Real.cos (Real.pi * t / 2))) t := by
        refine (((Real.hasDerivAt_sin (Real.pi * t / 2)).comp t hlin).const_mul
          (-(Real.pi / 20000))).congr_deriv ?_
        ring
      have hsum := hsin.add (hasDerivAt_ceVel t)
      have hfn : (fun s : ℝ ↦ -(Real.pi / 20000) * Real.sin (Real.pi * s / 2)) + ceVel =
          ceCandidateDeriv := rfl
      rw [hfn] at hsum; exact hsum.congr_deriv (by ring)
    have hderiv_anti : AntitoneOn ceCandidateDeriv I01 := by
      have hd_cont : Continuous ceCandidateDeriv :=
        (continuous_const.mul (Real.continuous_sin.comp (by fun_prop))).add continuous_ceVel
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hd_cont.continuousOn
        (fun t _ ↦ (hd2_at t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [interior_Icc] at ht; rw [(hd2_at t).deriv]
      have hcos_nonneg : 0 ≤ Real.cos (Real.pi * t / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by have := Real.pi_pos; nlinarith [ht.1],
          by have := Real.pi_pos; nlinarith [ht.2]⟩
      have hker_nonneg : 0 ≤ ceKernel t := ceKernel_nonneg t
      have hcoeff_nonneg : 0 ≤ (Real.pi / 20000) * (Real.pi / 2) := by positivity
      nlinarith
    have hsec : ∀ t ∈ I01, (1 - t) * ceCandidateFun 0 ≤ ceCandidateFun t := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · ring_nf; exact le_rfl
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · rw [ceCandidateFun_one]; ring_nf; exact le_rfl
      obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope ceCandidateFun ceCandidateDeriv ht0
        continuous_ceCandidateFun.continuousOn fun s _ ↦ hasDerivAt_ceCandidateFun s
      obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope ceCandidateFun ceCandidateDeriv ht1
        continuous_ceCandidateFun.continuousOn fun s _ ↦ hasDerivAt_ceCandidateFun s
      have hc1_mem : c₁ ∈ I01 := ⟨hc₁.1.le, hc₁.2.le.trans ht.2⟩
      have hc2_mem : c₂ ∈ I01 := ⟨ht.1.trans hc₂.1.le, hc₂.2.le⟩
      have hderiv_le : ceCandidateDeriv c₂ ≤ ceCandidateDeriv c₁ :=
        hderiv_anti hc1_mem hc2_mem (hc₁.2.trans hc₂.1).le
      rw [hslope₁, hslope₂, ceCandidateFun_one, zero_sub, sub_zero] at hderiv_le
      rw [div_le_div_iff₀ (sub_pos.2 ht1) ht0] at hderiv_le
      nlinarith
    have hnorm_val : ‖c1Val u₃‖ ≤ ceCandidateFun 0 := by
      rw [ContinuousMap.norm_le (c1Val u₃) (by linarith)]
      intro t
      have hnonneg_t : 0 ≤ ceCandidateFun t.1 := by
        rw [← hu₃_fun t.1 t.2]; exact (hu₃_ico t.1 t.2).1
      rw [Real.norm_eq_abs, ← c1Fun_of_mem u₃ t.2, hu₃_fun t.1 t.2, abs_of_nonneg hnonneg_t]
      exact ceCandidateFun_strictAntiOn.antitoneOn (left_mem_Icc.2 zero_le_one) t.2 t.2.1
    rw [mem_positiveCone_iff]
    intro t
    have hdelta : ODE.mixedBvpDelta β = 1 := by dsimp only [β]; exact mixedBvpDelta_const_zero
    have hgreen : ODE.mixedBvpGreen β t.1 t.1 = 1 - t.1 := by
      dsimp only [β]; exact mixedBvpGreen_diag_const_zero t.1
    rw [hdelta, hgreen, one_mul, ← c1Fun_of_mem u₃ t.2, hu₃_fun t.1 t.2]
    exact (mul_le_mul_of_nonneg_left hnorm_val (by linarith [t.2.2])).trans (hsec t.1 t.2)
  refine ⟨hh1, hh4, heig2, heig3, γ, ⟨hγ_gt_zero, by linarith⟩, hh5, 300, by norm_num,
    hC1_bound, h16, hR0_lt, u₃, hu₃_cone, ?_, ?_, ⟨1 / 10000, by norm_num, hu₃_fixed⟩, ?_⟩
  · have h0 : ceCandidateFun 0 ≤ ‖c1Val u₃‖ := by
      have hle := ContinuousMap.norm_coe_le_norm (c1Val u₃) ⟨0, left_mem_Icc.2 zero_le_one⟩
      rwa [Real.norm_eq_abs, ← c1Fun_of_mem u₃ (left_mem_Icc.2 zero_le_one),
        hu₃_fun 0 (left_mem_Icc.2 zero_le_one), abs_of_nonneg (by linarith)] at hle
    exact lt_of_lt_of_le (lt_of_lt_of_le hγ_lt_R h0) (norm_c1Val_le_norm u₃)
  · rw [ContinuousMap.norm_lt_iff _ zero_lt_one]
    intro t
    have hnonneg_t : 0 ≤ ceCandidateFun t.1 := by
      rw [← hu₃_fun t.1 t.2]; exact (hu₃_ico t.1 t.2).1
    rw [Real.norm_eq_abs, ← c1Fun_of_mem u₃ t.2, hu₃_fun t.1 t.2, abs_of_nonneg hnonneg_t]
    have hle : ceCandidateFun t.1 ≤ ceCandidateFun 0 :=
      ceCandidateFun_strictAntiOn.antitoneOn (left_mem_Icc.2 zero_le_one) t.2 t.2.1
    linarith
  · rw [hu₃_deriv 1 (right_mem_Icc.2 zero_le_one)]; exact minkowskiAuxH_ceCandidateDeriv_one_lt

end Papers.arxiv_2608_05711

end
