module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narumi Fujii, Martin Moriamé, Maxime
   Lucas, Hiroya Nakao, Timoteo Carletti, "Higher-order interactions for controlling
   time-delayed Kuramoto model", arXiv:2607.10759 (v1), https://arxiv.org/abs/2607.10759v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Estimation.IntervalRegression.BandLoss
public import Papers.arxiv_2607_10759.Averaging
public import Papers.arxiv_2607_10759.Model
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Nonlinear Mean-Field Feedback Control and Global RMSE Evaluation

This module formalizes the nonlinear mean-field feedback control law `u = C R (R - E) cos Ψ`
for the time-delayed Kuramoto model, comparing the averaged one-dimensional amplitude equations
derived under the higher-order (`O(ε² τ)`) and pairwise (Sakaguchi–Kuramoto) approximations, as
well as the Global RMSE metric used to evaluate numerical simulations.

## Main declarations

- `nonlinearFeedbackGain`: quadratic radial gain `D(R) = C R (R - E)` for nonlinear mean-field
  feedback control.
- `higherOrderCase2RHS`, `higherOrderCase2Discrim`, `higherOrderCase2RootPlus`,
  `higherOrderCase2RootMinus`: the higher-order reduced amplitude vector field `f_h^2`, quadratic
  discriminant, and interior fixed points `\bar R^*_{h,±}`.
- `higherOrderCase2RHS_eq_mul_roots`, `higherOrderCase2RHS_eq_zero_iff`: polynomial factorization
  and complete fixed-point characterization when the discriminant is nonnegative.
- `hasDerivAt_higherOrderCase2RHS`, `deriv_higherOrderCase2RHS_zero`,
  `deriv_higherOrderCase2RHS_one`, `deriv_higherOrderCase2RHS_rootPlus`,
  `deriv_higherOrderCase2RHS_rootMinus`, `deriv_higherOrderCase2RHS_rootMinus_neg`,
  `deriv_higherOrderCase2RHS_rootPlus_pos`: exact stability derivatives and linear stability of
  `\bar R^*_{h,-}` (instability of `\bar R^*_{h,+}`) in `(0, 1)`.
- `exists_higherOrderCase2_stabilizing_Rref`: arbitrary intermediate synchronization level
  `R_ref ∈ (0, 1)` can be stabilized by tuning `(C, E)`.
- `exists_bistable_zero_one_higherOrderCase2`, `exists_bistable_one_intermediate_higherOrderCase2`,
  `not_bistable_zero_intermediate_higherOrderCase2`: existence of `(0, 1)` bistability and
  `(1, \bar R^*_{h,-})` bistability, and impossibility of `(0, \bar R^*_{h,-})` bistability.
- `pairwiseCase2RHS`, `pairwiseCase2Root`, `pairwiseCase2RHS_eq_zero_iff`,
  `deriv_pairwiseCase2RHS_zero`, `deriv_pairwiseCase2RHS_one`, `deriv_pairwiseCase2RHS_root`,
  `exists_pairwiseCase2_stabilizing_Rref`, `not_bistable_one_intermediate_pairwiseCase2`,
  `not_bistable_zero_intermediate_pairwiseCase2`: pairwise reduced amplitude dynamics, arbitrary
  intermediate stabilization, and absence of bistability with the intermediate root.
- `globalRMSE`, `globalRMSE_nonneg`, `globalRMSE_eq_zero_iff`, `globalRMSE_self`: Global RMSE
  metric and its basic properties, together with benchmark parameter regime verifications.

## Source correspondence

- `sec:feedbck` (`eq:control2`): `nonlinearFeedbackGain`, `feedbackControl_nonlinearFeedbackGain`.
- `sec:feedbck` (`eq:higher_order_control2`, `eq:condition_higher-order_control2`,
  `eq:condition_higher-order_control2_Rref`): `higherOrderCase2RHS`, `higherOrderCase2Discrim`,
  `higherOrderCase2RootPlus`, `higherOrderCase2RootMinus`, `higherOrderCase2RHS_eq_mul_roots`,
  `higherOrderCase2RHS_eq_zero_iff`, `deriv_higherOrderCase2RHS_zero`,
  `deriv_higherOrderCase2RHS_one`, `deriv_higherOrderCase2RHS_rootPlus`,
  `deriv_higherOrderCase2RHS_rootMinus`, `deriv_higherOrderCase2RHS_rootMinus_neg`,
  `deriv_higherOrderCase2RHS_rootPlus_pos`, `exists_higherOrderCase2_stabilizing_Rref`,
  `exists_bistable_zero_one_higherOrderCase2`, `exists_bistable_one_intermediate_higherOrderCase2`,
  `not_bistable_zero_intermediate_higherOrderCase2`.
- `sec:feedbck` (`eq:pairwise_control2`, `eq:condition_pairwise_control2`,
  `eq:condition_pairwise_control2_Rref`): `pairwiseCase2RHS`, `pairwiseCase2Root`,
  `pairwiseCase2RHS_eq_zero_iff`, `deriv_pairwiseCase2RHS_zero`, `deriv_pairwiseCase2RHS_one`,
  `deriv_pairwiseCase2RHS_root`, `exists_pairwiseCase2_stabilizing_Rref`,
  `not_bistable_one_intermediate_pairwiseCase2`, `not_bistable_zero_intermediate_pairwiseCase2`.
- `sec:numsim` (`eq:RMSE`): `globalRMSE`, `globalRMSE_nonneg`, `globalRMSE_eq_zero_iff`,
  `globalRMSE_self`, and benchmark parameter regime corollaries.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10759

open Real Finset

/-- Nonlinear radial feedback gain `D(R) = C R (R - E)` for quadratic mean-field control. -/
def nonlinearFeedbackGain (C E R : ℝ) : ℝ :=
  C * R * (R - E)

theorem nonlinearFeedbackGain_def (C E R : ℝ) :
    nonlinearFeedbackGain C E R = C * R * (R - E) :=
  rfl

/-- Full nonlinear mean-field feedback signal `u = C R (R - E) cos Ψ`. -/
theorem feedbackControl_nonlinearFeedbackGain (C E R Ψ : ℝ) :
    feedbackControl (nonlinearFeedbackGain C E) R Ψ = C * R * (R - E) * Real.cos Ψ := by
  rw [feedbackControl_def, nonlinearFeedbackGain_def]

/-- Right-hand side `f_h^2(\bar R)` of the averaged one-dimensional order-parameter amplitude
equation in the higher-order approximation under nonlinear feedback `u = C R (R - E) cos Ψ`. -/
noncomputable def higherOrderCase2RHS (p : KuramotoParams) (C E Rbar : ℝ) : ℝ :=
  Rbar * (1 - Rbar ^ 2) *
    (((p.ε / 2) * Real.cos (p.ω₀ * p.τ) -
        (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ) +
        (p.τ * p.ε ^ 2 / 4) * Rbar ^ 2) -
      p.ε * C * (Rbar - E) / 4)

theorem higherOrderCase2RHS_def (p : KuramotoParams) (C E Rbar : ℝ) :
    higherOrderCase2RHS p C E Rbar =
      Rbar * (1 - Rbar ^ 2) *
        (((p.ε / 2) * Real.cos (p.ω₀ * p.τ) -
            (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ) +
            (p.τ * p.ε ^ 2 / 4) * Rbar ^ 2) -
          p.ε * C * (Rbar - E) / 4) :=
  rfl

/-- Equivalence between `higherOrderCase2RHS` and the general higher-order reduced vector field
`higherOrderReducedRHS` evaluated at the nonlinear feedback gain `D(R) = C * R * (R - E)`. -/
theorem higherOrderCase2RHS_eq_higherOrderReducedRHS (p : KuramotoParams) (C E Rbar : ℝ) :
    higherOrderCase2RHS p C E Rbar =
      higherOrderReducedRHS p (nonlinearFeedbackGain C E) Rbar := by
  rw [higherOrderCase2RHS_def, higherOrderReducedRHS_def, nonlinearFeedbackGain_def]
  ring

/-- Quadratic discriminant governing the existence of the interior fixed points `\bar R^*_{h,±}`
in the higher-order reduced amplitude equation under nonlinear feedback control. -/
noncomputable def higherOrderCase2Discrim (p : KuramotoParams) (C E : ℝ) : ℝ :=
  let α := (p.ε / 2) * Real.cos (p.ω₀ * p.τ) - (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ)
  let β := p.τ * p.ε ^ 2 / 4
  (p.ε * C / (4 * β)) ^ 2 - 4 * (α / β + (p.ε * C / (4 * β)) * E)

theorem higherOrderCase2Discrim_def (p : KuramotoParams) (C E : ℝ) :
    higherOrderCase2Discrim p C E =
      let α := (p.ε / 2) * Real.cos (p.ω₀ * p.τ) - (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ)
      let β := p.τ * p.ε ^ 2 / 4
      (p.ε * C / (4 * β)) ^ 2 - 4 * (α / β + (p.ε * C / (4 * β)) * E) :=
  rfl

/-- Upper quadratic root `\bar R^*_{h,+}` of the higher-order reduced amplitude equation under
nonlinear feedback control. -/
noncomputable def higherOrderCase2RootPlus (p : KuramotoParams) (C E : ℝ) : ℝ :=
  let β := p.τ * p.ε ^ 2 / 4
  (p.ε * C / (4 * β) + Real.sqrt (higherOrderCase2Discrim p C E)) / 2

theorem higherOrderCase2RootPlus_def (p : KuramotoParams) (C E : ℝ) :
    higherOrderCase2RootPlus p C E =
      let β := p.τ * p.ε ^ 2 / 4
      (p.ε * C / (4 * β) + Real.sqrt (higherOrderCase2Discrim p C E)) / 2 :=
  rfl

/-- Lower quadratic root `\bar R^*_{h,-}` of the higher-order reduced amplitude equation under
nonlinear feedback control. -/
noncomputable def higherOrderCase2RootMinus (p : KuramotoParams) (C E : ℝ) : ℝ :=
  let β := p.τ * p.ε ^ 2 / 4
  (p.ε * C / (4 * β) - Real.sqrt (higherOrderCase2Discrim p C E)) / 2

theorem higherOrderCase2RootMinus_def (p : KuramotoParams) (C E : ℝ) :
    higherOrderCase2RootMinus p C E =
      let β := p.τ * p.ε ^ 2 / 4
      (p.ε * C / (4 * β) - Real.sqrt (higherOrderCase2Discrim p C E)) / 2 :=
  rfl

private lemma hoBeta_pos (p : KuramotoParams) : 0 < p.τ * p.ε ^ 2 / 4 := by
  have hε := p.hε
  have hτ := p.hτ
  positivity

private lemma hoBeta_ne_zero (p : KuramotoParams) : p.τ * p.ε ^ 2 / 4 ≠ 0 :=
  (hoBeta_pos p).ne'

private lemma higherOrderCase2_quad_eq (p : KuramotoParams) (C E Rbar : ℝ)
    (hΔ : 0 ≤ higherOrderCase2Discrim p C E) :
    ((p.ε / 2) * Real.cos (p.ω₀ * p.τ) -
        (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ) +
        (p.τ * p.ε ^ 2 / 4) * Rbar ^ 2) -
      p.ε * C * (Rbar - E) / 4 =
      (p.τ * p.ε ^ 2 / 4) *
        (Rbar - higherOrderCase2RootPlus p C E) * (Rbar - higherOrderCase2RootMinus p C E) := by
  have hε : p.ε ≠ 0 := p.hε.ne'
  have hτ : p.τ ≠ 0 := p.hτ.ne'
  have hβ : p.τ * p.ε ^ 2 / 4 ≠ 0 := hoBeta_ne_zero p
  have hsq : Real.sqrt (higherOrderCase2Discrim p C E) ^ 2 = higherOrderCase2Discrim p C E :=
    Real.sq_sqrt hΔ
  rw [higherOrderCase2RootPlus_def, higherOrderCase2RootMinus_def]
  dsimp only
  calc ((p.ε / 2) * Real.cos (p.ω₀ * p.τ) -
          (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ) +
          (p.τ * p.ε ^ 2 / 4) * Rbar ^ 2) -
        p.ε * C * (Rbar - E) / 4
    _ = (p.τ * p.ε ^ 2 / 4) *
          ((Rbar - p.ε * C / (4 * (p.τ * p.ε ^ 2 / 4)) / 2) ^ 2 -
            higherOrderCase2Discrim p C E / 4) := by
          rw [higherOrderCase2Discrim_def]
          dsimp only
          field_simp [hβ, hε, hτ]
          ring
    _ = (p.τ * p.ε ^ 2 / 4) *
          ((Rbar - p.ε * C / (4 * (p.τ * p.ε ^ 2 / 4)) / 2) ^ 2 -
            (Real.sqrt (higherOrderCase2Discrim p C E) / 2) ^ 2) := by
          rw [div_pow, hsq]
          norm_num
    _ = (p.τ * p.ε ^ 2 / 4) *
          (Rbar - (p.ε * C / (4 * (p.τ * p.ε ^ 2 / 4)) +
            Real.sqrt (higherOrderCase2Discrim p C E)) / 2) *
          (Rbar - (p.ε * C / (4 * (p.τ * p.ε ^ 2 / 4)) -
            Real.sqrt (higherOrderCase2Discrim p C E)) / 2) := by
          ring

/-- Complete factorization of `higherOrderCase2RHS` over the real line whenever the quadratic
discriminant is nonnegative. -/
theorem higherOrderCase2RHS_eq_mul_roots (p : KuramotoParams) (C E Rbar : ℝ)
    (hΔ : 0 ≤ higherOrderCase2Discrim p C E) :
    higherOrderCase2RHS p C E Rbar =
      (p.τ * p.ε ^ 2 / 4) * Rbar * (1 - Rbar ^ 2) *
        (Rbar - higherOrderCase2RootPlus p C E) * (Rbar - higherOrderCase2RootMinus p C E) := by
  rw [higherOrderCase2RHS_def, higherOrderCase2_quad_eq p C E Rbar hΔ]
  ring

/-- Fixed points of `higherOrderCase2RHS` when the discriminant is nonnegative. -/
theorem higherOrderCase2RHS_eq_zero_iff (p : KuramotoParams) (C E Rbar : ℝ)
    (hΔ : 0 ≤ higherOrderCase2Discrim p C E) :
    higherOrderCase2RHS p C E Rbar = 0 ↔
      Rbar = 0 ∨ Rbar = 1 ∨ Rbar = -1 ∨
        Rbar = higherOrderCase2RootPlus p C E ∨ Rbar = higherOrderCase2RootMinus p C E := by
  rw [higherOrderCase2RHS_eq_mul_roots p C E Rbar hΔ]
  have hβ : p.τ * p.ε ^ 2 / 4 ≠ 0 := hoBeta_ne_zero p
  have h1 : (1 : ℝ) - Rbar ^ 2 = (1 - Rbar) * (1 + Rbar) := by ring
  rw [h1]
  simp only [mul_eq_zero, hβ, false_or, sub_eq_zero]
  constructor
  · rintro (((h0 | (h1' | hm1)) | hp) | hm)
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1'.symm)
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hm)))
  · rintro (h0 | h1' | hm1 | hp | hm)
    · exact Or.inl (Or.inl (Or.inl h0))
    · exact Or.inl (Or.inl (Or.inr (Or.inl h1'.symm)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (by linarith))))
    · exact Or.inl (Or.inr hp)
    · exact Or.inr hm

/-- Exact derivative of `higherOrderCase2RHS p C E` at any point `Rbar : ℝ`. -/
theorem hasDerivAt_higherOrderCase2RHS (p : KuramotoParams) (C E Rbar : ℝ) :
    HasDerivAt (higherOrderCase2RHS p C E)
      ((1 - 3 * Rbar ^ 2) *
          (((p.ε / 2) * Real.cos (p.ω₀ * p.τ) -
              (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ) +
              (p.τ * p.ε ^ 2 / 4) * Rbar ^ 2) -
            p.ε * C * (Rbar - E) / 4) +
        Rbar * (1 - Rbar ^ 2) * (2 * (p.τ * p.ε ^ 2 / 4) * Rbar - p.ε * C / 4)) Rbar := by
  have hpow2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * Rbar) Rbar := by
    simpa using hasDerivAt_pow 2 Rbar
  have hpow3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * Rbar ^ 2) Rbar := by
    simpa using hasDerivAt_pow 3 Rbar
  have hf1 : HasDerivAt (fun x : ℝ ↦ x * (1 - x ^ 2)) (1 - 3 * Rbar ^ 2) Rbar := by
    convert (hasDerivAt_id Rbar).sub hpow3 using 1
    ext x
    dsimp [id]
    ring
  have hg : HasDerivAt
      (fun x : ℝ ↦ ((p.ε / 2) * Real.cos (p.ω₀ * p.τ) -
          (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ) +
          (p.τ * p.ε ^ 2 / 4) * x ^ 2) -
        p.ε * C * (x - E) / 4)
      (2 * (p.τ * p.ε ^ 2 / 4) * Rbar - p.ε * C / 4) Rbar := by
    have hq := (hpow2.const_mul (p.τ * p.ε ^ 2 / 4)).const_add
      ((p.ε / 2) * Real.cos (p.ω₀ * p.τ) - (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ))
    have hl := ((hasDerivAt_id Rbar).sub_const E).const_mul (p.ε * C / 4)
    convert hq.sub hl using 1
    · ext x
      dsimp [id]
      ring
    · ring
  convert hf1.mul hg using 1
  ext x
  dsimp [higherOrderCase2RHS]

/-- Stability derivative of `higherOrderCase2RHS` at the incoherent fixed point `\bar R^* = 0`. -/
theorem deriv_higherOrderCase2RHS_zero (p : KuramotoParams) (C E : ℝ) :
    deriv (higherOrderCase2RHS p C E) 0 =
      ((p.ε / 2) * Real.cos (p.ω₀ * p.τ) -
        (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ)) + p.ε * C / 4 * E := by
  rw [(hasDerivAt_higherOrderCase2RHS p C E 0).deriv]
  ring

/-- Stability derivative of `higherOrderCase2RHS` at the synchronized fixed point `\bar R^* = 1`. -/
theorem deriv_higherOrderCase2RHS_one (p : KuramotoParams) (C E : ℝ) :
    deriv (higherOrderCase2RHS p C E) 1 =
      -2 * (((p.ε / 2) * Real.cos (p.ω₀ * p.τ) -
          (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ)) +
        (p.τ * p.ε ^ 2 / 4) - p.ε * C / 4 * (1 - E)) := by
  rw [(hasDerivAt_higherOrderCase2RHS p C E 1).deriv]
  ring

private lemma higherOrderCase2_quad_rootPlus (p : KuramotoParams) (C E : ℝ)
    (hΔ : 0 ≤ higherOrderCase2Discrim p C E) :
    ((p.ε / 2) * Real.cos (p.ω₀ * p.τ) -
        (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ) +
        (p.τ * p.ε ^ 2 / 4) * higherOrderCase2RootPlus p C E ^ 2) -
      p.ε * C * (higherOrderCase2RootPlus p C E - E) / 4 = 0 := by
  rw [higherOrderCase2_quad_eq p C E _ hΔ]
  ring

private lemma higherOrderCase2_quad_rootMinus (p : KuramotoParams) (C E : ℝ)
    (hΔ : 0 ≤ higherOrderCase2Discrim p C E) :
    ((p.ε / 2) * Real.cos (p.ω₀ * p.τ) -
        (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ) +
        (p.τ * p.ε ^ 2 / 4) * higherOrderCase2RootMinus p C E ^ 2) -
      p.ε * C * (higherOrderCase2RootMinus p C E - E) / 4 = 0 := by
  rw [higherOrderCase2_quad_eq p C E _ hΔ]
  ring

/-- Stability derivative of `higherOrderCase2RHS` at the upper interior root `\bar R^*_{h,+}`. -/
theorem deriv_higherOrderCase2RHS_rootPlus (p : KuramotoParams) (C E : ℝ)
    (hΔ : 0 ≤ higherOrderCase2Discrim p C E) :
    deriv (higherOrderCase2RHS p C E) (higherOrderCase2RootPlus p C E) =
      (p.τ * p.ε ^ 2 / 4) * higherOrderCase2RootPlus p C E *
        (1 - higherOrderCase2RootPlus p C E ^ 2) * Real.sqrt (higherOrderCase2Discrim p C E) := by
  have hε : p.ε ≠ 0 := p.hε.ne'
  have hτ : p.τ ≠ 0 := p.hτ.ne'
  have hβ : p.τ * p.ε ^ 2 / 4 ≠ 0 := hoBeta_ne_zero p
  rw [(hasDerivAt_higherOrderCase2RHS p C E (higherOrderCase2RootPlus p C E)).deriv,
    higherOrderCase2_quad_rootPlus p C E hΔ, mul_zero, zero_add]
  rw [higherOrderCase2RootPlus_def]
  dsimp only
  field_simp [hβ, hε, hτ]
  ring

/-- Stability derivative of `higherOrderCase2RHS` at the lower interior root `\bar R^*_{h,-}`. -/
theorem deriv_higherOrderCase2RHS_rootMinus (p : KuramotoParams) (C E : ℝ)
    (hΔ : 0 ≤ higherOrderCase2Discrim p C E) :
    deriv (higherOrderCase2RHS p C E) (higherOrderCase2RootMinus p C E) =
      -(p.τ * p.ε ^ 2 / 4) * higherOrderCase2RootMinus p C E *
        (1 - higherOrderCase2RootMinus p C E ^ 2) * Real.sqrt (higherOrderCase2Discrim p C E) := by
  have hε : p.ε ≠ 0 := p.hε.ne'
  have hτ : p.τ ≠ 0 := p.hτ.ne'
  have hβ : p.τ * p.ε ^ 2 / 4 ≠ 0 := hoBeta_ne_zero p
  rw [(hasDerivAt_higherOrderCase2RHS p C E (higherOrderCase2RootMinus p C E)).deriv,
    higherOrderCase2_quad_rootMinus p C E hΔ, mul_zero, zero_add]
  rw [higherOrderCase2RootMinus_def]
  dsimp only
  field_simp [hβ, hε, hτ]
  ring

/-- Whenever `0 < \bar R^*_{h,-} < 1` and the discriminant is positive, `\bar R^*_{h,-}` is
linearly stable. -/
theorem deriv_higherOrderCase2RHS_rootMinus_neg (p : KuramotoParams) (C E : ℝ)
    (hΔ : 0 < higherOrderCase2Discrim p C E)
    (h0 : 0 < higherOrderCase2RootMinus p C E) (h1 : higherOrderCase2RootMinus p C E < 1) :
    deriv (higherOrderCase2RHS p C E) (higherOrderCase2RootMinus p C E) < 0 := by
  rw [deriv_higherOrderCase2RHS_rootMinus p C E hΔ.le]
  have hβ : 0 < p.τ * p.ε ^ 2 / 4 := hoBeta_pos p
  have hsq : 0 < 1 - higherOrderCase2RootMinus p C E ^ 2 := by nlinarith
  have hrt : 0 < Real.sqrt (higherOrderCase2Discrim p C E) := Real.sqrt_pos.mpr hΔ
  nlinarith [mul_pos (mul_pos (mul_pos hβ h0) hsq) hrt]

/-- Whenever `0 < \bar R^*_{h,+} < 1` and the discriminant is positive, `\bar R^*_{h,+}` is
linearly unstable. -/
theorem deriv_higherOrderCase2RHS_rootPlus_pos (p : KuramotoParams) (C E : ℝ)
    (hΔ : 0 < higherOrderCase2Discrim p C E)
    (h0 : 0 < higherOrderCase2RootPlus p C E) (h1 : higherOrderCase2RootPlus p C E < 1) :
    0 < deriv (higherOrderCase2RHS p C E) (higherOrderCase2RootPlus p C E) := by
  rw [deriv_higherOrderCase2RHS_rootPlus p C E hΔ.le]
  have hβ : 0 < p.τ * p.ε ^ 2 / 4 := hoBeta_pos p
  have hsq : 0 < 1 - higherOrderCase2RootPlus p C E ^ 2 := by nlinarith
  have hrt : 0 < Real.sqrt (higherOrderCase2Discrim p C E) := Real.sqrt_pos.mpr hΔ
  exact mul_pos (mul_pos (mul_pos hβ h0) hsq) hrt

/-- Any desired intermediate synchronization level `Rref ∈ (0, 1)` can be stabilized in the
higher-order reduced model by choosing the nonlinear control parameters `(C, E)`. -/
theorem exists_higherOrderCase2_stabilizing_Rref (p : KuramotoParams)
    {Rref : ℝ} (hR : Rref ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C E : ℝ,
      0 < higherOrderCase2Discrim p C E ∧
      higherOrderCase2RootMinus p C E = Rref ∧
      higherOrderCase2RHS p C E Rref = 0 ∧
      deriv (higherOrderCase2RHS p C E) Rref < 0 := by
  have hε : p.ε ≠ 0 := p.hε.ne'
  have hτ : p.τ ≠ 0 := p.hτ.ne'
  have hβ : p.τ * p.ε ^ 2 / 4 ≠ 0 := hoBeta_ne_zero p
  have hR2 : 2 * Rref + 1 ≠ 0 := by linarith [hR.1]
  let α := (p.ε / 2) * Real.cos (p.ω₀ * p.τ) - (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ)
  let β := p.τ * p.ε ^ 2 / 4
  let C₀ := 4 * β * (2 * Rref + 1) / p.ε
  let E₀ := (Rref * (Rref + 1) - α / β) / (2 * Rref + 1)
  have hΔ_eq : higherOrderCase2Discrim p C₀ E₀ = 1 := by
    rw [higherOrderCase2Discrim_def]
    dsimp only [C₀, E₀, α, β]
    field_simp [hε, hτ, hβ, hR2]
    ring
  have hΔ : 0 < higherOrderCase2Discrim p C₀ E₀ := by
    rw [hΔ_eq]
    norm_num
  have hroot : higherOrderCase2RootMinus p C₀ E₀ = Rref := by
    rw [higherOrderCase2RootMinus_def, hΔ_eq, Real.sqrt_one]
    dsimp only [C₀, β]
    field_simp [hε, hτ, hβ]
    ring
  have hzero : higherOrderCase2RHS p C₀ E₀ Rref = 0 := by
    rw [← hroot, higherOrderCase2RHS_eq_zero_iff p C₀ E₀ _ hΔ.le]
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hderiv : deriv (higherOrderCase2RHS p C₀ E₀) Rref < 0 := by
    have h0' : 0 < higherOrderCase2RootMinus p C₀ E₀ := hroot.symm ▸ hR.1
    have h1' : higherOrderCase2RootMinus p C₀ E₀ < 1 := hroot.symm ▸ hR.2
    have hneg := deriv_higherOrderCase2RHS_rootMinus_neg p C₀ E₀ hΔ h0' h1'
    rwa [hroot] at hneg
  exact ⟨C₀, E₀, hΔ, hroot, hzero, hderiv⟩

/-- Existence of a parameter region in which `\bar R^* = 0` and `\bar R^* = 1` are simultaneously
linearly stable in the higher-order Case II model. -/
theorem exists_bistable_zero_one_higherOrderCase2 (p : KuramotoParams) :
    ∃ C E : ℝ,
      deriv (higherOrderCase2RHS p C E) 0 < 0 ∧
      deriv (higherOrderCase2RHS p C E) 1 < 0 := by
  have hε : p.ε ≠ 0 := p.hε.ne'
  have hτ : p.τ ≠ 0 := p.hτ.ne'
  have hβ_pos : 0 < p.τ * p.ε ^ 2 / 4 := hoBeta_pos p
  have hβ : p.τ * p.ε ^ 2 / 4 ≠ 0 := hβ_pos.ne'
  let α := (p.ε / 2) * Real.cos (p.ω₀ * p.τ) - (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ)
  let β := p.τ * p.ε ^ 2 / 4
  refine ⟨-4 * β / p.ε, α / β + 1, ?_, ?_⟩
  · rw [deriv_higherOrderCase2RHS_zero]
    have h0 : α + p.ε * (-4 * β / p.ε) / 4 * (α / β + 1) = -β := by
      dsimp only [α, β]
      field_simp [hε, hτ, hβ]
      ring
    dsimp only [α, β] at h0 ⊢
    linarith
  · rw [deriv_higherOrderCase2RHS_one]
    have h1 : -2 * (α + β - p.ε * (-4 * β / p.ε) / 4 * (1 - (α / β + 1))) = -2 * β := by
      dsimp only [α, β]
      field_simp [hε, hτ, hβ]
      ring
    dsimp only [α, β] at h1 ⊢
    linarith

/-- Existence of a parameter region in which `\bar R^* = 1` and the intermediate root
`\bar R^*_{h,-} ∈ (0, 1)` are simultaneously linearly stable in the higher-order Case II model. -/
theorem exists_bistable_one_intermediate_higherOrderCase2 (p : KuramotoParams) :
    ∃ C E : ℝ,
      0 < higherOrderCase2Discrim p C E ∧
      0 < higherOrderCase2RootMinus p C E ∧
      higherOrderCase2RootMinus p C E < 1 ∧
      deriv (higherOrderCase2RHS p C E) (higherOrderCase2RootMinus p C E) < 0 ∧
      deriv (higherOrderCase2RHS p C E) 1 < 0 := by
  have hε : p.ε ≠ 0 := p.hε.ne'
  have hτ : p.τ ≠ 0 := p.hτ.ne'
  have hβ_pos : 0 < p.τ * p.ε ^ 2 / 4 := hoBeta_pos p
  have hβ : p.τ * p.ε ^ 2 / 4 ≠ 0 := hβ_pos.ne'
  let α := (p.ε / 2) * Real.cos (p.ω₀ * p.τ) - (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ)
  let β := p.τ * p.ε ^ 2 / 4
  refine ⟨4 * β / p.ε, 3 / 16 - α / β, ?_⟩
  have hΔ_eq : higherOrderCase2Discrim p (4 * β / p.ε) (3 / 16 - α / β) = 1 / 4 := by
    rw [higherOrderCase2Discrim_def]
    dsimp only [α, β]
    field_simp [hε, hτ, hβ]
    ring
  have hΔ : 0 < higherOrderCase2Discrim p (4 * β / p.ε) (3 / 16 - α / β) := by
    rw [hΔ_eq]
    norm_num
  have hroot : higherOrderCase2RootMinus p (4 * β / p.ε) (3 / 16 - α / β) = 1 / 4 := by
    rw [higherOrderCase2RootMinus_def, hΔ_eq]
    have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    dsimp only [β]
    field_simp [hε, hτ, hβ]
    ring
  have h0 : 0 < higherOrderCase2RootMinus p (4 * β / p.ε) (3 / 16 - α / β) := by
    rw [hroot]
    norm_num
  have h1_lt : higherOrderCase2RootMinus p (4 * β / p.ε) (3 / 16 - α / β) < 1 := by
    rw [hroot]
    norm_num
  refine ⟨hΔ, h0, h1_lt, deriv_higherOrderCase2RHS_rootMinus_neg p _ _ hΔ h0 h1_lt, ?_⟩
  rw [deriv_higherOrderCase2RHS_one]
  have hd1 : -2 * (α + β - p.ε * (4 * β / p.ε) / 4 * (1 - (3 / 16 - α / β))) =
      -(3 / 8) * β := by
    dsimp only [α, β]
    field_simp [hε, hτ, hβ]
    ring
  dsimp only [α, β] at hd1 ⊢
  linarith

/-- In the higher-order Case II model, the incoherent fixed point `\bar R^* = 0` and an
intermediate fixed point `\bar R^*_{h,-} ∈ (0, 1)` can never be simultaneously linearly stable. -/
theorem not_bistable_zero_intermediate_higherOrderCase2 (p : KuramotoParams) (C E : ℝ) :
    ¬ (0 ≤ higherOrderCase2Discrim p C E ∧
      0 < higherOrderCase2RootMinus p C E ∧
      higherOrderCase2RootMinus p C E < 1 ∧
      deriv (higherOrderCase2RHS p C E) 0 < 0) := by
  rintro ⟨hΔ, h0, _, hd0⟩
  have hε : p.ε ≠ 0 := p.hε.ne'
  have hτ : p.τ ≠ 0 := p.hτ.ne'
  have hβ_pos : 0 < p.τ * p.ε ^ 2 / 4 := hoBeta_pos p
  have hβ : p.τ * p.ε ^ 2 / 4 ≠ 0 := hβ_pos.ne'
  have hsq : Real.sqrt (higherOrderCase2Discrim p C E) ^ 2 = higherOrderCase2Discrim p C E :=
    Real.sq_sqrt hΔ
  have hprod :
      higherOrderCase2RootPlus p C E * higherOrderCase2RootMinus p C E =
        (((p.ε / 2) * Real.cos (p.ω₀ * p.τ) -
            (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ)) +
          p.ε * C / 4 * E) / (p.τ * p.ε ^ 2 / 4) := by
    rw [higherOrderCase2RootPlus_def, higherOrderCase2RootMinus_def]
    dsimp only
    calc ((p.ε * C / (4 * (p.τ * p.ε ^ 2 / 4)) +
            Real.sqrt (higherOrderCase2Discrim p C E)) / 2) *
          ((p.ε * C / (4 * (p.τ * p.ε ^ 2 / 4)) -
            Real.sqrt (higherOrderCase2Discrim p C E)) / 2)
      _ = ((p.ε * C / (4 * (p.τ * p.ε ^ 2 / 4))) ^ 2 -
            Real.sqrt (higherOrderCase2Discrim p C E) ^ 2) / 4 := by ring
      _ = (((p.ε / 2) * Real.cos (p.ω₀ * p.τ) -
              (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ)) +
            p.ε * C / 4 * E) / (p.τ * p.ε ^ 2 / 4) := by
          rw [hsq, higherOrderCase2Discrim_def]
          dsimp only
          field_simp [hβ, hε, hτ]
          ring
  rw [deriv_higherOrderCase2RHS_zero] at hd0
  have hprod_neg : higherOrderCase2RootPlus p C E * higherOrderCase2RootMinus p C E < 0 := by
    rw [hprod]
    exact div_neg_of_neg_of_pos hd0 hβ_pos
  have hle : higherOrderCase2RootMinus p C E ≤ higherOrderCase2RootPlus p C E := by
    rw [higherOrderCase2RootMinus_def, higherOrderCase2RootPlus_def]
    dsimp only
    linarith [Real.sqrt_nonneg (higherOrderCase2Discrim p C E)]
  nlinarith

/-- Right-hand side `f_p^2(\bar R)` of the averaged one-dimensional order-parameter amplitude
equation in the pairwise approximation under nonlinear feedback `u = C R (R - E) cos Ψ`. -/
noncomputable def pairwiseCase2RHS (p : KuramotoParams) (C E Rbar : ℝ) : ℝ :=
  Rbar * (1 - Rbar ^ 2) * ((p.ε / 2) * Real.cos (p.ω₀ * p.τ) - p.ε * C * (Rbar - E) / 4)

theorem pairwiseCase2RHS_def (p : KuramotoParams) (C E Rbar : ℝ) :
    pairwiseCase2RHS p C E Rbar =
      Rbar * (1 - Rbar ^ 2) * ((p.ε / 2) * Real.cos (p.ω₀ * p.τ) - p.ε * C * (Rbar - E) / 4) :=
  rfl

/-- Equivalence between `pairwiseCase2RHS` and the general pairwise reduced vector field
`pairwiseReducedRHS` evaluated at the nonlinear feedback gain `D(R) = C * R * (R - E)`. -/
theorem pairwiseCase2RHS_eq_pairwiseReducedRHS (p : KuramotoParams) (C E Rbar : ℝ) :
    pairwiseCase2RHS p C E Rbar =
      pairwiseReducedRHS p (nonlinearFeedbackGain C E) Rbar := by
  rw [pairwiseCase2RHS_def, pairwiseReducedRHS_def, nonlinearFeedbackGain_def]
  ring

/-- Interior fixed point `\bar R^*_{\rm p}` of the pairwise reduced amplitude equation under
nonlinear feedback control. -/
noncomputable def pairwiseCase2Root (p : KuramotoParams) (C E : ℝ) : ℝ :=
  2 * Real.cos (p.ω₀ * p.τ) / C + E

theorem pairwiseCase2Root_def (p : KuramotoParams) (C E : ℝ) :
    pairwiseCase2Root p C E = 2 * Real.cos (p.ω₀ * p.τ) / C + E :=
  rfl

/-- Polynomial factorization of `pairwiseCase2RHS` for `C ≠ 0`. -/
theorem pairwiseCase2RHS_eq_mul_root (p : KuramotoParams) {C : ℝ} (hC : C ≠ 0) (E Rbar : ℝ) :
    pairwiseCase2RHS p C E Rbar =
      -(p.ε * C / 4) * Rbar * (1 - Rbar ^ 2) * (Rbar - pairwiseCase2Root p C E) := by
  rw [pairwiseCase2RHS_def, pairwiseCase2Root_def]
  field_simp [hC]
  ring

/-- Fixed points of `pairwiseCase2RHS` for `C ≠ 0`. -/
theorem pairwiseCase2RHS_eq_zero_iff (p : KuramotoParams) {C : ℝ} (hC : C ≠ 0) (E Rbar : ℝ) :
    pairwiseCase2RHS p C E Rbar = 0 ↔
      Rbar = 0 ∨ Rbar = 1 ∨ Rbar = -1 ∨ Rbar = pairwiseCase2Root p C E := by
  rw [pairwiseCase2RHS_eq_mul_root p hC E Rbar]
  have hε : p.ε ≠ 0 := p.hε.ne'
  have h1 : (1 : ℝ) - Rbar ^ 2 = (1 - Rbar) * (1 + Rbar) := by ring
  rw [h1]
  simp only [mul_eq_zero, neg_eq_zero, div_eq_zero_iff, hε, hC, OfNat.ofNat_ne_zero, or_self,
    false_or, sub_eq_zero]
  constructor
  · rintro ((h0 | (h1' | hm1)) | hr)
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1'.symm)
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr hr))
  · rintro (h0 | h1' | hm1 | hr)
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr (Or.inl h1'.symm))
    · exact Or.inl (Or.inr (Or.inr (by linarith)))
    · exact Or.inr hr

/-- Exact derivative of `pairwiseCase2RHS p C E` at any point `Rbar : ℝ`. -/
theorem hasDerivAt_pairwiseCase2RHS (p : KuramotoParams) (C E Rbar : ℝ) :
    HasDerivAt (pairwiseCase2RHS p C E)
      ((1 - 3 * Rbar ^ 2) * ((p.ε / 2) * Real.cos (p.ω₀ * p.τ) - p.ε * C * (Rbar - E) / 4) +
        Rbar * (1 - Rbar ^ 2) * (-(p.ε * C / 4))) Rbar := by
  have hpow3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * Rbar ^ 2) Rbar := by
    simpa using hasDerivAt_pow 3 Rbar
  have hf1 : HasDerivAt (fun x : ℝ ↦ x * (1 - x ^ 2)) (1 - 3 * Rbar ^ 2) Rbar := by
    convert (hasDerivAt_id Rbar).sub hpow3 using 1
    ext x
    dsimp [id]
    ring
  have hg : HasDerivAt
      (fun x : ℝ ↦ (p.ε / 2) * Real.cos (p.ω₀ * p.τ) - p.ε * C * (x - E) / 4)
      (-(p.ε * C / 4)) Rbar := by
    have hl := ((hasDerivAt_id Rbar).sub_const E).const_mul (p.ε * C / 4)
    convert hl.const_sub ((p.ε / 2) * Real.cos (p.ω₀ * p.τ)) using 1
    · ext x
      dsimp [id]
      ring
    · ring
  convert hf1.mul hg using 1
  ext x
  dsimp [pairwiseCase2RHS]

/-- Stability derivative of `pairwiseCase2RHS` at `\bar R^* = 0` for `C ≠ 0`. -/
theorem deriv_pairwiseCase2RHS_zero (p : KuramotoParams) {C : ℝ} (hC : C ≠ 0) (E : ℝ) :
    deriv (pairwiseCase2RHS p C E) 0 = (p.ε * C / 4) * pairwiseCase2Root p C E := by
  rw [(hasDerivAt_pairwiseCase2RHS p C E 0).deriv, pairwiseCase2Root_def]
  field_simp [hC]
  ring

/-- Stability derivative of `pairwiseCase2RHS` at `\bar R^* = 1` for `C ≠ 0`. -/
theorem deriv_pairwiseCase2RHS_one (p : KuramotoParams) {C : ℝ} (hC : C ≠ 0) (E : ℝ) :
    deriv (pairwiseCase2RHS p C E) 1 = -(p.ε * C / 2) * (pairwiseCase2Root p C E - 1) := by
  rw [(hasDerivAt_pairwiseCase2RHS p C E 1).deriv, pairwiseCase2Root_def]
  field_simp [hC]
  ring

/-- Stability derivative of `pairwiseCase2RHS` at `\bar R^*_{\rm p}` for `C ≠ 0`. -/
theorem deriv_pairwiseCase2RHS_root (p : KuramotoParams) {C : ℝ} (hC : C ≠ 0) (E : ℝ) :
    deriv (pairwiseCase2RHS p C E) (pairwiseCase2Root p C E) =
      -(p.ε * C / 4) * pairwiseCase2Root p C E * (1 - pairwiseCase2Root p C E ^ 2) := by
  rw [(hasDerivAt_pairwiseCase2RHS p C E (pairwiseCase2Root p C E)).deriv, pairwiseCase2Root_def]
  field_simp [hC]
  ring

private lemma pairwiseCase2_C_pos_of_deriv_root_neg (p : KuramotoParams) {C : ℝ} (hC : C ≠ 0)
    (E : ℝ) (h0 : 0 < pairwiseCase2Root p C E) (h1 : pairwiseCase2Root p C E < 1)
    (hdr : deriv (pairwiseCase2RHS p C E) (pairwiseCase2Root p C E) < 0) :
    0 < C := by
  rw [deriv_pairwiseCase2RHS_root p hC E] at hdr
  have hε : 0 < p.ε := p.hε
  have hsq : 0 < 1 - pairwiseCase2Root p C E ^ 2 := by nlinarith
  by_contra hle
  push Not at hle
  have hC_neg : C < 0 := lt_of_le_of_ne hle hC
  have hnonneg : 0 ≤ -(p.ε * C / 4) * pairwiseCase2Root p C E *
      (1 - pairwiseCase2Root p C E ^ 2) := by
    have : 0 < -(p.ε * C / 4) := by nlinarith
    exact mul_nonneg (mul_nonneg this.le h0.le) hsq.le
  linarith

/-- Any desired intermediate synchronization level `Rref ∈ (0, 1)` can be stabilized in the
pairwise reduced model by choosing `C > 0` and `E`. -/
theorem exists_pairwiseCase2_stabilizing_Rref (p : KuramotoParams)
    {Rref : ℝ} (hR : Rref ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C E : ℝ,
      0 < C ∧
      pairwiseCase2Root p C E = Rref ∧
      pairwiseCase2RHS p C E Rref = 0 ∧
      deriv (pairwiseCase2RHS p C E) Rref < 0 := by
  let E₀ := Rref - 2 * Real.cos (p.ω₀ * p.τ)
  have hroot : pairwiseCase2Root p 1 E₀ = Rref := by
    rw [pairwiseCase2Root_def]
    dsimp only [E₀]
    ring
  refine ⟨1, E₀, zero_lt_one, hroot, ?_, ?_⟩
  · rw [pairwiseCase2RHS_def]
    dsimp only [E₀]
    ring
  · rw [← hroot, deriv_pairwiseCase2RHS_root p one_ne_zero E₀, hroot]
    have hε : 0 < p.ε := p.hε
    have h0 : 0 < Rref := hR.1
    have hsq : 0 < 1 - Rref ^ 2 := by nlinarith [hR.1, hR.2]
    have hpos : 0 < (p.ε * 1 / 4) * Rref * (1 - Rref ^ 2) := by positivity
    linarith

/-- Unlike the higher-order approximation, the pairwise approximation cannot exhibit bistability
between `\bar R^* = 1` and the intermediate fixed point `\bar R^*_{\rm p} ∈ (0, 1)`. -/
theorem not_bistable_one_intermediate_pairwiseCase2 (p : KuramotoParams) {C : ℝ} (hC : C ≠ 0)
    (E : ℝ) :
    ¬ (0 < pairwiseCase2Root p C E ∧
      pairwiseCase2Root p C E < 1 ∧
      deriv (pairwiseCase2RHS p C E) (pairwiseCase2Root p C E) < 0 ∧
      deriv (pairwiseCase2RHS p C E) 1 < 0) := by
  rintro ⟨h0, h1, hdr, hd1⟩
  have hC_pos := pairwiseCase2_C_pos_of_deriv_root_neg p hC E h0 h1 hdr
  rw [deriv_pairwiseCase2RHS_one p hC E] at hd1
  have hε : 0 < p.ε := p.hε
  have hfac : 0 < p.ε * C / 2 := by positivity
  nlinarith

/-- The pairwise approximation cannot exhibit bistability between `\bar R^* = 0` and the
intermediate fixed point `\bar R^*_{\rm p} ∈ (0, 1)`. -/
theorem not_bistable_zero_intermediate_pairwiseCase2 (p : KuramotoParams) {C : ℝ} (hC : C ≠ 0)
    (E : ℝ) :
    ¬ (0 < pairwiseCase2Root p C E ∧
      pairwiseCase2Root p C E < 1 ∧
      deriv (pairwiseCase2RHS p C E) (pairwiseCase2Root p C E) < 0 ∧
      deriv (pairwiseCase2RHS p C E) 0 < 0) := by
  rintro ⟨h0, h1, hdr, hd0⟩
  have hC_pos := pairwiseCase2_C_pos_of_deriv_root_neg p hC E h0 h1 hdr
  rw [deriv_pairwiseCase2RHS_zero p hC E] at hd0
  have hε : 0 < p.ε := p.hε
  have hpos : 0 < (p.ε * C / 4) * pairwiseCase2Root p C E := by positivity
  linarith

/-- Global root mean squared error (Global RMSE) across `n` simulation conditions comparing
predicted reduced-order fixed points `pred` against simulated final order parameters `sim`. -/
noncomputable def globalRMSE (n : ℕ) (pred sim : Fin n → ℝ) : ℝ :=
  PaperLib.Statistics.sampleRMSE (Finset.univ : Finset (Fin n)) (fun j ↦ pred j - sim j)

theorem globalRMSE_def (n : ℕ) (pred sim : Fin n → ℝ) :
    globalRMSE n pred sim = Real.sqrt ((∑ j : Fin n, (pred j - sim j) ^ 2) / (n : ℝ)) := by
  simp only [globalRMSE, PaperLib.Statistics.sampleRMSE_def, Finset.card_univ, Fintype.card_fin]

/-- Global RMSE is always nonnegative. -/
theorem globalRMSE_nonneg (n : ℕ) (pred sim : Fin n → ℝ) :
    0 ≤ globalRMSE n pred sim :=
  PaperLib.Statistics.sampleRMSE_nonneg _ _

/-- For `n > 0` simulation conditions, Global RMSE vanishes if and only if the predicted and
simulated order parameters agree at every condition. -/
theorem globalRMSE_eq_zero_iff {n : ℕ} (hn : 0 < n) (pred sim : Fin n → ℝ) :
    globalRMSE n pred sim = 0 ↔ pred = sim := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [globalRMSE, PaperLib.Statistics.sampleRMSE_zero_iff Finset.univ_nonempty]
  simp only [Finset.mem_univ, forall_true_left, sub_eq_zero, funext_iff]

/-- Global RMSE between identical prediction and simulation vectors is zero. -/
theorem globalRMSE_self (n : ℕ) (pred : Fin n → ℝ) :
    globalRMSE n pred pred = 0 := by
  rw [globalRMSE_def]
  simp

/-- Verification of the higher-order `(1, \bar R^*_{h,-})` bistability regime in the main
benchmark parameter setting (`ε = 0.1`, `τ = 2.9`, `ω₀ = π / 2`). -/
theorem defaultBenchmarkParams_bistable_one_intermediate :
    ∃ C E : ℝ,
      0 < higherOrderCase2Discrim defaultBenchmarkParams C E ∧
      0 < higherOrderCase2RootMinus defaultBenchmarkParams C E ∧
      higherOrderCase2RootMinus defaultBenchmarkParams C E < 1 ∧
      deriv (higherOrderCase2RHS defaultBenchmarkParams C E)
        (higherOrderCase2RootMinus defaultBenchmarkParams C E) < 0 ∧
      deriv (higherOrderCase2RHS defaultBenchmarkParams C E) 1 < 0 :=
  exists_bistable_one_intermediate_higherOrderCase2 defaultBenchmarkParams

/-- Verification of arbitrary intermediate synchronization stabilization in both the main
(`τ = 2.9`) and larger-delay (`τ = 6.8`) benchmark regimes. -/
theorem benchmarkParams_stabilize_Rref {Rref : ℝ} (hR : Rref ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ C E : ℝ,
      0 < higherOrderCase2Discrim defaultBenchmarkParams C E ∧
      higherOrderCase2RootMinus defaultBenchmarkParams C E = Rref ∧
      higherOrderCase2RHS defaultBenchmarkParams C E Rref = 0 ∧
      deriv (higherOrderCase2RHS defaultBenchmarkParams C E) Rref < 0) ∧
    (∃ C E : ℝ,
      0 < higherOrderCase2Discrim largeDelayParams C E ∧
      higherOrderCase2RootMinus largeDelayParams C E = Rref ∧
      higherOrderCase2RHS largeDelayParams C E Rref = 0 ∧
      deriv (higherOrderCase2RHS largeDelayParams C E) Rref < 0) :=
  ⟨exists_higherOrderCase2_stabilizing_Rref defaultBenchmarkParams hR,
   exists_higherOrderCase2_stabilizing_Rref largeDelayParams hR⟩

end Papers.arxiv_2607_10759
