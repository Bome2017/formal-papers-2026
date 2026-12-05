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

public import Papers.arxiv_2607_10759.Averaging
public import Papers.arxiv_2607_10759.Model
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Linear Mean-Field Feedback Control: Higher-Order vs. Pairwise Analysis

This module formalizes the linear mean-field feedback control analysis (`u = C R cos Ψ`) for the
averaged one-dimensional order-parameter dynamics of the time-delayed Kuramoto model, comparing
the higher-order (three-body) reduced equation against the conventional pairwise
(Sakaguchi–Kuramoto) reduced equation.

## Main declarations

- `linearFeedbackGain`: the linear radial feedback amplitude `D(R) = C R`.
- `alphaCoeff`, `betaCoeff`, `betaCoeff_pos`: the effective linear and cubic coefficients `α` and
  `β = τ ε² / 4 > 0` in the higher-order reduced amplitude vector field.
- `higherOrderCase1RHS`, `higherOrderCase1MidRootSq`, `higherOrderCase1MidRoot`: the higher-order
  reduced vector field `f_h^1(R̄)` and its interior equilibrium `R̄* = √(-α / β + ε C / (4 β))`.
- `higherOrderCase1RHS_eq_zero_iff`, `higherOrderCase1RHS_eq_zero_iff_of_mem_Icc`: fixed-point
  classifications on `ℝ` and on `[0, 1]`.
- `hasDerivAt_higherOrderCase1RHS`, `deriv_higherOrderCase1RHS_zero`,
  `deriv_higherOrderCase1RHS_one`, `deriv_higherOrderCase1RHS_midRoot`: exact linearizations at
  `R̄* = 0`, `R̄* = 1`, and the interior equilibrium.
- `not_linearlyStable_higherOrderCase1MidRoot`, `higherOrderCase1_bistable_iff`,
  `exists_bistable_higherOrderCase1`, `higherOrderCase1RHS_neg_of_lt_midRoot`,
  `higherOrderCase1RHS_pos_of_gt_midRoot`: instability of the interior fixed point, exact
  parameter window `4 α / ε < C < 4 (α + β) / ε` for bistability between `0` and `1`, and basin
  separation on `(0, 1)`.
- `pairwiseCase1RHS`, `pairwiseCase1RHS_eq_zero_iff`, `deriv_pairwiseCase1RHS_zero`,
  `deriv_pairwiseCase1RHS_one`, `not_bistable_pairwiseCase1`: fixed-point and linear stability
  analysis for the pairwise reduced equation, proving the absence of bistability.

## Source correspondence

- `sec:feedbck` (`eq:control1`): `linearFeedbackGain`, `feedbackControl_linearFeedbackGain`.
- `subsubsec:higher-order_control1` (`eq:higher_order_control1`,
  `eq:stability_higher_order_control1`): `alphaCoeff`, `betaCoeff`, `betaCoeff_pos`,
  `higherOrderCase1RHS`, `higherOrderCase1MidRootSq`, `higherOrderCase1MidRoot`,
  `higherOrderCase1RHS_eq_zero_iff`, `higherOrderCase1RHS_eq_zero_iff_of_mem_Icc`,
  `hasDerivAt_higherOrderCase1RHS`, `deriv_higherOrderCase1RHS_zero`,
  `deriv_higherOrderCase1RHS_one`, `deriv_higherOrderCase1RHS_midRoot`,
  `not_linearlyStable_higherOrderCase1MidRoot`, `higherOrderCase1_bistable_iff`,
  `exists_bistable_higherOrderCase1`, `higherOrderCase1RHS_neg_of_lt_midRoot`,
  `higherOrderCase1RHS_pos_of_gt_midRoot`.
- `sec:feedbck` (`eq:pairwise_control1`, `eq:stability_pairwise_control1`): `pairwiseCase1RHS`,
  `pairwiseCase1RHS_eq_zero_iff`, `deriv_pairwiseCase1RHS_zero`, `deriv_pairwiseCase1RHS_one`,
  `not_bistable_pairwiseCase1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10759

open Real

/-! ### Linear feedback gain and higher-order reduced coefficients -/

/-- Linear radial feedback amplitude `D(R) = C * R` with scalar control gain `C`. -/
noncomputable def linearFeedbackGain (C R : ℝ) : ℝ :=
  C * R

theorem linearFeedbackGain_def (C R : ℝ) :
    linearFeedbackGain C R = C * R :=
  rfl

/-- Under `D(R) = C * R`, the mean-field feedback law evaluates to `u = C * R * cos Ψ`. -/
theorem feedbackControl_linearFeedbackGain (C R Ψ : ℝ) :
    feedbackControl (linearFeedbackGain C) R Ψ = C * R * Real.cos Ψ := by
  rw [feedbackControl_def, linearFeedbackGain_def]

/-- Effective linear growth coefficient `α = (ε / 2) cos(ω₀ τ) - (τ ε² / 4) cos(2 ω₀ τ)` in the
higher-order reduced amplitude equation. -/
noncomputable def alphaCoeff (p : KuramotoParams) : ℝ :=
  (p.ε / 2) * Real.cos (p.ω₀ * p.τ) - (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ)

theorem alphaCoeff_def (p : KuramotoParams) :
    alphaCoeff p =
      (p.ε / 2) * Real.cos (p.ω₀ * p.τ) - (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ) :=
  rfl

/-- Effective cubic higher-order coefficient `β = τ ε² / 4` arising from three-body phase-lag
interactions. -/
noncomputable def betaCoeff (p : KuramotoParams) : ℝ :=
  p.τ * p.ε ^ 2 / 4

theorem betaCoeff_def (p : KuramotoParams) :
    betaCoeff p = p.τ * p.ε ^ 2 / 4 :=
  rfl

/-- Positivity of `β = τ ε² / 4` for every valid parameter tuple (`ε > 0`, `τ > 0`). -/
theorem betaCoeff_pos (p : KuramotoParams) : 0 < betaCoeff p := by
  rw [betaCoeff_def]
  have hε : 0 < p.ε := p.hε
  have hτ : 0 < p.τ := p.hτ
  positivity

/-! ### Higher-order reduced equation under linear feedback -/

/-- Right-hand side `f_h^1(R̄)` of the averaged one-dimensional amplitude ODE under linear
mean-field feedback `u = C R cos Ψ` in the higher-order approximation. -/
noncomputable def higherOrderCase1RHS (p : KuramotoParams) (C Rbar : ℝ) : ℝ :=
  Rbar * (1 - Rbar ^ 2) *
    (((p.ε / 2) * Real.cos (p.ω₀ * p.τ) - (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ) +
      (p.τ * p.ε ^ 2 / 4) * Rbar ^ 2) - p.ε * C / 4)

theorem higherOrderCase1RHS_def (p : KuramotoParams) (C Rbar : ℝ) :
    higherOrderCase1RHS p C Rbar =
      Rbar * (1 - Rbar ^ 2) *
        (((p.ε / 2) * Real.cos (p.ω₀ * p.τ) -
            (p.τ * p.ε ^ 2 / 4) * Real.cos (2 * p.ω₀ * p.τ) +
          (p.τ * p.ε ^ 2 / 4) * Rbar ^ 2) - p.ε * C / 4) :=
  rfl

/-- Equivalence between `higherOrderCase1RHS` and the general higher-order reduced vector field
`higherOrderReducedRHS` evaluated at the linear feedback gain `D(R) = C * R`. -/
theorem higherOrderCase1RHS_eq_higherOrderReducedRHS (p : KuramotoParams) (C Rbar : ℝ) :
    higherOrderCase1RHS p C Rbar = higherOrderReducedRHS p (linearFeedbackGain C) Rbar := by
  rw [higherOrderCase1RHS_def, higherOrderReducedRHS_def, linearFeedbackGain_def]
  ring

/-- Compact representation of `f_h^1(R̄)` in terms of `α` and `β`. -/
theorem higherOrderCase1RHS_eq_alpha_beta (p : KuramotoParams) (C Rbar : ℝ) :
    higherOrderCase1RHS p C Rbar =
      Rbar * (1 - Rbar ^ 2) * (alphaCoeff p + betaCoeff p * Rbar ^ 2 - p.ε * C / 4) := by
  rw [higherOrderCase1RHS_def, alphaCoeff_def, betaCoeff_def]

/-- Squared interior equilibrium value `-(α / β) + ε C / (4 β)` for `f_h^1`. -/
noncomputable def higherOrderCase1MidRootSq (p : KuramotoParams) (C : ℝ) : ℝ :=
  -(alphaCoeff p / betaCoeff p) + p.ε * C / (4 * betaCoeff p)

theorem higherOrderCase1MidRootSq_def (p : KuramotoParams) (C : ℝ) :
    higherOrderCase1MidRootSq p C =
      -(alphaCoeff p / betaCoeff p) + p.ε * C / (4 * betaCoeff p) :=
  rfl

/-- Candidate interior equilibrium `R̄* = √(-(α / β) + ε C / (4 β))` of `f_h^1`. -/
noncomputable def higherOrderCase1MidRoot (p : KuramotoParams) (C : ℝ) : ℝ :=
  Real.sqrt (higherOrderCase1MidRootSq p C)

theorem higherOrderCase1MidRoot_def (p : KuramotoParams) (C : ℝ) :
    higherOrderCase1MidRoot p C = Real.sqrt (higherOrderCase1MidRootSq p C) :=
  rfl

private lemma higherOrderCase1RHS_factored (p : KuramotoParams) (C Rbar : ℝ) :
    higherOrderCase1RHS p C Rbar =
      Rbar * (1 - Rbar) * (1 + Rbar) * betaCoeff p *
        (Rbar ^ 2 - higherOrderCase1MidRootSq p C) := by
  have hβ : betaCoeff p ≠ 0 := ne_of_gt (betaCoeff_pos p)
  rw [higherOrderCase1RHS_eq_alpha_beta, higherOrderCase1MidRootSq_def]
  field_simp [hβ]
  ring

private lemma higherOrderCase1MidRootSq_pos_of_midRoot_pos {p : KuramotoParams} {C : ℝ}
    (h0 : 0 < higherOrderCase1MidRoot p C) :
    0 < higherOrderCase1MidRootSq p C :=
  Real.sqrt_pos.mp h0

/-- The incoherent state `R̄* = 0` is always a fixed point of `f_h^1`. -/
@[simp]
theorem higherOrderCase1RHS_zero (p : KuramotoParams) (C : ℝ) :
    higherOrderCase1RHS p C 0 = 0 := by
  rw [higherOrderCase1RHS_def]
  ring

/-- The fully synchronized state `R̄* = 1` is always a fixed point of `f_h^1`. -/
@[simp]
theorem higherOrderCase1RHS_one (p : KuramotoParams) (C : ℝ) :
    higherOrderCase1RHS p C 1 = 0 := by
  rw [higherOrderCase1RHS_def]
  ring

/-- Whenever `-(α / β) + ε C / (4 β) ≥ 0`, `higherOrderCase1MidRoot p C` is a fixed point of
`f_h^1`. -/
theorem higherOrderCase1RHS_midRoot (p : KuramotoParams) (C : ℝ)
    (hm : 0 ≤ higherOrderCase1MidRootSq p C) :
    higherOrderCase1RHS p C (higherOrderCase1MidRoot p C) = 0 := by
  rw [higherOrderCase1RHS_factored, higherOrderCase1MidRoot_def, Real.sq_sqrt hm]
  ring

/-- Complete classification of real zeros of `f_h^1(R̄)`. -/
theorem higherOrderCase1RHS_eq_zero_iff (p : KuramotoParams) (C Rbar : ℝ) :
    higherOrderCase1RHS p C Rbar = 0 ↔
      Rbar = 0 ∨ Rbar = 1 ∨ Rbar = -1 ∨ Rbar ^ 2 = higherOrderCase1MidRootSq p C := by
  rw [higherOrderCase1RHS_factored]
  have hβ : betaCoeff p ≠ 0 := ne_of_gt (betaCoeff_pos p)
  simp only [mul_eq_zero, hβ, or_false, sub_eq_zero]
  constructor
  · rintro (((h0 | h1) | hm1) | hsq)
    · exact Or.inl h0
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr hsq))
  · rintro (h0 | h1 | hm1 | hsq)
    · exact Or.inl (Or.inl (Or.inl h0))
    · exact Or.inl (Or.inl (Or.inr (by linarith)))
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inr hsq

/-- Classification of equilibria of `f_h^1` in the physical order-parameter interval `[0, 1]`. -/
theorem higherOrderCase1RHS_eq_zero_iff_of_mem_Icc (p : KuramotoParams) (C : ℝ)
    {Rbar : ℝ} (hR : Rbar ∈ Set.Icc (0 : ℝ) 1) :
    higherOrderCase1RHS p C Rbar = 0 ↔
      Rbar = 0 ∨ Rbar = 1 ∨ Rbar = higherOrderCase1MidRoot p C := by
  rw [higherOrderCase1RHS_eq_zero_iff]
  constructor
  · rintro (h0 | h1 | hm1 | hsq)
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · linarith [hR.1]
    · right
      right
      rw [higherOrderCase1MidRoot_def, ← hsq, Real.sqrt_sq hR.1]
  · rintro (h0 | h1 | hm)
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · by_cases hsq : 0 ≤ higherOrderCase1MidRootSq p C
      · right
        right
        right
        rw [hm, higherOrderCase1MidRoot_def, Real.sq_sqrt hsq]
      · left
        push Not at hsq
        rw [hm, higherOrderCase1MidRoot_def, Real.sqrt_eq_zero_of_nonpos (le_of_lt hsq)]

/-! ### Linear stability, bistability, and basin separation in the higher-order model -/

/-- Exact derivative of `f_h^1` at any real amplitude `R̄`. -/
theorem hasDerivAt_higherOrderCase1RHS (p : KuramotoParams) (C Rbar : ℝ) :
    HasDerivAt (higherOrderCase1RHS p C)
      ((1 - 3 * Rbar ^ 2) * (alphaCoeff p + betaCoeff p * Rbar ^ 2 - p.ε * C / 4) +
        2 * betaCoeff p * Rbar ^ 2 * (1 - Rbar ^ 2)) Rbar := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ x * (1 - x ^ 2))
      (1 * (1 - Rbar ^ 2) + Rbar * (0 - 2 * Rbar ^ 1)) Rbar :=
    (hasDerivAt_id Rbar).mul ((hasDerivAt_const Rbar (1 : ℝ)).sub (hasDerivAt_pow 2 Rbar))
  have hd2 : HasDerivAt (fun x : ℝ ↦ alphaCoeff p + betaCoeff p * x ^ 2 - p.ε * C / 4)
      (0 + betaCoeff p * (2 * Rbar ^ 1) - 0) Rbar :=
    ((hasDerivAt_const Rbar (alphaCoeff p)).add
      ((hasDerivAt_pow 2 Rbar).const_mul (betaCoeff p))).sub (hasDerivAt_const Rbar (p.ε * C / 4))
  have hmul := hd1.mul hd2
  convert hmul using 1
  · ext x
    exact higherOrderCase1RHS_eq_alpha_beta p C x
  · ring

/-- Linearization of `f_h^1` at the incoherent fixed point `R̄* = 0`. -/
theorem deriv_higherOrderCase1RHS_zero (p : KuramotoParams) (C : ℝ) :
    deriv (higherOrderCase1RHS p C) 0 = alphaCoeff p - p.ε * C / 4 := by
  rw [(hasDerivAt_higherOrderCase1RHS p C 0).deriv]
  ring

/-- Linearization of `f_h^1` at the fully synchronized fixed point `R̄* = 1`. -/
theorem deriv_higherOrderCase1RHS_one (p : KuramotoParams) (C : ℝ) :
    deriv (higherOrderCase1RHS p C) 1 = -2 * (alphaCoeff p + betaCoeff p - p.ε * C / 4) := by
  rw [(hasDerivAt_higherOrderCase1RHS p C 1).deriv]
  ring

/-- Linearization of `f_h^1` at the interior fixed point `R̄* = √(-(α / β) + ε C / (4 β))`
whenever the radicand is nonnegative. -/
theorem deriv_higherOrderCase1RHS_midRoot (p : KuramotoParams) (C : ℝ)
    (hm : 0 ≤ higherOrderCase1MidRootSq p C) :
    deriv (higherOrderCase1RHS p C) (higherOrderCase1MidRoot p C) =
      -2 * betaCoeff p * higherOrderCase1MidRootSq p C *
        (higherOrderCase1MidRootSq p C - 1) := by
  have hβ : betaCoeff p ≠ 0 := ne_of_gt (betaCoeff_pos p)
  rw [(hasDerivAt_higherOrderCase1RHS p C (higherOrderCase1MidRoot p C)).deriv,
    higherOrderCase1MidRoot_def, Real.sq_sqrt hm, higherOrderCase1MidRootSq_def]
  field_simp [hβ]
  ring

/-- Whenever the interior equilibrium `R̄*` lies strictly inside `(0, 1)`, its eigenvalue
`df_h^1/dR̄(R̄*)` is strictly positive, so `R̄*` is linearly unstable. -/
theorem not_linearlyStable_higherOrderCase1MidRoot (p : KuramotoParams) (C : ℝ)
    (h0 : 0 < higherOrderCase1MidRoot p C) (h1 : higherOrderCase1MidRoot p C < 1) :
    0 < deriv (higherOrderCase1RHS p C) (higherOrderCase1MidRoot p C) := by
  have hm_pos : 0 < higherOrderCase1MidRootSq p C :=
    higherOrderCase1MidRootSq_pos_of_midRoot_pos h0
  have hm_lt_one : higherOrderCase1MidRootSq p C < 1 := by
    have hsq : (higherOrderCase1MidRoot p C) ^ 2 < 1 := by nlinarith
    rwa [higherOrderCase1MidRoot_def, Real.sq_sqrt (le_of_lt hm_pos)] at hsq
  rw [deriv_higherOrderCase1RHS_midRoot p C (le_of_lt hm_pos)]
  have hβm : 0 < betaCoeff p * higherOrderCase1MidRootSq p C :=
    mul_pos (betaCoeff_pos p) hm_pos
  nlinarith

/-- In the higher-order reduced equation, `R̄* = 0` and `R̄* = 1` are simultaneously linearly
stable if and only if `4 α / ε < C < 4 (α + β) / ε`. -/
theorem higherOrderCase1_bistable_iff (p : KuramotoParams) (C : ℝ) :
    deriv (higherOrderCase1RHS p C) 0 < 0 ∧ deriv (higherOrderCase1RHS p C) 1 < 0 ↔
      4 * alphaCoeff p / p.ε < C ∧ C < 4 * (alphaCoeff p + betaCoeff p) / p.ε := by
  have hε : 0 < p.ε := p.hε
  rw [deriv_higherOrderCase1RHS_zero, deriv_higherOrderCase1RHS_one]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_⟩
    · rw [div_lt_iff₀ hε]
      linarith
    · rw [lt_div_iff₀ hε]
      linarith
  · rintro ⟨hlow, hhigh⟩
    rw [div_lt_iff₀ hε] at hlow
    rw [lt_div_iff₀ hε] at hhigh
    exact ⟨by linarith, by linarith⟩

/-- For every parameter tuple `p`, there exists a linear feedback gain `C` inducing bistability
between `R̄* = 0` and `R̄* = 1` in the higher-order reduced model. -/
theorem exists_bistable_higherOrderCase1 (p : KuramotoParams) :
    ∃ C : ℝ, deriv (higherOrderCase1RHS p C) 0 < 0 ∧ deriv (higherOrderCase1RHS p C) 1 < 0 := by
  refine ⟨4 * (alphaCoeff p + betaCoeff p / 2) / p.ε, ?_⟩
  rw [higherOrderCase1_bistable_iff]
  have hε : 0 < p.ε := p.hε
  have hβ : 0 < betaCoeff p := betaCoeff_pos p
  exact ⟨div_lt_div_of_pos_right (by linarith) hε, div_lt_div_of_pos_right (by linarith) hε⟩

/-- Below the interior fixed point (`0 < R̄ < R̄* < 1`), `f_h^1(R̄) < 0`, so trajectories decay
toward the incoherent equilibrium `R̄ = 0`. -/
theorem higherOrderCase1RHS_neg_of_lt_midRoot (p : KuramotoParams) (C : ℝ)
    (h0 : 0 < higherOrderCase1MidRoot p C) (h1 : higherOrderCase1MidRoot p C < 1)
    {Rbar : ℝ} (hR0 : 0 < Rbar) (hRm : Rbar < higherOrderCase1MidRoot p C) :
    higherOrderCase1RHS p C Rbar < 0 := by
  have hm_nonneg : 0 ≤ higherOrderCase1MidRootSq p C :=
    le_of_lt (higherOrderCase1MidRootSq_pos_of_midRoot_pos h0)
  have hsq_lt : Rbar ^ 2 < higherOrderCase1MidRootSq p C := by
    have hsq : Rbar ^ 2 < (higherOrderCase1MidRoot p C) ^ 2 := by nlinarith
    rwa [higherOrderCase1MidRoot_def, Real.sq_sqrt hm_nonneg] at hsq
  rw [higherOrderCase1RHS_factored]
  have hβ : 0 < betaCoeff p := betaCoeff_pos p
  have hR1 : Rbar < 1 := lt_trans hRm h1
  have hprod : 0 < Rbar * (1 - Rbar) * (1 + Rbar) * betaCoeff p := by
    have h1mR : 0 < 1 - Rbar := by linarith
    have h1pR : 0 < 1 + Rbar := by linarith
    positivity
  nlinarith

/-- Above the interior fixed point (`0 < R̄* < R̄ < 1`), `f_h^1(R̄) > 0`, so trajectories grow
toward the synchronized equilibrium `R̄ = 1`. -/
theorem higherOrderCase1RHS_pos_of_gt_midRoot (p : KuramotoParams) (C : ℝ)
    (h0 : 0 < higherOrderCase1MidRoot p C)
    {Rbar : ℝ} (hRm : higherOrderCase1MidRoot p C < Rbar) (hR1 : Rbar < 1) :
    0 < higherOrderCase1RHS p C Rbar := by
  have hm_nonneg : 0 ≤ higherOrderCase1MidRootSq p C :=
    le_of_lt (higherOrderCase1MidRootSq_pos_of_midRoot_pos h0)
  have hsq_gt : higherOrderCase1MidRootSq p C < Rbar ^ 2 := by
    have hsq : (higherOrderCase1MidRoot p C) ^ 2 < Rbar ^ 2 := by nlinarith
    rwa [higherOrderCase1MidRoot_def, Real.sq_sqrt hm_nonneg] at hsq
  rw [higherOrderCase1RHS_factored]
  have hβ : 0 < betaCoeff p := betaCoeff_pos p
  have hR0 : 0 < Rbar := lt_trans h0 hRm
  have hprod : 0 < Rbar * (1 - Rbar) * (1 + Rbar) * betaCoeff p := by
    have h1mR : 0 < 1 - Rbar := by linarith
    have h1pR : 0 < 1 + Rbar := by linarith
    positivity
  nlinarith

/-! ### Pairwise reduced equation under linear feedback -/

/-- Right-hand side `f_p^1(R̄)` of the averaged amplitude ODE under linear mean-field feedback
`u = C R cos Ψ` in the conventional pairwise (Sakaguchi–Kuramoto) approximation. -/
noncomputable def pairwiseCase1RHS (p : KuramotoParams) (C Rbar : ℝ) : ℝ :=
  Rbar * (1 - Rbar ^ 2) * ((p.ε / 2) * Real.cos (p.ω₀ * p.τ) - p.ε * C / 4)

theorem pairwiseCase1RHS_def (p : KuramotoParams) (C Rbar : ℝ) :
    pairwiseCase1RHS p C Rbar =
      Rbar * (1 - Rbar ^ 2) * ((p.ε / 2) * Real.cos (p.ω₀ * p.τ) - p.ε * C / 4) :=
  rfl

/-- Equivalence between `pairwiseCase1RHS` and the general pairwise reduced vector field
`pairwiseReducedRHS` evaluated at the linear feedback gain `D(R) = C * R`. -/
theorem pairwiseCase1RHS_eq_pairwiseReducedRHS (p : KuramotoParams) (C Rbar : ℝ) :
    pairwiseCase1RHS p C Rbar = pairwiseReducedRHS p (linearFeedbackGain C) Rbar := by
  rw [pairwiseCase1RHS_def, pairwiseReducedRHS_def, linearFeedbackGain_def]
  ring

/-- For nondegenerate gain `C ≠ 2 cos(ω₀ τ)`, the pairwise reduced vector field `f_p^1` vanishes
only at `R̄* ∈ {0, 1, -1}` (hence only `0` and `1` in `[0, 1]`), with no interior equilibrium. -/
theorem pairwiseCase1RHS_eq_zero_iff (p : KuramotoParams) {C : ℝ}
    (hC : C ≠ 2 * Real.cos (p.ω₀ * p.τ)) (Rbar : ℝ) :
    pairwiseCase1RHS p C Rbar = 0 ↔ Rbar = 0 ∨ Rbar = 1 ∨ Rbar = -1 := by
  have hfact : pairwiseCase1RHS p C Rbar =
      Rbar * (1 - Rbar) * (1 + Rbar) *
        ((p.ε / 2) * Real.cos (p.ω₀ * p.τ) - p.ε * C / 4) := by
    rw [pairwiseCase1RHS_def]
    ring
  have hcoeff : (p.ε / 2) * Real.cos (p.ω₀ * p.τ) - p.ε * C / 4 ≠ 0 := by
    intro heq
    have hε : p.ε ≠ 0 := ne_of_gt p.hε
    apply hC
    have hmul : p.ε * (2 * Real.cos (p.ω₀ * p.τ) - C) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | hdiff
    · exact absurd h0 hε
    · linarith
  rw [hfact]
  simp only [mul_eq_zero, hcoeff, or_false]
  constructor
  · rintro ((h0 | h1) | hm1)
    · exact Or.inl h0
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (h0 | h1 | hm1)
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inr (by linarith)

/-- Exact derivative of `f_p^1` at any real amplitude `R̄`. -/
theorem hasDerivAt_pairwiseCase1RHS (p : KuramotoParams) (C Rbar : ℝ) :
    HasDerivAt (pairwiseCase1RHS p C)
      ((1 - 3 * Rbar ^ 2) * ((p.ε / 2) * Real.cos (p.ω₀ * p.τ) - p.ε * C / 4)) Rbar := by
  have hd : HasDerivAt (fun x : ℝ ↦ x * (1 - x ^ 2))
      (1 * (1 - Rbar ^ 2) + Rbar * (0 - 2 * Rbar ^ 1)) Rbar :=
    (hasDerivAt_id Rbar).mul ((hasDerivAt_const Rbar (1 : ℝ)).sub (hasDerivAt_pow 2 Rbar))
  convert hd.mul_const ((p.ε / 2) * Real.cos (p.ω₀ * p.τ) - p.ε * C / 4) using 1
  · ext x
    exact pairwiseCase1RHS_def p C x
  · ring

/-- Linearization of `f_p^1` at `R̄* = 0`. -/
theorem deriv_pairwiseCase1RHS_zero (p : KuramotoParams) (C : ℝ) :
    deriv (pairwiseCase1RHS p C) 0 = (p.ε / 2) * (Real.cos (p.ω₀ * p.τ) - C / 2) := by
  rw [(hasDerivAt_pairwiseCase1RHS p C 0).deriv]
  ring

/-- Linearization of `f_p^1` at `R̄* = 1`. -/
theorem deriv_pairwiseCase1RHS_one (p : KuramotoParams) (C : ℝ) :
    deriv (pairwiseCase1RHS p C) 1 = -p.ε * (Real.cos (p.ω₀ * p.τ) - C / 2) := by
  rw [(hasDerivAt_pairwiseCase1RHS p C 1).deriv]
  ring

/-- In the pairwise reduced equation, `R̄* = 0` and `R̄* = 1` cannot be simultaneously linearly
stable for any control gain `C`. -/
theorem not_bistable_pairwiseCase1 (p : KuramotoParams) (C : ℝ) :
    ¬ (deriv (pairwiseCase1RHS p C) 0 < 0 ∧ deriv (pairwiseCase1RHS p C) 1 < 0) := by
  rw [deriv_pairwiseCase1RHS_zero, deriv_pairwiseCase1RHS_one]
  rintro ⟨h0, h1⟩
  linarith

end Papers.arxiv_2607_10759
