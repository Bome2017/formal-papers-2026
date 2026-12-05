module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Wembe, Usman Ali, Torsten Meier, Sina
   Ober-Blöbaum, "Cayley Commutator-free Methods for Krotov-Type Algorithms in Quantum Optimal
   Control", arXiv:2603.11697, https://arxiv.org/abs/2603.11697. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.TimeIntegration.VolumePreserving
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_11697.CayleyLieGroup

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Commutator-Free Cayley Methods for Linear Evolution Equations

This module formalizes the commutator-free Cayley (CFC) time-integration schemes, Gauss–Legendre
quadrature and Legendre-moment operators, and 4th-order algebraic Cayley–Magnus matching from
Boris Wembe, Usman Ali, Torsten Meier, and Sina Ober-Blöbaum, *Cayley Commutator-free Methods for
Krotov-Type Algorithms in Quantum Optimal Control* (`arXiv:2603.11697`):

- Two-point Gauss–Legendre quadrature nodes `glNode1, glNode2` on `[0, 1]` (`eq. (11)`, `eq. (24)`),
  their bridge to `gaussLegendreTwoTableau` and `Quadrature.gaussLegendreUnitNodes 1`, polynomial
  exactness up to degree `3`, and the Gauss–Legendre Legendre-moment operators `glMoment1`,
  `glMoment2` (`\label{lemma:2}`, `eq:Gauss-Legendre`, eq. (20)).
- The symmetric 3-stage 4th-order CFC coefficients `cfcCoeff11`, `cfcCoeff12`, `cfcCoeff21`,
  `cfcCoeff22`, `cfcCoeff31`, `cfcCoeff32` (`eq. (11)`, `eq. (24)`) and their exact algebraic
  order conditions.
- General $s$-stage and 3-stage CFC propagators (`eqs. (8)–(10)`, `eqs. (21)–(23)`), unitarity,
  quadratic Lie group invariance, time-reversal symmetry, and the exact 4th-order algebraic
  Cayley–Magnus matching theorems (`cfcPropagator3Pos_taylor3_match`,
  `cfcPropagator3Neg_taylor3_match`).

The recursive Cayley–Magnus expansion (`\label{sec:Cayley-Magnus}`, `eq. (18)`,
`eq:Cayley-truncate-expension`) and the polynomial proof of Lemma 2 (`\label{lemma:2}`,
eqs. (19)–(20)) are formalized in `Papers.arxiv_2603_11697.CayleyMagnusExpansion`.

## Source correspondence

- `\label{sec:CFC-linear}`, eqs. (8)–(11): `glNode1`, `glNode2`, `cfcCoeff11`, `cfcCoeff12`,
  `cfcCoeff21`, `cfcCoeff22`, `cfcCoeff31`, `cfcCoeff32`, `cfcPropagatorGeneralNeg`,
  `cfcPropagatorGeneralPos`, `cfcPropagator3Neg`, `cfcPropagator3NodeNeg`,
  `cfcPropagator3Neg_time_reversal`, `cfcPropagator3Neg_backward_step`.
- `\label{lemma:2}`, `eq:Gauss-Legendre`, eq. (20): `glMoment1`, `glMoment2`,
  `glMoment1_quad_poly`, `glMoment2_quad_poly`.
- `\label{sec:CFC-method}`, eqs. (21)–(24): `cfcStage1`, `cfcStage2`, `cfcStage3`,
  `cfcPropagator3Pos`, `cfcPropagator3Pos_taylor3_match`, `cfcPropagator3Neg_taylor3_match`.
-/

@[expose] public section

open Complex Matrix Filter
open scoped Matrix.Norms.Elementwise Polynomial

namespace Papers.arxiv_2603_11697

section GaussLegendreQuadrature

/-- First two-point Gauss–Legendre node `c₁ = 1 / 2 - √3 / 6` on `[0, 1]`
(`eq. (11)`, `eq. (24)`). -/
noncomputable def glNode1 : ℝ := 1 / 2 - Real.sqrt 3 / 6

/-- Second two-point Gauss–Legendre node `c₂ = 1 / 2 + √3 / 6` on `[0, 1]`
(`eq. (11)`, `eq. (24)`). -/
noncomputable def glNode2 : ℝ := 1 / 2 + Real.sqrt 3 / 6

lemma glNode1_def : glNode1 = 1 / 2 - Real.sqrt 3 / 6 := rfl
lemma glNode2_def : glNode2 = 1 / 2 + Real.sqrt 3 / 6 := rfl

/-- `glNode1` coincides with node `0` of `gaussLegendreTwoTableau`. -/
theorem glNode1_eq_gaussLegendreTwoTableau_nodes_zero :
    glNode1 = gaussLegendreTwoTableau.nodes 0 := rfl

/-- `glNode2` coincides with node `1` of `gaussLegendreTwoTableau`. -/
theorem glNode2_eq_gaussLegendreTwoTableau_nodes_one :
    glNode2 = gaussLegendreTwoTableau.nodes 1 := rfl

/-- `glNode1` coincides with node `0` of `Quadrature.gaussLegendreUnitNodes 1`. -/
theorem glNode1_eq_gaussLegendreUnitNodes_one_zero :
    glNode1 = Quadrature.gaussLegendreUnitNodes 1 0 := by
  rw [Quadrature.gaussLegendreUnitNodes_one_zero, glNode1_def]
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  field_simp [hpos.ne']; linarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- `glNode2` coincides with node `1` of `Quadrature.gaussLegendreUnitNodes 1`. -/
theorem glNode2_eq_gaussLegendreUnitNodes_one_one :
    glNode2 = Quadrature.gaussLegendreUnitNodes 1 1 := by
  rw [Quadrature.gaussLegendreUnitNodes_one_one, glNode2_def]
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  field_simp [hpos.ne']; linarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- Strict ordering `glNode1 < glNode2`. -/
theorem glNode1_lt_glNode2 : glNode1 < glNode2 := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [glNode1_def, glNode2_def]; linarith

/-- `glNode1` lies in `(0, 1)`. -/
theorem glNode1_mem_Ioo : glNode1 ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [glNode1_eq_gaussLegendreUnitNodes_one_zero]
  exact Quadrature.gaussLegendreUnitNodes_mem_Ioo 1 0

/-- `glNode2` lies in `(0, 1)`. -/
theorem glNode2_mem_Ioo : glNode2 ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [glNode2_eq_gaussLegendreUnitNodes_one_one]
  exact Quadrature.gaussLegendreUnitNodes_mem_Ioo 1 1

/-- `glNode1` lies in `[0, 1]`. -/
theorem glNode1_mem_Icc : glNode1 ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self glNode1_mem_Ioo

/-- `glNode2` lies in `[0, 1]`. -/
theorem glNode2_mem_Icc : glNode2 ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self glNode2_mem_Ioo

/-- Sum of the two-point Gauss–Legendre nodes: `c₁ + c₂ = 1`. -/
theorem glNode1_add_glNode2 : glNode1 + glNode2 = 1 := by rw [glNode1_def, glNode2_def]; ring

/-- Difference of the two-point Gauss–Legendre nodes: `c₂ - c₁ = √3 / 3`. -/
theorem glNode2_sub_glNode1 : glNode2 - glNode1 = Real.sqrt 3 / 3 := by
  rw [glNode1_def, glNode2_def]; ring

/-- Product of the two-point Gauss–Legendre nodes: `c₁ * c₂ = 1 / 6`. -/
theorem glNode1_mul_glNode2 : glNode1 * glNode2 = 1 / 6 := by
  rw [glNode1_def, glNode2_def]
  linear_combination -(1 / 36 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

/-- Sum of squares of the two-point Gauss–Legendre nodes: `c₁² + c₂² = 2 / 3`. -/
theorem glNode1_sq_add_glNode2_sq : glNode1 ^ 2 + glNode2 ^ 2 = 2 / 3 := by
  linear_combination (glNode1 + glNode2 + 1) * glNode1_add_glNode2 - 2 * glNode1_mul_glNode2

/-- Difference of squares of the two-point Gauss–Legendre nodes: `c₂² - c₁² = √3 / 3`. -/
theorem glNode2_sq_sub_glNode1_sq : glNode2 ^ 2 - glNode1 ^ 2 = Real.sqrt 3 / 3 := by
  linear_combination (glNode2 - glNode1) * glNode1_add_glNode2 + glNode2_sub_glNode1

/-- Sum of cubes of the two-point Gauss–Legendre nodes: `c₁³ + c₂³ = 1 / 2`. -/
theorem glNode1_cube_add_glNode2_cube : glNode1 ^ 3 + glNode2 ^ 3 = 1 / 2 := by
  linear_combination (glNode1 ^ 2 - glNode1 * glNode2 + glNode2 ^ 2) * glNode1_add_glNode2 +
    glNode1_sq_add_glNode2_sq - glNode1_mul_glNode2

/-- Difference of cubes of the two-point Gauss–Legendre nodes: `c₂³ - c₁³ = 5 √3 / 18`. -/
theorem glNode2_cube_sub_glNode1_cube : glNode2 ^ 3 - glNode1 ^ 3 = 5 * Real.sqrt 3 / 18 := by
  linear_combination (glNode2 ^ 2 + glNode1 * glNode2 + glNode1 ^ 2) * glNode2_sub_glNode1 +
    (Real.sqrt 3 / 3) * glNode1_sq_add_glNode2_sq + (Real.sqrt 3 / 3) * glNode1_mul_glNode2

/-- **Exactness of 2-point Gauss–Legendre quadrature on `[0, 1]`**: every real polynomial `P`
of degree at most `3` satisfies
`∫ x in 0..1, P.eval x = (1 / 2) * (P.eval glNode1 + P.eval glNode2)`. -/
theorem integral_poly_eq_gaussLegendreTwo {P : ℝ[X]} (hP : P.natDegree ≤ 3) :
    ∫ x in (0 : ℝ)..1, P.eval x = (1 / 2 : ℝ) * (P.eval glNode1 + P.eval glNode2) := by
  rw [← Quadrature.isExactOfDegree_gaussLegendreUnitRule 1 P hP, Quadrature.UnitRule.eval_apply,
    Fin.sum_univ_two, Quadrature.gaussLegendreUnitRule_one_weights_zero,
    Quadrature.gaussLegendreUnitRule_one_weights_one]
  change (1 / 2 : ℝ) • P.eval (Quadrature.gaussLegendreUnitNodes 1 0) +
      (1 / 2 : ℝ) • P.eval (Quadrature.gaussLegendreUnitNodes 1 1) =
    (1 / 2 : ℝ) * (P.eval glNode1 + P.eval glNode2)
  rw [← glNode1_eq_gaussLegendreUnitNodes_one_zero, ← glNode2_eq_gaussLegendreUnitNodes_one_one]
  simp only [smul_eq_mul]; ring

section LegendreMoments

variable {n : Type*}

/-- First Gauss–Legendre Legendre-moment operator (`\label{lemma:2}`, `eq:Gauss-Legendre`,
eq. (20)): `A₁ = (δt / 2) (A(t + c₁ δt) + A(t + c₂ δt))`. -/
noncomputable def glMoment1 (A : ℝ → Matrix n n ℂ) (t δt : ℝ) : Matrix n n ℂ :=
  ((δt / 2 : ℝ) : ℂ) • (A (t + glNode1 * δt) + A (t + glNode2 * δt))

/-- Second Gauss–Legendre Legendre-moment operator (`\label{lemma:2}`, `eq:Gauss-Legendre`,
eq. (20)): `A₂ = (δt √3 / 2) (A(t + c₂ δt) - A(t + c₁ δt))`. -/
noncomputable def glMoment2 (A : ℝ → Matrix n n ℂ) (t δt : ℝ) : Matrix n n ℂ :=
  ((δt * Real.sqrt 3 / 2 : ℝ) : ℂ) • (A (t + glNode2 * δt) - A (t + glNode1 * δt))

lemma glMoment1_def (A : ℝ → Matrix n n ℂ) (t δt : ℝ) :
    glMoment1 A t δt = ((δt / 2 : ℝ) : ℂ) • (A (t + glNode1 * δt) + A (t + glNode2 * δt)) := rfl
lemma glMoment2_def (A : ℝ → Matrix n n ℂ) (t δt : ℝ) :
    glMoment2 A t δt =
      ((δt * Real.sqrt 3 / 2 : ℝ) : ℂ) • (A (t + glNode2 * δt) - A (t + glNode1 * δt)) := rfl

/-- Negating the generator negates `glMoment1`. -/
lemma glMoment1_neg (A : ℝ → Matrix n n ℂ) (t δt : ℝ) :
    glMoment1 (-A) t δt = -glMoment1 A t δt := by
  simp [glMoment1_def, smul_add, add_comm]

/-- Negating the generator negates `glMoment2`. -/
lemma glMoment2_neg (A : ℝ → Matrix n n ℂ) (t δt : ℝ) :
    glMoment2 (-A) t δt = -glMoment2 A t δt := by
  simp only [glMoment2_def, Pi.neg_apply, sub_eq_add_neg, neg_neg, smul_add, smul_neg]; abel

private lemma node1_backward (t δt : ℝ) : t + δt + glNode1 * (-δt) = t + glNode2 * δt := by
  have h : 1 - glNode1 = glNode2 := by linear_combination -glNode1_add_glNode2
  calc t + δt + glNode1 * (-δt) = t + δt * (1 - glNode1) := by ring
    _ = t + glNode2 * δt := by rw [h, mul_comm]

private lemma node2_backward (t δt : ℝ) : t + δt + glNode2 * (-δt) = t + glNode1 * δt := by
  have h : 1 - glNode2 = glNode1 := by linear_combination -glNode1_add_glNode2
  calc t + δt + glNode2 * (-δt) = t + δt * (1 - glNode2) := by ring
    _ = t + glNode1 * δt := by rw [h, mul_comm]

/-- Stepping backwards from `t + δt` with step `-δt` negates `glMoment1`. -/
lemma glMoment1_backward (A : ℝ → Matrix n n ℂ) (t δt : ℝ) :
    glMoment1 A (t + δt) (-δt) = -glMoment1 A t δt := by
  simp only [glMoment1_def, node1_backward, node2_backward, neg_div, ofReal_neg, neg_smul, add_comm]

/-- Stepping backwards from `t + δt` with step `-δt` preserves `glMoment2`. -/
lemma glMoment2_backward (A : ℝ → Matrix n n ℂ) (t δt : ℝ) :
    glMoment2 A (t + δt) (-δt) = glMoment2 A t δt := by
  simp only [glMoment2_def, node1_backward, node2_backward, neg_mul, neg_div, ofReal_neg, neg_smul,
    sub_eq_add_neg, smul_add, smul_neg]; abel

/-- **Exact quadratic polynomial recovery for `glMoment1`** (`\label{lemma:2}`, eq. (20)):
for `A(s) = A₀ + (s - t) B₁ + (s - t)² B₂`,
`glMoment1 A t δt = δt A₀ + (δt² / 2) B₁ + (δt³ / 3) B₂`. -/
theorem glMoment1_quad_poly (A₀ B₁ B₂ : Matrix n n ℂ) (t δt : ℝ) :
    glMoment1 (fun s ↦ A₀ + ((s - t : ℝ) : ℂ) • B₁ + ((s - t : ℝ) ^ 2 : ℂ) • B₂) t δt =
      (δt : ℂ) • A₀ + ((δt ^ 2 / 2 : ℝ) : ℂ) • B₁ + ((δt ^ 3 / 3 : ℝ) : ℂ) • B₂ := by
  have hsum : glNode1 * δt + glNode2 * δt = δt := by linear_combination δt * glNode1_add_glNode2
  have hsq : (glNode1 * δt) ^ 2 + (glNode2 * δt) ^ 2 = (2 / 3 : ℝ) * δt ^ 2 := by
    linear_combination (δt ^ 2) * glNode1_sq_add_glNode2_sq
  have hc0 : ((δt / 2 : ℝ) : ℂ) * 2 = (δt : ℂ) := by push_cast; ring
  have hc1 : ((δt / 2 : ℝ) : ℂ) * ((glNode1 * δt + glNode2 * δt : ℝ) : ℂ) =
      ((δt ^ 2 / 2 : ℝ) : ℂ) := by rw [hsum]; push_cast; ring
  have hc2 : ((δt / 2 : ℝ) : ℂ) * (((glNode1 * δt) ^ 2 + (glNode2 * δt) ^ 2 : ℝ) : ℂ) =
      ((δt ^ 3 / 3 : ℝ) : ℂ) := by rw [hsq]; push_cast; ring
  simp only [glMoment1_def, add_sub_cancel_left]
  calc ((δt / 2 : ℝ) : ℂ) •
        ((A₀ + ((glNode1 * δt : ℝ) : ℂ) • B₁ + ((glNode1 * δt : ℝ) : ℂ) ^ 2 • B₂) +
          (A₀ + ((glNode2 * δt : ℝ) : ℂ) • B₁ + ((glNode2 * δt : ℝ) : ℂ) ^ 2 • B₂))
      = (((δt / 2 : ℝ) : ℂ) * 2) • A₀ +
          (((δt / 2 : ℝ) : ℂ) * ((glNode1 * δt + glNode2 * δt : ℝ) : ℂ)) • B₁ +
          (((δt / 2 : ℝ) : ℂ) * (((glNode1 * δt) ^ 2 + (glNode2 * δt) ^ 2 : ℝ) : ℂ)) • B₂ := by
        simp only [← ofReal_pow, ofReal_add, mul_add, mul_two, add_smul, smul_add, smul_smul]; abel
    _ = (δt : ℂ) • A₀ + ((δt ^ 2 / 2 : ℝ) : ℂ) • B₁ + ((δt ^ 3 / 3 : ℝ) : ℂ) • B₂ := by
        rw [hc0, hc1, hc2]

/-- **Exact quadratic polynomial recovery for `glMoment2`** (`\label{lemma:2}`, eq. (20)):
for `A(s) = A₀ + (s - t) B₁ + (s - t)² B₂`,
`glMoment2 A t δt = (δt² / 2) B₁ + (δt³ / 2) B₂`. -/
theorem glMoment2_quad_poly (A₀ B₁ B₂ : Matrix n n ℂ) (t δt : ℝ) :
    glMoment2 (fun s ↦ A₀ + ((s - t : ℝ) : ℂ) • B₁ + ((s - t : ℝ) ^ 2 : ℂ) • B₂) t δt =
      ((δt ^ 2 / 2 : ℝ) : ℂ) • B₁ + ((δt ^ 3 / 2 : ℝ) : ℂ) • B₂ := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdiff : glNode2 * δt - glNode1 * δt = (Real.sqrt 3 / 3) * δt := by
    linear_combination δt * glNode2_sub_glNode1
  have hsq : (glNode2 * δt) ^ 2 - (glNode1 * δt) ^ 2 = (Real.sqrt 3 / 3) * δt ^ 2 := by
    linear_combination (δt ^ 2) * glNode2_sq_sub_glNode1_sq
  have hr1 : (δt * Real.sqrt 3 / 2) * (glNode2 * δt - glNode1 * δt) = δt ^ 2 / 2 := by
    rw [hdiff]; linear_combination (δt ^ 2 / 6) * hsq3
  have hr2 : (δt * Real.sqrt 3 / 2) * ((glNode2 * δt) ^ 2 - (glNode1 * δt) ^ 2) = δt ^ 3 / 2 := by
    rw [hsq]; linear_combination (δt ^ 3 / 6) * hsq3
  have hc1 : ((δt * Real.sqrt 3 / 2 : ℝ) : ℂ) * ((glNode2 * δt - glNode1 * δt : ℝ) : ℂ) =
      ((δt ^ 2 / 2 : ℝ) : ℂ) := by rw [← ofReal_mul, hr1]
  have hc2 : ((δt * Real.sqrt 3 / 2 : ℝ) : ℂ) *
      (((glNode2 * δt) ^ 2 - (glNode1 * δt) ^ 2 : ℝ) : ℂ) = ((δt ^ 3 / 2 : ℝ) : ℂ) := by
    rw [← ofReal_mul, hr2]
  simp only [glMoment2_def, add_sub_cancel_left]
  calc ((δt * Real.sqrt 3 / 2 : ℝ) : ℂ) •
        ((A₀ + ((glNode2 * δt : ℝ) : ℂ) • B₁ + ((glNode2 * δt : ℝ) : ℂ) ^ 2 • B₂) -
          (A₀ + ((glNode1 * δt : ℝ) : ℂ) • B₁ + ((glNode1 * δt : ℝ) : ℂ) ^ 2 • B₂))
      = (((δt * Real.sqrt 3 / 2 : ℝ) : ℂ) * ((glNode2 * δt - glNode1 * δt : ℝ) : ℂ)) • B₁ +
          (((δt * Real.sqrt 3 / 2 : ℝ) : ℂ) *
            (((glNode2 * δt) ^ 2 - (glNode1 * δt) ^ 2 : ℝ) : ℂ)) • B₂ := by
        simp only [← ofReal_pow, sub_eq_add_neg, ofReal_add, ofReal_neg, mul_add, mul_neg,
          add_smul, neg_add, smul_add, smul_neg, smul_smul, neg_smul]; abel
    _ = ((δt ^ 2 / 2 : ℝ) : ℂ) • B₁ + ((δt ^ 3 / 2 : ℝ) : ℂ) • B₂ := by rw [hc1, hc2]

/-- `glMoment1` preserves skew-Hermitian matrices. -/
theorem glMoment1_isSkewHermitian {A : ℝ → Matrix n n ℂ} {t δt : ℝ}
    (h1 : IsSkewHermitian (A (t + glNode1 * δt))) (h2 : IsSkewHermitian (A (t + glNode2 * δt))) :
    IsSkewHermitian (glMoment1 A t δt) := (h1.add h2).smul_real (δt / 2)

/-- `glMoment2` preserves skew-Hermitian matrices. -/
theorem glMoment2_isSkewHermitian {A : ℝ → Matrix n n ℂ} {t δt : ℝ}
    (h1 : IsSkewHermitian (A (t + glNode1 * δt))) (h2 : IsSkewHermitian (A (t + glNode2 * δt))) :
    IsSkewHermitian (glMoment2 A t δt) := (h2.sub h1).smul_real (δt * Real.sqrt 3 / 2)

variable [Fintype n]

/-- `glMoment1` preserves the quadratic Lie algebra `𝔤(J)`. -/
theorem glMoment1_mem_quadraticLieAlgebra {J : Matrix n n ℂ} {A : ℝ → Matrix n n ℂ} {t δt : ℝ}
    (h1 : IsInQuadraticLieAlgebra J (A (t + glNode1 * δt)))
    (h2 : IsInQuadraticLieAlgebra J (A (t + glNode2 * δt))) :
    IsInQuadraticLieAlgebra J (glMoment1 A t δt) := (h1.add h2).smul_real (δt / 2)

/-- `glMoment2` preserves the quadratic Lie algebra `𝔤(J)`. -/
theorem glMoment2_mem_quadraticLieAlgebra {J : Matrix n n ℂ} {A : ℝ → Matrix n n ℂ} {t δt : ℝ}
    (h1 : IsInQuadraticLieAlgebra J (A (t + glNode1 * δt)))
    (h2 : IsInQuadraticLieAlgebra J (A (t + glNode2 * δt))) :
    IsInQuadraticLieAlgebra J (glMoment2 A t δt) := (h2.sub h1).smul_real (δt * Real.sqrt 3 / 2)

end LegendreMoments

end GaussLegendreQuadrature

section CFCCoefficients

/-- Fourth-order 3-stage CFC coefficient `α₁₁ = 2^(1/3) / 3 + 2^(2/3) / 6 + 2 / 3`
(`eq. (11)`, `eq. (24)`). -/
noncomputable def cfcCoeff11 : ℝ :=
  (2 : ℝ) ^ ((1 : ℝ) / 3) / 3 + (2 : ℝ) ^ ((2 : ℝ) / 3) / 6 + 2 / 3

/-- Fourth-order 3-stage CFC coefficient `α₁₂ = α₁₁ - α₁₁²` (`eq. (11)`, `eq. (24)`). -/
noncomputable def cfcCoeff12 : ℝ := cfcCoeff11 - cfcCoeff11 ^ 2

/-- Fourth-order 3-stage CFC coefficient `α₂₁ = 1 - 2 α₁₁` (`eq. (11)`, `eq. (24)`). -/
noncomputable def cfcCoeff21 : ℝ := 1 - 2 * cfcCoeff11

/-- Fourth-order 3-stage CFC coefficient `α₂₂ = 0` (`eq. (11)`, `eq. (24)`). -/
def cfcCoeff22 : ℝ := 0

/-- Fourth-order 3-stage CFC coefficient `α₃₁ = α₁₁` (`eq. (11)`, `eq. (24)`). -/
noncomputable def cfcCoeff31 : ℝ := cfcCoeff11

/-- Fourth-order 3-stage CFC coefficient `α₃₂ = -α₁₂` (`eq. (11)`, `eq. (24)`). -/
noncomputable def cfcCoeff32 : ℝ := -cfcCoeff12

lemma cfcCoeff11_def :
    cfcCoeff11 = (2 : ℝ) ^ ((1 : ℝ) / 3) / 3 + (2 : ℝ) ^ ((2 : ℝ) / 3) / 6 + 2 / 3 := rfl
lemma cfcCoeff12_def : cfcCoeff12 = cfcCoeff11 - cfcCoeff11 ^ 2 := rfl
lemma cfcCoeff21_def : cfcCoeff21 = 1 - 2 * cfcCoeff11 := rfl
lemma cfcCoeff22_def : cfcCoeff22 = 0 := rfl
lemma cfcCoeff31_def : cfcCoeff31 = cfcCoeff11 := rfl
lemma cfcCoeff32_def : cfcCoeff32 = -cfcCoeff12 := rfl

private lemma two_rpow_one_third_cubed : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private lemma two_rpow_two_thirds_eq_sq :
    (2 : ℝ) ^ ((2 : ℝ) / 3) = ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- Characteristic cubic equation `α₁₁³ - 2 α₁₁² + α₁₁ = 1 / 6` satisfied by `cfcCoeff11`. -/
theorem cfcCoeff11_cube_eq : cfcCoeff11 ^ 3 - 2 * cfcCoeff11 ^ 2 + cfcCoeff11 = 1 / 6 := by
  set r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hα : cfcCoeff11 = r / 3 + r ^ 2 / 6 + 2 / 3 := by
    rw [cfcCoeff11_def, two_rpow_two_thirds_eq_sq]
  rw [hα]
  linear_combination (r ^ 3 / 216 + r ^ 2 / 36 + r / 18 + 5 / 108) * two_rpow_one_third_cubed

/-- First-moment order condition `α₁₁ + α₂₁ + α₃₁ = 1`. -/
theorem cfcCoeff_order_sum1 : cfcCoeff11 + cfcCoeff21 + cfcCoeff31 = 1 := by
  rw [cfcCoeff21_def, cfcCoeff31_def]; ring

/-- Second-moment order condition `α₁₂ + α₂₂ + α₃₂ = 0`. -/
theorem cfcCoeff_order_sum2 : cfcCoeff12 + cfcCoeff22 + cfcCoeff32 = 0 := by
  rw [cfcCoeff22_def, cfcCoeff32_def]; ring

/-- Commutator order condition `α₁₂ (α₁₁ + α₂₁) = 1 / 6`. -/
theorem cfcCoeff_order_comm : cfcCoeff12 * (cfcCoeff11 + cfcCoeff21) = 1 / 6 := by
  rw [cfcCoeff12_def, cfcCoeff21_def]; linear_combination cfcCoeff11_cube_eq

/-- Cubic symmetry order condition `2 α₁₁³ + α₂₁³ = 0`. -/
theorem cfcCoeff_order_cubic : 2 * cfcCoeff11 ^ 3 + cfcCoeff21 ^ 3 = 0 := by
  rw [cfcCoeff21_def]; linear_combination -6 * cfcCoeff11_cube_eq

end CFCCoefficients

section CFCPropagators

variable {n : Type*}

/-- General `s`-stage commutator-free Cayley propagator (`eq. (8)`, `eq. (21)`) under `cayleyNeg`:
`∏_{ℓ=1}^s Cay(Ω_ℓ)`. -/
noncomputable def cfcPropagatorGeneralNeg [Fintype n] [DecidableEq n] {s : ℕ}
    (Ω : Fin s → Matrix n n ℂ) : Matrix n n ℂ :=
  ((List.finRange s).map fun ℓ ↦ cayleyNeg (Ω ℓ)).prod

/-- General `s`-stage commutator-free Cayley propagator under `cayleyPos`:
`∏_{ℓ=1}^s Cay₊(Ω_ℓ)`. -/
noncomputable def cfcPropagatorGeneralPos [Fintype n] [DecidableEq n] {s : ℕ}
    (Ω : Fin s → Matrix n n ℂ) : Matrix n n ℂ :=
  ((List.finRange s).map fun ℓ ↦ cayleyPos (Ω ℓ)).prod

lemma cfcPropagatorGeneralNeg_def [Fintype n] [DecidableEq n] {s : ℕ} (Ω : Fin s → Matrix n n ℂ) :
    cfcPropagatorGeneralNeg Ω = ((List.finRange s).map fun ℓ ↦ cayleyNeg (Ω ℓ)).prod := rfl
lemma cfcPropagatorGeneralPos_def [Fintype n] [DecidableEq n] {s : ℕ} (Ω : Fin s → Matrix n n ℂ) :
    cfcPropagatorGeneralPos Ω = ((List.finRange s).map fun ℓ ↦ cayleyPos (Ω ℓ)).prod := rfl

/-- For `s = 3`, `cfcPropagatorGeneralNeg Ω` equals the 3-factor product
`cayleyNeg (Ω 0) * cayleyNeg (Ω 1) * cayleyNeg (Ω 2)`. -/
theorem cfcPropagatorGeneralNeg_three [Fintype n] [DecidableEq n] (Ω : Fin 3 → Matrix n n ℂ) :
    cfcPropagatorGeneralNeg Ω = cayleyNeg (Ω 0) * cayleyNeg (Ω 1) * cayleyNeg (Ω 2) := by
  simp [cfcPropagatorGeneralNeg_def, List.finRange_succ, Matrix.mul_assoc]

/-- For `s = 3`, `cfcPropagatorGeneralPos Ω` equals the 3-factor product
`cayleyPos (Ω 0) * cayleyPos (Ω 1) * cayleyPos (Ω 2)`. -/
theorem cfcPropagatorGeneralPos_three [Fintype n] [DecidableEq n] (Ω : Fin 3 → Matrix n n ℂ) :
    cfcPropagatorGeneralPos Ω = cayleyPos (Ω 0) * cayleyPos (Ω 1) * cayleyPos (Ω 2) := by
  simp [cfcPropagatorGeneralPos_def, List.finRange_succ, Matrix.mul_assoc]

private lemma list_prod_mem_submonoid {M : Type*} [Monoid M] (S : Submonoid M) (L : List M)
    (hL : ∀ x ∈ L, x ∈ S) : L.prod ∈ S := by
  induction L with
  | nil => exact S.one_mem
  | cons a t ih =>
    rw [List.prod_cons]; exact S.mul_mem (hL a (by simp)) (ih fun x hx ↦ hL x (by simp [hx]))

/-- **Unitarity of general `s`-stage CFC propagators (`cayleyNeg`)**. -/
theorem cfcPropagatorGeneralNeg_mem_unitaryGroup [Fintype n] [DecidableEq n] {s : ℕ}
    {Ω : Fin s → Matrix n n ℂ} (hΩ : ∀ ℓ, IsSkewHermitian (Ω ℓ)) :
    cfcPropagatorGeneralNeg Ω ∈ Matrix.unitaryGroup n ℂ := by
  rw [cfcPropagatorGeneralNeg_def]
  refine list_prod_mem_submonoid (Matrix.unitaryGroup n ℂ) _ fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨ℓ, _, rfl⟩; exact (hΩ ℓ).cayleyNeg_mem_unitaryGroup

/-- **Unitarity of general `s`-stage CFC propagators (`cayleyPos`)**. -/
theorem cfcPropagatorGeneralPos_mem_unitaryGroup [Fintype n] [DecidableEq n] {s : ℕ}
    {Ω : Fin s → Matrix n n ℂ} (hΩ : ∀ ℓ, IsSkewHermitian (Ω ℓ)) :
    cfcPropagatorGeneralPos Ω ∈ Matrix.unitaryGroup n ℂ := by
  rw [cfcPropagatorGeneralPos_def]
  refine list_prod_mem_submonoid (Matrix.unitaryGroup n ℂ) _ fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨ℓ, _, rfl⟩; exact (hΩ ℓ).cayleyPos_mem_unitaryGroup

/-- **Quadratic Lie group invariance of general `s`-stage CFC propagators (`cayleyNeg`)**. -/
theorem cfcPropagatorGeneralNeg_mem_quadraticLieGroup [Fintype n] [DecidableEq n] {s : ℕ}
    {J : Matrix n n ℂ} {Ω : Fin s → Matrix n n ℂ} (hΩ : ∀ ℓ, IsInQuadraticLieAlgebra J (Ω ℓ))
    (hUnit : ∀ ℓ, IsUnit (1 + (1 / 2 : ℂ) • Ω ℓ).det) :
    cfcPropagatorGeneralNeg Ω ∈ quadraticLieGroup J := by
  rw [cfcPropagatorGeneralNeg_def]
  refine list_prod_mem_submonoid (quadraticLieGroup J) _ fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨ℓ, _, rfl⟩; exact cayleyNeg_mem_quadraticLieGroup (hΩ ℓ) (hUnit ℓ)

/-- **Quadratic Lie group invariance of general `s`-stage CFC propagators (`cayleyPos`)**. -/
theorem cfcPropagatorGeneralPos_mem_quadraticLieGroup [Fintype n] [DecidableEq n] {s : ℕ}
    {J : Matrix n n ℂ} {Ω : Fin s → Matrix n n ℂ} (hΩ : ∀ ℓ, IsInQuadraticLieAlgebra J (Ω ℓ))
    (hUnit : ∀ ℓ, IsUnit (1 - (1 / 2 : ℂ) • Ω ℓ).det) :
    cfcPropagatorGeneralPos Ω ∈ quadraticLieGroup J := by
  rw [cfcPropagatorGeneralPos_def]
  refine list_prod_mem_submonoid (quadraticLieGroup J) _ fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨ℓ, _, rfl⟩; exact cayleyPos_mem_quadraticLieGroup (hΩ ℓ) (hUnit ℓ)

/-- First stage generator `Ω₁ = α₁₁ A₁ + α₁₂ A₂` of the 3-stage 4th-order CFC scheme. -/
noncomputable def cfcStage1 (A₁ A₂ : Matrix n n ℂ) : Matrix n n ℂ :=
  (cfcCoeff11 : ℂ) • A₁ + (cfcCoeff12 : ℂ) • A₂

/-- Second stage generator `Ω₂ = α₂₁ A₁` (`α₂₂ = 0`) of the 3-stage 4th-order CFC scheme. -/
noncomputable def cfcStage2 (A₁ : Matrix n n ℂ) : Matrix n n ℂ := (cfcCoeff21 : ℂ) • A₁

/-- Third stage generator `Ω₃ = α₃₁ A₁ + α₃₂ A₂` of the 3-stage 4th-order CFC scheme. -/
noncomputable def cfcStage3 (A₁ A₂ : Matrix n n ℂ) : Matrix n n ℂ :=
  (cfcCoeff31 : ℂ) • A₁ + (cfcCoeff32 : ℂ) • A₂

lemma cfcStage1_def (A₁ A₂ : Matrix n n ℂ) :
    cfcStage1 A₁ A₂ = (cfcCoeff11 : ℂ) • A₁ + (cfcCoeff12 : ℂ) • A₂ := rfl
lemma cfcStage2_def (A₁ : Matrix n n ℂ) : cfcStage2 A₁ = (cfcCoeff21 : ℂ) • A₁ := rfl
lemma cfcStage3_def (A₁ A₂ : Matrix n n ℂ) :
    cfcStage3 A₁ A₂ = (cfcCoeff31 : ℂ) • A₁ + (cfcCoeff32 : ℂ) • A₂ := rfl

lemma cfcStage1_neg_first (A₁ A₂ : Matrix n n ℂ) : cfcStage1 (-A₁) A₂ = -cfcStage3 A₁ A₂ := by
  simp only [cfcStage1_def, cfcStage3_def, cfcCoeff31_def, cfcCoeff32_def, ofReal_neg,
    smul_neg, neg_smul]; abel
lemma cfcStage2_neg (A₁ : Matrix n n ℂ) : cfcStage2 (-A₁) = -cfcStage2 A₁ := by
  simp [cfcStage2_def, smul_neg]
lemma cfcStage3_neg_first (A₁ A₂ : Matrix n n ℂ) : cfcStage3 (-A₁) A₂ = -cfcStage1 A₁ A₂ := by
  simp only [cfcStage1_def, cfcStage3_def, cfcCoeff31_def, cfcCoeff32_def, ofReal_neg,
    smul_neg, neg_smul]; abel

lemma cfcStage1_isSkewHermitian {A₁ A₂ : Matrix n n ℂ}
    (h1 : IsSkewHermitian A₁) (h2 : IsSkewHermitian A₂) : IsSkewHermitian (cfcStage1 A₁ A₂) :=
  (h1.smul_real cfcCoeff11).add (h2.smul_real cfcCoeff12)
lemma cfcStage2_isSkewHermitian {A₁ : Matrix n n ℂ} (h1 : IsSkewHermitian A₁) :
    IsSkewHermitian (cfcStage2 A₁) := h1.smul_real cfcCoeff21
lemma cfcStage3_isSkewHermitian {A₁ A₂ : Matrix n n ℂ}
    (h1 : IsSkewHermitian A₁) (h2 : IsSkewHermitian A₂) : IsSkewHermitian (cfcStage3 A₁ A₂) :=
  (h1.smul_real cfcCoeff31).add (h2.smul_real cfcCoeff32)

lemma cfcStage1_mem_quadraticLieAlgebra [Fintype n] {J A₁ A₂ : Matrix n n ℂ}
    (h1 : IsInQuadraticLieAlgebra J A₁) (h2 : IsInQuadraticLieAlgebra J A₂) :
    IsInQuadraticLieAlgebra J (cfcStage1 A₁ A₂) :=
  (h1.smul_real cfcCoeff11).add (h2.smul_real cfcCoeff12)
lemma cfcStage2_mem_quadraticLieAlgebra [Fintype n] {J A₁ : Matrix n n ℂ}
    (h1 : IsInQuadraticLieAlgebra J A₁) : IsInQuadraticLieAlgebra J (cfcStage2 A₁) :=
  h1.smul_real cfcCoeff21
lemma cfcStage3_mem_quadraticLieAlgebra [Fintype n] {J A₁ A₂ : Matrix n n ℂ}
    (h1 : IsInQuadraticLieAlgebra J A₁) (h2 : IsInQuadraticLieAlgebra J A₂) :
    IsInQuadraticLieAlgebra J (cfcStage3 A₁ A₂) :=
  (h1.smul_real cfcCoeff31).add (h2.smul_real cfcCoeff32)

variable [Fintype n] [DecidableEq n]

/-- Three-stage 4th-order CFC propagator under `cayleyPos`: `Cay₊(Ω₁) Cay₊(Ω₂) Cay₊(Ω₃)`. -/
noncomputable def cfcPropagator3Pos (A₁ A₂ : Matrix n n ℂ) : Matrix n n ℂ :=
  cayleyPos (cfcStage1 A₁ A₂) * cayleyPos (cfcStage2 A₁) * cayleyPos (cfcStage3 A₁ A₂)

/-- Three-stage 4th-order CFC propagator under `cayleyNeg` (`eq. (9)`):
`Cay(Ω₁) Cay(Ω₂) Cay(Ω₃)`. -/
noncomputable def cfcPropagator3Neg (A₁ A₂ : Matrix n n ℂ) : Matrix n n ℂ :=
  cayleyNeg (cfcStage1 A₁ A₂) * cayleyNeg (cfcStage2 A₁) * cayleyNeg (cfcStage3 A₁ A₂)

lemma cfcPropagator3Pos_def (A₁ A₂ : Matrix n n ℂ) :
    cfcPropagator3Pos A₁ A₂ =
      cayleyPos (cfcStage1 A₁ A₂) * cayleyPos (cfcStage2 A₁) * cayleyPos (cfcStage3 A₁ A₂) := rfl
lemma cfcPropagator3Neg_def (A₁ A₂ : Matrix n n ℂ) :
    cfcPropagator3Neg A₁ A₂ =
      cayleyNeg (cfcStage1 A₁ A₂) * cayleyNeg (cfcStage2 A₁) * cayleyNeg (cfcStage3 A₁ A₂) := rfl

/-- Raw Gauss–Legendre node formulation of the 3-stage 4th-order CFC propagator under `cayleyNeg`
(`eq. (10)`, `eqs. (22)–(23)`). -/
noncomputable def cfcPropagator3NodeNeg (A : ℝ → Matrix n n ℂ) (t δt : ℝ) : Matrix n n ℂ :=
  cfcPropagator3Neg ((δt : ℂ) • A (t + glNode1 * δt)) ((δt : ℂ) • A (t + glNode2 * δt))

/-- Raw Gauss–Legendre node formulation of the 3-stage 4th-order CFC propagator under
`cayleyPos`. -/
noncomputable def cfcPropagator3NodePos (A : ℝ → Matrix n n ℂ) (t δt : ℝ) : Matrix n n ℂ :=
  cfcPropagator3Pos ((δt : ℂ) • A (t + glNode1 * δt)) ((δt : ℂ) • A (t + glNode2 * δt))

lemma cfcPropagator3NodeNeg_def (A : ℝ → Matrix n n ℂ) (t δt : ℝ) :
    cfcPropagator3NodeNeg A t δt =
      cfcPropagator3Neg ((δt : ℂ) • A (t + glNode1 * δt)) ((δt : ℂ) • A (t + glNode2 * δt)) := rfl
lemma cfcPropagator3NodePos_def (A : ℝ → Matrix n n ℂ) (t δt : ℝ) :
    cfcPropagator3NodePos A t δt =
      cfcPropagator3Pos ((δt : ℂ) • A (t + glNode1 * δt)) ((δt : ℂ) • A (t + glNode2 * δt)) := rfl

/-- Unitarity of `cfcPropagator3Neg` for skew-Hermitian inputs `A₁, A₂`. -/
theorem cfcPropagator3Neg_mem_unitaryGroup {A₁ A₂ : Matrix n n ℂ}
    (h1 : IsSkewHermitian A₁) (h2 : IsSkewHermitian A₂) :
    cfcPropagator3Neg A₁ A₂ ∈ Matrix.unitaryGroup n ℂ := by
  rw [cfcPropagator3Neg_def]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _
    (cfcStage1_isSkewHermitian h1 h2).cayleyNeg_mem_unitaryGroup
    (cfcStage2_isSkewHermitian h1).cayleyNeg_mem_unitaryGroup)
    (cfcStage3_isSkewHermitian h1 h2).cayleyNeg_mem_unitaryGroup

/-- Unitarity of `cfcPropagator3Pos` for skew-Hermitian inputs `A₁, A₂`. -/
theorem cfcPropagator3Pos_mem_unitaryGroup {A₁ A₂ : Matrix n n ℂ}
    (h1 : IsSkewHermitian A₁) (h2 : IsSkewHermitian A₂) :
    cfcPropagator3Pos A₁ A₂ ∈ Matrix.unitaryGroup n ℂ := by
  rw [cfcPropagator3Pos_def]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _
    (cfcStage1_isSkewHermitian h1 h2).cayleyPos_mem_unitaryGroup
    (cfcStage2_isSkewHermitian h1).cayleyPos_mem_unitaryGroup)
    (cfcStage3_isSkewHermitian h1 h2).cayleyPos_mem_unitaryGroup

/-- Unitarity of `cfcPropagator3NodeNeg` when `A` is skew-Hermitian at the two Gauss–Legendre
nodes. -/
theorem cfcPropagator3NodeNeg_mem_unitaryGroup {A : ℝ → Matrix n n ℂ} {t δt : ℝ}
    (h1 : IsSkewHermitian (A (t + glNode1 * δt))) (h2 : IsSkewHermitian (A (t + glNode2 * δt))) :
    cfcPropagator3NodeNeg A t δt ∈ Matrix.unitaryGroup n ℂ :=
  cfcPropagator3Neg_mem_unitaryGroup (h1.smul_real δt) (h2.smul_real δt)

/-- Quadratic Lie group invariance of `cfcPropagator3Neg`. -/
theorem cfcPropagator3Neg_mem_quadraticLieGroup {J A₁ A₂ : Matrix n n ℂ}
    (h1 : IsInQuadraticLieAlgebra J A₁) (h2 : IsInQuadraticLieAlgebra J A₂)
    (hu1 : IsUnit (1 + (1 / 2 : ℂ) • cfcStage1 A₁ A₂).det)
    (hu2 : IsUnit (1 + (1 / 2 : ℂ) • cfcStage2 A₁).det)
    (hu3 : IsUnit (1 + (1 / 2 : ℂ) • cfcStage3 A₁ A₂).det) :
    cfcPropagator3Neg A₁ A₂ ∈ quadraticLieGroup J := by
  rw [cfcPropagator3Neg_def]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _
    (cayleyNeg_mem_quadraticLieGroup (cfcStage1_mem_quadraticLieAlgebra h1 h2) hu1)
    (cayleyNeg_mem_quadraticLieGroup (cfcStage2_mem_quadraticLieAlgebra h1) hu2))
    (cayleyNeg_mem_quadraticLieGroup (cfcStage3_mem_quadraticLieAlgebra h1 h2) hu3)

/-- Quadratic Lie group invariance of `cfcPropagator3Pos`. -/
theorem cfcPropagator3Pos_mem_quadraticLieGroup {J A₁ A₂ : Matrix n n ℂ}
    (h1 : IsInQuadraticLieAlgebra J A₁) (h2 : IsInQuadraticLieAlgebra J A₂)
    (hu1 : IsUnit (1 - (1 / 2 : ℂ) • cfcStage1 A₁ A₂).det)
    (hu2 : IsUnit (1 - (1 / 2 : ℂ) • cfcStage2 A₁).det)
    (hu3 : IsUnit (1 - (1 / 2 : ℂ) • cfcStage3 A₁ A₂).det) :
    cfcPropagator3Pos A₁ A₂ ∈ quadraticLieGroup J := by
  rw [cfcPropagator3Pos_def]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _
    (cayleyPos_mem_quadraticLieGroup (cfcStage1_mem_quadraticLieAlgebra h1 h2) hu1)
    (cayleyPos_mem_quadraticLieGroup (cfcStage2_mem_quadraticLieAlgebra h1) hu2))
    (cayleyPos_mem_quadraticLieGroup (cfcStage3_mem_quadraticLieAlgebra h1 h2) hu3)

/-- **Time-reversal symmetry of `cfcPropagator3Neg`**:
`cfcPropagator3Neg (-A₁) A₂ * cfcPropagator3Neg A₁ A₂ = 1`. -/
theorem cfcPropagator3Neg_time_reversal {A₁ A₂ : Matrix n n ℂ}
    (hp1 : IsUnit (1 + (1 / 2 : ℂ) • cfcStage1 A₁ A₂).det)
    (hm1 : IsUnit (1 - (1 / 2 : ℂ) • cfcStage1 A₁ A₂).det)
    (hp2 : IsUnit (1 + (1 / 2 : ℂ) • cfcStage2 A₁).det)
    (hm2 : IsUnit (1 - (1 / 2 : ℂ) • cfcStage2 A₁).det)
    (hp3 : IsUnit (1 + (1 / 2 : ℂ) • cfcStage3 A₁ A₂).det)
    (hm3 : IsUnit (1 - (1 / 2 : ℂ) • cfcStage3 A₁ A₂).det) :
    cfcPropagator3Neg (-A₁) A₂ * cfcPropagator3Neg A₁ A₂ = 1 := by
  rw [cfcPropagator3Neg_def, cfcPropagator3Neg_def,
    cfcStage1_neg_first, cfcStage2_neg, cfcStage3_neg_first]
  set U₁ := cayleyNeg (cfcStage1 A₁ A₂); set U₂ := cayleyNeg (cfcStage2 A₁)
  set U₃ := cayleyNeg (cfcStage3 A₁ A₂); set V₁ := cayleyNeg (-cfcStage1 A₁ A₂)
  set V₂ := cayleyNeg (-cfcStage2 A₁); set V₃ := cayleyNeg (-cfcStage3 A₁ A₂)
  calc (V₃ * V₂ * V₁) * (U₁ * U₂ * U₃)
      = V₃ * (V₂ * ((V₁ * U₁) * U₂)) * U₃ := by simp only [Matrix.mul_assoc]
    _ = V₃ * (V₂ * U₂) * U₃ := by rw [cayleyNeg_neg_mul_cayleyNeg hp1 hm1, Matrix.one_mul]
    _ = V₃ * U₃ := by rw [cayleyNeg_neg_mul_cayleyNeg hp2 hm2, Matrix.mul_one]
    _ = 1 := cayleyNeg_neg_mul_cayleyNeg hp3 hm3

/-- **Backward-step time-reversal symmetry on Gauss–Legendre moments**: stepping forward from `t`
by `δt` and backward from `t + δt` by `-δt` yields the identity propagator. -/
theorem cfcPropagator3Neg_backward_step (A : ℝ → Matrix n n ℂ) (t δt : ℝ)
    (hp1 : IsUnit (1 + (1 / 2 : ℂ) • cfcStage1 (glMoment1 A t δt) (glMoment2 A t δt)).det)
    (hm1 : IsUnit (1 - (1 / 2 : ℂ) • cfcStage1 (glMoment1 A t δt) (glMoment2 A t δt)).det)
    (hp2 : IsUnit (1 + (1 / 2 : ℂ) • cfcStage2 (glMoment1 A t δt)).det)
    (hm2 : IsUnit (1 - (1 / 2 : ℂ) • cfcStage2 (glMoment1 A t δt)).det)
    (hp3 : IsUnit (1 + (1 / 2 : ℂ) • cfcStage3 (glMoment1 A t δt) (glMoment2 A t δt)).det)
    (hm3 : IsUnit (1 - (1 / 2 : ℂ) • cfcStage3 (glMoment1 A t δt) (glMoment2 A t δt)).det) :
    cfcPropagator3Neg (glMoment1 A (t + δt) (-δt)) (glMoment2 A (t + δt) (-δt)) *
      cfcPropagator3Neg (glMoment1 A t δt) (glMoment2 A t δt) = 1 := by
  rw [glMoment1_backward, glMoment2_backward]
  exact cfcPropagator3Neg_time_reversal hp1 hm1 hp2 hm2 hp3 hm3

end CFCPropagators

section AlgebraicOrderMatching

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Fourth-order Cayley–Magnus generator `A₁ - (1 / 6) [A₁, A₂] - (1 / 12) A₁³` (`eq. (19)`). -/
noncomputable def cayleyMagnus4GenPos (A₁ A₂ : Matrix n n ℂ) : Matrix n n ℂ :=
  A₁ - (1 / 6 : ℂ) • (A₁ * A₂ - A₂ * A₁) - (1 / 12 : ℂ) • (A₁ ^ 3)

/-- Dual 4th-order Cayley–Magnus generator `A₁ + (1 / 6) [A₁, A₂] - (1 / 12) A₁³` for
`cayleyNeg`. -/
noncomputable def cayleyMagnus4GenNeg (A₁ A₂ : Matrix n n ℂ) : Matrix n n ℂ :=
  A₁ + (1 / 6 : ℂ) • (A₁ * A₂ - A₂ * A₁) - (1 / 12 : ℂ) • (A₁ ^ 3)

lemma cayleyMagnus4GenPos_def (A₁ A₂ : Matrix n n ℂ) :
    cayleyMagnus4GenPos A₁ A₂ =
      A₁ - (1 / 6 : ℂ) • (A₁ * A₂ - A₂ * A₁) - (1 / 12 : ℂ) • (A₁ ^ 3) := rfl
lemma cayleyMagnus4GenNeg_def (A₁ A₂ : Matrix n n ℂ) :
    cayleyMagnus4GenNeg A₁ A₂ =
      A₁ + (1 / 6 : ℂ) • (A₁ * A₂ - A₂ * A₁) - (1 / 12 : ℂ) • (A₁ ^ 3) := rfl

/-- Third-order Padé/Taylor polynomial `1 + B + (1 / 2) B² + (1 / 4) B³` of `cayleyPos B`. -/
noncomputable def cayleyTaylor3Pos (B : Matrix n n ℂ) : Matrix n n ℂ :=
  1 + B + (1 / 2 : ℂ) • (B ^ 2) + (1 / 4 : ℂ) • (B ^ 3)

/-- Third-order Padé/Taylor polynomial `1 - B + (1 / 2) B² - (1 / 4) B³` of `cayleyNeg B`. -/
noncomputable def cayleyTaylor3Neg (B : Matrix n n ℂ) : Matrix n n ℂ :=
  1 - B + (1 / 2 : ℂ) • (B ^ 2) - (1 / 4 : ℂ) • (B ^ 3)

lemma cayleyTaylor3Pos_def (B : Matrix n n ℂ) :
    cayleyTaylor3Pos B = 1 + B + (1 / 2 : ℂ) • (B ^ 2) + (1 / 4 : ℂ) • (B ^ 3) := rfl
lemma cayleyTaylor3Neg_def (B : Matrix n n ℂ) :
    cayleyTaylor3Neg B = 1 - B + (1 / 2 : ℂ) • (B ^ 2) - (1 / 4 : ℂ) • (B ^ 3) := rfl

lemma cayleyTaylor3Neg_eq_cayleyTaylor3Pos_neg (B : Matrix n n ℂ) :
    cayleyTaylor3Neg B = cayleyTaylor3Pos (-B) := by
  rw [cayleyTaylor3Neg_def, cayleyTaylor3Pos_def, neg_sq, Odd.neg_pow (by decide) B, smul_neg]
  simp only [sub_eq_add_neg, add_assoc]

/-- Common homogeneous components of `δt`-weights `0, 1, 2, 3` shared by the 3-stage CFC
propagator and the 4th-order Cayley–Magnus propagator (`cayleyPos` convention). -/
noncomputable def cayleyMagnusCorePos (A₁ A₂ : Matrix n n ℂ) : Matrix n n ℂ :=
  1 + A₁ + (1 / 2 : ℂ) • (A₁ ^ 2) - (1 / 6 : ℂ) • (A₁ * A₂ - A₂ * A₁) + (1 / 6 : ℂ) • (A₁ ^ 3)

/-- Common homogeneous components of `δt`-weights `0, 1, 2, 3` shared by the 3-stage CFC
propagator and the 4th-order Cayley–Magnus propagator (`cayleyNeg` convention). -/
noncomputable def cayleyMagnusCoreNeg (A₁ A₂ : Matrix n n ℂ) : Matrix n n ℂ :=
  1 - A₁ + (1 / 2 : ℂ) • (A₁ ^ 2) - (1 / 6 : ℂ) • (A₁ * A₂ - A₂ * A₁) - (1 / 6 : ℂ) • (A₁ ^ 3)

lemma cayleyMagnusCorePos_def (A₁ A₂ : Matrix n n ℂ) :
    cayleyMagnusCorePos A₁ A₂ =
      1 + A₁ + (1 / 2 : ℂ) • (A₁ ^ 2) - (1 / 6 : ℂ) • (A₁ * A₂ - A₂ * A₁) +
        (1 / 6 : ℂ) • (A₁ ^ 3) := rfl
lemma cayleyMagnusCoreNeg_def (A₁ A₂ : Matrix n n ℂ) :
    cayleyMagnusCoreNeg A₁ A₂ =
      1 - A₁ + (1 / 2 : ℂ) • (A₁ ^ 2) - (1 / 6 : ℂ) • (A₁ * A₂ - A₂ * A₁) -
        (1 / 6 : ℂ) • (A₁ ^ 3) := rfl

/-- Non-constant part `Ω + (1 / 2) Ω² + (1 / 4) Ω³` of `cayleyTaylor3Pos Ω`. -/
noncomputable def cayleyTaylor3Q (Ω : Matrix n n ℂ) : Matrix n n ℂ :=
  Ω + (1 / 2 : ℂ) • (Ω ^ 2) + (1 / 4 : ℂ) • (Ω ^ 3)

lemma cayleyTaylor3Q_def (Ω : Matrix n n ℂ) :
    cayleyTaylor3Q Ω = Ω + (1 / 2 : ℂ) • (Ω ^ 2) + (1 / 4 : ℂ) • (Ω ^ 3) := rfl

/-- Degree `≥ 4` polynomial remainder in the 3-factor product
`cayleyTaylor3Pos Ω₁ * cayleyTaylor3Pos Ω₂ * cayleyTaylor3Pos Ω₃`. -/
noncomputable def cayleyTaylor3ProdRem (Ω₁ Ω₂ Ω₃ : Matrix n n ℂ) : Matrix n n ℂ :=
  let Q₁ := cayleyTaylor3Q Ω₁; let Q₂ := cayleyTaylor3Q Ω₂; let Q₃ := cayleyTaylor3Q Ω₃
  (Q₁ * Q₂ - Ω₁ * Ω₂ - (1 / 2 : ℂ) • (Ω₁ ^ 2 * Ω₂ + Ω₁ * Ω₂ ^ 2)) +
  (Q₁ * Q₃ - Ω₁ * Ω₃ - (1 / 2 : ℂ) • (Ω₁ ^ 2 * Ω₃ + Ω₁ * Ω₃ ^ 2)) +
  (Q₂ * Q₃ - Ω₂ * Ω₃ - (1 / 2 : ℂ) • (Ω₂ ^ 2 * Ω₃ + Ω₂ * Ω₃ ^ 2)) +
  (Q₁ * Q₂ * Q₃ - Ω₁ * Ω₂ * Ω₃)

private noncomputable abbrev sc (c : ℂ) : Matrix n n ℂ :=
  algebraMap ℂ (Matrix n n ℂ) c

private lemma cayleyTaylor3Pos_add (A₁ R : Matrix n n ℂ) :
    cayleyTaylor3Pos (A₁ + R) =
      cayleyTaylor3Pos A₁ + R + (1 / 2 : ℂ) • (A₁ * R + R * A₁ + R ^ 2) +
        (1 / 4 : ℂ) • (A₁ ^ 2 * R + A₁ * R * A₁ + R * A₁ ^ 2 +
          A₁ * R ^ 2 + R * A₁ * R + R ^ 2 * A₁ + R ^ 3) := by
  simp only [cayleyTaylor3Pos_def, Algebra.smul_def, pow_two, pow_three]; noncomm_ring

/-- Exact decomposition of `cayleyTaylor3Pos (cayleyMagnus4GenPos A₁ A₂)` into
`cayleyMagnusCorePos A₁ A₂` plus pure `δt`-weight `≥ 4` remainder terms. -/
theorem cayleyTaylor3Pos_cayleyMagnus4Gen_eq_core_add_rem (A₁ A₂ : Matrix n n ℂ) :
    let R := -(1 / 6 : ℂ) • (A₁ * A₂ - A₂ * A₁) - (1 / 12 : ℂ) • (A₁ ^ 3)
    cayleyTaylor3Pos (cayleyMagnus4GenPos A₁ A₂) =
      cayleyMagnusCorePos A₁ A₂ + (1 / 2 : ℂ) • (A₁ * R + R * A₁ + R ^ 2) +
        (1 / 4 : ℂ) • (A₁ ^ 2 * R + A₁ * R * A₁ + R * A₁ ^ 2 +
          A₁ * R ^ 2 + R * A₁ * R + R ^ 2 * A₁ + R ^ 3) := by
  intro R
  have hrat : (sc (1 / 4) : Matrix n n ℂ) - sc (1 / 12) = sc (1 / 6) := by
    rw [← (algebraMap ℂ (Matrix n n ℂ)).map_sub]; congr 1; norm_num
  have hgen : cayleyMagnus4GenPos A₁ A₂ = A₁ + R := by
    simp only [R, cayleyMagnus4GenPos_def, sub_eq_add_neg, neg_smul, add_assoc]
  have hcore : cayleyTaylor3Pos A₁ + R = cayleyMagnusCorePos A₁ A₂ := by
    have hdiff : cayleyTaylor3Pos A₁ + R - cayleyMagnusCorePos A₁ A₂ = 0 := by
      simp only [R, cayleyTaylor3Pos_def, cayleyMagnusCorePos_def, Algebra.smul_def,
        pow_two, pow_three, map_neg]
      calc _ = ((sc (1 / 4) : Matrix n n ℂ) - sc (1 / 12) - sc (1 / 6)) *
            (A₁ * (A₁ * A₁)) := by noncomm_ring
        _ = 0 := by rw [hrat, sub_self, zero_mul]
    exact sub_eq_zero.mp hdiff
  rw [hgen, cayleyTaylor3Pos_add, hcore]

private lemma cayleyTaylor3Pos_mul_three (Ω₁ Ω₂ Ω₃ : Matrix n n ℂ) :
    cayleyTaylor3Pos Ω₁ * cayleyTaylor3Pos Ω₂ * cayleyTaylor3Pos Ω₃ =
      1 + (Ω₁ + Ω₂ + Ω₃) +
      (1 / 2 : ℂ) • ((Ω₁ + Ω₂ + Ω₃) ^ 2 +
        (Ω₁ * Ω₂ - Ω₂ * Ω₁) + (Ω₁ * Ω₃ - Ω₃ * Ω₁) + (Ω₂ * Ω₃ - Ω₃ * Ω₂)) +
      ((1 / 4 : ℂ) • (Ω₁ ^ 3 + Ω₂ ^ 3 + Ω₃ ^ 3) +
        (1 / 2 : ℂ) • (Ω₁ ^ 2 * Ω₂ + Ω₁ ^ 2 * Ω₃ + Ω₂ ^ 2 * Ω₃ +
          Ω₁ * Ω₂ ^ 2 + Ω₁ * Ω₃ ^ 2 + Ω₂ * Ω₃ ^ 2) + Ω₁ * Ω₂ * Ω₃) +
      cayleyTaylor3ProdRem Ω₁ Ω₂ Ω₃ := by
  have hpos : ∀ Ω : Matrix n n ℂ, cayleyTaylor3Pos Ω = 1 + cayleyTaylor3Q Ω := fun Ω ↦ by
    simp only [cayleyTaylor3Pos_def, cayleyTaylor3Q_def, add_assoc]
  rw [hpos Ω₁, hpos Ω₂, hpos Ω₃]
  set Q₁ := cayleyTaylor3Q Ω₁; set Q₂ := cayleyTaylor3Q Ω₂; set Q₃ := cayleyTaylor3Q Ω₃
  have hstep1 : (1 + Q₁) * (1 + Q₂) * (1 + Q₃) =
      1 + (Q₁ + Q₂ + Q₃) + (Ω₁ * Ω₂ + Ω₁ * Ω₃ + Ω₂ * Ω₃) +
        (1 / 2 : ℂ) • (Ω₁ ^ 2 * Ω₂ + Ω₁ ^ 2 * Ω₃ + Ω₂ ^ 2 * Ω₃ +
          Ω₁ * Ω₂ ^ 2 + Ω₁ * Ω₃ ^ 2 + Ω₂ * Ω₃ ^ 2) +
        Ω₁ * Ω₂ * Ω₃ + cayleyTaylor3ProdRem Ω₁ Ω₂ Ω₃ := by
    simp only [cayleyTaylor3ProdRem, Q₁, Q₂, Q₃, cayleyTaylor3Q_def, Algebra.smul_def]; noncomm_ring
  have hQsum : Q₁ + Q₂ + Q₃ =
      (Ω₁ + Ω₂ + Ω₃) + (1 / 2 : ℂ) • (Ω₁ ^ 2 + Ω₂ ^ 2 + Ω₃ ^ 2) +
        (1 / 4 : ℂ) • (Ω₁ ^ 3 + Ω₂ ^ 3 + Ω₃ ^ 3) := by
    simp only [Q₁, Q₂, Q₃, cayleyTaylor3Q_def, smul_add]; abel
  have hsq_id :
      (1 / 2 : ℂ) • (Ω₁ ^ 2 + Ω₂ ^ 2 + Ω₃ ^ 2) + (Ω₁ * Ω₂ + Ω₁ * Ω₃ + Ω₂ * Ω₃) =
      (1 / 2 : ℂ) • ((Ω₁ + Ω₂ + Ω₃) ^ 2 +
        (Ω₁ * Ω₂ - Ω₂ * Ω₁) + (Ω₁ * Ω₃ - Ω₃ * Ω₁) + (Ω₂ * Ω₃ - Ω₃ * Ω₂)) := by
    have h2h : (sc 2 : Matrix n n ℂ) * sc (1 / 2) = 1 := by
      rw [← (algebraMap ℂ (Matrix n n ℂ)).map_mul]; norm_num
    have h2 : (2 : Matrix n n ℂ) = sc 2 := by simp only [sc, map_ofNat]
    have hdiff :
        ((1 / 2 : ℂ) • (Ω₁ ^ 2 + Ω₂ ^ 2 + Ω₃ ^ 2) + (Ω₁ * Ω₂ + Ω₁ * Ω₃ + Ω₂ * Ω₃)) -
        (1 / 2 : ℂ) • ((Ω₁ + Ω₂ + Ω₃) ^ 2 +
          (Ω₁ * Ω₂ - Ω₂ * Ω₁) + (Ω₁ * Ω₃ - Ω₃ * Ω₁) + (Ω₂ * Ω₃ - Ω₃ * Ω₂)) = 0 := by
      simp only [Algebra.smul_def, pow_two]
      calc _ = (1 - (sc 2 : Matrix n n ℂ) * sc (1 / 2)) * (Ω₁ * Ω₂ + Ω₁ * Ω₃ + Ω₂ * Ω₃) := by
            rw [← h2]; noncomm_ring
        _ = 0 := by rw [h2h, sub_self, zero_mul]
    exact sub_eq_zero.mp hdiff
  rw [hstep1, hQsum, ← hsq_id]; abel

private lemma cfc_scalar_cube :
    (cfcCoeff11 : ℂ) ^ 3 - 2 * (cfcCoeff11 : ℂ) ^ 2 + (cfcCoeff11 : ℂ) = 1 / 6 := by
  simpa using congrArg (fun r : ℝ ↦ (r : ℂ)) cfcCoeff11_cube_eq

private lemma cfc_coeff_comm :
    (cfcCoeff12 : ℂ) * ((cfcCoeff11 : ℂ) + (cfcCoeff21 : ℂ)) = 1 / 6 := by
  have ha21 : (cfcCoeff21 : ℂ) = 1 - 2 * (cfcCoeff11 : ℂ) := by
    simpa using congrArg (fun r : ℝ ↦ (r : ℂ)) cfcCoeff21_def
  have ha12 : (cfcCoeff12 : ℂ) = (cfcCoeff11 : ℂ) - (cfcCoeff11 : ℂ) ^ 2 := by
    simpa using congrArg (fun r : ℝ ↦ (r : ℂ)) cfcCoeff12_def
  rw [ha21, ha12]; linear_combination cfc_scalar_cube

private lemma cfc_coeff_a1_cube :
    (1 / 4 : ℂ) * (2 * (cfcCoeff11 : ℂ) ^ 3 + (cfcCoeff21 : ℂ) ^ 3) +
      (1 / 2 : ℂ) * (2 * (cfcCoeff11 : ℂ) ^ 3 + 2 * (cfcCoeff11 : ℂ) ^ 2 * (cfcCoeff21 : ℂ) +
        2 * (cfcCoeff11 : ℂ) * (cfcCoeff21 : ℂ) ^ 2) +
      (cfcCoeff11 : ℂ) ^ 2 * (cfcCoeff21 : ℂ) = 1 / 6 := by
  have ha21 : (cfcCoeff21 : ℂ) = 1 - 2 * (cfcCoeff11 : ℂ) := by
    simpa using congrArg (fun r : ℝ ↦ (r : ℂ)) cfcCoeff21_def
  rw [ha21]; linear_combination -(1 / 2 : ℂ) * cfc_scalar_cube

private lemma cfc_coeff_a2_a1_sq :
    (cfcCoeff12 : ℂ) * ((cfcCoeff11 : ℂ) ^ 2 + (1 / 2 : ℂ) * (cfcCoeff21 : ℂ) ^ 2 +
      (3 / 2 : ℂ) * (cfcCoeff11 : ℂ) * (cfcCoeff21 : ℂ)) = 1 / 12 := by
  have ha21 : (cfcCoeff21 : ℂ) = 1 - 2 * (cfcCoeff11 : ℂ) := by
    simpa using congrArg (fun r : ℝ ↦ (r : ℂ)) cfcCoeff21_def
  have ha12 : (cfcCoeff12 : ℂ) = (cfcCoeff11 : ℂ) - (cfcCoeff11 : ℂ) ^ 2 := by
    simpa using congrArg (fun r : ℝ ↦ (r : ℂ)) cfcCoeff12_def
  rw [ha21, ha12]; linear_combination (1 / 2 : ℂ) * cfc_scalar_cube

/-- Exact decomposition of the 3-stage 3rd-order Padé product
`cayleyTaylor3Pos (cfcStage1 A₁ A₂) * cayleyTaylor3Pos (cfcStage2 A₁) *`
`cayleyTaylor3Pos (cfcStage3 A₁ A₂)` into `cayleyMagnusCorePos A₁ A₂` plus explicit
`δt`-weight `≥ 4` remainder terms. -/
theorem cfcPropagator3Pos_taylor3_eq_core_add_rem (A₁ A₂ : Matrix n n ℂ) :
    cayleyTaylor3Pos (cfcStage1 A₁ A₂) * cayleyTaylor3Pos (cfcStage2 A₁) *
      cayleyTaylor3Pos (cfcStage3 A₁ A₂) =
      cayleyMagnusCorePos A₁ A₂ + (1 / 12 : ℂ) • (A₂ * (A₁ ^ 2) - (A₁ ^ 2) * A₂) +
        (1 / 2 : ℂ) •
          (((cfcCoeff12 : ℂ) ^ 2 * ((cfcCoeff11 : ℂ) + (cfcCoeff21 : ℂ))) •
              (A₁ * (A₂ ^ 2) + (A₂ ^ 2) * A₁) -
            ((cfcCoeff12 : ℂ) ^ 2 * ((cfcCoeff11 : ℂ) + 2 * (cfcCoeff21 : ℂ))) • (A₂ * A₁ * A₂)) +
        cayleyTaylor3ProdRem (cfcStage1 A₁ A₂) (cfcStage2 A₁) (cfcStage3 A₁ A₂) := by
  have ha31 : (cfcCoeff31 : ℂ) = (cfcCoeff11 : ℂ) := by
    simpa using congrArg (fun r : ℝ ↦ (r : ℂ)) cfcCoeff31_def
  have ha32 : (cfcCoeff32 : ℂ) = -(cfcCoeff12 : ℂ) := by
    simpa using congrArg (fun r : ℝ ↦ (r : ℂ)) cfcCoeff32_def
  have ha21 : (cfcCoeff21 : ℂ) = 1 - 2 * (cfcCoeff11 : ℂ) := by
    simpa using congrArg (fun r : ℝ ↦ (r : ℂ)) cfcCoeff21_def
  set Ω₁ := cfcStage1 A₁ A₂; set Ω₂ := cfcStage2 A₁; set Ω₃ := cfcStage3 A₁ A₂
  have hsum : Ω₁ + Ω₂ + Ω₃ = A₁ := by
    simp only [Ω₁, Ω₂, Ω₃, cfcStage1_def, cfcStage2_def, cfcStage3_def, ha31, ha32, ha21]
    module
  have hcomm :
      (1 / 2 : ℂ) • ((Ω₁ * Ω₂ - Ω₂ * Ω₁) + (Ω₁ * Ω₃ - Ω₃ * Ω₁) + (Ω₂ * Ω₃ - Ω₃ * Ω₂)) =
        -(1 / 6 : ℂ) • (A₁ * A₂ - A₂ * A₁) := by
    calc (1 / 2 : ℂ) • ((Ω₁ * Ω₂ - Ω₂ * Ω₁) + (Ω₁ * Ω₃ - Ω₃ * Ω₁) + (Ω₂ * Ω₃ - Ω₃ * Ω₂))
        = (-((cfcCoeff12 : ℂ) * ((cfcCoeff11 : ℂ) + (cfcCoeff21 : ℂ)))) •
            (A₁ * A₂ - A₂ * A₁) := by
          simp only [Ω₁, Ω₂, Ω₃, cfcStage1_def, cfcStage2_def, cfcStage3_def, ha31, ha32,
            sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg,
            smul_mul_assoc, mul_smul_comm, smul_add, smul_neg, smul_smul]
          module
      _ = -(1 / 6 : ℂ) • (A₁ * A₂ - A₂ * A₁) := by rw [cfc_coeff_comm, neg_smul]
  have hdeg3 :
      (1 / 4 : ℂ) • (Ω₁ ^ 3 + Ω₂ ^ 3 + Ω₃ ^ 3) +
        (1 / 2 : ℂ) • (Ω₁ ^ 2 * Ω₂ + Ω₁ ^ 2 * Ω₃ + Ω₂ ^ 2 * Ω₃ +
          Ω₁ * Ω₂ ^ 2 + Ω₁ * Ω₃ ^ 2 + Ω₂ * Ω₃ ^ 2) + Ω₁ * Ω₂ * Ω₃ =
      (1 / 6 : ℂ) • (A₁ ^ 3) + (1 / 12 : ℂ) • (A₂ * (A₁ ^ 2) - (A₁ ^ 2) * A₂) +
        (1 / 2 : ℂ) •
          (((cfcCoeff12 : ℂ) ^ 2 * ((cfcCoeff11 : ℂ) + (cfcCoeff21 : ℂ))) •
              (A₁ * (A₂ ^ 2) + (A₂ ^ 2) * A₁) -
            ((cfcCoeff12 : ℂ) ^ 2 * ((cfcCoeff11 : ℂ) + 2 * (cfcCoeff21 : ℂ))) •
              (A₂ * A₁ * A₂)) := by
    calc (1 / 4 : ℂ) • (Ω₁ ^ 3 + Ω₂ ^ 3 + Ω₃ ^ 3) +
          (1 / 2 : ℂ) • (Ω₁ ^ 2 * Ω₂ + Ω₁ ^ 2 * Ω₃ + Ω₂ ^ 2 * Ω₃ +
            Ω₁ * Ω₂ ^ 2 + Ω₁ * Ω₃ ^ 2 + Ω₂ * Ω₃ ^ 2) + Ω₁ * Ω₂ * Ω₃
        = ((1 / 4 : ℂ) * (2 * (cfcCoeff11 : ℂ) ^ 3 + (cfcCoeff21 : ℂ) ^ 3) +
              (1 / 2 : ℂ) * (2 * (cfcCoeff11 : ℂ) ^ 3 +
                2 * (cfcCoeff11 : ℂ) ^ 2 * (cfcCoeff21 : ℂ) +
                2 * (cfcCoeff11 : ℂ) * (cfcCoeff21 : ℂ) ^ 2) +
              (cfcCoeff11 : ℂ) ^ 2 * (cfcCoeff21 : ℂ)) • (A₁ ^ 3) +
            ((cfcCoeff12 : ℂ) * ((cfcCoeff11 : ℂ) ^ 2 + (1 / 2 : ℂ) * (cfcCoeff21 : ℂ) ^ 2 +
              (3 / 2 : ℂ) * (cfcCoeff11 : ℂ) * (cfcCoeff21 : ℂ))) •
              (A₂ * (A₁ ^ 2) - (A₁ ^ 2) * A₂) +
            (1 / 2 : ℂ) •
              (((cfcCoeff12 : ℂ) ^ 2 * ((cfcCoeff11 : ℂ) + (cfcCoeff21 : ℂ))) •
                  (A₁ * (A₂ ^ 2) + (A₂ ^ 2) * A₁) -
                ((cfcCoeff12 : ℂ) ^ 2 * ((cfcCoeff11 : ℂ) + 2 * (cfcCoeff21 : ℂ))) •
                  (A₂ * A₁ * A₂)) := by
          simp only [Ω₁, Ω₂, Ω₃, cfcStage1_def, cfcStage2_def, cfcStage3_def, ha31, ha32,
            pow_two, pow_three, sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg,
            smul_mul_assoc, mul_smul_comm, smul_add, smul_neg, smul_smul, Matrix.mul_assoc]
          module
      _ = (1 / 6 : ℂ) • (A₁ ^ 3) + (1 / 12 : ℂ) • (A₂ * (A₁ ^ 2) - (A₁ ^ 2) * A₂) +
            (1 / 2 : ℂ) •
              (((cfcCoeff12 : ℂ) ^ 2 * ((cfcCoeff11 : ℂ) + (cfcCoeff21 : ℂ))) •
                  (A₁ * (A₂ ^ 2) + (A₂ ^ 2) * A₁) -
                ((cfcCoeff12 : ℂ) ^ 2 * ((cfcCoeff11 : ℂ) + 2 * (cfcCoeff21 : ℂ))) •
                  (A₂ * A₁ * A₂)) := by
          rw [cfc_coeff_a1_cube, cfc_coeff_a2_a1_sq]
  rw [cayleyTaylor3Pos_mul_three]
  have hquad :
      (1 / 2 : ℂ) • ((Ω₁ + Ω₂ + Ω₃) ^ 2 +
        (Ω₁ * Ω₂ - Ω₂ * Ω₁) + (Ω₁ * Ω₃ - Ω₃ * Ω₁) + (Ω₂ * Ω₃ - Ω₃ * Ω₂)) =
      (1 / 2 : ℂ) • (A₁ ^ 2) - (1 / 6 : ℂ) • (A₁ * A₂ - A₂ * A₁) := by
    have hassoc : (Ω₁ + Ω₂ + Ω₃) ^ 2 +
        (Ω₁ * Ω₂ - Ω₂ * Ω₁) + (Ω₁ * Ω₃ - Ω₃ * Ω₁) + (Ω₂ * Ω₃ - Ω₃ * Ω₂) =
        (Ω₁ + Ω₂ + Ω₃) ^ 2 +
        ((Ω₁ * Ω₂ - Ω₂ * Ω₁) + (Ω₁ * Ω₃ - Ω₃ * Ω₁) + (Ω₂ * Ω₃ - Ω₃ * Ω₂)) := by abel
    rw [hassoc, smul_add, hsum, hcomm, sub_eq_add_neg, neg_smul, sub_eq_add_neg]
  rw [hquad, hsum, hdeg3, cayleyMagnusCorePos_def, sub_eq_add_neg]; abel

/-- **Fourth-order algebraic Cayley–Magnus matching (`cayleyPos` convention)**:
the 3-stage 3rd-order Padé product `cayleyTaylor3Pos Ω₁ * cayleyTaylor3Pos Ω₂ * cayleyTaylor3Pos Ω₃`
and `cayleyTaylor3Pos (A₁ - (1 / 6) [A₁, A₂] - (1 / 12) A₁³)` have identical homogeneous terms of
`δt`-weights `0, 1, 2, 3`, differing solely by explicit `δt`-weight `≥ 4` terms. -/
theorem cfcPropagator3Pos_taylor3_match (A₁ A₂ : Matrix n n ℂ) :
    let R := -(1 / 6 : ℂ) • (A₁ * A₂ - A₂ * A₁) - (1 / 12 : ℂ) • (A₁ ^ 3)
    cayleyTaylor3Pos (cfcStage1 A₁ A₂) * cayleyTaylor3Pos (cfcStage2 A₁) *
      cayleyTaylor3Pos (cfcStage3 A₁ A₂) - cayleyTaylor3Pos (cayleyMagnus4GenPos A₁ A₂) =
      (1 / 12 : ℂ) • (A₂ * (A₁ ^ 2) - (A₁ ^ 2) * A₂) +
      (1 / 2 : ℂ) •
        (((cfcCoeff12 : ℂ) ^ 2 * ((cfcCoeff11 : ℂ) + (cfcCoeff21 : ℂ))) •
            (A₁ * (A₂ ^ 2) + (A₂ ^ 2) * A₁) -
          ((cfcCoeff12 : ℂ) ^ 2 * ((cfcCoeff11 : ℂ) + 2 * (cfcCoeff21 : ℂ))) • (A₂ * A₁ * A₂)) +
      cayleyTaylor3ProdRem (cfcStage1 A₁ A₂) (cfcStage2 A₁) (cfcStage3 A₁ A₂) -
      ((1 / 2 : ℂ) • (A₁ * R + R * A₁ + R ^ 2) +
        (1 / 4 : ℂ) • (A₁ ^ 2 * R + A₁ * R * A₁ + R * A₁ ^ 2 +
          A₁ * R ^ 2 + R * A₁ * R + R ^ 2 * A₁ + R ^ 3)) := by
  intro R
  rw [cfcPropagator3Pos_taylor3_eq_core_add_rem, cayleyTaylor3Pos_cayleyMagnus4Gen_eq_core_add_rem]
  abel

/-- **Fourth-order algebraic Cayley–Magnus matching (`cayleyNeg` convention)**:
the 3-stage 3rd-order Padé product `cayleyTaylor3Neg Ω₁ * cayleyTaylor3Neg Ω₂ * cayleyTaylor3Neg Ω₃`
and `cayleyTaylor3Neg (A₁ + (1 / 6) [A₁, A₂] - (1 / 12) A₁³)` have identical homogeneous terms of
`δt`-weights `0, 1, 2, 3`, differing solely by explicit `δt`-weight `≥ 4` terms. -/
theorem cfcPropagator3Neg_taylor3_match (A₁ A₂ : Matrix n n ℂ) :
    let R := -(1 / 6 : ℂ) • ((-A₁) * (-A₂) - (-A₂) * (-A₁)) - (1 / 12 : ℂ) • ((-A₁) ^ 3)
    cayleyTaylor3Neg (cfcStage1 A₁ A₂) * cayleyTaylor3Neg (cfcStage2 A₁) *
      cayleyTaylor3Neg (cfcStage3 A₁ A₂) - cayleyTaylor3Neg (cayleyMagnus4GenNeg A₁ A₂) =
      (1 / 12 : ℂ) • ((-A₂) * ((-A₁) ^ 2) - ((-A₁) ^ 2) * (-A₂)) +
      (1 / 2 : ℂ) •
        (((cfcCoeff12 : ℂ) ^ 2 * ((cfcCoeff11 : ℂ) + (cfcCoeff21 : ℂ))) •
            ((-A₁) * ((-A₂) ^ 2) + ((-A₂) ^ 2) * (-A₁)) -
          ((cfcCoeff12 : ℂ) ^ 2 * ((cfcCoeff11 : ℂ) + 2 * (cfcCoeff21 : ℂ))) •
            ((-A₂) * (-A₁) * (-A₂))) +
      cayleyTaylor3ProdRem (cfcStage1 (-A₁) (-A₂)) (cfcStage2 (-A₁)) (cfcStage3 (-A₁) (-A₂)) -
      ((1 / 2 : ℂ) • ((-A₁) * R + R * (-A₁) + R ^ 2) +
        (1 / 4 : ℂ) • ((-A₁) ^ 2 * R + (-A₁) * R * (-A₁) + R * (-A₁) ^ 2 +
          (-A₁) * R ^ 2 + R * (-A₁) * R + R ^ 2 * (-A₁) + R ^ 3)) := by
  have hs1 : -cfcStage1 A₁ A₂ = cfcStage1 (-A₁) (-A₂) := by simp [cfcStage1_def, smul_neg, add_comm]
  have hs2 : -cfcStage2 A₁ = cfcStage2 (-A₁) := by simp [cfcStage2_def, smul_neg]
  have hs3 : -cfcStage3 A₁ A₂ = cfcStage3 (-A₁) (-A₂) := by simp [cfcStage3_def, smul_neg, add_comm]
  have hcm : -cayleyMagnus4GenNeg A₁ A₂ = cayleyMagnus4GenPos (-A₁) (-A₂) := by
    have h3 : (-A₁) ^ 3 = -(A₁ ^ 3) := Odd.neg_pow (by decide) A₁
    rw [cayleyMagnus4GenNeg_def, cayleyMagnus4GenPos_def, h3]
    simp only [neg_mul, mul_neg, neg_neg, smul_neg, sub_eq_add_neg]; abel
  simp only [cayleyTaylor3Neg_eq_cayleyTaylor3Pos_neg, hs1, hs2, hs3, hcm]
  exact cfcPropagator3Pos_taylor3_match (-A₁) (-A₂)

end AlgebraicOrderMatching

end Papers.arxiv_2603_11697
