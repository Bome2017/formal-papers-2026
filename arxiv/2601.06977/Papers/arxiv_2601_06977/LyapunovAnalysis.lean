/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengjie Xiong, Yangyang Xu, "Alternating
   Direction Method of Multipliers for nonlinear constrained convex problems and applications to
   distributed resource allocation and constrained machine learning", arXiv:2601.06977 (v2),
   https://arxiv.org/abs/2601.06977. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2601_06977.ProblemAndAlgorithm

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Lyapunov Functional, Rate Constants, and Quasi-Fejér Convergence

Formalizes the over-relaxation parameter bounds, the quadratic Lyapunov functional `V^k`, the
convergence-rate constants `c₁, c₂, c₃, c₄, M(ρ₁, ρ₂)`, the ergodic averages `(x̄^K, ȳ^K)` and
dual-ball supremum bounds, and the deterministic quasi-Fejér sequence convergence theorem from
Section 3.2 of Xiong and Xu (`arXiv:2601.06977v2`).

## Main declarations

* `Papers.arxiv_2601_06977.goldenRatioUpper`,
  `Papers.arxiv_2601_06977.overrelaxation_coeff_pos`,
  `Papers.arxiv_2601_06977.overrelaxation_lead_pos`: golden-ratio over-relaxation interval
  `(0, (1 + √5) / 2)` and positivity of the quadratic damping coefficients (`main.tex:150,
  1082-1091`).
* `Papers.arxiv_2601_06977.lyapunovV`, `Papers.arxiv_2601_06977.lyapunovV_nonneg`,
  `Papers.arxiv_2601_06977.lyapunovV_sub_succ`: Lyapunov functional `V^k(u₁, u₂, y)`
  (`main.tex:963-966`).
* `Papers.arxiv_2601_06977.rateC1`, `Papers.arxiv_2601_06977.rateC2`,
  `Papers.arxiv_2601_06977.rateC3`, `Papers.arxiv_2601_06977.rateC4`,
  `Papers.arxiv_2601_06977.rateC4Sharp`, `Papers.arxiv_2601_06977.rateM`,
  `Papers.arxiv_2601_06977.rateMSharp`: convergence-rate constants (,
  , `main.tex:1093-1111`, `1300-1327`).
* `Papers.arxiv_2601_06977.ergodicX`, `Papers.arxiv_2601_06977.ergodicY`,
  `Papers.arxiv_2601_06977.ergodicR1`, `Papers.arxiv_2601_06977.ergodicR2`,
  `Papers.arxiv_2601_06977.dualBallTestVec`,
  `Papers.arxiv_2601_06977.sSup_alpha1_eq_ballBound`: ergodic averages, Jensen bounds, and
  closed-ball maximization (`main.tex:1300-1327`, `1437-1464`).
* `Papers.arxiv_2601_06977.quasiFejer_tendsto`,
  `Papers.arxiv_2601_06977.quasiFejer_tendsto_sub_succ`: deterministic quasi-Fejér convergence
  (`main.tex:1212-1213`).

## Source correspondence

Read against `main.tex` (`arXiv:2601.06977v2`):

* Lyapunov functional (`main.tex:963-966`): `lyapunovV`, `lyapunovV_nonneg`, `lyapunovV_sub_succ`.
* Over-relaxation bounds (`main.tex:150, 1082-1091`): `goldenRatioUpper`,
  `overrelaxation_coeff_pos`, `overrelaxation_lead_pos`.
* Constants `c₁, c₂, c₃` (`main.tex:1093-1111`, , ):
  `rateC1`, `rateC2`, `rateC3`.
* Quasi-Fejér sequence convergence (`main.tex:1212-1213`): `quasiFejer_tendsto`,
  `quasiFejer_tendsto_sub_succ`.
* Ergodic definitions & dual-ball bounds (`main.tex:1300-1327`, `1437-1464`): `ergodicX`,
  `ergodicY`, `ergodicR1`, `ergodicR2`, `alpha1`, `alpha2`, `rateC4`, `rateM`,
  `sSup_alpha1_eq_ballBound`, `sSup_alpha2_eq_ballBound`.

## Implementation notes

* In `main.tex:1309-1310`, `c₄` is defined without the `k = 1` initial dual step term
  `c₁ (‖u₁¹ - u₁⁰‖² + ‖u₂¹ - u₂⁰‖²)` appearing on the right-hand side of `main.tex:1407-1412`.
  Both the literal `rateC4` (`rateM`) and the initial-step-inclusive `rateC4Sharp` (`rateMSharp`)
  are formalized; they coincide when `γ₁ = γ₂ = 1`.
-/

public section
noncomputable section

open Filter Set Topology BigOperators
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2601_06977

/-! ### Over-Relaxation Parameter Bounds -/

section OverRelaxation

/-- Golden-ratio upper bound `(1 + √5) / 2` on the dual over-relaxation parameters `γ₁, γ₂`
(`main.tex:150, 1082`). -/
def goldenRatioUpper : ℝ :=
  (1 + Real.sqrt 5) / 2

theorem goldenRatioUpper_def : goldenRatioUpper = (1 + Real.sqrt 5) / 2 := by rfl

theorem goldenRatioUpper_pos : 0 < goldenRatioUpper := by
  rw [goldenRatioUpper_def]
  have hsqrt : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  linarith

theorem goldenRatioUpper_lt_two : goldenRatioUpper < 2 := by
  rw [goldenRatioUpper_def]
  have hsqrt : Real.sqrt 5 < 3 := by
    have h9 : (3 : ℝ) = Real.sqrt 9 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem overrelaxation_quad_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < goldenRatioUpper) :
    0 < 1 + γ - γ ^ 2 := by
  rw [goldenRatioUpper_def] at hγ
  have hlin : 2 * γ - 1 < Real.sqrt 5 := by linarith
  have hsq : (2 * γ - 1) ^ 2 < 5 := by
    rcases le_total (2 * γ - 1) 0 with hneg | hpos
    · have hb : 0 ≤ 1 - 2 * γ := by linarith
      have hb1 : 1 - 2 * γ < 1 := by linarith
      have hsq1 : (1 - 2 * γ) ^ 2 < 1 := by nlinarith
      have heq : (2 * γ - 1) ^ 2 = (1 - 2 * γ) ^ 2 := by ring
      linarith
    · have hsq5 : (2 * γ - 1) ^ 2 < (Real.sqrt 5) ^ 2 := by nlinarith [Real.sqrt_nonneg 5]
      rw [Real.sq_sqrt (by norm_num)] at hsq5
      exact hsq5
  linarith [show 4 * (1 + γ - γ ^ 2) = 5 - (2 * γ - 1) ^ 2 by ring]

theorem overrelaxation_coeff_eq {γ : ℝ} (hγ : γ ≠ 0) :
    (2 - γ) / (2 * γ ^ 2) - (1 / 2) * (1 - 1 / γ) ^ 2 = (1 + γ - γ ^ 2) / (2 * γ ^ 2) := by
  field_simp [hγ]
  ring

/-- Positivity of `(2 - γ) / (2 * γ²) - (1 / 2) * (1 - 1 / γ)²` for `γ ∈ (0, (1 + √5) / 2)`
(`main.tex:1085-1086`). -/
theorem overrelaxation_coeff_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < goldenRatioUpper) :
    0 < (2 - γ) / (2 * γ ^ 2) - (1 / 2) * (1 - 1 / γ) ^ 2 := by
  rw [overrelaxation_coeff_eq hγ0.ne']
  exact div_pos (overrelaxation_quad_pos hγ0 hγ) (by positivity)

/-- Positivity of `(2 - γ) / (2 * γ²)` for `γ ∈ (0, (1 + √5) / 2)` (`main.tex:1088`). -/
theorem overrelaxation_lead_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < goldenRatioUpper) :
    0 < (2 - γ) / (2 * γ ^ 2) := by
  have hγ2 : γ < 2 := lt_trans hγ goldenRatioUpper_lt_two
  exact div_pos (by linarith) (by positivity)

end OverRelaxation

/-! ### Lyapunov Functional and Convergence-Rate Constants -/

section LyapunovAndConstants

/-- Quadratic Lyapunov functional `V^k(u₁, u₂, y)` (`main.tex:963-966`). -/
def lyapunovV {n₂ m₁ m₂ : ℕ}
    (B : Matrix (Fin m₁) (Fin n₂) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ)
    (β₁ β₂ γ₁ γ₂ : ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁)) (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (u₁Ref : EuclideanSpace ℝ (Fin m₁)) (u₂Ref : EuclideanSpace ℝ (Fin m₂))
    (yRef : EuclideanSpace ℝ (Fin n₂)) (k : ℕ) : ℝ :=
  (β₁ / (2 * γ₁)) * ‖u₁ k - u₁Ref‖ ^ 2 +
    (β₂ / (2 * γ₂)) * ‖u₂ k - u₂Ref‖ ^ 2 +
    (β₁ / 2) * ‖mulVecE B (y k) - mulVecE B yRef‖ ^ 2 +
    (β₂ / 2) * ‖-(mulVecE C (y k)) + mulVecE C yRef‖ ^ 2

theorem lyapunovV_def {n₂ m₁ m₂ : ℕ}
    (B : Matrix (Fin m₁) (Fin n₂) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ)
    (β₁ β₂ γ₁ γ₂ : ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁)) (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (u₁Ref : EuclideanSpace ℝ (Fin m₁)) (u₂Ref : EuclideanSpace ℝ (Fin m₂))
    (yRef : EuclideanSpace ℝ (Fin n₂)) (k : ℕ) :
    lyapunovV B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Ref u₂Ref yRef k =
      (β₁ / (2 * γ₁)) * ‖u₁ k - u₁Ref‖ ^ 2 +
        (β₂ / (2 * γ₂)) * ‖u₂ k - u₂Ref‖ ^ 2 +
        (β₁ / 2) * ‖mulVecE B (y k) - mulVecE B yRef‖ ^ 2 +
        (β₂ / 2) * ‖-(mulVecE C (y k)) + mulVecE C yRef‖ ^ 2 := by rfl

theorem lyapunovV_nonneg {n₂ m₁ m₂ : ℕ}
    (B : Matrix (Fin m₁) (Fin n₂) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ)
    {β₁ β₂ γ₁ γ₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁)) (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (u₁Ref : EuclideanSpace ℝ (Fin m₁)) (u₂Ref : EuclideanSpace ℝ (Fin m₂))
    (yRef : EuclideanSpace ℝ (Fin n₂)) (k : ℕ) :
    0 ≤ lyapunovV B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Ref u₂Ref yRef k := by
  rw [lyapunovV_def]
  positivity

theorem lyapunovV_sub_succ {n₂ m₁ m₂ : ℕ}
    (B : Matrix (Fin m₁) (Fin n₂) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ)
    (β₁ β₂ γ₁ γ₂ : ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁)) (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (u₁Ref : EuclideanSpace ℝ (Fin m₁)) (u₂Ref : EuclideanSpace ℝ (Fin m₂))
    (yRef : EuclideanSpace ℝ (Fin n₂)) (k : ℕ) :
    lyapunovV B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Ref u₂Ref yRef k -
        lyapunovV B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Ref u₂Ref yRef (k + 1) =
      (β₁ / (2 * γ₁)) * (‖u₁ k - u₁Ref‖ ^ 2 - ‖u₁ (k + 1) - u₁Ref‖ ^ 2) +
        (β₂ / (2 * γ₂)) * (‖u₂ k - u₂Ref‖ ^ 2 - ‖u₂ (k + 1) - u₂Ref‖ ^ 2) +
        (β₁ / 2) *
          (‖mulVecE B (y k) - mulVecE B yRef‖ ^ 2 - ‖mulVecE B (y (k + 1)) - mulVecE B yRef‖ ^ 2) +
        (β₂ / 2) *
          (‖-(mulVecE C (y k)) + mulVecE C yRef‖ ^ 2 -
            ‖-(mulVecE C (y (k + 1))) + mulVecE C yRef‖ ^ 2) := by
  rw [lyapunovV_def, lyapunovV_def]
  ring

/-- Constant `c₁ := max_{i=1,2} (βᵢ / 2)(1 - 1 / γᵢ)²` (, `main.tex:1095`). -/
def rateC1 (β₁ β₂ γ₁ γ₂ : ℝ) : ℝ :=
  max ((β₁ / 2) * (1 - 1 / γ₁) ^ 2) ((β₂ / 2) * (1 - 1 / γ₂) ^ 2)

theorem rateC1_def (β₁ β₂ γ₁ γ₂ : ℝ) :
    rateC1 β₁ β₂ γ₁ γ₂ =
      max ((β₁ / 2) * (1 - 1 / γ₁) ^ 2) ((β₂ / 2) * (1 - 1 / γ₂) ^ 2) := by rfl

theorem rateC1_nonneg {β₁ β₂ γ₁ γ₂ : ℝ} (hβ₁ : 0 ≤ β₁) :
    0 ≤ rateC1 β₁ β₂ γ₁ γ₂ := by
  rw [rateC1_def]
  exact le_max_of_le_left (by positivity)

theorem rateC1_ge_left (β₁ β₂ γ₁ γ₂ : ℝ) :
    (β₁ / 2) * (1 - 1 / γ₁) ^ 2 ≤ rateC1 β₁ β₂ γ₁ γ₂ :=
  le_max_left _ _

theorem rateC1_ge_right (β₁ β₂ γ₁ γ₂ : ℝ) :
    (β₂ / 2) * (1 - 1 / γ₂) ^ 2 ≤ rateC1 β₁ β₂ γ₁ γ₂ :=
  le_max_right _ _

/-- Constant `c₂ := min_{i=1,2} βᵢ ((2 - γᵢ)/(2 γᵢ²) - (1/2)(1 - 1/γᵢ)²)` (,
`main.tex:1097-1098`). -/
def rateC2 (β₁ β₂ γ₁ γ₂ : ℝ) : ℝ :=
  min (β₁ * ((2 - γ₁) / (2 * γ₁ ^ 2) - (1 / 2) * (1 - 1 / γ₁) ^ 2))
    (β₂ * ((2 - γ₂) / (2 * γ₂ ^ 2) - (1 / 2) * (1 - 1 / γ₂) ^ 2))

theorem rateC2_def (β₁ β₂ γ₁ γ₂ : ℝ) :
    rateC2 β₁ β₂ γ₁ γ₂ =
      min (β₁ * ((2 - γ₁) / (2 * γ₁ ^ 2) - (1 / 2) * (1 - 1 / γ₁) ^ 2))
        (β₂ * ((2 - γ₂) / (2 * γ₂ ^ 2) - (1 / 2) * (1 - 1 / γ₂) ^ 2)) := by rfl

theorem rateC2_pos {β₁ β₂ γ₁ γ₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁0 : 0 < γ₁) (hγ₁ : γ₁ < goldenRatioUpper)
    (hγ₂0 : 0 < γ₂) (hγ₂ : γ₂ < goldenRatioUpper) :
    0 < rateC2 β₁ β₂ γ₁ γ₂ := by
  rw [rateC2_def]
  exact lt_min
    (mul_pos hβ₁ (overrelaxation_coeff_pos hγ₁0 hγ₁))
    (mul_pos hβ₂ (overrelaxation_coeff_pos hγ₂0 hγ₂))

theorem rateC2_le_left (β₁ β₂ γ₁ γ₂ : ℝ) :
    rateC2 β₁ β₂ γ₁ γ₂ ≤ β₁ * ((2 - γ₁) / (2 * γ₁ ^ 2) - (1 / 2) * (1 - 1 / γ₁) ^ 2) :=
  min_le_left _ _

theorem rateC2_le_right (β₁ β₂ γ₁ γ₂ : ℝ) :
    rateC2 β₁ β₂ γ₁ γ₂ ≤ β₂ * ((2 - γ₂) / (2 * γ₂ ^ 2) - (1 / 2) * (1 - 1 / γ₂) ^ 2) :=
  min_le_right _ _

/-- Constant `c₃ := (V¹(u₁*, u₂*, y*) + c₁ (‖u₁¹ - u₁⁰‖² + ‖u₂¹ - u₂⁰‖²)) / c₂`
(, `main.tex:1101-1111`). -/
def rateC3 {n₂ m₁ m₂ : ℕ}
    (B : Matrix (Fin m₁) (Fin n₂) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ)
    (β₁ β₂ γ₁ γ₂ : ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁)) (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (u₁Star : EuclideanSpace ℝ (Fin m₁)) (u₂Star : EuclideanSpace ℝ (Fin m₂))
    (yStar : EuclideanSpace ℝ (Fin n₂)) : ℝ :=
  (lyapunovV B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar 1 +
      rateC1 β₁ β₂ γ₁ γ₂ * (‖u₁ 1 - u₁ 0‖ ^ 2 + ‖u₂ 1 - u₂ 0‖ ^ 2)) /
    rateC2 β₁ β₂ γ₁ γ₂

theorem rateC3_def {n₂ m₁ m₂ : ℕ}
    (B : Matrix (Fin m₁) (Fin n₂) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ)
    (β₁ β₂ γ₁ γ₂ : ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁)) (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (u₁Star : EuclideanSpace ℝ (Fin m₁)) (u₂Star : EuclideanSpace ℝ (Fin m₂))
    (yStar : EuclideanSpace ℝ (Fin n₂)) :
    rateC3 B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar =
      (lyapunovV B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar 1 +
          rateC1 β₁ β₂ γ₁ γ₂ * (‖u₁ 1 - u₁ 0‖ ^ 2 + ‖u₂ 1 - u₂ 0‖ ^ 2)) /
        rateC2 β₁ β₂ γ₁ γ₂ := by rfl

theorem rateC3_nonneg {n₂ m₁ m₂ : ℕ}
    (B : Matrix (Fin m₁) (Fin n₂) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ)
    {β₁ β₂ γ₁ γ₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁0 : 0 < γ₁) (hγ₁ : γ₁ < goldenRatioUpper)
    (hγ₂0 : 0 < γ₂) (hγ₂ : γ₂ < goldenRatioUpper)
    (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁)) (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (u₁Star : EuclideanSpace ℝ (Fin m₁)) (u₂Star : EuclideanSpace ℝ (Fin m₂))
    (yStar : EuclideanSpace ℝ (Fin n₂)) :
    0 ≤ rateC3 B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar := by
  rw [rateC3_def]
  have hV := lyapunovV_nonneg B C hβ₁.le hβ₂.le hγ₁0 hγ₂0 y u₁ u₂ u₁Star u₂Star yStar 1
  have hc1 := rateC1_nonneg (β₂ := β₂) (γ₁ := γ₁) (γ₂ := γ₂) hβ₁.le
  have hc2 := rateC2_pos hβ₁ hβ₂ hγ₁0 hγ₁ hγ₂0 hγ₂
  exact div_nonneg (by positivity) hc2.le

/-- Quadratic dual-initial-distance term `α₁(u₁) := (β₁ / (2 γ₁)) ‖u₁¹ - u₁‖²`
(`main.tex:1306`). -/
def alpha1 {m₁ : ℕ} (β₁ γ₁ : ℝ) (u₁Init u₁ : EuclideanSpace ℝ (Fin m₁)) : ℝ :=
  (β₁ / (2 * γ₁)) * ‖u₁Init - u₁‖ ^ 2

theorem alpha1_def {m₁ : ℕ} (β₁ γ₁ : ℝ) (u₁Init u₁ : EuclideanSpace ℝ (Fin m₁)) :
    alpha1 β₁ γ₁ u₁Init u₁ = (β₁ / (2 * γ₁)) * ‖u₁Init - u₁‖ ^ 2 := by rfl

/-- Quadratic dual-initial-distance term `α₂(u₂) := (β₂ / (2 γ₂)) ‖u₂¹ - u₂‖²`
(`main.tex:1306`). -/
def alpha2 {m₂ : ℕ} (β₂ γ₂ : ℝ) (u₂Init u₂ : EuclideanSpace ℝ (Fin m₂)) : ℝ :=
  (β₂ / (2 * γ₂)) * ‖u₂Init - u₂‖ ^ 2

theorem alpha2_def {m₂ : ℕ} (β₂ γ₂ : ℝ) (u₂Init u₂ : EuclideanSpace ℝ (Fin m₂)) :
    alpha2 β₂ γ₂ u₂Init u₂ = (β₂ / (2 * γ₂)) * ‖u₂Init - u₂‖ ^ 2 := by rfl

/-- Constant `c₄ := (β₁/2)‖B y¹ - B y*‖² + (β₂/2)‖-C y¹ + C y*‖² + c₁ c₃` (`main.tex:1309-1310`). -/
def rateC4 {n₂ m₁ m₂ : ℕ}
    (B : Matrix (Fin m₁) (Fin n₂) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ)
    (β₁ β₂ γ₁ γ₂ : ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁)) (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (u₁Star : EuclideanSpace ℝ (Fin m₁)) (u₂Star : EuclideanSpace ℝ (Fin m₂))
    (yStar : EuclideanSpace ℝ (Fin n₂)) : ℝ :=
  (β₁ / 2) * ‖mulVecE B (y 1) - mulVecE B yStar‖ ^ 2 +
    (β₂ / 2) * ‖-(mulVecE C (y 1)) + mulVecE C yStar‖ ^ 2 +
    rateC1 β₁ β₂ γ₁ γ₂ * rateC3 B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar

theorem rateC4_def {n₂ m₁ m₂ : ℕ}
    (B : Matrix (Fin m₁) (Fin n₂) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ)
    (β₁ β₂ γ₁ γ₂ : ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁)) (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (u₁Star : EuclideanSpace ℝ (Fin m₁)) (u₂Star : EuclideanSpace ℝ (Fin m₂))
    (yStar : EuclideanSpace ℝ (Fin n₂)) :
    rateC4 B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar =
      (β₁ / 2) * ‖mulVecE B (y 1) - mulVecE B yStar‖ ^ 2 +
        (β₂ / 2) * ‖-(mulVecE C (y 1)) + mulVecE C yStar‖ ^ 2 +
        rateC1 β₁ β₂ γ₁ γ₂ * rateC3 B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar := by rfl

theorem rateC4_nonneg {n₂ m₁ m₂ : ℕ}
    (B : Matrix (Fin m₁) (Fin n₂) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ)
    {β₁ β₂ γ₁ γ₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁0 : 0 < γ₁) (hγ₁ : γ₁ < goldenRatioUpper)
    (hγ₂0 : 0 < γ₂) (hγ₂ : γ₂ < goldenRatioUpper)
    (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁)) (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (u₁Star : EuclideanSpace ℝ (Fin m₁)) (u₂Star : EuclideanSpace ℝ (Fin m₂))
    (yStar : EuclideanSpace ℝ (Fin n₂)) :
    0 ≤ rateC4 B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar := by
  rw [rateC4_def]
  have hc1 := rateC1_nonneg (β₂ := β₂) (γ₁ := γ₁) (γ₂ := γ₂) hβ₁.le
  have hc3 := rateC3_nonneg B C hβ₁ hβ₂ hγ₁0 hγ₁ hγ₂0 hγ₂ y u₁ u₂ u₁Star u₂Star yStar
  positivity

/-- Initial-step-inclusive constant `c₄ + c₁ (‖u₁¹ - u₁⁰‖² + ‖u₂¹ - u₂⁰‖²)` bounding the full
sum `∑_{k=1}^K` in `main.tex:1407-1412`. -/
def rateC4Sharp {n₂ m₁ m₂ : ℕ}
    (B : Matrix (Fin m₁) (Fin n₂) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ)
    (β₁ β₂ γ₁ γ₂ : ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁)) (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (u₁Star : EuclideanSpace ℝ (Fin m₁)) (u₂Star : EuclideanSpace ℝ (Fin m₂))
    (yStar : EuclideanSpace ℝ (Fin n₂)) : ℝ :=
  rateC4 B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar +
    rateC1 β₁ β₂ γ₁ γ₂ * (‖u₁ 1 - u₁ 0‖ ^ 2 + ‖u₂ 1 - u₂ 0‖ ^ 2)

theorem rateC4Sharp_def {n₂ m₁ m₂ : ℕ}
    (B : Matrix (Fin m₁) (Fin n₂) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ)
    (β₁ β₂ γ₁ γ₂ : ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁)) (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (u₁Star : EuclideanSpace ℝ (Fin m₁)) (u₂Star : EuclideanSpace ℝ (Fin m₂))
    (yStar : EuclideanSpace ℝ (Fin n₂)) :
    rateC4Sharp B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar =
      rateC4 B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar +
        rateC1 β₁ β₂ γ₁ γ₂ * (‖u₁ 1 - u₁ 0‖ ^ 2 + ‖u₂ 1 - u₂ 0‖ ^ 2) := by rfl

theorem rateC4Sharp_nonneg {n₂ m₁ m₂ : ℕ}
    (B : Matrix (Fin m₁) (Fin n₂) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ)
    {β₁ β₂ γ₁ γ₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁0 : 0 < γ₁) (hγ₁ : γ₁ < goldenRatioUpper)
    (hγ₂0 : 0 < γ₂) (hγ₂ : γ₂ < goldenRatioUpper)
    (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁)) (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (u₁Star : EuclideanSpace ℝ (Fin m₁)) (u₂Star : EuclideanSpace ℝ (Fin m₂))
    (yStar : EuclideanSpace ℝ (Fin n₂)) :
    0 ≤ rateC4Sharp B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar := by
  rw [rateC4Sharp_def]
  have hc4 := rateC4_nonneg B C hβ₁ hβ₂ hγ₁0 hγ₁ hγ₂0 hγ₂ y u₁ u₂ u₁Star u₂Star yStar
  have hc1 := rateC1_nonneg (β₂ := β₂) (γ₁ := γ₁) (γ₂ := γ₂) hβ₁.le
  positivity

/-- Closed-ball supremum constant `M(ρ₁, ρ₂)` (`main.tex:1325, 1454-1460`). -/
def rateM {n₂ m₁ m₂ : ℕ}
    (B : Matrix (Fin m₁) (Fin n₂) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ)
    (β₁ β₂ γ₁ γ₂ : ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁)) (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (u₁Star : EuclideanSpace ℝ (Fin m₁)) (u₂Star : EuclideanSpace ℝ (Fin m₂))
    (yStar : EuclideanSpace ℝ (Fin n₂)) (ρ₁ ρ₂ : ℝ) : ℝ :=
  (β₁ / (2 * γ₁)) * (‖u₁ 1‖ + ρ₁) ^ 2 +
    (β₂ / (2 * γ₂)) * (‖u₂ 1‖ + ρ₂) ^ 2 +
    rateC4 B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar

theorem rateM_def {n₂ m₁ m₂ : ℕ}
    (B : Matrix (Fin m₁) (Fin n₂) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ)
    (β₁ β₂ γ₁ γ₂ : ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁)) (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (u₁Star : EuclideanSpace ℝ (Fin m₁)) (u₂Star : EuclideanSpace ℝ (Fin m₂))
    (yStar : EuclideanSpace ℝ (Fin n₂)) (ρ₁ ρ₂ : ℝ) :
    rateM B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar ρ₁ ρ₂ =
      (β₁ / (2 * γ₁)) * (‖u₁ 1‖ + ρ₁) ^ 2 +
        (β₂ / (2 * γ₂)) * (‖u₂ 1‖ + ρ₂) ^ 2 +
        rateC4 B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar := by rfl

theorem rateM_nonneg {n₂ m₁ m₂ : ℕ}
    (B : Matrix (Fin m₁) (Fin n₂) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ)
    {β₁ β₂ γ₁ γ₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁0 : 0 < γ₁) (hγ₁ : γ₁ < goldenRatioUpper)
    (hγ₂0 : 0 < γ₂) (hγ₂ : γ₂ < goldenRatioUpper)
    (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁)) (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (u₁Star : EuclideanSpace ℝ (Fin m₁)) (u₂Star : EuclideanSpace ℝ (Fin m₂))
    (yStar : EuclideanSpace ℝ (Fin n₂)) (ρ₁ ρ₂ : ℝ) :
    0 ≤ rateM B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar ρ₁ ρ₂ := by
  rw [rateM_def]
  have hc4 := rateC4_nonneg B C hβ₁ hβ₂ hγ₁0 hγ₁ hγ₂0 hγ₂ y u₁ u₂ u₁Star u₂Star yStar
  positivity

/-- Closed-ball supremum constant with `rateC4Sharp`. -/
def rateMSharp {n₂ m₁ m₂ : ℕ}
    (B : Matrix (Fin m₁) (Fin n₂) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ)
    (β₁ β₂ γ₁ γ₂ : ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁)) (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (u₁Star : EuclideanSpace ℝ (Fin m₁)) (u₂Star : EuclideanSpace ℝ (Fin m₂))
    (yStar : EuclideanSpace ℝ (Fin n₂)) (ρ₁ ρ₂ : ℝ) : ℝ :=
  (β₁ / (2 * γ₁)) * (‖u₁ 1‖ + ρ₁) ^ 2 +
    (β₂ / (2 * γ₂)) * (‖u₂ 1‖ + ρ₂) ^ 2 +
    rateC4Sharp B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar

theorem rateMSharp_def {n₂ m₁ m₂ : ℕ}
    (B : Matrix (Fin m₁) (Fin n₂) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ)
    (β₁ β₂ γ₁ γ₂ : ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁)) (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (u₁Star : EuclideanSpace ℝ (Fin m₁)) (u₂Star : EuclideanSpace ℝ (Fin m₂))
    (yStar : EuclideanSpace ℝ (Fin n₂)) (ρ₁ ρ₂ : ℝ) :
    rateMSharp B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar ρ₁ ρ₂ =
      (β₁ / (2 * γ₁)) * (‖u₁ 1‖ + ρ₁) ^ 2 +
        (β₂ / (2 * γ₂)) * (‖u₂ 1‖ + ρ₂) ^ 2 +
        rateC4Sharp B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar := by rfl

theorem rateMSharp_nonneg {n₂ m₁ m₂ : ℕ}
    (B : Matrix (Fin m₁) (Fin n₂) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ)
    {β₁ β₂ γ₁ γ₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁0 : 0 < γ₁) (hγ₁ : γ₁ < goldenRatioUpper)
    (hγ₂0 : 0 < γ₂) (hγ₂ : γ₂ < goldenRatioUpper)
    (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁)) (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (u₁Star : EuclideanSpace ℝ (Fin m₁)) (u₂Star : EuclideanSpace ℝ (Fin m₂))
    (yStar : EuclideanSpace ℝ (Fin n₂)) (ρ₁ ρ₂ : ℝ) :
    0 ≤ rateMSharp B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar ρ₁ ρ₂ := by
  rw [rateMSharp_def]
  have hc4 := rateC4Sharp_nonneg B C hβ₁ hβ₂ hγ₁0 hγ₁ hγ₂0 hγ₂ y u₁ u₂ u₁Star u₂Star yStar
  positivity

end LyapunovAndConstants

/-! ### Ergodic Averages and Closed-Ball Dual Bounds -/

section ErgodicAndDualBall

/-- Ergodic primal iterate `x̄^K := (1 / K) ∑_{k=1}^K x^{k+1}` (`main.tex:1302`). -/
def ergodicX {n₁ : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n₁)) (K : ℕ) :
    EuclideanSpace ℝ (Fin n₁) :=
  (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, x (k + 2)

theorem ergodicX_def {n₁ : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n₁)) (K : ℕ) :
    ergodicX x K = (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, x (k + 2) := by rfl

/-- Ergodic primal iterate `ȳ^K := (1 / K) ∑_{k=1}^K y^{k+1}` (`main.tex:1302`). -/
def ergodicY {n₂ : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin n₂)) (K : ℕ) :
    EuclideanSpace ℝ (Fin n₂) :=
  (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, y (k + 2)

theorem ergodicY_def {n₂ : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin n₂)) (K : ℕ) :
    ergodicY y K = (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, y (k + 2) := by rfl

/-- Ergodic inequality residual `r̄₁^K := h(x̄^K) - B ȳ^K` (`main.tex:1303`). -/
def ergodicR1 {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (x : ℕ → EuclideanSpace ℝ (Fin n₁)) (y : ℕ → EuclideanSpace ℝ (Fin n₂)) (K : ℕ) :
    EuclideanSpace ℝ (Fin m₁) :=
  P.h (ergodicX x K) - mulVecE P.B (ergodicY y K)

theorem ergodicR1_def {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (x : ℕ → EuclideanSpace ℝ (Fin n₁)) (y : ℕ → EuclideanSpace ℝ (Fin n₂)) (K : ℕ) :
    ergodicR1 P x y K = P.h (ergodicX x K) - mulVecE P.B (ergodicY y K) := by rfl

/-- Ergodic equality residual `r̄₂^K := A x̄^K + C ȳ^K - d` (`main.tex:1303`). -/
def ergodicR2 {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (x : ℕ → EuclideanSpace ℝ (Fin n₁)) (y : ℕ → EuclideanSpace ℝ (Fin n₂)) (K : ℕ) :
    EuclideanSpace ℝ (Fin m₂) :=
  mulVecE P.A (ergodicX x K) + mulVecE P.C (ergodicY y K) - P.d

theorem ergodicR2_def {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (x : ℕ → EuclideanSpace ℝ (Fin n₁)) (y : ℕ → EuclideanSpace ℝ (Fin n₂)) (K : ℕ) :
    ergodicR2 P x y K = mulVecE P.A (ergodicX x K) + mulVecE P.C (ergodicY y K) - P.d := by rfl

private lemma mulVecE_finset_sum {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {ι : Type*} (s : Finset ι) (w : ι → EuclideanSpace ℝ (Fin n)) :
    mulVecE M (∑ i ∈ s, w i) = ∑ i ∈ s, mulVecE M (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, mulVecE_add, ih, Finset.sum_insert ha]

/-- Linearity identity `r̄₂^K = (1 / K) ∑_{k=1}^K (A x^{k+1} + C y^{k+1} - d)` for `K ≥ 1`
(`main.tex:1445`). -/
theorem ergodicR2_eq_average {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (x : ℕ → EuclideanSpace ℝ (Fin n₁)) (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    {K : ℕ} (hK : 1 ≤ K) :
    ergodicR2 P x y K =
      (K : ℝ)⁻¹ •
        ∑ k ∈ Finset.range K, (mulVecE P.A (x (k + 2)) + mulVecE P.C (y (k + 2)) - P.d) := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ergodicR2_def, ergodicX_def, ergodicY_def, mulVecE_smul, mulVecE_smul,
    mulVecE_finset_sum, mulVecE_finset_sum]
  have hd : P.d = (K : ℝ)⁻¹ • ∑ _k ∈ Finset.range K, P.d := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hK_ne, one_smul]
  conv_lhs =>
    arg 2
    rw [hd]
  rw [← smul_add, ← smul_sub, Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

/-- Jensen bound `f(x̄^K) + g(ȳ^K) ≤ (1 / K) ∑_{k=1}^K (f(x^{k+1}) + g(y^{k+1}))`
(`main.tex:1437`). -/
theorem ergodic_obj_le {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (hf : IsProperConvexEReal P.f) (hg : IsProperConvexEReal P.g)
    (x : ℕ → EuclideanSpace ℝ (Fin n₁)) (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    {K : ℕ} (hK : 1 ≤ K)
    (hfin : ∀ k ∈ Finset.range K, P.f (x (k + 2)) ≠ ⊤ ∧ P.g (y (k + 2)) ≠ ⊤) :
    P.f (ergodicX x K) ≠ ⊤ ∧ P.g (ergodicY y K) ≠ ⊤ ∧
      (P.f (ergodicX x K)).toReal + (P.g (ergodicY y K)).toReal ≤
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
          ((P.f (x (k + 2))).toReal + (P.g (y (k + 2))).toReal) := by
  have hne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hcard : ((Finset.range K).card : ℝ) = (K : ℝ) := by rw [Finset.card_range]
  obtain ⟨hfx_top, hfx_le⟩ := hf.finset_average_le (Finset.range K) hne (fun k ↦ x (k + 2))
    (fun k hk ↦ (hfin k hk).1)
  obtain ⟨hgy_top, hgy_le⟩ := hg.finset_average_le (Finset.range K) hne (fun k ↦ y (k + 2))
    (fun k hk ↦ (hfin k hk).2)
  rw [hcard, ← ergodicX_def] at hfx_top hfx_le
  rw [hcard, ← ergodicY_def] at hgy_top hgy_le
  refine ⟨hfx_top, hgy_top, ?_⟩
  rw [Finset.sum_add_distrib, mul_add]
  exact add_le_add hfx_le hgy_le

private lemma finset_sum_piLp_apply {m : ℕ} {ι : Type*} (s : Finset ι)
    (w : ι → EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (∑ k ∈ s, w k) i = ∑ k ∈ s, w k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

/-- Componentwise Jensen bound `⟪r̄₁^K, u₁⟫ ≤ (1 / K) ∑_{k=1}^K ⟪h(x^{k+1}) - B y^{k+1}, u₁⟫`
for `u₁ ≥ 0` (`main.tex:1441`). -/
theorem ergodicR1_inner_le {n₁ n₂ m₁ m₂ : ℕ} (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (hh : ComponentConvex P.h)
    (x : ℕ → EuclideanSpace ℝ (Fin n₁)) (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    {K : ℕ} (hK : 1 ≤ K) {u₁ : EuclideanSpace ℝ (Fin m₁)} (hu₁ : NonnegVec u₁) :
    ⟪ergodicR1 P x y K, u₁⟫ ≤
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ⟪P.h (x (k + 2)) - mulVecE P.B (y (k + 2)), u₁⟫ := by
  have hne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hcard : ((Finset.range K).card : ℝ) = (K : ℝ) := by rw [Finset.card_range]
  have hconv := hh.finset_average_le (Finset.range K) hne (fun k ↦ x (k + 2))
  rw [hcard, ← ergodicX_def] at hconv
  have hvec : VecLe (ergodicR1 P x y K)
      ((K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, (P.h (x (k + 2)) - mulVecE P.B (y (k + 2)))) := by
    intro i
    have hi := hconv i
    rw [ergodicR1_def, ergodicY_def, mulVecE_smul, mulVecE_finset_sum, PiLp.sub_apply]
    simp only [PiLp.smul_apply, smul_eq_mul] at hi ⊢
    rw [finset_sum_piLp_apply] at hi
    rw [finset_sum_piLp_apply, finset_sum_piLp_apply]
    have hsub : ∑ k ∈ Finset.range K, (P.h (x (k + 2)) - mulVecE P.B (y (k + 2))) i =
        (∑ k ∈ Finset.range K, P.h (x (k + 2)) i) -
          (∑ k ∈ Finset.range K, mulVecE P.B (y (k + 2)) i) := by
      simp only [PiLp.sub_apply, Finset.sum_sub_distrib]
    rw [hsub, mul_sub]
    linarith
  have hinner := inner_posPart_nonneg_of_vecLe hvec hu₁
  rw [real_inner_smul_left] at hinner
  have hsum : ⟪∑ k ∈ Finset.range K, (P.h (x (k + 2)) - mulVecE P.B (y (k + 2))), u₁⟫ =
      ∑ k ∈ Finset.range K, ⟪P.h (x (k + 2)) - mulVecE P.B (y (k + 2)), u₁⟫ := by
    induction Finset.range K using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, inner_add_left, ih, Finset.sum_insert ha]
  rwa [hsum] at hinner

/-- Closed-ball upper bound `α₁(u₁') ≤ (β₁ / (2 γ₁)) (‖u₁¹‖ + ρ₁)²` for `‖u₁'‖ ≤ ρ₁`. -/
theorem alpha1_le_ballBound {m₁ : ℕ} {β₁ γ₁ ρ₁ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hγ₁ : 0 < γ₁)
    (u₁Init u₁' : EuclideanSpace ℝ (Fin m₁)) (hu₁' : ‖u₁'‖ ≤ ρ₁) :
    alpha1 β₁ γ₁ u₁Init u₁' ≤ (β₁ / (2 * γ₁)) * (‖u₁Init‖ + ρ₁) ^ 2 := by
  rw [alpha1_def]
  have hnorm : ‖u₁Init - u₁'‖ ≤ ‖u₁Init‖ + ρ₁ :=
    (norm_sub_le u₁Init u₁').trans (add_le_add le_rfl hu₁')
  have hsq : ‖u₁Init - u₁'‖ ^ 2 ≤ (‖u₁Init‖ + ρ₁) ^ 2 := by
    nlinarith [norm_nonneg (u₁Init - u₁'), norm_nonneg u₁Init]
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Closed-ball upper bound `α₂(u₂') ≤ (β₂ / (2 γ₂)) (‖u₂¹‖ + ρ₂)²` for `‖u₂'‖ ≤ ρ₂`. -/
theorem alpha2_le_ballBound {m₂ : ℕ} {β₂ γ₂ ρ₂ : ℝ}
    (hβ₂ : 0 ≤ β₂) (hγ₂ : 0 < γ₂)
    (u₂Init u₂' : EuclideanSpace ℝ (Fin m₂)) (hu₂' : ‖u₂'‖ ≤ ρ₂) :
    alpha2 β₂ γ₂ u₂Init u₂' ≤ (β₂ / (2 * γ₂)) * (‖u₂Init‖ + ρ₂) ^ 2 := by
  rw [alpha2_def]
  have hnorm : ‖u₂Init - u₂'‖ ≤ ‖u₂Init‖ + ρ₂ :=
    (norm_sub_le u₂Init u₂').trans (add_le_add le_rfl hu₂')
  have hsq : ‖u₂Init - u₂'‖ ^ 2 ≤ (‖u₂Init‖ + ρ₂) ^ 2 := by
    nlinarith [norm_nonneg (u₂Init - u₂'), norm_nonneg u₂Init]
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

theorem alpha1_add_alpha2_add_rateC4_le_rateM {n₂ m₁ m₂ : ℕ}
    (B : Matrix (Fin m₁) (Fin n₂) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ)
    {β₁ β₂ γ₁ γ₂ ρ₁ ρ₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁)) (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (u₁Star : EuclideanSpace ℝ (Fin m₁)) (u₂Star : EuclideanSpace ℝ (Fin m₂))
    (yStar : EuclideanSpace ℝ (Fin n₂))
    {u₁' : EuclideanSpace ℝ (Fin m₁)} (hu₁' : ‖u₁'‖ ≤ ρ₁)
    {u₂' : EuclideanSpace ℝ (Fin m₂)} (hu₂' : ‖u₂'‖ ≤ ρ₂) :
    alpha1 β₁ γ₁ (u₁ 1) u₁' + alpha2 β₂ γ₂ (u₂ 1) u₂' +
        rateC4 B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar ≤
      rateM B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar ρ₁ ρ₂ := by
  rw [rateM_def]
  linarith [alpha1_le_ballBound hβ₁ hγ₁ (u₁ 1) u₁' hu₁',
    alpha2_le_ballBound hβ₂ hγ₂ (u₂ 1) u₂' hu₂']

theorem alpha1_add_alpha2_add_rateC4Sharp_le_rateMSharp {n₂ m₁ m₂ : ℕ}
    (B : Matrix (Fin m₁) (Fin n₂) ℝ) (C : Matrix (Fin m₂) (Fin n₂) ℝ)
    {β₁ β₂ γ₁ γ₂ ρ₁ ρ₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (y : ℕ → EuclideanSpace ℝ (Fin n₂))
    (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁)) (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (u₁Star : EuclideanSpace ℝ (Fin m₁)) (u₂Star : EuclideanSpace ℝ (Fin m₂))
    (yStar : EuclideanSpace ℝ (Fin n₂))
    {u₁' : EuclideanSpace ℝ (Fin m₁)} (hu₁' : ‖u₁'‖ ≤ ρ₁)
    {u₂' : EuclideanSpace ℝ (Fin m₂)} (hu₂' : ‖u₂'‖ ≤ ρ₂) :
    alpha1 β₁ γ₁ (u₁ 1) u₁' + alpha2 β₂ γ₂ (u₂ 1) u₂' +
        rateC4Sharp B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar ≤
      rateMSharp B C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar ρ₁ ρ₂ := by
  rw [rateMSharp_def]
  linarith [alpha1_le_ballBound hβ₁ hγ₁ (u₁ 1) u₁' hu₁',
    alpha2_le_ballBound hβ₂ hγ₂ (u₂ 1) u₂' hu₂']

private lemma norm_basisVec {m : ℕ} (hm : 0 < m) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖WithLp.toLp 2 (fun i : Fin m ↦ if i.val = 0 then ρ else 0)‖ = ρ := by
  have hsq : ‖WithLp.toLp 2 (fun i : Fin m ↦ if i.val = 0 then ρ else 0)‖ ^ 2 = ρ ^ 2 := by
    rw [norm_sq_eq_sum]
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp
    · intro b _ hb
      have hb0 : b.val ≠ 0 := fun h ↦ hb (Fin.ext h)
      simp [hb0]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin m ↦ if i.val = 0 then ρ else 0))]

private lemma exists_ball_max_norm {m : ℕ} (hm : 0 < m)
    (uInit : EuclideanSpace ℝ (Fin m)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ u : EuclideanSpace ℝ (Fin m), ‖u‖ ≤ ρ ∧ ‖uInit - u‖ = ‖uInit‖ + ρ := by
  by_cases hu : uInit = 0
  · let e : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun i : Fin m ↦ if i.val = 0 then ρ else 0)
    refine ⟨e, ?_, ?_⟩
    · exact (norm_basisVec hm hρ).le
    · rw [hu, zero_sub, norm_neg, norm_basisVec hm hρ, norm_zero, zero_add]
  · have hpos : 0 < ‖uInit‖ := norm_pos_iff.mpr hu
    refine ⟨(-(ρ / ‖uInit‖)) • uInit, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg hρ hpos.le),
        div_mul_cancel₀ _ hpos.ne']
    · have hsub : uInit - (-(ρ / ‖uInit‖)) • uInit = (1 + ρ / ‖uInit‖) • uInit := by
        rw [neg_smul, sub_neg_eq_add, add_smul, one_smul, add_comm]
      have hfac : 0 ≤ 1 + ρ / ‖uInit‖ := by positivity
      rw [hsub, norm_smul, Real.norm_of_nonneg hfac, add_mul, one_mul,
        div_mul_cancel₀ _ hpos.ne']

/-- Exact closed-ball supremum `sup_{‖u₁'‖ ≤ ρ₁} α₁(u₁') = (β₁ / (2 γ₁)) (‖u₁¹‖ + ρ₁)²`
(`main.tex:1325, 1454-1460`). -/
theorem sSup_alpha1_eq_ballBound {m₁ : ℕ} (hm₁ : 0 < m₁) {β₁ γ₁ ρ₁ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hγ₁ : 0 < γ₁) (hρ₁ : 0 ≤ ρ₁)
    (u₁Init : EuclideanSpace ℝ (Fin m₁)) :
    sSup (Set.image (alpha1 β₁ γ₁ u₁Init) {u | ‖u‖ ≤ ρ₁}) =
      (β₁ / (2 * γ₁)) * (‖u₁Init‖ + ρ₁) ^ 2 := by
  obtain ⟨uMax, huMax_mem, huMax_norm⟩ := exists_ball_max_norm hm₁ u₁Init hρ₁
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨alpha1 β₁ γ₁ u₁Init uMax, uMax, huMax_mem, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact alpha1_le_ballBound hβ₁ hγ₁ u₁Init u hu
  · refine le_csSup ?_ ⟨uMax, huMax_mem, ?_⟩
    · refine ⟨(β₁ / (2 * γ₁)) * (‖u₁Init‖ + ρ₁) ^ 2, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact alpha1_le_ballBound hβ₁ hγ₁ u₁Init u hu
    · rw [alpha1_def, huMax_norm]

/-- Exact closed-ball supremum `sup_{‖u₂'‖ ≤ ρ₂} α₂(u₂') = (β₂ / (2 γ₂)) (‖u₂¹‖ + ρ₂)²`
(`main.tex:1325, 1454-1460`). -/
theorem sSup_alpha2_eq_ballBound {m₂ : ℕ} (hm₂ : 0 < m₂) {β₂ γ₂ ρ₂ : ℝ}
    (hβ₂ : 0 ≤ β₂) (hγ₂ : 0 < γ₂) (hρ₂ : 0 ≤ ρ₂)
    (u₂Init : EuclideanSpace ℝ (Fin m₂)) :
    sSup (Set.image (alpha2 β₂ γ₂ u₂Init) {u | ‖u‖ ≤ ρ₂}) =
      (β₂ / (2 * γ₂)) * (‖u₂Init‖ + ρ₂) ^ 2 := by
  obtain ⟨uMax, huMax_mem, huMax_norm⟩ := exists_ball_max_norm hm₂ u₂Init hρ₂
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨alpha2 β₂ γ₂ u₂Init uMax, uMax, huMax_mem, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact alpha2_le_ballBound hβ₂ hγ₂ u₂Init u hu
  · refine le_csSup ?_ ⟨uMax, huMax_mem, ?_⟩
    · refine ⟨(β₂ / (2 * γ₂)) * (‖u₂Init‖ + ρ₂) ^ 2, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact alpha2_le_ballBound hβ₂ hγ₂ u₂Init u hu
    · rw [alpha2_def, huMax_norm]

/-- Normalized dual test vector `ρ v / ‖v‖` (set to `0` when `v = 0`) used to extract residual
norms from the ergodic variational inequality (`main.tex:1451`). -/
def dualBallTestVec {m : ℕ} (ρ : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  if ‖v‖ = 0 then 0 else (ρ / ‖v‖) • v

theorem dualBallTestVec_def {m : ℕ} (ρ : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    dualBallTestVec ρ v = if ‖v‖ = 0 then 0 else (ρ / ‖v‖) • v := by rfl

theorem norm_dualBallTestVec_le {m : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (v : EuclideanSpace ℝ (Fin m)) :
    ‖dualBallTestVec ρ v‖ ≤ ρ := by
  rw [dualBallTestVec_def]
  split_ifs with hv
  · simpa using hρ
  · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ (norm_nonneg v)), div_mul_cancel₀ _ hv]

theorem inner_dualBallTestVec {m : ℕ} (ρ : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    ⟪v, dualBallTestVec ρ v⟫ = ρ * ‖v‖ := by
  rw [dualBallTestVec_def]
  split_ifs with hv
  · simp [hv]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      div_mul_cancel₀ _ hv]

theorem nonnegVec_dualBallTestVec {m : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {v : EuclideanSpace ℝ (Fin m)} (hv : NonnegVec v) :
    NonnegVec (dualBallTestVec ρ v) := by
  rw [dualBallTestVec_def]
  split_ifs with hnorm
  · exact nonnegVec_zero m
  · intro i
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (div_nonneg hρ (norm_nonneg v)) (hv i)

end ErgodicAndDualBall

/-! ### Deterministic Quasi-Fejér Sequence Convergence -/

section QuasiFejer

/-- Deterministic quasi-Fejér convergence (`main.tex:1212-1213`): any nonnegative sequence
`(V k)_{k ≥ 1}` satisfying `V (k + 1) ≤ V k + ε k` with `ε k ≥ 0` (`k ≥ 1`) and `Summable ε`
converges to a finite limit. -/
theorem quasiFejer_tendsto {V ε : ℕ → ℝ}
    (hV0 : ∀ k ≥ 1, 0 ≤ V k)
    (hε0 : ∀ k ≥ 1, 0 ≤ ε k)
    (hε_sum : Summable ε)
    (hstep : ∀ k ≥ 1, V (k + 1) ≤ V k + ε k) :
    ∃ L : ℝ, Tendsto V atTop (𝓝 L) := by
  let W : ℕ → ℝ := fun m ↦ V (m + 1) + ∑' i, ε (i + (m + 1))
  have hW_anti : Antitone W := by
    refine antitone_nat_of_succ_le fun m ↦ ?_
    dsimp only [W]
    have hshift : Summable (fun i ↦ ε (i + (m + 1))) := (summable_nat_add_iff (m + 1)).2 hε_sum
    have htail : ∑' i, ε (i + (m + 1)) = ε (m + 1) + ∑' i, ε (i + (m + 2)) := by
      have h0 := hshift.tsum_eq_zero_add
      simpa only [zero_add, Nat.add_assoc, Nat.add_left_comm] using h0
    have hs := hstep (m + 1) (by omega)
    linarith
  have hW_bdd : BddBelow (Set.range W) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m, rfl⟩
    dsimp only [W]
    have hV_nonneg : 0 ≤ V (m + 1) := hV0 (m + 1) (by omega)
    have hT_nonneg : 0 ≤ ∑' i, ε (i + (m + 1)) :=
      tsum_nonneg fun i ↦ hε0 (i + (m + 1)) (by omega)
    linarith
  have hW_lim : Tendsto W atTop (𝓝 (⨅ m, W m)) := tendsto_atTop_ciInf hW_anti hW_bdd
  have hpart_lim : Tendsto (fun m ↦ ∑ i ∈ Finset.range (m + 1), ε i) atTop (𝓝 (∑' i, ε i)) :=
    hε_sum.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
  have htail_lim : Tendsto (fun m ↦ ∑' i, ε (i + (m + 1))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun m ↦ (∑' i, ε i) - ∑ i ∈ Finset.range (m + 1), ε i) atTop (𝓝 0) := by
      have hc : Tendsto (fun _ : ℕ ↦ ∑' i, ε i) atTop (𝓝 (∑' i, ε i)) := tendsto_const_nhds
      simpa only [sub_self] using hc.sub hpart_lim
    refine hsub.congr fun m ↦ ?_
    have hsplit := hε_sum.sum_add_tsum_nat_add (m + 1)
    linarith
  have hV_shift : Tendsto (fun m ↦ V (m + 1)) atTop (𝓝 (⨅ m, W m)) := by
    have hdiff : Tendsto (fun m ↦ W m - ∑' i, ε (i + (m + 1))) atTop (𝓝 ((⨅ m, W m) - 0)) :=
      hW_lim.sub htail_lim
    rw [sub_zero] at hdiff
    refine hdiff.congr fun m ↦ ?_
    dsimp only [W]
    ring
  exact ⟨⨅ m, W m, (tendsto_add_atTop_iff_nat 1).mp hV_shift⟩

/-- Corollary (`main.tex:1212-1213`): consecutive differences `V k - V (k + 1)` converge to `0`. -/
theorem quasiFejer_tendsto_sub_succ {V ε : ℕ → ℝ}
    (hV0 : ∀ k ≥ 1, 0 ≤ V k)
    (hε0 : ∀ k ≥ 1, 0 ≤ ε k)
    (hε_sum : Summable ε)
    (hstep : ∀ k ≥ 1, V (k + 1) ≤ V k + ε k) :
    Tendsto (fun k ↦ V k - V (k + 1)) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := quasiFejer_tendsto hV0 hε0 hε_sum hstep
  have hshift : Tendsto (fun k ↦ V (k + 1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
  simpa only [sub_self] using hL.sub hshift

/-- Summability of squared dual step norms `‖u₁(k+1) - u₁ k‖² + ‖u₂(k+1) - u₂ k‖²` implies
that both step norms converge to `0` (`main.tex:1126-1143`). -/
theorem tendsto_norm_zero_of_summable_sq_add {m₁ m₂ : ℕ}
    (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁)) (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (hsum : Summable (fun k ↦ ‖u₁ (k + 1) - u₁ k‖ ^ 2 + ‖u₂ (k + 1) - u₂ k‖ ^ 2)) :
    Tendsto (fun k ↦ ‖u₁ (k + 1) - u₁ k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖u₂ (k + 1) - u₂ k‖) atTop (𝓝 0) := by
  have hzero := hsum.tendsto_atTop_zero
  have hsq1 : Tendsto (fun k ↦ ‖u₁ (k + 1) - u₁ k‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ ↦ sq_nonneg _) (fun k ↦ le_add_of_nonneg_right (sq_nonneg _))
  have hsq2 : Tendsto (fun k ↦ ‖u₂ (k + 1) - u₂ k‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ ↦ sq_nonneg _) (fun k ↦ le_add_of_nonneg_left (sq_nonneg _))
  have h1 : Tendsto (fun k ↦ ‖u₁ (k + 1) - u₁ k‖) atTop (𝓝 0) := by
    have hr := (Real.continuous_sqrt.tendsto 0).comp hsq1
    rw [Real.sqrt_zero] at hr
    refine hr.congr fun k ↦ ?_
    exact Real.sqrt_sq (norm_nonneg _)
  have h2 : Tendsto (fun k ↦ ‖u₂ (k + 1) - u₂ k‖) atTop (𝓝 0) := by
    have hr := (Real.continuous_sqrt.tendsto 0).comp hsq2
    rw [Real.sqrt_zero] at hr
    refine hr.congr fun k ↦ ?_
    exact Real.sqrt_sq (norm_nonneg _)
  exact ⟨h1, h2⟩

end QuasiFejer

end Papers.arxiv_2601_06977
