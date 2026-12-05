module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augustine L. Mahu, Benoît F. Sehba, Cecilia
   D. Williams, "On some inequalities for weighted products and ratios of the sine function",
   arXiv:2607.26092 (v1), https://arxiv.org/abs/2607.26092. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Papers.arxiv_2607_26092.Preliminaries
import Papers.arxiv_2607_26092.ReflectionMethod

/-!
# Two-Dimensional Weighted Sine Product and Ratio Bounds

This module formalizes Sections 4.1 and 4.2 of Mahu, Sehba, and Williams (`arXiv:2607.26092v1`),
specializing the reflection-substitution method to $n = 2$:

1. **Two-dimensional upper bounds** (`\label{cor:2d-upper}` and `\label{cor:2d-upper-best}`):
   for $\beta, \gamma > 0$ and $x, y \in (0, 1)$, setting
   $$U = \frac{\beta x + \gamma y}{\beta + \gamma}, \qquad
     V = \frac{\beta x + \gamma(1 - y)}{\beta + \gamma},$$
   we have $\sin^\beta(\pi x)\sin^\gamma(\pi y) \le \min\{\sin^{\beta+\gamma}(\pi U),
   \sin^{\beta+\gamma}(\pi V)\}$, with $\sin(\pi U) \ge \sin(\pi V) \iff (1 - 2y)(2x - 1) \ge 0$,
   explicit piecewise selection of the sharper upper bound, and equality characterization
   $y = 1/2$ or $x = 1/2$.
2. **Two-dimensional lower bounds** (`\label{cor:2d-lower}` and `\label{cor:2d-lower-best}`):
   for $\beta > \alpha > 0$ and $x, y \in (0, 1)$, setting
   $$U = \frac{\beta x - \alpha y}{\beta - \alpha}, \qquad
     V = \frac{\beta x - \alpha(1 - y)}{\beta - \alpha},$$
   whenever $U, V \in (0, 1)$ we have $\max\{\sin^{\beta-\alpha}(\pi U),
   \sin^{\beta-\alpha}(\pi V)\} \le \sin^\beta(\pi x) / \sin^\alpha(\pi y)$, with
   $\sin(\pi U) \ge \sin(\pi V) \iff (1 - 2y)(2x - 1) \le 0$, explicit piecewise selection of
   the sharper lower bound, and equality characterization $y = 1/2$ or $x = 1/2$.

## Main declarations

- `Papers.«arxiv-2607.26092».upperMean2D₀`, `Papers.«arxiv-2607.26092».upperMean2D₁`,
  `Papers.«arxiv-2607.26092».upperMean2D₀_def`, `Papers.«arxiv-2607.26092».upperMean2D₁_def`,
  `Papers.«arxiv-2607.26092».upperMean2D₀_mem_Ioo`,
  `Papers.«arxiv-2607.26092».upperMean2D₁_mem_Ioo`: two-dimensional upper reflection means.
- `Papers.«arxiv-2607.26092».sin_pi_rpow_mul_le_min_upperMean2D`,
  `Papers.«arxiv-2607.26092».sin_pi_upperMean2D₀_ge_iff`: two-dimensional upper bound and
  comparison equivalence (`\label{cor:2d-upper}`).
- `Papers.«arxiv-2607.26092».min_sin_pi_upperMean2D_eq_left`,
  `Papers.«arxiv-2607.26092».min_sin_pi_upperMean2D_eq_right`,
  `Papers.«arxiv-2607.26092».min_sin_pi_upperMean2D_eq_ite`,
  `Papers.«arxiv-2607.26092».sin_pi_upperMean2D_eq_iff`: sharp two-dimensional upper bound
  selection and equality cases (`\label{cor:2d-upper-best}`).
- `Papers.«arxiv-2607.26092».lowerMean2D₀`, `Papers.«arxiv-2607.26092».lowerMean2D₁`,
  `Papers.«arxiv-2607.26092».lowerMean2D₀_def`, `Papers.«arxiv-2607.26092».lowerMean2D₁_def`:
  two-dimensional lower reflection means.
- `Papers.«arxiv-2607.26092».max_sin_pi_lowerMean2D_le_div`,
  `Papers.«arxiv-2607.26092».sin_pi_lowerMean2D₀_ge_iff`: two-dimensional lower bound and
  comparison equivalence (`\label{cor:2d-lower}`).
- `Papers.«arxiv-2607.26092».max_sin_pi_lowerMean2D_eq_left`,
  `Papers.«arxiv-2607.26092».max_sin_pi_lowerMean2D_eq_right`,
  `Papers.«arxiv-2607.26092».max_sin_pi_lowerMean2D_eq_ite`,
  `Papers.«arxiv-2607.26092».sin_pi_lowerMean2D_eq_iff`: sharp two-dimensional lower bound
  selection and equality cases (`\label{cor:2d-lower-best}`).

## Source correspondence

- `\label{cor:2d-upper}` (`\eqref{eq:2d-upper}`): `sin_pi_rpow_mul_le_min_upperMean2D`,
  `sin_pi_upperMean2D₀_ge_iff`.
- `\label{cor:2d-upper-best}`: `min_sin_pi_upperMean2D_eq_left`,
  `min_sin_pi_upperMean2D_eq_right`, `min_sin_pi_upperMean2D_eq_ite`,
  `sin_pi_upperMean2D_eq_iff`.
- `\label{cor:2d-lower}` (`\eqref{eq:2d-lower}`): `max_sin_pi_lowerMean2D_le_div`,
  `sin_pi_lowerMean2D₀_ge_iff`.
- `\label{cor:2d-lower-best}`: `max_sin_pi_lowerMean2D_eq_left`,
  `max_sin_pi_lowerMean2D_eq_right`, `max_sin_pi_lowerMean2D_eq_ite`,
  `sin_pi_lowerMean2D_eq_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2607_26092

open Set
open scoped BigOperators

/-! ### Two-Dimensional Upper Bounds -/

section TwoDimUpper

/-- First two-dimensional upper reflection mean `U = (β * x + γ * y) / (β + γ)` (`E = ∅`). -/
noncomputable def upperMean2D₀ (β γ x y : ℝ) : ℝ :=
  (β * x + γ * y) / (β + γ)

/-- Second two-dimensional upper reflection mean `V = (β * x + γ * (1 - y)) / (β + γ)`
(`E = {2}`). -/
noncomputable def upperMean2D₁ (β γ x y : ℝ) : ℝ :=
  (β * x + γ * (1 - y)) / (β + γ)

/-- Definitional unfolding of `upperMean2D₀`. -/
theorem upperMean2D₀_def (β γ x y : ℝ) :
    upperMean2D₀ β γ x y = (β * x + γ * y) / (β + γ) := rfl

/-- Definitional unfolding of `upperMean2D₁`. -/
theorem upperMean2D₁_def (β γ x y : ℝ) :
    upperMean2D₁ β γ x y = (β * x + γ * (1 - y)) / (β + γ) := rfl

private lemma upperMean2D₀_eq_upperReflectionMean (β γ x y : ℝ) :
    upperMean2D₀ β γ x y = upperReflectionMean ![β, γ] ∅ ![x, y] := by
  rw [upperMean2D₀_def, upperReflectionMean_def, Fin.sum_univ_two, Fin.sum_univ_two]
  simp

private lemma upperMean2D₁_eq_upperReflectionMean (β γ x y : ℝ) :
    upperMean2D₁ β γ x y = upperReflectionMean ![β, γ] {1} ![x, y] := by
  rw [upperMean2D₁_def, upperReflectionMean_def, Fin.sum_univ_two, Fin.sum_univ_two]
  simp

/-- Automatic membership `U ∈ (0, 1)` for `β, γ > 0` and `x, y ∈ (0, 1)`. -/
theorem upperMean2D₀_mem_Ioo {β γ x y : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    upperMean2D₀ β γ x y ∈ Ioo 0 1 := by
  rw [upperMean2D₀_eq_upperReflectionMean]
  refine upperReflectionMean_mem_Ioo (by omega) ?_ ∅ ?_
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption

/-- Automatic membership `V ∈ (0, 1)` for `β, γ > 0` and `x, y ∈ (0, 1)`. -/
theorem upperMean2D₁_mem_Ioo {β γ x y : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    upperMean2D₁ β γ x y ∈ Ioo 0 1 := by
  rw [upperMean2D₁_eq_upperReflectionMean]
  refine upperReflectionMean_mem_Ioo (by omega) ?_ {1} ?_
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption

/-- **Two-dimensional upper bound inequality** (`\label{cor:2d-upper}`, `\eqref{eq:2d-upper}`):
for `β, γ > 0` and `x, y ∈ (0, 1)` with `U, V ∈ (0, 1)`,
`sin(π * x) ^ β * sin(π * y) ^ γ ≤ min (sin(π * U) ^ (β + γ)) (sin(π * V) ^ (β + γ))`. -/
theorem sin_pi_rpow_mul_le_min_upperMean2D {β γ x y : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1)
    (hU : upperMean2D₀ β γ x y ∈ Ioo 0 1) (hV : upperMean2D₁ β γ x y ∈ Ioo 0 1) :
    Real.sin (Real.pi * x) ^ β * Real.sin (Real.pi * y) ^ γ ≤
      min (Real.sin (Real.pi * upperMean2D₀ β γ x y) ^ (β + γ))
        (Real.sin (Real.pi * upperMean2D₁ β γ x y) ^ (β + γ)) := by
  have hα : ∀ i : Fin 2, 0 < (![β, γ] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> assumption
  have hx' : ∀ i : Fin 2, (![x, y] : Fin 2 → ℝ) i ∈ Ioo 0 1 := by
    intro i; fin_cases i <;> assumption
  have h0 := prod_sin_pi_rpow_le_upperReflectionMean hα hx' ∅
    (by rwa [← upperMean2D₀_eq_upperReflectionMean])
  have h1 := prod_sin_pi_rpow_le_upperReflectionMean hα hx' {1}
    (by rwa [← upperMean2D₁_eq_upperReflectionMean])
  rw [Fin.prod_univ_two, Fin.sum_univ_two, ← upperMean2D₀_eq_upperReflectionMean] at h0
  rw [Fin.prod_univ_two, Fin.sum_univ_two, ← upperMean2D₁_eq_upperReflectionMean] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  exact le_min h0 h1

/-- **Two-dimensional upper bound comparison** (`\label{cor:2d-upper}`):
for `β, γ > 0` and `x, y ∈ (0, 1)` with `U, V ∈ (0, 1)`,
`sin(π * U) ≥ sin(π * V) ↔ (1 - 2 * y) * (2 * x - 1) ≥ 0`. -/
theorem sin_pi_upperMean2D₀_ge_iff {β γ x y : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hU : upperMean2D₀ β γ x y ∈ Ioo 0 1) (hV : upperMean2D₁ β γ x y ∈ Ioo 0 1) :
    Real.sin (Real.pi * upperMean2D₀ β γ x y) ≥ Real.sin (Real.pi * upperMean2D₁ β γ x y) ↔
      (1 - 2 * y) * (2 * x - 1) ≥ 0 := by
  have h1 : Real.pi * upperMean2D₀ β γ x y = Real.pi * upperMean2D₀ β γ x y / 1 := by ring
  have h2 : Real.pi * upperMean2D₁ β γ x y = Real.pi * upperMean2D₁ β γ x y / 1 := by ring
  rw [h1, h2, sin_pi_div_ge_iff zero_lt_one hU hV]
  have hsum : 0 < β + γ := add_pos hβ hγ
  have hprod :
      (upperMean2D₀ β γ x y - upperMean2D₁ β γ x y) *
          (upperMean2D₀ β γ x y + upperMean2D₁ β γ x y - 1) =
        -((β * γ / (β + γ) ^ 2) * ((1 - 2 * y) * (2 * x - 1))) := by
    rw [upperMean2D₀_def, upperMean2D₁_def]
    field_simp [hsum.ne']
    ring
  rw [hprod]
  have hc : 0 < β * γ / (β + γ) ^ 2 := div_pos (mul_pos hβ hγ) (sq_pos_of_pos hsum)
  constructor
  · intro hle
    have hnonneg : 0 ≤ (β * γ / (β + γ) ^ 2) * ((1 - 2 * y) * (2 * x - 1)) := by linarith
    exact nonneg_of_mul_nonneg_right hnonneg hc
  · intro hge
    have hnonneg : 0 ≤ (β * γ / (β + γ) ^ 2) * ((1 - 2 * y) * (2 * x - 1)) :=
      mul_nonneg hc.le hge
    linarith

/-- Sharpest two-dimensional upper bound when `(1 - 2 * y) * (2 * x - 1) ≤ 0`
(`\label{cor:2d-upper-best}`). -/
theorem min_sin_pi_upperMean2D_eq_left {β γ x y : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hU : upperMean2D₀ β γ x y ∈ Ioo 0 1) (hV : upperMean2D₁ β γ x y ∈ Ioo 0 1)
    (hcond : (1 - 2 * y) * (2 * x - 1) ≤ 0) :
    min (Real.sin (Real.pi * upperMean2D₀ β γ x y) ^ (β + γ))
        (Real.sin (Real.pi * upperMean2D₁ β γ x y) ^ (β + γ)) =
      Real.sin (Real.pi * upperMean2D₀ β γ x y) ^ (β + γ) := by
  have hrev :
      Real.sin (Real.pi * upperMean2D₁ β γ x y) ≥ Real.sin (Real.pi * upperMean2D₀ β γ x y) := by
    have h1 : Real.pi * upperMean2D₁ β γ x y = Real.pi * upperMean2D₁ β γ x y / 1 := by ring
    have h2 : Real.pi * upperMean2D₀ β γ x y = Real.pi * upperMean2D₀ β γ x y / 1 := by ring
    rw [h1, h2, sin_pi_div_ge_iff zero_lt_one hV hU]
    have hsum : 0 < β + γ := add_pos hβ hγ
    have hprod :
        (upperMean2D₁ β γ x y - upperMean2D₀ β γ x y) *
            (upperMean2D₁ β γ x y + upperMean2D₀ β γ x y - 1) =
          (β * γ / (β + γ) ^ 2) * ((1 - 2 * y) * (2 * x - 1)) := by
      rw [upperMean2D₀_def, upperMean2D₁_def]
      field_simp [hsum.ne']
      ring
    rw [hprod]
    exact mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (mul_nonneg hβ.le hγ.le) (sq_nonneg _)) hcond
  have hsinU_nonneg : 0 ≤ Real.sin (Real.pi * upperMean2D₀ β γ x y) :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hU.1)
      (mul_lt_of_lt_one_right Real.pi_pos hU.2)).le
  exact min_eq_left (Real.rpow_le_rpow hsinU_nonneg hrev (add_pos hβ hγ).le)

/-- Sharpest two-dimensional upper bound when `(1 - 2 * y) * (2 * x - 1) ≥ 0`
(`\label{cor:2d-upper-best}`). -/
theorem min_sin_pi_upperMean2D_eq_right {β γ x y : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hU : upperMean2D₀ β γ x y ∈ Ioo 0 1) (hV : upperMean2D₁ β γ x y ∈ Ioo 0 1)
    (hcond : (1 - 2 * y) * (2 * x - 1) ≥ 0) :
    min (Real.sin (Real.pi * upperMean2D₀ β γ x y) ^ (β + γ))
        (Real.sin (Real.pi * upperMean2D₁ β γ x y) ^ (β + γ)) =
      Real.sin (Real.pi * upperMean2D₁ β γ x y) ^ (β + γ) := by
  have hge := (sin_pi_upperMean2D₀_ge_iff hβ hγ hU hV).mpr hcond
  have hsinV_nonneg : 0 ≤ Real.sin (Real.pi * upperMean2D₁ β γ x y) :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hV.1)
      (mul_lt_of_lt_one_right Real.pi_pos hV.2)).le
  exact min_eq_right (Real.rpow_le_rpow hsinV_nonneg hge (add_pos hβ hγ).le)

/-- Piecewise formula for the sharpest two-dimensional upper bound (`\label{cor:2d-upper-best}`). -/
theorem min_sin_pi_upperMean2D_eq_ite {β γ x y : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hU : upperMean2D₀ β γ x y ∈ Ioo 0 1) (hV : upperMean2D₁ β γ x y ∈ Ioo 0 1) :
    min (Real.sin (Real.pi * upperMean2D₀ β γ x y) ^ (β + γ))
        (Real.sin (Real.pi * upperMean2D₁ β γ x y) ^ (β + γ)) =
      if (1 - 2 * y) * (2 * x - 1) ≤ 0 then
        Real.sin (Real.pi * upperMean2D₀ β γ x y) ^ (β + γ)
      else
        Real.sin (Real.pi * upperMean2D₁ β γ x y) ^ (β + γ) := by
  split_ifs with h
  · exact min_sin_pi_upperMean2D_eq_left hβ hγ hU hV h
  · push Not at h
    exact min_sin_pi_upperMean2D_eq_right hβ hγ hU hV h.le

/-- Equality characterization between the two 2D upper bounds (`\label{cor:2d-upper-best}`):
`sin(π * U) = sin(π * V)` if and only if `y = 1 / 2` (where `U = V`) or `x = 1 / 2`
(where `U = 1 - V`). -/
theorem sin_pi_upperMean2D_eq_iff {β γ x y : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hU : upperMean2D₀ β γ x y ∈ Ioo 0 1) (hV : upperMean2D₁ β γ x y ∈ Ioo 0 1) :
    Real.sin (Real.pi * upperMean2D₀ β γ x y) = Real.sin (Real.pi * upperMean2D₁ β γ x y) ↔
      y = 1 / 2 ∨ x = 1 / 2 := by
  have h1 : Real.pi * upperMean2D₀ β γ x y = Real.pi * upperMean2D₀ β γ x y / 1 := by ring
  have h2 : Real.pi * upperMean2D₁ β γ x y = Real.pi * upperMean2D₁ β γ x y / 1 := by ring
  rw [h1, h2, sin_pi_div_eq_iff zero_lt_one hU hV]
  have hsum : 0 < β + γ := add_pos hβ hγ
  constructor
  · rintro (heq | hsum1)
    · left
      rw [upperMean2D₀_def, upperMean2D₁_def, div_eq_div_iff hsum.ne' hsum.ne'] at heq
      have heq' := mul_right_cancel₀ hsum.ne' heq
      have hγ_eq : γ * (2 * y - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hγ_eq with hγ0 | hy0
      · linarith
      · linarith
    · right
      rw [upperMean2D₀_def, upperMean2D₁_def] at hsum1
      have hnum : (β * x + γ * y) + (β * x + γ * (1 - y)) = β + γ := by
        rw [← add_div, div_eq_one_iff_eq hsum.ne'] at hsum1
        exact hsum1
      have hβ_eq : β * (2 * x - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hβ_eq with hβ0 | hx0
      · linarith
      · linarith
  · rintro (rfl | rfl)
    · left
      rw [upperMean2D₀_def, upperMean2D₁_def]
      ring
    · right
      rw [upperMean2D₀_def, upperMean2D₁_def]
      field_simp [hsum.ne']
      ring

end TwoDimUpper

/-! ### Two-Dimensional Lower Bounds -/

section TwoDimLower

/-- First two-dimensional lower reflection mean `U = (β * x - α * y) / (β - α)`
(`(E, F) = (∅, ∅)`). -/
noncomputable def lowerMean2D₀ (β α x y : ℝ) : ℝ :=
  (β * x - α * y) / (β - α)

/-- Second two-dimensional lower reflection mean `V = (β * x - α * (1 - y)) / (β - α)`
(`(E, F) = (∅, {2})`). -/
noncomputable def lowerMean2D₁ (β α x y : ℝ) : ℝ :=
  (β * x - α * (1 - y)) / (β - α)

/-- Definitional unfolding of `lowerMean2D₀`. -/
theorem lowerMean2D₀_def (β α x y : ℝ) :
    lowerMean2D₀ β α x y = (β * x - α * y) / (β - α) := rfl

/-- Definitional unfolding of `lowerMean2D₁`. -/
theorem lowerMean2D₁_def (β α x y : ℝ) :
    lowerMean2D₁ β α x y = (β * x - α * (1 - y)) / (β - α) := rfl

private lemma lowerMean2D₀_eq_lowerReflectionMean (β α x y : ℝ) :
    lowerMean2D₀ β α x y = lowerReflectionMean ![β, α] 1 ∅ ∅ ![x, y] := by
  rw [lowerMean2D₀_def, lowerReflectionMean_def, lowerExcessWeight_def,
    numIndices_one_eq_singleton (by omega), denIndices_one_eq_erase (by omega)]
  have herase : (Finset.univ : Finset (Fin 2)).erase ⟨0, by omega⟩ = {1} := by
    ext i; fin_cases i <;> simp
  rw [herase]
  simp

private lemma lowerMean2D₁_eq_lowerReflectionMean (β α x y : ℝ) :
    lowerMean2D₁ β α x y = lowerReflectionMean ![β, α] 1 ∅ {1} ![x, y] := by
  rw [lowerMean2D₁_def, lowerReflectionMean_def, lowerExcessWeight_def,
    numIndices_one_eq_singleton (by omega), denIndices_one_eq_erase (by omega)]
  have herase : (Finset.univ : Finset (Fin 2)).erase ⟨0, by omega⟩ = {1} := by
    ext i; fin_cases i <;> simp
  rw [herase]
  simp [selectedAngle_def]

/-- **Two-dimensional lower bound inequality** (`\label{cor:2d-lower}`, `\eqref{eq:2d-lower}`):
for `β > α > 0` and `x, y ∈ (0, 1)` with `U, V ∈ (0, 1)`,
`max (sin(π * U) ^ (β - α)) (sin(π * V) ^ (β - α)) ≤ sin(π * x) ^ β / sin(π * y) ^ α`. -/
theorem max_sin_pi_lowerMean2D_le_div {β α x y : ℝ} (hα : 0 < α) (hβα : α < β)
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1)
    (hU : lowerMean2D₀ β α x y ∈ Ioo 0 1) (hV : lowerMean2D₁ β α x y ∈ Ioo 0 1) :
    max (Real.sin (Real.pi * lowerMean2D₀ β α x y) ^ (β - α))
        (Real.sin (Real.pi * lowerMean2D₁ β α x y) ^ (β - α)) ≤
      Real.sin (Real.pi * x) ^ β / Real.sin (Real.pi * y) ^ α := by
  have hw : ∀ i : Fin 2, 0 < (![β, α] : Fin 2 → ℝ) i := by
    intro i; fin_cases i
    · exact hα.trans hβα
    · exact hα
  have hx' : ∀ i : Fin 2, (![x, y] : Fin 2 → ℝ) i ∈ Ioo 0 1 := by
    intro i; fin_cases i <;> assumption
  have herase : (Finset.univ : Finset (Fin 2)).erase ⟨0, by omega⟩ = {1} := by
    ext i; fin_cases i <;> simp
  have hexcess : lowerExcessWeight ![β, α] 1 = β - α := by
    rw [lowerExcessWeight_def, numIndices_one_eq_singleton (by omega),
      denIndices_one_eq_erase (by omega), herase]
    simp
  have hexcess_pos : 0 < lowerExcessWeight ![β, α] 1 := by
    rw [hexcess]; exact sub_pos.mpr hβα
  have h0 := lowerReflectionMean_rpow_le_div_prod_sin_pi (by omega) hw hexcess_pos hx'
    (by rwa [← lowerMean2D₀_eq_lowerReflectionMean])
  have h1 := lowerReflectionMean_rpow_le_div_prod_sin_pi (by omega) hw hexcess_pos hx'
    (by rwa [← lowerMean2D₁_eq_lowerReflectionMean])
  rw [← lowerMean2D₀_eq_lowerReflectionMean, hexcess, numIndices_one_eq_singleton (by omega),
    denIndices_one_eq_erase (by omega), herase, Finset.prod_singleton, Finset.prod_singleton] at h0
  rw [← lowerMean2D₁_eq_lowerReflectionMean, hexcess, numIndices_one_eq_singleton (by omega),
    denIndices_one_eq_erase (by omega), herase, Finset.prod_singleton, Finset.prod_singleton] at h1
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  exact max_le h0 h1

/-- **Two-dimensional lower bound comparison** (`\label{cor:2d-lower}`):
for `β > α > 0` and `U, V ∈ (0, 1)`,
`sin(π * U) ≥ sin(π * V) ↔ (1 - 2 * y) * (2 * x - 1) ≤ 0`. -/
theorem sin_pi_lowerMean2D₀_ge_iff {β α x y : ℝ} (hα : 0 < α) (hβα : α < β)
    (hU : lowerMean2D₀ β α x y ∈ Ioo 0 1) (hV : lowerMean2D₁ β α x y ∈ Ioo 0 1) :
    Real.sin (Real.pi * lowerMean2D₀ β α x y) ≥ Real.sin (Real.pi * lowerMean2D₁ β α x y) ↔
      (1 - 2 * y) * (2 * x - 1) ≤ 0 := by
  have h1 : Real.pi * lowerMean2D₀ β α x y = Real.pi * lowerMean2D₀ β α x y / 1 := by ring
  have h2 : Real.pi * lowerMean2D₁ β α x y = Real.pi * lowerMean2D₁ β α x y / 1 := by ring
  rw [h1, h2, sin_pi_div_ge_iff zero_lt_one hU hV]
  have hdiff : 0 < β - α := sub_pos.mpr hβα
  have hβ : 0 < β := hα.trans hβα
  have hprod :
      (lowerMean2D₀ β α x y - lowerMean2D₁ β α x y) *
          (lowerMean2D₀ β α x y + lowerMean2D₁ β α x y - 1) =
        (α * β / (β - α) ^ 2) * ((1 - 2 * y) * (2 * x - 1)) := by
    rw [lowerMean2D₀_def, lowerMean2D₁_def]
    field_simp [hdiff.ne']
    ring
  rw [hprod]
  have hc : 0 < α * β / (β - α) ^ 2 := div_pos (mul_pos hα hβ) (sq_pos_of_pos hdiff)
  constructor
  · intro hle
    by_contra! hpos
    linarith [mul_pos hc hpos]
  · intro hle
    exact mul_nonpos_of_nonneg_of_nonpos hc.le hle

/-- Sharpest two-dimensional lower bound when `(1 - 2 * y) * (2 * x - 1) ≤ 0`
(`\label{cor:2d-lower-best}`). -/
theorem max_sin_pi_lowerMean2D_eq_left {β α x y : ℝ} (hα : 0 < α) (hβα : α < β)
    (hU : lowerMean2D₀ β α x y ∈ Ioo 0 1) (hV : lowerMean2D₁ β α x y ∈ Ioo 0 1)
    (hcond : (1 - 2 * y) * (2 * x - 1) ≤ 0) :
    max (Real.sin (Real.pi * lowerMean2D₀ β α x y) ^ (β - α))
        (Real.sin (Real.pi * lowerMean2D₁ β α x y) ^ (β - α)) =
      Real.sin (Real.pi * lowerMean2D₀ β α x y) ^ (β - α) := by
  have hge := (sin_pi_lowerMean2D₀_ge_iff hα hβα hU hV).mpr hcond
  have hsinV_nonneg : 0 ≤ Real.sin (Real.pi * lowerMean2D₁ β α x y) :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hV.1)
      (mul_lt_of_lt_one_right Real.pi_pos hV.2)).le
  exact max_eq_left (Real.rpow_le_rpow hsinV_nonneg hge (sub_pos.mpr hβα).le)

/-- Sharpest two-dimensional lower bound when `(1 - 2 * y) * (2 * x - 1) ≥ 0`
(`\label{cor:2d-lower-best}`). -/
theorem max_sin_pi_lowerMean2D_eq_right {β α x y : ℝ} (hα : 0 < α) (hβα : α < β)
    (hU : lowerMean2D₀ β α x y ∈ Ioo 0 1) (hV : lowerMean2D₁ β α x y ∈ Ioo 0 1)
    (hcond : (1 - 2 * y) * (2 * x - 1) ≥ 0) :
    max (Real.sin (Real.pi * lowerMean2D₀ β α x y) ^ (β - α))
        (Real.sin (Real.pi * lowerMean2D₁ β α x y) ^ (β - α)) =
      Real.sin (Real.pi * lowerMean2D₁ β α x y) ^ (β - α) := by
  have hrev :
      Real.sin (Real.pi * lowerMean2D₁ β α x y) ≥ Real.sin (Real.pi * lowerMean2D₀ β α x y) := by
    have h1 : Real.pi * lowerMean2D₁ β α x y = Real.pi * lowerMean2D₁ β α x y / 1 := by ring
    have h2 : Real.pi * lowerMean2D₀ β α x y = Real.pi * lowerMean2D₀ β α x y / 1 := by ring
    rw [h1, h2, sin_pi_div_ge_iff zero_lt_one hV hU]
    have hdiff : 0 < β - α := sub_pos.mpr hβα
    have hβ : 0 < β := hα.trans hβα
    have hprod :
        (lowerMean2D₁ β α x y - lowerMean2D₀ β α x y) *
            (lowerMean2D₁ β α x y + lowerMean2D₀ β α x y - 1) =
          -((α * β / (β - α) ^ 2) * ((1 - 2 * y) * (2 * x - 1))) := by
      rw [lowerMean2D₀_def, lowerMean2D₁_def]
      field_simp [hdiff.ne']
      ring
    rw [hprod]
    have hc : 0 ≤ α * β / (β - α) ^ 2 := div_nonneg (mul_nonneg hα.le hβ.le) (sq_nonneg _)
    have hnonneg : 0 ≤ (α * β / (β - α) ^ 2) * ((1 - 2 * y) * (2 * x - 1)) :=
      mul_nonneg hc hcond
    linarith
  have hsinU_nonneg : 0 ≤ Real.sin (Real.pi * lowerMean2D₀ β α x y) :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hU.1)
      (mul_lt_of_lt_one_right Real.pi_pos hU.2)).le
  exact max_eq_right (Real.rpow_le_rpow hsinU_nonneg hrev (sub_pos.mpr hβα).le)

/-- Piecewise formula for the sharpest two-dimensional lower bound (`\label{cor:2d-lower-best}`). -/
theorem max_sin_pi_lowerMean2D_eq_ite {β α x y : ℝ} (hα : 0 < α) (hβα : α < β)
    (hU : lowerMean2D₀ β α x y ∈ Ioo 0 1) (hV : lowerMean2D₁ β α x y ∈ Ioo 0 1) :
    max (Real.sin (Real.pi * lowerMean2D₀ β α x y) ^ (β - α))
        (Real.sin (Real.pi * lowerMean2D₁ β α x y) ^ (β - α)) =
      if (1 - 2 * y) * (2 * x - 1) ≤ 0 then
        Real.sin (Real.pi * lowerMean2D₀ β α x y) ^ (β - α)
      else
        Real.sin (Real.pi * lowerMean2D₁ β α x y) ^ (β - α) := by
  split_ifs with h
  · exact max_sin_pi_lowerMean2D_eq_left hα hβα hU hV h
  · push Not at h
    exact max_sin_pi_lowerMean2D_eq_right hα hβα hU hV h.le

/-- Equality characterization between the two 2D lower bounds (`\label{cor:2d-lower-best}`):
`sin(π * U) = sin(π * V)` if and only if `y = 1 / 2` or `x = 1 / 2`. -/
theorem sin_pi_lowerMean2D_eq_iff {β α x y : ℝ} (hα : 0 < α) (hβα : α < β)
    (hU : lowerMean2D₀ β α x y ∈ Ioo 0 1) (hV : lowerMean2D₁ β α x y ∈ Ioo 0 1) :
    Real.sin (Real.pi * lowerMean2D₀ β α x y) = Real.sin (Real.pi * lowerMean2D₁ β α x y) ↔
      y = 1 / 2 ∨ x = 1 / 2 := by
  have h1 : Real.pi * lowerMean2D₀ β α x y = Real.pi * lowerMean2D₀ β α x y / 1 := by ring
  have h2 : Real.pi * lowerMean2D₁ β α x y = Real.pi * lowerMean2D₁ β α x y / 1 := by ring
  rw [h1, h2, sin_pi_div_eq_iff zero_lt_one hU hV]
  have hdiff : 0 < β - α := sub_pos.mpr hβα
  have hβ : 0 < β := hα.trans hβα
  constructor
  · rintro (heq | hsum1)
    · left
      rw [lowerMean2D₀_def, lowerMean2D₁_def, div_eq_div_iff hdiff.ne' hdiff.ne'] at heq
      have heq' := mul_right_cancel₀ hdiff.ne' heq
      have hα_eq : α * (2 * y - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hα_eq with hα0 | hy0
      · linarith
      · linarith
    · right
      rw [lowerMean2D₀_def, lowerMean2D₁_def] at hsum1
      have hnum : (β * x - α * y) + (β * x - α * (1 - y)) = β - α := by
        rw [← add_div, div_eq_one_iff_eq hdiff.ne'] at hsum1
        exact hsum1
      have hβ_eq : β * (2 * x - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hβ_eq with hβ0 | hx0
      · linarith
      · linarith
  · rintro (rfl | rfl)
    · left
      rw [lowerMean2D₀_def, lowerMean2D₁_def]
      ring
    · right
      rw [lowerMean2D₀_def, lowerMean2D₁_def]
      field_simp [hdiff.ne']
      ring

end TwoDimLower

end Papers.arxiv_2607_26092
