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
# Three-Dimensional Weighted Sine Product Upper Bounds

This module formalizes Section 4.3.1 of Mahu, Sehba, and Williams (`arXiv:2607.26092v1`),
specializing the reflection-substitution upper bound to $n = 3$ with positive weights
$\beta, \gamma, \delta > 0$ ($\alpha = \beta + \gamma + \delta$) and angles $x, y, z \in (0, 1)$:

1. **Three-dimensional upper reflection means and four-candidate bound** (`\label{cor:3d-upper}`):
   for the four reflection sets $E \in \{\emptyset, \{3\}, \{2\}, \{1\}\}$ representing the
   $2^{3-1} = 4$ complementary pairs,
   $$\sin^\beta(\pi x)\sin^\gamma(\pi y)\sin^\delta(\pi z) \le
     \min\{\sin^\alpha(\pi U_{00}), \sin^\alpha(\pi U_{01}),
       \sin^\alpha(\pi U_{10}), \sin^\alpha(\pi U_{11})\}.$$
2. **Pairwise dominance criteria** (`\label{lem:3d-upper-compare}`): exact sign-condition
   equivalences comparing $\sin(\pi U_{ab})$ and $\sin(\pi U_{cd})$ for all $\binom{4}{2} = 6$
   pairs.
3. **Closed-form piecewise best upper bound** (`\label{thm:3d-upper-best}`): mutually exclusive
   and exhaustive characterization of which of the four candidates attains the minimum.

## Main declarations

- `Papers.«arxiv-2607.26092».upperMean3D₀₀`, `Papers.«arxiv-2607.26092».upperMean3D₀₁`,
  `Papers.«arxiv-2607.26092».upperMean3D₁₀`, `Papers.«arxiv-2607.26092».upperMean3D₁₁`,
  `Papers.«arxiv-2607.26092».upperMean3D₀₀_def`, `Papers.«arxiv-2607.26092».upperMean3D₀₁_def`,
  `Papers.«arxiv-2607.26092».upperMean3D₁₀_def`, `Papers.«arxiv-2607.26092».upperMean3D₁₁_def`:
  three-dimensional upper reflection means.
- `Papers.«arxiv-2607.26092».prod_sin_pi_3d_le_min`: four-candidate three-dimensional upper
  bound (`\label{cor:3d-upper}`).
- `Papers.«arxiv-2607.26092».sin_pi_upperMean3D₀₀_ge_₀₁_iff`,
  `Papers.«arxiv-2607.26092».sin_pi_upperMean3D₀₀_ge_₁₀_iff`,
  `Papers.«arxiv-2607.26092».sin_pi_upperMean3D₀₀_ge_₁₁_iff`,
  `Papers.«arxiv-2607.26092».sin_pi_upperMean3D₀₁_ge_₁₁_iff`,
  `Papers.«arxiv-2607.26092».sin_pi_upperMean3D₁₀_ge_₁₁_iff`,
  `Papers.«arxiv-2607.26092».sin_pi_upperMean3D₀₁_ge_₁₀_iff`: six pairwise sine comparisons
  (`\label{lem:3d-upper-compare}`).
- `Papers.«arxiv-2607.26092».min_sin_pi_3d_upper_eq_₀₀`,
  `Papers.«arxiv-2607.26092».min_sin_pi_3d_upper_eq_₀₁`,
  `Papers.«arxiv-2607.26092».min_sin_pi_3d_upper_eq_₁₀`,
  `Papers.«arxiv-2607.26092».min_sin_pi_3d_upper_eq_₁₁`,
  `Papers.«arxiv-2607.26092».min_sin_pi_3d_upper_eq_ite`,
  `Papers.«arxiv-2607.26092».threeDimUpper_cases_exhaustive`: closed-form best
  three-dimensional upper bound (`\label{thm:3d-upper-best}`).

## Source correspondence

- `\label{cor:3d-upper}`: `prod_sin_pi_3d_le_min`.
- `\label{lem:3d-upper-compare}`: `sin_pi_upperMean3D₀₀_ge_₀₁_iff`,
  `sin_pi_upperMean3D₀₀_ge_₁₀_iff`, `sin_pi_upperMean3D₀₀_ge_₁₁_iff`,
  `sin_pi_upperMean3D₀₁_ge_₁₁_iff`, `sin_pi_upperMean3D₁₀_ge_₁₁_iff`,
  `sin_pi_upperMean3D₀₁_ge_₁₀_iff`.
- `\label{thm:3d-upper-best}`: `min_sin_pi_3d_upper_eq_₀₀`, `min_sin_pi_3d_upper_eq_₀₁`,
  `min_sin_pi_3d_upper_eq_₁₀`, `min_sin_pi_3d_upper_eq_₁₁`, `min_sin_pi_3d_upper_eq_ite`,
  `threeDimUpper_cases_exhaustive`.
-/

@[expose] public section

namespace Papers.arxiv_2607_26092

open Set
open scoped BigOperators

section ThreeDimUpper

/-- Three-dimensional upper reflection mean `U₀₀ = (β * x + γ * y + δ * z) / (β + γ + δ)`
(`E = ∅`). -/
noncomputable def upperMean3D₀₀ (β γ δ x y z : ℝ) : ℝ :=
  (β * x + γ * y + δ * z) / (β + γ + δ)

/-- Three-dimensional upper reflection mean `U₀₁ = (β * x + γ * y + δ * (1 - z)) / (β + γ + δ)`
(`E = {3}`). -/
noncomputable def upperMean3D₀₁ (β γ δ x y z : ℝ) : ℝ :=
  (β * x + γ * y + δ * (1 - z)) / (β + γ + δ)

/-- Three-dimensional upper reflection mean `U₁₀ = (β * x + γ * (1 - y) + δ * z) / (β + γ + δ)`
(`E = {2}`). -/
noncomputable def upperMean3D₁₀ (β γ δ x y z : ℝ) : ℝ :=
  (β * x + γ * (1 - y) + δ * z) / (β + γ + δ)

/-- Three-dimensional upper reflection mean `U₁₁ = (β * (1 - x) + γ * y + δ * z) / (β + γ + δ)`
(`E = {1}`). -/
noncomputable def upperMean3D₁₁ (β γ δ x y z : ℝ) : ℝ :=
  (β * (1 - x) + γ * y + δ * z) / (β + γ + δ)

/-- Definitional unfolding of `upperMean3D₀₀`. -/
theorem upperMean3D₀₀_def (β γ δ x y z : ℝ) :
    upperMean3D₀₀ β γ δ x y z = (β * x + γ * y + δ * z) / (β + γ + δ) := rfl

/-- Definitional unfolding of `upperMean3D₀₁`. -/
theorem upperMean3D₀₁_def (β γ δ x y z : ℝ) :
    upperMean3D₀₁ β γ δ x y z = (β * x + γ * y + δ * (1 - z)) / (β + γ + δ) := rfl

/-- Definitional unfolding of `upperMean3D₁₀`. -/
theorem upperMean3D₁₀_def (β γ δ x y z : ℝ) :
    upperMean3D₁₀ β γ δ x y z = (β * x + γ * (1 - y) + δ * z) / (β + γ + δ) := rfl

/-- Definitional unfolding of `upperMean3D₁₁`. -/
theorem upperMean3D₁₁_def (β γ δ x y z : ℝ) :
    upperMean3D₁₁ β γ δ x y z = (β * (1 - x) + γ * y + δ * z) / (β + γ + δ) := rfl

private lemma upperMean3D₀₀_eq_upperReflectionMean (β γ δ x y z : ℝ) :
    upperMean3D₀₀ β γ δ x y z = upperReflectionMean ![β, γ, δ] ∅ ![x, y, z] := by
  rw [upperMean3D₀₀_def, upperReflectionMean_def, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [add_assoc]

private lemma upperMean3D₀₁_eq_upperReflectionMean (β γ δ x y z : ℝ) :
    upperMean3D₀₁ β γ δ x y z = upperReflectionMean ![β, γ, δ] {2} ![x, y, z] := by
  rw [upperMean3D₀₁_def, upperReflectionMean_def, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [add_assoc]

private lemma upperMean3D₁₀_eq_upperReflectionMean (β γ δ x y z : ℝ) :
    upperMean3D₁₀ β γ δ x y z = upperReflectionMean ![β, γ, δ] {1} ![x, y, z] := by
  rw [upperMean3D₁₀_def, upperReflectionMean_def, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [add_assoc]

private lemma upperMean3D₁₁_eq_upperReflectionMean (β γ δ x y z : ℝ) :
    upperMean3D₁₁ β γ δ x y z = upperReflectionMean ![β, γ, δ] {0} ![x, y, z] := by
  rw [upperMean3D₁₁_def, upperReflectionMean_def, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [add_assoc]

/-- Automatic membership `U₀₀ ∈ (0, 1)` for `β, γ, δ > 0` and `x, y, z ∈ (0, 1)`. -/
theorem upperMean3D₀₀_mem_Ioo {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (hz : z ∈ Ioo 0 1) :
    upperMean3D₀₀ β γ δ x y z ∈ Ioo 0 1 := by
  rw [upperMean3D₀₀_eq_upperReflectionMean]
  refine upperReflectionMean_mem_Ioo (by omega) ?_ ∅ ?_
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption

/-- Automatic membership `U₀₁ ∈ (0, 1)` for `β, γ, δ > 0` and `x, y, z ∈ (0, 1)`. -/
theorem upperMean3D₀₁_mem_Ioo {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (hz : z ∈ Ioo 0 1) :
    upperMean3D₀₁ β γ δ x y z ∈ Ioo 0 1 := by
  rw [upperMean3D₀₁_eq_upperReflectionMean]
  refine upperReflectionMean_mem_Ioo (by omega) ?_ {2} ?_
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption

/-- Automatic membership `U₁₀ ∈ (0, 1)` for `β, γ, δ > 0` and `x, y, z ∈ (0, 1)`. -/
theorem upperMean3D₁₀_mem_Ioo {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (hz : z ∈ Ioo 0 1) :
    upperMean3D₁₀ β γ δ x y z ∈ Ioo 0 1 := by
  rw [upperMean3D₁₀_eq_upperReflectionMean]
  refine upperReflectionMean_mem_Ioo (by omega) ?_ {1} ?_
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption

/-- Automatic membership `U₁₁ ∈ (0, 1)` for `β, γ, δ > 0` and `x, y, z ∈ (0, 1)`. -/
theorem upperMean3D₁₁_mem_Ioo {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (hz : z ∈ Ioo 0 1) :
    upperMean3D₁₁ β γ δ x y z ∈ Ioo 0 1 := by
  rw [upperMean3D₁₁_eq_upperReflectionMean]
  refine upperReflectionMean_mem_Ioo (by omega) ?_ {0} ?_
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption

/-- **Three-dimensional upper bound corollary** (`\label{cor:3d-upper}`):
for `β, γ, δ > 0` and `x, y, z ∈ (0, 1)` with `U₀₀, U₀₁, U₁₀, U₁₁ ∈ (0, 1)`,
`sin(π * x) ^ β * sin(π * y) ^ γ * sin(π * z) ^ δ ≤ min {sin(π * U_ab) ^ (β + γ + δ)}`. -/
theorem prod_sin_pi_3d_le_min {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (hz : z ∈ Ioo 0 1)
    (h₀₀ : upperMean3D₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₀₁ : upperMean3D₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : upperMean3D₁₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : upperMean3D₁₁ β γ δ x y z ∈ Ioo 0 1) :
    Real.sin (Real.pi * x) ^ β * Real.sin (Real.pi * y) ^ γ * Real.sin (Real.pi * z) ^ δ ≤
      min (Real.sin (Real.pi * upperMean3D₀₀ β γ δ x y z) ^ (β + γ + δ))
        (min (Real.sin (Real.pi * upperMean3D₀₁ β γ δ x y z) ^ (β + γ + δ))
          (min (Real.sin (Real.pi * upperMean3D₁₀ β γ δ x y z) ^ (β + γ + δ))
            (Real.sin (Real.pi * upperMean3D₁₁ β γ δ x y z) ^ (β + γ + δ)))) := by
  have hw : ∀ i : Fin 3, 0 < (![β, γ, δ] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> assumption
  have hx' : ∀ i : Fin 3, (![x, y, z] : Fin 3 → ℝ) i ∈ Ioo 0 1 := by
    intro i; fin_cases i <;> assumption
  have b₀₀ := prod_sin_pi_rpow_le_upperReflectionMean hw hx' ∅
    (by rwa [← upperMean3D₀₀_eq_upperReflectionMean])
  have b₀₁ := prod_sin_pi_rpow_le_upperReflectionMean hw hx' {2}
    (by rwa [← upperMean3D₀₁_eq_upperReflectionMean])
  have b₁₀ := prod_sin_pi_rpow_le_upperReflectionMean hw hx' {1}
    (by rwa [← upperMean3D₁₀_eq_upperReflectionMean])
  have b₁₁ := prod_sin_pi_rpow_le_upperReflectionMean hw hx' {0}
    (by rwa [← upperMean3D₁₁_eq_upperReflectionMean])
  rw [Fin.prod_univ_three, Fin.sum_univ_three, ← upperMean3D₀₀_eq_upperReflectionMean] at b₀₀
  rw [Fin.prod_univ_three, Fin.sum_univ_three, ← upperMean3D₀₁_eq_upperReflectionMean] at b₀₁
  rw [Fin.prod_univ_three, Fin.sum_univ_three, ← upperMean3D₁₀_eq_upperReflectionMean] at b₁₀
  rw [Fin.prod_univ_three, Fin.sum_univ_three, ← upperMean3D₁₁_eq_upperReflectionMean] at b₁₁
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at b₀₀ b₀₁ b₁₀ b₁₁
  exact le_min b₀₀ (le_min b₀₁ (le_min b₁₀ b₁₁))

private lemma sin_pi_ge_iff_of_prod_eq {U V c expr : ℝ}
    (hU : U ∈ Ioo 0 1) (hV : V ∈ Ioo 0 1) (hc : 0 < c)
    (hprod : (U - V) * (U + V - 1) = c * expr) :
    Real.sin (Real.pi * U) ≥ Real.sin (Real.pi * V) ↔ expr ≤ 0 := by
  have h1 : Real.pi * U = Real.pi * U / 1 := by ring
  have h2 : Real.pi * V = Real.pi * V / 1 := by ring
  rw [h1, h2, sin_pi_div_ge_iff zero_lt_one hU hV, hprod]
  constructor
  · intro hle
    by_contra! hpos
    linarith [mul_pos hc hpos]
  · intro hle
    exact mul_nonpos_of_nonneg_of_nonpos hc.le hle

/-- Pairwise comparison (i) of `\label{lem:3d-upper-compare}`:
`sin(π * U₀₀) ≥ sin(π * U₀₁) ↔ (2 * z - 1) * (β * (2 * x - 1) + γ * (2 * y - 1)) ≤ 0`. -/
theorem sin_pi_upperMean3D₀₀_ge_₀₁_iff {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (h₀₀ : upperMean3D₀₀ β γ δ x y z ∈ Ioo 0 1) (h₀₁ : upperMean3D₀₁ β γ δ x y z ∈ Ioo 0 1) :
    Real.sin (Real.pi * upperMean3D₀₀ β γ δ x y z) ≥
        Real.sin (Real.pi * upperMean3D₀₁ β γ δ x y z) ↔
      (2 * z - 1) * (β * (2 * x - 1) + γ * (2 * y - 1)) ≤ 0 := by
  have hsum : 0 < β + γ + δ := add_pos (add_pos hβ hγ) hδ
  refine sin_pi_ge_iff_of_prod_eq h₀₀ h₀₁ (div_pos hδ (sq_pos_of_pos hsum)) ?_
  rw [upperMean3D₀₀_def, upperMean3D₀₁_def]
  field_simp [hsum.ne']
  ring

/-- Pairwise comparison (ii) of `\label{lem:3d-upper-compare}`:
`sin(π * U₀₀) ≥ sin(π * U₁₀) ↔ (2 * y - 1) * (β * (2 * x - 1) + δ * (2 * z - 1)) ≤ 0`. -/
theorem sin_pi_upperMean3D₀₀_ge_₁₀_iff {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (h₀₀ : upperMean3D₀₀ β γ δ x y z ∈ Ioo 0 1) (h₁₀ : upperMean3D₁₀ β γ δ x y z ∈ Ioo 0 1) :
    Real.sin (Real.pi * upperMean3D₀₀ β γ δ x y z) ≥
        Real.sin (Real.pi * upperMean3D₁₀ β γ δ x y z) ↔
      (2 * y - 1) * (β * (2 * x - 1) + δ * (2 * z - 1)) ≤ 0 := by
  have hsum : 0 < β + γ + δ := add_pos (add_pos hβ hγ) hδ
  refine sin_pi_ge_iff_of_prod_eq h₀₀ h₁₀ (div_pos hγ (sq_pos_of_pos hsum)) ?_
  rw [upperMean3D₀₀_def, upperMean3D₁₀_def]
  field_simp [hsum.ne']
  ring

/-- Pairwise comparison (iii) of `\label{lem:3d-upper-compare}`:
`sin(π * U₀₀) ≥ sin(π * U₁₁) ↔ (2 * x - 1) * (γ * (2 * y - 1) + δ * (2 * z - 1)) ≤ 0`. -/
theorem sin_pi_upperMean3D₀₀_ge_₁₁_iff {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (h₀₀ : upperMean3D₀₀ β γ δ x y z ∈ Ioo 0 1) (h₁₁ : upperMean3D₁₁ β γ δ x y z ∈ Ioo 0 1) :
    Real.sin (Real.pi * upperMean3D₀₀ β γ δ x y z) ≥
        Real.sin (Real.pi * upperMean3D₁₁ β γ δ x y z) ↔
      (2 * x - 1) * (γ * (2 * y - 1) + δ * (2 * z - 1)) ≤ 0 := by
  have hsum : 0 < β + γ + δ := add_pos (add_pos hβ hγ) hδ
  refine sin_pi_ge_iff_of_prod_eq h₀₀ h₁₁ (div_pos hβ (sq_pos_of_pos hsum)) ?_
  rw [upperMean3D₀₀_def, upperMean3D₁₁_def]
  field_simp [hsum.ne']
  ring

/-- Pairwise comparison (iv) of `\label{lem:3d-upper-compare}`:
`sin(π * U₀₁) ≥ sin(π * U₁₁) ↔ (2 * y - 1) * (β * (2 * x - 1) + δ * (1 - 2 * z)) ≤ 0`. -/
theorem sin_pi_upperMean3D₀₁_ge_₁₁_iff {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (h₀₁ : upperMean3D₀₁ β γ δ x y z ∈ Ioo 0 1) (h₁₁ : upperMean3D₁₁ β γ δ x y z ∈ Ioo 0 1) :
    Real.sin (Real.pi * upperMean3D₀₁ β γ δ x y z) ≥
        Real.sin (Real.pi * upperMean3D₁₁ β γ δ x y z) ↔
      (2 * y - 1) * (β * (2 * x - 1) + δ * (1 - 2 * z)) ≤ 0 := by
  have hsum : 0 < β + γ + δ := add_pos (add_pos hβ hγ) hδ
  refine sin_pi_ge_iff_of_prod_eq h₀₁ h₁₁ (div_pos hγ (sq_pos_of_pos hsum)) ?_
  rw [upperMean3D₀₁_def, upperMean3D₁₁_def]
  field_simp [hsum.ne']
  ring

/-- Pairwise comparison (v) of `\label{lem:3d-upper-compare}`:
`sin(π * U₁₀) ≥ sin(π * U₁₁) ↔ (2 * z - 1) * (β * (2 * x - 1) + γ * (1 - 2 * y)) ≤ 0`. -/
theorem sin_pi_upperMean3D₁₀_ge_₁₁_iff {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (h₁₀ : upperMean3D₁₀ β γ δ x y z ∈ Ioo 0 1) (h₁₁ : upperMean3D₁₁ β γ δ x y z ∈ Ioo 0 1) :
    Real.sin (Real.pi * upperMean3D₁₀ β γ δ x y z) ≥
        Real.sin (Real.pi * upperMean3D₁₁ β γ δ x y z) ↔
      (2 * z - 1) * (β * (2 * x - 1) + γ * (1 - 2 * y)) ≤ 0 := by
  have hsum : 0 < β + γ + δ := add_pos (add_pos hβ hγ) hδ
  refine sin_pi_ge_iff_of_prod_eq h₁₀ h₁₁ (div_pos hδ (sq_pos_of_pos hsum)) ?_
  rw [upperMean3D₁₀_def, upperMean3D₁₁_def]
  field_simp [hsum.ne']
  ring

/-- Pairwise comparison (vi) of `\label{lem:3d-upper-compare}`:
`sin(π * U₀₁) ≥ sin(π * U₁₀) ↔ (2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0`. -/
theorem sin_pi_upperMean3D₀₁_ge_₁₀_iff {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (h₀₁ : upperMean3D₀₁ β γ δ x y z ∈ Ioo 0 1) (h₁₀ : upperMean3D₁₀ β γ δ x y z ∈ Ioo 0 1) :
    Real.sin (Real.pi * upperMean3D₀₁ β γ δ x y z) ≥
        Real.sin (Real.pi * upperMean3D₁₀ β γ δ x y z) ↔
      (2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0 := by
  have hsum : 0 < β + γ + δ := add_pos (add_pos hβ hγ) hδ
  refine sin_pi_ge_iff_of_prod_eq h₀₁ h₁₀ (div_pos hβ (sq_pos_of_pos hsum)) ?_
  rw [upperMean3D₀₁_def, upperMean3D₁₀_def]
  field_simp [hsum.ne']
  ring

private lemma sin_pi_rpow_le_of_le {U V A : ℝ} (hU : U ∈ Ioo 0 1) (hA : 0 < A)
    (hsin : Real.sin (Real.pi * U) ≤ Real.sin (Real.pi * V)) :
    Real.sin (Real.pi * U) ^ A ≤ Real.sin (Real.pi * V) ^ A :=
  Real.rpow_le_rpow
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hU.1)
      (mul_lt_of_lt_one_right Real.pi_pos hU.2)).le hsin hA.le

private lemma min4_eq_first {a b c d : ℝ} (hab : a ≤ b) (hac : a ≤ c) (had : a ≤ d) :
    min a (min b (min c d)) = a :=
  min_eq_left (le_min hab (le_min hac had))

private lemma min4_eq_second {a b c d : ℝ} (hba : b ≤ a) (hbc : b ≤ c) (hbd : b ≤ d) :
    min a (min b (min c d)) = b := by
  rw [min_eq_left (le_min hbc hbd), min_eq_right hba]

private lemma min4_eq_third {a b c d : ℝ} (hca : c ≤ a) (hcb : c ≤ b) (hcd : c ≤ d) :
    min a (min b (min c d)) = c := by
  rw [min_eq_left hcd, min_eq_right hcb, min_eq_right hca]

private lemma min4_eq_fourth {a b c d : ℝ} (hda : d ≤ a) (hdb : d ≤ b) (hdc : d ≤ c) :
    min a (min b (min c d)) = d := by
  rw [min_eq_right hdc, min_eq_right hdb, min_eq_right hda]

/-- Branch (i) of `\label{thm:3d-upper-best}`: `sin(π * U₀₀) ^ α` is the minimum when
`¬ P ∧ ¬ Q ∧ ¬ R`. -/
theorem min_sin_pi_3d_upper_eq_₀₀ {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (h₀₀ : upperMean3D₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₀₁ : upperMean3D₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : upperMean3D₁₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : upperMean3D₁₁ β γ δ x y z ∈ Ioo 0 1)
    (hnP : ¬ ((2 * z - 1) * (β * (2 * x - 1) + γ * (2 * y - 1)) ≤ 0))
    (hnQ : ¬ ((2 * y - 1) * (β * (2 * x - 1) + δ * (2 * z - 1)) ≤ 0))
    (hnR : ¬ ((2 * x - 1) * (γ * (2 * y - 1) + δ * (2 * z - 1)) ≤ 0)) :
    min (Real.sin (Real.pi * upperMean3D₀₀ β γ δ x y z) ^ (β + γ + δ))
      (min (Real.sin (Real.pi * upperMean3D₀₁ β γ δ x y z) ^ (β + γ + δ))
        (min (Real.sin (Real.pi * upperMean3D₁₀ β γ δ x y z) ^ (β + γ + δ))
          (Real.sin (Real.pi * upperMean3D₁₁ β γ δ x y z) ^ (β + γ + δ)))) =
      Real.sin (Real.pi * upperMean3D₀₀ β γ δ x y z) ^ (β + γ + δ) := by
  have hA : 0 < β + γ + δ := add_pos (add_pos hβ hγ) hδ
  have h1 : Real.sin (Real.pi * upperMean3D₀₀ β γ δ x y z) ≤
      Real.sin (Real.pi * upperMean3D₀₁ β γ δ x y z) := by
    by_contra! hlt
    exact hnP ((sin_pi_upperMean3D₀₀_ge_₀₁_iff hβ hγ hδ h₀₀ h₀₁).mp hlt.le)
  have h2 : Real.sin (Real.pi * upperMean3D₀₀ β γ δ x y z) ≤
      Real.sin (Real.pi * upperMean3D₁₀ β γ δ x y z) := by
    by_contra! hlt
    exact hnQ ((sin_pi_upperMean3D₀₀_ge_₁₀_iff hβ hγ hδ h₀₀ h₁₀).mp hlt.le)
  have h3 : Real.sin (Real.pi * upperMean3D₀₀ β γ δ x y z) ≤
      Real.sin (Real.pi * upperMean3D₁₁ β γ δ x y z) := by
    by_contra! hlt
    exact hnR ((sin_pi_upperMean3D₀₀_ge_₁₁_iff hβ hγ hδ h₀₀ h₁₁).mp hlt.le)
  exact min4_eq_first (sin_pi_rpow_le_of_le h₀₀ hA h1)
    (sin_pi_rpow_le_of_le h₀₀ hA h2) (sin_pi_rpow_le_of_le h₀₀ hA h3)

/-- Branch (ii) of `\label{thm:3d-upper-best}`: `sin(π * U₀₁) ^ α` is the minimum when
`P ∧ ¬ S ∧ ¬ T`. -/
theorem min_sin_pi_3d_upper_eq_₀₁ {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (h₀₀ : upperMean3D₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₀₁ : upperMean3D₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : upperMean3D₁₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : upperMean3D₁₁ β γ δ x y z ∈ Ioo 0 1)
    (hP : (2 * z - 1) * (β * (2 * x - 1) + γ * (2 * y - 1)) ≤ 0)
    (hnS : ¬ ((2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0))
    (hnT : ¬ ((2 * y - 1) * (β * (2 * x - 1) + δ * (1 - 2 * z)) ≤ 0)) :
    min (Real.sin (Real.pi * upperMean3D₀₀ β γ δ x y z) ^ (β + γ + δ))
      (min (Real.sin (Real.pi * upperMean3D₀₁ β γ δ x y z) ^ (β + γ + δ))
        (min (Real.sin (Real.pi * upperMean3D₁₀ β γ δ x y z) ^ (β + γ + δ))
          (Real.sin (Real.pi * upperMean3D₁₁ β γ δ x y z) ^ (β + γ + δ)))) =
      Real.sin (Real.pi * upperMean3D₀₁ β γ δ x y z) ^ (β + γ + δ) := by
  have hA : 0 < β + γ + δ := add_pos (add_pos hβ hγ) hδ
  have h1 : Real.sin (Real.pi * upperMean3D₀₁ β γ δ x y z) ≤
      Real.sin (Real.pi * upperMean3D₀₀ β γ δ x y z) :=
    (sin_pi_upperMean3D₀₀_ge_₀₁_iff hβ hγ hδ h₀₀ h₀₁).mpr hP
  have h2 : Real.sin (Real.pi * upperMean3D₀₁ β γ δ x y z) ≤
      Real.sin (Real.pi * upperMean3D₁₀ β γ δ x y z) := by
    by_contra! hlt
    exact hnS ((sin_pi_upperMean3D₀₁_ge_₁₀_iff hβ hγ hδ h₀₁ h₁₀).mp hlt.le)
  have h3 : Real.sin (Real.pi * upperMean3D₀₁ β γ δ x y z) ≤
      Real.sin (Real.pi * upperMean3D₁₁ β γ δ x y z) := by
    by_contra! hlt
    exact hnT ((sin_pi_upperMean3D₀₁_ge_₁₁_iff hβ hγ hδ h₀₁ h₁₁).mp hlt.le)
  exact min4_eq_second (sin_pi_rpow_le_of_le h₀₁ hA h1)
    (sin_pi_rpow_le_of_le h₀₁ hA h2) (sin_pi_rpow_le_of_le h₀₁ hA h3)

/-- Branch (iii) of `\label{thm:3d-upper-best}`: `sin(π * U₁₀) ^ α` is the minimum when
`Q ∧ S ∧ ¬ V`. -/
theorem min_sin_pi_3d_upper_eq_₁₀ {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (h₀₀ : upperMean3D₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₀₁ : upperMean3D₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : upperMean3D₁₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : upperMean3D₁₁ β γ δ x y z ∈ Ioo 0 1)
    (hQ : (2 * y - 1) * (β * (2 * x - 1) + δ * (2 * z - 1)) ≤ 0)
    (hS : (2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0)
    (hnV : ¬ ((2 * z - 1) * (β * (2 * x - 1) + γ * (1 - 2 * y)) ≤ 0)) :
    min (Real.sin (Real.pi * upperMean3D₀₀ β γ δ x y z) ^ (β + γ + δ))
      (min (Real.sin (Real.pi * upperMean3D₀₁ β γ δ x y z) ^ (β + γ + δ))
        (min (Real.sin (Real.pi * upperMean3D₁₀ β γ δ x y z) ^ (β + γ + δ))
          (Real.sin (Real.pi * upperMean3D₁₁ β γ δ x y z) ^ (β + γ + δ)))) =
      Real.sin (Real.pi * upperMean3D₁₀ β γ δ x y z) ^ (β + γ + δ) := by
  have hA : 0 < β + γ + δ := add_pos (add_pos hβ hγ) hδ
  have h1 : Real.sin (Real.pi * upperMean3D₁₀ β γ δ x y z) ≤
      Real.sin (Real.pi * upperMean3D₀₀ β γ δ x y z) :=
    (sin_pi_upperMean3D₀₀_ge_₁₀_iff hβ hγ hδ h₀₀ h₁₀).mpr hQ
  have h2 : Real.sin (Real.pi * upperMean3D₁₀ β γ δ x y z) ≤
      Real.sin (Real.pi * upperMean3D₀₁ β γ δ x y z) :=
    (sin_pi_upperMean3D₀₁_ge_₁₀_iff hβ hγ hδ h₀₁ h₁₀).mpr hS
  have h3 : Real.sin (Real.pi * upperMean3D₁₀ β γ δ x y z) ≤
      Real.sin (Real.pi * upperMean3D₁₁ β γ δ x y z) := by
    by_contra! hlt
    exact hnV ((sin_pi_upperMean3D₁₀_ge_₁₁_iff hβ hγ hδ h₁₀ h₁₁).mp hlt.le)
  exact min4_eq_third (sin_pi_rpow_le_of_le h₁₀ hA h1)
    (sin_pi_rpow_le_of_le h₁₀ hA h2) (sin_pi_rpow_le_of_le h₁₀ hA h3)

/-- Branch (iv) of `\label{thm:3d-upper-best}`: `sin(π * U₁₁) ^ α` is the minimum when
`V ∧ T ∧ R`. -/
theorem min_sin_pi_3d_upper_eq_₁₁ {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (h₀₀ : upperMean3D₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₀₁ : upperMean3D₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : upperMean3D₁₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : upperMean3D₁₁ β γ δ x y z ∈ Ioo 0 1)
    (hV : (2 * z - 1) * (β * (2 * x - 1) + γ * (1 - 2 * y)) ≤ 0)
    (hT : (2 * y - 1) * (β * (2 * x - 1) + δ * (1 - 2 * z)) ≤ 0)
    (hR : (2 * x - 1) * (γ * (2 * y - 1) + δ * (2 * z - 1)) ≤ 0) :
    min (Real.sin (Real.pi * upperMean3D₀₀ β γ δ x y z) ^ (β + γ + δ))
      (min (Real.sin (Real.pi * upperMean3D₀₁ β γ δ x y z) ^ (β + γ + δ))
        (min (Real.sin (Real.pi * upperMean3D₁₀ β γ δ x y z) ^ (β + γ + δ))
          (Real.sin (Real.pi * upperMean3D₁₁ β γ δ x y z) ^ (β + γ + δ)))) =
      Real.sin (Real.pi * upperMean3D₁₁ β γ δ x y z) ^ (β + γ + δ) := by
  have hA : 0 < β + γ + δ := add_pos (add_pos hβ hγ) hδ
  have h1 : Real.sin (Real.pi * upperMean3D₁₁ β γ δ x y z) ≤
      Real.sin (Real.pi * upperMean3D₀₀ β γ δ x y z) :=
    (sin_pi_upperMean3D₀₀_ge_₁₁_iff hβ hγ hδ h₀₀ h₁₁).mpr hR
  have h2 : Real.sin (Real.pi * upperMean3D₁₁ β γ δ x y z) ≤
      Real.sin (Real.pi * upperMean3D₀₁ β γ δ x y z) :=
    (sin_pi_upperMean3D₀₁_ge_₁₁_iff hβ hγ hδ h₀₁ h₁₁).mpr hT
  have h3 : Real.sin (Real.pi * upperMean3D₁₁ β γ δ x y z) ≤
      Real.sin (Real.pi * upperMean3D₁₀ β γ δ x y z) :=
    (sin_pi_upperMean3D₁₀_ge_₁₁_iff hβ hγ hδ h₁₀ h₁₁).mpr hV
  exact min4_eq_fourth (sin_pi_rpow_le_of_le h₁₁ hA h1)
    (sin_pi_rpow_le_of_le h₁₁ hA h2) (sin_pi_rpow_le_of_le h₁₁ hA h3)

private lemma four_way_min_cases {s₀₀ s₀₁ s₁₀ s₁₁ : ℝ} :
    (¬ (s₀₀ ≥ s₀₁) ∧ ¬ (s₀₀ ≥ s₁₀) ∧ ¬ (s₀₀ ≥ s₁₁)) ∨
    ((s₀₀ ≥ s₀₁) ∧ ¬ (s₀₁ ≥ s₁₀) ∧ ¬ (s₀₁ ≥ s₁₁)) ∨
    ((s₀₀ ≥ s₁₀) ∧ (s₀₁ ≥ s₁₀) ∧ ¬ (s₁₀ ≥ s₁₁)) ∨
    ((s₁₀ ≥ s₁₁) ∧ (s₀₁ ≥ s₁₁) ∧ (s₀₀ ≥ s₁₁)) := by
  by_cases h1 : s₀₀ ≥ s₀₁
  · by_cases h2 : s₀₁ ≥ s₁₀
    · by_cases h3 : s₁₀ ≥ s₁₁
      · exact Or.inr (Or.inr (Or.inr ⟨h3, by linarith, by linarith⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith, h2, h3⟩))
    · by_cases h3 : s₀₁ ≥ s₁₁
      · exact Or.inr (Or.inr (Or.inr ⟨by linarith, h3, by linarith⟩))
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
  · by_cases h2 : s₀₀ ≥ s₁₀
    · by_cases h3 : s₁₀ ≥ s₁₁
      · exact Or.inr (Or.inr (Or.inr ⟨h3, by linarith, by linarith⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h2, by linarith, h3⟩))
    · by_cases h3 : s₀₀ ≥ s₁₁
      · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, h3⟩))
      · exact Or.inl ⟨h1, h2, h3⟩

/-- Exhaustiveness of the four dominance regions in `\label{thm:3d-upper-best}`. -/
theorem threeDimUpper_cases_exhaustive {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (h₀₀ : upperMean3D₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₀₁ : upperMean3D₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : upperMean3D₁₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : upperMean3D₁₁ β γ δ x y z ∈ Ioo 0 1) :
    (¬ ((2 * z - 1) * (β * (2 * x - 1) + γ * (2 * y - 1)) ≤ 0) ∧
      ¬ ((2 * y - 1) * (β * (2 * x - 1) + δ * (2 * z - 1)) ≤ 0) ∧
      ¬ ((2 * x - 1) * (γ * (2 * y - 1) + δ * (2 * z - 1)) ≤ 0)) ∨
    (((2 * z - 1) * (β * (2 * x - 1) + γ * (2 * y - 1)) ≤ 0) ∧
      ¬ ((2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0) ∧
      ¬ ((2 * y - 1) * (β * (2 * x - 1) + δ * (1 - 2 * z)) ≤ 0)) ∨
    (((2 * y - 1) * (β * (2 * x - 1) + δ * (2 * z - 1)) ≤ 0) ∧
      ((2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0) ∧
      ¬ ((2 * z - 1) * (β * (2 * x - 1) + γ * (1 - 2 * y)) ≤ 0)) ∨
    (((2 * z - 1) * (β * (2 * x - 1) + γ * (1 - 2 * y)) ≤ 0) ∧
      ((2 * y - 1) * (β * (2 * x - 1) + δ * (1 - 2 * z)) ≤ 0) ∧
      ((2 * x - 1) * (γ * (2 * y - 1) + δ * (2 * z - 1)) ≤ 0)) := by
  have eP := sin_pi_upperMean3D₀₀_ge_₀₁_iff hβ hγ hδ h₀₀ h₀₁
  have eQ := sin_pi_upperMean3D₀₀_ge_₁₀_iff hβ hγ hδ h₀₀ h₁₀
  have eR := sin_pi_upperMean3D₀₀_ge_₁₁_iff hβ hγ hδ h₀₀ h₁₁
  have eS := sin_pi_upperMean3D₀₁_ge_₁₀_iff hβ hγ hδ h₀₁ h₁₀
  have eT := sin_pi_upperMean3D₀₁_ge_₁₁_iff hβ hγ hδ h₀₁ h₁₁
  have eV := sin_pi_upperMean3D₁₀_ge_₁₁_iff hβ hγ hδ h₁₀ h₁₁
  rcases four_way_min_cases
    (s₀₀ := Real.sin (Real.pi * upperMean3D₀₀ β γ δ x y z))
    (s₀₁ := Real.sin (Real.pi * upperMean3D₀₁ β γ δ x y z))
    (s₁₀ := Real.sin (Real.pi * upperMean3D₁₀ β γ δ x y z))
    (s₁₁ := Real.sin (Real.pi * upperMean3D₁₁ β γ δ x y z)) with
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨fun h ↦ h1 (eP.mpr h), fun h ↦ h2 (eQ.mpr h), fun h ↦ h3 (eR.mpr h)⟩
  · exact Or.inr (Or.inl ⟨eP.mp h1, fun h ↦ h2 (eS.mpr h), fun h ↦ h3 (eT.mpr h)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨eQ.mp h1, eS.mp h2, fun h ↦ h3 (eV.mpr h)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨eV.mp h1, eT.mp h2, eR.mp h3⟩))

/-- Piecewise closed-form formula for the best three-dimensional upper bound
(`\label{thm:3d-upper-best}`). -/
theorem min_sin_pi_3d_upper_eq_ite {β γ δ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (h₀₀ : upperMean3D₀₀ β γ δ x y z ∈ Ioo 0 1)
    (h₀₁ : upperMean3D₀₁ β γ δ x y z ∈ Ioo 0 1)
    (h₁₀ : upperMean3D₁₀ β γ δ x y z ∈ Ioo 0 1)
    (h₁₁ : upperMean3D₁₁ β γ δ x y z ∈ Ioo 0 1) :
    min (Real.sin (Real.pi * upperMean3D₀₀ β γ δ x y z) ^ (β + γ + δ))
      (min (Real.sin (Real.pi * upperMean3D₀₁ β γ δ x y z) ^ (β + γ + δ))
        (min (Real.sin (Real.pi * upperMean3D₁₀ β γ δ x y z) ^ (β + γ + δ))
          (Real.sin (Real.pi * upperMean3D₁₁ β γ δ x y z) ^ (β + γ + δ)))) =
      if ¬ ((2 * z - 1) * (β * (2 * x - 1) + γ * (2 * y - 1)) ≤ 0) ∧
          ¬ ((2 * y - 1) * (β * (2 * x - 1) + δ * (2 * z - 1)) ≤ 0) ∧
          ¬ ((2 * x - 1) * (γ * (2 * y - 1) + δ * (2 * z - 1)) ≤ 0) then
        Real.sin (Real.pi * upperMean3D₀₀ β γ δ x y z) ^ (β + γ + δ)
      else if ((2 * z - 1) * (β * (2 * x - 1) + γ * (2 * y - 1)) ≤ 0) ∧
          ¬ ((2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0) ∧
          ¬ ((2 * y - 1) * (β * (2 * x - 1) + δ * (1 - 2 * z)) ≤ 0) then
        Real.sin (Real.pi * upperMean3D₀₁ β γ δ x y z) ^ (β + γ + δ)
      else if ((2 * y - 1) * (β * (2 * x - 1) + δ * (2 * z - 1)) ≤ 0) ∧
          ((2 * x - 1) * (γ * (2 * y - 1) + δ * (1 - 2 * z)) ≤ 0) ∧
          ¬ ((2 * z - 1) * (β * (2 * x - 1) + γ * (1 - 2 * y)) ≤ 0) then
        Real.sin (Real.pi * upperMean3D₁₀ β γ δ x y z) ^ (β + γ + δ)
      else
        Real.sin (Real.pi * upperMean3D₁₁ β γ δ x y z) ^ (β + γ + δ) := by
  classical
  split_ifs with c1 c2 c3
  · exact min_sin_pi_3d_upper_eq_₀₀ hβ hγ hδ h₀₀ h₀₁ h₁₀ h₁₁ c1.1 c1.2.1 c1.2.2
  · exact min_sin_pi_3d_upper_eq_₀₁ hβ hγ hδ h₀₀ h₀₁ h₁₀ h₁₁ c2.1 c2.2.1 c2.2.2
  · exact min_sin_pi_3d_upper_eq_₁₀ hβ hγ hδ h₀₀ h₀₁ h₁₀ h₁₁ c3.1 c3.2.1 c3.2.2
  · rcases threeDimUpper_cases_exhaustive hβ hγ hδ h₀₀ h₀₁ h₁₀ h₁₁ with h1 | h2 | h3 | h4
    · exact absurd h1 c1
    · exact absurd h2 c2
    · exact absurd h3 c3
    · exact min_sin_pi_3d_upper_eq_₁₁ hβ hγ hδ h₀₀ h₀₁ h₁₀ h₁₁ h4.1 h4.2.1 h4.2.2

end ThreeDimUpper

end Papers.arxiv_2607_26092
