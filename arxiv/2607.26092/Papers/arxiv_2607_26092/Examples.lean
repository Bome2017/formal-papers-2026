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
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2607_26092.Preliminaries
public import Papers.arxiv_2607_26092.ReflectionMethod
public import Papers.arxiv_2607_26092.TwoDimBounds
public import Papers.arxiv_2607_26092.ThreeDimUpper
public import Papers.arxiv_2607_26092.ThreeDimLower

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Concrete Examples, Intended-Domain Witnesses, and Counterexamples

This module formalizes Section 5 of Mahu, Sehba, and Williams (`arXiv:2607.26092v1`), together
with concrete rational intended-domain witnesses (from Tables 1--5) and compiling counterexamples
for the five statements in `arXiv:2607.26092v1` that require domain or branching repairs:

1. **Two-dimensional concrete upper bound** (`\label{prop:2d-upper-concrete}`, repaired):
   for $\beta = x + y$, $\gamma = y$, and $x, y \in (0, 1)$,
   $U = \frac{(x+y)x + y^2}{x+2y}$ and $V = \frac{(x+y)x + y(1-y)}{x+2y}$ automatically lie in
   $(0, 1)$, satisfy $\sin^{x+y}(\pi x)\sin^y(\pi y) \le \min\{\sin^{x+2y}(\pi U),
   \sin^{x+2y}(\pi V)\}$, and the minimum equals $\sin^{x+2y}(\pi U)$ when $(1-2y)(2x-1) \le 0$
   and $\sin^{x+2y}(\pi V)$ when $(1-2y)(2x-1) \ge 0$ (correcting the swapped $U$/$V$ branches in
   the source).
2. **Two-dimensional concrete lower bound** (`\label{prop:2d-lower-concrete}`):
   for $\beta = x + y$, $\alpha = y$, and $x, y \in (0, 1)$ with $U, V \in (0, 1)$,
   $\max\{\sin^x(\pi U), \sin^x(\pi V)\} \le \sin^{x+y}(\pi x) / \sin^y(\pi y)$, with explicit
   branch selection matching `\label{cor:2d-lower-best}`.
3. **Three-dimensional concrete upper bound** (`\label{prop:3D-prodexamp}`):
   for $\beta = x$, $\gamma = y$, $\delta = z$, and $x, y, z \in (0, 1)$, all four reflection
   means $U_{ab}$ automatically lie in $(0, 1)$ and bound
   $\sin^x(\pi x)\sin^y(\pi y)\sin^z(\pi z)$ from above.
4. **Three-dimensional concrete $(+, -, -)$ lower bound** (`\label{prop:3d-lower-mminus-concrete}`):
   for $\beta = x + y + z$, $\gamma = y$, $\delta = z$, and $x, y, z \in (0, 1)$ with all
   $U_{ab} \in (0, 1)$, $\max\{B_U, B_V, B_W, B_Z\} \le \sin^{x+y+z}(\pi x) /
   (\sin^y(\pi y)\sin^z(\pi z))$. (Note: the source's display formula for $U_{11}$ equals
   $1 - U_{11,\mathrm{spec}}$, so $\sin(\pi U_{11}) = \sin(\pi U_{11,\mathrm{spec}})$ and the
   proposition holds verbatim.)
5. **Three-dimensional concrete $(+, +, -)$ lower bound** (`\label{prop:3d-lower-ppminus-concrete}`,
   repaired): for $\beta = x$, $\gamma = y$, $\delta = z$ with $x + y > z$, the unsplit four-mean
   inequality fails at $(x, y, z) = (1/2, 1/6, 1/3)$, whereas splitting $z = z_1 + z_2$
   proportionally ($z_1 = \frac{x}{x+y}z$, $z_2 = \frac{y}{x+y}z$) yields a valid lower bound.

## Main declarations

- `Papers.«arxiv-2607.26092».prop_2d_upper_concrete_le`,
  `Papers.«arxiv-2607.26092».prop_2d_upper_concrete_min_eq_ite`: Section 5.1 concrete 2D upper
  bound (`\label{prop:2d-upper-concrete}`, repaired).
- `Papers.«arxiv-2607.26092».prop_2d_lower_concrete_le`,
  `Papers.«arxiv-2607.26092».prop_2d_lower_concrete_max_eq_ite`: Section 5.2 concrete 2D lower
  bound (`\label{prop:2d-lower-concrete}`).
- `Papers.«arxiv-2607.26092».prop_3d_prodexamp`: Section 5.3 concrete 3D upper bound
  (`\label{prop:3D-prodexamp}`).
- `Papers.«arxiv-2607.26092».prop_3d_lower_mminus_concrete`: Section 5.4 concrete 3D $(+, -, -)$
  lower bound (`\label{prop:3d-lower-mminus-concrete}`).
- `Papers.«arxiv-2607.26092».prop_3d_lower_ppminus_concrete`: Section 5.5 concrete 3D $(+, +, -)$
  lower bound via proportional weight splitting (`\label{prop:3d-lower-ppminus-concrete}`,
  repaired).
- `Papers.«arxiv-2607.26092».erratum_reverseholder_counterexample`,
  `Papers.«arxiv-2607.26092».erratum_lower_main_counterexample`,
  `Papers.«arxiv-2607.26092».erratum_3d_lower_ppminus_counterexample`,
  `Papers.«arxiv-2607.26092».erratum_2d_upper_concrete_counterexample`,
  `Papers.«arxiv-2607.26092».erratum_3d_lower_ppminus_concrete_counterexample`: compiling
  counterexamples for the five amended statements (see `README.md#formalization-notes`).

## Source correspondence

- `\label{prop:2d-upper-concrete}`: `prop_2d_upper_concrete_le`,
  `prop_2d_upper_concrete_min_eq_left`, `prop_2d_upper_concrete_min_eq_right`,
  `prop_2d_upper_concrete_min_eq_ite`.
- `\label{prop:2d-lower-concrete}`: `prop_2d_lower_concrete_le`,
  `prop_2d_lower_concrete_max_eq_left`, `prop_2d_lower_concrete_max_eq_right`,
  `prop_2d_lower_concrete_max_eq_ite`.
- `\label{prop:3D-prodexamp}`: `prop_3d_prodexamp`.
- `\label{prop:3d-lower-mminus-concrete}`: `prop_3d_lower_mminus_concrete`.
- `\label{prop:3d-lower-ppminus-concrete}`: `prop_3d_lower_ppminus_concrete`.
-/

@[expose] public section

namespace Papers.arxiv_2607_26092

open MeasureTheory Set
open scoped BigOperators

/-! ### Section 5.1: Two-Dimensional Upper Bound Example -/

section Concrete2DUpper

private lemma concrete2DUpper_eq_means (x y : ℝ) :
    ((x + y) * x + y ^ 2) / (x + 2 * y) = upperMean2D₀ (x + y) y x y ∧
    ((x + y) * x + y * (1 - y)) / (x + 2 * y) = upperMean2D₁ (x + y) y x y ∧
    (x + y) + y = x + 2 * y := by
  refine ⟨?_, ?_, by ring⟩
  · rw [upperMean2D₀_def]; ring_nf
  · rw [upperMean2D₁_def]; ring_nf

/-- Automatic open-interval membership of `U` and `V` in `\label{prop:2d-upper-concrete}` for all
`x, y ∈ (0, 1)`. -/
theorem concrete2DUpper_means_mem_Ioo {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    ((x + y) * x + y ^ 2) / (x + 2 * y) ∈ Ioo 0 1 ∧
    ((x + y) * x + y * (1 - y)) / (x + 2 * y) ∈ Ioo 0 1 := by
  rcases concrete2DUpper_eq_means x y with ⟨hU, hV, _⟩
  rw [hU, hV]
  exact ⟨upperMean2D₀_mem_Ioo (add_pos hx.1 hy.1) hy.1 hx hy,
    upperMean2D₁_mem_Ioo (add_pos hx.1 hy.1) hy.1 hx hy⟩

/-- **Concrete two-dimensional upper bound** (`\label{prop:2d-upper-concrete}`, first claim):
for `x, y ∈ (0, 1)`, `sin(π * x) ^ (x + y) * sin(π * y) ^ y ≤ min (sin(π * U) ^ (x + 2 * y))
(sin(π * V) ^ (x + 2 * y))`. -/
theorem prop_2d_upper_concrete_le {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    Real.sin (Real.pi * x) ^ (x + y) * Real.sin (Real.pi * y) ^ y ≤
      min (Real.sin (Real.pi * (((x + y) * x + y ^ 2) / (x + 2 * y))) ^ (x + 2 * y))
        (Real.sin (Real.pi * (((x + y) * x + y * (1 - y)) / (x + 2 * y))) ^ (x + 2 * y)) := by
  rcases concrete2DUpper_eq_means x y with ⟨hU, hV, hexp⟩
  have hβ : 0 < x + y := add_pos hx.1 hy.1
  rw [hU, hV, ← hexp]
  exact sin_pi_rpow_mul_le_min_upperMean2D hβ hy.1 hx hy
    (upperMean2D₀_mem_Ioo hβ hy.1 hx hy) (upperMean2D₁_mem_Ioo hβ hy.1 hx hy)

/-- **Repaired branch 1 of `\label{prop:2d-upper-concrete}`**: when `(1 - 2 * y) * (2 * x - 1) ≤ 0`,
the minimum equals `sin(π * U) ^ (x + 2 * y)` (the source paper inadvertently wrote `V`). -/
theorem prop_2d_upper_concrete_min_eq_left {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1)
    (hcond : (1 - 2 * y) * (2 * x - 1) ≤ 0) :
    min (Real.sin (Real.pi * (((x + y) * x + y ^ 2) / (x + 2 * y))) ^ (x + 2 * y))
        (Real.sin (Real.pi * (((x + y) * x + y * (1 - y)) / (x + 2 * y))) ^ (x + 2 * y)) =
      Real.sin (Real.pi * (((x + y) * x + y ^ 2) / (x + 2 * y))) ^ (x + 2 * y) := by
  rcases concrete2DUpper_eq_means x y with ⟨hU, hV, hexp⟩
  have hβ : 0 < x + y := add_pos hx.1 hy.1
  have hU_mem := upperMean2D₀_mem_Ioo hβ hy.1 hx hy
  have hV_mem := upperMean2D₁_mem_Ioo hβ hy.1 hx hy
  rw [hU, hV, ← hexp]
  exact min_sin_pi_upperMean2D_eq_left hβ hy.1 hU_mem hV_mem hcond

/-- **Repaired branch 2 of `\label{prop:2d-upper-concrete}`**: when `(1 - 2 * y) * (2 * x - 1) ≥ 0`,
the minimum equals `sin(π * V) ^ (x + 2 * y)` (the source paper inadvertently wrote `U`). -/
theorem prop_2d_upper_concrete_min_eq_right {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1)
    (hcond : (1 - 2 * y) * (2 * x - 1) ≥ 0) :
    min (Real.sin (Real.pi * (((x + y) * x + y ^ 2) / (x + 2 * y))) ^ (x + 2 * y))
        (Real.sin (Real.pi * (((x + y) * x + y * (1 - y)) / (x + 2 * y))) ^ (x + 2 * y)) =
      Real.sin (Real.pi * (((x + y) * x + y * (1 - y)) / (x + 2 * y))) ^ (x + 2 * y) := by
  rcases concrete2DUpper_eq_means x y with ⟨hU, hV, hexp⟩
  have hβ : 0 < x + y := add_pos hx.1 hy.1
  have hU_mem := upperMean2D₀_mem_Ioo hβ hy.1 hx hy
  have hV_mem := upperMean2D₁_mem_Ioo hβ hy.1 hx hy
  rw [hU, hV, ← hexp]
  exact min_sin_pi_upperMean2D_eq_right hβ hy.1 hU_mem hV_mem hcond

/-- **Repaired piecewise formula for `\label{prop:2d-upper-concrete}`**. -/
theorem prop_2d_upper_concrete_min_eq_ite {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    min (Real.sin (Real.pi * (((x + y) * x + y ^ 2) / (x + 2 * y))) ^ (x + 2 * y))
        (Real.sin (Real.pi * (((x + y) * x + y * (1 - y)) / (x + 2 * y))) ^ (x + 2 * y)) =
      if (1 - 2 * y) * (2 * x - 1) ≤ 0 then
        Real.sin (Real.pi * (((x + y) * x + y ^ 2) / (x + 2 * y))) ^ (x + 2 * y)
      else
        Real.sin (Real.pi * (((x + y) * x + y * (1 - y)) / (x + 2 * y))) ^ (x + 2 * y) := by
  split_ifs with h
  · exact prop_2d_upper_concrete_min_eq_left hx hy h
  · push Not at h
    exact prop_2d_upper_concrete_min_eq_right hx hy h.le

end Concrete2DUpper

/-! ### Section 5.2: Two-Dimensional Lower Bound Example -/

section Concrete2DLower

private lemma concrete2DLower_eq_means (x y : ℝ) :
    (x ^ 2 + x * y - y ^ 2) / x = lowerMean2D₀ (x + y) y x y ∧
    (x ^ 2 + x * y - y + y ^ 2) / x = lowerMean2D₁ (x + y) y x y ∧
    (x + y) - y = x := by
  refine ⟨?_, ?_, by ring⟩
  · rw [lowerMean2D₀_def]; ring_nf
  · rw [lowerMean2D₁_def]; ring_nf

/-- **Concrete two-dimensional lower bound** (`\label{prop:2d-lower-concrete}`, first claim):
for `x, y ∈ (0, 1)` with `U, V ∈ (0, 1)`,
`max (sin(π * U) ^ x) (sin(π * V) ^ x) ≤ sin(π * x) ^ (x + y) / sin(π * y) ^ y`. -/
theorem prop_2d_lower_concrete_le {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1)
    (hU : (x ^ 2 + x * y - y ^ 2) / x ∈ Ioo 0 1)
    (hV : (x ^ 2 + x * y - y + y ^ 2) / x ∈ Ioo 0 1) :
    max (Real.sin (Real.pi * ((x ^ 2 + x * y - y ^ 2) / x)) ^ x)
        (Real.sin (Real.pi * ((x ^ 2 + x * y - y + y ^ 2) / x)) ^ x) ≤
      Real.sin (Real.pi * x) ^ (x + y) / Real.sin (Real.pi * y) ^ y := by
  rcases concrete2DLower_eq_means x y with ⟨hU_eq, hV_eq, hexp⟩
  have hU' : lowerMean2D₀ (x + y) y x y ∈ Ioo 0 1 := by rwa [← hU_eq]
  have hV' : lowerMean2D₁ (x + y) y x y ∈ Ioo 0 1 := by rwa [← hV_eq]
  have h := max_sin_pi_lowerMean2D_le_div hy.1 (lt_add_of_pos_left y hx.1) hx hy hU' hV'
  rwa [← hU_eq, ← hV_eq, hexp] at h

/-- Branch 1 of `\label{prop:2d-lower-concrete}`: when `(1 - 2 * y) * (2 * x - 1) ≤ 0`,
the maximum equals `sin(π * U) ^ x`. -/
theorem prop_2d_lower_concrete_max_eq_left {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1)
    (hU : (x ^ 2 + x * y - y ^ 2) / x ∈ Ioo 0 1)
    (hV : (x ^ 2 + x * y - y + y ^ 2) / x ∈ Ioo 0 1)
    (hcond : (1 - 2 * y) * (2 * x - 1) ≤ 0) :
    max (Real.sin (Real.pi * ((x ^ 2 + x * y - y ^ 2) / x)) ^ x)
        (Real.sin (Real.pi * ((x ^ 2 + x * y - y + y ^ 2) / x)) ^ x) =
      Real.sin (Real.pi * ((x ^ 2 + x * y - y ^ 2) / x)) ^ x := by
  rcases concrete2DLower_eq_means x y with ⟨hU_eq, hV_eq, hexp⟩
  have hU' : lowerMean2D₀ (x + y) y x y ∈ Ioo 0 1 := by rwa [← hU_eq]
  have hV' : lowerMean2D₁ (x + y) y x y ∈ Ioo 0 1 := by rwa [← hV_eq]
  have h := max_sin_pi_lowerMean2D_eq_left hy.1 (lt_add_of_pos_left y hx.1) hU' hV' hcond
  rwa [← hU_eq, ← hV_eq, hexp] at h

/-- Branch 2 of `\label{prop:2d-lower-concrete}`: when `(1 - 2 * y) * (2 * x - 1) ≥ 0`,
the maximum equals `sin(π * V) ^ x`. -/
theorem prop_2d_lower_concrete_max_eq_right {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1)
    (hU : (x ^ 2 + x * y - y ^ 2) / x ∈ Ioo 0 1)
    (hV : (x ^ 2 + x * y - y + y ^ 2) / x ∈ Ioo 0 1)
    (hcond : (1 - 2 * y) * (2 * x - 1) ≥ 0) :
    max (Real.sin (Real.pi * ((x ^ 2 + x * y - y ^ 2) / x)) ^ x)
        (Real.sin (Real.pi * ((x ^ 2 + x * y - y + y ^ 2) / x)) ^ x) =
      Real.sin (Real.pi * ((x ^ 2 + x * y - y + y ^ 2) / x)) ^ x := by
  rcases concrete2DLower_eq_means x y with ⟨hU_eq, hV_eq, hexp⟩
  have hU' : lowerMean2D₀ (x + y) y x y ∈ Ioo 0 1 := by rwa [← hU_eq]
  have hV' : lowerMean2D₁ (x + y) y x y ∈ Ioo 0 1 := by rwa [← hV_eq]
  have h := max_sin_pi_lowerMean2D_eq_right hy.1 (lt_add_of_pos_left y hx.1) hU' hV' hcond
  rwa [← hU_eq, ← hV_eq, hexp] at h

/-- Piecewise formula for `\label{prop:2d-lower-concrete}`. -/
theorem prop_2d_lower_concrete_max_eq_ite {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1)
    (hU : (x ^ 2 + x * y - y ^ 2) / x ∈ Ioo 0 1)
    (hV : (x ^ 2 + x * y - y + y ^ 2) / x ∈ Ioo 0 1) :
    max (Real.sin (Real.pi * ((x ^ 2 + x * y - y ^ 2) / x)) ^ x)
        (Real.sin (Real.pi * ((x ^ 2 + x * y - y + y ^ 2) / x)) ^ x) =
      if (1 - 2 * y) * (2 * x - 1) ≤ 0 then
        Real.sin (Real.pi * ((x ^ 2 + x * y - y ^ 2) / x)) ^ x
      else
        Real.sin (Real.pi * ((x ^ 2 + x * y - y + y ^ 2) / x)) ^ x := by
  split_ifs with h
  · exact prop_2d_lower_concrete_max_eq_left hx hy hU hV h
  · push Not at h
    exact prop_2d_lower_concrete_max_eq_right hx hy hU hV h.le

end Concrete2DLower

/-! ### Section 5.3: Three-Dimensional Upper Bound Example -/

section Concrete3DUpper

private lemma concrete3DUpper_eq_means (x y z : ℝ) :
    (x ^ 2 + y ^ 2 + z ^ 2) / (x + y + z) = upperMean3D₀₀ x y z x y z ∧
    (x ^ 2 + y ^ 2 + z * (1 - z)) / (x + y + z) = upperMean3D₀₁ x y z x y z ∧
    (x ^ 2 + y * (1 - y) + z ^ 2) / (x + y + z) = upperMean3D₁₀ x y z x y z ∧
    (x * (1 - x) + y ^ 2 + z ^ 2) / (x + y + z) = upperMean3D₁₁ x y z x y z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [upperMean3D₀₀_def]; ring_nf
  · rw [upperMean3D₀₁_def]; ring_nf
  · rw [upperMean3D₁₀_def]; ring_nf
  · rw [upperMean3D₁₁_def]; ring_nf

/-- Automatic open-interval membership of `U₀₀, U₀₁, U₁₀, U₁₁` in `\label{prop:3D-prodexamp}`
for all `x, y, z ∈ (0, 1)`. -/
theorem concrete3DUpper_means_mem_Ioo {x y z : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (hz : z ∈ Ioo 0 1) :
    (x ^ 2 + y ^ 2 + z ^ 2) / (x + y + z) ∈ Ioo 0 1 ∧
    (x ^ 2 + y ^ 2 + z * (1 - z)) / (x + y + z) ∈ Ioo 0 1 ∧
    (x ^ 2 + y * (1 - y) + z ^ 2) / (x + y + z) ∈ Ioo 0 1 ∧
    (x * (1 - x) + y ^ 2 + z ^ 2) / (x + y + z) ∈ Ioo 0 1 := by
  rcases concrete3DUpper_eq_means x y z with ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩
  rw [h₀₀, h₀₁, h₁₀, h₁₁]
  exact ⟨upperMean3D₀₀_mem_Ioo hx.1 hy.1 hz.1 hx hy hz,
    upperMean3D₀₁_mem_Ioo hx.1 hy.1 hz.1 hx hy hz,
    upperMean3D₁₀_mem_Ioo hx.1 hy.1 hz.1 hx hy hz,
    upperMean3D₁₁_mem_Ioo hx.1 hy.1 hz.1 hx hy hz⟩

/-- **Concrete three-dimensional upper bound** (`\label{prop:3D-prodexamp}`):
for `x, y, z ∈ (0, 1)`, `sin(π * x) ^ x * sin(π * y) ^ y * sin(π * z) ^ z ≤ min {sin(π * U_ab) ^
(x + y + z)}`. -/
theorem prop_3d_prodexamp {x y z : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (hz : z ∈ Ioo 0 1) :
    Real.sin (Real.pi * x) ^ x * Real.sin (Real.pi * y) ^ y * Real.sin (Real.pi * z) ^ z ≤
      min (Real.sin (Real.pi * ((x ^ 2 + y ^ 2 + z ^ 2) / (x + y + z))) ^ (x + y + z))
        (min (Real.sin (Real.pi * ((x ^ 2 + y ^ 2 + z * (1 - z)) / (x + y + z))) ^ (x + y + z))
          (min (Real.sin (Real.pi * ((x ^ 2 + y * (1 - y) + z ^ 2) / (x + y + z))) ^
              (x + y + z))
            (Real.sin (Real.pi * ((x * (1 - x) + y ^ 2 + z ^ 2) / (x + y + z))) ^
              (x + y + z)))) := by
  rcases concrete3DUpper_eq_means x y z with ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩
  rw [h₀₀, h₀₁, h₁₀, h₁₁]
  exact prod_sin_pi_3d_le_min hx.1 hy.1 hz.1 hx hy hz
    (upperMean3D₀₀_mem_Ioo hx.1 hy.1 hz.1 hx hy hz)
    (upperMean3D₀₁_mem_Ioo hx.1 hy.1 hz.1 hx hy hz)
    (upperMean3D₁₀_mem_Ioo hx.1 hy.1 hz.1 hx hy hz)
    (upperMean3D₁₁_mem_Ioo hx.1 hy.1 hz.1 hx hy hz)

end Concrete3DUpper

/-! ### Section 5.4: Three-Dimensional Lower Bound `(+, -, -)` Example -/

section Concrete3DLowerMMinus

private lemma concrete3DLowerMMinus_eq_means {x : ℝ} (hx0 : x ≠ 0) (y z : ℝ) :
    (x ^ 2 + x * y + x * z - y ^ 2 - z ^ 2) / x = lowerMMinusMean₀₀ (x + y + z) y z x y z ∧
    (x ^ 2 + x * y + x * z - y + y ^ 2 - z ^ 2) / x = lowerMMinusMean₀₁ (x + y + z) y z x y z ∧
    (x ^ 2 + x * y + x * z - y ^ 2 - z + z ^ 2) / x = lowerMMinusMean₁₀ (x + y + z) y z x y z ∧
    (x ^ 2 + x * y + x * z - y + y ^ 2 - z + z ^ 2) / x =
      1 - lowerMMinusMean₁₁ (x + y + z) y z x y z ∧
    (x + y + z) - y - z = x := by
  refine ⟨?_, ?_, ?_, ?_, by ring⟩
  · rw [lowerMMinusMean₀₀_def]
    have h : (x + y + z) - y - z = x := by ring
    rw [h]; ring_nf
  · rw [lowerMMinusMean₀₁_def]
    have h : (x + y + z) - y - z = x := by ring
    rw [h]; ring_nf
  · rw [lowerMMinusMean₁₀_def]
    have h : (x + y + z) - y - z = x := by ring
    rw [h]; ring_nf
  · rw [lowerMMinusMean₁₁_def]
    have h : (x + y + z) - y - z = x := by ring
    rw [h]
    field_simp [hx0]
    ring

/-- **Concrete three-dimensional `(+, -, -)` lower bound**
(`\label{prop:3d-lower-mminus-concrete}`): for `x, y, z ∈ (0, 1)` with all four means in `(0, 1)`,
`max {B_U, B_V, B_W, B_Z} ≤ sin(π * x) ^ (x + y + z) / (sin(π * y) ^ y * sin(π * z) ^ z)`.
Note that the fourth mean `U₁₁` defined in `MSWJuly2026.tex` line 808 satisfies
`U₁₁ = 1 - lowerMMinusMean₁₁ (x + y + z) y z x y z`, so `sin(π * U₁₁)` equals
`sin(π * lowerMMinusMean₁₁ (x + y + z) y z x y z)` and the inequality holds verbatim. -/
theorem prop_3d_lower_mminus_concrete {x y z : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (hz : z ∈ Ioo 0 1)
    (h₀₀ : (x ^ 2 + x * y + x * z - y ^ 2 - z ^ 2) / x ∈ Ioo 0 1)
    (h₀₁ : (x ^ 2 + x * y + x * z - y + y ^ 2 - z ^ 2) / x ∈ Ioo 0 1)
    (h₁₀ : (x ^ 2 + x * y + x * z - y ^ 2 - z + z ^ 2) / x ∈ Ioo 0 1)
    (h₁₁ : (x ^ 2 + x * y + x * z - y + y ^ 2 - z + z ^ 2) / x ∈ Ioo 0 1) :
    max (Real.sin (Real.pi * ((x ^ 2 + x * y + x * z - y ^ 2 - z ^ 2) / x)) ^ x)
      (max (Real.sin (Real.pi * ((x ^ 2 + x * y + x * z - y + y ^ 2 - z ^ 2) / x)) ^ x)
        (max (Real.sin (Real.pi * ((x ^ 2 + x * y + x * z - y ^ 2 - z + z ^ 2) / x)) ^ x)
          (Real.sin (Real.pi *
            ((x ^ 2 + x * y + x * z - y + y ^ 2 - z + z ^ 2) / x)) ^ x))) ≤
      Real.sin (Real.pi * x) ^ (x + y + z) /
        (Real.sin (Real.pi * y) ^ y * Real.sin (Real.pi * z) ^ z) := by
  rcases concrete3DLowerMMinus_eq_means hx.1.ne' y z with ⟨e₀₀, e₀₁, e₁₀, e₁₁, hexp⟩
  have m₀₀ : lowerMMinusMean₀₀ (x + y + z) y z x y z ∈ Ioo 0 1 := by rwa [← e₀₀]
  have m₀₁ : lowerMMinusMean₀₁ (x + y + z) y z x y z ∈ Ioo 0 1 := by rwa [← e₀₁]
  have m₁₀ : lowerMMinusMean₁₀ (x + y + z) y z x y z ∈ Ioo 0 1 := by rwa [← e₁₀]
  have m₁₁ : lowerMMinusMean₁₁ (x + y + z) y z x y z ∈ Ioo 0 1 := by
    rw [e₁₁] at h₁₁
    exact ⟨by linarith [h₁₁.2], by linarith [h₁₁.1]⟩
  have hsin₁₁ :
      Real.sin (Real.pi * ((x ^ 2 + x * y + x * z - y + y ^ 2 - z + z ^ 2) / x)) =
        Real.sin (Real.pi * lowerMMinusMean₁₁ (x + y + z) y z x y z) := by
    rw [e₁₁, mul_sub, mul_one, Real.sin_pi_sub]
  have h := max_sin_pi_3d_lowerMMinus_le_div hy.1 hz.1 (by linarith [hx.1]) hx hy hz
    m₀₀ m₀₁ m₁₀ m₁₁
  rwa [← e₀₀, ← e₀₁, ← e₁₀, ← hsin₁₁, hexp] at h

end Concrete3DLowerMMinus

/-! ### Section 5.5: Repaired Three-Dimensional Lower Bound `(+, +, -)` Example -/

section Concrete3DLowerPPMinus

private lemma concrete3DLowerPPMinus_eq_means {x y z : ℝ}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : 0 < x + y) (hxyz : z < x + y) :
    (x * (x + y) - z ^ 2) / (x + y - z) = lowerMean2D₀ x ((x / (x + y)) * z) x z ∧
    (x * (x + y) - z * (1 - z)) / (x + y - z) = lowerMean2D₁ x ((x / (x + y)) * z) x z ∧
    (y * (x + y) - z ^ 2) / (x + y - z) = lowerMean2D₀ y ((y / (x + y)) * z) y z ∧
    (y * (x + y) - z * (1 - z)) / (x + y - z) = lowerMean2D₁ y ((y / (x + y)) * z) y z := by
  have hdiff : x + y - z ≠ 0 := (sub_pos.mpr hxyz).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lowerMean2D₀_def]
    field_simp [hx0, hxy.ne', hdiff]
  · rw [lowerMean2D₁_def]
    field_simp [hx0, hxy.ne', hdiff]
  · rw [lowerMean2D₀_def]
    field_simp [hy0, hxy.ne', hdiff]
  · rw [lowerMean2D₁_def]
    field_simp [hy0, hxy.ne', hdiff]

/-- **Repaired concrete three-dimensional `(+, +, -)` lower bound**
(`\label{prop:3d-lower-ppminus-concrete}`): for `x, y, z ∈ (0, 1)` with `x + y > z`, splitting `z`
proportionally as `z₁ = (x / (x + y)) * z` and `z₂ = (y / (x + y)) * z` yields the four means
`U₁ = (x * (x + y) - z ^ 2) / (x + y - z)`, `V₁ = (x * (x + y) - z * (1 - z)) / (x + y - z)`,
`U₂ = (y * (x + y) - z ^ 2) / (x + y - z)`, `V₂ = (y * (x + y) - z * (1 - z)) / (x + y - z)`,
and whenever `U₁, V₁, U₂, V₂ ∈ (0, 1)`,
`max (sin(π * U₁) ^ (x - z₁)) (sin(π * V₁) ^ (x - z₁)) * max (sin(π * U₂) ^ (y - z₂))
(sin(π * V₂) ^ (y - z₂)) ≤ sin(π * x) ^ x * sin(π * y) ^ y / sin(π * z) ^ z`. -/
theorem prop_3d_lower_ppminus_concrete {x y z : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (hz : z ∈ Ioo 0 1) (hxyz : z < x + y)
    (hU₁ : (x * (x + y) - z ^ 2) / (x + y - z) ∈ Ioo 0 1)
    (hV₁ : (x * (x + y) - z * (1 - z)) / (x + y - z) ∈ Ioo 0 1)
    (hU₂ : (y * (x + y) - z ^ 2) / (x + y - z) ∈ Ioo 0 1)
    (hV₂ : (y * (x + y) - z * (1 - z)) / (x + y - z) ∈ Ioo 0 1) :
    max (Real.sin (Real.pi * ((x * (x + y) - z ^ 2) / (x + y - z))) ^
          (x - (x / (x + y)) * z))
        (Real.sin (Real.pi * ((x * (x + y) - z * (1 - z)) / (x + y - z))) ^
          (x - (x / (x + y)) * z)) *
      max (Real.sin (Real.pi * ((y * (x + y) - z ^ 2) / (x + y - z))) ^
            (y - (y / (x + y)) * z))
          (Real.sin (Real.pi * ((y * (x + y) - z * (1 - z)) / (x + y - z))) ^
            (y - (y / (x + y)) * z)) ≤
      Real.sin (Real.pi * x) ^ x * Real.sin (Real.pi * y) ^ y / Real.sin (Real.pi * z) ^ z := by
  have hxy : 0 < x + y := add_pos hx.1 hy.1
  rcases concrete3DLowerPPMinus_eq_means hx.1.ne' hy.1.ne' hxy hxyz with ⟨eU₁, eV₁, eU₂, eV₂⟩
  rw [eU₁, eV₁, eU₂, eV₂]
  exact sin_pi_3d_lowerPPMinus_prop_le_div hx.1 hy.1 hz.1 hxyz hx hy hz
    (by rwa [← eU₁]) (by rwa [← eV₁]) (by rwa [← eU₂]) (by rwa [← eV₂])

end Concrete3DLowerPPMinus

/-! ### Intended-Domain Joint-Satisfiability Witnesses -/

section NonVacuityWitnesses

/-- Joint satisfiability of `\label{cor:2d-upper}` and `\label{prop:2d-upper-concrete}` at
`(x, y) = (3/10, 7/10)` (Table 1, row 1). -/
theorem witness_2d_upper_table1_row1 :
    let x : ℝ := 3 / 10
    let y : ℝ := 7 / 10
    x ∈ Ioo 0 1 ∧ y ∈ Ioo 0 1 ∧
    upperMean2D₀ (x + y) y x y ∈ Ioo 0 1 ∧
    upperMean2D₁ (x + y) y x y ∈ Ioo 0 1 ∧
    Real.sin (Real.pi * x) ^ (x + y) * Real.sin (Real.pi * y) ^ y ≤
      min (Real.sin (Real.pi * upperMean2D₀ (x + y) y x y) ^ ((x + y) + y))
        (Real.sin (Real.pi * upperMean2D₁ (x + y) y x y) ^ ((x + y) + y)) := by
  dsimp only
  have hx : (3 / 10 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hy : (7 / 10 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hβ : (0 : ℝ) < 3 / 10 + 7 / 10 := by norm_num
  have hU := upperMean2D₀_mem_Ioo hβ hy.1 hx hy
  have hV := upperMean2D₁_mem_Ioo hβ hy.1 hx hy
  exact ⟨hx, hy, hU, hV, sin_pi_rpow_mul_le_min_upperMean2D hβ hy.1 hx hy hU hV⟩

/-- Joint satisfiability of `\label{cor:2d-lower}` and `\label{prop:2d-lower-concrete}` at
`(x, y) = (3/5, 3/10)` (Table 2, row 1). -/
theorem witness_2d_lower_table2_row1 :
    let x : ℝ := 3 / 5
    let y : ℝ := 3 / 10
    x ∈ Ioo 0 1 ∧ y ∈ Ioo 0 1 ∧
    lowerMean2D₀ (x + y) y x y ∈ Ioo 0 1 ∧
    lowerMean2D₁ (x + y) y x y ∈ Ioo 0 1 ∧
    max (Real.sin (Real.pi * lowerMean2D₀ (x + y) y x y) ^ ((x + y) - y))
        (Real.sin (Real.pi * lowerMean2D₁ (x + y) y x y) ^ ((x + y) - y)) ≤
      Real.sin (Real.pi * x) ^ (x + y) / Real.sin (Real.pi * y) ^ y := by
  dsimp only
  have hx : (3 / 5 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hy : (3 / 10 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hU : lowerMean2D₀ (3 / 5 + 3 / 10) (3 / 10) (3 / 5) (3 / 10) ∈ Ioo 0 1 := by
    rw [lowerMean2D₀_def]; constructor <;> norm_num
  have hV : lowerMean2D₁ (3 / 5 + 3 / 10) (3 / 10) (3 / 5) (3 / 10) ∈ Ioo 0 1 := by
    rw [lowerMean2D₁_def]; constructor <;> norm_num
  exact ⟨hx, hy, hU, hV, max_sin_pi_lowerMean2D_le_div hy.1 (by norm_num) hx hy hU hV⟩

/-- Joint satisfiability of `\label{cor:3d-upper}` and `\label{prop:3D-prodexamp}` at
`(x, y, z) = (1/5, 2/5, 3/5)` (Table 3, row 1). -/
theorem witness_3d_upper_table3_row1 :
    let x : ℝ := 1 / 5
    let y : ℝ := 2 / 5
    let z : ℝ := 3 / 5
    x ∈ Ioo 0 1 ∧ y ∈ Ioo 0 1 ∧ z ∈ Ioo 0 1 ∧
    upperMean3D₀₀ x y z x y z ∈ Ioo 0 1 ∧
    upperMean3D₀₁ x y z x y z ∈ Ioo 0 1 ∧
    upperMean3D₁₀ x y z x y z ∈ Ioo 0 1 ∧
    upperMean3D₁₁ x y z x y z ∈ Ioo 0 1 ∧
    Real.sin (Real.pi * x) ^ x * Real.sin (Real.pi * y) ^ y * Real.sin (Real.pi * z) ^ z ≤
      min (Real.sin (Real.pi * upperMean3D₀₀ x y z x y z) ^ (x + y + z))
        (min (Real.sin (Real.pi * upperMean3D₀₁ x y z x y z) ^ (x + y + z))
          (min (Real.sin (Real.pi * upperMean3D₁₀ x y z x y z) ^ (x + y + z))
            (Real.sin (Real.pi * upperMean3D₁₁ x y z x y z) ^ (x + y + z)))) := by
  dsimp only
  have hx : (1 / 5 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hy : (2 / 5 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hz : (3 / 5 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have h₀₀ := upperMean3D₀₀_mem_Ioo hx.1 hy.1 hz.1 hx hy hz
  have h₀₁ := upperMean3D₀₁_mem_Ioo hx.1 hy.1 hz.1 hx hy hz
  have h₁₀ := upperMean3D₁₀_mem_Ioo hx.1 hy.1 hz.1 hx hy hz
  have h₁₁ := upperMean3D₁₁_mem_Ioo hx.1 hy.1 hz.1 hx hy hz
  exact ⟨hx, hy, hz, h₀₀, h₀₁, h₁₀, h₁₁,
    prod_sin_pi_3d_le_min hx.1 hy.1 hz.1 hx hy hz h₀₀ h₀₁ h₁₀ h₁₁⟩

/-- Joint satisfiability of `\label{cor:3d-lower-mminus}` and
`\label{prop:3d-lower-mminus-concrete}` at `(x, y, z) = (1/2, 1/5, 3/20)` (Table 4, row 1). -/
theorem witness_3d_lower_mminus_table4_row1 :
    let x : ℝ := 1 / 2
    let y : ℝ := 1 / 5
    let z : ℝ := 3 / 20
    x ∈ Ioo 0 1 ∧ y ∈ Ioo 0 1 ∧ z ∈ Ioo 0 1 ∧
    lowerMMinusMean₀₀ (x + y + z) y z x y z ∈ Ioo 0 1 ∧
    lowerMMinusMean₀₁ (x + y + z) y z x y z ∈ Ioo 0 1 ∧
    lowerMMinusMean₁₀ (x + y + z) y z x y z ∈ Ioo 0 1 ∧
    lowerMMinusMean₁₁ (x + y + z) y z x y z ∈ Ioo 0 1 ∧
    max (Real.sin (Real.pi * lowerMMinusMean₀₀ (x + y + z) y z x y z) ^ ((x + y + z) - y - z))
      (max (Real.sin (Real.pi * lowerMMinusMean₀₁ (x + y + z) y z x y z) ^ ((x + y + z) - y - z))
        (max (Real.sin (Real.pi * lowerMMinusMean₁₀ (x + y + z) y z x y z) ^
            ((x + y + z) - y - z))
          (Real.sin (Real.pi * lowerMMinusMean₁₁ (x + y + z) y z x y z) ^
            ((x + y + z) - y - z)))) ≤
      Real.sin (Real.pi * x) ^ (x + y + z) /
        (Real.sin (Real.pi * y) ^ y * Real.sin (Real.pi * z) ^ z) := by
  dsimp only
  have hx : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hy : (1 / 5 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hz : (3 / 20 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have h₀₀ : lowerMMinusMean₀₀ (1 / 2 + 1 / 5 + 3 / 20) (1 / 5) (3 / 20)
      (1 / 2) (1 / 5) (3 / 20) ∈ Ioo 0 1 := by
    rw [lowerMMinusMean₀₀_def]; constructor <;> norm_num
  have h₀₁ : lowerMMinusMean₀₁ (1 / 2 + 1 / 5 + 3 / 20) (1 / 5) (3 / 20)
      (1 / 2) (1 / 5) (3 / 20) ∈ Ioo 0 1 := by
    rw [lowerMMinusMean₀₁_def]; constructor <;> norm_num
  have h₁₀ : lowerMMinusMean₁₀ (1 / 2 + 1 / 5 + 3 / 20) (1 / 5) (3 / 20)
      (1 / 2) (1 / 5) (3 / 20) ∈ Ioo 0 1 := by
    rw [lowerMMinusMean₁₀_def]; constructor <;> norm_num
  have h₁₁ : lowerMMinusMean₁₁ (1 / 2 + 1 / 5 + 3 / 20) (1 / 5) (3 / 20)
      (1 / 2) (1 / 5) (3 / 20) ∈ Ioo 0 1 := by
    rw [lowerMMinusMean₁₁_def]; constructor <;> norm_num
  exact ⟨hx, hy, hz, h₀₀, h₀₁, h₁₀, h₁₁,
    max_sin_pi_3d_lowerMMinus_le_div hy.1 hz.1 (by norm_num) hx hy hz h₀₀ h₀₁ h₁₀ h₁₁⟩

/-- Joint satisfiability of the repaired proportional-splitting `(+, +, -)` bound
(`sin_pi_3d_lowerPPMinus_prop_le_div` and `prop_3d_lower_ppminus_concrete`) at
`(x, y, z) = (2/5, 1/2, 1/5)` (Table 5, row 1). -/
theorem witness_3d_lower_ppminus_table5_row1 :
    let x : ℝ := 2 / 5
    let y : ℝ := 1 / 2
    let z : ℝ := 1 / 5
    x ∈ Ioo 0 1 ∧ y ∈ Ioo 0 1 ∧ z ∈ Ioo 0 1 ∧ z < x + y ∧
    (x * (x + y) - z ^ 2) / (x + y - z) ∈ Ioo 0 1 ∧
    (x * (x + y) - z * (1 - z)) / (x + y - z) ∈ Ioo 0 1 ∧
    (y * (x + y) - z ^ 2) / (x + y - z) ∈ Ioo 0 1 ∧
    (y * (x + y) - z * (1 - z)) / (x + y - z) ∈ Ioo 0 1 ∧
    max (Real.sin (Real.pi * ((x * (x + y) - z ^ 2) / (x + y - z))) ^
          (x - (x / (x + y)) * z))
        (Real.sin (Real.pi * ((x * (x + y) - z * (1 - z)) / (x + y - z))) ^
          (x - (x / (x + y)) * z)) *
      max (Real.sin (Real.pi * ((y * (x + y) - z ^ 2) / (x + y - z))) ^
            (y - (y / (x + y)) * z))
          (Real.sin (Real.pi * ((y * (x + y) - z * (1 - z)) / (x + y - z))) ^
            (y - (y / (x + y)) * z)) ≤
      Real.sin (Real.pi * x) ^ x * Real.sin (Real.pi * y) ^ y / Real.sin (Real.pi * z) ^ z := by
  dsimp only
  have hx : (2 / 5 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hy : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hz : (1 / 5 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hxyz : (1 / 5 : ℝ) < 2 / 5 + 1 / 2 := by norm_num
  have hU₁ : ((2 / 5 : ℝ) * (2 / 5 + 1 / 2) - (1 / 5) ^ 2) / (2 / 5 + 1 / 2 - 1 / 5) ∈ Ioo 0 1 :=
    ⟨by norm_num, by norm_num⟩
  have hV₁ :
      ((2 / 5 : ℝ) * (2 / 5 + 1 / 2) - (1 / 5) * (1 - 1 / 5)) / (2 / 5 + 1 / 2 - 1 / 5) ∈
        Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hU₂ : ((1 / 2 : ℝ) * (2 / 5 + 1 / 2) - (1 / 5) ^ 2) / (2 / 5 + 1 / 2 - 1 / 5) ∈ Ioo 0 1 :=
    ⟨by norm_num, by norm_num⟩
  have hV₂ :
      ((1 / 2 : ℝ) * (2 / 5 + 1 / 2) - (1 / 5) * (1 - 1 / 5)) / (2 / 5 + 1 / 2 - 1 / 5) ∈
        Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨hx, hy, hz, hxyz, hU₁, hV₁, hU₂, hV₂,
    prop_3d_lower_ppminus_concrete hx hy hz hxyz hU₁ hV₁ hU₂ hV₂⟩

end NonVacuityWitnesses

/-! ### Compiling Counterexamples for the Five Amended Statements -/

section ErrataCounterexamples

/-- **Counterexample 1 (`\label{lem:reverseholder}`, `MSWJuly2026.tex`, lines 124--132)**:
when `p = ![1/2, 1/2, -1/3]` (so `p_k ≠ 0`, `∑ 1/p_k = 1`, and at least one `p_k ∈ (0, 1)`),
on `Fin 2` with `Measure.count` and positive functions `f₀ = ![1, 1/100]`, `f₁ = ![1/100, 1]`,
`f₂ = ![1, 1]`, the LHS integral is `1 / 50 = 1600 / 80000` while the RHS product is
`14641 / 80000`. -/
theorem erratum_reverseholder_counterexample :
    ∃ (f : Fin 3 → Fin 2 → ℝ) (p : Fin 3 → ℝ),
      (∀ k, Measurable (f k)) ∧
      (∀ k ω, 0 < f k ω) ∧
      (∀ k, Integrable (fun ω ↦ f k ω ^ p k) Measure.count) ∧
      (∀ k, p k ≠ 0) ∧
      (∑ k : Fin 3, 1 / p k = 1) ∧
      (∃ k : Fin 3, p k ∈ Ioo 0 1) ∧
      ∫ ω, (∏ k : Fin 3, f k ω) ∂Measure.count <
        ∏ k : Fin 3, (∫ ω, f k ω ^ p k ∂Measure.count) ^ (1 / p k) := by
  let f : Fin 3 → Fin 2 → ℝ :=
    ![fun i ↦ if i = 0 then 1 else 1 / 100,
      fun i ↦ if i = 0 then 1 / 100 else 1,
      fun _ ↦ 1]
  let p : Fin 3 → ℝ := ![1 / 2, 1 / 2, -1 / 3]
  refine ⟨f, p, fun k ↦ Measurable.of_discrete, ?_, fun k ↦ Integrable.of_finite, ?_, ?_, ?_, ?_⟩
  · intro k ω
    fin_cases k <;> fin_cases ω <;> dsimp [f] <;> norm_num
  · intro k
    fin_cases k <;> dsimp [p] <;> norm_num
  · rw [Fin.sum_univ_three]
    dsimp [p]
    norm_num
  · refine ⟨0, ?_⟩
    dsimp [p]
    constructor <;> norm_num
  · rw [MeasureTheory.integral_count]
    have hlhs : (∑ a : Fin 2, ∏ k : Fin 3, f k a) = 1 / 50 := by
      rw [Fin.sum_univ_two, Fin.prod_univ_three, Fin.prod_univ_three]
      dsimp [f]
      norm_num
    rw [hlhs, Fin.prod_univ_three]
    have h100 : (1 / 100 : ℝ) ^ (1 / 2 : ℝ) = 1 / 10 := by
      rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
        ← Real.rpow_mul (by norm_num), show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hint0 : (∫ ω, f 0 ω ^ p 0 ∂Measure.count) ^ (1 / p 0) = 121 / 100 := by
      rw [MeasureTheory.integral_count, Fin.sum_univ_two]
      dsimp [f, p]
      simp only [Real.one_rpow, h100]
      rw [show (1 / (1 / 2 : ℝ)) = (2 : ℝ) by norm_num, Real.rpow_two]
      norm_num
    have hint1 : (∫ ω, f 1 ω ^ p 1 ∂Measure.count) ^ (1 / p 1) = 121 / 100 := by
      rw [MeasureTheory.integral_count, Fin.sum_univ_two]
      dsimp [f, p]
      simp only [Real.one_rpow, h100]
      rw [show (1 / (1 / 2 : ℝ)) = (2 : ℝ) by norm_num, Real.rpow_two]
      norm_num
    have hint2 : (∫ ω, f 2 ω ^ p 2 ∂Measure.count) ^ (1 / p 2) = 1 / 8 := by
      rw [MeasureTheory.integral_count, Fin.sum_univ_two]
      dsimp [f, p]
      simp only [Real.one_rpow]
      have h23 : (2 : ℝ) ^ (3 : ℝ) = 8 := by
        have hnat : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
        rw [hnat, Real.rpow_natCast]
        norm_num
      rw [show (1 + 1 : ℝ) = 2 by norm_num, show (1 / (-1 / 3 : ℝ)) = -(3 : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), h23]
      norm_num
    rw [hint0, hint1, hint2]
    norm_num

/-- **Counterexample 2 (`\label{thm:lower-main}`, `MSWJuly2026.tex`, lines 289--303)**:
for `n = 3, k = 2`, weights `α = ![1, 3, 2]` (excess weight `A = 1 + 3 - 2 = 2 > 0`), angles
`x = ![1/6, 1/2, 1/2]`, and `(E, F) = (∅, ∅)`, the reflection mean is `M = 1/3 ∈ (0, 1)`, so
the LHS is `sin(π/3)^2 = 3/4`, whereas the RHS ratio is `sin(π/6)^1 * sin(π/2)^3 / sin(π/2)^2
= 1/2 < 3/4`. -/
theorem erratum_lower_main_counterexample :
    ∃ (α : Fin 3 → ℝ) (x : Fin 3 → ℝ),
      (∀ i, 0 < α i) ∧
      0 < lowerExcessWeight α 2 ∧
      (∀ i, x i ∈ Ioo 0 1) ∧
      lowerReflectionMean α 2 ∅ ∅ x ∈ Ioo 0 1 ∧
      (∏ i ∈ numIndices 3 2, Real.sin (Real.pi * x i) ^ α i) /
          (∏ j ∈ denIndices 3 2, Real.sin (Real.pi * x j) ^ α j) <
        Real.sin (Real.pi * lowerReflectionMean α 2 ∅ ∅ x) ^ lowerExcessWeight α 2 := by
  let α : Fin 3 → ℝ := ![1, 3, 2]
  let x : Fin 3 → ℝ := ![1 / 6, 1 / 2, 1 / 2]
  have hnum : numIndices 3 2 = {0, 1} := by
    ext i; fin_cases i <;> simp [numIndices_def]
  have hden : denIndices 3 2 = {2} := by
    ext i; fin_cases i <;> simp [denIndices_def]
  have hexcess : lowerExcessWeight α 2 = 2 := by
    rw [lowerExcessWeight_def, hnum, hden, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
      Finset.sum_singleton]
    dsimp [α]
    norm_num
  have hmean : lowerReflectionMean α 2 ∅ ∅ x = 1 / 3 := by
    rw [lowerReflectionMean_def, hnum, hden, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
      Finset.sum_singleton, hexcess]
    simp only [selectedAngle_empty]
    dsimp [α, x]
    norm_num
  refine ⟨α, x, ?_, by rw [hexcess]; norm_num, ?_, by rw [hmean]; constructor <;> norm_num, ?_⟩
  · intro i; fin_cases i <;> dsimp [α] <;> norm_num
  · intro i; fin_cases i <;> dsimp [x] <;> constructor <;> norm_num
  · rw [hnum, hden, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), Finset.prod_singleton,
      hmean, hexcess]
    dsimp [α, x]
    have hpi6 : Real.pi * (1 / 6 : ℝ) = Real.pi / 6 := by ring
    have hpi2 : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
    have hpi3 : Real.pi * (1 / 3 : ℝ) = Real.pi / 3 := by ring
    have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [hpi6, hpi2, hpi3, Real.sin_pi_div_six, Real.sin_pi_div_two, Real.sin_pi_div_three,
      Real.rpow_one, Real.one_rpow, Real.one_rpow, Real.rpow_two, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num

/-- **Counterexample 3 (`\label{cor:3d-lower-ppminus}`, `MSWJuly2026.tex`, lines 608--618)**:
at `(β, γ, δ) = (1, 3, 2)` and `(x, y, z) = (1/6, 1/2, 1/2)`, all four means `U₀₀, U₀₁, U₁₀, U₁₁`
lie in `{1/3, 2/3} ⊂ (0, 1)`, the maximum on the LHS is `3/4`, and the RHS ratio is `1/2 < 3/4`. -/
theorem erratum_3d_lower_ppminus_counterexample :
    ∃ β γ δ x y z : ℝ,
      0 < β ∧ 0 < γ ∧ 0 < δ ∧ 0 < β + γ - δ ∧
      x ∈ Ioo 0 1 ∧ y ∈ Ioo 0 1 ∧ z ∈ Ioo 0 1 ∧
      lowerPPMinusMean₀₀ β γ δ x y z ∈ Ioo 0 1 ∧
      lowerPPMinusMean₀₁ β γ δ x y z ∈ Ioo 0 1 ∧
      lowerPPMinusMean₁₀ β γ δ x y z ∈ Ioo 0 1 ∧
      lowerPPMinusMean₁₁ β γ δ x y z ∈ Ioo 0 1 ∧
      Real.sin (Real.pi * x) ^ β * Real.sin (Real.pi * y) ^ γ / Real.sin (Real.pi * z) ^ δ <
        max (Real.sin (Real.pi * lowerPPMinusMean₀₀ β γ δ x y z) ^ (β + γ - δ))
          (max (Real.sin (Real.pi * lowerPPMinusMean₀₁ β γ δ x y z) ^ (β + γ - δ))
            (max (Real.sin (Real.pi * lowerPPMinusMean₁₀ β γ δ x y z) ^ (β + γ - δ))
              (Real.sin (Real.pi * lowerPPMinusMean₁₁ β γ δ x y z) ^ (β + γ - δ)))) := by
  refine ⟨1, 3, 2, 1 / 6, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [lowerPPMinusMean₀₀_def]; constructor <;> norm_num
  · rw [lowerPPMinusMean₀₁_def]; constructor <;> norm_num
  · rw [lowerPPMinusMean₁₀_def]; constructor <;> norm_num
  · rw [lowerPPMinusMean₁₁_def]; constructor <;> norm_num
  · have h₀₀ : lowerPPMinusMean₀₀ 1 3 2 (1 / 6) (1 / 2) (1 / 2) = 1 / 3 := by
      rw [lowerPPMinusMean₀₀_def]; norm_num
    have hpi6 : Real.pi * (1 / 6 : ℝ) = Real.pi / 6 := by ring
    have hpi2 : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
    have hpi3 : Real.pi * (1 / 3 : ℝ) = Real.pi / 3 := by ring
    have hrhs :
        Real.sin (Real.pi * (1 / 6)) ^ (1 : ℝ) * Real.sin (Real.pi * (1 / 2)) ^ (3 : ℝ) /
          Real.sin (Real.pi * (1 / 2)) ^ (2 : ℝ) = 1 / 2 := by
      rw [hpi6, hpi2, Real.sin_pi_div_six, Real.sin_pi_div_two,
        Real.rpow_one, Real.one_rpow, Real.one_rpow]
      norm_num
    have hfirst :
        Real.sin (Real.pi * lowerPPMinusMean₀₀ 1 3 2 (1 / 6) (1 / 2) (1 / 2)) ^
          ((1 : ℝ) + 3 - 2) = 3 / 4 := by
      rw [h₀₀, hpi3, Real.sin_pi_div_three, show (1 : ℝ) + 3 - 2 = 2 by norm_num,
        Real.rpow_two, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    calc
      Real.sin (Real.pi * (1 / 6)) ^ (1 : ℝ) * Real.sin (Real.pi * (1 / 2)) ^ (3 : ℝ) /
          Real.sin (Real.pi * (1 / 2)) ^ (2 : ℝ)
        = 1 / 2 := hrhs
      _ < 3 / 4 := by norm_num
      _ = Real.sin (Real.pi * lowerPPMinusMean₀₀ 1 3 2 (1 / 6) (1 / 2) (1 / 2)) ^
            ((1 : ℝ) + 3 - 2) := hfirst.symm
      _ ≤ _ := le_max_left _ _

/-- **Counterexample 4 (`\label{prop:2d-upper-concrete}`, `MSWJuly2026.tex`, lines 676--690)**:
at `(x, y) = (3/10, 7/10)` (Table 1, row 1), `(1 - 2 * y) * (2 * x - 1) = 4/25 ≥ 0`, yet
`min {sin(π * U) ^ (17/10), sin(π * V) ^ (17/10)} = sin(π * V) ^ (17/10) ≠ sin(π * U) ^ (17/10)`
because `U = 79/170`, `V = 3/10`, and `sin(π * (3/10)) < sin(π * (79/170))`. -/
theorem erratum_2d_upper_concrete_counterexample :
    ∃ x y : ℝ,
      x ∈ Ioo 0 1 ∧ y ∈ Ioo 0 1 ∧
      ((x + y) * x + y ^ 2) / (x + 2 * y) ∈ Ioo 0 1 ∧
      ((x + y) * x + y * (1 - y)) / (x + 2 * y) ∈ Ioo 0 1 ∧
      0 ≤ (1 - 2 * y) * (2 * x - 1) ∧
      min (Real.sin (Real.pi * (((x + y) * x + y ^ 2) / (x + 2 * y))) ^ (x + 2 * y))
          (Real.sin (Real.pi * (((x + y) * x + y * (1 - y)) / (x + 2 * y))) ^ (x + 2 * y)) ≠
        Real.sin (Real.pi * (((x + y) * x + y ^ 2) / (x + 2 * y))) ^ (x + 2 * y) := by
  refine ⟨3 / 10, 7 / 10, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  have hU_val :
      ((3 / 10 + 7 / 10) * (3 / 10) + (7 / 10 : ℝ) ^ 2) / (3 / 10 + 2 * (7 / 10)) = 79 / 170 := by
    norm_num
  have hV_val :
      ((3 / 10 + 7 / 10) * (3 / 10) + (7 / 10 : ℝ) * (1 - 7 / 10)) / (3 / 10 + 2 * (7 / 10)) =
        3 / 10 := by
    norm_num
  have hU_mem : (79 / 170 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hV_mem : (3 / 10 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hge : Real.sin (Real.pi * (79 / 170)) ≥ Real.sin (Real.pi * (3 / 10)) := by
    have h1 : Real.pi * (79 / 170 : ℝ) = Real.pi * (79 / 170) / 1 := by ring
    have h2 : Real.pi * (3 / 10 : ℝ) = Real.pi * (3 / 10) / 1 := by ring
    rw [h1, h2, sin_pi_div_ge_iff zero_lt_one hU_mem hV_mem]
    norm_num
  have hne : Real.sin (Real.pi * (79 / 170)) ≠ Real.sin (Real.pi * (3 / 10)) := by
    intro heq
    have h1 : Real.pi * (79 / 170 : ℝ) = Real.pi * (79 / 170) / 1 := by ring
    have h2 : Real.pi * (3 / 10 : ℝ) = Real.pi * (3 / 10) / 1 := by ring
    rw [h1, h2, sin_pi_div_eq_iff zero_lt_one hU_mem hV_mem] at heq
    rcases heq with h | h <;> norm_num at h
  have hlt : Real.sin (Real.pi * (3 / 10)) < Real.sin (Real.pi * (79 / 170)) :=
    lt_of_le_of_ne hge hne.symm
  have hsinV_pos : 0 < Real.sin (Real.pi * (3 / 10)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hV_mem.1)
      (mul_lt_of_lt_one_right Real.pi_pos hV_mem.2)
  have hpow_lt :
      Real.sin (Real.pi * (3 / 10)) ^ (3 / 10 + 2 * (7 / 10) : ℝ) <
        Real.sin (Real.pi * (79 / 170)) ^ (3 / 10 + 2 * (7 / 10) : ℝ) :=
    Real.rpow_lt_rpow hsinV_pos.le hlt (by norm_num)
  rw [hU_val, hV_val, min_eq_right hpow_lt.le]
  exact hpow_lt.ne

/-- **Counterexample 5 (`\label{prop:3d-lower-ppminus-concrete}`, `MSWJuly2026.tex`,
lines 857--867)**: at `(x, y, z) = (1/2, 1/6, 1/3)`, we have `x + y = 2/3 > 1/3 = z` and
`(U₀₀, U₀₁, U₁₀, U₁₁) = (1/2, 5/6, 1/2, 5/6) ∈ (0, 1)^4`, so `C_U = sin(π/2)^(1/3) = 1` and
`max {C_U, C_V, C_W, C_Z} ≥ 1`, whereas `sin(π/2)^(1/2) * sin(π/6)^(1/6) / sin(π/3)^(1/3)
= (2/3)^(1/6) < 1`. -/
theorem erratum_3d_lower_ppminus_concrete_counterexample :
    ∃ x y z : ℝ,
      x ∈ Ioo 0 1 ∧ y ∈ Ioo 0 1 ∧ z ∈ Ioo 0 1 ∧ z < x + y ∧
      (x ^ 2 + y ^ 2 - z ^ 2) / (x + y - z) ∈ Ioo 0 1 ∧
      (x ^ 2 + y * (1 - y) - z ^ 2) / (x + y - z) ∈ Ioo 0 1 ∧
      (x * (1 - x) + y ^ 2 - z ^ 2) / (x + y - z) ∈ Ioo 0 1 ∧
      (x * (1 - x) + y * (1 - y) - z ^ 2) / (x + y - z) ∈ Ioo 0 1 ∧
      Real.sin (Real.pi * x) ^ x * Real.sin (Real.pi * y) ^ y / Real.sin (Real.pi * z) ^ z <
        max (Real.sin (Real.pi * ((x ^ 2 + y ^ 2 - z ^ 2) / (x + y - z))) ^ (x + y - z))
          (max (Real.sin (Real.pi * ((x ^ 2 + y * (1 - y) - z ^ 2) / (x + y - z))) ^
              (x + y - z))
            (max (Real.sin (Real.pi * ((x * (1 - x) + y ^ 2 - z ^ 2) / (x + y - z))) ^
                (x + y - z))
              (Real.sin (Real.pi * ((x * (1 - x) + y * (1 - y) - z ^ 2) / (x + y - z))) ^
                (x + y - z)))) := by
  refine ⟨1 / 2, 1 / 6, 1 / 3,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hpi2 : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
  have hpi6 : Real.pi * (1 / 6 : ℝ) = Real.pi / 6 := by ring
  have hpi3 : Real.pi * (1 / 3 : ℝ) = Real.pi / 3 := by ring
  have hCU :
      Real.sin (Real.pi * (((1 / 2 : ℝ) ^ 2 + (1 / 6) ^ 2 - (1 / 3) ^ 2) /
        (1 / 2 + 1 / 6 - 1 / 3))) ^ (1 / 2 + 1 / 6 - 1 / 3 : ℝ) = 1 := by
    rw [show (((1 / 2 : ℝ) ^ 2 + (1 / 6) ^ 2 - (1 / 3) ^ 2) / (1 / 2 + 1 / 6 - 1 / 3)) = 1 / 2
      by norm_num, hpi2, Real.sin_pi_div_two, Real.one_rpow]
  have hrhs_eq :
      Real.sin (Real.pi * (1 / 2)) ^ (1 / 2 : ℝ) * Real.sin (Real.pi * (1 / 6)) ^ (1 / 6 : ℝ) /
        Real.sin (Real.pi * (1 / 3)) ^ (1 / 3 : ℝ) =
      (1 / 2 : ℝ) ^ (1 / 6 : ℝ) / (√3 / 2) ^ (1 / 3 : ℝ) := by
    rw [hpi2, hpi6, hpi3, Real.sin_pi_div_two, Real.sin_pi_div_six, Real.sin_pi_div_three,
      Real.one_rpow, one_mul]
  have hrhs_lt : (1 / 2 : ℝ) ^ (1 / 6 : ℝ) / (√3 / 2) ^ (1 / 3 : ℝ) < 1 := by
    have hsqrt_pos : (0 : ℝ) < √3 / 2 := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
    have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ (1 / 6 : ℝ) / (√3 / 2) ^ (1 / 3 : ℝ) :=
      div_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hsqrt_pos.le _)
    have hpow6 : ((1 / 2 : ℝ) ^ (1 / 6 : ℝ) / (√3 / 2) ^ (1 / 3 : ℝ)) ^ (6 : ℝ) = 2 / 3 := by
      rw [Real.div_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hsqrt_pos.le _),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hsqrt_pos.le,
        show (1 / 6 : ℝ) * 6 = 1 by norm_num, show (1 / 3 : ℝ) * 6 = 2 by norm_num,
        Real.rpow_one, Real.rpow_two, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    by_contra! hge
    have h1 : (1 : ℝ) ^ (6 : ℝ) ≤
        ((1 / 2 : ℝ) ^ (1 / 6 : ℝ) / (√3 / 2) ^ (1 / 3 : ℝ)) ^ (6 : ℝ) :=
      Real.rpow_le_rpow zero_le_one hge (by norm_num)
    rw [Real.one_rpow, hpow6] at h1
    linarith
  calc
    Real.sin (Real.pi * (1 / 2)) ^ (1 / 2 : ℝ) * Real.sin (Real.pi * (1 / 6)) ^ (1 / 6 : ℝ) /
        Real.sin (Real.pi * (1 / 3)) ^ (1 / 3 : ℝ)
      = (1 / 2 : ℝ) ^ (1 / 6 : ℝ) / (√3 / 2) ^ (1 / 3 : ℝ) := hrhs_eq
    _ < 1 := hrhs_lt
    _ = Real.sin (Real.pi * (((1 / 2 : ℝ) ^ 2 + (1 / 6) ^ 2 - (1 / 3) ^ 2) /
          (1 / 2 + 1 / 6 - 1 / 3))) ^ (1 / 2 + 1 / 6 - 1 / 3 : ℝ) := hCU.symm
    _ ≤ _ := le_max_left _ _

end ErrataCounterexamples

end Papers.arxiv_2607_26092
