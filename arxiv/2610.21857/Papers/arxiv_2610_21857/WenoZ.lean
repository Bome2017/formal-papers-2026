module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Öffner, Michael Redle, Davide
   Torlo, "High-order positivity-preserving well-balanced schemes: combining flux globalization
   with modified Patankar deferred correction methods", arXiv:2610.21857,
   https://arxiv.org/abs/2610.21857. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.WENO
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Fifth-Order Affine-Invariant WENO-Z Interpolation and Dry-Region Characteristic Switching

This module formalizes Appendix A (`\label{secA}`, eqs. `(A.1)`–`(A.2)`) and the dry-region
characteristic switching procedure of Sections 2.2 and 4 of
Öffner, Redle, and Torlo (`arXiv:2610.21857`), building on
`PaperLib.NumericalAnalysis.FiniteVolume.WENO`:
- Five-point stencils `Stencil5 E := Fin 5 → E` (`(Γ_{j-2}, Γ_{j-1}, Γ_j, Γ_{j+1}, Γ_{j+2})`)
  and mirror-symmetric stencil reversal `revStencil5`,
- Parabolic substencil polynomials at cell interfaces `x_{j+1/2}` (`weno5EastPoly`),
  `x_{j-1/2}` (`weno5WestPoly`), and quarter-points `x_{j+1/4}` (`weno5QuarterPlusPoly`),
  `x_{j-1/4}` (`weno5QuarterMinusPoly`),
- Optimal fifth-order linear weights (`weno5InterfaceLinearWeights`, `weno5QuarterLinearWeights`)
  and exact fifth-order linear combination at `x_{j+1/2}`,
- Smoothness indicators `β_{j,0}, β_{j,1}, β_{j,2}` (`weno5SmoothnessIndicators`) and global
  oscillation parameter `τ_5 = |β_{j,2} - β_{j,0}|` (`weno5Tau`), with nonnegativity, vanishing on
  constants, and quadratic affine scaling,
- Affine-invariant WENO-Z nonlinear weights (`aiWenoZWeights` with `p = 2`, default `ε = 10^{-12}`)
  and reconstructions (`aiWenoZEast`, `aiWenoZWest`, `aiWenoZQuarterPlus`, `aiWenoZQuarterMinus`),
  establishing partition of unity, constant reproduction, and exact affine equivariance,
- Dry-region switching equilibrium reconstruction (`switchedEquilibriumRecon`, default
  `ε_1 = 10^{-3}`), proving that constant equilibrium stencils reconstruct identically in both
  wet and dry regimes.

All results are established under standard Lean axioms.

## Main declarations
- `Stencil5`, `revStencil5`: five-point stencil and mirror-symmetric reversal.
- `weno5EastPoly`, `weno5WestPoly`, `weno5QuarterPlusPoly`, `weno5QuarterMinusPoly`: parabolic
  substencil interpolants at `x_{j±1/2}` and `x_{j±1/4}`.
- `weno5InterfaceLinearWeights`, `weno5QuarterLinearWeights`, `weno5East_linear_combination`:
  optimal linear weights and fifth-order linear reconstruction at `x_{j+1/2}`.
- `weno5SmoothnessIndicators`, `weno5Tau`: Jiang–Shu smoothness indicators and `τ_5`.
- `aiWenoZWeights`, `aiWenoZEast`, `aiWenoZWest`, `aiWenoZQuarterPlus`, `aiWenoZQuarterMinus`:
  affine-invariant WENO-Z weights and reconstructions.
- `switchedEquilibriumRecon`, `switchedEquilibriumRecon_const`: dry-region switching equilibrium
  reconstruction and wet/dry well-balanced constant preservation.

## Source correspondence
- `PatankarWB.tex`, Appendix A (`\label{secA}`,
  eqs. `(A.1)`–`(A.2)`, lines 1583–1620), Section 2.2 (`\label{sec2.2}`, eqs. `(2.13)`–`(2.14)`,
  lines 538–546), and Section 4 (`\label{sec4}`, lines 1098–1109).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2610_21857

open scoped BigOperators
open NumericalAnalysis.FiniteVolume

section StencilsAndPolynomials

/-- Five-point stencil `(Γ_{j-2}, Γ_{j-1}, Γ_j, Γ_{j+1}, Γ_{j+2})` indexed by `Fin 5`. -/
abbrev Stencil5 (E : Type*) := Fin 5 → E

/-- Mirror-symmetric reversal `(Γ_{j+2}, Γ_{j+1}, Γ_j, Γ_{j-1}, Γ_{j-2})` of a five-point
stencil (`\label{secA}`, line 1587). -/
def revStencil5 {E : Type*} (Γ : Stencil5 E) : Stencil5 E :=
  fun k ↦ Γ k.rev

@[simp]
theorem revStencil5_apply {E : Type*} (Γ : Stencil5 E) (k : Fin 5) :
    revStencil5 Γ k = Γ k.rev := by
  unfold revStencil5
  rfl

@[simp]
theorem revStencil5_revStencil5 {E : Type*} (Γ : Stencil5 E) :
    revStencil5 (revStencil5 Γ) = Γ := by
  ext k
  simp

@[simp]
theorem revStencil5_const {E : Type*} (c : E) :
    revStencil5 (fun _ : Fin 5 ↦ c) = fun _ ↦ c := by
  ext k
  simp

/-- Parabolic substencil polynomials `P_{j,0}(x_{j+1/2})`, `P_{j,1}(x_{j+1/2})`, and
`P_{j,2}(x_{j+1/2})` at the East cell interface `x_{j+1/2}` (Appendix A, lines 1594–1598). -/
noncomputable def weno5EastPoly {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Γ : Stencil5 E) : Fin 3 → E :=
  ![(3 / 8 : ℝ) • Γ 0 - (5 / 4 : ℝ) • Γ 1 + (15 / 8 : ℝ) • Γ 2,
    -(1 / 8 : ℝ) • Γ 1 + (3 / 4 : ℝ) • Γ 2 + (3 / 8 : ℝ) • Γ 3,
    (3 / 8 : ℝ) • Γ 2 + (3 / 4 : ℝ) • Γ 3 - (1 / 8 : ℝ) • Γ 4]

@[simp]
theorem weno5EastPoly_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (Γ : Stencil5 E) :
    weno5EastPoly Γ 0 = (3 / 8 : ℝ) • Γ 0 - (5 / 4 : ℝ) • Γ 1 + (15 / 8 : ℝ) • Γ 2 := by
  dsimp [weno5EastPoly]

@[simp]
theorem weno5EastPoly_one {E : Type*} [AddCommGroup E] [Module ℝ E] (Γ : Stencil5 E) :
    weno5EastPoly Γ 1 = -(1 / 8 : ℝ) • Γ 1 + (3 / 4 : ℝ) • Γ 2 + (3 / 8 : ℝ) • Γ 3 := by
  dsimp [weno5EastPoly]

@[simp]
theorem weno5EastPoly_two {E : Type*} [AddCommGroup E] [Module ℝ E] (Γ : Stencil5 E) :
    weno5EastPoly Γ 2 = (3 / 8 : ℝ) • Γ 2 + (3 / 4 : ℝ) • Γ 3 - (1 / 8 : ℝ) • Γ 4 := by
  dsimp [weno5EastPoly]

theorem weno5EastPoly_const {E : Type*} [AddCommGroup E] [Module ℝ E] (c : E) (l : Fin 3) :
    weno5EastPoly (fun _ ↦ c) l = c := by
  fin_cases l <;> simp <;> module

theorem weno5EastPoly_affine (a b : ℝ) (Γ : Stencil5 ℝ) (l : Fin 3) :
    weno5EastPoly (fun k ↦ a * Γ k + b) l = a * weno5EastPoly Γ l + b := by
  fin_cases l <;> simp <;> ring

/-- Parabolic substencil polynomials `P_{j,0}(x_{j+1/4})`, `P_{j,1}(x_{j+1/4})`, and
`P_{j,2}(x_{j+1/4})` at the right quarter-point `x_{j+1/4}` (Appendix A, lines 1600–1604). -/
noncomputable def weno5QuarterPlusPoly {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Γ : Stencil5 E) : Fin 3 → E :=
  ![(5 / 32 : ℝ) • Γ 0 - (9 / 16 : ℝ) • Γ 1 + (45 / 32 : ℝ) • Γ 2,
    -(3 / 32 : ℝ) • Γ 1 + (15 / 16 : ℝ) • Γ 2 + (5 / 32 : ℝ) • Γ 3,
    (21 / 32 : ℝ) • Γ 2 + (7 / 16 : ℝ) • Γ 3 - (3 / 32 : ℝ) • Γ 4]

@[simp]
theorem weno5QuarterPlusPoly_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (Γ : Stencil5 E) :
    weno5QuarterPlusPoly Γ 0 =
      (5 / 32 : ℝ) • Γ 0 - (9 / 16 : ℝ) • Γ 1 + (45 / 32 : ℝ) • Γ 2 := by
  dsimp [weno5QuarterPlusPoly]

@[simp]
theorem weno5QuarterPlusPoly_one {E : Type*} [AddCommGroup E] [Module ℝ E] (Γ : Stencil5 E) :
    weno5QuarterPlusPoly Γ 1 =
      -(3 / 32 : ℝ) • Γ 1 + (15 / 16 : ℝ) • Γ 2 + (5 / 32 : ℝ) • Γ 3 := by
  dsimp [weno5QuarterPlusPoly]

@[simp]
theorem weno5QuarterPlusPoly_two {E : Type*} [AddCommGroup E] [Module ℝ E] (Γ : Stencil5 E) :
    weno5QuarterPlusPoly Γ 2 =
      (21 / 32 : ℝ) • Γ 2 + (7 / 16 : ℝ) • Γ 3 - (3 / 32 : ℝ) • Γ 4 := by
  dsimp [weno5QuarterPlusPoly]

theorem weno5QuarterPlusPoly_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : E) (l : Fin 3) :
    weno5QuarterPlusPoly (fun _ ↦ c) l = c := by
  fin_cases l <;> simp <;> module

theorem weno5QuarterPlusPoly_affine (a b : ℝ) (Γ : Stencil5 ℝ) (l : Fin 3) :
    weno5QuarterPlusPoly (fun k ↦ a * Γ k + b) l = a * weno5QuarterPlusPoly Γ l + b := by
  fin_cases l <;> simp <;> ring

/-- Mirror-symmetric parabolic substencil polynomials at the West cell interface `x_{j-1/2}`,
obtained via `revStencil5` (`\label{secA}`, line 1587). -/
noncomputable def weno5WestPoly {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Γ : Stencil5 E) : Fin 3 → E :=
  weno5EastPoly (revStencil5 Γ)

@[simp]
theorem weno5WestPoly_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (Γ : Stencil5 E) :
    weno5WestPoly Γ 0 = (3 / 8 : ℝ) • Γ 4 - (5 / 4 : ℝ) • Γ 3 + (15 / 8 : ℝ) • Γ 2 := by
  simp [weno5WestPoly]

@[simp]
theorem weno5WestPoly_one {E : Type*} [AddCommGroup E] [Module ℝ E] (Γ : Stencil5 E) :
    weno5WestPoly Γ 1 = -(1 / 8 : ℝ) • Γ 3 + (3 / 4 : ℝ) • Γ 2 + (3 / 8 : ℝ) • Γ 1 := by
  simp [weno5WestPoly]

@[simp]
theorem weno5WestPoly_two {E : Type*} [AddCommGroup E] [Module ℝ E] (Γ : Stencil5 E) :
    weno5WestPoly Γ 2 = (3 / 8 : ℝ) • Γ 2 + (3 / 4 : ℝ) • Γ 1 - (1 / 8 : ℝ) • Γ 0 := by
  simp [weno5WestPoly]

/-- Mirror-symmetric parabolic substencil polynomials at the left quarter-point `x_{j-1/4}`,
obtained via `revStencil5` (`\label{secA}`, line 1587). -/
noncomputable def weno5QuarterMinusPoly {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Γ : Stencil5 E) : Fin 3 → E :=
  weno5QuarterPlusPoly (revStencil5 Γ)

@[simp]
theorem weno5QuarterMinusPoly_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (Γ : Stencil5 E) :
    weno5QuarterMinusPoly Γ 0 =
      (5 / 32 : ℝ) • Γ 4 - (9 / 16 : ℝ) • Γ 3 + (45 / 32 : ℝ) • Γ 2 := by
  simp [weno5QuarterMinusPoly]

@[simp]
theorem weno5QuarterMinusPoly_one {E : Type*} [AddCommGroup E] [Module ℝ E] (Γ : Stencil5 E) :
    weno5QuarterMinusPoly Γ 1 =
      -(3 / 32 : ℝ) • Γ 3 + (15 / 16 : ℝ) • Γ 2 + (5 / 32 : ℝ) • Γ 1 := by
  simp [weno5QuarterMinusPoly]

@[simp]
theorem weno5QuarterMinusPoly_two {E : Type*} [AddCommGroup E] [Module ℝ E] (Γ : Stencil5 E) :
    weno5QuarterMinusPoly Γ 2 =
      (21 / 32 : ℝ) • Γ 2 + (7 / 16 : ℝ) • Γ 1 - (3 / 32 : ℝ) • Γ 0 := by
  simp [weno5QuarterMinusPoly]

end StencilsAndPolynomials

section LinearWeights

/-- Optimal linear weights `d = (1/16, 5/8, 5/16)` for the cell interface reconstruction `Γ_j^E`
(and mirror-symmetrically `Γ_j^W`, Appendix A, line 1612). -/
noncomputable def weno5InterfaceLinearWeights : Fin 3 → ℝ :=
  ![1 / 16, 5 / 8, 5 / 16]

theorem weno5InterfaceLinearWeights_pos (l : Fin 3) :
    0 < weno5InterfaceLinearWeights l := by
  fin_cases l <;> norm_num [weno5InterfaceLinearWeights]

theorem weno5InterfaceLinearWeights_nonneg (l : Fin 3) :
    0 ≤ weno5InterfaceLinearWeights l :=
  le_of_lt (weno5InterfaceLinearWeights_pos l)

@[simp]
theorem sum_weno5InterfaceLinearWeights :
    ∑ l : Fin 3, weno5InterfaceLinearWeights l = 1 := by
  norm_num [Fin.sum_univ_three, weno5InterfaceLinearWeights]

/-- Optimal linear weights `d = (7/64, 21/32, 15/64)` for the quarter-point reconstruction
`Γ_{j+1/4}` (and mirror-symmetrically `Γ_{j-1/4}`, Appendix A, line 1612). -/
noncomputable def weno5QuarterLinearWeights : Fin 3 → ℝ :=
  ![7 / 64, 21 / 32, 15 / 64]

theorem weno5QuarterLinearWeights_pos (l : Fin 3) :
    0 < weno5QuarterLinearWeights l := by
  fin_cases l <;> norm_num [weno5QuarterLinearWeights]

theorem weno5QuarterLinearWeights_nonneg (l : Fin 3) :
    0 ≤ weno5QuarterLinearWeights l :=
  le_of_lt (weno5QuarterLinearWeights_pos l)

@[simp]
theorem sum_weno5QuarterLinearWeights :
    ∑ l : Fin 3, weno5QuarterLinearWeights l = 1 := by
  norm_num [Fin.sum_univ_three, weno5QuarterLinearWeights]

/-- Exact fifth-order optimal linear combination at `x_{j+1/2}`:
`∑_{l=0}^2 d_l P_{j,l}(x_{j+1/2}) = (3/128) Γ_{j-2} - (5/32) Γ_{j-1} + (45/64) Γ_j
+ (15/32) Γ_{j+1} - (5/128) Γ_{j+2}`. -/
theorem weno5East_linear_combination (Γ : Stencil5 ℝ) :
    wenoZBlend weno5InterfaceLinearWeights (weno5EastPoly Γ) =
      (3 / 128 : ℝ) * Γ 0 - (5 / 32 : ℝ) * Γ 1 + (45 / 64 : ℝ) * Γ 2 +
        (15 / 32 : ℝ) * Γ 3 - (5 / 128 : ℝ) * Γ 4 := by
  simp [wenoZBlend_def, Fin.sum_univ_three, weno5InterfaceLinearWeights]
  ring

end LinearWeights

section SmoothnessIndicators

/-- Jiang–Shu smoothness indicators `β_{j,0}, β_{j,1}, β_{j,2}` for the three parabolic
substencil polynomials (Appendix A, lines 1614–1618). -/
noncomputable def weno5SmoothnessIndicators (Γ : Stencil5 ℝ) : Fin 3 → ℝ :=
  ![(13 / 12 : ℝ) * (Γ 0 - 2 * Γ 1 + Γ 2) ^ 2 + (1 / 4 : ℝ) * (Γ 0 - 4 * Γ 1 + 3 * Γ 2) ^ 2,
    (13 / 12 : ℝ) * (Γ 1 - 2 * Γ 2 + Γ 3) ^ 2 + (1 / 4 : ℝ) * (Γ 1 - Γ 3) ^ 2,
    (13 / 12 : ℝ) * (Γ 2 - 2 * Γ 3 + Γ 4) ^ 2 + (1 / 4 : ℝ) * (3 * Γ 2 - 4 * Γ 3 + Γ 4) ^ 2]

/-- Global fifth-order WENO-Z smoothness parameter `τ_5 = |β_{j,2} - β_{j,0}|`
(Appendix A, line 1619). -/
noncomputable def weno5Tau (Γ : Stencil5 ℝ) : ℝ :=
  |weno5SmoothnessIndicators Γ 2 - weno5SmoothnessIndicators Γ 0|

theorem weno5Tau_def (Γ : Stencil5 ℝ) :
    weno5Tau Γ = |weno5SmoothnessIndicators Γ 2 - weno5SmoothnessIndicators Γ 0| := by
  dsimp [weno5Tau]

theorem weno5SmoothnessIndicators_nonneg (Γ : Stencil5 ℝ) (l : Fin 3) :
    0 ≤ weno5SmoothnessIndicators Γ l := by
  fin_cases l <;> dsimp [weno5SmoothnessIndicators] <;> positivity

theorem weno5Tau_nonneg (Γ : Stencil5 ℝ) : 0 ≤ weno5Tau Γ :=
  abs_nonneg _

@[simp]
theorem weno5SmoothnessIndicators_const (c : ℝ) (l : Fin 3) :
    weno5SmoothnessIndicators (fun _ ↦ c) l = 0 := by
  fin_cases l <;> simp [weno5SmoothnessIndicators] <;> ring

@[simp]
theorem weno5Tau_const (c : ℝ) :
    weno5Tau (fun _ ↦ c) = 0 := by
  simp [weno5Tau_def]

theorem weno5SmoothnessIndicators_eq_zero_of_const {Γ : Stencil5 ℝ} {c : ℝ}
    (h : ∀ k, Γ k = c) (l : Fin 3) :
    weno5SmoothnessIndicators Γ l = 0 := by
  have hfun : Γ = fun _ ↦ c := funext h
  rw [hfun, weno5SmoothnessIndicators_const]

theorem weno5Tau_eq_zero_of_const {Γ : Stencil5 ℝ} {c : ℝ}
    (h : ∀ k, Γ k = c) :
    weno5Tau Γ = 0 := by
  have hfun : Γ = fun _ ↦ c := funext h
  rw [hfun, weno5Tau_const]

/-- Quadratic affine scaling of smoothness indicators:
`β_{j,l}(a Γ + b) = a^2 β_{j,l}(Γ)` for all `a, b ∈ ℝ`. -/
theorem weno5SmoothnessIndicators_affine (a b : ℝ) (Γ : Stencil5 ℝ) (l : Fin 3) :
    weno5SmoothnessIndicators (fun k ↦ a * Γ k + b) l =
      a ^ 2 * weno5SmoothnessIndicators Γ l := by
  fin_cases l <;> simp [weno5SmoothnessIndicators] <;> ring

/-- Quadratic affine scaling of `τ_5`:
`τ_5(a Γ + b) = a^2 τ_5(Γ)` for all `a, b ∈ ℝ`. -/
theorem weno5Tau_affine (a b : ℝ) (Γ : Stencil5 ℝ) :
    weno5Tau (fun k ↦ a * Γ k + b) = a ^ 2 * weno5Tau Γ := by
  simp only [weno5Tau_def, weno5SmoothnessIndicators_affine, ← mul_sub, abs_mul, abs_sq]

end SmoothnessIndicators

section AIWenoZ

/-- Default sensitivity parameter `ε = 10^{-12}` used in `eq:nl_weights` (line 1619). -/
noncomputable def aiWenoZEpsDefault : ℝ := 1e-12

theorem aiWenoZEpsDefault_pos : 0 < aiWenoZEpsDefault := by
  norm_num [aiWenoZEpsDefault]

/-- Unnormalized affine-invariant WENO-Z weights (`p = 2`, eq. `(A.2)` / `\label{eq:nl_weights}`):
`α_{j,l} = d_l (1 + (τ_5 / (β_{j,l} + ε))^2)`. -/
noncomputable def aiWenoZRawWeights (ε : ℝ) (d : Fin 3 → ℝ) (Γ : Stencil5 ℝ) : Fin 3 → ℝ :=
  fun l ↦ d l * (1 + (weno5Tau Γ / (weno5SmoothnessIndicators Γ l + ε)) ^ 2)

/-- Normalized affine-invariant WENO-Z weights
`ω_{j,l} = α_{j,l} / (α_{j,0} + α_{j,1} + α_{j,2})`. -/
noncomputable def aiWenoZWeights (ε : ℝ) (d : Fin 3 → ℝ) (Γ : Stencil5 ℝ) : Fin 3 → ℝ :=
  fun l ↦ aiWenoZRawWeights ε d Γ l / ∑ m : Fin 3, aiWenoZRawWeights ε d Γ m

theorem aiWenoZRawWeights_ge_linear {ε : ℝ} {d : Fin 3 → ℝ} (Γ : Stencil5 ℝ) {l : Fin 3}
    (hd : 0 ≤ d l) :
    d l ≤ aiWenoZRawWeights ε d Γ l := by
  unfold aiWenoZRawWeights
  have hsq : 0 ≤ (weno5Tau Γ / (weno5SmoothnessIndicators Γ l + ε)) ^ 2 := sq_nonneg _
  calc
    d l = d l * 1 := (mul_one _).symm
    _ ≤ d l * (1 + (weno5Tau Γ / (weno5SmoothnessIndicators Γ l + ε)) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hd

theorem sum_aiWenoZRawWeights_pos {ε : ℝ} {d : Fin 3 → ℝ} (Γ : Stencil5 ℝ)
    (hd : ∀ l, 0 ≤ d l) (hsum : 0 < ∑ l : Fin 3, d l) :
    0 < ∑ l : Fin 3, aiWenoZRawWeights ε d Γ l :=
  lt_of_lt_of_le hsum (Finset.sum_le_sum fun l _ ↦ aiWenoZRawWeights_ge_linear Γ (hd l))

theorem aiWenoZWeights_nonneg {ε : ℝ} {d : Fin 3 → ℝ} (Γ : Stencil5 ℝ)
    (hd : ∀ l, 0 ≤ d l) (hsum : 0 < ∑ l : Fin 3, d l) (l : Fin 3) :
    0 ≤ aiWenoZWeights ε d Γ l :=
  div_nonneg (le_trans (hd l) (aiWenoZRawWeights_ge_linear Γ (hd l)))
    (le_of_lt (sum_aiWenoZRawWeights_pos Γ hd hsum))

theorem sum_aiWenoZWeights_eq_one {ε : ℝ} {d : Fin 3 → ℝ} (Γ : Stencil5 ℝ)
    (hd : ∀ l, 0 ≤ d l) (hsum : 0 < ∑ l : Fin 3, d l) :
    ∑ l : Fin 3, aiWenoZWeights ε d Γ l = 1 := by
  simp only [aiWenoZWeights, ← Finset.sum_div]
  exact div_self (ne_of_gt (sum_aiWenoZRawWeights_pos Γ hd hsum))

theorem aiWenoZWeights_const (ε : ℝ) {d : Fin 3 → ℝ} (hsum : ∑ l : Fin 3, d l = 1) (c : ℝ) :
    aiWenoZWeights ε d (fun _ ↦ c) = d := by
  ext l
  simp [aiWenoZWeights, aiWenoZRawWeights, hsum]

/-- Exact affine invariance of unnormalized AI-WENO-Z weights when scaling `ε ↦ a^2 ε` for
`a ≠ 0`. -/
theorem aiWenoZRawWeights_affine {ε a b : ℝ} (ha : a ≠ 0) (d : Fin 3 → ℝ) (Γ : Stencil5 ℝ) :
    aiWenoZRawWeights (a ^ 2 * ε) d (fun k ↦ a * Γ k + b) = aiWenoZRawWeights ε d Γ := by
  ext l
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  simp only [aiWenoZRawWeights, weno5Tau_affine, weno5SmoothnessIndicators_affine, ← mul_add,
    mul_div_mul_left _ _ ha2]

/-- Exact affine invariance of normalized AI-WENO-Z weights when scaling `ε ↦ a^2 ε` for
`a ≠ 0`. -/
theorem aiWenoZWeights_affine {ε a b : ℝ} (ha : a ≠ 0) (d : Fin 3 → ℝ) (Γ : Stencil5 ℝ) :
    aiWenoZWeights (a ^ 2 * ε) d (fun k ↦ a * Γ k + b) = aiWenoZWeights ε d Γ := by
  unfold aiWenoZWeights
  simp only [aiWenoZRawWeights_affine ha]

/-- Affine-invariant WENO-Z reconstruction `Γ_j^E` at the East interface `x_{j+1/2}`
(Appendix A, eqs. `(A.1)`–`(A.2)`). -/
noncomputable def aiWenoZEast (ε : ℝ) (Γ : Stencil5 ℝ) : ℝ :=
  wenoZBlend (aiWenoZWeights ε weno5InterfaceLinearWeights Γ) (weno5EastPoly Γ)

/-- Affine-invariant WENO-Z reconstruction `Γ_j^W` at the West interface `x_{j-1/2}`
via the mirror-symmetric stencil `revStencil5` (`\label{secA}`, line 1587). -/
noncomputable def aiWenoZWest (ε : ℝ) (Γ : Stencil5 ℝ) : ℝ :=
  aiWenoZEast ε (revStencil5 Γ)

/-- Affine-invariant WENO-Z reconstruction `Γ_{j+1/4}` at the right quarter-point `x_{j+1/4}`
(Appendix A, eqs. `(A.1)`–`(A.2)`). -/
noncomputable def aiWenoZQuarterPlus (ε : ℝ) (Γ : Stencil5 ℝ) : ℝ :=
  wenoZBlend (aiWenoZWeights ε weno5QuarterLinearWeights Γ) (weno5QuarterPlusPoly Γ)

/-- Affine-invariant WENO-Z reconstruction `Γ_{j-1/4}` at the left quarter-point `x_{j-1/4}`
via the mirror-symmetric stencil `revStencil5` (`\label{secA}`, line 1587). -/
noncomputable def aiWenoZQuarterMinus (ε : ℝ) (Γ : Stencil5 ℝ) : ℝ :=
  aiWenoZQuarterPlus ε (revStencil5 Γ)

theorem aiWenoZEast_const (ε c : ℝ) :
    aiWenoZEast ε (fun _ ↦ c) = c := by
  rw [aiWenoZEast, aiWenoZWeights_const ε sum_weno5InterfaceLinearWeights c]
  exact wenoZBlend_map_linear LinearMap.id (weno5EastPoly_const c) sum_weno5InterfaceLinearWeights

theorem aiWenoZWest_const (ε c : ℝ) :
    aiWenoZWest ε (fun _ ↦ c) = c := by
  rw [aiWenoZWest, revStencil5_const, aiWenoZEast_const]

theorem aiWenoZQuarterPlus_const (ε c : ℝ) :
    aiWenoZQuarterPlus ε (fun _ ↦ c) = c := by
  rw [aiWenoZQuarterPlus, aiWenoZWeights_const ε sum_weno5QuarterLinearWeights c]
  exact wenoZBlend_map_linear LinearMap.id (weno5QuarterPlusPoly_const c)
    sum_weno5QuarterLinearWeights

theorem aiWenoZQuarterMinus_const (ε c : ℝ) :
    aiWenoZQuarterMinus ε (fun _ ↦ c) = c := by
  rw [aiWenoZQuarterMinus, revStencil5_const, aiWenoZQuarterPlus_const]

/-- Affine equivariance of `aiWenoZEast`: for `a ≠ 0`,
`aiWenoZEast (a^2 * ε) (a * Γ + b) = a * aiWenoZEast ε Γ + b`. -/
theorem aiWenoZEast_affine {ε a b : ℝ} (ha : a ≠ 0) (Γ : Stencil5 ℝ) :
    aiWenoZEast (a ^ 2 * ε) (fun k ↦ a * Γ k + b) = a * aiWenoZEast ε Γ + b := by
  have hw : ∑ l : Fin 3, aiWenoZWeights ε weno5InterfaceLinearWeights Γ l = 1 :=
    sum_aiWenoZWeights_eq_one Γ weno5InterfaceLinearWeights_nonneg
      (by simp [sum_weno5InterfaceLinearWeights])
  simp only [aiWenoZEast, aiWenoZWeights_affine ha, wenoZBlend_def, weno5EastPoly_affine,
    smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]
  congr 1
  simp only [mul_left_comm, ← Finset.mul_sum]

/-- Affine equivariance of `aiWenoZWest`: for `a ≠ 0`,
`aiWenoZWest (a^2 * ε) (a * Γ + b) = a * aiWenoZWest ε Γ + b`. -/
theorem aiWenoZWest_affine {ε a b : ℝ} (ha : a ≠ 0) (Γ : Stencil5 ℝ) :
    aiWenoZWest (a ^ 2 * ε) (fun k ↦ a * Γ k + b) = a * aiWenoZWest ε Γ + b :=
  aiWenoZEast_affine ha (revStencil5 Γ)

/-- Affine equivariance of `aiWenoZQuarterPlus`: for `a ≠ 0`,
`aiWenoZQuarterPlus (a^2 * ε) (a * Γ + b) = a * aiWenoZQuarterPlus ε Γ + b`. -/
theorem aiWenoZQuarterPlus_affine {ε a b : ℝ} (ha : a ≠ 0) (Γ : Stencil5 ℝ) :
    aiWenoZQuarterPlus (a ^ 2 * ε) (fun k ↦ a * Γ k + b) = a * aiWenoZQuarterPlus ε Γ + b := by
  have hw : ∑ l : Fin 3, aiWenoZWeights ε weno5QuarterLinearWeights Γ l = 1 :=
    sum_aiWenoZWeights_eq_one Γ weno5QuarterLinearWeights_nonneg
      (by simp [sum_weno5QuarterLinearWeights])
  simp only [aiWenoZQuarterPlus, aiWenoZWeights_affine ha, wenoZBlend_def,
    weno5QuarterPlusPoly_affine, smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    hw, one_mul]
  congr 1
  simp only [mul_left_comm, ← Finset.mul_sum]

/-- Affine equivariance of `aiWenoZQuarterMinus`: for `a ≠ 0`,
`aiWenoZQuarterMinus (a^2 * ε) (a * Γ + b) = a * aiWenoZQuarterMinus ε Γ + b`. -/
theorem aiWenoZQuarterMinus_affine {ε a b : ℝ} (ha : a ≠ 0) (Γ : Stencil5 ℝ) :
    aiWenoZQuarterMinus (a ^ 2 * ε) (fun k ↦ a * Γ k + b) =
      a * aiWenoZQuarterMinus ε Γ + b :=
  aiWenoZQuarterPlus_affine ha (revStencil5 Γ)

end AIWenoZ

section DryRegionSwitching

/-- Default wet/dry switching threshold `ε_1 = 10^{-3}` in Section 4 (line 1108). -/
noncomputable def dryRegionEps1Default : ℝ := 1e-3

theorem dryRegionEps1Default_pos : 0 < dryRegionEps1Default := by
  norm_num [dryRegionEps1Default]

/-- Minimum water depth `min_{0 ≤ k < 5} h_k` across the five-point stencil (line 1104). -/
noncomputable def stencilMinHeight (h : Stencil5 ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty h

theorem stencilMinHeight_lt_iff (h : Stencil5 ℝ) (ε₁ : ℝ) :
    stencilMinHeight h < ε₁ ↔ ∃ k : Fin 5, h k < ε₁ := by
  simp [stencilMinHeight, Finset.inf'_lt_iff]

theorem le_stencilMinHeight_iff (h : Stencil5 ℝ) (ε₁ : ℝ) :
    ε₁ ≤ stencilMinHeight h ↔ ∀ k : Fin 5, ε₁ ≤ h k := by
  simp [stencilMinHeight, Finset.le_inf'_iff]

/-- Component-wise application of a scalar five-point reconstruction `recon` to a vector
stencil `V : Stencil5 (Fin d → ℝ)`. -/
def componentWiseRecon {d : ℕ} (recon : ℝ → Stencil5 ℝ → ℝ) (ε : ℝ)
    (V : Stencil5 (Fin d → ℝ)) : Fin d → ℝ :=
  fun i ↦ recon ε (fun k ↦ V k i)

@[simp]
theorem componentWiseRecon_apply {d : ℕ} (recon : ℝ → Stencil5 ℝ → ℝ) (ε : ℝ)
    (V : Stencil5 (Fin d → ℝ)) (i : Fin d) :
    componentWiseRecon recon ε V i = recon ε (fun k ↦ V k i) := by
  unfold componentWiseRecon
  rfl

/-- Local characteristic equilibrium reconstruction (`e:lcv`, `e:Epv`, lines 540–546):
project `Γ_k = Q_j^{-1} E_k`, reconstruct component-wise, and map back via `Q_j Γ_recon`. -/
def charVarRecon {d : ℕ} (recon : ℝ → Stencil5 ℝ → ℝ) (ε : ℝ)
    (Q QInv : Matrix (Fin d) (Fin d) ℝ)
    (E : Stencil5 (Fin d → ℝ)) : Fin d → ℝ :=
  Q.mulVec (componentWiseRecon recon ε (fun k ↦ QInv.mulVec (E k)))

/-- Dry-region switching equilibrium reconstruction (Section 2.2 & Section 4, lines 1102–1108):
if `min_{0 ≤ k < 5} h_k < ε_1`, apply component-wise reconstruction directly to `E_k`; otherwise
transform `Γ_k = Q_j^{-1} E_k`, reconstruct component-wise, and transform back `Q_j Γ_recon`. -/
noncomputable def switchedEquilibriumRecon {d : ℕ} (recon : ℝ → Stencil5 ℝ → ℝ)
    (ε ε₁ : ℝ) (Q QInv : Matrix (Fin d) (Fin d) ℝ)
    (h : Stencil5 ℝ) (E : Stencil5 (Fin d → ℝ)) : Fin d → ℝ :=
  if stencilMinHeight h < ε₁ then
    componentWiseRecon recon ε E
  else
    charVarRecon recon ε Q QInv E

theorem switchedEquilibriumRecon_eq_of_dry {d : ℕ} (recon : ℝ → Stencil5 ℝ → ℝ)
    {ε ε₁ : ℝ} (Q QInv : Matrix (Fin d) (Fin d) ℝ)
    {h : Stencil5 ℝ} (hdry : stencilMinHeight h < ε₁) (E : Stencil5 (Fin d → ℝ)) :
    switchedEquilibriumRecon recon ε ε₁ Q QInv h E = componentWiseRecon recon ε E :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd hdry hnot

theorem switchedEquilibriumRecon_eq_of_wet {d : ℕ} (recon : ℝ → Stencil5 ℝ → ℝ)
    {ε ε₁ : ℝ} (Q QInv : Matrix (Fin d) (Fin d) ℝ)
    {h : Stencil5 ℝ} (hwet : ε₁ ≤ stencilMinHeight h) (E : Stencil5 (Fin d → ℝ)) :
    switchedEquilibriumRecon recon ε ε₁ Q QInv h E = charVarRecon recon ε Q QInv E :=
  ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hwet)

private theorem componentWiseRecon_const {d : ℕ} {recon : ℝ → Stencil5 ℝ → ℝ}
    {ε : ℝ} (hconst : ∀ c : ℝ, recon ε (fun _ ↦ c) = c) (Veq : Fin d → ℝ) :
    componentWiseRecon recon ε (fun _ ↦ Veq) = Veq := by
  ext i
  exact hconst (Veq i)

/-- Well-balanced constant preservation in both wet and dry regimes (Section 4, line 1107):
for any constant-preserving scalar reconstruction `recon` and invertible `Q_j * Q_j^{-1} = 1`,
every constant equilibrium stencil `E_k = E_eq` reconstructs identically to `E_eq` regardless of
whether the stencil is wet or dry. -/
theorem switchedEquilibriumRecon_const {d : ℕ} {recon : ℝ → Stencil5 ℝ → ℝ}
    {ε ε₁ : ℝ} (hconst : ∀ c : ℝ, recon ε (fun _ ↦ c) = c)
    {Q QInv : Matrix (Fin d) (Fin d) ℝ} (hQ : Q * QInv = 1)
    (h : Stencil5 ℝ) (Eeq : Fin d → ℝ) :
    switchedEquilibriumRecon recon ε ε₁ Q QInv h (fun _ ↦ Eeq) = Eeq := by
  unfold switchedEquilibriumRecon
  split_ifs
  · exact componentWiseRecon_const hconst Eeq
  · simp only [charVarRecon, componentWiseRecon_const hconst, Matrix.mulVec_mulVec, hQ,
      Matrix.one_mulVec]

end DryRegionSwitching

end Papers.arxiv_2610_21857

end
