module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriella Bretti, Maurizio Ceseri,
   Elia Onofri, and Matteo Paoluzzi, "Structural Identifiability and Comparative Calibration of
   Water Retention Curves for Imbibition in Porous Media", arXiv:2602.23932 (v1, manuscript.tex),
   https://arxiv.org/abs/2602.23932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Finite-Difference Scheme, CFL Stability, and Trapezoidal Imbibition Observable

This module formalizes the one-dimensional spatial and temporal finite-difference discretization
of the nonlinear moisture-diffusion imbibition problem on $[0, L]$, its explicit CFL stability
theory, the second-order top Robin boundary discretization, and the composite trapezoidal
imbibition curve observable:

All declarations live in `namespace Papers.«arxiv-2602.23932».PorousMedium`:

1. **Uniform spatial grid and CFL stability condition**: `spatialStep`, `spatialNode`, bridges to
   `intervalIntegral.trapezoidalStep` and `intervalIntegral.trapezoidalNode`, `IsDiffusiveCFL`,
   supremum scaling laws for both positive and negative diffusivity prefactors, the factored CFL
   bound equivalence, and strict antitonicity `strictAntiOn_cflBound` in the diffusion-strength
   parameter.
2. **Explicit finite-difference stencil, interface fluxes, and Robin top update**:
   `interfaceDiffusivityRight`, `interfaceDiffusivityLeft`, `numericalFluxRight`,
   `numericalFluxLeft`, `robinTopUpdate`, `imbibitionStep`, `initialImbibitionGrid`,
   `imbibitionIter`, `imbibitionGridSol`, grid-locality congruence on $\{0, \dots, N_z\}$, and
   diffusivity-invariance theorems.
3. **Conservation, discrete maximum principle, and Robin boundary consistency**:
   conservative telescoping of interior numerical fluxes and discrete interior mass balance,
   three-point convex-combination representation under `IsDiffusiveCFL` yielding the interior
   discrete minimum-maximum principle and $[0, 1]$ invariance alongside a CFL-violation
   counterexample, and algebraic uniqueness, quadratic exactness, and sharp
   $\frac{1}{3} M_3 \Delta z^2$ $C^3$ Taylor consistency of `backwardThreePointDeriv`.
4. **Composite trapezoidal imbibition curve and forward operator**:
   `trapezoidalWeight`, `discreteWaterUptakeWeighted`, `discreteWaterUptake`,
   `simulatedImbibitionCurve`, equivalence of the weighted and interior-sum trapezoidal formulas,
   bridge to `intervalIntegral.compositeTrapezoidal`, $O(1 / N_z^2)$ quadrature error bound, and
   convergence as $N_z \to \infty$.

## Main declarations

* `spatialStep`, `spatialNode`, `spatialStep_eq_trapezoidalStep`,
  `spatialNode_eq_trapezoidalNode`
* `IsDiffusiveCFL`, `sSup_const_mul_image_Icc`, `sSup_neg_const_mul_image_Icc`,
  `cfl_ratio_le_iff`, `isDiffusiveCFL_const_mul_iff`, `strictAntiOn_cflBound`
* `interfaceDiffusivityRight`, `interfaceDiffusivityLeft`, `numericalFluxRight`,
  `numericalFluxLeft`, `robinTopUpdate`, `imbibitionStep`, `initialImbibitionGrid`,
  `imbibitionIter`, `imbibitionGridSol`, `imbibitionStep_congr`, `imbibitionIter_congr`,
  `imbibitionStep_congr_diffusivity`, `imbibitionIter_congr_diffusivity`,
  `imbibitionGridSol_congr_diffusivity`
* `sum_interior_flux_diff`, `sum_interior_imbibitionStep`, `stencilWeightLeft`,
  `stencilWeightRight`, `imbibitionStep_eq_three_point_comb`, `min_le_imbibitionStep`,
  `imbibitionStep_le_max`, `imbibitionStep_mem_Icc`,
  `imbibitionStep_not_mem_Icc_of_cfl_violated`, `imbibitionStep_cfl_counterexample_eq_two`,
  `imbibitionStep_cfl_counterexample_not_mem_Icc`
* `backwardThreePointDeriv`, `robinDenom_pos`, `backwardThreePointDeriv_eq_robin_iff`,
  `backwardThreePointDeriv_quadratic`, `robinTopUpdate_quadratic`,
  `abs_backwardThreePointDeriv_sub_derivWithin_le`, `abs_backwardThreePointDeriv_sub_deriv_le`,
  `backwardThreePointDeriv_cubic_error`
* `trapezoidalWeight`, `discreteWaterUptakeWeighted`, `discreteWaterUptake`,
  `simulatedImbibitionCurve`, `discreteWaterUptakeWeighted_eq_discreteWaterUptake`,
  `discreteWaterUptake_eq_mul_compositeTrapezoidal`,
  `abs_discreteWaterUptake_sub_integral_le`, `tendsto_discreteWaterUptake`

## Source correspondence

`manuscript.tex` (Subsection 4.2, lines 465–566) and
`figs/gridLayout.tex`:
* Uniform spatial grid and CFL condition (`\label{CFL}`, Remark 5, lines 494–501):
  `spatialStep`, `spatialNode`, `IsDiffusiveCFL`, `sSup_const_mul_image_Icc`,
  `sSup_neg_const_mul_image_Icc`, `cfl_ratio_le_iff`, `isDiffusiveCFL_const_mul_iff`,
  `strictAntiOn_cflBound`.
* Explicit finite-difference stencil, interface diffusivities, numerical fluxes, initial-boundary
  discretization, and Robin top update (`\label{IBC}`, `\label{fig:grid}`, `figs/gridLayout.tex`,
  lines 466–534): `interfaceDiffusivityRight`, `interfaceDiffusivityLeft`,
  `numericalFluxRight`, `numericalFluxLeft`, `robinTopUpdate`, `imbibitionStep`,
  `initialImbibitionGrid`, `imbibitionIter`, `imbibitionGridSol`, `sum_interior_flux_diff`,
  `sum_interior_imbibitionStep`, `imbibitionStep_mem_Icc`,
  `backwardThreePointDeriv_eq_robin_iff`, `abs_backwardThreePointDeriv_sub_deriv_le`.
* Composite trapezoidal imbibition curve and forward operator (`\label{eq:forward}`,
  lines 537–566): `trapezoidalWeight`, `discreteWaterUptakeWeighted`, `discreteWaterUptake`,
  `simulatedImbibitionCurve`, `discreteWaterUptakeWeighted_eq_discreteWaterUptake`,
  `discreteWaterUptake_eq_mul_compositeTrapezoidal`,
  `abs_discreteWaterUptake_sub_integral_le`, `tendsto_discreteWaterUptake`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2602_23932.PorousMedium

/-! ### 1. Uniform Spatial Grid and CFL Stability Condition -/

section SpatialGridAndCFL

/-- Uniform spatial mesh size `Δz = L / Nz` for `Nz` subintervals on `[0, L]`. -/
noncomputable def spatialStep (L : ℝ) (Nz : ℕ) : ℝ :=
  L / Nz

/-- Definitional unfolding of `spatialStep`. -/
theorem spatialStep_def (L : ℝ) (Nz : ℕ) : spatialStep L Nz = L / Nz := rfl

@[simp, grind =]
theorem spatialStep_zero_right (L : ℝ) : spatialStep L 0 = 0 := by
  simp [spatialStep]

@[simp, grind =]
theorem spatialStep_zero_left (Nz : ℕ) : spatialStep 0 Nz = 0 := by
  simp [spatialStep]

@[simp, grind =]
theorem spatialStep_one (L : ℝ) : spatialStep L 1 = L := by
  simp [spatialStep]

/-- Nonnegativity of `spatialStep` when `0 ≤ L`. -/
theorem spatialStep_nonneg {L : ℝ} (hL : 0 ≤ L) (Nz : ℕ) : 0 ≤ spatialStep L Nz :=
  div_nonneg hL (Nat.cast_nonneg Nz)

/-- Strict positivity of `spatialStep` when `0 < L` and `0 < Nz`. -/
theorem spatialStep_pos {L : ℝ} (hL : 0 < L) {Nz : ℕ} (hNz : 0 < Nz) : 0 < spatialStep L Nz :=
  div_pos hL (Nat.cast_pos.mpr hNz)

/-- `spatialStep L Nz` agrees with `intervalIntegral.trapezoidalStep 0 L Nz`. -/
theorem spatialStep_eq_trapezoidalStep (L : ℝ) (Nz : ℕ) :
    spatialStep L Nz = intervalIntegral.trapezoidalStep 0 L Nz := by
  rw [spatialStep_def, intervalIntegral.trapezoidalStep_def, sub_zero]

/-- The `j`-th uniform spatial grid node `z_j = j * spatialStep L Nz` on `[0, L]`. -/
noncomputable def spatialNode (L : ℝ) (Nz j : ℕ) : ℝ :=
  (j : ℝ) * spatialStep L Nz

/-- Definitional unfolding of `spatialNode`. -/
theorem spatialNode_def (L : ℝ) (Nz j : ℕ) : spatialNode L Nz j = (j : ℝ) * spatialStep L Nz :=
  rfl

/-- `spatialNode L Nz j` agrees with `intervalIntegral.trapezoidalNode 0 L Nz j`. -/
theorem spatialNode_eq_trapezoidalNode (L : ℝ) (Nz j : ℕ) :
    spatialNode L Nz j = intervalIntegral.trapezoidalNode 0 L Nz j := by
  rw [spatialNode_def, spatialStep_eq_trapezoidalStep, intervalIntegral.trapezoidalNode_def,
    zero_add]

@[simp, grind =]
theorem spatialNode_zero (L : ℝ) (Nz : ℕ) : spatialNode L Nz 0 = 0 := by
  rw [spatialNode_eq_trapezoidalNode, intervalIntegral.trapezoidalNode_zero]

/-- For `Nz ≠ 0`, the top spatial node `j = Nz` equals `L`. -/
theorem spatialNode_self (L : ℝ) {Nz : ℕ} (hNz : Nz ≠ 0) : spatialNode L Nz Nz = L := by
  rw [spatialNode_eq_trapezoidalNode, intervalIntegral.trapezoidalNode_self 0 L hNz]

/-- Adjacent spatial grid nodes differ by `spatialStep L Nz`. -/
theorem spatialNode_succ_sub (L : ℝ) (Nz j : ℕ) :
    spatialNode L Nz (j + 1) - spatialNode L Nz j = spatialStep L Nz := by
  rw [spatialNode_eq_trapezoidalNode, spatialNode_eq_trapezoidalNode,
    intervalIntegral.trapezoidalNode_succ_sub, ← spatialStep_eq_trapezoidalStep]

/-- Every spatial node with `j ≤ Nz` lies in `[0, L]` when `0 ≤ L` and `Nz ≠ 0`. -/
theorem spatialNode_mem_Icc {L : ℝ} (hL : 0 ≤ L) {Nz j : ℕ} (hNz : Nz ≠ 0) (hj : j ≤ Nz) :
    spatialNode L Nz j ∈ Set.Icc 0 L := by
  rw [spatialNode_eq_trapezoidalNode]
  exact intervalIntegral.trapezoidalNode_mem_Icc hL hNz hj

/-- For `1 ≤ Nz`, the penultimate node `Nz - 1` sits at `L - spatialStep L Nz`. -/
theorem spatialNode_pred (L : ℝ) {Nz : ℕ} (hNz : 1 ≤ Nz) :
    spatialNode L Nz (Nz - 1) = L - spatialStep L Nz := by
  have hNz0 : (Nz : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [spatialNode_def, spatialStep_def, Nat.cast_sub hNz, Nat.cast_one]
  field_simp

/-- For `2 ≤ Nz`, the node `Nz - 2` sits at `L - 2 * spatialStep L Nz`. -/
theorem spatialNode_sub_two (L : ℝ) {Nz : ℕ} (hNz : 2 ≤ Nz) :
    spatialNode L Nz (Nz - 2) = L - 2 * spatialStep L Nz := by
  have hNz0 : (Nz : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [spatialNode_def, spatialStep_def, Nat.cast_sub hNz, Nat.cast_ofNat]
  field_simp

/-- Explicit parabolic CFL stability condition for a nonlinear diffusivity `D` on `[0, 1]` with
time step `dt` and spatial step `dz`: `0 ≤ dt`, `0 < dz`, `D` is nonnegative and bounded above on
`[0, 1]`, and `2 * sSup (D '' [0, 1]) * (dt / dz ^ 2) ≤ 1`. -/
def IsDiffusiveCFL (D : ℝ → ℝ) (dt dz : ℝ) : Prop :=
  0 ≤ dt ∧ 0 < dz ∧ (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ D u) ∧
    BddAbove (D '' Set.Icc 0 1) ∧ 2 * sSup (D '' Set.Icc 0 1) * (dt / dz ^ 2) ≤ 1

/-- Definitional unfolding of `IsDiffusiveCFL`. -/
theorem isDiffusiveCFL_def (D : ℝ → ℝ) (dt dz : ℝ) :
    IsDiffusiveCFL D dt dz =
      (0 ≤ dt ∧ 0 < dz ∧ (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ D u) ∧
        BddAbove (D '' Set.Icc 0 1) ∧ 2 * sSup (D '' Set.Icc 0 1) * (dt / dz ^ 2) ≤ 1) := rfl

@[simp, grind =]
theorem isDiffusiveCFL_iff (D : ℝ → ℝ) (dt dz : ℝ) :
    IsDiffusiveCFL D dt dz ↔
      0 ≤ dt ∧ 0 < dz ∧ (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ D u) ∧
        BddAbove (D '' Set.Icc 0 1) ∧ 2 * sSup (D '' Set.Icc 0 1) * (dt / dz ^ 2) ≤ 1 :=
  Iff.rfl

/-- Under `IsDiffusiveCFL D dt dz`, every saturation `u ∈ [0, 1]` satisfies
`D u ≤ sSup (D '' [0, 1])`. -/
theorem IsDiffusiveCFL.le_sSup {D : ℝ → ℝ} {dt dz : ℝ} (h : IsDiffusiveCFL D dt dz)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    D u ≤ sSup (D '' Set.Icc 0 1) :=
  le_csSup h.2.2.2.1 (mem_image_of_mem D hu)

/-- Under `IsDiffusiveCFL D dt dz`, the supremum `sSup (D '' [0, 1])` is nonnegative. -/
theorem IsDiffusiveCFL.sSup_nonneg {D : ℝ → ℝ} {dt dz : ℝ} (h : IsDiffusiveCFL D dt dz) :
    0 ≤ sSup (D '' Set.Icc 0 1) :=
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  (h.2.2.1 0 h0).trans (h.le_sSup h0)

/-- Positive homogeneity of the supremum on `[0, 1]`: for `0 ≤ c` and `Dhat` bounded above on
`[0, 1]`, `sSup ((fun u ↦ c * Dhat u) '' [0, 1]) = c * sSup (Dhat '' [0, 1])`. -/
theorem sSup_const_mul_image_Icc {Dhat : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hbdd : BddAbove (Dhat '' Set.Icc (0 : ℝ) 1)) :
    sSup ((fun u ↦ c * Dhat u) '' Set.Icc (0 : ℝ) 1) =
      c * sSup (Dhat '' Set.Icc (0 : ℝ) 1) := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have himg : (fun u : ℝ ↦ (0 : ℝ) * Dhat u) '' Set.Icc (0 : ℝ) 1 = {0} := by
      ext y
      simp only [zero_mul, mem_image, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, hy.symm⟩⟩
    rw [himg, csSup_singleton, zero_mul]
  · have ⟨B, hB⟩ := hbdd
    have hbdd_c : BddAbove ((fun u ↦ c * Dhat u) '' Set.Icc (0 : ℝ) 1) := by
      refine ⟨c * B, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact mul_le_mul_of_nonneg_left (hB (mem_image_of_mem Dhat hu)) hc_pos.le
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd (mem_image_of_mem Dhat hu)) hc_pos.le
    · rw [← le_div_iff₀' hc_pos]
      refine csSup_le (hne.image Dhat) ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [le_div_iff₀' hc_pos]
      exact le_csSup hbdd_c (mem_image_of_mem (fun v ↦ c * Dhat v) hu)

/-- Supremum factorization for negative prefactor and nonpositive dimensionless diffusivity
(covering the `c = K_s * ψ_b ≤ 0`, `Dhat ≤ 0` sign convention): if `c ≤ 0`, `Dhat ≤ 0` on
`[0, 1]`, and `-Dhat` is bounded above on `[0, 1]`, then
`sSup ((fun u ↦ c * Dhat u) '' [0, 1]) = |c| * sSup ((fun u ↦ |Dhat u|) '' [0, 1])`. -/
theorem sSup_neg_const_mul_image_Icc {Dhat : ℝ → ℝ} {c : ℝ} (hc : c ≤ 0)
    (hDhat : ∀ u ∈ Set.Icc (0 : ℝ) 1, Dhat u ≤ 0)
    (hbdd : BddAbove ((fun u ↦ -Dhat u) '' Set.Icc (0 : ℝ) 1)) :
    sSup ((fun u ↦ c * Dhat u) '' Set.Icc (0 : ℝ) 1) =
      |c| * sSup ((fun u ↦ |Dhat u|) '' Set.Icc (0 : ℝ) 1) := by
  have habs_img :
      (fun u ↦ |Dhat u|) '' Set.Icc (0 : ℝ) 1 = (fun u ↦ -Dhat u) '' Set.Icc (0 : ℝ) 1 :=
    image_congr fun u hu ↦ abs_of_nonpos (hDhat u hu)
  have hprod_img :
      (fun u ↦ c * Dhat u) '' Set.Icc (0 : ℝ) 1 =
        (fun u ↦ |c| * |Dhat u|) '' Set.Icc (0 : ℝ) 1 := by
    refine image_congr fun u hu ↦ ?_
    rw [abs_of_nonpos hc, abs_of_nonpos (hDhat u hu), neg_mul_neg]
  have hbdd_abs : BddAbove ((fun u ↦ |Dhat u|) '' Set.Icc (0 : ℝ) 1) := habs_img ▸ hbdd
  rw [hprod_img, sSup_const_mul_image_Icc (abs_nonneg c) hbdd_abs]

/-- Equivalence between the explicit step-ratio bound `dt / dz ^ 2 ≤ 1 / (2 * c * M)` and the
Courant inequality `2 * sSup ((fun u ↦ c * Dhat u) '' [0, 1]) * (dt / dz ^ 2) ≤ 1` when `0 < c`,
`Dhat` is bounded above on `[0, 1]`, and `0 < sSup (Dhat '' [0, 1])`. -/
theorem cfl_ratio_le_iff {Dhat : ℝ → ℝ} {dt dz c : ℝ} (hc : 0 < c)
    (hbdd : BddAbove (Dhat '' Set.Icc (0 : ℝ) 1))
    (hM : 0 < sSup (Dhat '' Set.Icc (0 : ℝ) 1)) :
    dt / dz ^ 2 ≤ 1 / (2 * c * sSup (Dhat '' Set.Icc (0 : ℝ) 1)) ↔
      2 * sSup ((fun u ↦ c * Dhat u) '' Set.Icc (0 : ℝ) 1) * (dt / dz ^ 2) ≤ 1 := by
  rw [sSup_const_mul_image_Icc hc.le hbdd]
  have hden : 0 < 2 * c * sSup (Dhat '' Set.Icc (0 : ℝ) 1) := by positivity
  rw [le_div_iff₀' hden, mul_assoc 2 c]

/-- Characterization of `IsDiffusiveCFL (fun u ↦ c * Dhat u) dt dz` in factored form for `0 < c`,
nonnegative `Dhat` bounded above on `[0, 1]`, and `0 < sSup (Dhat '' [0, 1])`. -/
theorem isDiffusiveCFL_const_mul_iff {Dhat : ℝ → ℝ} {dt dz c : ℝ} (hc : 0 < c)
    (hDhat : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Dhat u)
    (hbdd : BddAbove (Dhat '' Set.Icc (0 : ℝ) 1))
    (hM : 0 < sSup (Dhat '' Set.Icc (0 : ℝ) 1)) :
    IsDiffusiveCFL (fun u ↦ c * Dhat u) dt dz ↔
      0 ≤ dt ∧ 0 < dz ∧ dt / dz ^ 2 ≤ 1 / (2 * c * sSup (Dhat '' Set.Icc (0 : ℝ) 1)) := by
  rw [isDiffusiveCFL_iff, ← cfl_ratio_le_iff hc hbdd hM]
  obtain ⟨B, hB⟩ := hbdd
  have hbdd_c : BddAbove ((fun u ↦ c * Dhat u) '' Set.Icc (0 : ℝ) 1) := by
    refine ⟨c * B, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact mul_le_mul_of_nonneg_left (hB (mem_image_of_mem Dhat hu)) hc.le
  have hnn_c : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ c * Dhat u := fun u hu ↦
    mul_nonneg hc.le (hDhat u hu)
  exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.2.2⟩, fun h ↦ ⟨h.1, h.2.1, hnn_c, hbdd_c, h.2.2⟩⟩

/-- Increasing the positive diffusion-strength parameter `c` strictly decreases the maximal
admissible parabolic step ratio `1 / (2 * c * M)` whenever `0 < M`. -/
theorem strictAntiOn_cflBound {M : ℝ} (hM : 0 < M) :
    StrictAntiOn (fun c : ℝ ↦ 1 / (2 * c * M)) (Set.Ioi 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have hc₁' : 0 < c₁ := hc₁
  have hpos₁ : 0 < 2 * c₁ * M := by positivity
  have hmul : 2 * c₁ * M < 2 * c₂ * M := by nlinarith
  exact one_div_lt_one_div_of_lt hpos₁ hmul

end SpatialGridAndCFL

/-! ### 2. Explicit Finite-Difference Stencil, Interface Fluxes, and Robin Top Update -/

section StencilAndIteration

/-- Arithmetic-mean right interface diffusivity `(D (u j) + D (u (j + 1))) / 2` between grid nodes
`j` and `j + 1`. -/
noncomputable def interfaceDiffusivityRight (D : ℝ → ℝ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  (D (u j) + D (u (j + 1))) / 2

/-- Definitional unfolding of `interfaceDiffusivityRight`. -/
theorem interfaceDiffusivityRight_def (D : ℝ → ℝ) (u : ℕ → ℝ) (j : ℕ) :
    interfaceDiffusivityRight D u j = (D (u j) + D (u (j + 1))) / 2 := rfl

/-- Arithmetic-mean left interface diffusivity `(D (u j) + D (u (j - 1))) / 2` between grid nodes
`j - 1` and `j`. -/
noncomputable def interfaceDiffusivityLeft (D : ℝ → ℝ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  (D (u j) + D (u (j - 1))) / 2

/-- Definitional unfolding of `interfaceDiffusivityLeft`. -/
theorem interfaceDiffusivityLeft_def (D : ℝ → ℝ) (u : ℕ → ℝ) (j : ℕ) :
    interfaceDiffusivityLeft D u j = (D (u j) + D (u (j - 1))) / 2 := rfl

/-- Left interface diffusivity at `j + 1` coincides with right interface diffusivity at `j`. -/
@[simp, grind =]
theorem interfaceDiffusivityLeft_succ (D : ℝ → ℝ) (u : ℕ → ℝ) (j : ℕ) :
    interfaceDiffusivityLeft D u (j + 1) = interfaceDiffusivityRight D u j := by
  simp only [interfaceDiffusivityLeft, interfaceDiffusivityRight, Nat.add_sub_cancel]
  ring

/-- Right interface numerical diffusive flux `interfaceDiffusivityRight D u j * (u (j + 1) - u j)`.
-/
noncomputable def numericalFluxRight (D : ℝ → ℝ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  interfaceDiffusivityRight D u j * (u (j + 1) - u j)

/-- Definitional unfolding of `numericalFluxRight`. -/
theorem numericalFluxRight_def (D : ℝ → ℝ) (u : ℕ → ℝ) (j : ℕ) :
    numericalFluxRight D u j = interfaceDiffusivityRight D u j * (u (j + 1) - u j) := rfl

/-- Left interface numerical diffusive flux `interfaceDiffusivityLeft D u j * (u j - u (j - 1))`.
-/
noncomputable def numericalFluxLeft (D : ℝ → ℝ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  interfaceDiffusivityLeft D u j * (u j - u (j - 1))

/-- Definitional unfolding of `numericalFluxLeft`. -/
theorem numericalFluxLeft_def (D : ℝ → ℝ) (u : ℕ → ℝ) (j : ℕ) :
    numericalFluxLeft D u j = interfaceDiffusivityLeft D u j * (u j - u (j - 1)) := rfl

/-- Conservation of interface flux: the left numerical flux entering control volume `j + 1` equals
the right numerical flux leaving control volume `j`. -/
@[simp, grind =]
theorem numericalFluxLeft_succ (D : ℝ → ℝ) (u : ℕ → ℝ) (j : ℕ) :
    numericalFluxLeft D u (j + 1) = numericalFluxRight D u j := by
  simp only [numericalFluxLeft, numericalFluxRight, interfaceDiffusivityLeft_succ,
    Nat.add_sub_cancel]

/-- Second-order boundary update `(4 * u (Nz - 1) - u (Nz - 2) + 2 * Kw * dz * Θext) /
(3 + 2 * Kw * dz)` enforcing the top Robin condition `∂_z Θ(L, t) = Kw * (Θext - Θ(L, t))`. -/
noncomputable def robinTopUpdate (Nz : ℕ) (dz Kw Θext : ℝ) (u : ℕ → ℝ) : ℝ :=
  (4 * u (Nz - 1) - u (Nz - 2) + 2 * Kw * dz * Θext) / (3 + 2 * Kw * dz)

/-- Definitional unfolding of `robinTopUpdate`. -/
theorem robinTopUpdate_def (Nz : ℕ) (dz Kw Θext : ℝ) (u : ℕ → ℝ) :
    robinTopUpdate Nz dz Kw Θext u =
      (4 * u (Nz - 1) - u (Nz - 2) + 2 * Kw * dz * Θext) / (3 + 2 * Kw * dz) := rfl

/-- Explicit single-step update of the nodal saturation vector `u : ℕ → ℝ` on `{0, ..., Nz}`:
`1` at the water-submerged bottom boundary `j = 0`, conservative three-point flux difference on
interior nodes `1 ≤ j < Nz`, `robinTopUpdate` at the open top boundary `j = Nz`, and `0` outside
`{0, ..., Nz}`. -/
noncomputable def imbibitionStep (D : ℝ → ℝ) (Nz : ℕ) (dt dz Kw Θext : ℝ)
    (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1
  else if j < Nz then
    u j + (dt / dz ^ 2) * (numericalFluxRight D u j - numericalFluxLeft D u j)
  else if j = Nz then robinTopUpdate Nz dz Kw Θext u
  else 0

/-- Definitional unfolding of `imbibitionStep`. -/
theorem imbibitionStep_def (D : ℝ → ℝ) (Nz : ℕ) (dt dz Kw Θext : ℝ) (u : ℕ → ℝ) (j : ℕ) :
    imbibitionStep D Nz dt dz Kw Θext u j =
      if j = 0 then 1
      else if j < Nz then
        u j + (dt / dz ^ 2) * (numericalFluxRight D u j - numericalFluxLeft D u j)
      else if j = Nz then robinTopUpdate Nz dz Kw Θext u
      else 0 := rfl

@[simp, grind =]
theorem imbibitionStep_zero (D : ℝ → ℝ) (Nz : ℕ) (dt dz Kw Θext : ℝ) (u : ℕ → ℝ) :
    imbibitionStep D Nz dt dz Kw Θext u 0 = 1 := by
  simp [imbibitionStep]

/-- Evaluation of `imbibitionStep` at an interior node `0 < j < Nz`. -/
theorem imbibitionStep_of_pos_of_lt (D : ℝ → ℝ) {Nz j : ℕ} (hj0 : 0 < j) (hjNz : j < Nz)
    (dt dz Kw Θext : ℝ) (u : ℕ → ℝ) :
    imbibitionStep D Nz dt dz Kw Θext u j =
      u j + (dt / dz ^ 2) * (numericalFluxRight D u j - numericalFluxLeft D u j) := by
  have hj_ne : j ≠ 0 := hj0.ne'
  simp [imbibitionStep, hj_ne, hjNz]

/-- Evaluation of `imbibitionStep` at the top boundary `j = Nz` when `Nz ≠ 0`. -/
theorem imbibitionStep_top (D : ℝ → ℝ) {Nz : ℕ} (hNz : Nz ≠ 0) (dt dz Kw Θext : ℝ)
    (u : ℕ → ℝ) :
    imbibitionStep D Nz dt dz Kw Θext u Nz = robinTopUpdate Nz dz Kw Θext u := by
  simp [imbibitionStep, hNz]

/-- Evaluation of `imbibitionStep` beyond the grid (`Nz < j`). -/
theorem imbibitionStep_of_gt (D : ℝ → ℝ) {Nz j : ℕ} (hj : Nz < j) (dt dz Kw Θext : ℝ)
    (u : ℕ → ℝ) :
    imbibitionStep D Nz dt dz Kw Θext u j = 0 := by
  have hj0 : j ≠ 0 := by omega
  have hjlt : ¬ j < Nz := by omega
  have hjeq : j ≠ Nz := by omega
  simp [imbibitionStep, hj0, hjlt, hjeq]

/-- Initial discrete saturation state on `{0, ..., Nz}`: saturated (`1`) at `j = 0`, uniform
initial moisture `Θ₀` for `1 ≤ j ≤ Nz`, and `0` for `j > Nz`. -/
def initialImbibitionGrid (Nz : ℕ) (Θ₀ : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 else if j ≤ Nz then Θ₀ else 0

/-- Definitional unfolding of `initialImbibitionGrid`. -/
theorem initialImbibitionGrid_def (Nz : ℕ) (Θ₀ : ℝ) (j : ℕ) :
    initialImbibitionGrid Nz Θ₀ j = if j = 0 then 1 else if j ≤ Nz then Θ₀ else 0 := rfl

@[simp, grind =]
theorem initialImbibitionGrid_zero (Nz : ℕ) (Θ₀ : ℝ) :
    initialImbibitionGrid Nz Θ₀ 0 = 1 := by
  simp [initialImbibitionGrid]

/-- Evaluation of `initialImbibitionGrid` at `0 < j ≤ Nz`. -/
theorem initialImbibitionGrid_of_pos_of_le {Nz j : ℕ} (hj0 : 0 < j) (hjNz : j ≤ Nz) (Θ₀ : ℝ) :
    initialImbibitionGrid Nz Θ₀ j = Θ₀ := by
  simp [initialImbibitionGrid, hj0.ne', hjNz]

/-- Evaluation of `initialImbibitionGrid` beyond the grid (`Nz < j`). -/
theorem initialImbibitionGrid_of_gt {Nz j : ℕ} (hj : Nz < j) (Θ₀ : ℝ) :
    initialImbibitionGrid Nz Θ₀ j = 0 := by
  have hj0 : j ≠ 0 := by omega
  have hjle : ¬ j ≤ Nz := by omega
  simp [initialImbibitionGrid, hj0, hjle]

/-- `k`-fold explicit time-stepping iterate `(imbibitionStep D Nz dt dz Kw Θext)^[k] u₀` starting
from an arbitrary nodal initial condition `u₀ : ℕ → ℝ`. -/
noncomputable def imbibitionIter (D : ℝ → ℝ) (Nz : ℕ) (dt dz Kw Θext : ℝ)
    (u₀ : ℕ → ℝ) (k : ℕ) : ℕ → ℝ :=
  (imbibitionStep D Nz dt dz Kw Θext)^[k] u₀

/-- Definitional unfolding of `imbibitionIter`. -/
theorem imbibitionIter_def (D : ℝ → ℝ) (Nz : ℕ) (dt dz Kw Θext : ℝ) (u₀ : ℕ → ℝ) (k : ℕ) :
    imbibitionIter D Nz dt dz Kw Θext u₀ k =
      (imbibitionStep D Nz dt dz Kw Θext)^[k] u₀ := rfl

@[simp, grind =]
theorem imbibitionIter_zero (D : ℝ → ℝ) (Nz : ℕ) (dt dz Kw Θext : ℝ) (u₀ : ℕ → ℝ) :
    imbibitionIter D Nz dt dz Kw Θext u₀ 0 = u₀ := rfl

@[simp, grind =]
theorem imbibitionIter_succ (D : ℝ → ℝ) (Nz : ℕ) (dt dz Kw Θext : ℝ) (u₀ : ℕ → ℝ) (k : ℕ) :
    imbibitionIter D Nz dt dz Kw Θext u₀ (k + 1) =
      imbibitionStep D Nz dt dz Kw Θext (imbibitionIter D Nz dt dz Kw Θext u₀ k) :=
  Function.iterate_succ_apply' _ k u₀

/-- Discrete imbibition solution `Θ_j^k` starting from `initialImbibitionGrid Nz Θ₀` at time level
`k` and spatial node `j`. -/
noncomputable def imbibitionGridSol (D : ℝ → ℝ) (Nz : ℕ) (dt dz Kw Θext Θ₀ : ℝ)
    (k j : ℕ) : ℝ :=
  imbibitionIter D Nz dt dz Kw Θext (initialImbibitionGrid Nz Θ₀) k j

/-- Definitional unfolding of `imbibitionGridSol`. -/
theorem imbibitionGridSol_def (D : ℝ → ℝ) (Nz : ℕ) (dt dz Kw Θext Θ₀ : ℝ) (k j : ℕ) :
    imbibitionGridSol D Nz dt dz Kw Θext Θ₀ k j =
      imbibitionIter D Nz dt dz Kw Θext (initialImbibitionGrid Nz Θ₀) k j := rfl

@[simp, grind =]
theorem imbibitionGridSol_zero_time (D : ℝ → ℝ) (Nz : ℕ) (dt dz Kw Θext Θ₀ : ℝ) (j : ℕ) :
    imbibitionGridSol D Nz dt dz Kw Θext Θ₀ 0 j = initialImbibitionGrid Nz Θ₀ j := rfl

@[simp, grind =]
theorem imbibitionGridSol_succ_time (D : ℝ → ℝ) (Nz : ℕ) (dt dz Kw Θext Θ₀ : ℝ) (k j : ℕ) :
    imbibitionGridSol D Nz dt dz Kw Θext Θ₀ (k + 1) j =
      imbibitionStep D Nz dt dz Kw Θext (imbibitionGridSol D Nz dt dz Kw Θext Θ₀ k) j := by
  rw [imbibitionGridSol_def, imbibitionIter_succ]
  rfl

/-- The bottom boundary `j = 0` remains saturated (`1`) at every discrete time step `k`. -/
@[simp, grind =]
theorem imbibitionGridSol_bottom (D : ℝ → ℝ) (Nz : ℕ) (dt dz Kw Θext Θ₀ : ℝ) (k : ℕ) :
    imbibitionGridSol D Nz dt dz Kw Θext Θ₀ k 0 = 1 := by
  cases k with
  | zero => simp
  | succ k => simp

/-- Grid locality of `imbibitionStep`: if `u` and `v` agree on `{0, ..., Nz}`, then their single
time-step updates agree everywhere (in particular on `{0, ..., Nz}`). -/
theorem imbibitionStep_congr (D : ℝ → ℝ) (Nz : ℕ) (dt dz Kw Θext : ℝ) {u v : ℕ → ℝ}
    (huv : ∀ i ≤ Nz, u i = v i) (j : ℕ) :
    imbibitionStep D Nz dt dz Kw Θext u j = imbibitionStep D Nz dt dz Kw Θext v j := by
  simp only [imbibitionStep]
  split_ifs with hj0 hjlt hjeq
  · rfl
  · have huj : u j = v j := huv j (by omega)
    have huj1 : u (j + 1) = v (j + 1) := huv (j + 1) (by omega)
    have hujm : u (j - 1) = v (j - 1) := huv (j - 1) (by omega)
    simp only [numericalFluxRight, numericalFluxLeft, interfaceDiffusivityRight,
      interfaceDiffusivityLeft, huj, huj1, hujm]
  · simp only [robinTopUpdate, huv (Nz - 1) (Nat.sub_le Nz 1), huv (Nz - 2) (Nat.sub_le Nz 2)]
  · rfl

/-- Grid locality of `imbibitionIter`: if `u` and `v` agree on `{0, ..., Nz}`, then their `k`-step
iterates agree on `{0, ..., Nz}` for every `k : ℕ`. -/
theorem imbibitionIter_congr (D : ℝ → ℝ) (Nz : ℕ) (dt dz Kw Θext : ℝ) {u v : ℕ → ℝ}
    (huv : ∀ i ≤ Nz, u i = v i) (k : ℕ) {j : ℕ} (hj : j ≤ Nz) :
    imbibitionIter D Nz dt dz Kw Θext u k j = imbibitionIter D Nz dt dz Kw Θext v k j := by
  induction k generalizing j with
  | zero => exact huv j hj
  | succ k ih =>
    rw [imbibitionIter_succ, imbibitionIter_succ]
    exact imbibitionStep_congr D Nz dt dz Kw Θext (fun i hi ↦ ih hi) j

/-- Subset-local diffusivity congruence for `imbibitionStep`: if `D₁` and `D₂` agree on a set `S`
containing `u i` for all `i ≤ Nz`, then `imbibitionStep D₁` and `imbibitionStep D₂` agree on `u`.
-/
theorem imbibitionStep_congr_diffusivity_on {D₁ D₂ : ℝ → ℝ} {S : Set ℝ} (hD : Set.EqOn D₁ D₂ S)
    (Nz : ℕ) (dt dz Kw Θext : ℝ) {u : ℕ → ℝ} (hu : ∀ i ≤ Nz, u i ∈ S) :
    imbibitionStep D₁ Nz dt dz Kw Θext u = imbibitionStep D₂ Nz dt dz Kw Θext u := by
  ext j
  simp only [imbibitionStep]
  split_ifs with hj0 hjlt hjeq
  · rfl
  · have h1 : D₁ (u j) = D₂ (u j) := hD (hu j (by omega))
    have h2 : D₁ (u (j + 1)) = D₂ (u (j + 1)) := hD (hu (j + 1) (by omega))
    have h3 : D₁ (u (j - 1)) = D₂ (u (j - 1)) := hD (hu (j - 1) (by omega))
    simp only [numericalFluxRight, numericalFluxLeft, interfaceDiffusivityRight,
      interfaceDiffusivityLeft, h1, h2, h3]
  · rfl
  · rfl

/-- Subset-local diffusivity congruence for `imbibitionIter`: if `D₁` and `D₂` agree on `S` and all
grid values up to step `k` remain in `S`, then the `k`-th iterates under `D₁` and `D₂` coincide. -/
theorem imbibitionIter_congr_diffusivity_on {D₁ D₂ : ℝ → ℝ} {S : Set ℝ} (hD : Set.EqOn D₁ D₂ S)
    (Nz : ℕ) (dt dz Kw Θext : ℝ) (u₀ : ℕ → ℝ) (k : ℕ)
    (hu : ∀ l < k, ∀ i ≤ Nz, imbibitionIter D₁ Nz dt dz Kw Θext u₀ l i ∈ S) :
    imbibitionIter D₁ Nz dt dz Kw Θext u₀ k = imbibitionIter D₂ Nz dt dz Kw Θext u₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have heq : imbibitionIter D₁ Nz dt dz Kw Θext u₀ k =
        imbibitionIter D₂ Nz dt dz Kw Θext u₀ k :=
      ih fun l hl i hi ↦ hu l (Nat.lt_succ_of_lt hl) i hi
    rw [imbibitionIter_succ, imbibitionIter_succ, ← heq]
    exact imbibitionStep_congr_diffusivity_on hD Nz dt dz Kw Θext (hu k (Nat.lt_succ_self k))

/-- Pointwise diffusivity congruence for `imbibitionStep`. -/
theorem imbibitionStep_congr_diffusivity {D₁ D₂ : ℝ → ℝ} (hD : ∀ x, D₁ x = D₂ x)
    (Nz : ℕ) (dt dz Kw Θext : ℝ) (u : ℕ → ℝ) :
    imbibitionStep D₁ Nz dt dz Kw Θext u = imbibitionStep D₂ Nz dt dz Kw Θext u :=
  imbibitionStep_congr_diffusivity_on (S := Set.univ) (fun x _ ↦ hD x) Nz dt dz Kw Θext
    (fun _ _ ↦ trivial)

/-- Pointwise diffusivity congruence for `imbibitionIter` at every time step `k`. -/
theorem imbibitionIter_congr_diffusivity {D₁ D₂ : ℝ → ℝ} (hD : ∀ x, D₁ x = D₂ x)
    (Nz : ℕ) (dt dz Kw Θext : ℝ) (u₀ : ℕ → ℝ) (k : ℕ) :
    imbibitionIter D₁ Nz dt dz Kw Θext u₀ k = imbibitionIter D₂ Nz dt dz Kw Θext u₀ k :=
  imbibitionIter_congr_diffusivity_on (S := Set.univ) (fun x _ ↦ hD x) Nz dt dz Kw Θext u₀ k
    (fun _ _ _ _ ↦ trivial)

/-- Pointwise diffusivity congruence for `imbibitionGridSol`: identical diffusivity laws produce
identical discrete moisture distributions at all times and nodes. -/
theorem imbibitionGridSol_congr_diffusivity {D₁ D₂ : ℝ → ℝ} (hD : ∀ x, D₁ x = D₂ x)
    (Nz : ℕ) (dt dz Kw Θext Θ₀ : ℝ) (k j : ℕ) :
    imbibitionGridSol D₁ Nz dt dz Kw Θext Θ₀ k j =
      imbibitionGridSol D₂ Nz dt dz Kw Θext Θ₀ k j :=
  congr_fun (imbibitionIter_congr_diffusivity hD Nz dt dz Kw Θext (initialImbibitionGrid Nz Θ₀) k) j

end StencilAndIteration

/-! ### 3. Conservation, Discrete Maximum Principle, and Robin Consistency -/

section ConservationAndStability

/-- Conservative telescoping of numerical fluxes across interior control volumes `{1, ..., Nz - 1}`
for `1 ≤ Nz`: the sum of local flux differences equals the net boundary flux
`numericalFluxRight D u (Nz - 1) - numericalFluxRight D u 0`. -/
theorem sum_interior_flux_diff (D : ℝ → ℝ) (u : ℕ → ℝ) {Nz : ℕ} (hNz : 1 ≤ Nz) :
    ∑ j ∈ Finset.Ico 1 Nz, (numericalFluxRight D u j - numericalFluxLeft D u j) =
      numericalFluxRight D u (Nz - 1) - numericalFluxRight D u 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hNz
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hle : 1 ≤ 1 + m := by omega
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, Finset.sum_Ico_succ_top hle,
      ih (by omega), show 1 + m = m + 1 by omega, numericalFluxLeft_succ]
    simp only [Nat.add_sub_cancel]
    ring

/-- Discrete interior mass balance: for `1 ≤ Nz`, the sum of updated interior nodal values equals
the prior interior sum plus `(dt / dz ^ 2)` times the net flux across interfaces `Nz - 1/2` and
`1/2`. -/
theorem sum_interior_imbibitionStep (D : ℝ → ℝ) {Nz : ℕ} (hNz : 1 ≤ Nz)
    (dt dz Kw Θext : ℝ) (u : ℕ → ℝ) :
    ∑ j ∈ Finset.Ico 1 Nz, imbibitionStep D Nz dt dz Kw Θext u j =
      (∑ j ∈ Finset.Ico 1 Nz, u j) +
        (dt / dz ^ 2) * (numericalFluxRight D u (Nz - 1) - numericalFluxRight D u 0) := by
  have hcongr :
      ∑ j ∈ Finset.Ico 1 Nz, imbibitionStep D Nz dt dz Kw Θext u j =
        ∑ j ∈ Finset.Ico 1 Nz,
          (u j + (dt / dz ^ 2) * (numericalFluxRight D u j - numericalFluxLeft D u j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hjNz⟩
    exact imbibitionStep_of_pos_of_lt D (by omega) hjNz dt dz Kw Θext u
  rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, sum_interior_flux_diff D u hNz]

/-- Left convex-combination stencil weight `(dt / dz ^ 2) * interfaceDiffusivityLeft D u j` at node
`j`. -/
noncomputable def stencilWeightLeft (D : ℝ → ℝ) (dt dz : ℝ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  (dt / dz ^ 2) * interfaceDiffusivityLeft D u j

/-- Definitional unfolding of `stencilWeightLeft`. -/
theorem stencilWeightLeft_def (D : ℝ → ℝ) (dt dz : ℝ) (u : ℕ → ℝ) (j : ℕ) :
    stencilWeightLeft D dt dz u j = (dt / dz ^ 2) * interfaceDiffusivityLeft D u j := rfl

/-- Right convex-combination stencil weight `(dt / dz ^ 2) * interfaceDiffusivityRight D u j` at
node `j`. -/
noncomputable def stencilWeightRight (D : ℝ → ℝ) (dt dz : ℝ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  (dt / dz ^ 2) * interfaceDiffusivityRight D u j

/-- Definitional unfolding of `stencilWeightRight`. -/
theorem stencilWeightRight_def (D : ℝ → ℝ) (dt dz : ℝ) (u : ℕ → ℝ) (j : ℕ) :
    stencilWeightRight D dt dz u j = (dt / dz ^ 2) * interfaceDiffusivityRight D u j := rfl

/-- Three-point affine combination representation of `imbibitionStep` at any interior node
`1 ≤ j < Nz`. -/
theorem imbibitionStep_eq_three_point_comb (D : ℝ → ℝ) {Nz j : ℕ} (hj1 : 1 ≤ j) (hjNz : j < Nz)
    (dt dz Kw Θext : ℝ) (u : ℕ → ℝ) :
    imbibitionStep D Nz dt dz Kw Θext u j =
      stencilWeightLeft D dt dz u j * u (j - 1) +
        (1 - stencilWeightLeft D dt dz u j - stencilWeightRight D dt dz u j) * u j +
        stencilWeightRight D dt dz u j * u (j + 1) := by
  rw [imbibitionStep_of_pos_of_lt D (by omega) hjNz, numericalFluxRight_def, numericalFluxLeft_def,
    stencilWeightLeft_def, stencilWeightRight_def]
  ring

/-- Nonnegativity of `stencilWeightLeft` under `IsDiffusiveCFL` when `u (j - 1), u j ∈ [0, 1]`. -/
theorem stencilWeightLeft_nonneg {D : ℝ → ℝ} {dt dz : ℝ} (hcfl : IsDiffusiveCFL D dt dz)
    {u : ℕ → ℝ} {j : ℕ} (hu_prev : u (j - 1) ∈ Set.Icc (0 : ℝ) 1)
    (hu_curr : u j ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ stencilWeightLeft D dt dz u j := by
  rcases hcfl with ⟨hdt, hdz, hDnn, _, _⟩
  rw [stencilWeightLeft_def, interfaceDiffusivityLeft_def]
  have h1 : 0 ≤ D (u j) := hDnn _ hu_curr
  have h2 : 0 ≤ D (u (j - 1)) := hDnn _ hu_prev
  positivity

/-- Nonnegativity of `stencilWeightRight` under `IsDiffusiveCFL` when `u j, u (j + 1) ∈ [0, 1]`. -/
theorem stencilWeightRight_nonneg {D : ℝ → ℝ} {dt dz : ℝ} (hcfl : IsDiffusiveCFL D dt dz)
    {u : ℕ → ℝ} {j : ℕ} (hu_curr : u j ∈ Set.Icc (0 : ℝ) 1)
    (hu_next : u (j + 1) ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ stencilWeightRight D dt dz u j := by
  rcases hcfl with ⟨hdt, hdz, hDnn, _, _⟩
  rw [stencilWeightRight_def, interfaceDiffusivityRight_def]
  have h1 : 0 ≤ D (u j) := hDnn _ hu_curr
  have h2 : 0 ≤ D (u (j + 1)) := hDnn _ hu_next
  positivity

/-- Under `IsDiffusiveCFL`, the left and right stencil weights satisfy
`stencilWeightLeft D dt dz u j + stencilWeightRight D dt dz u j ≤ 1` whenever the three stencil
values lie in `[0, 1]`. -/
theorem stencilWeight_sum_le_one {D : ℝ → ℝ} {dt dz : ℝ} (hcfl : IsDiffusiveCFL D dt dz)
    {u : ℕ → ℝ} {j : ℕ} (hu_prev : u (j - 1) ∈ Set.Icc (0 : ℝ) 1)
    (hu_curr : u j ∈ Set.Icc (0 : ℝ) 1) (hu_next : u (j + 1) ∈ Set.Icc (0 : ℝ) 1) :
    stencilWeightLeft D dt dz u j + stencilWeightRight D dt dz u j ≤ 1 := by
  let M : ℝ := sSup (D '' Set.Icc 0 1)
  have hprev_le : D (u (j - 1)) ≤ M := hcfl.le_sSup hu_prev
  have hcurr_le : D (u j) ≤ M := hcfl.le_sSup hu_curr
  have hnext_le : D (u (j + 1)) ≤ M := hcfl.le_sSup hu_next
  have hratio_nn : 0 ≤ dt / dz ^ 2 := div_nonneg hcfl.1 (sq_nonneg dz)
  have hsum_D :
      interfaceDiffusivityLeft D u j + interfaceDiffusivityRight D u j ≤ 2 * M := by
    rw [interfaceDiffusivityLeft_def, interfaceDiffusivityRight_def]
    linarith
  calc
    stencilWeightLeft D dt dz u j + stencilWeightRight D dt dz u j
        = (dt / dz ^ 2) * (interfaceDiffusivityLeft D u j + interfaceDiffusivityRight D u j) := by
          rw [stencilWeightLeft_def, stencilWeightRight_def, mul_add]
    _ ≤ (dt / dz ^ 2) * (2 * M) := mul_le_mul_of_nonneg_left hsum_D hratio_nn
    _ = 2 * M * (dt / dz ^ 2) := by ring
    _ ≤ 1 := hcfl.2.2.2.2

/-- Local discrete minimum principle at interior node `1 ≤ j < Nz` under `IsDiffusiveCFL`. -/
theorem min_le_imbibitionStep {D : ℝ → ℝ} {dt dz : ℝ} (hcfl : IsDiffusiveCFL D dt dz)
    {Nz j : ℕ} (hj1 : 1 ≤ j) (hjNz : j < Nz) (Kw Θext : ℝ) {u : ℕ → ℝ}
    (hu_prev : u (j - 1) ∈ Set.Icc (0 : ℝ) 1) (hu_curr : u j ∈ Set.Icc (0 : ℝ) 1)
    (hu_next : u (j + 1) ∈ Set.Icc (0 : ℝ) 1) :
    min (min (u (j - 1)) (u j)) (u (j + 1)) ≤ imbibitionStep D Nz dt dz Kw Θext u j := by
  rw [imbibitionStep_eq_three_point_comb D hj1 hjNz]
  let m : ℝ := min (min (u (j - 1)) (u j)) (u (j + 1))
  let αL : ℝ := stencilWeightLeft D dt dz u j
  let αR : ℝ := stencilWeightRight D dt dz u j
  have hαL : 0 ≤ αL := stencilWeightLeft_nonneg hcfl hu_prev hu_curr
  have hαR : 0 ≤ αR := stencilWeightRight_nonneg hcfl hu_curr hu_next
  have hαC : 0 ≤ 1 - αL - αR := by
    linarith [stencilWeight_sum_le_one hcfl hu_prev hu_curr hu_next]
  have hm1 : m ≤ u (j - 1) := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ u j := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ u (j + 1) := min_le_right _ _
  calc
    m = αL * m + (1 - αL - αR) * m + αR * m := by ring
    _ ≤ αL * u (j - 1) + (1 - αL - αR) * u j + αR * u (j + 1) :=
      add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hm1 hαL) (mul_le_mul_of_nonneg_left hm2 hαC))
        (mul_le_mul_of_nonneg_left hm3 hαR)

/-- Local discrete maximum principle at interior node `1 ≤ j < Nz` under `IsDiffusiveCFL`. -/
theorem imbibitionStep_le_max {D : ℝ → ℝ} {dt dz : ℝ} (hcfl : IsDiffusiveCFL D dt dz)
    {Nz j : ℕ} (hj1 : 1 ≤ j) (hjNz : j < Nz) (Kw Θext : ℝ) {u : ℕ → ℝ}
    (hu_prev : u (j - 1) ∈ Set.Icc (0 : ℝ) 1) (hu_curr : u j ∈ Set.Icc (0 : ℝ) 1)
    (hu_next : u (j + 1) ∈ Set.Icc (0 : ℝ) 1) :
    imbibitionStep D Nz dt dz Kw Θext u j ≤ max (max (u (j - 1)) (u j)) (u (j + 1)) := by
  rw [imbibitionStep_eq_three_point_comb D hj1 hjNz]
  let M : ℝ := max (max (u (j - 1)) (u j)) (u (j + 1))
  let αL : ℝ := stencilWeightLeft D dt dz u j
  let αR : ℝ := stencilWeightRight D dt dz u j
  have hαL : 0 ≤ αL := stencilWeightLeft_nonneg hcfl hu_prev hu_curr
  have hαR : 0 ≤ αR := stencilWeightRight_nonneg hcfl hu_curr hu_next
  have hαC : 0 ≤ 1 - αL - αR := by
    linarith [stencilWeight_sum_le_one hcfl hu_prev hu_curr hu_next]
  have hM1 : u (j - 1) ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM2 : u j ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM3 : u (j + 1) ≤ M := le_max_right _ _
  calc
    αL * u (j - 1) + (1 - αL - αR) * u j + αR * u (j + 1)
        ≤ αL * M + (1 - αL - αR) * M + αR * M :=
          add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hM1 hαL) (mul_le_mul_of_nonneg_left hM2 hαC))
            (mul_le_mul_of_nonneg_left hM3 hαR)
    _ = M := by ring

/-- Interior `[0, 1]` stability under `IsDiffusiveCFL`: if `u (j - 1), u j, u (j + 1) ∈ [0, 1]` at
an interior node `1 ≤ j < Nz`, then `imbibitionStep D Nz dt dz Kw Θext u j ∈ [0, 1]`. -/
theorem imbibitionStep_mem_Icc {D : ℝ → ℝ} {dt dz : ℝ} (hcfl : IsDiffusiveCFL D dt dz)
    {Nz j : ℕ} (hj1 : 1 ≤ j) (hjNz : j < Nz) (Kw Θext : ℝ) {u : ℕ → ℝ}
    (hu_prev : u (j - 1) ∈ Set.Icc (0 : ℝ) 1) (hu_curr : u j ∈ Set.Icc (0 : ℝ) 1)
    (hu_next : u (j + 1) ∈ Set.Icc (0 : ℝ) 1) :
    imbibitionStep D Nz dt dz Kw Θext u j ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · have hmin : 0 ≤ min (min (u (j - 1)) (u j)) (u (j + 1)) :=
      le_min (le_min hu_prev.1 hu_curr.1) hu_next.1
    exact hmin.trans (min_le_imbibitionStep hcfl hj1 hjNz Kw Θext hu_prev hu_curr hu_next)
  · have hmax : max (max (u (j - 1)) (u j)) (u (j + 1)) ≤ 1 :=
      max_le (max_le hu_prev.2 hu_curr.2) hu_next.2
    exact (imbibitionStep_le_max hcfl hj1 hjNz Kw Θext hu_prev hu_curr hu_next).trans hmax

/-- Sharpness of the CFL threshold `1`: for any constant diffusivity `M` and steps `dt, dz`
violating `2 * M * (dt / dz ^ 2) ≤ 1`, the `[0, 1]`-valued grid state `j ↦ if j = 1 then 0 else 1`
overshoots `[0, 1]` in a single step at interior node `j = 1`. -/
theorem imbibitionStep_not_mem_Icc_of_cfl_violated {M dt dz : ℝ} (hviol : 1 < 2 * M * (dt / dz ^ 2))
    (Kw Θext : ℝ) :
    (∀ j, (if j = 1 then (0 : ℝ) else 1) ∈ Set.Icc (0 : ℝ) 1) ∧
      imbibitionStep (fun _ ↦ M) 2 dt dz Kw Θext (fun j ↦ if j = 1 then 0 else 1) 1 ∉
        Set.Icc (0 : ℝ) 1 := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · split_ifs <;> simp
  · have hval :
        imbibitionStep (fun _ ↦ M) 2 dt dz Kw Θext (fun j ↦ if j = 1 then 0 else 1) 1 =
          2 * M * (dt / dz ^ 2) := by
      rw [imbibitionStep_of_pos_of_lt _ Nat.zero_lt_one (by omega)]
      simp only [numericalFluxRight, numericalFluxLeft, interfaceDiffusivityRight,
        interfaceDiffusivityLeft]
      norm_num
      ring
    rw [hval, Set.mem_Icc]
    intro hmem
    linarith [hmem.2]

/-- Explicit supercritical Courant evaluation (`2 * 1 * (1 / 1 ^ 2) = 2 > 1`): for unit diffusivity
and unit steps on `Nz = 2`, the `[0, 1]`-valued V-shaped profile updates to `2` at `j = 1`. -/
theorem imbibitionStep_cfl_counterexample_eq_two :
    imbibitionStep (fun _ ↦ (1 : ℝ)) 2 1 1 0 0 (fun j ↦ if j = 1 then 0 else 1) 1 = 2 := by
  rw [imbibitionStep_of_pos_of_lt _ Nat.zero_lt_one (by omega)]
  simp only [numericalFluxRight, numericalFluxLeft, interfaceDiffusivityRight,
    interfaceDiffusivityLeft]
  norm_num

/-- Explicit CFL-violation counterexample leaving `[0, 1]` in one step (`2 ∉ [0, 1]`). -/
theorem imbibitionStep_cfl_counterexample_not_mem_Icc :
    imbibitionStep (fun _ ↦ (1 : ℝ)) 2 1 1 0 0 (fun j ↦ if j = 1 then 0 else 1) 1 ∉
      Set.Icc (0 : ℝ) 1 := by
  rw [imbibitionStep_cfl_counterexample_eq_two, Set.mem_Icc]
  norm_num

end ConservationAndStability

/-! ### 4. Second-Order Consistency of the Top Robin Boundary Discretization -/

section RobinConsistency

/-- Second-order three-point backward finite-difference approximation
`(3 * uTop - 4 * uPrev1 + uPrev2) / (2 * dz)` to the boundary spatial derivative at `z = L`. -/
noncomputable def backwardThreePointDeriv (dz uTop uPrev1 uPrev2 : ℝ) : ℝ :=
  (3 * uTop - 4 * uPrev1 + uPrev2) / (2 * dz)

/-- Definitional unfolding of `backwardThreePointDeriv`. -/
theorem backwardThreePointDeriv_def (dz uTop uPrev1 uPrev2 : ℝ) :
    backwardThreePointDeriv dz uTop uPrev1 uPrev2 =
      (3 * uTop - 4 * uPrev1 + uPrev2) / (2 * dz) := rfl

/-- Strict positivity of the Robin boundary denominator `3 + 2 * Kw * dz` whenever `0 ≤ Kw` and
`0 ≤ dz`. -/
theorem robinDenom_pos {Kw dz : ℝ} (hKw : 0 ≤ Kw) (hdz : 0 ≤ dz) :
    0 < 3 + 2 * Kw * dz := by
  positivity

/-- Unique algebraic solvability of the second-order discretized Robin boundary condition:
for `0 < dz` and `3 + 2 * Kw * dz ≠ 0`, the three-point backward derivative equals
`Kw * (Θext - uTop)` if and only if `uTop = robinTopUpdate Nz dz Kw Θext u`. -/
theorem backwardThreePointDeriv_eq_robin_iff (Nz : ℕ) {dz : ℝ} (hdz : 0 < dz)
    {Kw : ℝ} (Θext uTop : ℝ) (u : ℕ → ℝ) (hden : 3 + 2 * Kw * dz ≠ 0) :
    backwardThreePointDeriv dz uTop (u (Nz - 1)) (u (Nz - 2)) = Kw * (Θext - uTop) ↔
      uTop = robinTopUpdate Nz dz Kw Θext u := by
  have h2dz : 2 * dz ≠ 0 := mul_ne_zero two_ne_zero hdz.ne'
  rw [backwardThreePointDeriv_def, robinTopUpdate_def, div_eq_iff h2dz, eq_div_iff hden]
  constructor <;> intro h <;> linarith

/-- Exactness of `backwardThreePointDeriv` on arbitrary quadratic polynomials
`z ↦ c₀ + c₁ * z + c₂ * z ^ 2` at `z = L` on any grid with `2 ≤ Nz` and `0 < L`. -/
theorem backwardThreePointDeriv_quadratic (c₀ c₁ c₂ : ℝ) {L : ℝ} (hL : 0 < L)
    {Nz : ℕ} (hNz : 2 ≤ Nz) :
    let P : ℝ → ℝ := fun z ↦ c₀ + c₁ * z + c₂ * z ^ 2
    backwardThreePointDeriv (spatialStep L Nz) (P L)
      (P (spatialNode L Nz (Nz - 1))) (P (spatialNode L Nz (Nz - 2))) = deriv P L := by
  intro P
  have hdz_pos : 0 < spatialStep L Nz := spatialStep_pos hL (by omega)
  have hdz_ne : spatialStep L Nz ≠ 0 := hdz_pos.ne'
  have hdP : HasDerivAt P (c₁ + 2 * c₂ * L) L := by
    have h1 : HasDerivAt (fun z : ℝ ↦ c₀ + c₁ * z) (c₁ * 1) L :=
      ((hasDerivAt_id' L).const_mul c₁).const_add c₀
    have h2 : HasDerivAt (fun z : ℝ ↦ c₂ * z ^ 2) (c₂ * (2 * L ^ (2 - 1))) L :=
      (hasDerivAt_pow 2 L).const_mul c₂
    exact (h1.fun_add h2).congr_deriv (by ring)
  rw [hdP.deriv, spatialNode_pred L (by omega), spatialNode_sub_two L hNz,
    backwardThreePointDeriv_def]
  dsimp only [P]
  field_simp [hdz_ne]
  ring

/-- Exact boundary value recovery on quadratic profiles: if a quadratic polynomial `P` satisfies
the continuous Robin boundary condition `deriv P L = Kw * (Θext - P L)`, then `robinTopUpdate`
recovers `P L` with zero discretization error for every `2 ≤ Nz`. -/
theorem robinTopUpdate_quadratic (c₀ c₁ c₂ Kw Θext : ℝ) {L : ℝ} (hL : 0 < L)
    {Nz : ℕ} (hNz : 2 ≤ Nz)
    (hbc : deriv (fun z : ℝ ↦ c₀ + c₁ * z + c₂ * z ^ 2) L =
      Kw * (Θext - (c₀ + c₁ * L + c₂ * L ^ 2)))
    (hden : 3 + 2 * Kw * spatialStep L Nz ≠ 0) :
    robinTopUpdate Nz (spatialStep L Nz) Kw Θext
      (fun j ↦ c₀ + c₁ * spatialNode L Nz j + c₂ * spatialNode L Nz j ^ 2) =
      c₀ + c₁ * L + c₂ * L ^ 2 := by
  have hdz : 0 < spatialStep L Nz := spatialStep_pos hL (by omega)
  have hquad := backwardThreePointDeriv_quadratic c₀ c₁ c₂ hL hNz
  dsimp only at hquad
  have hrob :
      backwardThreePointDeriv (spatialStep L Nz) (c₀ + c₁ * L + c₂ * L ^ 2)
        ((fun j ↦ c₀ + c₁ * spatialNode L Nz j + c₂ * spatialNode L Nz j ^ 2) (Nz - 1))
        ((fun j ↦ c₀ + c₁ * spatialNode L Nz j + c₂ * spatialNode L Nz j ^ 2) (Nz - 2)) =
        Kw * (Θext - (c₀ + c₁ * L + c₂ * L ^ 2)) :=
    hquad.trans hbc
  exact ((backwardThreePointDeriv_eq_robin_iff Nz hdz Θext (c₀ + c₁ * L + c₂ * L ^ 2)
    (fun j ↦ c₀ + c₁ * spatialNode L Nz j + c₂ * spatialNode L Nz j ^ 2) hden).mp hrob).symm

/-- Nonnegativity on `[0, b]` of a function vanishing at `0` with nonnegative `HasDerivWithinAt` on
`[0, b]`. -/
private lemma nonneg_of_hasDerivWithinAt_Icc {F F' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hF0 : F 0 = 0)
    (hFd : ∀ s ∈ Set.Icc 0 b, HasDerivWithinAt F (F' s) (Set.Icc 0 b) s)
    (hF' : ∀ s ∈ Set.Icc 0 b, 0 ≤ F' s) :
    ∀ s ∈ Set.Icc 0 b, 0 ≤ F s := by
  have hcont : ContinuousOn F (Set.Icc 0 b) := fun s hs ↦ (hFd s hs).continuousWithinAt
  have hmono : MonotoneOn F (Set.Icc 0 b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b) hcont
      (fun s hs ↦ (hFd s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ hF' s (interior_subset hs))
  intro s hs
  rw [← hF0]
  exact hmono ⟨le_rfl, hb⟩ hs hs.1

/-- Sharp `C^3` Taylor consistency bound on `[L - 2 * dz, L]` for `backwardThreePointDeriv`:
if `0 < dz`, `f` is `C^3` on `[L - 2 * dz, L]`, and its third iterated derivative on
`[L - 2 * dz, L]` is bounded in norm by `M₃`, then the boundary derivative truncation error is at
most `(M₃ / 3) * dz ^ 2`. -/
theorem abs_backwardThreePointDeriv_sub_derivWithin_le {f : ℝ → ℝ} {L dz M₃ : ℝ}
    (hdz : 0 < dz) (hf : ContDiffOn ℝ 3 f (Set.Icc (L - 2 * dz) L))
    (hM₃ : ∀ z ∈ Set.Icc (L - 2 * dz) L,
      ‖iteratedDerivWithin 3 f (Set.Icc (L - 2 * dz) L) z‖ ≤ M₃) :
    |backwardThreePointDeriv dz (f L) (f (L - dz)) (f (L - 2 * dz)) -
        derivWithin f (Set.Icc (L - 2 * dz) L) L| ≤
      (M₃ / 3) * dz ^ 2 := by
  let I : Set ℝ := Set.Icc (L - 2 * dz) L
  let J : Set ℝ := Set.Icc 0 dz
  have hI_lt : L - 2 * dz < L := by linarith
  have huI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hI_lt
  let f₁ : ℝ → ℝ := iteratedDerivWithin 1 f I
  let f₂ : ℝ → ℝ := iteratedDerivWithin 2 f I
  let f₃ : ℝ → ℝ := iteratedDerivWithin 3 f I
  have hdf₀ : ∀ z ∈ I, HasDerivWithinAt f (f₁ z) I z := by
    intro z hz
    have hdiff : DifferentiableOn ℝ (iteratedDerivWithin 0 f I) I :=
      hf.differentiableOn_iteratedDerivWithin (by norm_num) huI
    simpa only [iteratedDerivWithin_zero, f₁, iteratedDerivWithin_one] using
      (hdiff z hz).hasDerivWithinAt
  have hdf₁ : ∀ z ∈ I, HasDerivWithinAt f₁ (f₂ z) I z := by
    intro z hz
    have hdiff : DifferentiableOn ℝ f₁ I :=
      hf.differentiableOn_iteratedDerivWithin (by norm_num) huI
    have hd := (hdiff z hz).hasDerivWithinAt
    rwa [← iteratedDerivWithin_succ] at hd
  have hdf₂ : ∀ z ∈ I, HasDerivWithinAt f₂ (f₃ z) I z := by
    intro z hz
    have hdiff : DifferentiableOn ℝ f₂ I :=
      hf.differentiableOn_iteratedDerivWithin (by norm_num) huI
    have hd := (hdiff z hz).hasDerivWithinAt
    rwa [← iteratedDerivWithin_succ] at hd
  have hmap1 : MapsTo (fun r : ℝ ↦ L - r) J I := fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hmap2 : MapsTo (fun r : ℝ ↦ L - 2 * r) J I :=
    fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hd_sub1 : ∀ r ∈ J, HasDerivWithinAt (fun s : ℝ ↦ L - s) (-1) J r := fun r _ ↦
    ((hasDerivAt_id' r).const_sub L).hasDerivWithinAt
  have hd_sub2 : ∀ r ∈ J, HasDerivWithinAt (fun s : ℝ ↦ L - 2 * s) (-2) J r := fun r _ ↦
    (((hasDerivAt_id' r).const_mul 2).const_sub L).hasDerivWithinAt.congr_deriv (by ring)
  let G : ℝ → ℝ := fun r ↦ 3 * f L - 4 * f (L - r) + f (L - 2 * r) - 2 * r * f₁ L
  let G₁ : ℝ → ℝ := fun r ↦ 4 * f₁ (L - r) - 2 * f₁ (L - 2 * r) - 2 * f₁ L
  let G₂ : ℝ → ℝ := fun r ↦ 4 * (f₂ (L - 2 * r) - f₂ (L - r))
  have hGd : ∀ r ∈ J, HasDerivWithinAt G (G₁ r) J r := fun r hr ↦ by
    have hc1 : HasDerivWithinAt (fun s ↦ f (L - s)) (f₁ (L - r) * (-1)) J r :=
      (hdf₀ (L - r) (hmap1 hr)).comp r (hd_sub1 r hr) hmap1
    have hc2 : HasDerivWithinAt (fun s ↦ f (L - 2 * s)) (f₁ (L - 2 * r) * (-2)) J r :=
      (hdf₀ (L - 2 * r) (hmap2 hr)).comp r (hd_sub2 r hr) hmap2
    have hlin : HasDerivWithinAt (fun s ↦ 2 * s * f₁ L) (2 * f₁ L) J r :=
      (((hasDerivAt_id' r).const_mul (2 : ℝ)).mul_const (f₁ L)).hasDerivWithinAt.congr_deriv
        (by ring)
    exact ((((hc1.const_mul 4).const_sub (3 * f L)).fun_add hc2).fun_sub hlin).congr_deriv
      (by dsimp only [G₁]; ring)
  have hG₁d : ∀ r ∈ J, HasDerivWithinAt G₁ (G₂ r) J r := fun r hr ↦ by
    have hc1 : HasDerivWithinAt (fun s ↦ f₁ (L - s)) (f₂ (L - r) * (-1)) J r :=
      (hdf₁ (L - r) (hmap1 hr)).comp r (hd_sub1 r hr) hmap1
    have hc2 : HasDerivWithinAt (fun s ↦ f₁ (L - 2 * s)) (f₂ (L - 2 * r) * (-2)) J r :=
      HasDerivWithinAt.comp (h₂ := f₁) r (hdf₁ (L - 2 * r) (hmap2 hr)) (hd_sub2 r hr) hmap2
    exact (((hc1.const_mul 4).fun_sub (hc2.const_mul 2)).sub_const (2 * f₁ L)).congr_deriv
      (by dsimp only [G₂]; ring)
  have hG₂_bound : ∀ r ∈ J, |G₂ r| ≤ 4 * M₃ * r := fun r hr ↦ by
    have hsub_I : Set.Icc (L - 2 * r) (L - r) ⊆ I :=
      fun z hz ↦ ⟨by linarith [hz.1, hr.2], by linarith [hz.2, hr.1]⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.Icc (L - 2 * r) (L - r)) (f := f₂) (f' := f₃) (C := M₃)
      (fun z hz ↦ (hdf₂ z (hsub_I hz)).mono hsub_I)
      (fun z hz ↦ hM₃ z (hsub_I hz))
      (convex_Icc _ _) ⟨le_rfl, by linarith [hr.1]⟩ ⟨by linarith [hr.1], le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hr.1] : 0 ≤ (L - r) - (L - 2 * r))] at hmvt
    have hdiff_le : |f₂ (L - 2 * r) - f₂ (L - r)| ≤ M₃ * r := by
      rw [abs_sub_comm]
      exact hmvt.trans_eq (by ring)
    dsimp only [G₂]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hG₁_zero : G₁ 0 = 0 := by
    dsimp only [G₁]
    rw [mul_zero, sub_zero]
    ring
  have hG₁_bound : ∀ r ∈ J, |G₁ r| ≤ 2 * M₃ * r ^ 2 := fun r hr ↦ by
    have hquad_d : ∀ s ∈ J, HasDerivWithinAt (fun t : ℝ ↦ 2 * M₃ * t ^ 2) (4 * M₃ * s) J s :=
      fun s _ ↦
        (((hasDerivAt_pow 2 s).const_mul (2 * M₃)).hasDerivWithinAt (s := J)).congr_deriv (by ring)
    have hplus : 0 ≤ 2 * M₃ * r ^ 2 - G₁ r :=
      nonneg_of_hasDerivWithinAt_Icc hdz.le (by rw [hG₁_zero]; ring)
        (fun s hs ↦ (hquad_d s hs).fun_sub (hG₁d s hs))
        (fun s hs ↦ by linarith [(abs_le.mp (hG₂_bound s hs)).2]) r hr
    have hminus : 0 ≤ 2 * M₃ * r ^ 2 + G₁ r :=
      nonneg_of_hasDerivWithinAt_Icc hdz.le (by rw [hG₁_zero]; ring)
        (fun s hs ↦ (hquad_d s hs).fun_add (hG₁d s hs))
        (fun s hs ↦ by linarith [(abs_le.mp (hG₂_bound s hs)).1]) r hr
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hG_zero : G 0 = 0 := by
    dsimp only [G]
    rw [mul_zero, sub_zero]
    ring
  have hG_bound : |G dz| ≤ (2 / 3) * M₃ * dz ^ 3 := by
    have hdz_mem : dz ∈ J := ⟨hdz.le, le_rfl⟩
    have hcub_d : ∀ s ∈ J,
        HasDerivWithinAt (fun t : ℝ ↦ (2 / 3) * M₃ * t ^ 3) (2 * M₃ * s ^ 2) J s :=
      fun s _ ↦
        (((hasDerivAt_pow 3 s).const_mul ((2 / 3) * M₃)).hasDerivWithinAt (s := J)).congr_deriv
          (by ring)
    have hplus : 0 ≤ (2 / 3) * M₃ * dz ^ 3 - G dz :=
      nonneg_of_hasDerivWithinAt_Icc hdz.le (by rw [hG_zero]; ring)
        (fun s hs ↦ (hcub_d s hs).fun_sub (hGd s hs))
        (fun s hs ↦ by linarith [(abs_le.mp (hG₁_bound s hs)).2]) dz hdz_mem
    have hminus : 0 ≤ (2 / 3) * M₃ * dz ^ 3 + G dz :=
      nonneg_of_hasDerivWithinAt_Icc hdz.le (by rw [hG_zero]; ring)
        (fun s hs ↦ (hcub_d s hs).fun_add (hGd s hs))
        (fun s hs ↦ by linarith [(abs_le.mp (hG₁_bound s hs)).1]) dz hdz_mem
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h2dz_pos : 0 < 2 * dz := by positivity
  have hquot :
      backwardThreePointDeriv dz (f L) (f (L - dz)) (f (L - 2 * dz)) - derivWithin f I L =
        G dz / (2 * dz) := by
    rw [backwardThreePointDeriv_def, div_sub' h2dz_pos.ne']
    congr 1
    dsimp only [G, f₁]
    rw [iteratedDerivWithin_one]
  rw [hquot, abs_div, abs_of_pos h2dz_pos, div_le_iff₀ h2dz_pos]
  exact hG_bound.trans_eq (by ring)

/-- Sharp `C^3` Taylor consistency bound for `backwardThreePointDeriv` with global `ContDiff ℝ 3 f`:
if `0 < dz` and `‖iteratedDeriv 3 f z‖ ≤ M₃` on `[L - 2 * dz, L]`, then
`|backwardThreePointDeriv dz (f L) (f (L - dz)) (f (L - 2 * dz)) - deriv f L| ≤ (M₃ / 3) * dz ^ 2`.
-/
theorem abs_backwardThreePointDeriv_sub_deriv_le {f : ℝ → ℝ} {L dz M₃ : ℝ}
    (hdz : 0 < dz) (hf : ContDiff ℝ 3 f)
    (hM₃ : ∀ z ∈ Set.Icc (L - 2 * dz) L, ‖iteratedDeriv 3 f z‖ ≤ M₃) :
    |backwardThreePointDeriv dz (f L) (f (L - dz)) (f (L - 2 * dz)) - deriv f L| ≤
      (M₃ / 3) * dz ^ 2 := by
  let I : Set ℝ := Set.Icc (L - 2 * dz) L
  have huI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  have hL_mem : L ∈ I := ⟨by linarith, le_rfl⟩
  have hd_eq : derivWithin f I L = deriv f L := by
    rw [← iteratedDerivWithin_one, iteratedDerivWithin_eq_iteratedDeriv huI
      (hf.of_le (by norm_num)).contDiffAt hL_mem, iteratedDeriv_one]
  rw [← hd_eq]
  refine abs_backwardThreePointDeriv_sub_derivWithin_le hdz hf.contDiffOn fun z hz ↦ ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv huI hf.contDiffAt hz]
  exact hM₃ z hz

/-- Sharpness witness for the `(M₃ / 3) * dz ^ 2` constant in
`abs_backwardThreePointDeriv_sub_deriv_le`: on the normalized cubic `z ↦ (z - L) ^ 3 / 6` (whose
third derivative is identically `1`), the truncation error equals `-(1 / 3) * dz ^ 2`. -/
theorem backwardThreePointDeriv_cubic_error (L : ℝ) {dz : ℝ} (hdz : dz ≠ 0) :
    backwardThreePointDeriv dz ((L - L) ^ 3 / 6) (((L - dz) - L) ^ 3 / 6)
      (((L - 2 * dz) - L) ^ 3 / 6) - deriv (fun z : ℝ ↦ (z - L) ^ 3 / 6) L =
      -(1 / 3 : ℝ) * dz ^ 2 := by
  have hd : HasDerivAt (fun z : ℝ ↦ (z - L) ^ 3 / 6) 0 L :=
    ((((hasDerivAt_id' L).sub_const L).pow 3).div_const 6).congr_deriv (by norm_num)
  rw [hd.deriv, sub_zero, backwardThreePointDeriv_def]
  field_simp [hdz]
  ring

end RobinConsistency

/-! ### 5. Trapezoidal Imbibition Curve and Forward Operator -/

section TrapezoidalObservable

/-- Composite trapezoidal quadrature weight `w_j` on `{0, ..., Nz}`: `1 / 2` at the endpoints
`j = 0` and `j = Nz`, `1` at interior nodes `1 ≤ j < Nz`, and `0` for `j > Nz`. -/
noncomputable def trapezoidalWeight (Nz j : ℕ) : ℝ :=
  if j = 0 ∨ j = Nz then 1 / 2 else if j < Nz then 1 else 0

/-- Definitional unfolding of `trapezoidalWeight`. -/
theorem trapezoidalWeight_def (Nz j : ℕ) :
    trapezoidalWeight Nz j = if j = 0 ∨ j = Nz then 1 / 2 else if j < Nz then 1 else 0 := rfl

@[simp, grind =]
theorem trapezoidalWeight_zero (Nz : ℕ) : trapezoidalWeight Nz 0 = 1 / 2 := by
  simp [trapezoidalWeight]

@[simp, grind =]
theorem trapezoidalWeight_self (Nz : ℕ) : trapezoidalWeight Nz Nz = 1 / 2 := by
  simp [trapezoidalWeight]

/-- At any interior node `0 < j < Nz`, `trapezoidalWeight Nz j = 1`. -/
theorem trapezoidalWeight_of_pos_of_lt {Nz j : ℕ} (hj0 : 0 < j) (hjNz : j < Nz) :
    trapezoidalWeight Nz j = 1 := by
  have h0 : j ≠ 0 := hj0.ne'
  have hN : j ≠ Nz := hjNz.ne
  simp [trapezoidalWeight, h0, hN, hjNz]

/-- Beyond the grid (`Nz < j`), `trapezoidalWeight Nz j = 0`. -/
theorem trapezoidalWeight_of_gt {Nz j : ℕ} (hj : Nz < j) : trapezoidalWeight Nz j = 0 := by
  have h0 : j ≠ 0 := by omega
  have hN : j ≠ Nz := by omega
  have hlt : ¬ j < Nz := by omega
  simp [trapezoidalWeight, h0, hN, hlt]

/-- Weighted-sum form of discrete cumulative water uptake per unit area
`ρ * ∑ j ∈ range (Nz + 1), w_j * u_j * dz`. -/
noncomputable def discreteWaterUptakeWeighted (ρ dz : ℝ) (Nz : ℕ) (u : ℕ → ℝ) : ℝ :=
  ρ * ∑ j ∈ Finset.range (Nz + 1), trapezoidalWeight Nz j * u j * dz

/-- Definitional unfolding of `discreteWaterUptakeWeighted`. -/
theorem discreteWaterUptakeWeighted_def (ρ dz : ℝ) (Nz : ℕ) (u : ℕ → ℝ) :
    discreteWaterUptakeWeighted ρ dz Nz u =
      ρ * ∑ j ∈ Finset.range (Nz + 1), trapezoidalWeight Nz j * u j * dz := rfl

/-- Endpoint-and-interior form of discrete cumulative water uptake per unit area
`ρ * (dz / 2) * (u 0 + 2 * ∑ j ∈ Ico 1 Nz, u j + u Nz)`. -/
noncomputable def discreteWaterUptake (ρ dz : ℝ) (Nz : ℕ) (u : ℕ → ℝ) : ℝ :=
  ρ * (dz / 2) * (u 0 + 2 * (∑ j ∈ Finset.Ico 1 Nz, u j) + u Nz)

/-- Definitional unfolding of `discreteWaterUptake`. -/
theorem discreteWaterUptake_def (ρ dz : ℝ) (Nz : ℕ) (u : ℕ → ℝ) :
    discreteWaterUptake ρ dz Nz u =
      ρ * (dz / 2) * (u 0 + 2 * (∑ j ∈ Finset.Ico 1 Nz, u j) + u Nz) := rfl

/-- `discreteWaterUptake` depends only on nodal values on `{0, ..., Nz}`. -/
theorem discreteWaterUptake_congr (ρ dz : ℝ) (Nz : ℕ) {u v : ℕ → ℝ}
    (huv : ∀ j ≤ Nz, u j = v j) :
    discreteWaterUptake ρ dz Nz u = discreteWaterUptake ρ dz Nz v := by
  rw [discreteWaterUptake_def, discreteWaterUptake_def, huv 0 (Nat.zero_le Nz), huv Nz le_rfl]
  have hsum : ∑ j ∈ Finset.Ico 1 Nz, u j = ∑ j ∈ Finset.Ico 1 Nz, v j :=
    Finset.sum_congr rfl fun j hj ↦ huv j (Finset.mem_Ico.mp hj).2.le
  rw [hsum]

/-- Forward imbibition observable `Q̂_k` mapping a diffusivity law `D` and physical-numerical
parameters `(ρ, L, Nz, dt, Kw, Θext, Θ₀)` to the discrete cumulative water uptake at time step
`k`. -/
noncomputable def simulatedImbibitionCurve (D : ℝ → ℝ) (ρ L : ℝ) (Nz : ℕ)
    (dt Kw Θext Θ₀ : ℝ) (k : ℕ) : ℝ :=
  discreteWaterUptake ρ (spatialStep L Nz) Nz
    (imbibitionGridSol D Nz dt (spatialStep L Nz) Kw Θext Θ₀ k)

/-- Definitional unfolding of `simulatedImbibitionCurve`. -/
theorem simulatedImbibitionCurve_def (D : ℝ → ℝ) (ρ L : ℝ) (Nz : ℕ)
    (dt Kw Θext Θ₀ : ℝ) (k : ℕ) :
    simulatedImbibitionCurve D ρ L Nz dt Kw Θext Θ₀ k =
      discreteWaterUptake ρ (spatialStep L Nz) Nz
        (imbibitionGridSol D Nz dt (spatialStep L Nz) Kw Θext Θ₀ k) := rfl

/-- Pointwise diffusivity invariance of the forward imbibition curve `simulatedImbibitionCurve`. -/
theorem simulatedImbibitionCurve_congr_diffusivity {D₁ D₂ : ℝ → ℝ} (hD : ∀ x, D₁ x = D₂ x)
    (ρ L : ℝ) (Nz : ℕ) (dt Kw Θext Θ₀ : ℝ) (k : ℕ) :
    simulatedImbibitionCurve D₁ ρ L Nz dt Kw Θext Θ₀ k =
      simulatedImbibitionCurve D₂ ρ L Nz dt Kw Θext Θ₀ k := by
  rw [simulatedImbibitionCurve_def, simulatedImbibitionCurve_def]
  exact discreteWaterUptake_congr ρ (spatialStep L Nz) Nz fun j _ ↦
    imbibitionGridSol_congr_diffusivity hD Nz dt (spatialStep L Nz) Kw Θext Θ₀ k j

/-- Subset-local diffusivity invariance of `simulatedImbibitionCurve` when grid saturations remain
in `S`. -/
theorem simulatedImbibitionCurve_congr_diffusivity_on {D₁ D₂ : ℝ → ℝ} {S : Set ℝ}
    (hD : Set.EqOn D₁ D₂ S) (ρ L : ℝ) (Nz : ℕ) (dt Kw Θext Θ₀ : ℝ) (k : ℕ)
    (hu : ∀ l < k, ∀ i ≤ Nz,
      imbibitionGridSol D₁ Nz dt (spatialStep L Nz) Kw Θext Θ₀ l i ∈ S) :
    simulatedImbibitionCurve D₁ ρ L Nz dt Kw Θext Θ₀ k =
      simulatedImbibitionCurve D₂ ρ L Nz dt Kw Θext Θ₀ k := by
  rw [simulatedImbibitionCurve_def, simulatedImbibitionCurve_def]
  refine discreteWaterUptake_congr ρ (spatialStep L Nz) Nz fun j _ ↦ ?_
  exact congr_fun (imbibitionIter_congr_diffusivity_on hD Nz dt (spatialStep L Nz) Kw Θext
    (initialImbibitionGrid Nz Θ₀) k hu) j

/-- Equivalence of the weighted trapezoidal sum `discreteWaterUptakeWeighted` and the
endpoint-and-interior formula `discreteWaterUptake` for `1 ≤ Nz`. -/
theorem discreteWaterUptakeWeighted_eq_discreteWaterUptake (ρ dz : ℝ) {Nz : ℕ}
    (hNz : 1 ≤ Nz) (u : ℕ → ℝ) :
    discreteWaterUptakeWeighted ρ dz Nz u = discreteWaterUptake ρ dz Nz u := by
  rw [discreteWaterUptakeWeighted_def, discreteWaterUptake_def, Finset.sum_range_succ]
  have hrange : Finset.range Nz = insert 0 (Finset.Ico 1 Nz) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_not_mem : (0 : ℕ) ∉ Finset.Ico 1 Nz := by simp
  rw [hrange, Finset.sum_insert h0_not_mem, trapezoidalWeight_zero, trapezoidalWeight_self]
  have hint :
      ∑ j ∈ Finset.Ico 1 Nz, trapezoidalWeight Nz j * u j * dz =
        dz * ∑ j ∈ Finset.Ico 1 Nz, u j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hjlt⟩
    rw [trapezoidalWeight_of_pos_of_lt (by omega) hjlt]
    ring
  rw [hint]
  ring

/-- Bridge from `discreteWaterUptake` on sampled spatial nodes to
`ρ * intervalIntegral.compositeTrapezoidal f 0 L Nz` for `1 ≤ Nz`. -/
theorem discreteWaterUptake_eq_mul_compositeTrapezoidal (ρ L : ℝ) {Nz : ℕ}
    (hNz : 1 ≤ Nz) (f : ℝ → ℝ) :
    discreteWaterUptake ρ (spatialStep L Nz) Nz (fun j ↦ f (spatialNode L Nz j)) =
      ρ * intervalIntegral.compositeTrapezoidal f 0 L Nz := by
  have hNz0 : Nz ≠ 0 := by omega
  rw [discreteWaterUptake_def, spatialNode_zero, spatialNode_self L hNz0,
    spatialStep_eq_trapezoidalStep,
    intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico f 0 L hNz0]
  have hsum :
      ∑ j ∈ Finset.Ico 1 Nz, f (spatialNode L Nz j) =
        ∑ j ∈ Finset.Ico 1 Nz, f (intervalIntegral.trapezoidalNode 0 L Nz j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [spatialNode_eq_trapezoidalNode]
  rw [hsum]
  ring

/-- Global `C^2` quadratic Taylor extension of a `ContDiffOn ℝ 2 f (Set.Icc a b)` function (`a < b`)
matching `f`, `iteratedDerivWithin 1 f (Set.Icc a b)`, and `iteratedDerivWithin 2 f (Set.Icc a b)`
on `Set.Icc a b` with two everywhere-defined derivatives on `ℝ`. -/
private lemma exists_hasDerivAt_extension_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) :
    ∃ g g₁ g₂ : ℝ → ℝ,
      (∀ x ∈ Set.Icc a b, g x = f x) ∧
      (∀ x ∈ Set.Icc a b, g₂ x = iteratedDerivWithin 2 f (Set.Icc a b) x) ∧
      (∀ x ∈ Set.Icc a b, HasDerivAt g (g₁ x) x) ∧
      (∀ x ∈ Set.Icc a b, HasDerivAt g₁ (g₂ x) x) ∧
      ContinuousOn g₂ (Set.Icc a b) := by
  let I : Set ℝ := Set.Icc a b
  have huI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  let f₁ : ℝ → ℝ := iteratedDerivWithin 1 f I
  let f₂ : ℝ → ℝ := iteratedDerivWithin 2 f I
  let Qa : ℝ → ℝ := fun x ↦ f a + f₁ a * (x - a) + (1 / 2) * f₂ a * (x - a) ^ 2
  let Qb : ℝ → ℝ := fun x ↦ f b + f₁ b * (x - b) + (1 / 2) * f₂ b * (x - b) ^ 2
  let Qa₁ : ℝ → ℝ := fun x ↦ f₁ a + f₂ a * (x - a)
  let Qb₁ : ℝ → ℝ := fun x ↦ f₁ b + f₂ b * (x - b)
  let g : ℝ → ℝ := fun x ↦ if x < a then Qa x else if x ≤ b then f x else Qb x
  let g₁ : ℝ → ℝ := fun x ↦ if x < a then Qa₁ x else if x ≤ b then f₁ x else Qb₁ x
  let g₂ : ℝ → ℝ := fun x ↦ if x < a then f₂ a else if x ≤ b then f₂ x else f₂ b
  have hg_eq : ∀ x ∈ I, g x = f x := fun x hx ↦ by
    dsimp only [g]
    rw [ite_eq_right (not_lt.mpr hx.1), ite_eq_left hx.2]
  have hg₁_eq : ∀ x ∈ I, g₁ x = f₁ x := fun x hx ↦ by
    dsimp only [g₁]
    rw [ite_eq_right (not_lt.mpr hx.1), ite_eq_left hx.2]
  have hg₂_eq : ∀ x ∈ I, g₂ x = f₂ x := fun x hx ↦ by
    dsimp only [g₂]
    rw [ite_eq_right (not_lt.mpr hx.1), ite_eq_left hx.2]
  have hdf₀ : ∀ x ∈ I, HasDerivWithinAt f (f₁ x) I x := fun x hx ↦ by
    have hdiff : DifferentiableOn ℝ (iteratedDerivWithin 0 f I) I :=
      hf.differentiableOn_iteratedDerivWithin (by norm_num) huI
    simpa only [iteratedDerivWithin_zero, f₁, iteratedDerivWithin_one] using
      (hdiff x hx).hasDerivWithinAt
  have hdf₁ : ∀ x ∈ I, HasDerivWithinAt f₁ (f₂ x) I x := fun x hx ↦ by
    have hdiff : DifferentiableOn ℝ f₁ I :=
      hf.differentiableOn_iteratedDerivWithin (by norm_num) huI
    have hd := (hdiff x hx).hasDerivWithinAt
    rwa [← iteratedDerivWithin_succ] at hd
  have hdg₀_I : ∀ x ∈ I, HasDerivWithinAt g (g₁ x) I x := fun x hx ↦ by
    rw [hg₁_eq x hx]
    exact (hdf₀ x hx).congr hg_eq (hg_eq x hx)
  have hdg₁_I : ∀ x ∈ I, HasDerivWithinAt g₁ (g₂ x) I x := fun x hx ↦ by
    rw [hg₂_eq x hx]
    exact (hdf₁ x hx).congr hg₁_eq (hg₁_eq x hx)
  have hglue : ∀ {h h' : ℝ → ℝ} (hd_I : ∀ x ∈ I, HasDerivWithinAt h (h' x) I x)
      (hL_left : HasDerivWithinAt h (h' a) (Set.Iic a) a)
      (hR_right : HasDerivWithinAt h (h' b) (Set.Ici b) b),
      ∀ x ∈ I, HasDerivAt h (h' x) x := by
    intro h h' hd_I hL_left hR_right x hx
    rcases eq_or_lt_of_le hx.1 with heqa | hax
    · rw [← heqa] at hx ⊢
      have h_right : HasDerivWithinAt h (h' a) (Set.Ici a) a := by
        rw [← hasDerivWithinAt_inter (Iio_mem_nhds hab)]
        exact (hd_I a hx).mono fun y hy ↦ ⟨hy.1, hy.2.le⟩
      have hunion := hL_left.union h_right
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · rcases eq_or_lt_of_le hx.2 with heqb | hxb
      · rw [heqb] at hx ⊢
        have h_left : HasDerivWithinAt h (h' b) (Set.Iic b) b := by
          rw [← hasDerivWithinAt_inter (Ioi_mem_nhds hab)]
          exact (hd_I b hx).mono fun y hy ↦ ⟨hy.2.le, hy.1⟩
        have hunion := h_left.union hR_right
        rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      · exact (hd_I x hx).hasDerivAt (Icc_mem_nhds hax hxb)
  have hQa_eq_a : g a = Qa a := by
    rw [hg_eq a ⟨le_rfl, hab.le⟩]
    dsimp only [Qa]
    ring
  have hQb_eq_b : g b = Qb b := by
    rw [hg_eq b ⟨hab.le, le_rfl⟩]
    dsimp only [Qb]
    ring
  have hQa₁_eq_a : g₁ a = Qa₁ a := by
    rw [hg₁_eq a ⟨le_rfl, hab.le⟩]
    dsimp only [Qa₁]
    ring
  have hQb₁_eq_b : g₁ b = Qb₁ b := by
    rw [hg₁_eq b ⟨hab.le, le_rfl⟩]
    dsimp only [Qb₁]
    ring
  have hQa_d : HasDerivWithinAt g (g₁ a) (Set.Iic a) a := by
    have hd : HasDerivAt Qa (f₁ a) a := by
      have h1 : HasDerivAt (fun x : ℝ ↦ f a + f₁ a * (x - a)) (f₁ a * 1) a :=
        (((hasDerivAt_id' a).sub_const a).const_mul (f₁ a)).const_add (f a)
      have h2 : HasDerivAt (fun x : ℝ ↦ (1 / 2) * f₂ a * (x - a) ^ 2)
          ((1 / 2) * f₂ a * (2 * (a - a) ^ (2 - 1) * 1)) a :=
        (((hasDerivAt_id' a).sub_const a).pow 2).const_mul ((1 / 2) * f₂ a)
      exact (h1.fun_add h2).congr_deriv (by ring)
    rw [hg₁_eq a ⟨le_rfl, hab.le⟩]
    refine hd.hasDerivWithinAt.congr (fun y hy ↦ ?_) hQa_eq_a
    rcases lt_or_eq_of_le hy with hlt | rfl
    · dsimp only [g]
      exact ite_eq_left hlt
    · exact hQa_eq_a
  have hQb_d : HasDerivWithinAt g (g₁ b) (Set.Ici b) b := by
    have hd : HasDerivAt Qb (f₁ b) b := by
      have h1 : HasDerivAt (fun x : ℝ ↦ f b + f₁ b * (x - b)) (f₁ b * 1) b :=
        (((hasDerivAt_id' b).sub_const b).const_mul (f₁ b)).const_add (f b)
      have h2 : HasDerivAt (fun x : ℝ ↦ (1 / 2) * f₂ b * (x - b) ^ 2)
          ((1 / 2) * f₂ b * (2 * (b - b) ^ (2 - 1) * 1)) b :=
        (((hasDerivAt_id' b).sub_const b).pow 2).const_mul ((1 / 2) * f₂ b)
      exact (h1.fun_add h2).congr_deriv (by ring)
    rw [hg₁_eq b ⟨hab.le, le_rfl⟩]
    refine hd.hasDerivWithinAt.congr (fun y hy ↦ ?_) hQb_eq_b
    rcases eq_or_lt_of_le hy with heqb | hgt
    · rw [← heqb]
      exact hQb_eq_b
    · dsimp only [g]
      rw [ite_eq_right (not_lt.mpr (hab.trans hgt).le), ite_eq_right (not_le.mpr hgt)]
  have hQa₁_d : HasDerivWithinAt g₁ (g₂ a) (Set.Iic a) a := by
    have hd : HasDerivAt Qa₁ (f₂ a) a :=
      ((((hasDerivAt_id' a).sub_const a).const_mul (f₂ a)).const_add (f₁ a)).congr_deriv (by ring)
    rw [hg₂_eq a ⟨le_rfl, hab.le⟩]
    refine hd.hasDerivWithinAt.congr (fun y hy ↦ ?_) hQa₁_eq_a
    rcases lt_or_eq_of_le hy with hlt | rfl
    · dsimp only [g₁]
      exact ite_eq_left hlt
    · exact hQa₁_eq_a
  have hQb₁_d : HasDerivWithinAt g₁ (g₂ b) (Set.Ici b) b := by
    have hd : HasDerivAt Qb₁ (f₂ b) b :=
      ((((hasDerivAt_id' b).sub_const b).const_mul (f₂ b)).const_add (f₁ b)).congr_deriv (by ring)
    rw [hg₂_eq b ⟨hab.le, le_rfl⟩]
    refine hd.hasDerivWithinAt.congr (fun y hy ↦ ?_) hQb₁_eq_b
    rcases eq_or_lt_of_le hy with heqb | hgt
    · rw [← heqb]
      exact hQb₁_eq_b
    · dsimp only [g₁]
      rw [ite_eq_right (not_lt.mpr (hab.trans hgt).le), ite_eq_right (not_le.mpr hgt)]
  have hf₂_cont : ContinuousOn f₂ I := hf.continuousOn_iteratedDerivWithin le_rfl huI
  exact ⟨g, g₁, g₂, hg_eq, hg₂_eq, hglue hdg₀_I hQa_d hQb_d, hglue hdg₁_I hQa₁_d hQb₁_d,
    hf₂_cont.congr hg₂_eq⟩

/-- Second-order `O(1 / Nz ^ 2)` quadrature error bound for `discreteWaterUptake`:
if `0 ≤ L`, `1 ≤ Nz`, `f` is `C^2` on `[0, L]`, and its second iterated derivative on `[0, L]` is
bounded in norm by `M₂`, then
`|discreteWaterUptake ρ (spatialStep L Nz) Nz (fun j ↦ f (spatialNode L Nz j)) -
  ρ * ∫ z in 0..L, f z| ≤ |ρ| * (M₂ * L ^ 3 / (12 * Nz ^ 2))`. -/
theorem abs_discreteWaterUptake_sub_integral_le (ρ : ℝ) {L M₂ : ℝ} (hL : 0 ≤ L)
    {Nz : ℕ} (hNz : 1 ≤ Nz) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 L))
    (hM₂ : ∀ z ∈ Set.Icc 0 L, ‖iteratedDerivWithin 2 f (Set.Icc 0 L) z‖ ≤ M₂) :
    |discreteWaterUptake ρ (spatialStep L Nz) Nz (fun j ↦ f (spatialNode L Nz j)) -
        ρ * ∫ z in (0 : ℝ)..L, f z| ≤
      |ρ| * (M₂ * L ^ 3 / (12 * (Nz : ℝ) ^ 2)) := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · simp [discreteWaterUptake_def]
  · obtain ⟨g, g₁, g₂, hg_eq, hg₂_eq, hdg, hdg₁, hg₂_cont⟩ :=
      exists_hasDerivAt_extension_Icc hL_pos hf
    have hNz0 : Nz ≠ 0 := by omega
    have hu_eq :
        discreteWaterUptake ρ (spatialStep L Nz) Nz (fun j ↦ f (spatialNode L Nz j)) =
          ρ * intervalIntegral.compositeTrapezoidal g 0 L Nz := by
      rw [← discreteWaterUptake_eq_mul_compositeTrapezoidal ρ L hNz g]
      exact discreteWaterUptake_congr ρ (spatialStep L Nz) Nz fun j hj ↦
        (hg_eq _ (spatialNode_mem_Icc hL_pos.le hNz0 hj)).symm
    have hint_eq : ∫ z in (0 : ℝ)..L, f z = ∫ z in (0 : ℝ)..L, g z := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [uIcc_of_le hL_pos.le] at hz
      exact (hg_eq z hz).symm
    rw [hu_eq, hint_eq, ← mul_sub, abs_mul, abs_sub_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ρ)
    have hbound := intervalIntegral.abs_integral_sub_compositeTrapezoidal_le hL_pos.le
      (by omega : 0 < Nz) hdg hdg₁ (hg₂_cont.intervalIntegrable_of_Icc hL_pos.le)
      (fun z hz ↦ by
        rw [hg₂_eq z hz, ← Real.norm_eq_abs]
        exact hM₂ z hz)
    simpa only [sub_zero] using hbound

/-- Asymptotic convergence of `discreteWaterUptake` to the exact continuum water uptake
`ρ * ∫ z in 0..L, f z` as `Nz → ∞` for any `C^2` moisture profile on `[0, L]` (`0 ≤ L`). -/
theorem tendsto_discreteWaterUptake (ρ : ℝ) {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 L)) :
    Tendsto
      (fun Nz ↦ discreteWaterUptake ρ (spatialStep L Nz) Nz (fun j ↦ f (spatialNode L Nz j)))
      atTop (nhds (ρ * ∫ z in (0 : ℝ)..L, f z)) := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · simp [discreteWaterUptake_def]
  · obtain ⟨g, g₁, g₂, hg_eq, _, hdg, hdg₁, hg₂_cont⟩ :=
      exists_hasDerivAt_extension_Icc hL_pos hf
    have hint_eq : ∫ z in (0 : ℝ)..L, f z = ∫ z in (0 : ℝ)..L, g z := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [uIcc_of_le hL_pos.le] at hz
      exact (hg_eq z hz).symm
    rw [hint_eq]
    have htend :
        Tendsto (fun Nz ↦ ρ * intervalIntegral.compositeTrapezoidal g 0 L Nz) atTop
          (nhds (ρ * ∫ z in (0 : ℝ)..L, g z)) :=
      (intervalIntegral.tendsto_compositeTrapezoidal hL_pos.le hdg hdg₁ hg₂_cont).const_mul ρ
    refine htend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with Nz hNz
    rw [← discreteWaterUptake_eq_mul_compositeTrapezoidal ρ L hNz g]
    exact discreteWaterUptake_congr ρ (spatialStep L Nz) Nz fun j hj ↦
      hg_eq _ (spatialNode_mem_Icc hL_pos.le (by omega) hj)

end TrapezoidalObservable

end PorousMedium

end arxiv_2602_23932

end Papers
