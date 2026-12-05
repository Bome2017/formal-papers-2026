module

/- Source paper attribution (adapted work):
   Adapted from: Chathranee Jayathilaka and Mark B. Flegg,
   "Mathematical modeling of biochemical signal propagation in many-stage enzymatic pathways",
   arXiv:2604.15716 (v1), https://arxiv.org/abs/2604.15716v1.
   Copyright (c) 2026 Chathranee Jayathilaka, Mark B. Flegg; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2604_15716.PathwayModel

import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Stationary Spatial Distributions and Penetration Depth in Enzymatic Pathways

Stationary balance reduction, exact spatial iteration map `g(x; φ, B)`, long-time convergence of
the finite `N`-node cascade to the stationary profile, exact geometric tail decay rate `λ(B, φ)`,
large-coupling `B → ∞` expansions, unbiased continuous spatial approximation, penetration depth
`Δi`, and Koenigs tail comparison for Jayathilaka and Flegg, *Mathematical modeling of biochemical
signal propagation in many-stage enzymatic pathways* (`arXiv:2604.15716v1`, Section 2.3).

## Main declarations

- Flux & balance: `pathwayFluxRatePos`, `pathwayFluxRateNeg`, `pathwayFluxRatio`,
  `pathwayEdgeRate_eq_flux_diff`, `pathwayEdgeRate_eq_zero_iff_fluxRatio`,
  `stationaryAuxPlus`, `stationaryAuxMinus`, `stationaryChi`,
  `pathwayEdgeRate_eq_zero_iff_aux_quadratic`, `pathwayEdgeRate_eq_zero_iff_chi_quadratic`.
- Spatial map & cascade: `stationaryMap`, `stationaryMap_eq_quadraticSol2`,
  `stationaryMap_eq_quadraticSol`, `stationaryMap_eq_unbiased_moebius`,
  `stationaryMap_separatrix`, `contDiffOn_stationaryMap`,
  `pathwayEdgeRate_eq_zero_iff_eq_stationaryMap`, `existsUnique_abs_lt_one_chi_quadratic`,
  `strictMonoOn_stationaryMap`, `stationaryMap_lt_self_iff`,
  `self_lt_stationaryMap_iff`, `stationaryMap_eq_self_iff`, `stationaryProfile`,
  `strictAnti_stationaryProfile_of_lt_separatrix`, `tendsto_stationaryProfile_neg_one`,
  `strictMono_stationaryProfile_of_separatrix_lt`, `tendsto_stationaryProfile_one`,
  `tendsto_stationaryProfile_of_isPathwayCascadeSolution`.
- Decay & large-`B` asymptotics: `stationaryDecayRate`, `hasDerivAt_stationaryMap_one`,
  `abs_deriv_stationaryMap_one`, `hasDerivAt_stationaryMap_neg_one`,
  `abs_deriv_stationaryMap_neg_one`, `stationaryDecayRate_one_lt_one_iff`,
  `stationaryDecayRate_neg_one_lt_one_iff`, `tendsto_stationaryProfile_one_sub_ratio`,
  `tendsto_stationaryProfile_add_one_ratio`, `tendsto_mul_stationaryMap_unbiased_sub`,
  `tendsto_stationaryMap_atTop`, `tendsto_mul_stationaryMap_fixed_bias_sub`,
  `tendsto_mul_stationaryMap_weak_bias_sub`,
  `stationaryMap_large_B_nonzero_bias_discrepancy`.
- Continuous limit & penetration depth: `unbiasedContProfile`,
  `hasDerivAt_unbiasedContProfile`, `unbiasedTraversalDist`,
  `unbiasedTraversalDist_unbiasedContProfile`,
  `tendsto_unbiasedTraversalDist_sub_asymptotic`,
  `tendsto_exp_mul_one_sub_abs_unbiasedContProfile`, `approxPenetrationDepth`,
  `tendsto_approxPenetrationDepth_nhdsNE_zero`,
  `one_sub_abs_mul_decayRate_sub_approxPenetrationDepth`, `unbiasedPotential`,
  `unbiasedPotential_stationaryMap`, `trueTailAmplitude`,
  `tendsto_one_sub_abs_div_pow_trueTailAmplitude`, `truePenetrationDepth`,
  `tendsto_stationaryProfile_tail_fit`, `truePenetrationDepth_lt_approxPenetrationDepth`,
  `penetrationDepth_bound_direction_discrepancy`.

## Source correspondence

- Section 2.3 (`\label{sec:statdist}`, `Main_v1.tex` lines 189–238), Eqs.
  `\label{eq:inhibition_repeat}`, `\label{reducedStationaryBalanceGeneral}`,
  `\label{quadraticsimplified}`, `\label{quadraticSol}`, `\label{quadraticSol2}`: flux rates,
  `stationaryChi`, `stationaryMap`, `stationaryProfile`, and cascade limit.
- Section 2.3 (`Main_v1.tex` lines 245–284), Eqs. `\label{lambdaEq}`, `\label{Deltai}`,
  `\label{fig:spatial_delay}`: `stationaryDecayRate`, large-`B` expansions,
  `unbiasedContProfile`, `approxPenetrationDepth`, `truePenetrationDepth`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2604_15716

private lemma hasDerivAt_neg_fun {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ -f s) (-f') t :=
  ((hf.const_mul (-1)).congr_of_eventuallyEq (.of_forall fun _ ↦ by ring)).congr_deriv (by ring)
private def clampUnitLocal (z : ℝ) : ℝ := max (-1) (min 1 z)
private lemma clampUnitLocal_mem_Icc (z : ℝ) : clampUnitLocal z ∈ Icc (-1) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
private lemma clampUnitLocal_eq_of_mem_Icc {z : ℝ} (hz : z ∈ Icc (-1) 1) : clampUnitLocal z = z :=
  (max_eq_right (le_min (by norm_num) hz.1)).trans (min_eq_right hz.2)
private lemma monotone_clampUnitLocal : Monotone clampUnitLocal :=
  fun _ _ h ↦ max_le_max_left (-1) (min_le_min_left 1 h)

/-! ### 1. Flux Decomposition and Quadratic Stationary Balance -/

/-- Forward activation flux prefactor `φ⁺ = α * β * (1 + φ) / 4`. -/
def pathwayFluxRatePos (α β φ : ℝ) : ℝ := α * β * (1 + φ) / 4
/-- Explicit formula for `ODE.pathwayFluxRatePos`. -/
theorem pathwayFluxRatePos_def (α β φ : ℝ) : pathwayFluxRatePos α β φ = α * β * (1 + φ) / 4 := rfl
/-- Backward inactivation flux prefactor `φ⁻ = α * β * (1 - φ) / 4`. -/
def pathwayFluxRateNeg (α β φ : ℝ) : ℝ := α * β * (1 - φ) / 4
/-- Explicit formula for `ODE.pathwayFluxRateNeg`. -/
theorem pathwayFluxRateNeg_def (α β φ : ℝ) : pathwayFluxRateNeg α β φ = α * β * (1 - φ) / 4 := rfl
/-- Flux ratio `Φ = (1 + φ) / (1 - φ)`. -/
def pathwayFluxRatio (φ : ℝ) : ℝ := (1 + φ) / (1 - φ)
/-- Explicit formula for `ODE.pathwayFluxRatio`. -/
theorem pathwayFluxRatio_def (φ : ℝ) : pathwayFluxRatio φ = (1 + φ) / (1 - φ) := rfl
@[simp, grind =] theorem pathwayFluxRatePos_zero (α β : ℝ) :
    pathwayFluxRatePos α β 0 = α * β / 4 := by rw [pathwayFluxRatePos_def]; ring
@[simp, grind =] theorem pathwayFluxRateNeg_zero (α β : ℝ) :
    pathwayFluxRateNeg α β 0 = α * β / 4 := by rw [pathwayFluxRateNeg_def]; ring
@[simp, grind =] theorem pathwayFluxRatePos_neg (α β φ : ℝ) :
    pathwayFluxRatePos α β (-φ) = pathwayFluxRateNeg α β φ := by
  rw [pathwayFluxRatePos_def, pathwayFluxRateNeg_def]; ring
@[simp, grind =] theorem pathwayFluxRateNeg_neg (α β φ : ℝ) :
    pathwayFluxRateNeg α β (-φ) = pathwayFluxRatePos α β φ := by
  rw [pathwayFluxRateNeg_def, pathwayFluxRatePos_def]; ring
@[simp, grind =] theorem pathwayFluxRatio_zero : pathwayFluxRatio 0 = 1 := by
  rw [pathwayFluxRatio_def]; norm_num
@[simp, grind =] theorem pathwayFluxRatio_neg (φ : ℝ) :
    pathwayFluxRatio (-φ) = (pathwayFluxRatio φ)⁻¹ := by
  rw [pathwayFluxRatio_def, pathwayFluxRatio_def, inv_div]; ring_nf
/-- Positivity of `ODE.pathwayFluxRatePos` for `0 < α`, `0 < β`, and `φ ∈ (-1, 1)`. -/
theorem pathwayFluxRatePos_pos {α β φ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hφ : φ ∈ Ioo (-1) 1) :
    0 < pathwayFluxRatePos α β φ :=
  div_pos (mul_pos (mul_pos hα hβ) (by linarith [hφ.1])) (by norm_num)
/-- Positivity of `ODE.pathwayFluxRateNeg` for `0 < α`, `0 < β`, and `φ ∈ (-1, 1)`. -/
theorem pathwayFluxRateNeg_pos {α β φ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hφ : φ ∈ Ioo (-1) 1) :
    0 < pathwayFluxRateNeg α β φ :=
  div_pos (mul_pos (mul_pos hα hβ) (by linarith [hφ.2])) (by norm_num)
/-- Positivity of `ODE.pathwayFluxRatio` for `φ ∈ (-1, 1)`. -/
theorem pathwayFluxRatio_pos {φ : ℝ} (hφ : φ ∈ Ioo (-1) 1) : 0 < pathwayFluxRatio φ :=
  div_pos (by linarith [hφ.1]) (by linarith [hφ.2])
/-- Ratio of forward and backward flux prefactors equals `ODE.pathwayFluxRatio`. -/
theorem pathwayFluxRatePos_div_pathwayFluxRateNeg {α β φ : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hφ : φ ≠ 1) : pathwayFluxRatePos α β φ / pathwayFluxRateNeg α β φ = pathwayFluxRatio φ := by
  rw [pathwayFluxRatePos_def, pathwayFluxRateNeg_def, pathwayFluxRatio_def]
  have h1 : 1 - φ ≠ 0 := sub_ne_zero.mpr hφ.symm; field_simp
/-- Flux-difference decomposition of `ODE.pathwayEdgeRate`. -/
theorem pathwayEdgeRate_eq_flux_diff (α β φ u x : ℝ) :
    pathwayEdgeRate α β φ u x = pathwayFluxRatePos α β φ * ((1 + u) * (1 - x) / (2 * β - (1 + x))) -
      pathwayFluxRateNeg α β φ * ((1 - u) * (1 + x) / (2 * β - (1 - x))) := by
  rw [pathwayEdgeRate_def, pathwayFluxRatePos_def, pathwayFluxRateNeg_def]; ring
/-- Reduced stationary balance equation in terms of `ODE.pathwayFluxRatio`. -/
theorem pathwayEdgeRate_eq_zero_iff_fluxRatio {α β φ u x : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (hφ : φ ∈ Ioo (-1) 1) (hx : |x| < 2 * β - 1) : pathwayEdgeRate α β φ u x = 0 ↔
      pathwayFluxRatio φ * (2 * β - 1 + x) * (1 + u) * (1 - x) =
        (2 * β - 1 - x) * (1 - u) * (1 + x) := by
  rw [pathwayEdgeRate_eq_zero_iff hα hβ hx, pathwayFluxRatio_def]
  have h1 : 1 - φ ≠ 0 := by linarith [hφ.2]
  refine ⟨fun h ↦ by field_simp; linarith, fun h ↦ ?_⟩
  have hm := congrArg ((1 - φ) * ·) h; field_simp at hm; linarith
/-- Auxiliary positive combination `X⁺ = Φ(1 + u) + (1 - u)`. -/
def stationaryAuxPlus (φ u : ℝ) : ℝ := pathwayFluxRatio φ * (1 + u) + (1 - u)
/-- Explicit formula for `ODE.stationaryAuxPlus`. -/
theorem stationaryAuxPlus_def (φ u : ℝ) :
    stationaryAuxPlus φ u = pathwayFluxRatio φ * (1 + u) + (1 - u) := rfl
/-- Rational simplification `stationaryAuxPlus φ u = 2 * (1 + φ * u) / (1 - φ)` for `φ ≠ 1`. -/
theorem stationaryAuxPlus_eq {φ : ℝ} (hφ : φ ≠ 1) (u : ℝ) :
    stationaryAuxPlus φ u = 2 * (1 + φ * u) / (1 - φ) := by
  rw [stationaryAuxPlus_def, pathwayFluxRatio_def]
  have h1 : 1 - φ ≠ 0 := sub_ne_zero.mpr hφ.symm; field_simp; ring
/-- Strict positivity of `ODE.stationaryAuxPlus` on `φ ∈ (-1, 1)` and `u ∈ [-1, 1]`. -/
theorem stationaryAuxPlus_pos {φ u : ℝ} (hφ : φ ∈ Ioo (-1) 1) (hu : u ∈ Icc (-1) 1) :
    0 < stationaryAuxPlus φ u := by
  rw [stationaryAuxPlus_eq hφ.2.ne]; have h1 : 0 < 1 - φ := by linarith [hφ.2]
  have hpu : |φ * u| ≤ |φ| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg φ) (abs_le.mpr hu)
  have h2 : 0 < 1 + φ * u := by linarith [(abs_lt.mp (hpu.trans_lt (abs_lt.mpr hφ))).1]
  positivity
/-- Auxiliary difference combination `X⁻ = Φ(1 + u) - (1 - u)`. -/
def stationaryAuxMinus (φ u : ℝ) : ℝ := pathwayFluxRatio φ * (1 + u) - (1 - u)
/-- Explicit formula for `ODE.stationaryAuxMinus`. -/
theorem stationaryAuxMinus_def (φ u : ℝ) :
    stationaryAuxMinus φ u = pathwayFluxRatio φ * (1 + u) - (1 - u) := rfl
/-- Rational simplification `stationaryAuxMinus φ u = 2 * (φ + u) / (1 - φ)` for `φ ≠ 1`. -/
theorem stationaryAuxMinus_eq {φ : ℝ} (hφ : φ ≠ 1) (u : ℝ) :
    stationaryAuxMinus φ u = 2 * (φ + u) / (1 - φ) := by
  rw [stationaryAuxMinus_def, pathwayFluxRatio_def]
  have h1 : 1 - φ ≠ 0 := sub_ne_zero.mpr hφ.symm; field_simp; ring
/-- Vanishing criterion `stationaryAuxMinus φ u = 0 ↔ u = -φ` for `φ ∈ (-1, 1)`. -/
theorem stationaryAuxMinus_eq_zero_iff {φ u : ℝ} (hφ : φ ∈ Ioo (-1) 1) :
    stationaryAuxMinus φ u = 0 ↔ u = -φ := by
  rw [stationaryAuxMinus_eq hφ.2.ne, div_eq_zero_iff]
  have h1 : 1 - φ ≠ 0 := by linarith [hφ.2]
  simp only [h1, or_false, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Dimensionless asymmetry parameter `χ = X⁺ / X⁻`. -/
def stationaryChi (φ u : ℝ) : ℝ := stationaryAuxPlus φ u / stationaryAuxMinus φ u
/-- Explicit formula for `ODE.stationaryChi`. -/
theorem stationaryChi_def (φ u : ℝ) :
    stationaryChi φ u = stationaryAuxPlus φ u / stationaryAuxMinus φ u := rfl
/-- Rational formula `stationaryChi φ u = (1 + φ * u) / (φ + u)` for `φ ≠ 1`. -/
theorem stationaryChi_eq {φ : ℝ} (hφ : φ ≠ 1) (u : ℝ) :
    stationaryChi φ u = (1 + φ * u) / (φ + u) := by
  rw [stationaryChi_def, stationaryAuxPlus_eq hφ, stationaryAuxMinus_eq hφ]
  have h1 : 1 - φ ≠ 0 := sub_ne_zero.mpr hφ.symm
  by_cases hu : φ + u = 0 <;> [simp [hu]; field_simp]
/-- Lower bound `1 < |stationaryChi φ u|` for `φ ∈ (-1, 1)`, `u ∈ (-1, 1)`, and `u ≠ -φ`. -/
theorem one_lt_abs_stationaryChi {φ u : ℝ} (hφ : φ ∈ Ioo (-1) 1) (hu : u ∈ Ioo (-1) 1)
    (hne : u ≠ -φ) : 1 < |stationaryChi φ u| := by
  rw [stationaryChi_eq hφ.2.ne, abs_div, one_lt_div (abs_pos.mpr (fun h ↦ hne (by linarith))),
    ← sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
  nlinarith [mul_pos (show 0 < 1 - φ ^ 2 by nlinarith [hφ.1, hφ.2])
    (show 0 < 1 - u ^ 2 by nlinarith [hu.1, hu.2])]
/-- Auxiliary quadratic stationary balance valid for all `u` (including `u = -φ`). -/
theorem pathwayEdgeRate_eq_zero_iff_aux_quadratic {α β φ u x : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (hφ : φ ∈ Ioo (-1) 1) (hx : |x| < 2 * β - 1) : pathwayEdgeRate α β φ u x = 0 ↔
      stationaryAuxMinus φ u * x ^ 2 + (2 * β - 1 - 1) * stationaryAuxPlus φ u * x -
        (2 * β - 1) * stationaryAuxMinus φ u = 0 := by
  rw [pathwayEdgeRate_eq_zero_iff_fluxRatio hα hβ hφ hx, stationaryAuxMinus_def,
    stationaryAuxPlus_def]
  exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
/-- Simplified quadratic stationary balance equation in terms of `ODE.stationaryChi` when
`u ≠ -φ`. -/
theorem pathwayEdgeRate_eq_zero_iff_chi_quadratic {α β φ u x : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (hφ : φ ∈ Ioo (-1) 1) (hx : |x| < 2 * β - 1) (hne : u ≠ -φ) : pathwayEdgeRate α β φ u x = 0 ↔
      x ^ 2 + ((2 * β - 1) - 1) * stationaryChi φ u * x - (2 * β - 1) = 0 := by
  rw [pathwayEdgeRate_eq_zero_iff_aux_quadratic hα hβ hφ hx, stationaryChi_def]
  have hm : stationaryAuxMinus φ u ≠ 0 := mt (stationaryAuxMinus_eq_zero_iff hφ).mp hne
  rw [show stationaryAuxMinus φ u * x ^ 2 + (2 * β - 1 - 1) * stationaryAuxPlus φ u * x -
      (2 * β - 1) * stationaryAuxMinus φ u = stationaryAuxMinus φ u *
      (x ^ 2 + ((2 * β - 1) - 1) * (stationaryAuxPlus φ u / stationaryAuxMinus φ u) * x -
        (2 * β - 1)) by field_simp, mul_eq_zero, or_iff_right hm]
/-! ### 2. Exact Spatial Mapping `g(x; φ, B)` and Long-Time Cascade Convergence -/
/-- Exact stationary spatial iteration map `g(x; φ, B)` in rationalized form (regular across the
removable singularity at `x = -φ`). -/
def stationaryMap (φ B x : ℝ) : ℝ :=
  2 * B * (φ + x) /
    ((B - 1) * (1 + φ * x) + Real.sqrt ((B - 1) ^ 2 * (1 + φ * x) ^ 2 + 4 * B * (φ + x) ^ 2))
/-- Explicit formula for `ODE.stationaryMap`. -/
theorem stationaryMap_def (φ B x : ℝ) :
    stationaryMap φ B x =
      2 * B * (φ + x) /
        ((B - 1) * (1 + φ * x) +
          Real.sqrt ((B - 1) ^ 2 * (1 + φ * x) ^ 2 + 4 * B * (φ + x) ^ 2)) := rfl
private lemma one_add_mul_pos {φ x : ℝ} (hφ : φ ∈ Ioo (-1) 1) (hx : x ∈ Icc (-1) 1) :
    0 < 1 + φ * x := by
  have hpu : |φ * x| ≤ |φ| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg φ) (abs_le.mpr hx)
  linarith [(abs_lt.mp (hpu.trans_lt (abs_lt.mpr hφ))).1]
private lemma stationaryMap_radicand_pos {φ B x : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1)
    (hx : x ∈ Icc (-1) 1) : 0 < (B - 1) ^ 2 * (1 + φ * x) ^ 2 + 4 * B * (φ + x) ^ 2 := by
  have hB1 : 0 < B - 1 := sub_pos.mpr hB; have hB0 : 0 < B := zero_lt_one.trans hB
  have ha : 0 < 1 + φ * x := one_add_mul_pos hφ hx; positivity
private lemma stationaryMap_denom_pos {φ B x : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1)
    (hx : x ∈ Icc (-1) 1) :
    0 < (B - 1) * (1 + φ * x) +
      Real.sqrt ((B - 1) ^ 2 * (1 + φ * x) ^ 2 + 4 * B * (φ + x) ^ 2) := by
  have hB1 : 0 < B - 1 := sub_pos.mpr hB; have ha : 0 < 1 + φ * x := one_add_mul_pos hφ hx
  have hr := Real.sqrt_pos.mpr (stationaryMap_radicand_pos hB hφ hx)
  linarith [mul_pos hB1 ha]
/-- Exact quadratic-formula representation of `ODE.stationaryMap` in `(φ, B, x)` coordinates. -/
theorem stationaryMap_eq_quadraticSol2 {φ B x : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1)
    (hx : x ∈ Icc (-1) 1) : stationaryMap φ B x =
      (-(B - 1) * (1 + φ * x) +
        Real.sqrt ((B - 1) ^ 2 * (1 + φ * x) ^ 2 + 4 * B * (φ + x) ^ 2)) / (2 * (φ + x)) := by
  rw [stationaryMap_def]
  by_cases hsum : φ + x = 0
  · simp [hsum]
  · rw [div_eq_div_iff (stationaryMap_denom_pos hB hφ hx).ne' (mul_ne_zero two_ne_zero hsum)]
    have hsq := Real.sq_sqrt (stationaryMap_radicand_pos hB hφ hx).le; linear_combination -hsq
/-- Exact `χ`-form representation of `ODE.stationaryMap` away from `x = -φ`. -/
theorem stationaryMap_eq_quadraticSol {φ B x : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1)
    (hx : x ∈ Icc (-1) 1) (hne : x ≠ -φ) : stationaryMap φ B x =
      stationaryChi φ x / 2 *
        (-(B - 1) + Real.sqrt ((B - 1) ^ 2 + 4 * B / (stationaryChi φ x) ^ 2)) := by
  rw [stationaryMap_eq_quadraticSol2 hB hφ hx, stationaryChi_eq hφ.2.ne]
  have ha : 0 < 1 + φ * x := one_add_mul_pos hφ hx
  have hsum : φ + x ≠ 0 := fun h ↦ hne (by linarith)
  rw [show (B - 1) ^ 2 + 4 * B / ((1 + φ * x) / (φ + x)) ^ 2 =
      ((B - 1) ^ 2 * (1 + φ * x) ^ 2 + 4 * B * (φ + x) ^ 2) / (1 + φ * x) ^ 2 by field_simp,
    Real.sqrt_div (stationaryMap_radicand_pos hB hφ hx).le, Real.sqrt_sq ha.le]; field_simp
private lemma stationaryMap_eq_unbiased_moebius_of_pos {φ B x : ℝ} (ha : 0 < 1 + φ * x) :
    stationaryMap φ B x = stationaryMap 0 B ((φ + x) / (1 + φ * x)) := by
  rw [stationaryMap_def, stationaryMap_def]; set w := (φ + x) / (1 + φ * x)
  rw [show 0 + w = w by exact zero_add w, show 1 + 0 * w = (1 : ℝ) by ring]
  have hrad : (B - 1) ^ 2 * (1 + φ * x) ^ 2 + 4 * B * (φ + x) ^ 2 =
      (1 + φ * x) ^ 2 * ((B - 1) ^ 2 * 1 ^ 2 + 4 * B * w ^ 2) := by dsimp [w]; field_simp
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]
  by_cases hdz : (B - 1) * 1 + Real.sqrt ((B - 1) ^ 2 * 1 ^ 2 + 4 * B * w ^ 2) = 0
  · have hdz2 : (B - 1) * (1 + φ * x) +
        (1 + φ * x) * Real.sqrt ((B - 1) ^ 2 * 1 ^ 2 + 4 * B * w ^ 2) = 0 := by
      rw [show (B - 1) * (1 + φ * x) + (1 + φ * x) * Real.sqrt _ =
        (1 + φ * x) * ((B - 1) * 1 + Real.sqrt _) by ring, hdz, mul_zero]
    rw [hdz, hdz2, div_zero, div_zero]
  · dsimp [w]; field_simp
/-- Möbius conjugacy reducing `ODE.stationaryMap φ B x` to `ODE.stationaryMap 0 B`. -/
theorem stationaryMap_eq_unbiased_moebius {φ x : ℝ} (B : ℝ) (hφ : φ ∈ Ioo (-1) 1)
    (hx : x ∈ Icc (-1) 1) : stationaryMap φ B x = stationaryMap 0 B ((φ + x) / (1 + φ * x)) :=
  stationaryMap_eq_unbiased_moebius_of_pos (one_add_mul_pos hφ hx)
/-- Reflection symmetry `stationaryMap (-φ) B (-x) = -stationaryMap φ B x`. -/
@[simp, grind =] theorem stationaryMap_neg (φ B x : ℝ) :
    stationaryMap (-φ) B (-x) = -stationaryMap φ B x := by
  rw [stationaryMap_def, stationaryMap_def, show 1 + -φ * -x = 1 + φ * x by ring,
    show (-φ + -x) ^ 2 = (φ + x) ^ 2 by ring]; ring
/-- Zero crossing `stationaryMap φ B (-φ) = 0`. -/
@[simp, grind =] theorem stationaryMap_neg_self (φ B : ℝ) : stationaryMap φ B (-φ) = 0 := by
  rw [stationaryMap_def]; simp
/-- Fixed point at the active saturation boundary `x = 1`. -/
theorem stationaryMap_one {B φ : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1) :
    stationaryMap φ B 1 = 1 := by
  rw [stationaryMap_def]; have h1φ : 0 < 1 + φ := by linarith [hφ.1]
  have hB1 : 0 < B + 1 := by linarith
  have hB0 : 0 < B := zero_lt_one.trans hB
  rw [show (B - 1) ^ 2 * (1 + φ * 1) ^ 2 + 4 * B * (φ + 1) ^ 2 = ((B + 1) * (1 + φ)) ^ 2 by ring,
    Real.sqrt_sq (mul_nonneg hB1.le h1φ.le),
    show (B - 1) * (1 + φ * 1) + (B + 1) * (1 + φ) = 2 * B * (1 + φ) by ring]; field_simp; ring
/-- Fixed point at the inactive saturation boundary `x = -1`. -/
theorem stationaryMap_neg_one {B φ : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1) :
    stationaryMap φ B (-1) = -1 := by
  have h1 := stationaryMap_one hB
    (show -φ ∈ Ioo (-1) 1 from ⟨by linarith [hφ.2], by linarith [hφ.1]⟩)
  have h2 := stationaryMap_neg (-φ) B 1; rw [neg_neg, h1] at h2; exact h2
/-- Exact fixed-point property at the separatrix `-φ * B` for all `1 < B` and `φ : ℝ`. -/
theorem stationaryMap_separatrix {B : ℝ} (hB : 1 < B) (φ : ℝ) :
    stationaryMap φ B (-φ * B) = -φ * B := by
  rw [stationaryMap_def]
  have hB1 : 0 < B - 1 := sub_pos.mpr hB; have hpos : 0 ≤ (B - 1) * (1 + B * φ ^ 2) := by positivity
  rw [show (B - 1) ^ 2 * (1 + φ * (-φ * B)) ^ 2 + 4 * B * (φ + -φ * B) ^ 2 =
      ((B - 1) * (1 + B * φ ^ 2)) ^ 2 by ring, Real.sqrt_sq hpos,
    show (B - 1) * (1 + φ * (-φ * B)) + (B - 1) * (1 + B * φ ^ 2) = 2 * (B - 1) by ring]
  field_simp [hB1.ne']; ring
/-- Bridge from `ODE.stationaryMap_separatrix` to `ODE.pathwaySeparatrix`. -/
theorem stationaryMap_pathwaySeparatrix {β : ℝ} (hβ : 1 < β) (φ : ℝ) :
    stationaryMap φ (2 * β - 1) (pathwaySeparatrix β φ) = pathwaySeparatrix β φ := by
  rw [pathwaySeparatrix_def]; exact stationaryMap_separatrix (by linarith) φ
/-- `C^∞` smoothness of `x ↦ ODE.stationaryMap φ B x` on `[-1, 1]` for `1 < B` and
`φ ∈ (-1, 1)`. -/
theorem contDiffOn_stationaryMap {B φ : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1) :
    ContDiffOn ℝ ∞ (stationaryMap φ B) (Icc (-1) 1) := by
  have hsqrt : ContDiffOn ℝ ∞ (fun x : ℝ ↦ Real.sqrt ((B - 1) ^ 2 * (1 + φ * x) ^ 2 +
      4 * B * (φ + x) ^ 2)) (Icc (-1) 1) :=
    ContDiffOn.sqrt (by fun_prop) fun x hx ↦ (stationaryMap_radicand_pos hB hφ hx).ne'
  have hden : ContDiffOn ℝ ∞ (fun x : ℝ ↦ (B - 1) * (1 + φ * x) +
      Real.sqrt ((B - 1) ^ 2 * (1 + φ * x) ^ 2 + 4 * B * (φ + x) ^ 2)) (Icc (-1) 1) :=
    (by fun_prop : ContDiffOn ℝ ∞ (fun x : ℝ ↦ (B - 1) * (1 + φ * x)) (Icc (-1) 1)).add hsqrt
  have hnum : ContDiffOn ℝ ∞ (fun x : ℝ ↦ 2 * B * (φ + x)) (Icc (-1) 1) := by fun_prop
  exact (hnum.div hden fun x hx ↦ (stationaryMap_denom_pos hB hφ hx).ne').congr
    fun x _ ↦ (stationaryMap_def φ B x).symm

/-- `ODE.stationaryMap φ B` maps `(-1, 1)` into `(-1, 1)` for `1 < B` and `φ ∈ (-1, 1)`. -/
theorem stationaryMap_mem_Ioo {B φ x : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1) (hx : x ∈ Ioo (-1) 1) :
    stationaryMap φ B x ∈ Ioo (-1) 1 := by
  by_cases hsum : φ + x = 0
  · rw [show x = -φ by linarith, stationaryMap_neg_self]; norm_num
  · have hden := stationaryMap_denom_pos hB hφ (Ioo_subset_Icc_self hx)
    have hB0 : 0 < B := zero_lt_one.trans hB; have hB1 : 0 < B - 1 := sub_pos.mpr hB
    have ha : 0 < 1 + φ * x := one_add_mul_pos hφ (Ioo_subset_Icc_self hx)
    have hab : |φ + x| < 1 + φ * x := (sq_lt_sq₀ (abs_nonneg _) ha.le).mp <| by
      rw [sq_abs]; nlinarith [mul_pos (show 0 < 1 - φ ^ 2 by nlinarith [hφ.1, hφ.2])
        (show 0 < 1 - x ^ 2 by nlinarith [hx.1, hx.2])]
    have hrad_gt : (2 * B * |φ + x| - (B - 1) * (1 + φ * x)) ^ 2 <
        (B - 1) ^ 2 * (1 + φ * x) ^ 2 + 4 * B * (φ + x) ^ 2 := by
      have hdiff : ((B - 1) ^ 2 * (1 + φ * x) ^ 2 + 4 * B * (φ + x) ^ 2) -
          (2 * B * |φ + x| - (B - 1) * (1 + φ * x)) ^ 2 =
          4 * B * (B - 1) * |φ + x| * (1 + φ * x - |φ + x|) := by rw [← sq_abs (φ + x)]; ring
      have hba : 0 < 1 + φ * x - |φ + x| := sub_pos.mpr hab
      have hbp : 0 < |φ + x| := abs_pos.mpr hsum
      linarith [show 0 < 4 * B * (B - 1) * |φ + x| * (1 + φ * x - |φ + x|) by positivity]
    have hlt_abs : |2 * B * (φ + x)| < (B - 1) * (1 + φ * x) +
        Real.sqrt ((B - 1) ^ 2 * (1 + φ * x) ^ 2 + 4 * B * (φ + x) ^ 2) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * B)]
      linarith [Real.lt_sqrt_of_sq_lt hrad_gt]
    rw [stationaryMap_def, mem_Ioo, ← abs_lt, abs_div, abs_of_pos hden]
    exact (div_lt_one hden).mpr hlt_abs

/-- `ODE.stationaryMap φ B` maps `[-1, 1]` into `[-1, 1]` for `1 < B` and `φ ∈ (-1, 1)`. -/
theorem stationaryMap_mem_Icc {B φ x : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1) (hx : x ∈ Icc (-1) 1) :
    stationaryMap φ B x ∈ Icc (-1) 1 := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx1
  · rw [stationaryMap_neg_one hB hφ]; norm_num
  rcases eq_or_lt_of_le hx.2 with rfl | hx2
  · rw [stationaryMap_one hB hφ]; norm_num
  exact Ioo_subset_Icc_self (stationaryMap_mem_Ioo hB hφ ⟨hx1, hx2⟩)

/-- `ODE.stationaryMap φ (2 * β - 1) u` is a zero of `z ↦ ODE.pathwayEdgeRate α β φ u z`. -/
theorem pathwayEdgeRate_stationaryMap {α β φ u : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (hφ : φ ∈ Ioo (-1) 1) (hu : u ∈ Icc (-1) 1) :
    pathwayEdgeRate α β φ u (stationaryMap φ (2 * β - 1) u) = 0 := by
  have hB : 1 < 2 * β - 1 := by linarith
  rw [pathwayEdgeRate_eq_zero_iff_aux_quadratic hα hβ hφ
    (abs_lt_two_mul_sub_one_of_mem_Icc hβ (stationaryMap_mem_Icc hB hφ hu)),
    stationaryAuxMinus_eq hφ.2.ne, stationaryAuxPlus_eq hφ.2.ne]
  set B := 2 * β - 1; set y := stationaryMap φ B u
  have hpoly : (φ + u) * y ^ 2 + (B - 1) * (1 + φ * u) * y - B * (φ + u) = 0 := by
    by_cases hsum : φ + u = 0
    · have hy0 : y = 0 := by dsimp [y]; rw [show u = -φ by linarith, stationaryMap_neg_self]
      rw [hsum, hy0]; ring
    · have h2sum : 2 * (φ + u) ≠ 0 := mul_ne_zero two_ne_zero hsum
      have hlin : 2 * (φ + u) * y + (B - 1) * (1 + φ * u) =
          Real.sqrt ((B - 1) ^ 2 * (1 + φ * u) ^ 2 + 4 * B * (φ + u) ^ 2) := by
        dsimp [y]; rw [stationaryMap_eq_quadraticSol2 hB hφ hu]; field_simp; ring
      have hsq : (2 * (φ + u) * y + (B - 1) * (1 + φ * u)) ^ 2 =
          (B - 1) ^ 2 * (1 + φ * u) ^ 2 + 4 * B * (φ + u) ^ 2 := by
        rw [hlin, Real.sq_sqrt (stationaryMap_radicand_pos hB hφ hu).le]
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hsum)
      rw [mul_zero]; linear_combination hsq
  have h1φ : 1 - φ ≠ 0 := by linarith [hφ.2]
  rw [show 2 * (φ + u) / (1 - φ) * y ^ 2 + (B - 1) * (2 * (1 + φ * u) / (1 - φ)) * y -
      B * (2 * (φ + u) / (1 - φ)) =
      2 / (1 - φ) * ((φ + u) * y ^ 2 + (B - 1) * (1 + φ * u) * y - B * (φ + u)) by field_simp,
    hpoly, mul_zero]

/-- Uniqueness of the stationary state in `[-1, 1]`: `pathwayEdgeRate α β φ u x = 0` holds for
`x ∈ [-1, 1]` if and only if `x = stationaryMap φ (2 * β - 1) u`. -/
theorem pathwayEdgeRate_eq_zero_iff_eq_stationaryMap {α β φ u x : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (hφ : φ ∈ Ioo (-1) 1) (hu : u ∈ Icc (-1) 1) (hx : x ∈ Icc (-1) 1) :
    pathwayEdgeRate α β φ u x = 0 ↔ x = stationaryMap φ (2 * β - 1) u := by
  refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ pathwayEdgeRate_stationaryMap hα hβ hφ hu⟩
  have hanti := strictAntiOn_pathwayEdgeRate_state hα hβ hφ hu
  have hy_mem := stationaryMap_mem_Icc (by linarith : 1 < 2 * β - 1) hφ hu
  have hy0 := pathwayEdgeRate_stationaryMap hα hβ hφ hu
  rcases lt_trichotomy x (stationaryMap φ (2 * β - 1) u) with hlt | heq | hgt
  · exact False.elim ((hanti hx hy_mem hlt).ne (by dsimp only; linarith))
  · exact heq
  · exact False.elim ((hanti hy_mem hx hgt).ne (by dsimp only; linarith))

/-- Unique root in `(-1, 1)` of `x^2 + (B - 1) * χ * x - B = 0` for `1 < B`, `φ, u ∈ (-1, 1)`,
and `u ≠ -φ`. -/
theorem existsUnique_abs_lt_one_chi_quadratic {B φ u : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1)
    (hu : u ∈ Ioo (-1) 1) (hne : u ≠ -φ) :
    ∃! x : ℝ, |x| < 1 ∧ x ^ 2 + (B - 1) * stationaryChi φ u * x - B = 0 := by
  let β : ℝ := (B + 1) / 2; have hβ : 1 < β := by dsimp [β]; linarith
  have hB_eq : 2 * β - 1 = B := by dsimp [β]; ring
  refine ⟨stationaryMap φ B u, ⟨abs_lt.mpr (stationaryMap_mem_Ioo hB hφ hu), ?_⟩, ?_⟩
  · have hz := pathwayEdgeRate_stationaryMap zero_lt_one hβ hφ (Ioo_subset_Icc_self hu)
    rw [hB_eq] at hz
    have hy_abs : |stationaryMap φ B u| < 2 * β - 1 :=
      (abs_lt.mpr (stationaryMap_mem_Ioo hB hφ hu)).trans (by linarith)
    simpa [hB_eq] using
      (pathwayEdgeRate_eq_zero_iff_chi_quadratic zero_lt_one hβ hφ hy_abs hne).mp hz
  · intro x ⟨hx_abs, hx_eq⟩
    have hx_Icc : x ∈ Icc (-1) 1 := Ioo_subset_Icc_self (abs_lt.mp hx_abs)
    have hz := (pathwayEdgeRate_eq_zero_iff_chi_quadratic zero_lt_one hβ hφ
      (by rw [hB_eq]; exact hx_abs.trans hB) hne).mpr (by simpa [hB_eq] using hx_eq)
    simpa [hB_eq] using (pathwayEdgeRate_eq_zero_iff_eq_stationaryMap zero_lt_one hβ hφ
      (Ioo_subset_Icc_self hu) hx_Icc).mp hz

/-- Strict monotonicity of `ODE.stationaryMap φ B` on `[-1, 1]` for `1 < B` and `φ ∈ (-1, 1)`. -/
theorem strictMonoOn_stationaryMap {B φ : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1) :
    StrictMonoOn (stationaryMap φ B) (Icc (-1) 1) := by
  intro u₁ hu₁ u₂ hu₂ hu_lt
  let β : ℝ := (B + 1) / 2; have hβ : 1 < β := by dsimp [β]; linarith
  have hB_eq : 2 * β - 1 = B := by dsimp [β]; ring
  have hy₁ := stationaryMap_mem_Icc hB hφ hu₁; have hy₂ := stationaryMap_mem_Icc hB hφ hu₂
  have hz₁ : pathwayEdgeRate 1 β φ u₁ (stationaryMap φ B u₁) = 0 := by
    simpa [hB_eq] using pathwayEdgeRate_stationaryMap zero_lt_one hβ hφ hu₁
  have hz₂ : pathwayEdgeRate 1 β φ u₂ (stationaryMap φ B u₂) = 0 := by
    simpa [hB_eq] using pathwayEdgeRate_stationaryMap zero_lt_one hβ hφ hu₂
  have hup := strictMono_pathwayEdgeRate_upstream zero_lt_one hβ hφ hy₂ hu_lt
  have hlt : pathwayEdgeRate 1 β φ u₁ (stationaryMap φ B u₂) <
      pathwayEdgeRate 1 β φ u₁ (stationaryMap φ B u₁) := by linarith
  by_contra hle
  exact hlt.not_ge (antitoneOn_pathwayEdgeRate_state zero_le_one hβ (Ioo_subset_Icc_self hφ) hu₁
    hy₂ hy₁ (not_lt.mp hle))

/-- On `(-1, 1)`, `stationaryMap φ B x < x` holds if and only if `x < -φ * B`. -/
theorem stationaryMap_lt_self_iff {B φ x : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1)
    (hx : x ∈ Ioo (-1) 1) : stationaryMap φ B x < x ↔ x < -φ * B := by
  let β : ℝ := (B + 1) / 2; have hβ : 1 < β := by dsimp [β]; linarith
  have hB_eq : 2 * β - 1 = B := by dsimp [β]; ring
  have hx_Icc := Ioo_subset_Icc_self hx; have hy_Icc := stationaryMap_mem_Icc hB hφ hx_Icc
  have hy0 : pathwayEdgeRate 1 β φ x (stationaryMap φ B x) = 0 := by
    simpa [hB_eq] using pathwayEdgeRate_stationaryMap zero_lt_one hβ hφ hx_Icc
  have hsep : pathwaySeparatrix β φ = -φ * B := by rw [pathwaySeparatrix_def, hB_eq]
  rw [← hsep, ← uniformPathwayRate_neg_iff_of_mem_Ioo zero_lt_one hβ hx,
    ← pathwayEdgeRate_self_eq_uniformPathwayRate_of_mem_Icc hβ hx_Icc 1 φ, ← hy0]
  refine ⟨fun hlt ↦ strictAntiOn_pathwayEdgeRate_state zero_lt_one hβ hφ hx_Icc hy_Icc hx_Icc hlt,
    fun hlt ↦ ?_⟩
  by_contra hle
  exact hlt.not_ge (antitoneOn_pathwayEdgeRate_state zero_le_one hβ (Ioo_subset_Icc_self hφ) hx_Icc
    hx_Icc hy_Icc (not_lt.mp hle))

/-- On `(-1, 1)`, `x < stationaryMap φ B x` holds if and only if `-φ * B < x`. -/
theorem self_lt_stationaryMap_iff {B φ x : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1)
    (hx : x ∈ Ioo (-1) 1) : x < stationaryMap φ B x ↔ -φ * B < x := by
  have h := stationaryMap_lt_self_iff hB
    (show -φ ∈ Ioo (-1) 1 from ⟨by linarith [hφ.2], by linarith [hφ.1]⟩)
    (show -x ∈ Ioo (-1) 1 from ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  rw [stationaryMap_neg] at h
  exact ⟨fun hlt ↦ by linarith [h.mp (by linarith)], fun hlt ↦ by linarith [h.mpr (by linarith)]⟩

/-- Complete classification of fixed points of `ODE.stationaryMap φ B` in `[-1, 1]`. -/
theorem stationaryMap_eq_self_iff {B φ x : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1)
    (hx : x ∈ Icc (-1) 1) : stationaryMap φ B x = x ↔ x = 1 ∨ x = -1 ∨ x = -φ * B := by
  let β : ℝ := (B + 1) / 2; have hβ : 1 < β := by dsimp [β]; linarith
  have hB_eq : 2 * β - 1 = B := by dsimp [β]; ring
  rw [show (stationaryMap φ B x = x) ↔ (x = stationaryMap φ B x) from eq_comm, ← hB_eq,
    ← pathwayEdgeRate_eq_zero_iff_eq_stationaryMap zero_lt_one hβ hφ hx hx,
    pathwayEdgeRate_self_eq_uniformPathwayRate_of_mem_Icc hβ hx,
    uniformPathwayRate_eq_zero_iff zero_lt_one hβ (abs_lt_two_mul_sub_one_of_mem_Icc hβ hx),
    pathwaySeparatrix_def, hB_eq]

/-- Iterated stationary spatial profile `x_i = g^[i](x₀; φ, B)` along a uniform pathway. -/
def stationaryProfile (φ B x₀ : ℝ) (i : ℕ) : ℝ := (stationaryMap φ B)^[i] x₀
/-- Explicit formula for `ODE.stationaryProfile`. -/
theorem stationaryProfile_def (φ B x₀ : ℝ) (i : ℕ) :
    stationaryProfile φ B x₀ i = (stationaryMap φ B)^[i] x₀ := rfl
@[simp, grind =] theorem stationaryProfile_zero (φ B x₀ : ℝ) :
    stationaryProfile φ B x₀ 0 = x₀ := rfl
@[simp, grind =] theorem stationaryProfile_succ_apply (φ B x₀ : ℝ) (i : ℕ) :
    stationaryProfile φ B x₀ (i + 1) = stationaryMap φ B (stationaryProfile φ B x₀ i) :=
  Function.iterate_succ_apply' (stationaryMap φ B) i x₀
/-- Invariance of `(-1, 1)` under `ODE.stationaryProfile`. -/
theorem stationaryProfile_mem_Ioo {B φ x₀ : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1)
    (hx₀ : x₀ ∈ Ioo (-1) 1) (i : ℕ) : stationaryProfile φ B x₀ i ∈ Ioo (-1) 1 := by
  induction i with
  | zero => exact hx₀
  | succ i ih => rw [stationaryProfile_succ_apply]; exact stationaryMap_mem_Ioo hB hφ ih
/-- Invariance of `[-1, 1]` under `ODE.stationaryProfile`. -/
theorem stationaryProfile_mem_Icc {B φ x₀ : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1)
    (hx₀ : x₀ ∈ Icc (-1) 1) (i : ℕ) : stationaryProfile φ B x₀ i ∈ Icc (-1) 1 := by
  induction i with
  | zero => exact hx₀
  | succ i ih => rw [stationaryProfile_succ_apply]; exact stationaryMap_mem_Icc hB hφ ih
private lemma stationaryProfile_lt_separatrix {B φ x₀ : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1)
    (hx₀ : x₀ ∈ Ioo (-1) 1) (hlt : x₀ < -φ * B) (i : ℕ) :
    stationaryProfile φ B x₀ i < -φ * B := by
  induction i with
  | zero => exact hlt
  | succ i ih =>
    rw [stationaryProfile_succ_apply]
    exact ((stationaryMap_lt_self_iff hB hφ (stationaryProfile_mem_Ioo hB hφ hx₀ i)).mpr ih).trans
      ih
/-- Strict spatial decrease of `ODE.stationaryProfile` when `x₀ < -φ * B`. -/
theorem strictAnti_stationaryProfile_of_lt_separatrix {B φ x₀ : ℝ} (hB : 1 < B)
    (hφ : φ ∈ Ioo (-1) 1) (hx₀ : x₀ ∈ Ioo (-1) 1) (hlt : x₀ < -φ * B) :
    StrictAnti (stationaryProfile φ B x₀) :=
  strictAnti_nat_of_succ_lt fun i ↦ by
    rw [stationaryProfile_succ_apply]
    exact (stationaryMap_lt_self_iff hB hφ (stationaryProfile_mem_Ioo hB hφ hx₀ i)).mpr
      (stationaryProfile_lt_separatrix hB hφ hx₀ hlt i)
/-- Spatial convergence `stationaryProfile φ B x₀ i → -1` as `i → ∞` when `x₀ < -φ * B`. -/
theorem tendsto_stationaryProfile_neg_one {B φ x₀ : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1)
    (hx₀ : x₀ ∈ Ioo (-1) 1) (hlt : x₀ < -φ * B) :
    Tendsto (stationaryProfile φ B x₀) atTop (𝓝 (-1)) := by
  have hanti := strictAnti_stationaryProfile_of_lt_separatrix hB hφ hx₀ hlt
  have htend := tendsto_atTop_ciInf hanti.antitone
    ⟨-1, by rintro _ ⟨i, rfl⟩; exact (stationaryProfile_mem_Ioo hB hφ hx₀ i).1.le⟩
  set L := ⨅ i, stationaryProfile φ B x₀ i
  have hL_ge : -1 ≤ L := ge_of_tendsto htend
    (.of_forall fun i ↦ (stationaryProfile_mem_Ioo hB hφ hx₀ i).1.le)
  have hL_le : L ≤ x₀ := le_of_tendsto htend (.of_forall fun i ↦ hanti.antitone (Nat.zero_le i))
  have hL_mem : L ∈ Icc (-1) 1 := ⟨hL_ge, hL_le.trans hx₀.2.le⟩
  have hshift : Tendsto (fun i ↦ stationaryMap φ B (stationaryProfile φ B x₀ i)) atTop
      (𝓝 (stationaryMap φ B L)) :=
    ((contDiffOn_stationaryMap hB hφ).continuousOn L hL_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
        (.of_forall fun i ↦ Ioo_subset_Icc_self (stationaryProfile_mem_Ioo hB hφ hx₀ i)))
  have heq : stationaryMap φ B L = L := tendsto_nhds_unique
    (hshift.congr fun i ↦ (stationaryProfile_succ_apply φ B x₀ i).symm)
    ((tendsto_add_atTop_iff_nat 1).mpr htend)
  rcases (stationaryMap_eq_self_iff hB hφ hL_mem).mp heq with h1 | hneg1 | hsep
  · linarith [hx₀.2]
  · exact hneg1 ▸ htend
  · linarith [hsep, hlt]
private lemma stationaryProfile_neg_eq (φ B x₀ : ℝ) (i : ℕ) :
    stationaryProfile (-φ) B (-x₀) i = -stationaryProfile φ B x₀ i := by
  induction i with | zero => simp | succ i ih => simp [ih]
/-- Strict spatial increase of `ODE.stationaryProfile` when `-φ * B < x₀`. -/
theorem strictMono_stationaryProfile_of_separatrix_lt {B φ x₀ : ℝ} (hB : 1 < B)
    (hφ : φ ∈ Ioo (-1) 1) (hx₀ : x₀ ∈ Ioo (-1) 1) (hlt : -φ * B < x₀) :
    StrictMono (stationaryProfile φ B x₀) := by
  have hanti := strictAnti_stationaryProfile_of_lt_separatrix (φ := -φ) (x₀ := -x₀) hB
    ⟨by linarith [hφ.2], by linarith [hφ.1]⟩ ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
    (by linarith)
  intro i j hij; have := hanti hij; rw [stationaryProfile_neg_eq, stationaryProfile_neg_eq] at this
  linarith
/-- Spatial convergence `stationaryProfile φ B x₀ i → 1` as `i → ∞` when `-φ * B < x₀`. -/
theorem tendsto_stationaryProfile_one {B φ x₀ : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1)
    (hx₀ : x₀ ∈ Ioo (-1) 1) (hlt : -φ * B < x₀) :
    Tendsto (stationaryProfile φ B x₀) atTop (𝓝 1) := by
  have ht := (tendsto_stationaryProfile_neg_one (φ := -φ) (x₀ := -x₀) hB
    ⟨by linarith [hφ.2], by linarith [hφ.1]⟩ ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
    (by linarith)).neg
  simp only [neg_neg] at ht; exact ht.congr fun i ↦ by rw [stationaryProfile_neg_eq, neg_neg]
/-- Constant stationary profile at the separatrix `x₀ = -φ * B`. -/
theorem stationaryProfile_separatrix {B : ℝ} (hB : 1 < B) (φ : ℝ) (i : ℕ) :
    stationaryProfile φ B (-φ * B) i = -φ * B := by
  induction i with | zero => simp | succ i ih => rw [stationaryProfile_succ_apply, ih,
    stationaryMap_separatrix hB]
private lemma continuous_pathwayEdgeRate_upstream {α β φ z : ℝ} (hβ : 1 < β)
    (hz : z ∈ Icc (-1) 1) : Continuous (fun u ↦ pathwayEdgeRate α β φ u z) := by
  have h1 := (pathway_denom_add_pos hβ hz).ne'; have h2 := (pathway_denom_sub_pos hβ hz).ne'
  rw [show (fun u ↦ pathwayEdgeRate α β φ u z) =
      fun u ↦ (1 + φ) / 4 * (1 + u) * (α * β * (1 - z) / (2 * β - (1 + z))) -
        (1 - φ) / 4 * (1 - u) * (α * β * (1 + z) / (2 * β - (1 - z))) from
    funext fun u ↦ pathwayEdgeRate_def α β φ u z]
  fun_prop
private lemma eventually_le_stationaryMap_add {α β φ uStar : ℝ} {u y : ℝ → ℝ}
    (hα : 0 < α) (hβ : 1 < β) (hφ : φ ∈ Ioo (-1) 1) (huStar : uStar ∈ Icc (-1) 1)
    (hu_mem : ∀ t ≥ 0, u t ∈ Icc (-1) 1) (hy_mem : ∀ t ≥ 0, y t ∈ Icc (-1) 1)
    (hu_lim : Tendsto u atTop (𝓝 uStar))
    (hy_deriv : ∀ t ≥ 0, HasDerivAt y (pathwayEdgeRate α β φ (u t) (y t)) t)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in atTop, y t ≤ stationaryMap φ (2 * β - 1) uStar + ε := by
  have hB : 1 < 2 * β - 1 := by linarith
  set gStar := stationaryMap φ (2 * β - 1) uStar
  have hgStar_mem : gStar ∈ Icc (-1) 1 := stationaryMap_mem_Icc hB hφ huStar
  by_cases htop : 1 ≤ gStar + ε
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht; exact (hy_mem t ht).2.trans htop
  · have hz_mem : gStar + ε ∈ Icc (-1) 1 := ⟨by linarith [hgStar_mem.1], (not_le.mp htop).le⟩
    have hf_neg : pathwayEdgeRate α β φ uStar (gStar + ε) < 0 := by
      have h0 := pathwayEdgeRate_stationaryMap hα hβ hφ huStar
      linarith [strictAntiOn_pathwayEdgeRate_state hα hβ hφ huStar hgStar_mem hz_mem
        (by linarith : gStar < gStar + ε), h0]
    let δ := -pathwayEdgeRate α β φ uStar (gStar + ε) / 2
    have hδ : 0 < δ := half_pos (neg_pos.mpr hf_neg)
    have hlt : pathwayEdgeRate α β φ uStar (gStar + ε) < -δ := by
      change pathwayEdgeRate α β φ uStar (gStar + ε) <
        -(-pathwayEdgeRate α β φ uStar (gStar + ε) / 2); linarith
    have hev : ∀ᶠ t in atTop, pathwayEdgeRate α β φ (u t) (gStar + ε) ≤ -δ :=
      ((continuous_pathwayEdgeRate_upstream (α := α) (φ := φ) hβ
        hz_mem).continuousAt.tendsto.comp hu_lim).eventually (ge_mem_nhds hlt)
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hev.and (Ici_mem_atTop (0 : ℝ)))
    set T := max T₀ 0; have hT0 : 0 ≤ T := le_max_right _ _
    have hT_rate : ∀ t ≥ T, pathwayEdgeRate α β φ (u t) (gStar + ε) ≤ -δ := fun t ht ↦
      (hT₀ t (le_trans (le_max_left _ _) ht)).1
    set t₁ := T + 3 / δ
    have hTt₁ : T < t₁ := by change T < T + 3 / δ; linarith [div_pos (by norm_num : (0 : ℝ) < 3) hδ]
    have h_exist : ∃ s ∈ Icc T t₁, y s ≤ gStar + ε := by
      by_contra hnone; push Not at hnone
      obtain ⟨c, hcI, hcmvt⟩ := exists_hasDerivAt_eq_slope y
        (fun s ↦ pathwayEdgeRate α β φ (u s) (y s)) hTt₁
        (fun s hs ↦ (hy_deriv s (hT0.trans hs.1)).continuousAt.continuousWithinAt)
        (fun s hs ↦ hy_deriv s (hT0.trans hs.1.le))
      have hrate_c : pathwayEdgeRate α β φ (u c) (y c) ≤ -δ :=
        (antitoneOn_pathwayEdgeRate_state hα.le hβ (Ioo_subset_Icc_self hφ)
          (hu_mem c (hT0.trans hcI.1.le)) hz_mem (hy_mem c (hT0.trans hcI.1.le))
          (hnone c (Ioo_subset_Icc_self hcI)).le).trans (hT_rate c hcI.1.le)
      have hdiff_le : y t₁ - y T ≤ -3 := by
        rw [show y t₁ - y T = pathwayEdgeRate α β φ (u c) (y c) * (t₁ - T) by
          rw [hcmvt]; field_simp [(sub_pos.mpr hTt₁).ne']]
        calc _ ≤ (-δ) * (t₁ - T) := mul_le_mul_of_nonneg_right hrate_c (sub_pos.mpr hTt₁).le
          _ = -3 := by change (-δ) * ((T + 3 / δ) - T) = -3; field_simp [hδ.ne']; ring
      linarith [(hy_mem T hT0).2, (hy_mem t₁ (hT0.trans hTt₁.le)).1]
    obtain ⟨s, hsI, hys⟩ := h_exist
    filter_upwards [Ici_mem_atTop t₁] with t ht
    have hs0 : 0 ≤ s := hT0.trans hsI.1
    exact ODE.ode_comparison_le_of_le
      (F := fun τ z ↦ pathwayEdgeRate α β φ (u τ) (clampUnitLocal z))
      le_rfl (fun τ hτ ↦ (hy_deriv τ (hs0.trans hτ.1)).continuousAt.continuousWithinAt)
      continuousOn_const (fun τ hτ ↦ hy_deriv τ (hs0.trans hτ.1.le))
      (fun τ _ ↦ hasDerivAt_const τ (gStar + ε))
      (fun τ hτ z₁ z₂ hz ↦ by
        linarith [antitoneOn_pathwayEdgeRate_state hα.le hβ (Ioo_subset_Icc_self hφ)
          (hu_mem τ (hs0.trans hτ.1.le)) (clampUnitLocal_mem_Icc z₂) (clampUnitLocal_mem_Icc z₁)
          (monotone_clampUnitLocal hz)])
      (fun τ hτ ↦ by
        rw [clampUnitLocal_eq_of_mem_Icc (hy_mem τ (hs0.trans hτ.1.le))])
      (fun τ hτ ↦ by
        rw [clampUnitLocal_eq_of_mem_Icc hz_mem]
        exact (hT_rate τ (hsI.1.trans hτ.1.le)).trans (by linarith))
      hys t ⟨hsI.2.trans ht, le_rfl⟩
private lemma tendsto_of_pathwayEdgeRate_tendsto_upstream {α β φ uStar : ℝ} {u y : ℝ → ℝ}
    (hα : 0 < α) (hβ : 1 < β) (hφ : φ ∈ Ioo (-1) 1) (huStar : uStar ∈ Icc (-1) 1)
    (hu_mem : ∀ t ≥ 0, u t ∈ Icc (-1) 1) (hy_mem : ∀ t ≥ 0, y t ∈ Icc (-1) 1)
    (hu_lim : Tendsto u atTop (𝓝 uStar))
    (hy_deriv : ∀ t ≥ 0, HasDerivAt y (pathwayEdgeRate α β φ (u t) (y t)) t) :
    Tendsto y atTop (𝓝 (stationaryMap φ (2 * β - 1) uStar)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hev := eventually_le_stationaryMap_add (φ := -φ) (uStar := -uStar) hα hβ
      ⟨by linarith [hφ.2], by linarith [hφ.1]⟩ ⟨by linarith [huStar.2], by linarith [huStar.1]⟩
      (fun t ht ↦ ⟨by linarith [(hu_mem t ht).2], by linarith [(hu_mem t ht).1]⟩)
      (fun t ht ↦ ⟨by linarith [(hy_mem t ht).2], by linarith [(hy_mem t ht).1]⟩) hu_lim.neg
      (fun t ht ↦ (hasDerivAt_neg_fun (hy_deriv t ht)).congr_deriv (by rw [pathwayEdgeRate_neg]))
      (half_pos (sub_pos.mpr ha))
    rw [stationaryMap_neg] at hev; exact hev.mono fun t ht ↦ by linarith
  · exact (eventually_le_stationaryMap_add hα hβ hφ huStar hu_mem hy_mem hu_lim hy_deriv
      (half_pos (sub_pos.mpr hb))).mono fun t ht ↦ by linarith
/-- **Global temporal convergence of the finite `N`-node ODE cascade**: under uniform parameters
`0 < α`, `1 < β`, `φ ∈ (-1, 1)` and constant boundary stimulus `x₀ ∈ [-1, 1]`, every global
cascade trajectory in `[-1, 1]^N` converges as `t → ∞` to `ODE.stationaryProfile`. -/
theorem tendsto_stationaryProfile_of_isPathwayCascadeSolution {N : ℕ} {α β φ x₀ : ℝ}
    {x : ℝ → Fin N → ℝ} (hα : 0 < α) (hβ : 1 < β) (hφ : φ ∈ Ioo (-1) 1)
    (hx₀ : x₀ ∈ Icc (-1) 1) (hx_mem : ∀ t ≥ 0, ∀ i : Fin N, x t i ∈ Icc (-1) 1)
    (hsol : IsPathwayCascadeSolution (fun _ ↦ α) (fun _ ↦ β) (fun _ ↦ φ) (fun _ ↦ x₀) x)
    (i : Fin N) :
    Tendsto (fun t ↦ x t i) atTop (𝓝 (stationaryProfile φ (2 * β - 1) x₀ (i.val + 1))) := by
  have hB : 1 < 2 * β - 1 := by linarith
  suffices hind : ∀ k : ℕ, ∀ j : Fin N, j.val = k →
      Tendsto (fun t ↦ x t j) atTop (𝓝 (stationaryProfile φ (2 * β - 1) x₀ (k + 1))) from
    hind i.val i rfl
  intro k; induction k with
  | zero =>
    intro j hj0
    simpa [stationaryProfile_succ_apply, stationaryProfile_zero] using
      tendsto_of_pathwayEdgeRate_tendsto_upstream hα hβ hφ hx₀
        (fun _ _ ↦ hx₀) (fun t ht ↦ hx_mem t ht j) tendsto_const_nhds fun t ht ↦ by
          simpa only [pathwayUpstream_def, hj0, ↓reduceIte] using hsol t ht j
  | succ k ih =>
    intro j hjk; have hj_ne : (j : ℕ) ≠ 0 := by omega
    let p : Fin N := ⟨k, by omega⟩
    have hp_eq : (⟨(j : ℕ) - 1, by omega⟩ : Fin N) = p := by ext; dsimp [p]; omega
    simpa [stationaryProfile_succ_apply] using
      tendsto_of_pathwayEdgeRate_tendsto_upstream hα hβ hφ
        (stationaryProfile_mem_Icc hB hφ hx₀ (k + 1)) (fun t ht ↦ hx_mem t ht p)
        (fun t ht ↦ hx_mem t ht j) (ih p rfl) fun t ht ↦ by
          simpa only [pathwayUpstream_def, hj_ne, ↓reduceIte, hp_eq] using hsol t ht j
/-! ### 3. Exact Geometric Decay Rate `λ(B, φ)` -/

/-- Exact asymptotic geometric decay rate
`λ(B, φ, x*) = ((1 - φ) / (1 + φ))^x* * ((B - 1) / (B + 1))`. -/
def stationaryDecayRate (B φ xStar : ℝ) : ℝ :=
  ((1 - φ) / (1 + φ)) ^ xStar * ((B - 1) / (B + 1))
/-- Explicit formula for `ODE.stationaryDecayRate`. -/
theorem stationaryDecayRate_def (B φ xStar : ℝ) :
    stationaryDecayRate B φ xStar = ((1 - φ) / (1 + φ)) ^ xStar * ((B - 1) / (B + 1)) := rfl
@[simp, grind =] theorem stationaryDecayRate_one (B φ : ℝ) :
    stationaryDecayRate B φ 1 = (1 - φ) / (1 + φ) * ((B - 1) / (B + 1)) := by
  rw [stationaryDecayRate_def, Real.rpow_one]
@[simp, grind =] theorem stationaryDecayRate_neg_one (B φ : ℝ) :
    stationaryDecayRate B φ (-1) = (1 + φ) / (1 - φ) * ((B - 1) / (B + 1)) := by
  rw [stationaryDecayRate_def, Real.rpow_neg_one, inv_div]
@[simp, grind =] theorem stationaryDecayRate_zero_bias (B xStar : ℝ) :
    stationaryDecayRate B 0 xStar = (B - 1) / (B + 1) := by rw [stationaryDecayRate_def]; norm_num
/-- Reflection symmetry `stationaryDecayRate B (-φ) (-x*) = stationaryDecayRate B φ x*` for
`φ ∈ (-1, 1)`. -/
theorem stationaryDecayRate_neg {φ : ℝ} (hφ : φ ∈ Ioo (-1) 1) (B xStar : ℝ) :
    stationaryDecayRate B (-φ) (-xStar) = stationaryDecayRate B φ xStar := by
  rw [stationaryDecayRate_def, stationaryDecayRate_def]
  have hpos : 0 ≤ (1 - φ) / (1 + φ) := div_nonneg (by linarith [hφ.2]) (by linarith [hφ.1])
  rw [show (1 - -φ) / (1 + -φ) = ((1 - φ) / (1 + φ))⁻¹ by rw [inv_div]; ring_nf,
    Real.inv_rpow hpos, Real.rpow_neg hpos, inv_inv]
/-- Positivity of `ODE.stationaryDecayRate` for `1 < B` and `φ ∈ (-1, 1)`. -/
theorem stationaryDecayRate_pos {B φ : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1) (xStar : ℝ) :
    0 < stationaryDecayRate B φ xStar := by
  rw [stationaryDecayRate_def]
  exact mul_pos (Real.rpow_pos_of_pos (div_pos (by linarith [hφ.2]) (by linarith [hφ.1])) xStar)
    (div_pos (by linarith) (by linarith))
private lemma hasDerivAt_stationaryMap_zero_one {B : ℝ} (hB : 1 < B) :
    HasDerivAt (stationaryMap 0 B) ((B - 1) / (B + 1)) 1 := by
  have hB0 : 0 < B := zero_lt_one.trans hB; have hB1 : 0 < B + 1 := by linarith
  have hr : HasDerivAt (fun w : ℝ ↦ (B - 1) ^ 2 * (1 + 0 * w) ^ 2 + 4 * B * (0 + w) ^ 2)
      (8 * B) 1 := by
    have hpow : HasDerivAt (fun w : ℝ ↦ w ^ 2) 2 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).congr_deriv (by ring)
    exact ((hpow.const_mul (4 * B)).const_add ((B - 1) ^ 2)).congr_of_eventuallyEq
      (.of_forall fun w ↦ by ring) |>.congr_deriv (by ring)
  have hr1 : (B - 1) ^ 2 * (1 + 0 * (1 : ℝ)) ^ 2 + 4 * B * (0 + 1) ^ 2 = (B + 1) ^ 2 := by ring
  have hsqrt : HasDerivAt (fun w : ℝ ↦ Real.sqrt ((B - 1) ^ 2 * (1 + 0 * w) ^ 2 +
      4 * B * (0 + w) ^ 2)) (4 * B / (B + 1)) 1 := by
    refine (hr.sqrt (by rw [hr1]; positivity)).congr_deriv ?_
    rw [hr1, Real.sqrt_sq hB1.le]; field_simp; ring
  have hden : HasDerivAt (fun w : ℝ ↦ (B - 1) * (1 + 0 * w) +
      Real.sqrt ((B - 1) ^ 2 * (1 + 0 * w) ^ 2 + 4 * B * (0 + w) ^ 2)) (4 * B / (B + 1)) 1 :=
    (hsqrt.const_add ((B - 1) * 1)).congr_of_eventuallyEq (.of_forall fun w ↦ by ring)
  have hden1 : (B - 1) * (1 + 0 * (1 : ℝ)) +
      Real.sqrt ((B - 1) ^ 2 * (1 + 0 * (1 : ℝ)) ^ 2 + 4 * B * (0 + 1) ^ 2) = 2 * B := by
    rw [hr1, Real.sqrt_sq hB1.le]; ring
  have hnum : HasDerivAt (fun w : ℝ ↦ 2 * B * (0 + w)) (2 * B) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).const_add (0 : ℝ)).const_mul (2 * B)
  refine ((hnum.div hden (by rw [hden1]; positivity)).congr_of_eventuallyEq
    (.of_forall fun w ↦ (stationaryMap_def 0 B w).symm)).congr_deriv ?_
  rw [hden1]; field_simp [hB0.ne']; ring
/-- Exact derivative of `ODE.stationaryMap φ B` at the active equilibrium `x = 1`. -/
theorem hasDerivAt_stationaryMap_one {B φ : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1) :
    HasDerivAt (stationaryMap φ B) (stationaryDecayRate B φ 1) 1 := by
  have h1φ : 1 + φ ≠ 0 := by linarith [hφ.1]
  have h1φ1 : 1 + φ * (1 : ℝ) ≠ 0 := by linarith [hφ.1]
  have hw_deriv : HasDerivAt (fun x : ℝ ↦ (φ + x) / (1 + φ * x)) ((1 - φ) / (1 + φ)) 1 := by
    have hn : HasDerivAt (fun x : ℝ ↦ φ + x) 1 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_add φ
    have hd : HasDerivAt (fun x : ℝ ↦ 1 + φ * x) φ 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).const_mul φ).const_add 1
    exact (hn.div hd h1φ1).congr_deriv (by field_simp [h1φ, h1φ1]; ring)
  have hw1 : (φ + (1 : ℝ)) / (1 + φ * 1) = 1 := by field_simp [h1φ]; ring
  have h0 : HasDerivAt (stationaryMap 0 B) ((B - 1) / (B + 1)) ((φ + (1 : ℝ)) / (1 + φ * 1)) :=
    hw1.symm ▸ hasDerivAt_stationaryMap_zero_one hB
  have hcomp0 : HasDerivAt (stationaryMap 0 B ∘ fun x ↦ (φ + x) / (1 + φ * x))
      ((B - 1) / (B + 1) * ((1 - φ) / (1 + φ))) 1 := h0.comp 1 hw_deriv
  have hcomp : HasDerivAt (fun x ↦ stationaryMap 0 B ((φ + x) / (1 + φ * x)))
      (stationaryDecayRate B φ 1) 1 := hcomp0.congr_deriv (by rw [stationaryDecayRate_one]; ring)
  have hopen : IsOpen {x : ℝ | 0 < 1 + φ * x} := isOpen_lt continuous_const (by fun_prop)
  have hmem : (1 : ℝ) ∈ {x : ℝ | 0 < 1 + φ * x} := by simp; linarith [hφ.1]
  exact hcomp.congr_of_eventuallyEq ((hopen.eventually_mem hmem).mono fun x hx ↦
    stationaryMap_eq_unbiased_moebius_of_pos hx)
/-- Exact geometric decay multiplier `|g'(1)| = stationaryDecayRate B φ 1`. -/
theorem abs_deriv_stationaryMap_one {B φ : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1) :
    |deriv (stationaryMap φ B) 1| = stationaryDecayRate B φ 1 := by
  rw [(hasDerivAt_stationaryMap_one hB hφ).deriv]
  exact abs_of_pos (stationaryDecayRate_pos hB hφ 1)
/-- Exact derivative of `ODE.stationaryMap φ B` at the inactive equilibrium `x = -1`. -/
theorem hasDerivAt_stationaryMap_neg_one {B φ : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1) :
    HasDerivAt (stationaryMap φ B) (stationaryDecayRate B φ (-1)) (-1) := by
  have hneg_φ : -φ ∈ Ioo (-1) 1 := ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
  have h1 : HasDerivAt (stationaryMap (-φ) B) (stationaryDecayRate B (-φ) 1) (-(-1 : ℝ)) :=
    (show (-(-1 : ℝ)) = 1 by ring).symm ▸ hasDerivAt_stationaryMap_one hB hneg_φ
  have hcomp := hasDerivAt_neg_fun (h1.comp (-1 : ℝ) (hasDerivAt_neg (-1 : ℝ)))
  refine (hcomp.congr_of_eventuallyEq (.of_forall fun x ↦ by
    simp [stationaryMap_neg])).congr_deriv ?_
  rw [← stationaryDecayRate_neg hneg_φ B 1, neg_neg]; ring
/-- Exact geometric decay multiplier `|g'(-1)| = stationaryDecayRate B φ (-1)`. -/
theorem abs_deriv_stationaryMap_neg_one {B φ : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1) :
    |deriv (stationaryMap φ B) (-1)| = stationaryDecayRate B φ (-1) := by
  rw [(hasDerivAt_stationaryMap_neg_one hB hφ).deriv]
  exact abs_of_pos (stationaryDecayRate_pos hB hφ (-1))
/-- Linear stability condition at `x* = 1`: `stationaryDecayRate B φ 1 < 1 ↔ -1 / B < φ`. -/
theorem stationaryDecayRate_one_lt_one_iff {B φ : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1) :
    stationaryDecayRate B φ 1 < 1 ↔ -1 / B < φ := by
  rw [stationaryDecayRate_one, div_mul_div_comm,
    div_lt_one (mul_pos (by linarith [hφ.1]) (by linarith)), div_lt_iff₀' (zero_lt_one.trans hB)]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
/-- Linear stability condition at `x* = -1`: `stationaryDecayRate B φ (-1) < 1 ↔ φ < 1 / B`. -/
theorem stationaryDecayRate_neg_one_lt_one_iff {B φ : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1) :
    stationaryDecayRate B φ (-1) < 1 ↔ φ < 1 / B := by
  have hneg_φ : -φ ∈ Ioo (-1) 1 := ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
  have h := stationaryDecayRate_one_lt_one_iff hB hneg_φ
  rw [← stationaryDecayRate_neg hneg_φ B 1, neg_neg, show (-1 : ℝ) / B = -(1 / B) by ring] at h
  rw [h]; exact ⟨fun hlt ↦ by linarith, fun hlt ↦ by linarith⟩
/-- Asymptotic geometric decay ratio toward `x* = 1` when `-φ * B < x₀`. -/
theorem tendsto_stationaryProfile_one_sub_ratio {B φ x₀ : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1)
    (hx₀ : x₀ ∈ Ioo (-1) 1) (hlt : -φ * B < x₀) :
    Tendsto (fun i ↦ (1 - stationaryProfile φ B x₀ (i + 1)) /
        (1 - stationaryProfile φ B x₀ i)) atTop (𝓝 (stationaryDecayRate B φ 1)) := by
  have hne : ∀ i, stationaryProfile φ B x₀ i ≠ 1 := fun i ↦
    (stationaryProfile_mem_Ioo hB hφ hx₀ i).2.ne
  refine ((hasDerivAt_stationaryMap_one hB hφ).tendsto_slope.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_stationaryProfile_one hB hφ hx₀ hlt) (.of_forall hne))).congr fun i ↦ ?_
  dsimp only [Function.comp_def]; rw [slope_def_field, stationaryMap_one hB hφ,
    stationaryProfile_succ_apply]
  field_simp [sub_ne_zero.mpr (hne i), sub_ne_zero.mpr (hne i).symm]; ring
/-- Asymptotic geometric decay ratio toward `x* = -1` when `x₀ < -φ * B`. -/
theorem tendsto_stationaryProfile_add_one_ratio {B φ x₀ : ℝ} (hB : 1 < B) (hφ : φ ∈ Ioo (-1) 1)
    (hx₀ : x₀ ∈ Ioo (-1) 1) (hlt : x₀ < -φ * B) :
    Tendsto (fun i ↦ (stationaryProfile φ B x₀ (i + 1) + 1) /
        (stationaryProfile φ B x₀ i + 1)) atTop (𝓝 (stationaryDecayRate B φ (-1))) := by
  have hne : ∀ i, stationaryProfile φ B x₀ i ≠ -1 := fun i ↦
    (stationaryProfile_mem_Ioo hB hφ hx₀ i).1.ne'
  refine ((hasDerivAt_stationaryMap_neg_one hB hφ).tendsto_slope.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_stationaryProfile_neg_one hB hφ hx₀ hlt) (.of_forall hne))).congr fun i ↦ ?_
  dsimp only [Function.comp_def]
  rw [slope_def_field, stationaryMap_neg_one hB hφ, stationaryProfile_succ_apply]; ring_nf

/-! ### 4. Large-`B` Asymptotic Expansions and Nonzero-Bias Discrepancy -/

private lemma stationaryMap_unbiased_sub_eq {B x : ℝ} (hB : 1 < B) :
    B * (stationaryMap 0 B x - x) =
      4 * x * (1 - x ^ 2) /
        (((B - 1) / B + Real.sqrt ((1 - 1 / B) ^ 2 + 4 * x ^ 2 / B)) *
          ((B + 1) / B + Real.sqrt ((1 - 1 / B) ^ 2 + 4 * x ^ 2 / B))) := by
  have hB0 : 0 < B := zero_lt_one.trans hB; set R := Real.sqrt ((B - 1) ^ 2 + 4 * B * x ^ 2)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = (B - 1) ^ 2 + 4 * B * x ^ 2 := Real.sq_sqrt (by positivity)
  have hR_div : R / B = Real.sqrt ((1 - 1 / B) ^ 2 + 4 * x ^ 2 / B) := by
    rw [show (1 - 1 / B) ^ 2 + 4 * x ^ 2 / B = ((B - 1) ^ 2 + 4 * B * x ^ 2) / B ^ 2 by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq hB0.le]
  have hd1 : (B - 1) + R ≠ 0 := by linarith
  have hd2 : (B + 1) + R ≠ 0 := by linarith
  have hlhs : B * (stationaryMap 0 B x - x) = B * x * ((B + 1) - R) / ((B - 1) + R) := by
    rw [stationaryMap_def, zero_add, show (B - 1) * (1 + 0 * x) +
        Real.sqrt ((B - 1) ^ 2 * (1 + 0 * x) ^ 2 + 4 * B * x ^ 2) = (B - 1) + R by
      dsimp [R]; ring_nf]
    field_simp [hd1]; ring
  have hstep1 : B * (stationaryMap 0 B x - x) =
      4 * B ^ 2 * x * (1 - x ^ 2) / (((B - 1) + R) * ((B + 1) + R)) := by
    rw [hlhs, div_eq_div_iff hd1 (mul_ne_zero hd1 hd2)]
    linear_combination -B * x * (B - 1 + R) * hR_sq
  rw [hstep1, ← hR_div]
  have hd1' : (B - 1) / B + R / B ≠ 0 := by
    rw [show (B - 1) / B + R / B = ((B - 1) + R) / B by ring]; exact div_ne_zero hd1 hB0.ne'
  have hd2' : (B + 1) / B + R / B ≠ 0 := by
    rw [show (B + 1) / B + R / B = ((B + 1) + R) / B by ring]; exact div_ne_zero hd2 hB0.ne'
  rw [div_eq_div_iff (mul_ne_zero hd1 hd2) (mul_ne_zero hd1' hd2')]; field_simp

private lemma tendsto_unbiased_sub_ratio {w : ℝ → ℝ} {x : ℝ} (hw : Tendsto w atTop (𝓝 x)) :
    Tendsto (fun B ↦ B * (stationaryMap 0 B (w B) - w B)) atTop (𝓝 (x * (1 - x ^ 2))) := by
  have hinv : Tendsto (fun B : ℝ ↦ 1 / B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hbm1 : Tendsto (fun B : ℝ ↦ (B - 1) / B) atTop (𝓝 1) :=
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv :
      Tendsto (fun B : ℝ ↦ 1 - 1 / B) atTop (𝓝 1)).congr'
      (by filter_upwards [Ioi_mem_atTop (0 : ℝ)] with B hB; field_simp [hB.ne'])
  have hbp1 : Tendsto (fun B : ℝ ↦ (B + 1) / B) atTop (𝓝 1) :=
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv :
      Tendsto (fun B : ℝ ↦ 1 + 1 / B) atTop (𝓝 1)).congr'
      (by filter_upwards [Ioi_mem_atTop (0 : ℝ)] with B hB; field_simp [hB.ne'])
  have hsqrt : Tendsto (fun B : ℝ ↦ Real.sqrt ((1 - 1 / B) ^ 2 + 4 * w B ^ 2 / B))
      atTop (𝓝 1) := by
    have hrad : Tendsto (fun B : ℝ ↦ (1 - 1 / B) ^ 2 + 4 * w B ^ 2 / B) atTop (𝓝 1) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).pow 2).add
        (((hw.pow 2).const_mul 4).div_atTop tendsto_id)
    simpa only [Function.comp_def, Real.sqrt_one] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hrad
  have hden : Tendsto
      (fun B : ℝ ↦ ((B - 1) / B + Real.sqrt ((1 - 1 / B) ^ 2 + 4 * w B ^ 2 / B)) *
        ((B + 1) / B + Real.sqrt ((1 - 1 / B) ^ 2 + 4 * w B ^ 2 / B))) atTop (𝓝 4) := by
    simpa only [show ((1 : ℝ) + 1) * ((1 : ℝ) + 1) = 4 by norm_num] using
      (hbm1.add hsqrt).mul (hbp1.add hsqrt)
  have hnum : Tendsto (fun B ↦ 4 * w B * (1 - w B ^ 2)) atTop (𝓝 (4 * x * (1 - x ^ 2))) := by
    simpa using (hw.const_mul 4).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (hw.pow 2))
  have hdiv := (hnum.div hden (by norm_num)).congr (f₂ := fun B ↦ 4 * w B * (1 - w B ^ 2) /
    (((B - 1) / B + Real.sqrt ((1 - 1 / B) ^ 2 + 4 * w B ^ 2 / B)) *
      ((B + 1) / B + Real.sqrt ((1 - 1 / B) ^ 2 + 4 * w B ^ 2 / B)))) (fun _ ↦ rfl)
  rw [show 4 * x * (1 - x ^ 2) / 4 = x * (1 - x ^ 2) by ring] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Ioi_mem_atTop (1 : ℝ)] with B hB; exact (stationaryMap_unbiased_sub_eq hB).symm

/-- Exact unbiased large-`B` asymptotic expansion `B * (g(x; 0, B) - x) → x * (1 - x^2)` for
all `x : ℝ`. -/
theorem tendsto_mul_stationaryMap_unbiased_sub (x : ℝ) :
    Tendsto (fun B ↦ B * (stationaryMap 0 B x - x)) atTop (𝓝 (x * (1 - x ^ 2))) :=
  tendsto_unbiased_sub_ratio tendsto_const_nhds

/-- Fixed-bias large-`B` limit `g(x; φ, B) → (φ + x) / (1 + φ * x)` for `φ ∈ (-1, 1)` and
`x ∈ [-1, 1]`. -/
theorem tendsto_stationaryMap_atTop {φ x : ℝ} (hφ : φ ∈ Ioo (-1) 1) (hx : x ∈ Icc (-1) 1) :
    Tendsto (fun B ↦ stationaryMap φ B x) atTop (𝓝 ((φ + x) / (1 + φ * x))) := by
  set w := (φ + x) / (1 + φ * x)
  have hmul : Tendsto (fun B ↦ B * (stationaryMap φ B x - w)) atTop (𝓝 (w * (1 - w ^ 2))) :=
    (tendsto_mul_stationaryMap_unbiased_sub w).congr fun B ↦ by
      rw [← stationaryMap_eq_unbiased_moebius B hφ hx]
  have h0 : Tendsto (fun B ↦ (1 / B) * (B * (stationaryMap φ B x - w))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).mul hmul
  have hsub : Tendsto (fun B ↦ stationaryMap φ B x - w) atTop (𝓝 0) := h0.congr' (by
    filter_upwards [Ioi_mem_atTop (1 : ℝ)] with B hB; field_simp [(zero_lt_one.trans hB).ne'])
  simpa using hsub.add_const w

/-- Exact fixed-bias large-`B` expansion `B * (g(x; φ, B) - w) → w * (1 - w^2)` around
`w = (φ + x) / (1 + φ * x)`. -/
theorem tendsto_mul_stationaryMap_fixed_bias_sub {φ x : ℝ} (hφ : φ ∈ Ioo (-1) 1)
    (hx : x ∈ Icc (-1) 1) :
    let w := (φ + x) / (1 + φ * x)
    Tendsto (fun B ↦ B * (stationaryMap φ B x - w)) atTop (𝓝 (w * (1 - w ^ 2))) := by
  dsimp only
  exact (tendsto_mul_stationaryMap_unbiased_sub ((φ + x) / (1 + φ * x))).congr fun B ↦ by
    rw [stationaryMap_eq_unbiased_moebius B hφ hx]

/-- Exact weak-bias Region-2 scaling expansion `B * (g(x; -ξ / B, B) - x) → (x - ξ) * (1 - x^2)`
for all `ξ, x : ℝ`. -/
theorem tendsto_mul_stationaryMap_weak_bias_sub (ξ x : ℝ) :
    Tendsto (fun B ↦ B * (stationaryMap (-ξ / B) B x - x)) atTop (𝓝 ((x - ξ) * (1 - x ^ 2))) := by
  let w : ℝ → ℝ := fun B ↦ (x - ξ / B) / (1 - ξ * x / B)
  have hden_w : Tendsto (fun B : ℝ ↦ 1 - ξ * x / B) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := ξ * x)).div_atTop tendsto_id)
  have hnum_w : Tendsto (fun B : ℝ ↦ x - ξ / B) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub
      ((tendsto_const_nhds (x := ξ)).div_atTop tendsto_id)
  have hw_lim : Tendsto w atTop (𝓝 x) := by
    have hdiv := (hnum_w.div hden_w one_ne_zero).congr (f₂ := w) (fun _ ↦ rfl)
    rwa [div_one] at hdiv
  have hterm2 : Tendsto (fun B ↦ B * (w B - x)) atTop (𝓝 (-ξ * (1 - x ^ 2))) := by
    have hdiv := ((tendsto_const_nhds (x := -ξ * (1 - x ^ 2))).div hden_w one_ne_zero).congr
      (f₂ := fun B ↦ -ξ * (1 - x ^ 2) / (1 - ξ * x / B)) (fun _ ↦ rfl)
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Ioi_mem_atTop (1 : ℝ),
      hden_w.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with B hB hdenB
    have hB0 : B ≠ 0 := (zero_lt_one.trans hB).ne'
    have hBξ : B - ξ * x ≠ 0 := fun heq ↦ hdenB.ne' (by field_simp [hB0]; linarith)
    dsimp [w]; field_simp [hdenB.ne', hB0, hBξ]; ring
  have hsum := (tendsto_unbiased_sub_ratio hw_lim).add hterm2
  rw [show x * (1 - x ^ 2) + -ξ * (1 - x ^ 2) = (x - ξ) * (1 - x ^ 2) by ring] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioi_mem_atTop (1 : ℝ),
    hden_w.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with B _ hdenB
  have ha : 0 < 1 + (-ξ / B) * x := by rwa [show 1 + (-ξ / B) * x = 1 - ξ * x / B by ring]
  have hw_eq : (-ξ / B + x) / (1 + (-ξ / B) * x) = w B := by dsimp [w]; ring
  rw [← hw_eq, ← stationaryMap_eq_unbiased_moebius_of_pos ha, hw_eq]; ring
/-- Compiled-source discrepancy in the large-`B` display (`Main_v1.tex` line 251) for `φ ≠ 0`. -/
theorem stationaryMap_large_B_nonzero_bias_discrepancy :
    ((1 / 4 : ℝ) ∈ Ioo (-1) 1 ∧ (0 : ℝ) ∈ Ioo (-1) 1 ∧
      Tendsto (fun B ↦ stationaryMap (1 / 4) B 0) atTop (𝓝 (1 / 4)) ∧
      Tendsto (fun B : ℝ ↦ 0 + ((1 / 4 + 0) * (1 - 0 ^ 2)) / (B * (1 + (1 / 4) * 0)))
        atTop (𝓝 0)) ∧
    ((-(1 / 2) : ℝ) ∈ Ioo (-1) 1 ∧
      (∀ B : ℝ, 1 < B → |1 / (2 * B)| < 1 / B) ∧
      (∀ B : ℝ, 1 < B → B * (stationaryMap (1 / (2 * B)) B (-1 / 2) - (-1 / 2)) = 0) ∧
      Tendsto (fun B : ℝ ↦ B * (((1 / (2 * B) + (-1 / 2)) * (1 - (-1 / 2) ^ 2)) /
        (B * (1 + (1 / (2 * B)) * (-1 / 2))))) atTop (𝓝 (-3 / 8))) := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩,
    ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩⟩
  · simpa using tendsto_stationaryMap_atTop (φ := 1 / 4) (x := 0)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  · exact ((tendsto_const_nhds (x := (1 / 4 : ℝ))).div_atTop tendsto_id).congr
      fun B ↦ by dsimp only [id_eq]; ring
  · intro B hB; rw [abs_of_pos (by positivity)]
    exact div_lt_div_of_pos_left one_pos (zero_lt_one.trans hB) (by linarith)
  · intro B hB
    have hsep : (-1 / 2 : ℝ) = -(1 / (2 * B)) * B := by field_simp [(zero_lt_one.trans hB).ne']
    rw [hsep, stationaryMap_separatrix hB, sub_self, mul_zero]
  · have hden : Tendsto (fun B : ℝ ↦ 1 + (1 / (2 * B)) * (-1 / 2)) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (-1 / 4 : ℝ))).div_atTop tendsto_id)).congr fun B ↦ by
          dsimp only [id_eq]; ring
    have hnum : Tendsto (fun B : ℝ ↦ (1 / (2 * B) + (-1 / 2)) * (1 - (-1 / 2) ^ 2)) atTop
        (𝓝 (-3 / 8)) := by
      have hm := (((tendsto_const_nhds (x := (1 / 2 : ℝ))).div_atTop tendsto_id).add
        (tendsto_const_nhds (x := (-1 / 2 : ℝ)))).mul
        (tendsto_const_nhds (x := (1 - (-1 / 2 : ℝ) ^ 2)))
      rw [show ((0 : ℝ) + -1 / 2) * (1 - (-1 / 2) ^ 2) = -3 / 8 by norm_num] at hm
      exact hm.congr fun B ↦ by dsimp only [id_eq]; ring
    have hq := hnum.div hden one_ne_zero; rw [div_one] at hq
    refine hq.congr' (by
      filter_upwards [Ioi_mem_atTop (1 : ℝ)] with B hB
      dsimp only [Pi.div_apply]; field_simp [(zero_lt_one.trans hB).ne'])

/-! ### 5. Unbiased Continuous Limit, Penetration Depth `Δi`, and Koenigs Tail Comparison -/

/-- Exact solution of the continuous unbiased spatial ODE `dx/ds = x * (1 - x^2) / B` with
initial value `x(0) = x₀`. -/
def unbiasedContProfile (B x₀ s : ℝ) : ℝ :=
  x₀ * Real.exp (s / B) / Real.sqrt (1 - x₀ ^ 2 + x₀ ^ 2 * Real.exp (2 * s / B))
/-- Explicit formula for `ODE.unbiasedContProfile`. -/
theorem unbiasedContProfile_def (B x₀ s : ℝ) :
    unbiasedContProfile B x₀ s =
      x₀ * Real.exp (s / B) / Real.sqrt (1 - x₀ ^ 2 + x₀ ^ 2 * Real.exp (2 * s / B)) := rfl
@[simp] theorem unbiasedContProfile_zero (B x₀ : ℝ) : unbiasedContProfile B x₀ 0 = x₀ := by
  rw [unbiasedContProfile_def]; simp
private lemma unbiasedContProfile_denom_pos {x₀ s B : ℝ} (hx₀ : x₀ ∈ Ioo (-1) 1) :
    0 < 1 - x₀ ^ 2 + x₀ ^ 2 * Real.exp (2 * s / B) := by
  have h1 : 0 < 1 - x₀ ^ 2 := by nlinarith [hx₀.1, hx₀.2]
  have h2 : 0 ≤ x₀ ^ 2 * Real.exp (2 * s / B) := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  linarith
/-- `ODE.unbiasedContProfile B x₀` solves the continuous unbiased spatial ODE
`dx/ds = x * (1 - x^2) / B` for `0 < B` and `x₀ ∈ (-1, 1)`. -/
theorem hasDerivAt_unbiasedContProfile {B x₀ : ℝ} (hB : 0 < B) (hx₀ : x₀ ∈ Ioo (-1) 1) (s : ℝ) :
    HasDerivAt (unbiasedContProfile B x₀)
      (unbiasedContProfile B x₀ s * (1 - unbiasedContProfile B x₀ s ^ 2) / B) s := by
  set D : ℝ → ℝ := fun τ ↦ 1 - x₀ ^ 2 + x₀ ^ 2 * Real.exp (2 * τ / B)
  have hD_pos : ∀ τ, 0 < D τ := fun τ ↦ unbiasedContProfile_denom_pos hx₀
  have hD_deriv : HasDerivAt D (2 * x₀ ^ 2 * Real.exp (2 * s / B) / B) s := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ 2 * τ / B) (2 / B) s := by
      simpa using ((hasDerivAt_id s).const_mul 2).div_const B
    exact ((hlin.exp.const_mul (x₀ ^ 2)).const_add (1 - x₀ ^ 2)).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun τ ↦ Real.sqrt (D τ))
      (x₀ ^ 2 * Real.exp (2 * s / B) / (B * Real.sqrt (D s))) s := by
    refine (hD_deriv.sqrt (hD_pos s).ne').congr_deriv ?_
    have hs_ne : Real.sqrt (D s) ≠ 0 := (Real.sqrt_pos.mpr (hD_pos s)).ne'; field_simp
  have hnum : HasDerivAt (fun τ ↦ x₀ * Real.exp (τ / B)) (x₀ * Real.exp (s / B) / B) s := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ / B) (1 / B) s := by
      simpa using (hasDerivAt_id s).div_const B
    exact (hlin.exp.const_mul x₀).congr_deriv (by ring)
  refine ((hnum.div hsqrt (Real.sqrt_pos.mpr (hD_pos s)).ne').congr_of_eventuallyEq
    (.of_forall fun τ ↦ (unbiasedContProfile_def B x₀ τ).symm)).congr_deriv ?_
  rw [unbiasedContProfile_def]
  have hs_ne : Real.sqrt (D s) ≠ 0 := (Real.sqrt_pos.mpr (hD_pos s)).ne'
  have hexp2 : Real.exp (s / B) ^ 2 = Real.exp (2 * s / B) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hD_eq : D s = 1 - x₀ ^ 2 + x₀ ^ 2 * Real.exp (2 * s / B) := rfl
  rw [← hD_eq, div_pow, mul_pow, Real.sq_sqrt (hD_pos s).le, hexp2]
  field_simp [hB.ne', hs_ne, (hD_pos s).ne']; rw [Real.sq_sqrt (hD_pos s).le]
/-- Continuous spatial traversal distance from `x₀` to `x`. -/
def unbiasedTraversalDist (B x₀ x : ℝ) : ℝ :=
  B * Real.log (x / x₀ * Real.sqrt ((1 - x₀ ^ 2) / (1 - x ^ 2)))
/-- Explicit formula for `ODE.unbiasedTraversalDist`. -/
theorem unbiasedTraversalDist_def (B x₀ x : ℝ) :
    unbiasedTraversalDist B x₀ x =
      B * Real.log (x / x₀ * Real.sqrt ((1 - x₀ ^ 2) / (1 - x ^ 2))) := rfl
/-- Exact inversion identity `unbiasedTraversalDist B x₀ (unbiasedContProfile B x₀ s) = s` for
`0 < B`, `x₀ ∈ (-1, 1)`, and `x₀ ≠ 0`. -/
theorem unbiasedTraversalDist_unbiasedContProfile {B x₀ : ℝ} (hB : 0 < B) (hx₀ : x₀ ∈ Ioo (-1) 1)
    (hx₀_ne : x₀ ≠ 0) (s : ℝ) : unbiasedTraversalDist B x₀ (unbiasedContProfile B x₀ s) = s := by
  rw [unbiasedTraversalDist_def, unbiasedContProfile_def]
  set D := 1 - x₀ ^ 2 + x₀ ^ 2 * Real.exp (2 * s / B)
  have hD_pos : 0 < D := unbiasedContProfile_denom_pos hx₀
  have h1x : 0 < 1 - x₀ ^ 2 := by nlinarith [hx₀.1, hx₀.2]
  have hexp2 : Real.exp (s / B) ^ 2 = Real.exp (2 * s / B) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h1u : 1 - (x₀ * Real.exp (s / B) / Real.sqrt D) ^ 2 = (1 - x₀ ^ 2) / D := by
    field_simp [(Real.sqrt_pos.mpr hD_pos).ne']; rw [Real.sq_sqrt hD_pos.le, hexp2]; dsimp [D]; ring
  rw [h1u, show (1 - x₀ ^ 2) / ((1 - x₀ ^ 2) / D) = D by field_simp [h1x.ne']]
  rw [show (x₀ * Real.exp (s / B) / Real.sqrt D) / x₀ * Real.sqrt D = Real.exp (s / B) by
    field_simp [hx₀_ne, (Real.sqrt_pos.mpr hD_pos).ne'], Real.log_exp]; field_simp [hB.ne']
/-- Near-equilibrium logarithmic asymptotic of `ODE.unbiasedTraversalDist` as `ε → 0⁺`. -/
theorem tendsto_unbiasedTraversalDist_sub_asymptotic (B : ℝ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo 0 1) :
    Tendsto (fun ε ↦ unbiasedTraversalDist B x₀ (1 - ε) -
        B / 2 * Real.log ((1 - x₀ ^ 2) / (2 * x₀ ^ 2 * ε))) (𝓝[>] 0) (𝓝 0) := by
  have h1x : 0 < 1 - x₀ ^ 2 := by nlinarith [hx₀.1, hx₀.2]
  have hlim : Tendsto (fun ε : ℝ ↦ B * Real.log ((1 - ε) * Real.sqrt (2 / (2 - ε))))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ B * Real.log ((1 - ε) * Real.sqrt (2 / (2 - ε)))) 0 :=
      continuousAt_const.mul (ContinuousAt.log ((continuousAt_const.sub continuousAt_id).mul
        (Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num))))
        (by norm_num))
    have ht := hc.tendsto
    rw [show B * Real.log ((1 - (0 : ℝ)) * Real.sqrt (2 / (2 - 0))) = 0 by simp] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
  have hε0 : 0 < ε := hε.1; have h2ε : 0 < 2 - ε := by linarith [hε.2]
  have h1m_eq : 1 - (1 - ε) ^ 2 = ε * (2 - ε) := by ring
  have h1m : 0 < 1 - (1 - ε) ^ 2 := by rw [h1m_eq]; positivity
  have hx₀0 := hx₀.1; have hpos_a : 0 < (1 - x₀ ^ 2) / (2 * x₀ ^ 2 * ε) := by positivity
  have h1ε : 0 < 1 - ε := by linarith [hε.2]
  have hpos_b : 0 < (1 - ε) / x₀ * Real.sqrt ((1 - x₀ ^ 2) / (1 - (1 - ε) ^ 2)) :=
    mul_pos (div_pos h1ε hx₀0) (Real.sqrt_pos.mpr (div_pos h1x h1m))
  rw [unbiasedTraversalDist_def,
    show B / 2 * Real.log ((1 - x₀ ^ 2) / (2 * x₀ ^ 2 * ε)) =
      B * Real.log (Real.sqrt ((1 - x₀ ^ 2) / (2 * x₀ ^ 2 * ε))) by
      rw [Real.log_sqrt hpos_a.le]; ring,
    ← mul_sub, ← Real.log_div hpos_b.ne' (Real.sqrt_pos.mpr hpos_a).ne']
  congr 2
  have hquot : Real.sqrt ((1 - x₀ ^ 2) / (1 - (1 - ε) ^ 2)) / x₀ /
      Real.sqrt ((1 - x₀ ^ 2) / (2 * x₀ ^ 2 * ε)) = Real.sqrt (2 / (2 - ε)) := by
    have hsq_x : Real.sqrt (x₀ ^ 2) = x₀ := Real.sqrt_sq hx₀.1.le
    calc Real.sqrt ((1 - x₀ ^ 2) / (1 - (1 - ε) ^ 2)) / x₀ /
          Real.sqrt ((1 - x₀ ^ 2) / (2 * x₀ ^ 2 * ε))
        = Real.sqrt ((1 - x₀ ^ 2) / (1 - (1 - ε) ^ 2) / x₀ ^ 2 /
            ((1 - x₀ ^ 2) / (2 * x₀ ^ 2 * ε))) := by
          nth_rw 2 [← hsq_x]
          rw [← Real.sqrt_div (div_nonneg h1x.le h1m.le),
            ← Real.sqrt_div (div_nonneg (div_nonneg h1x.le h1m.le) (sq_nonneg x₀))]
      _ = Real.sqrt (2 / (2 - ε)) := by
          congr 1; rw [h1m_eq]; field_simp [hx₀.1.ne', hε0.ne', h2ε.ne', h1x.ne']
  symm; calc (1 - ε) / x₀ * Real.sqrt ((1 - x₀ ^ 2) / (1 - (1 - ε) ^ 2)) /
        Real.sqrt ((1 - x₀ ^ 2) / (2 * x₀ ^ 2 * ε))
      = (1 - ε) * (Real.sqrt ((1 - x₀ ^ 2) / (1 - (1 - ε) ^ 2)) / x₀ /
          Real.sqrt ((1 - x₀ ^ 2) / (2 * x₀ ^ 2 * ε))) := by ring
    _ = (1 - ε) * Real.sqrt (2 / (2 - ε)) := by rw [hquot]
/-- Spatial tail limit `exp(2s/B) * (1 - |unbiasedContProfile B x₀ s|) → (1 - x₀^2) / (2 * x₀^2)`
as `s → +∞`. -/
theorem tendsto_exp_mul_one_sub_abs_unbiasedContProfile {B x₀ : ℝ} (hB : 0 < B)
    (hx₀ : x₀ ∈ Ioo (-1) 1) (hx₀_ne : x₀ ≠ 0) :
    Tendsto (fun s ↦ Real.exp (2 * s / B) * (1 - |unbiasedContProfile B x₀ s|))
      atTop (𝓝 ((1 - x₀ ^ 2) / (2 * x₀ ^ 2))) := by
  have h1x : 0 < 1 - x₀ ^ 2 := by nlinarith [hx₀.1, hx₀.2]
  have hx₀2 : 0 < x₀ ^ 2 := sq_pos_of_ne_zero hx₀_ne
  have hexp_neg : Tendsto (fun s ↦ Real.exp (-2 * s / B)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <| by
      simpa only [id_eq, show ∀ s : ℝ, (-2) * (s / B) = -2 * s / B by intro s; ring] using
        Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) (tendsto_id.atTop_div_const hB)
  have hden_lim : Tendsto (fun s ↦ x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * s / B)) atTop
      (𝓝 (x₀ ^ 2)) := by simpa using tendsto_const_nhds.add (hexp_neg.const_mul (1 - x₀ ^ 2))
  have hrad_eq : ∀ s, 1 - x₀ ^ 2 + x₀ ^ 2 * Real.exp (2 * s / B) =
      Real.exp (2 * s / B) * (x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * s / B)) := fun s ↦ by
    rw [mul_add, mul_left_comm (Real.exp _), ← Real.exp_add,
      show 2 * s / B + -2 * s / B = 0 by ring, Real.exp_zero]; ring
  have hexp2 : ∀ s, Real.exp (2 * s / B) = Real.exp (s / B) ^ 2 := fun s ↦ by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have habs_lim : Tendsto (fun s ↦ |unbiasedContProfile B x₀ s|) atTop (𝓝 1) := by
    have hq : Tendsto (fun s ↦ |x₀| / Real.sqrt (x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * s / B)))
        atTop (𝓝 (|x₀| / Real.sqrt (x₀ ^ 2))) :=
      tendsto_const_nhds.div (Real.continuous_sqrt.continuousAt.tendsto.comp hden_lim)
        (Real.sqrt_pos.mpr hx₀2).ne'
    rw [Real.sqrt_sq_eq_abs, div_self (abs_pos.mpr hx₀_ne).ne'] at hq
    refine hq.congr fun s ↦ ?_
    rw [unbiasedContProfile_def, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.sqrt_pos.mpr (unbiasedContProfile_denom_pos hx₀)), hrad_eq s,
      Real.sqrt_mul (Real.exp_pos _).le, hexp2 s, Real.sqrt_sq (Real.exp_pos _).le]
    field_simp [(Real.exp_pos _).ne']
  have hq : Tendsto (fun s ↦ (1 - x₀ ^ 2) / ((x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * s / B)) *
        (1 + |unbiasedContProfile B x₀ s|))) atTop (𝓝 ((1 - x₀ ^ 2) / (2 * x₀ ^ 2))) := by
    have hden2 := hden_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).add habs_lim)
    rw [show x₀ ^ 2 * (1 + (1 : ℝ)) = 2 * x₀ ^ 2 by ring] at hden2
    exact tendsto_const_nhds.div hden2 (by positivity)
  refine hq.congr fun s ↦ ?_
  have h1a : 1 + |unbiasedContProfile B x₀ s| ≠ 0 :=
    (by linarith [abs_nonneg (unbiasedContProfile B x₀ s)] :
      0 < 1 + |unbiasedContProfile B x₀ s|).ne'
  have hdiff : 1 - |unbiasedContProfile B x₀ s| =
      (1 - unbiasedContProfile B x₀ s ^ 2) / (1 + |unbiasedContProfile B x₀ s|) := by
    have hsq := sq_abs (unbiasedContProfile B x₀ s); field_simp [h1a]; linear_combination -hsq
  have h1u : 1 - unbiasedContProfile B x₀ s ^ 2 =
      (1 - x₀ ^ 2) / (1 - x₀ ^ 2 + x₀ ^ 2 * Real.exp (2 * s / B)) := by
    rw [unbiasedContProfile_def, div_pow, mul_pow,
      Real.sq_sqrt (unbiasedContProfile_denom_pos hx₀).le, hexp2 s]
    field_simp [(unbiasedContProfile_denom_pos hx₀).ne']; ring
  have hrem : x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * s / B) ≠ 0 :=
    (by positivity : 0 < x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * s / B)).ne'
  rw [hdiff, h1u, hrad_eq s]; field_simp [(Real.exp_pos _).ne', h1a, hrem]
/-- Analytical continuous-limit approximation for the unbiased spatial penetration depth `Δi`. -/
def approxPenetrationDepth (B x₀ : ℝ) : ℝ :=
  Real.log (2 * x₀ ^ 2 / (1 + |x₀|)) / Real.log ((B - 1) / (B + 1))
/-- Explicit formula for `ODE.approxPenetrationDepth`. -/
theorem approxPenetrationDepth_def (B x₀ : ℝ) :
    approxPenetrationDepth B x₀ =
      Real.log (2 * x₀ ^ 2 / (1 + |x₀|)) / Real.log ((B - 1) / (B + 1)) := rfl
private lemma decayRate_unbiased_mem_Ioo {B : ℝ} (hB : 1 < B) : (B - 1) / (B + 1) ∈ Ioo 0 1 :=
  ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
private lemma log_decayRate_unbiased_neg {B : ℝ} (hB : 1 < B) : Real.log ((B - 1) / (B + 1)) < 0 :=
  Real.log_neg (decayRate_unbiased_mem_Ioo hB).1 (decayRate_unbiased_mem_Ioo hB).2
/-- Strict positivity of `ODE.approxPenetrationDepth` for `1 < B`, `x₀ ∈ (-1, 1)`, and `x₀ ≠ 0`. -/
theorem approxPenetrationDepth_pos {B x₀ : ℝ} (hB : 1 < B) (hx₀ : x₀ ∈ Ioo (-1) 1)
    (hx₀_ne : x₀ ≠ 0) : 0 < approxPenetrationDepth B x₀ := by
  rw [approxPenetrationDepth_def]
  have hpos : 0 < 2 * x₀ ^ 2 / (1 + |x₀|) :=
    div_pos (mul_pos two_pos (sq_pos_of_ne_zero hx₀_ne)) (by positivity)
  have hlt : 2 * x₀ ^ 2 / (1 + |x₀|) < 1 := by
    rw [div_lt_one (by positivity : 0 < 1 + |x₀|)]
    have hsq := sq_abs x₀
    nlinarith [mul_pos (sub_pos.mpr (abs_lt.mpr hx₀)) (by positivity : 0 < 1 + 2 * |x₀|)]
  exact div_pos_of_neg_of_neg (Real.log_neg hpos hlt) (log_decayRate_unbiased_neg hB)
/-- Even symmetry `approxPenetrationDepth B (-x₀) = approxPenetrationDepth B x₀`. -/
@[simp, grind =] theorem approxPenetrationDepth_neg (B x₀ : ℝ) :
    approxPenetrationDepth B (-x₀) = approxPenetrationDepth B x₀ := by
  rw [approxPenetrationDepth_def, approxPenetrationDepth_def, neg_sq, abs_neg]
/-- Divergence of `ODE.approxPenetrationDepth` to `+∞` as `x₀ → 0` in `𝓝[≠] 0`. -/
theorem tendsto_approxPenetrationDepth_nhdsNE_zero {B : ℝ} (hB : 1 < B) :
    Tendsto (approxPenetrationDepth B) (𝓝[≠] 0) atTop := by
  have hlog : Tendsto (fun x₀ : ℝ ↦ Real.log (2 * x₀ ^ 2 / (1 + |x₀|))) (𝓝[≠] 0) atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hc : ContinuousAt (fun x₀ : ℝ ↦ 2 * x₀ ^ 2 / (1 + |x₀|)) 0 :=
        (continuousAt_const.mul (continuousAt_id.pow 2)).div
          (continuousAt_const.add continuous_abs.continuousAt) (by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x₀ (hx₀ : x₀ ≠ 0)
      exact div_pos (mul_pos two_pos (sq_pos_of_ne_zero hx₀)) (by positivity)
  exact (hlog.atBot_mul_const_of_neg (inv_lt_zero.mpr (log_decayRate_unbiased_neg hB))).congr
    fun x₀ ↦ by rw [approxPenetrationDepth_def, div_eq_mul_inv (Real.log _)]
/-- Exact algebraic matching identity equating the shifted geometric ansatz to the continuous tail.
-/
theorem one_sub_abs_mul_decayRate_sub_approxPenetrationDepth {B x₀ : ℝ} (hB : 1 < B)
    (hx₀ : x₀ ∈ Ioo (-1) 1) (hx₀_ne : x₀ ≠ 0) (i : ℕ) :
    (1 - |x₀|) * ((B - 1) / (B + 1)) ^ ((i : ℝ) - approxPenetrationDepth B x₀) =
      (1 - x₀ ^ 2) / (2 * x₀ ^ 2) * ((B - 1) / (B + 1)) ^ i := by
  set lam := (B - 1) / (B + 1); have hlam : 0 < lam := (decayRate_unbiased_mem_Ioo hB).1
  have hlog_ne : Real.log lam ≠ 0 := (log_decayRate_unbiased_neg hB).ne
  have h1x : 0 < 1 - |x₀| := sub_pos.mpr (abs_lt.mpr hx₀)
  have hpow : lam ^ (-approxPenetrationDepth B x₀) = (1 + |x₀|) / (2 * x₀ ^ 2) := by
    rw [approxPenetrationDepth_def, Real.rpow_def_of_pos hlam,
      show Real.log lam * -(Real.log (2 * x₀ ^ 2 / (1 + |x₀|)) / Real.log lam) =
        Real.log ((1 + |x₀|) / (2 * x₀ ^ 2)) by
        rw [mul_neg, mul_div_cancel₀ _ hlog_ne, ← Real.log_inv, inv_div],
      Real.exp_log (div_pos (by positivity) (mul_pos two_pos (sq_pos_of_ne_zero hx₀_ne)))]
  have harg : (1 + |x₀|) / (2 * x₀ ^ 2) = (1 - x₀ ^ 2) / (2 * x₀ ^ 2) / (1 - |x₀|) := by
    have hsq := sq_abs x₀; field_simp [hx₀_ne, h1x.ne']; rw [← hsq]; ring
  rw [sub_eq_add_neg (i : ℝ), Real.rpow_add hlam, Real.rpow_natCast, hpow, harg]
  field_simp [h1x.ne', hx₀_ne]
/-- Continuous-limit tail-amplitude potential `Φ(x) = (1 - x^2) / (2 * x^2)`. -/
def unbiasedPotential (x : ℝ) : ℝ := (1 - x ^ 2) / (2 * x ^ 2)
/-- Explicit formula for `ODE.unbiasedPotential`. -/
theorem unbiasedPotential_def (x : ℝ) : unbiasedPotential x = (1 - x ^ 2) / (2 * x ^ 2) := rfl
private lemma stationaryMap_unbiased_ne_zero {B x : ℝ} (hB : 1 < B) (hx_ne : x ≠ 0) :
    stationaryMap 0 B x ≠ 0 := by
  rw [stationaryMap_def]; have hB0 : 0 < B := zero_lt_one.trans hB
  have h1 : 0 < (B - 1) * (1 + 0 * x) := by linarith
  exact div_ne_zero (by simp [hB0.ne', hx_ne]) (by positivity : 0 < (B - 1) * (1 + 0 * x) +
    Real.sqrt ((B - 1) ^ 2 * (1 + 0 * x) ^ 2 + 4 * B * (0 + x) ^ 2)).ne'
/-- Exact one-step Koenigs potential identity for the unbiased spatial map `ODE.stationaryMap 0 B`.
-/
theorem unbiasedPotential_stationaryMap {B x : ℝ} (hB : 1 < B) (hx : x ∈ Ioo (-1) 1)
    (hx_ne : x ≠ 0) :
    unbiasedPotential (stationaryMap 0 B x) =
      ((B - 1) / (B + 1)) * ((B ^ 2 - 1) / (B ^ 2 - stationaryMap 0 B x ^ 2)) *
        unbiasedPotential x := by
  set y := stationaryMap 0 B x
  have hy_mem := stationaryMap_mem_Ioo (φ := 0) hB ⟨by norm_num, by norm_num⟩ hx
  have hy0 : y ≠ 0 := stationaryMap_unbiased_ne_zero hB hx_ne
  have hBy : B ^ 2 - y ^ 2 ≠ 0 := by
    have hy2 : y ^ 2 < 1 := by nlinarith [hy_mem.1, hy_mem.2]
    nlinarith
  have hB1 : B - 1 ≠ 0 := by linarith
  have hBp : B + 1 ≠ 0 := by linarith
  have hquad : x * (B - y ^ 2) = (B - 1) * y := by
    let β : ℝ := (B + 1) / 2; have hβ : 1 < β := by dsimp [β]; linarith
    have hB_eq : 2 * β - 1 = B := by dsimp [β]; ring
    have hz : pathwayEdgeRate 1 β 0 x y = 0 := by
      simpa [y, hB_eq] using pathwayEdgeRate_stationaryMap zero_lt_one hβ
        ⟨by norm_num, by norm_num⟩ (Ioo_subset_Icc_self hx)
    have hchi : stationaryChi 0 x = 1 / x := by rw [stationaryChi_eq zero_ne_one]; ring_nf
    have hq := (pathwayEdgeRate_eq_zero_iff_chi_quadratic zero_lt_one hβ ⟨by norm_num, by norm_num⟩
      (by rw [hB_eq]; exact (abs_lt.mpr hy_mem).trans hB) (by simpa using hx_ne)).mp hz
    rw [hB_eq, hchi] at hq; field_simp [hx_ne] at hq; linear_combination -hq
  have hsq : x ^ 2 * (B - y ^ 2) ^ 2 = (B - 1) ^ 2 * y ^ 2 := by
    linear_combination (x * (B - y ^ 2) + (B - 1) * y) * hquad
  have h1x : 1 - x ^ 2 = (1 - y ^ 2) * (B ^ 2 - y ^ 2) * x ^ 2 / ((B - 1) ^ 2 * y ^ 2) := by
    rw [show (1 - y ^ 2) * (B ^ 2 - y ^ 2) * x ^ 2 =
        x ^ 2 * (B - y ^ 2) ^ 2 - (B - 1) ^ 2 * y ^ 2 * x ^ 2 by ring, hsq]; field_simp [hB1, hy0]
  rw [unbiasedPotential_def, unbiasedPotential_def, h1x]
  field_simp [hx_ne, hy0, hBy, hB1, hBp]; ring
private lemma unbiasedProfile_mem_Ioo {B x₀ : ℝ} (hB : 1 < B) (hx₀ : x₀ ∈ Ioo (-1) 1)
    (hx₀_ne : x₀ ≠ 0) (i : ℕ) :
    stationaryProfile 0 B x₀ i ∈ Ioo (-1) 1 ∧ stationaryProfile 0 B x₀ i ≠ 0 := by
  induction i with
  | zero => exact ⟨hx₀, hx₀_ne⟩
  | succ i ih =>
    rw [stationaryProfile_succ_apply]
    exact ⟨stationaryMap_mem_Ioo hB ⟨by norm_num, by norm_num⟩ ih.1,
      stationaryMap_unbiased_ne_zero hB ih.2⟩
private lemma unbiasedPotential_div_pow_spec {B x₀ : ℝ} (hB : 1 < B) (hx₀ : x₀ ∈ Ioo (-1) 1)
    (hx₀_ne : x₀ ≠ 0) :
    let lam := (B - 1) / (B + 1)
    let U : ℕ → ℝ := fun i ↦ unbiasedPotential (stationaryProfile 0 B x₀ i) / lam ^ i
    StrictAnti U ∧ (∀ i, 0 < U i) ∧ ∃ c > 0, ∀ i, c ≤ U i := by
  set lam := (B - 1) / (B + 1); have hlam_eq : lam = (B - 1) / (B + 1) := rfl
  have hlam := (decayRate_unbiased_mem_Ioo hB).1; have hlam1 := (decayRate_unbiased_mem_Ioo hB).2
  set U : ℕ → ℝ := fun i ↦ unbiasedPotential (stationaryProfile 0 B x₀ i) / lam ^ i
  have hU_pos : ∀ i, 0 < U i := fun i ↦ by
    obtain ⟨hi_mem, hi_ne⟩ := unbiasedProfile_mem_Ioo hB hx₀ hx₀_ne i
    have h1y : 0 < 1 - stationaryProfile 0 B x₀ i ^ 2 := by nlinarith [hi_mem.1, hi_mem.2]
    dsimp [U]; rw [unbiasedPotential_def]; positivity
  have hU_step : ∀ i, U (i + 1) =
      ((B ^ 2 - 1) / (B ^ 2 - stationaryProfile 0 B x₀ (i + 1) ^ 2)) * U i := fun i ↦ by
    obtain ⟨hi_mem, hi_ne⟩ := unbiasedProfile_mem_Ioo hB hx₀ hx₀_ne i
    dsimp [U]; rw [stationaryProfile_succ_apply, unbiasedPotential_stationaryMap hB hi_mem hi_ne,
      show (B - 1) / (B + 1) = lam from rfl, pow_succ' lam i, mul_assoc lam,
      mul_div_mul_left _ _ hlam.ne', mul_div_assoc]
  have hU_anti : StrictAnti U := strictAnti_nat_of_succ_lt fun i ↦ by
    rw [hU_step i]; obtain ⟨hi1_mem, _⟩ := unbiasedProfile_mem_Ioo hB hx₀ hx₀_ne (i + 1)
    have hy1 : stationaryProfile 0 B x₀ (i + 1) ^ 2 < 1 := by nlinarith [hi1_mem.1, hi1_mem.2]
    exact mul_lt_of_lt_one_left (hU_pos i) ((div_lt_one (by nlinarith)).mpr (by linarith))
  have hB2_gt : 0 < B ^ 2 - 1 := by nlinarith
  have hlog_step : ∀ k, Real.log (U k) - Real.log (U (k + 1)) ≤
      (2 * U 0 / (B ^ 2 - 1)) * lam ^ (k + 1) := fun k ↦ by
    obtain ⟨hk1_mem, hk1_ne⟩ := unbiasedProfile_mem_Ioo hB hx₀ hx₀_ne (k + 1)
    have hUk := hU_pos k; have hUk1 := hU_pos (k + 1)
    have hratio : U k / U (k + 1) =
        1 + (1 - stationaryProfile 0 B x₀ (k + 1) ^ 2) / (B ^ 2 - 1) := by
      rw [hU_step k]
      have hB2y : B ^ 2 - stationaryProfile 0 B x₀ (k + 1) ^ 2 ≠ 0 := by
        have : stationaryProfile 0 B x₀ (k + 1) ^ 2 < 1 := by nlinarith [hk1_mem.1, hk1_mem.2]
        nlinarith
      field_simp [hUk.ne', hB2_gt.ne', hB2y]; ring
    rw [← Real.log_div hUk.ne' hUk1.ne', hratio]
    have hle1 := Real.log_le_sub_one_of_pos ((div_pos hUk hUk1).trans_eq hratio)
    have h1y_le : 1 - stationaryProfile 0 B x₀ (k + 1) ^ 2 ≤ 2 * U 0 * lam ^ (k + 1) := by
      have hUk1_le : U (k + 1) ≤ U 0 := hU_anti.antitone (Nat.zero_le _)
      have hy2_le : stationaryProfile 0 B x₀ (k + 1) ^ 2 ≤ 1 := by nlinarith [hk1_mem.1, hk1_mem.2]
      have hlam_k : lam ^ (k + 1) ≠ 0 := (pow_pos hlam (k + 1)).ne'
      have heq : 1 - stationaryProfile 0 B x₀ (k + 1) ^ 2 =
          2 * stationaryProfile 0 B x₀ (k + 1) ^ 2 * lam ^ (k + 1) * U (k + 1) := by
        dsimp [U]; rw [unbiasedPotential_def]; field_simp [hk1_ne, hlam_k]
      rw [heq]; calc _ ≤ 2 * 1 * lam ^ (k + 1) * U 0 := by gcongr
        _ = 2 * U 0 * lam ^ (k + 1) := by ring
    calc Real.log (1 + (1 - stationaryProfile 0 B x₀ (k + 1) ^ 2) / (B ^ 2 - 1))
        ≤ (1 - stationaryProfile 0 B x₀ (k + 1) ^ 2) / (B ^ 2 - 1) := by linarith
      _ ≤ (2 * U 0 * lam ^ (k + 1)) / (B ^ 2 - 1) := by gcongr
      _ = (2 * U 0 / (B ^ 2 - 1)) * lam ^ (k + 1) := by ring
  let C := (2 * U 0 / (B ^ 2 - 1)) * (lam / (1 - lam))
  refine ⟨hU_anti, hU_pos, U 0 * Real.exp (-C), mul_pos (hU_pos 0) (Real.exp_pos _), fun i ↦ ?_⟩
  have hsum_le : ∑ k ∈ Finset.range i, (Real.log (U k) - Real.log (U (k + 1))) ≤ C := by
    calc _ ≤ ∑ k ∈ Finset.range i, (2 * U 0 / (B ^ 2 - 1)) * lam ^ (k + 1) :=
          Finset.sum_le_sum fun k _ ↦ hlog_step k
      _ = (2 * U 0 / (B ^ 2 - 1)) * lam * ∑ k ∈ Finset.range i, lam ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring
      _ ≤ (2 * U 0 / (B ^ 2 - 1)) * lam * (1 - lam)⁻¹ := by
          gcongr
          · exact mul_nonneg (div_nonneg (mul_nonneg two_pos.le (hU_pos 0).le) hB2_gt.le) hlam.le
          · rw [geom_sum_eq hlam1.ne]
            calc (lam ^ i - 1) / (lam - 1) = (1 - lam ^ i) / (1 - lam) := by
                  rw [← neg_div_neg_eq]; ring_nf
              _ ≤ 1 / (1 - lam) := by gcongr; linarith [pow_pos hlam i]
              _ = (1 - lam)⁻¹ := one_div _
      _ = C := by dsimp [C]; ring
  rw [Finset.sum_range_sub' (fun k ↦ Real.log (U k)) i] at hsum_le
  have hexp := Real.exp_le_exp.mpr (show Real.log (U 0) - C ≤ Real.log (U i) by linarith)
  rwa [Real.exp_sub, Real.exp_log (hU_pos 0), Real.exp_log (hU_pos i), div_eq_mul_inv,
    ← Real.exp_neg] at hexp
/-- True discrete tail-amplitude constant `A(B, x₀)` defined as the limit of
`(1 - |x_i|) / ((B - 1) / (B + 1))^i` as `i → ∞`. -/
def trueTailAmplitude (B x₀ : ℝ) : ℝ :=
  limUnder atTop (fun i : ℕ ↦ (1 - |stationaryProfile 0 B x₀ i|) / ((B - 1) / (B + 1)) ^ i)
/-- Explicit formula for `ODE.trueTailAmplitude`. -/
theorem trueTailAmplitude_def (B x₀ : ℝ) : trueTailAmplitude B x₀ =
    limUnder atTop (fun i : ℕ ↦ (1 - |stationaryProfile 0 B x₀ i|) / ((B - 1) / (B + 1)) ^ i) :=
  rfl
private lemma unbiased_tail_limit_aux {B x₀ : ℝ} (hB : 1 < B) (hx₀ : x₀ ∈ Ioo (-1) 1)
    (hx₀_ne : x₀ ≠ 0) : ∃ L : ℝ, 0 < L ∧ L < (1 - x₀ ^ 2) / (2 * x₀ ^ 2) ∧
      Tendsto (fun i : ℕ ↦ (1 - |stationaryProfile 0 B x₀ i|) / ((B - 1) / (B + 1)) ^ i)
        atTop (𝓝 L) := by
  obtain ⟨hU_anti, _, c, hc_pos, hc_le⟩ := unbiasedPotential_div_pow_spec hB hx₀ hx₀_ne
  set lam := (B - 1) / (B + 1)
  set U : ℕ → ℝ := fun i ↦ unbiasedPotential (stationaryProfile 0 B x₀ i) / lam ^ i
  have hU_tend : Tendsto U atTop (𝓝 (⨅ i, U i)) :=
    tendsto_atTop_ciInf hU_anti.antitone ⟨c, by rintro _ ⟨i, rfl⟩; exact hc_le i⟩
  set L := ⨅ i, U i; have hL_pos : 0 < L := hc_pos.trans_le (le_ciInf hc_le)
  have hL_lt : L < (1 - x₀ ^ 2) / (2 * x₀ ^ 2) := by
    have hL_le1 : L ≤ U 1 := ciInf_le ⟨c, by rintro _ ⟨i, rfl⟩; exact hc_le i⟩ 1
    have h1_lt0 : U 1 < U 0 := hU_anti zero_lt_one
    have hU0 : U 0 = (1 - x₀ ^ 2) / (2 * x₀ ^ 2) := by dsimp [U]; simp [unbiasedPotential_def]
    linarith
  have h0_mem : (0 : ℝ) ∈ Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
  have habs_tend : Tendsto (fun i ↦ |stationaryProfile 0 B x₀ i|) atTop (𝓝 1) := by
    rcases lt_or_gt_of_ne hx₀_ne with hneg | hpos
    · simpa using (tendsto_stationaryProfile_neg_one hB h0_mem hx₀ (by simpa)).abs
    · simpa using (tendsto_stationaryProfile_one hB h0_mem hx₀ (by simpa)).abs
  have hfac_tend : Tendsto
      (fun i ↦ 2 * stationaryProfile 0 B x₀ i ^ 2 / (1 + |stationaryProfile 0 B x₀ i|))
      atTop (𝓝 1) := by
    have hsq : Tendsto (fun i ↦ stationaryProfile 0 B x₀ i ^ 2) atTop (𝓝 1) := by
      simpa using (habs_tend.pow 2).congr fun i ↦ sq_abs _
    have hq := (hsq.const_mul 2).div ((tendsto_const_nhds (x := (1 : ℝ))).add habs_tend)
      (by norm_num)
    norm_num at hq; exact hq
  have hprod : Tendsto
      (fun i ↦ 2 * stationaryProfile 0 B x₀ i ^ 2 / (1 + |stationaryProfile 0 B x₀ i|) * U i)
      atTop (𝓝 L) := by simpa using hfac_tend.mul hU_tend
  refine ⟨L, hL_pos, hL_lt, hprod.congr fun i ↦ ?_⟩
  obtain ⟨_, hi_ne⟩ := unbiasedProfile_mem_Ioo hB hx₀ hx₀_ne i
  have hlam : 0 < lam := (decayRate_unbiased_mem_Ioo hB).1
  have h1a : 1 + |stationaryProfile 0 B x₀ i| ≠ 0 :=
    (by linarith [abs_nonneg (stationaryProfile 0 B x₀ i)] :
      0 < 1 + |stationaryProfile 0 B x₀ i|).ne'
  dsimp [U]; rw [unbiasedPotential_def, show 1 - stationaryProfile 0 B x₀ i ^ 2 =
      (1 - |stationaryProfile 0 B x₀ i|) * (1 + |stationaryProfile 0 B x₀ i|) by
    rw [← sq_abs (stationaryProfile 0 B x₀ i)]; ring]
  field_simp [hi_ne, h1a, (pow_pos hlam i).ne']
/-- Convergence of `(1 - |x_i|) / ((B - 1) / (B + 1))^i` to `ODE.trueTailAmplitude B x₀`. -/
theorem tendsto_one_sub_abs_div_pow_trueTailAmplitude {B x₀ : ℝ} (hB : 1 < B)
    (hx₀ : x₀ ∈ Ioo (-1) 1) (hx₀_ne : x₀ ≠ 0) :
    Tendsto (fun i : ℕ ↦ (1 - |stationaryProfile 0 B x₀ i|) / ((B - 1) / (B + 1)) ^ i)
      atTop (𝓝 (trueTailAmplitude B x₀)) := by
  obtain ⟨L, _, _, hL⟩ := unbiased_tail_limit_aux hB hx₀ hx₀_ne
  rwa [trueTailAmplitude_def, hL.limUnder_eq]
/-- Strict positivity of `ODE.trueTailAmplitude B x₀` for `1 < B`, `x₀ ∈ (-1, 1)`, and `x₀ ≠ 0`. -/
theorem trueTailAmplitude_pos {B x₀ : ℝ} (hB : 1 < B) (hx₀ : x₀ ∈ Ioo (-1) 1)
    (hx₀_ne : x₀ ≠ 0) : 0 < trueTailAmplitude B x₀ := by
  obtain ⟨L, hL_pos, _, hL⟩ := unbiased_tail_limit_aux hB hx₀ hx₀_ne
  rwa [trueTailAmplitude_def, hL.limUnder_eq]
/-- Strict upper bound `trueTailAmplitude B x₀ < (1 - x₀^2) / (2 * x₀^2)` for `1 < B`,
`x₀ ∈ (-1, 1)`, and `x₀ ≠ 0`. -/
theorem trueTailAmplitude_lt {B x₀ : ℝ} (hB : 1 < B) (hx₀ : x₀ ∈ Ioo (-1) 1) (hx₀_ne : x₀ ≠ 0) :
    trueTailAmplitude B x₀ < (1 - x₀ ^ 2) / (2 * x₀ ^ 2) := by
  obtain ⟨L, _, hL_lt, hL⟩ := unbiased_tail_limit_aux hB hx₀ hx₀_ne
  rwa [trueTailAmplitude_def, hL.limUnder_eq]
/-- True discrete tail-fitted penetration depth `Δi_true`. -/
def truePenetrationDepth (B x₀ : ℝ) : ℝ :=
  -Real.log (trueTailAmplitude B x₀ / (1 - |x₀|)) / Real.log ((B - 1) / (B + 1))
/-- Explicit formula for `ODE.truePenetrationDepth`. -/
theorem truePenetrationDepth_def (B x₀ : ℝ) : truePenetrationDepth B x₀ =
    -Real.log (trueTailAmplitude B x₀ / (1 - |x₀|)) / Real.log ((B - 1) / (B + 1)) := rfl
/-- Exact tail-fitting property of `ODE.truePenetrationDepth`:
`(1 - |x_i|) / ((1 - |x₀|) * ((B - 1) / (B + 1))^(i - Δi_true)) → 1` as `i → ∞`. -/
theorem tendsto_stationaryProfile_tail_fit {B x₀ : ℝ} (hB : 1 < B) (hx₀ : x₀ ∈ Ioo (-1) 1)
    (hx₀_ne : x₀ ≠ 0) :
    Tendsto (fun i : ℕ ↦ (1 - |stationaryProfile 0 B x₀ i|) /
        ((1 - |x₀|) * ((B - 1) / (B + 1)) ^ ((i : ℝ) - truePenetrationDepth B x₀)))
      atTop (𝓝 1) := by
  set lam := (B - 1) / (B + 1); have hlam_eq : (B - 1) / (B + 1) = lam := rfl
  have hlam : 0 < lam := (decayRate_unbiased_mem_Ioo hB).1
  have hlog_ne : Real.log lam ≠ 0 := (log_decayRate_unbiased_neg hB).ne
  have hA_pos := trueTailAmplitude_pos hB hx₀ hx₀_ne
  have h1x_pos : 0 < 1 - |x₀| := sub_pos.mpr (abs_lt.mpr hx₀)
  have hpow : lam ^ (-truePenetrationDepth B x₀) = trueTailAmplitude B x₀ / (1 - |x₀|) := by
    rw [truePenetrationDepth_def, Real.rpow_def_of_pos hlam,
      show Real.log lam * -(-Real.log (trueTailAmplitude B x₀ / (1 - |x₀|)) / Real.log lam) =
        Real.log (trueTailAmplitude B x₀ / (1 - |x₀|)) by field_simp [hlog_ne],
      Real.exp_log (div_pos hA_pos h1x_pos)]
  have htend := (tendsto_one_sub_abs_div_pow_trueTailAmplitude hB hx₀ hx₀_ne).div_const
    (trueTailAmplitude B x₀)
  rw [div_self hA_pos.ne'] at htend
  refine htend.congr fun i ↦ ?_
  rw [sub_eq_add_neg (i : ℝ), Real.rpow_add hlam, Real.rpow_natCast, hpow, hlam_eq]
  field_simp [h1x_pos.ne', hA_pos.ne', (pow_pos hlam i).ne']
/-- Exact bound direction between the true and approximate penetration depths: for every `1 < B`,
`x₀ ∈ (-1, 1)`, and `x₀ ≠ 0`, `truePenetrationDepth B x₀ < approxPenetrationDepth B x₀`. -/
theorem truePenetrationDepth_lt_approxPenetrationDepth {B x₀ : ℝ} (hB : 1 < B)
    (hx₀ : x₀ ∈ Ioo (-1) 1) (hx₀_ne : x₀ ≠ 0) :
    truePenetrationDepth B x₀ < approxPenetrationDepth B x₀ := by
  have hA_pos := trueTailAmplitude_pos hB hx₀ hx₀_ne
  have h1x_pos : 0 < 1 - |x₀| := sub_pos.mpr (abs_lt.mpr hx₀)
  have hratio_lt : trueTailAmplitude B x₀ / (1 - |x₀|) < (1 + |x₀|) / (2 * x₀ ^ 2) := by
    rw [← show (1 - x₀ ^ 2) / (2 * x₀ ^ 2) / (1 - |x₀|) = (1 + |x₀|) / (2 * x₀ ^ 2) by
      have hsq := sq_abs x₀; field_simp [hx₀_ne, h1x_pos.ne']; rw [← hsq]; ring]
    exact div_lt_div_of_pos_right (trueTailAmplitude_lt hB hx₀ hx₀_ne) h1x_pos
  rw [truePenetrationDepth_def, approxPenetrationDepth_def, ← show -Real.log ((1 + |x₀|) /
      (2 * x₀ ^ 2)) = Real.log (2 * x₀ ^ 2 / (1 + |x₀|)) by rw [← Real.log_inv, inv_div],
    neg_div, neg_div, ← div_neg, ← div_neg]
  exact div_lt_div_of_pos_right (Real.log_lt_log (div_pos hA_pos h1x_pos) hratio_lt)
    (neg_pos.mpr (log_decayRate_unbiased_neg hB))
/-- Figure-3 Region-2 benchmark (`α = 1`, `β = 2`, `B = 3`, `φ = 0`, `x₀ = 1 / 5`) demonstrating
that `ODE.approxPenetrationDepth` strictly exceeds `ODE.truePenetrationDepth`. -/
theorem penetrationDepth_bound_direction_discrepancy :
    let α : ℝ := 1; let β : ℝ := 2; let B : ℝ := 2 * β - 1; let φ : ℝ := 0; let x₀ : ℝ := 1 / 5
    0 < α ∧ 1 < β ∧ |φ| < pathwayCriticalBias β ∧ x₀ ∈ Ioo 0 1 ∧
      1 < B ∧ truePenetrationDepth B x₀ < approxPenetrationDepth B x₀ := by
  refine ⟨by norm_num, by norm_num, ?_, ⟨by norm_num, by norm_num⟩, by norm_num,
    truePenetrationDepth_lt_approxPenetrationDepth (by norm_num) ⟨by norm_num, by norm_num⟩
      (by norm_num)⟩
  rw [pathwayCriticalBias_def]; norm_num

end Papers.arxiv_2604_15716

end
