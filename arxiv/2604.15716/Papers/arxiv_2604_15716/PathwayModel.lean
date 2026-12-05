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

public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Pathway Cascade Kinetics and Uniform Steady-State Bifurcations

Oriented Michaelis–Menten reaction-chain ODE kinetics on `[-1, 1]`, finite `N`-stage cascade
dynamics, and uniform steady-state transcritical bifurcations across Regions 1–3 for Jayathilaka
and Flegg, *Mathematical modeling of biochemical signal propagation in many-stage enzymatic
pathways* (`arXiv:2604.15716v1`).

## Main declarations

- Edge kinetics and regularity: `pathwayEdgeRate`, `pathwayEdgeRate_def`,
  `abs_lt_two_mul_sub_one_of_mem_Icc`, `pathway_denom_add_pos_of_abs_lt`,
  `pathway_denom_sub_pos_of_abs_lt`, `pathway_denom_add_pos`, `pathway_denom_sub_pos`,
  `pathwayEdgeRate_at_one`, `pathwayEdgeRate_at_one_of_ne_zero`,
  `pathwayEdgeRate_at_one_nonpos`, `pathwayEdgeRate_at_neg_one`,
  `pathwayEdgeRate_at_neg_one_of_ne_zero`, `pathwayEdgeRate_at_neg_one_nonneg`,
  `pathwayEdgeRate_one_one`, `pathwayEdgeRate_neg_one_neg_one`, `pathwayEdgeRate_neg`,
  `pathwayEdgeRate_mul_alpha`, `pathwayEdgeRate_zero_alpha`,
  `pathwayEdgeRate_eq_zero_iff`, `hasDerivAt_pathwayEdgeRate_upstream`,
  `monotone_pathwayEdgeRate_upstream`, `strictMono_pathwayEdgeRate_upstream`,
  `hasDerivAt_pathwayEdgeRate_bias`, `monotone_pathwayEdgeRate_bias`,
  `hasDerivAt_pathwayEdgeRate_state`, `deriv_pathwayEdgeRate_state_neg`,
  `deriv_pathwayEdgeRate_state_nonpos`, `strictAntiOn_pathwayEdgeRate_state`,
  `antitoneOn_pathwayEdgeRate_state`, `contDiffOn_pathwayEdgeRate`,
  `continuousOn_pathwayEdgeRate`, `exists_lipschitzOnWith_pathwayEdgeRate`.
- Finite `N`-node ODE cascade: `pathwayUpstream`, `pathwayUpstream_def`,
  `pathwayUpstream_zero`, `pathwayUpstream_succ`, `pathwayUpstream_neg`,
  `pathwayUpstream_mem_Icc`, `IsPathwayCascadeSolution`, `isPathwayCascadeSolution_def`,
  `isPathwayCascadeSolution_iff`, `IsPathwayCascadeSolution.continuousOn_coord`,
  `mem_Icc_of_isPathwayCascadeSolution`, `le_of_isPathwayCascadeSolution`,
  `eq_of_isPathwayCascadeSolution`, `exists_isPathwayCascadeSolution_const_input`,
  `contDiffOn_of_isPathwayCascadeSolution`, `isPathwayCascadeSolution_neg_iff`,
  `isPathwayCascadeSolution_comp_mul`.
- Uniform steady states and transcritical bifurcations: `uniformPathwayRate`,
  `uniformPathwayRate_def`, `pathwayEdgeRate_self_eq_uniformPathwayRate`,
  `pathwayEdgeRate_self_eq_uniformPathwayRate_of_abs_lt`,
  `pathwayEdgeRate_self_eq_uniformPathwayRate_of_mem_Icc`, `pathwayCriticalBias`,
  `pathwayCriticalBias_def`, `pathwayCriticalBias_pos`, `pathwayCriticalBias_lt_one`,
  `pathwaySeparatrix`, `pathwaySeparatrix_def`, `pathwaySeparatrix_zero`,
  `pathwaySeparatrix_neg`, `pathwaySeparatrix_criticalBias`,
  `pathwaySeparatrix_neg_criticalBias`, `uniformPathwayRate_one`,
  `uniformPathwayRate_neg_one`, `uniformPathwayRate_separatrix`,
  `uniformPathwayRate_neg`, `uniformPathwayRate_mul_alpha`,
  `uniformPathwayRate_eq_zero_iff`, `uniformPathwayRate_pos_iff_of_mem_Ioo`,
  `uniformPathwayRate_neg_iff_of_mem_Ioo`, `pathwaySeparatrix_mem_Ioo_iff`,
  `hasDerivAt_uniformPathwayRate_one`, `deriv_uniformPathwayRate_one_neg_iff`,
  `deriv_uniformPathwayRate_one_eq_zero_iff`, `deriv_uniformPathwayRate_one_pos_iff`,
  `hasDerivAt_uniformPathwayRate_neg_one`, `deriv_uniformPathwayRate_neg_one_neg_iff`,
  `deriv_uniformPathwayRate_neg_one_eq_zero_iff`,
  `deriv_uniformPathwayRate_neg_one_pos_iff`, `hasDerivAt_uniformPathwayRate_separatrix`,
  `deriv_uniformPathwayRate_separatrix_pos_iff`,
  `deriv_uniformPathwayRate_separatrix_eq_zero_iff`,
  `deriv_uniformPathwayRate_separatrix_neg_iff`, `exists_uniformPathwayRate_solution`,
  `tendsto_neg_one_of_uniformPathwayRate_region_one`,
  `tendsto_one_of_uniformPathwayRate_region_three`,
  `tendsto_neg_one_of_uniformPathwayRate_below_separatrix`,
  `eq_pathwaySeparatrix_of_uniformPathwayRate`,
  `tendsto_one_of_uniformPathwayRate_above_separatrix`.

## Source correspondence

- Section 2.1 (`Mathematical model`, `Main_v1.tex` lines 126–142), Eq. `\label{node_general}`
  (line 139), and Section 2.3 Eq. `\label{node_initial}` (line 184):
  `pathwayEdgeRate`, `pathwayUpstream`, `IsPathwayCascadeSolution`,
  `mem_Icc_of_isPathwayCascadeSolution`, `le_of_isPathwayCascadeSolution`,
  `eq_of_isPathwayCascadeSolution`, `exists_isPathwayCascadeSolution_const_input`,
  `isPathwayCascadeSolution_neg_iff`, `isPathwayCascadeSolution_comp_mul`.
- Section 2.2 (`\label{sec:steadystate}`, `Main_v1.tex` lines 144–173), Eq. `\label{USS_ODE}`
  (line 152), candidate equilibria (line 157), critical bias threshold (line 161), and
  Regions 1–3 (`\label{fig:pplane}`, lines 164–172):
  `uniformPathwayRate`, `pathwayEdgeRate_self_eq_uniformPathwayRate`,
  `pathwayCriticalBias`, `pathwaySeparatrix`, `uniformPathwayRate_eq_zero_iff`,
  `pathwaySeparatrix_mem_Ioo_iff`, `hasDerivAt_uniformPathwayRate_one`,
  `hasDerivAt_uniformPathwayRate_neg_one`, `hasDerivAt_uniformPathwayRate_separatrix`,
  `exists_uniformPathwayRate_solution`,
  `tendsto_neg_one_of_uniformPathwayRate_region_one`,
  `tendsto_one_of_uniformPathwayRate_region_three`,
  `tendsto_neg_one_of_uniformPathwayRate_below_separatrix`,
  `eq_pathwaySeparatrix_of_uniformPathwayRate`,
  `tendsto_one_of_uniformPathwayRate_above_separatrix`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2604_15716

private lemma hasDerivAt_neg_fun {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ -f s) (-f') t :=
  ((hf.const_mul (-1)).congr_of_eventuallyEq (.of_forall fun _ ↦ by ring)).congr_deriv (by ring)

/-! ### 1. Edge Kinetics (`pathwayEdgeRate`) -/

/-- Reparameterized Michaelis–Menten transition rate `f(u, x)` on `[-1, 1]` for a downstream
pathway node `x` driven by upstream state `u`, interaction timescale `α`, saturation parameter `β`,
and activation-inactivation bias `φ`. -/
def pathwayEdgeRate (α β φ u x : ℝ) : ℝ :=
  (1 + φ) / 4 * (1 + u) * (α * β * (1 - x) / (2 * β - (1 + x))) -
    (1 - φ) / 4 * (1 - u) * (α * β * (1 + x) / (2 * β - (1 - x)))

/-- Explicit formula for `ODE.pathwayEdgeRate`. -/
theorem pathwayEdgeRate_def (α β φ u x : ℝ) :
    pathwayEdgeRate α β φ u x =
      (1 + φ) / 4 * (1 + u) * (α * β * (1 - x) / (2 * β - (1 + x))) -
        (1 - φ) / 4 * (1 - u) * (α * β * (1 + x) / (2 * β - (1 - x))) :=
  rfl

/-- Every state `x ∈ [-1, 1]` satisfies `|x| < 2 * β - 1` whenever `1 < β`. -/
theorem abs_lt_two_mul_sub_one_of_mem_Icc {β x : ℝ} (hβ : 1 < β) (hx : x ∈ Icc (-1) 1) :
    |x| < 2 * β - 1 :=
  abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Positivity of the activation denominator `2 * β - (1 + x)` when `|x| < 2 * β - 1`. -/
theorem pathway_denom_add_pos_of_abs_lt {β x : ℝ} (hx : |x| < 2 * β - 1) :
    0 < 2 * β - (1 + x) := by linarith [(abs_lt.mp hx).2]

/-- Positivity of the inactivation denominator `2 * β - (1 - x)` when `|x| < 2 * β - 1`. -/
theorem pathway_denom_sub_pos_of_abs_lt {β x : ℝ} (hx : |x| < 2 * β - 1) :
    0 < 2 * β - (1 - x) := by linarith [(abs_lt.mp hx).1]

/-- Positivity of `2 * β - (1 + x)` on `[-1, 1]` for `1 < β`. -/
theorem pathway_denom_add_pos {β x : ℝ} (hβ : 1 < β) (hx : x ∈ Icc (-1) 1) :
    0 < 2 * β - (1 + x) :=
  pathway_denom_add_pos_of_abs_lt (abs_lt_two_mul_sub_one_of_mem_Icc hβ hx)

/-- Positivity of `2 * β - (1 - x)` on `[-1, 1]` for `1 < β`. -/
theorem pathway_denom_sub_pos {β x : ℝ} (hβ : 1 < β) (hx : x ∈ Icc (-1) 1) :
    0 < 2 * β - (1 - x) :=
  pathway_denom_sub_pos_of_abs_lt (abs_lt_two_mul_sub_one_of_mem_Icc hβ hx)

/-- Exact value of `ODE.pathwayEdgeRate` at the upper saturation boundary `x = 1`. -/
theorem pathwayEdgeRate_at_one (α β φ u : ℝ) :
    pathwayEdgeRate α β φ u 1 = -(1 - φ) / 4 * (1 - u) * (α * β * 2 / (2 * β)) := by
  rw [pathwayEdgeRate_def]; ring

/-- Simplified value of `ODE.pathwayEdgeRate` at `x = 1` when `β ≠ 0`. -/
theorem pathwayEdgeRate_at_one_of_ne_zero {β : ℝ} (hβ : β ≠ 0) (α φ u : ℝ) :
    pathwayEdgeRate α β φ u 1 = -(1 - φ) * (1 - u) * α / 4 := by
  rw [pathwayEdgeRate_at_one]; field_simp

/-- At the upper boundary `x = 1`, `ODE.pathwayEdgeRate` points inward (`≤ 0`) for nonnegative `α`,
positive `β`, and `φ, u ∈ [-1, 1]`. -/
theorem pathwayEdgeRate_at_one_nonpos {α β φ u : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hφ : φ ∈ Icc (-1) 1) (hu : u ∈ Icc (-1) 1) :
    pathwayEdgeRate α β φ u 1 ≤ 0 := by
  rw [pathwayEdgeRate_at_one_of_ne_zero hβ.ne']
  have h1 : 0 ≤ (1 - φ) * (1 - u) * α / 4 := by
    have : 0 ≤ 1 - φ := sub_nonneg.mpr hφ.2
    have : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    positivity
  linarith

/-- Exact value of `ODE.pathwayEdgeRate` at the lower saturation boundary `x = -1`. -/
theorem pathwayEdgeRate_at_neg_one (α β φ u : ℝ) :
    pathwayEdgeRate α β φ u (-1) = (1 + φ) / 4 * (1 + u) * (α * β * 2 / (2 * β)) := by
  rw [pathwayEdgeRate_def]; ring

/-- Simplified value of `ODE.pathwayEdgeRate` at `x = -1` when `β ≠ 0`. -/
theorem pathwayEdgeRate_at_neg_one_of_ne_zero {β : ℝ} (hβ : β ≠ 0) (α φ u : ℝ) :
    pathwayEdgeRate α β φ u (-1) = (1 + φ) * (1 + u) * α / 4 := by
  rw [pathwayEdgeRate_at_neg_one]; field_simp

/-- At the lower boundary `x = -1`, `ODE.pathwayEdgeRate` points inward (`≥ 0`) for nonnegative `α`,
positive `β`, and `φ, u ∈ [-1, 1]`. -/
theorem pathwayEdgeRate_at_neg_one_nonneg {α β φ u : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hφ : φ ∈ Icc (-1) 1) (hu : u ∈ Icc (-1) 1) :
    0 ≤ pathwayEdgeRate α β φ u (-1) := by
  rw [pathwayEdgeRate_at_neg_one_of_ne_zero hβ.ne']
  have : 0 ≤ 1 + φ := by linarith [hφ.1]
  have : 0 ≤ 1 + u := by linarith [hu.1]
  positivity

@[simp, grind =]
theorem pathwayEdgeRate_one_one (α β φ : ℝ) : pathwayEdgeRate α β φ 1 1 = 0 := by
  rw [pathwayEdgeRate_def]; ring

@[simp, grind =]
theorem pathwayEdgeRate_neg_one_neg_one (α β φ : ℝ) : pathwayEdgeRate α β φ (-1) (-1) = 0 := by
  rw [pathwayEdgeRate_def]; ring

/-- Activation-inactivation reflection symmetry of `ODE.pathwayEdgeRate`. -/
@[simp, grind =]
theorem pathwayEdgeRate_neg (α β φ u x : ℝ) :
    pathwayEdgeRate α β (-φ) (-u) (-x) = -pathwayEdgeRate α β φ u x := by
  rw [pathwayEdgeRate_def, pathwayEdgeRate_def]
  have h1 : 2 * β - (1 + -x) = 2 * β - (1 - x) := by ring
  have h2 : 2 * β - (1 - -x) = 2 * β - (1 + x) := by ring
  rw [h1, h2]; ring

/-- Exact linear scaling of `ODE.pathwayEdgeRate` in the catalytic timescale parameter `α`. -/
@[simp, grind =]
theorem pathwayEdgeRate_mul_alpha (κ α β φ u x : ℝ) :
    pathwayEdgeRate (κ * α) β φ u x = κ * pathwayEdgeRate α β φ u x := by
  rw [pathwayEdgeRate_def, pathwayEdgeRate_def]; ring

@[simp, grind =]
theorem pathwayEdgeRate_zero_alpha (β φ u x : ℝ) : pathwayEdgeRate 0 β φ u x = 0 := by
  simpa using pathwayEdgeRate_mul_alpha 0 1 β φ u x

/-- Zero-balance algebraic criterion for `ODE.pathwayEdgeRate`: for `0 < α`, `1 < β`, and
`|x| < 2 * β - 1`, the transition rate vanishes if and only if activation and inactivation fluxes
balance after clearing denominators. -/
theorem pathwayEdgeRate_eq_zero_iff {α β φ u x : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (hx : |x| < 2 * β - 1) :
    pathwayEdgeRate α β φ u x = 0 ↔
      (1 + φ) * (2 * β - 1 + x) * (1 + u) * (1 - x) =
        (1 - φ) * (2 * β - 1 - x) * (1 - u) * (1 + x) := by
  have hd1 : 0 < 2 * β - (1 + x) := pathway_denom_add_pos_of_abs_lt hx
  have hd2 : 0 < 2 * β - (1 - x) := pathway_denom_sub_pos_of_abs_lt hx
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hkey : 4 * (2 * β - (1 + x)) * (2 * β - (1 - x)) * pathwayEdgeRate α β φ u x =
      α * β * ((1 + φ) * (2 * β - 1 + x) * (1 + u) * (1 - x) -
        (1 - φ) * (2 * β - 1 - x) * (1 - u) * (1 + x)) := by
    rw [pathwayEdgeRate_def]; field_simp; ring
  have hc1 : 0 < 4 * (2 * β - (1 + x)) * (2 * β - (1 - x)) := by positivity
  have hc2 : 0 < α * β := mul_pos hα hβ0
  constructor <;> intro h
  · have hz : α * β * ((1 + φ) * (2 * β - 1 + x) * (1 + u) * (1 - x) -
        (1 - φ) * (2 * β - 1 - x) * (1 - u) * (1 + x)) = 0 := by rw [← hkey, h, mul_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc2.ne')
  · have hz : 4 * (2 * β - (1 + x)) * (2 * β - (1 - x)) * pathwayEdgeRate α β φ u x = 0 := by
      rw [hkey, sub_eq_zero.mpr h, mul_zero]
    exact (mul_eq_zero.mp hz).resolve_left hc1.ne'

/-- Partial derivative of `ODE.pathwayEdgeRate` with respect to the upstream node state `u`. -/
theorem hasDerivAt_pathwayEdgeRate_upstream (α β φ u x : ℝ) :
    HasDerivAt (fun w ↦ pathwayEdgeRate α β φ w x)
      ((1 + φ) / 4 * (α * β * (1 - x) / (2 * β - (1 + x))) +
        (1 - φ) / 4 * (α * β * (1 + x) / (2 * β - (1 - x)))) u := by
  have h1 : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 u := by
    simpa using (hasDerivAt_id u).const_add 1
  have h2 : HasDerivAt (fun w : ℝ ↦ 1 - w) (-1) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
  have hd := ((h1.const_mul ((1 + φ) / 4)).mul_const
      (α * β * (1 - x) / (2 * β - (1 + x)))).sub
    ((h2.const_mul ((1 - φ) / 4)).mul_const (α * β * (1 + x) / (2 * β - (1 - x))))
  exact (hd.congr_of_eventuallyEq
    (.of_forall fun w ↦ (pathwayEdgeRate_def α β φ w x).symm)).congr_deriv (by ring)

/-- `ODE.pathwayEdgeRate` is monotone in the upstream input `u` for `0 ≤ α`, `1 < β`, and
`φ, x ∈ [-1, 1]`. -/
theorem monotone_pathwayEdgeRate_upstream {α β φ x : ℝ} (hα : 0 ≤ α) (hβ : 1 < β)
    (hφ : φ ∈ Icc (-1) 1) (hx : x ∈ Icc (-1) 1) :
    Monotone (fun u ↦ pathwayEdgeRate α β φ u x) := by
  have hd1 : 0 < 2 * β - (1 + x) := pathway_denom_add_pos hβ hx
  have hd2 : 0 < 2 * β - (1 - x) := pathway_denom_sub_pos hβ hx
  have hβ0 : 0 ≤ β := (zero_lt_one.trans hβ).le
  refine monotone_of_deriv_nonneg
    (fun u ↦ (hasDerivAt_pathwayEdgeRate_upstream α β φ u x).differentiableAt) fun u ↦ ?_
  rw [(hasDerivAt_pathwayEdgeRate_upstream α β φ u x).deriv]
  have : 0 ≤ 1 + φ := by linarith [hφ.1]
  have : 0 ≤ 1 - φ := by linarith [hφ.2]
  have : 0 ≤ 1 - x := by linarith [hx.2]
  have : 0 ≤ 1 + x := by linarith [hx.1]
  positivity

/-- `ODE.pathwayEdgeRate` is strictly increasing in the upstream input `u` whenever `0 < α`,
`1 < β`, `φ ∈ (-1, 1)`, and `x ∈ [-1, 1]`. -/
theorem strictMono_pathwayEdgeRate_upstream {α β φ x : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (hφ : φ ∈ Ioo (-1) 1) (hx : x ∈ Icc (-1) 1) :
    StrictMono (fun u ↦ pathwayEdgeRate α β φ u x) := by
  have hd1 : 0 < 2 * β - (1 + x) := pathway_denom_add_pos hβ hx
  have hd2 : 0 < 2 * β - (1 - x) := pathway_denom_sub_pos hβ hx
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  refine strictMono_of_deriv_pos fun u ↦ ?_
  rw [(hasDerivAt_pathwayEdgeRate_upstream α β φ u x).deriv]
  have : 0 < 1 + φ := by linarith [hφ.1]
  have : 0 < 1 - φ := by linarith [hφ.2]
  rcases le_or_gt x 0 with hx0 | hx0
  · have : 0 < 1 - x := by linarith
    have : 0 ≤ 1 + x := by linarith [hx.1]
    exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  · have : 0 ≤ 1 - x := by linarith [hx.2]
    have : 0 < 1 + x := by linarith
    exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)

/-- Partial derivative of `ODE.pathwayEdgeRate` with respect to the bias parameter `φ`. -/
theorem hasDerivAt_pathwayEdgeRate_bias (α β φ u x : ℝ) :
    HasDerivAt (fun ψ ↦ pathwayEdgeRate α β ψ u x)
      (1 / 4 * (1 + u) * (α * β * (1 - x) / (2 * β - (1 + x))) +
        1 / 4 * (1 - u) * (α * β * (1 + x) / (2 * β - (1 - x)))) φ := by
  have h1 : HasDerivAt (fun ψ : ℝ ↦ (1 + ψ) / 4) (1 / 4) φ := by
    simpa using ((hasDerivAt_id φ).const_add 1).div_const 4
  have h2 : HasDerivAt (fun ψ : ℝ ↦ (1 - ψ) / 4) (-(1 / 4)) φ :=
    (((hasDerivAt_const φ (1 : ℝ)).sub (hasDerivAt_id φ)).div_const 4).congr_deriv (by ring)
  have hd := ((h1.mul_const (1 + u)).mul_const (α * β * (1 - x) / (2 * β - (1 + x)))).sub
    ((h2.mul_const (1 - u)).mul_const (α * β * (1 + x) / (2 * β - (1 - x))))
  exact (hd.congr_of_eventuallyEq
    (.of_forall fun ψ ↦ (pathwayEdgeRate_def α β ψ u x).symm)).congr_deriv (by ring)

/-- `ODE.pathwayEdgeRate` is monotone in the bias parameter `φ` for `0 ≤ α`, `1 < β`, and
`u, x ∈ [-1, 1]`. -/
theorem monotone_pathwayEdgeRate_bias {α β u x : ℝ} (hα : 0 ≤ α) (hβ : 1 < β)
    (hu : u ∈ Icc (-1) 1) (hx : x ∈ Icc (-1) 1) :
    Monotone (fun φ ↦ pathwayEdgeRate α β φ u x) := by
  have hd1 : 0 < 2 * β - (1 + x) := pathway_denom_add_pos hβ hx
  have hd2 : 0 < 2 * β - (1 - x) := pathway_denom_sub_pos hβ hx
  have hβ0 : 0 ≤ β := (zero_lt_one.trans hβ).le
  refine monotone_of_deriv_nonneg
    (fun φ ↦ (hasDerivAt_pathwayEdgeRate_bias α β φ u x).differentiableAt) fun φ ↦ ?_
  rw [(hasDerivAt_pathwayEdgeRate_bias α β φ u x).deriv]
  have : 0 ≤ 1 + u := by linarith [hu.1]
  have : 0 ≤ 1 - u := by linarith [hu.2]
  have : 0 ≤ 1 - x := by linarith [hx.2]
  have : 0 ≤ 1 + x := by linarith [hx.1]
  positivity

/-- Partial derivative of `ODE.pathwayEdgeRate` with respect to the downstream node state `x`
whenever `|x| < 2 * β - 1`. -/
theorem hasDerivAt_pathwayEdgeRate_state {α β φ u x : ℝ} (hx : |x| < 2 * β - 1) :
    HasDerivAt (fun z ↦ pathwayEdgeRate α β φ u z)
      (-(1 + φ) / 4 * (1 + u) * (2 * α * β * (β - 1) / (2 * β - (1 + x)) ^ 2) -
        (1 - φ) / 4 * (1 - u) * (2 * α * β * (β - 1) / (2 * β - (1 - x)) ^ 2)) x := by
  have hd1 : 2 * β - (1 + x) ≠ 0 := (pathway_denom_add_pos_of_abs_lt hx).ne'
  have hd2 : 2 * β - (1 - x) ≠ 0 := (pathway_denom_sub_pos_of_abs_lt hx).ne'
  have hn1 : HasDerivAt (fun z : ℝ ↦ α * β * (1 - z)) (α * β * (-1)) x :=
    (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul (α * β)).congr_deriv (by ring)
  have hden1 : HasDerivAt (fun z : ℝ ↦ 2 * β - (1 + z)) (-1) x :=
    ((hasDerivAt_const x (2 * β)).sub ((hasDerivAt_id x).const_add 1)).congr_deriv (by ring)
  have hq1 := (hn1.div hden1 hd1).const_mul ((1 + φ) / 4 * (1 + u))
  have hn2 : HasDerivAt (fun z : ℝ ↦ α * β * (1 + z)) (α * β) x :=
    (((hasDerivAt_id x).const_add 1).const_mul (α * β)).congr_deriv (by ring)
  have hden2 : HasDerivAt (fun z : ℝ ↦ 2 * β - (1 - z)) 1 x :=
    ((hasDerivAt_const x (2 * β)).sub
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))).congr_deriv (by ring)
  have hq2 := (hn2.div hden2 hd2).const_mul ((1 - φ) / 4 * (1 - u))
  exact ((hq1.sub hq2).congr_of_eventuallyEq
    (.of_forall fun z ↦ (pathwayEdgeRate_def α β φ u z).symm)).congr_deriv (by ring)

/-- Strict negativity of the downstream state derivative `∂_x f(u, x) < 0` for `0 < α`, `1 < β`,
`φ ∈ (-1, 1)`, `u ∈ [-1, 1]`, and `|x| < 2 * β - 1`. -/
theorem deriv_pathwayEdgeRate_state_neg {α β φ u x : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (hφ : φ ∈ Ioo (-1) 1) (hu : u ∈ Icc (-1) 1) (hx : |x| < 2 * β - 1) :
    deriv (fun z ↦ pathwayEdgeRate α β φ u z) x < 0 := by
  rw [(hasDerivAt_pathwayEdgeRate_state hx).deriv]
  have hd1 : 0 < 2 * β - (1 + x) := pathway_denom_add_pos_of_abs_lt hx
  have hd2 : 0 < 2 * β - (1 - x) := pathway_denom_sub_pos_of_abs_lt hx
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hφ1 : 0 < 1 + φ := by linarith [hφ.1]
  have hφ2 : 0 < 1 - φ := by linarith [hφ.2]
  have hc1 : 0 < 2 * α * β * (β - 1) / (2 * β - (1 + x)) ^ 2 := by positivity
  have hc2 : 0 < 2 * α * β * (β - 1) / (2 * β - (1 - x)) ^ 2 := by positivity
  rcases le_or_gt u 0 with hu0 | hu0
  · have : 0 ≤ 1 + u := by linarith [hu.1]
    have : 0 < 1 - u := by linarith
    have ht1 : 0 ≤ (1 + φ) / 4 * (1 + u) * (2 * α * β * (β - 1) / (2 * β - (1 + x)) ^ 2) := by
      positivity
    have ht2 : 0 < (1 - φ) / 4 * (1 - u) * (2 * α * β * (β - 1) / (2 * β - (1 - x)) ^ 2) := by
      positivity
    linarith
  · have : 0 < 1 + u := by linarith
    have : 0 ≤ 1 - u := by linarith [hu.2]
    have ht1 : 0 < (1 + φ) / 4 * (1 + u) * (2 * α * β * (β - 1) / (2 * β - (1 + x)) ^ 2) := by
      positivity
    have ht2 : 0 ≤ (1 - φ) / 4 * (1 - u) * (2 * α * β * (β - 1) / (2 * β - (1 - x)) ^ 2) := by
      positivity
    linarith

/-- Nonpositivity of the downstream state derivative `∂_x f(u, x) ≤ 0` for `0 ≤ α`, `1 < β`,
`φ, u ∈ [-1, 1]`, and `|x| < 2 * β - 1`. -/
theorem deriv_pathwayEdgeRate_state_nonpos {α β φ u x : ℝ} (hα : 0 ≤ α) (hβ : 1 < β)
    (hφ : φ ∈ Icc (-1) 1) (hu : u ∈ Icc (-1) 1) (hx : |x| < 2 * β - 1) :
    deriv (fun z ↦ pathwayEdgeRate α β φ u z) x ≤ 0 := by
  rw [(hasDerivAt_pathwayEdgeRate_state hx).deriv]
  have hd1 : 0 < 2 * β - (1 + x) := pathway_denom_add_pos_of_abs_lt hx
  have hd2 : 0 < 2 * β - (1 - x) := pathway_denom_sub_pos_of_abs_lt hx
  have hβ0 : 0 ≤ β := (zero_lt_one.trans hβ).le
  have hβ1 : 0 ≤ β - 1 := sub_nonneg.mpr hβ.le
  have : 0 ≤ 1 + φ := by linarith [hφ.1]
  have : 0 ≤ 1 - φ := by linarith [hφ.2]
  have : 0 ≤ 1 + u := by linarith [hu.1]
  have : 0 ≤ 1 - u := by linarith [hu.2]
  have ht1 : 0 ≤ (1 + φ) / 4 * (1 + u) * (2 * α * β * (β - 1) / (2 * β - (1 + x)) ^ 2) := by
    positivity
  have ht2 : 0 ≤ (1 - φ) / 4 * (1 - u) * (2 * α * β * (β - 1) / (2 * β - (1 - x)) ^ 2) := by
    positivity
  linarith

private lemma antitoneOn_pathwayEdgeRate_state_Icc_of_lt {α β φ u M : ℝ} (hα : 0 ≤ α) (hβ : 1 < β)
    (hφ : φ ∈ Icc (-1) 1) (hu : u ∈ Icc (-1) 1) (hM : M < 2 * β - 1) :
    AntitoneOn (fun z ↦ pathwayEdgeRate α β φ u z) (Icc (-M) M) := by
  have hx_lt : ∀ z ∈ Icc (-M) M, |z| < 2 * β - 1 := fun z hz ↦
    abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  refine antitoneOn_of_deriv_nonpos (convex_Icc (-M) M)
    (fun z hz ↦ (hasDerivAt_pathwayEdgeRate_state (hx_lt z hz)).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hasDerivAt_pathwayEdgeRate_state
      (hx_lt z (interior_subset hz))).differentiableAt.differentiableWithinAt)
    fun z hz ↦ deriv_pathwayEdgeRate_state_nonpos hα hβ hφ hu (hx_lt z (interior_subset hz))

/-- `ODE.pathwayEdgeRate` is strictly decreasing in the downstream state `x ∈ [-1, 1]` whenever
`0 < α`, `1 < β`, `φ ∈ (-1, 1)`, and `u ∈ [-1, 1]`. -/
theorem strictAntiOn_pathwayEdgeRate_state {α β φ u : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (hφ : φ ∈ Ioo (-1) 1) (hu : u ∈ Icc (-1) 1) :
    StrictAntiOn (fun z ↦ pathwayEdgeRate α β φ u z) (Icc (-1) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (-1) 1)
    (fun z hz ↦ (hasDerivAt_pathwayEdgeRate_state
      (abs_lt_two_mul_sub_one_of_mem_Icc hβ hz)).continuousAt.continuousWithinAt)
    fun z hz ↦ deriv_pathwayEdgeRate_state_neg hα hβ hφ hu
      (abs_lt_two_mul_sub_one_of_mem_Icc hβ (interior_subset hz))

/-- `ODE.pathwayEdgeRate` is antitone in the downstream state `x ∈ [-1, 1]` for `0 ≤ α`, `1 < β`,
and `φ, u ∈ [-1, 1]`. -/
theorem antitoneOn_pathwayEdgeRate_state {α β φ u : ℝ} (hα : 0 ≤ α) (hβ : 1 < β)
    (hφ : φ ∈ Icc (-1) 1) (hu : u ∈ Icc (-1) 1) :
    AntitoneOn (fun z ↦ pathwayEdgeRate α β φ u z) (Icc (-1) 1) :=
  antitoneOn_pathwayEdgeRate_state_Icc_of_lt hα hβ hφ hu (by linarith)

private lemma contDiffOn_pathwayEdgeRate_open (α β φ : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ pathwayEdgeRate α β φ p.1 p.2)
      {p : ℝ × ℝ | |p.2| < 2 * β - 1} := by
  have hc1 : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ (1 + φ) / 4 * (1 + p.1) * (α * β * (1 - p.2)))
      {p : ℝ × ℝ | |p.2| < 2 * β - 1} := by fun_prop
  have hd1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ 2 * β - (1 + p.2))
      {p : ℝ × ℝ | |p.2| < 2 * β - 1} := by fun_prop
  have hc2 : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ (1 - φ) / 4 * (1 - p.1) * (α * β * (1 + p.2)))
      {p : ℝ × ℝ | |p.2| < 2 * β - 1} := by fun_prop
  have hd2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ 2 * β - (1 - p.2))
      {p : ℝ × ℝ | |p.2| < 2 * β - 1} := by fun_prop
  refine ((hc1.div hd1 fun p hp ↦ (pathway_denom_add_pos_of_abs_lt hp).ne').sub
    (hc2.div hd2 fun p hp ↦ (pathway_denom_sub_pos_of_abs_lt hp).ne')).congr fun p _ ↦ ?_
  simp [pathwayEdgeRate_def, mul_div_assoc]

/-- Joint `C^∞` smoothness of `(u, x) ↦ ODE.pathwayEdgeRate α β φ u x` on `[-1, 1] × [-1, 1]`
whenever `1 < β`. -/
theorem contDiffOn_pathwayEdgeRate {β : ℝ} (hβ : 1 < β) (α φ : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ pathwayEdgeRate α β φ p.1 p.2)
      (Icc (-1) 1 ×ˢ Icc (-1) 1) :=
  (contDiffOn_pathwayEdgeRate_open α β φ).mono fun _ hp ↦
    abs_lt_two_mul_sub_one_of_mem_Icc hβ hp.2

/-- Joint continuity of `(u, x) ↦ ODE.pathwayEdgeRate α β φ u x` on `[-1, 1] × [-1, 1]` whenever
`1 < β`. -/
theorem continuousOn_pathwayEdgeRate {β : ℝ} (hβ : 1 < β) (α φ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ pathwayEdgeRate α β φ p.1 p.2)
      (Icc (-1) 1 ×ˢ Icc (-1) 1) :=
  (contDiffOn_pathwayEdgeRate hβ α φ).continuousOn

/-- `(u, x) ↦ ODE.pathwayEdgeRate α β φ u x` is Lipschitz on `[-1, 1] × [-1, 1]` whenever
`1 < β`. -/
theorem exists_lipschitzOnWith_pathwayEdgeRate {β : ℝ} (hβ : 1 < β) (α φ : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun p : ℝ × ℝ ↦ pathwayEdgeRate α β φ p.1 p.2)
      (Icc (-1) 1 ×ˢ Icc (-1) 1) :=
  (contDiffOn_pathwayEdgeRate hβ α φ).exists_lipschitzOnWith (by simp)
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)

/-! ### 2. Finite `N`-Node ODE Cascade (`pathwayUpstream`, `IsPathwayCascadeSolution`) -/

/-- Upstream driving signal for node `i : Fin N` in an `N`-stage cascade: external boundary input
`x₀` at the initial node `(i : ℕ) = 0`, and predecessor state `x (i - 1)` for `(i : ℕ) > 0`. -/
def pathwayUpstream {N : ℕ} (x₀ : ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  if (i : ℕ) = 0 then x₀ else x ⟨(i : ℕ) - 1, by omega⟩

/-- Explicit formula for `ODE.pathwayUpstream`. -/
theorem pathwayUpstream_def {N : ℕ} (x₀ : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    pathwayUpstream x₀ x i = if (i : ℕ) = 0 then x₀ else x ⟨(i : ℕ) - 1, by omega⟩ :=
  rfl

@[simp, grind =]
theorem pathwayUpstream_zero {N : ℕ} (x₀ : ℝ) (x : Fin (N + 1) → ℝ) :
    pathwayUpstream x₀ x 0 = x₀ := by simp [pathwayUpstream]

@[simp, grind =]
theorem pathwayUpstream_succ {N : ℕ} (x₀ : ℝ) (x : Fin (N + 1) → ℝ) (i : Fin N) :
    pathwayUpstream x₀ x i.succ = x i.castSucc := by
  simp [pathwayUpstream]; rfl

@[simp, grind =]
theorem pathwayUpstream_neg {N : ℕ} (x₀ : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    pathwayUpstream (-x₀) (-x) i = -pathwayUpstream x₀ x i := by
  rw [pathwayUpstream_def, pathwayUpstream_def]; split_ifs <;> rfl

/-- `ODE.pathwayUpstream` maps boundary and node states in `[-1, 1]` into `[-1, 1]`. -/
theorem pathwayUpstream_mem_Icc {N : ℕ} {x₀ : ℝ} {x : Fin N → ℝ} (hx₀ : x₀ ∈ Icc (-1) 1)
    (hx : ∀ j, x j ∈ Icc (-1) 1) (i : Fin N) :
    pathwayUpstream x₀ x i ∈ Icc (-1) 1 := by
  rw [pathwayUpstream_def]; split_ifs
  · exact hx₀
  · exact hx _

/-- A trajectory `x : ℝ → Fin N → ℝ` is a forward solution on `[0, ∞)` of the `N`-stage enzymatic
pathway cascade with edge parameters `α, β, φ : Fin N → ℝ` and boundary stimulus `x₀ : ℝ → ℝ` if
every node `i` satisfies the cascade ODE driven by `pathwayUpstream (x₀ t) (x t) i` for `t ≥ 0`. -/
def IsPathwayCascadeSolution {N : ℕ} (α β φ : Fin N → ℝ) (x₀ : ℝ → ℝ) (x : ℝ → Fin N → ℝ) :
    Prop :=
  ∀ t ≥ 0, ∀ i : Fin N,
    HasDerivAt (fun s ↦ x s i)
      (pathwayEdgeRate (α i) (β i) (φ i) (pathwayUpstream (x₀ t) (x t) i) (x t i)) t

/-- Explicit definition of `ODE.IsPathwayCascadeSolution`. -/
theorem isPathwayCascadeSolution_def {N : ℕ} (α β φ : Fin N → ℝ) (x₀ : ℝ → ℝ)
    (x : ℝ → Fin N → ℝ) :
    IsPathwayCascadeSolution α β φ x₀ x =
      (∀ t ≥ 0, ∀ i : Fin N,
        HasDerivAt (fun s ↦ x s i)
          (pathwayEdgeRate (α i) (β i) (φ i) (pathwayUpstream (x₀ t) (x t) i) (x t i)) t) :=
  rfl

@[simp, grind =]
theorem isPathwayCascadeSolution_iff {N : ℕ} {α β φ : Fin N → ℝ} {x₀ : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} :
    IsPathwayCascadeSolution α β φ x₀ x ↔
      ∀ t ≥ 0, ∀ i : Fin N,
        HasDerivAt (fun s ↦ x s i)
          (pathwayEdgeRate (α i) (β i) (φ i) (pathwayUpstream (x₀ t) (x t) i) (x t i)) t :=
  Iff.rfl

/-- Each node coordinate `t ↦ x t i` of a pathway cascade solution is continuous on `[0, ∞)`. -/
theorem IsPathwayCascadeSolution.continuousOn_coord {N : ℕ} {α β φ : Fin N → ℝ} {x₀ : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} (hx : IsPathwayCascadeSolution α β φ x₀ x) (i : Fin N) :
    ContinuousOn (fun t ↦ x t i) (Ici 0) :=
  fun t ht ↦ (hx t ht i).continuousAt.continuousWithinAt

private def clampUnit (z : ℝ) : ℝ := max (-1) (min 1 z)

private lemma clampUnit_mem_Icc (z : ℝ) : clampUnit z ∈ Icc (-1) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clampUnit_eq_of_mem_Icc {z : ℝ} (hz : z ∈ Icc (-1) 1) : clampUnit z = z :=
  (max_eq_right (le_min (by norm_num) hz.1)).trans (min_eq_right hz.2)

private lemma monotone_clampUnit : Monotone clampUnit :=
  fun _ _ h ↦ max_le_max_left (-1) (min_le_min_left 1 h)

private lemma abs_clampUnit_sub_le (a b : ℝ) : |clampUnit a - clampUnit b| ≤ |a - b| := by
  rw [abs_le]
  simp only [clampUnit, max_def, min_def]
  split_ifs <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]

/-- **Forward invariance of `[-1, 1]^N` for the `N`-node pathway cascade**: if every node avoids
the denominator poles (`|x t i| < 2 * β i - 1` for `t ≥ 0`), starts in `[-1, 1]`, and receives a
boundary stimulus `x₀ t ∈ [-1, 1]`, then `x t i ∈ [-1, 1]` for all `t ≥ 0` and `i : Fin N`. -/
theorem mem_Icc_of_isPathwayCascadeSolution {N : ℕ} {α β φ : Fin N → ℝ} {x₀ : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 1 < β i) (hφ : ∀ i, φ i ∈ Icc (-1) 1)
    (hx₀ : ∀ t ≥ 0, x₀ t ∈ Icc (-1) 1) (hinit : ∀ i, x 0 i ∈ Icc (-1) 1)
    (hpole : ∀ t ≥ 0, ∀ i, |x t i| < 2 * β i - 1)
    (hsol : IsPathwayCascadeSolution α β φ x₀ x) :
    ∀ t ≥ 0, ∀ i : Fin N, x t i ∈ Icc (-1) 1 := by
  have hstep : ∀ (i : Fin N) (T : ℝ), 0 ≤ T →
      (∀ s ∈ Icc 0 T, pathwayUpstream (x₀ s) (x s) i ∈ Icc (-1) 1) →
      ∀ t ∈ Icc 0 T, x t i ∈ Icc (-1) 1 := by
    intro i T hT hu_mem
    have hxc : ContinuousOn (fun s ↦ x s i) (Icc 0 T) :=
      (hsol.continuousOn_coord i).mono Icc_subset_Ici_self
    obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT)
      (continuous_abs.comp_continuousOn hxc)
    let M : ℝ := max 1 |x t_max i|
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM_lt : M < 2 * β i - 1 := max_lt (by linarith [hβ i]) (hpole t_max ht_max.1 i)
    have hx_M : ∀ s ∈ Icc 0 T, x s i ∈ Icc (-M) M := fun s hs ↦
      abs_le.mp ((hmax hs).trans (le_max_right _ _))
    let clampM : ℝ → ℝ := fun y ↦ max (-M) (min M y)
    have hclampM_mem : ∀ y, clampM y ∈ Icc (-M) M := fun y ↦
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hclampM_eq : ∀ y ∈ Icc (-M) M, clampM y = y := fun y hy ↦
      (max_eq_right (le_min (by linarith) hy.1)).trans (min_eq_right hy.2)
    let F : ℝ → ℝ → ℝ := fun s y ↦
      pathwayEdgeRate (α i) (β i) (φ i) (pathwayUpstream (x₀ s) (x s) i) (clampM y)
    have hF_anti : ∀ s ∈ Ioo 0 T, ∀ y₁ y₂, y₂ ≤ y₁ → F s y₁ - F s y₂ ≤ 0 * (y₁ - y₂) := by
      intro s hs y₁ y₂ hy
      have hm : clampM y₂ ≤ clampM y₁ := max_le_max_left (-M) (min_le_min_left M hy)
      have hle := antitoneOn_pathwayEdgeRate_state_Icc_of_lt (hα i).le (hβ i) (hφ i)
        (hu_mem s (Ioo_subset_Icc_self hs)) hM_lt (hclampM_mem y₂) (hclampM_mem y₁) hm
      linarith
    have hupper : ∀ t ∈ Icc 0 T, x t i ≤ 1 :=
      ODE.ode_comparison_le_of_le (F := F) le_rfl hxc continuousOn_const
        (fun s hs ↦ hsol s hs.1.le i) (fun s _ ↦ hasDerivAt_const s (1 : ℝ)) hF_anti
        (fun s hs ↦ by dsimp [F]; rw [hclampM_eq _ (hx_M s (Ioo_subset_Icc_self hs))])
        (fun s hs ↦ by
          dsimp [F]; rw [hclampM_eq 1 ⟨by linarith, hM1⟩]
          exact pathwayEdgeRate_at_one_nonpos (hα i).le (zero_lt_one.trans (hβ i)) (hφ i)
            (hu_mem s (Ioo_subset_Icc_self hs)))
        (hinit i).2
    have hlower : ∀ t ∈ Icc 0 T, -1 ≤ x t i :=
      ODE.ode_comparison_le_of_le (F := F) le_rfl continuousOn_const hxc
        (fun s _ ↦ hasDerivAt_const s (-1 : ℝ)) (fun s hs ↦ hsol s hs.1.le i) hF_anti
        (fun s hs ↦ by
          dsimp [F]; rw [hclampM_eq (-1) ⟨by linarith, by linarith⟩]
          exact pathwayEdgeRate_at_neg_one_nonneg (hα i).le (zero_lt_one.trans (hβ i)) (hφ i)
            (hu_mem s (Ioo_subset_Icc_self hs)))
        (fun s hs ↦ by dsimp [F]; rw [hclampM_eq _ (hx_M s (Ioo_subset_Icc_self hs))])
        (hinit i).1
    exact fun t ht ↦ ⟨hlower t ht, hupper t ht⟩
  suffices hind : ∀ k : ℕ, ∀ (i : Fin N), (i : ℕ) = k → ∀ T ≥ 0, ∀ t ∈ Icc 0 T,
      x t i ∈ Icc (-1) 1 from
    fun t ht i ↦ hind (i : ℕ) i rfl t ht t ⟨ht, le_rfl⟩
  intro k
  induction k with
  | zero =>
    intro i hi0 T hT
    refine hstep i T hT fun s hs ↦ ?_
    simp only [pathwayUpstream_def, hi0, ↓reduceIte]
    exact hx₀ s hs.1
  | succ k ih =>
    intro i hik T hT
    have hik_ne : (i : ℕ) ≠ 0 := by omega
    let j : Fin N := ⟨k, by omega⟩
    refine hstep i T hT fun s hs ↦ ?_
    simp only [pathwayUpstream_def, hik_ne, ↓reduceIte]
    have hj_eq : (⟨(i : ℕ) - 1, by omega⟩ : Fin N) = j := by ext; dsimp [j]; omega
    rw [hj_eq]
    exact ih j rfl T hT s hs

/-- **Cooperative Kamke comparison for the `N`-node pathway cascade**: if `-1 ≤ φ₁ ≤ φ₂ ≤ 1`,
`x₀₁ t ≤ x₀₂ t` in `[-1, 1]`, and `x₁ 0 ≤ x₂ 0` for two solutions staying in `[-1, 1]^N`, then
`x₁ t i ≤ x₂ t i` for all `t ≥ 0` and `i : Fin N`. -/
theorem le_of_isPathwayCascadeSolution {N : ℕ} {α β φ₁ φ₂ : Fin N → ℝ} {x₀₁ x₀₂ : ℝ → ℝ}
    {x₁ x₂ : ℝ → Fin N → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 1 < β i)
    (hφ₁ : ∀ i, -1 ≤ φ₁ i) (hφ₂ : ∀ i, φ₂ i ≤ 1) (hφ_le : ∀ i, φ₁ i ≤ φ₂ i)
    (hx₀₁ : ∀ t ≥ 0, x₀₁ t ∈ Icc (-1) 1) (hx₀₂ : ∀ t ≥ 0, x₀₂ t ∈ Icc (-1) 1)
    (hx₀_le : ∀ t ≥ 0, x₀₁ t ≤ x₀₂ t)
    (hx₁_mem : ∀ t ≥ 0, ∀ i, x₁ t i ∈ Icc (-1) 1) (hx₂_mem : ∀ t ≥ 0, ∀ i, x₂ t i ∈ Icc (-1) 1)
    (hinit : ∀ i, x₁ 0 i ≤ x₂ 0 i)
    (hsol₁ : IsPathwayCascadeSolution α β φ₁ x₀₁ x₁)
    (hsol₂ : IsPathwayCascadeSolution α β φ₂ x₀₂ x₂) :
    ∀ t ≥ 0, ∀ i : Fin N, x₁ t i ≤ x₂ t i := by
  have hφ₂_mem : ∀ i, φ₂ i ∈ Icc (-1) 1 := fun i ↦ ⟨(hφ₁ i).trans (hφ_le i), hφ₂ i⟩
  have hstep : ∀ (i : Fin N) (T : ℝ),
      (∀ s ∈ Icc 0 T, pathwayUpstream (x₀₁ s) (x₁ s) i ≤ pathwayUpstream (x₀₂ s) (x₂ s) i) →
      ∀ t ∈ Icc 0 T, x₁ t i ≤ x₂ t i := by
    intro i T hu_le
    let F : ℝ → ℝ → ℝ := fun s y ↦
      pathwayEdgeRate (α i) (β i) (φ₂ i) (pathwayUpstream (x₀₂ s) (x₂ s) i) (clampUnit y)
    have hF_anti : ∀ s ∈ Ioo 0 T, ∀ y₁ y₂, y₂ ≤ y₁ → F s y₁ - F s y₂ ≤ 0 * (y₁ - y₂) := by
      intro s hs y₁ y₂ hy
      have hu₂ : pathwayUpstream (x₀₂ s) (x₂ s) i ∈ Icc (-1) 1 :=
        pathwayUpstream_mem_Icc (hx₀₂ s hs.1.le) (hx₂_mem s hs.1.le) i
      have hle := antitoneOn_pathwayEdgeRate_state (hα i).le (hβ i) (hφ₂_mem i) hu₂
        (clampUnit_mem_Icc y₂) (clampUnit_mem_Icc y₁) (monotone_clampUnit hy)
      linarith
    exact ODE.ode_comparison_le_of_le (F := F) le_rfl
      ((hsol₁.continuousOn_coord i).mono Icc_subset_Ici_self)
      ((hsol₂.continuousOn_coord i).mono Icc_subset_Ici_self)
      (fun s hs ↦ hsol₁ s hs.1.le i) (fun s hs ↦ hsol₂ s hs.1.le i) hF_anti
      (fun s hs ↦ by
        dsimp [F]; rw [clampUnit_eq_of_mem_Icc (hx₁_mem s hs.1.le i)]
        have hu₁ : pathwayUpstream (x₀₁ s) (x₁ s) i ∈ Icc (-1) 1 :=
          pathwayUpstream_mem_Icc (hx₀₁ s hs.1.le) (hx₁_mem s hs.1.le) i
        calc pathwayEdgeRate (α i) (β i) (φ₁ i) (pathwayUpstream (x₀₁ s) (x₁ s) i) (x₁ s i)
            ≤ pathwayEdgeRate (α i) (β i) (φ₂ i) (pathwayUpstream (x₀₁ s) (x₁ s) i) (x₁ s i) :=
              monotone_pathwayEdgeRate_bias (hα i).le (hβ i) hu₁ (hx₁_mem s hs.1.le i) (hφ_le i)
          _ ≤ pathwayEdgeRate (α i) (β i) (φ₂ i) (pathwayUpstream (x₀₂ s) (x₂ s) i) (x₁ s i) :=
              monotone_pathwayEdgeRate_upstream (hα i).le (hβ i) (hφ₂_mem i) (hx₁_mem s hs.1.le i)
                (hu_le s (Ioo_subset_Icc_self hs)))
      (fun s hs ↦ by dsimp [F]; rw [clampUnit_eq_of_mem_Icc (hx₂_mem s hs.1.le i)])
      (hinit i)
  suffices hind : ∀ k : ℕ, ∀ (i : Fin N), (i : ℕ) = k → ∀ T ≥ 0, ∀ t ∈ Icc 0 T,
      x₁ t i ≤ x₂ t i from
    fun t ht i ↦ hind (i : ℕ) i rfl t ht t ⟨ht, le_rfl⟩
  intro k
  induction k with
  | zero =>
    intro i hi0 T _
    refine hstep i T fun s hs ↦ ?_
    simp only [pathwayUpstream_def, hi0, ↓reduceIte]
    exact hx₀_le s hs.1
  | succ k ih =>
    intro i hik T hT
    have hik_ne : (i : ℕ) ≠ 0 := by omega
    let j : Fin N := ⟨k, by omega⟩
    refine hstep i T fun s hs ↦ ?_
    simp only [pathwayUpstream_def, hik_ne, ↓reduceIte]
    have hj_eq : (⟨(i : ℕ) - 1, by omega⟩ : Fin N) = j := by ext; dsimp [j]; omega
    rw [hj_eq]
    exact ih j rfl T hT s hs

/-- **Uniqueness on `[0, ∞)` in `[-1, 1]^N` for the `N`-node pathway cascade**: two solutions in
`[-1, 1]^N` sharing the same initial condition `x₁ 0 = x₂ 0` and boundary input `x₀ t ∈ [-1, 1]`
coincide for all `t ≥ 0`. -/
theorem eq_of_isPathwayCascadeSolution {N : ℕ} {α β φ : Fin N → ℝ} {x₀ : ℝ → ℝ}
    {x₁ x₂ : ℝ → Fin N → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 1 < β i) (hφ : ∀ i, φ i ∈ Icc (-1) 1)
    (hx₀ : ∀ t ≥ 0, x₀ t ∈ Icc (-1) 1)
    (hx₁_mem : ∀ t ≥ 0, ∀ i, x₁ t i ∈ Icc (-1) 1) (hx₂_mem : ∀ t ≥ 0, ∀ i, x₂ t i ∈ Icc (-1) 1)
    (hinit : x₁ 0 = x₂ 0)
    (hsol₁ : IsPathwayCascadeSolution α β φ x₀ x₁)
    (hsol₂ : IsPathwayCascadeSolution α β φ x₀ x₂) :
    ∀ t ≥ 0, x₁ t = x₂ t := by
  intro t ht; ext i
  exact le_antisymm
    (le_of_isPathwayCascadeSolution hα hβ (fun j ↦ (hφ j).1) (fun j ↦ (hφ j).2) (fun _ ↦ le_rfl)
      hx₀ hx₀ (fun _ _ ↦ le_rfl) hx₁_mem hx₂_mem (fun j ↦ (congrFun hinit j).le) hsol₁ hsol₂ t ht i)
    (le_of_isPathwayCascadeSolution hα hβ (fun j ↦ (hφ j).1) (fun j ↦ (hφ j).2) (fun _ ↦ le_rfl)
      hx₀ hx₀ (fun _ _ ↦ le_rfl) hx₂_mem hx₁_mem (fun j ↦ (congrFun hinit j).ge) hsol₂ hsol₁ t ht i)

/-- **Global existence on `[0, ∞)` in `[-1, 1]^N` for a constant boundary input**: for any constant
input `x₀ ∈ [-1, 1]` and initial state `xInit ∈ [-1, 1]^N`, there exists a global cascade trajectory
`x : ℝ → Fin N → ℝ` starting at `xInit` and remaining in `[-1, 1]^N` for all `t ≥ 0`. -/
theorem exists_isPathwayCascadeSolution_const_input {N : ℕ} {α β φ : Fin N → ℝ} {x₀ : ℝ}
    {xInit : Fin N → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 1 < β i) (hφ : ∀ i, φ i ∈ Icc (-1) 1)
    (hx₀ : x₀ ∈ Icc (-1) 1) (hInit : ∀ i, xInit i ∈ Icc (-1) 1) :
    ∃ x : ℝ → Fin N → ℝ, x 0 = xInit ∧ (∀ t ≥ 0, ∀ i, x t i ∈ Icc (-1) 1) ∧
      IsPathwayCascadeSolution α β φ (fun _ ↦ x₀) x := by
  let v : (Fin N → ℝ) → Fin N → ℝ := fun y i ↦
    pathwayEdgeRate (α i) (β i) (φ i)
      (pathwayUpstream x₀ (fun j ↦ clampUnit (y j)) i) (clampUnit (y i))
  have hv_coord_lip : ∀ i : Fin N, ∃ K : ℝ≥0, ∀ y₁ y₂ : Fin N → ℝ,
      dist (v y₁ i) (v y₂ i) ≤ (K : ℝ) * dist y₁ y₂ := fun i ↦ by
    obtain ⟨K, hK⟩ := exists_lipschitzOnWith_pathwayEdgeRate (hβ i) (α i) (φ i)
    refine ⟨K, fun y₁ y₂ ↦ ?_⟩
    let p₁ : ℝ × ℝ := (pathwayUpstream x₀ (fun j ↦ clampUnit (y₁ j)) i, clampUnit (y₁ i))
    let p₂ : ℝ × ℝ := (pathwayUpstream x₀ (fun j ↦ clampUnit (y₂ j)) i, clampUnit (y₂ i))
    have hp₁ : p₁ ∈ Icc (-1) 1 ×ˢ Icc (-1) 1 :=
      ⟨pathwayUpstream_mem_Icc hx₀ (fun _ ↦ clampUnit_mem_Icc _) i, clampUnit_mem_Icc _⟩
    have hp₂ : p₂ ∈ Icc (-1) 1 ×ˢ Icc (-1) 1 :=
      ⟨pathwayUpstream_mem_Icc hx₀ (fun _ ↦ clampUnit_mem_Icc _) i, clampUnit_mem_Icc _⟩
    have hu_le : dist p₁.1 p₂.1 ≤ dist y₁ y₂ := by
      dsimp only [p₁, p₂]
      rw [Real.dist_eq, pathwayUpstream_def, pathwayUpstream_def]
      split_ifs
      · simp
      · refine (abs_clampUnit_sub_le _ _).trans ?_
        rw [← Real.dist_eq]
        exact dist_le_pi_dist y₁ y₂ _
    have hx_le : dist p₁.2 p₂.2 ≤ dist y₁ y₂ := by
      rw [Real.dist_eq]
      refine (abs_clampUnit_sub_le _ _).trans ?_
      rw [← Real.dist_eq]
      exact dist_le_pi_dist y₁ y₂ i
    exact (hK.dist_le_mul p₁ hp₁ p₂ hp₂).trans
      (mul_le_mul_of_nonneg_left (max_le hu_le hx_le) K.2)
  choose Ki hKi using hv_coord_lip
  let K : ℝ≥0 := Finset.univ.sup Ki
  have hv_lip : LipschitzWith K v := LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦
    (dist_pi_le_iff (mul_nonneg K.2 dist_nonneg)).2 fun i ↦
      (hKi i y₁ y₂).trans (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ i))) dist_nonneg)
  let x : ℝ → Fin N → ℝ := fun t ↦ TauCeti.flowOfLipschitz v hv_lip t xInit
  have hx0 : x 0 = xInit := Flow.map_zero_apply _ _
  have hderiv : ∀ t : ℝ, ∀ i : Fin N, HasDerivAt (fun s ↦ x s i) (v (x t) i) t := fun t ↦
    hasDerivAt_pi.mp (TauCeti.hasDerivAt_flowOfLipschitz hv_lip xInit t)
  have hx_mem : ∀ t ≥ 0, ∀ i : Fin N, x t i ∈ Icc (-1) 1 := by
    intro T hT i
    let F : ℝ → ℝ → ℝ := fun s y ↦
      pathwayEdgeRate (α i) (β i) (φ i)
        (pathwayUpstream x₀ (fun j ↦ clampUnit (x s j)) i) (clampUnit y)
    have hu_mem : ∀ s : ℝ, pathwayUpstream x₀ (fun j ↦ clampUnit (x s j)) i ∈ Icc (-1) 1 :=
      fun s ↦ pathwayUpstream_mem_Icc hx₀ (fun _ ↦ clampUnit_mem_Icc _) i
    have hF_anti : ∀ s ∈ Ioo 0 T, ∀ y₁ y₂, y₂ ≤ y₁ → F s y₁ - F s y₂ ≤ 0 * (y₁ - y₂) := by
      intro s _ y₁ y₂ hy
      have hle := antitoneOn_pathwayEdgeRate_state (hα i).le (hβ i) (hφ i) (hu_mem s)
        (clampUnit_mem_Icc y₂) (clampUnit_mem_Icc y₁) (monotone_clampUnit hy)
      linarith
    have hxc : ContinuousOn (fun s ↦ x s i) (Icc 0 T) :=
      fun s _ ↦ (hderiv s i).continuousAt.continuousWithinAt
    have hupper : x T i ≤ 1 :=
      ODE.ode_comparison_le_of_le (F := F) le_rfl hxc continuousOn_const
        (fun s _ ↦ hderiv s i) (fun s _ ↦ hasDerivAt_const s (1 : ℝ)) hF_anti
        (fun _ _ ↦ le_rfl)
        (fun s _ ↦ by
          dsimp [F]; rw [clampUnit_eq_of_mem_Icc ⟨by norm_num, le_rfl⟩]
          exact pathwayEdgeRate_at_one_nonpos (hα i).le (zero_lt_one.trans (hβ i)) (hφ i)
            (hu_mem s))
        (by rw [hx0]; exact (hInit i).2) T ⟨hT, le_rfl⟩
    have hlower : -1 ≤ x T i :=
      ODE.ode_comparison_le_of_le (F := F) le_rfl continuousOn_const hxc
        (fun s _ ↦ hasDerivAt_const s (-1 : ℝ)) (fun s _ ↦ hderiv s i) hF_anti
        (fun s _ ↦ by
          dsimp [F]; rw [clampUnit_eq_of_mem_Icc ⟨le_rfl, by norm_num⟩]
          exact pathwayEdgeRate_at_neg_one_nonneg (hα i).le (zero_lt_one.trans (hβ i)) (hφ i)
            (hu_mem s))
        (fun _ _ ↦ le_rfl)
        (by rw [hx0]; exact (hInit i).1) T ⟨hT, le_rfl⟩
    exact ⟨hlower, hupper⟩
  refine ⟨x, hx0, hx_mem, fun t ht i ↦ ?_⟩
  have hv_eq : v (x t) i =
      pathwayEdgeRate (α i) (β i) (φ i) (pathwayUpstream x₀ (x t) i) (x t i) := by
    dsimp [v]
    have hcl : (fun j ↦ clampUnit (x t j)) = x t :=
      funext fun j ↦ clampUnit_eq_of_mem_Icc (hx_mem t ht j)
    rw [hcl, clampUnit_eq_of_mem_Icc (hx_mem t ht i)]
  exact hv_eq ▸ hderiv t i

/-- Bootstrap `C^∞` temporal smoothness on `[0, ∞)` for any pathway cascade solution avoiding the
denominator poles and driven by a `C^∞` boundary stimulus `x₀`. -/
theorem contDiffOn_of_isPathwayCascadeSolution {N : ℕ} {α β φ : Fin N → ℝ} {x₀ : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} (hx₀ : ContDiffOn ℝ ∞ x₀ (Ici 0))
    (hpole : ∀ t ≥ 0, ∀ i, |x t i| < 2 * β i - 1)
    (hsol : IsPathwayCascadeSolution α β φ x₀ x) :
    ContDiffOn ℝ ∞ x (Ici 0) := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    push_cast
    rw [contDiffOn_zero]
    exact continuousOn_pi.mpr fun i ↦ hsol.continuousOn_coord i
  | succ n ih =>
    refine contDiffOn_pi.mpr fun i ↦ ?_
    push_cast
    rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht ↦ (hsol t ht i).differentiableAt.differentiableWithinAt, ?_⟩
    have hu_smooth : ContDiffOn ℝ n (fun t ↦ pathwayUpstream (x₀ t) (x t) i) (Ici 0) := by
      have hfn : (fun t ↦ pathwayUpstream (x₀ t) (x t) i) =
          if (i : ℕ) = 0 then x₀ else fun t ↦ x t ⟨(i : ℕ) - 1, by omega⟩ := by
        ext t; rw [pathwayUpstream_def]; split_ifs <;> rfl
      rw [hfn]; split_ifs
      · exact hx₀.of_le (by simp)
      · exact (contDiffOn_pi.mp ih) _
    have hx_smooth : ContDiffOn ℝ n (fun t ↦ x t i) (Ici 0) := (contDiffOn_pi.mp ih) i
    have hrhs : ContDiffOn ℝ n
        ((fun p : ℝ × ℝ ↦ pathwayEdgeRate (α i) (β i) (φ i) p.1 p.2) ∘
          fun t ↦ (pathwayUpstream (x₀ t) (x t) i, x t i)) (Ici 0) :=
      ((contDiffOn_pathwayEdgeRate_open (α i) (β i) (φ i)).of_le (by simp)).comp
        (hu_smooth.prodMk hx_smooth) fun t ht ↦ hpole t ht i
    exact ⟨fun hω ↦ by simp at hω,
      hrhs.congr fun t ht ↦ ((hsol t ht i).hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Ici 0 t ht)⟩

/-- **Reflection conjugacy of the `N`-node pathway cascade**: negating the bias profile `φ`,
boundary stimulus `x₀`, and trajectory `x` preserves `ODE.IsPathwayCascadeSolution`. -/
theorem isPathwayCascadeSolution_neg_iff {N : ℕ} (α β φ : Fin N → ℝ) (x₀ : ℝ → ℝ)
    (x : ℝ → Fin N → ℝ) :
    IsPathwayCascadeSolution α β (-φ) (-x₀) (-x) ↔ IsPathwayCascadeSolution α β φ x₀ x :=
  ⟨fun h t ht i ↦ by
    simpa [Pi.neg_apply, pathwayUpstream_neg, pathwayEdgeRate_neg] using
      hasDerivAt_neg_fun (h t ht i),
   fun h t ht i ↦ by
    simpa [Pi.neg_apply, pathwayUpstream_neg, pathwayEdgeRate_neg] using
      hasDerivAt_neg_fun (h t ht i)⟩

/-- **Temporal scaling equivalence of the `N`-node pathway cascade**: for `0 < κ`, rescaling time
by `t ↦ κ * t` is equivalent to multiplying every catalytic timescale `α i` by `κ`. -/
theorem isPathwayCascadeSolution_comp_mul {N : ℕ} {κ : ℝ} (hκ : 0 < κ) (α β φ : Fin N → ℝ)
    (x₀ : ℝ → ℝ) (x : ℝ → Fin N → ℝ) :
    IsPathwayCascadeSolution (fun i ↦ κ * α i) β φ (fun t ↦ x₀ (κ * t)) (fun t ↦ x (κ * t)) ↔
      IsPathwayCascadeSolution α β φ x₀ x := by
  have hfwd : ∀ {c : ℝ}, 0 < c → ∀ {α' : Fin N → ℝ} {x₀' : ℝ → ℝ} {y : ℝ → Fin N → ℝ},
      IsPathwayCascadeSolution α' β φ x₀' y →
      IsPathwayCascadeSolution (fun i ↦ c * α' i) β φ (fun t ↦ x₀' (c * t))
        (fun t ↦ y (c * t)) := by
    intro c hc α' x₀' y hy t ht i
    have hct : 0 ≤ c * t := mul_nonneg hc.le ht
    have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    exact ((hy (c * t) hct i).comp t hlin).congr_deriv (by rw [pathwayEdgeRate_mul_alpha, mul_comm])
  refine ⟨fun h ↦ ?_, hfwd hκ⟩
  have hinv := hfwd (inv_pos.mpr hκ) h
  simpa [inv_mul_cancel_left₀ hκ.ne', mul_inv_cancel_left₀ hκ.ne'] using hinv

/-! ### 3. Uniform Steady States & Transcritical Bifurcations -/

/-- Autonomous right-hand side of the spatially uniform pathway ODE `dx/dt = f(x, x)` obtained
by setting `x_i = x_{i-1} = x` across a homogeneous cascade. -/
def uniformPathwayRate (α β φ x : ℝ) : ℝ :=
  α * β * (1 - x ^ 2) * (x + φ * (2 * β - 1)) / (2 * ((2 * β - 1) ^ 2 - x ^ 2))

/-- Explicit formula for `ODE.uniformPathwayRate`. -/
theorem uniformPathwayRate_def (α β φ x : ℝ) :
    uniformPathwayRate α β φ x =
      α * β * (1 - x ^ 2) * (x + φ * (2 * β - 1)) / (2 * ((2 * β - 1) ^ 2 - x ^ 2)) :=
  rfl

/-- **Uniform cascade reduction**: away from the denominator poles `x ^ 2 = (2 * β - 1) ^ 2`,
evaluating `ODE.pathwayEdgeRate` on equal upstream and downstream states `(x, x)` yields
`ODE.uniformPathwayRate`. -/
theorem pathwayEdgeRate_self_eq_uniformPathwayRate {β x : ℝ} (hx : x ^ 2 ≠ (2 * β - 1) ^ 2)
    (α φ : ℝ) :
    pathwayEdgeRate α β φ x x = uniformPathwayRate α β φ x := by
  have hd1 : 2 * β - (1 + x) ≠ 0 := fun h ↦ hx (by linear_combination -(2 * β - 1 + x) * h)
  have hd2 : 2 * β - (1 - x) ≠ 0 := fun h ↦ hx (by linear_combination -(2 * β - 1 - x) * h)
  have hden : 2 * ((2 * β - 1) ^ 2 - x ^ 2) =
      2 * (2 * β - (1 + x)) * (2 * β - (1 - x)) := by ring
  rw [pathwayEdgeRate_def, uniformPathwayRate_def, hden, ← mul_div_assoc, ← mul_div_assoc,
    div_sub_div _ _ hd1 hd2,
    div_eq_div_iff (mul_ne_zero hd1 hd2) (mul_ne_zero (mul_ne_zero two_ne_zero hd1) hd2)]
  ring

/-- Uniform cascade reduction `pathwayEdgeRate α β φ x x = uniformPathwayRate α β φ x` whenever
`|x| < 2 * β - 1`. -/
theorem pathwayEdgeRate_self_eq_uniformPathwayRate_of_abs_lt {β x : ℝ} (hx : |x| < 2 * β - 1)
    (α φ : ℝ) :
    pathwayEdgeRate α β φ x x = uniformPathwayRate α β φ x := by
  refine pathwayEdgeRate_self_eq_uniformPathwayRate (fun hsq ↦ ?_) α φ
  have hpos : 0 < 2 * β - 1 := (abs_nonneg x).trans_lt hx
  have habs : |x| = 2 * β - 1 := by
    have := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hpos.le] at this
  exact hx.ne habs

/-- Uniform cascade reduction `pathwayEdgeRate α β φ x x = uniformPathwayRate α β φ x` on `[-1, 1]`
whenever `1 < β`. -/
theorem pathwayEdgeRate_self_eq_uniformPathwayRate_of_mem_Icc {β x : ℝ} (hβ : 1 < β)
    (hx : x ∈ Icc (-1) 1) (α φ : ℝ) :
    pathwayEdgeRate α β φ x x = uniformPathwayRate α β φ x :=
  pathwayEdgeRate_self_eq_uniformPathwayRate_of_abs_lt
    (abs_lt_two_mul_sub_one_of_mem_Icc hβ hx) α φ

/-- Critical transcritical-bifurcation bias threshold `φ_c(β) = 1 / (2 * β - 1)`. -/
def pathwayCriticalBias (β : ℝ) : ℝ := 1 / (2 * β - 1)

/-- Explicit formula for `ODE.pathwayCriticalBias`. -/
theorem pathwayCriticalBias_def (β : ℝ) : pathwayCriticalBias β = 1 / (2 * β - 1) := rfl

/-- Positivity of `ODE.pathwayCriticalBias` for `1 < β`. -/
theorem pathwayCriticalBias_pos {β : ℝ} (hβ : 1 < β) : 0 < pathwayCriticalBias β := by
  rw [pathwayCriticalBias_def]; exact one_div_pos.mpr (by linarith)

/-- For `1 < β`, the critical bias threshold satisfies `pathwayCriticalBias β < 1`. -/
theorem pathwayCriticalBias_lt_one {β : ℝ} (hβ : 1 < β) : pathwayCriticalBias β < 1 := by
  rw [pathwayCriticalBias_def, div_lt_one (by linarith)]; linarith

/-- Candidate interior steady state (separatrix) `ξ(β, φ) = -φ * (2 * β - 1)` of the uniform
pathway ODE. -/
def pathwaySeparatrix (β φ : ℝ) : ℝ := -φ * (2 * β - 1)

/-- Explicit formula for `ODE.pathwaySeparatrix`. -/
theorem pathwaySeparatrix_def (β φ : ℝ) : pathwaySeparatrix β φ = -φ * (2 * β - 1) := rfl

@[simp, grind =]
theorem pathwaySeparatrix_zero (β : ℝ) : pathwaySeparatrix β 0 = 0 := by simp [pathwaySeparatrix]

@[simp, grind =]
theorem pathwaySeparatrix_neg (β φ : ℝ) :
    pathwaySeparatrix β (-φ) = -pathwaySeparatrix β φ := by
  rw [pathwaySeparatrix_def, pathwaySeparatrix_def]; ring

/-- At the upper critical bias `φ = pathwayCriticalBias β`, the separatrix collides with the lower
boundary equilibrium `-1`. -/
theorem pathwaySeparatrix_criticalBias {β : ℝ} (hβ : 2 * β - 1 ≠ 0) :
    pathwaySeparatrix β (pathwayCriticalBias β) = -1 := by
  rw [pathwaySeparatrix_def, pathwayCriticalBias_def]; field_simp

/-- At the lower critical bias `φ = -pathwayCriticalBias β`, the separatrix collides with the upper
boundary equilibrium `1`. -/
theorem pathwaySeparatrix_neg_criticalBias {β : ℝ} (hβ : 2 * β - 1 ≠ 0) :
    pathwaySeparatrix β (-pathwayCriticalBias β) = 1 := by
  rw [pathwaySeparatrix_neg, pathwaySeparatrix_criticalBias hβ, neg_neg]

@[simp, grind =]
theorem uniformPathwayRate_one (α β φ : ℝ) : uniformPathwayRate α β φ 1 = 0 := by
  simp [uniformPathwayRate]

@[simp, grind =]
theorem uniformPathwayRate_neg_one (α β φ : ℝ) : uniformPathwayRate α β φ (-1) = 0 := by
  simp [uniformPathwayRate]

@[simp, grind =]
theorem uniformPathwayRate_separatrix (α β φ : ℝ) :
    uniformPathwayRate α β φ (pathwaySeparatrix β φ) = 0 := by
  rw [uniformPathwayRate_def, pathwaySeparatrix_def]
  have h : -φ * (2 * β - 1) + φ * (2 * β - 1) = 0 := by ring
  rw [h, mul_zero, zero_div]

@[simp, grind =]
theorem uniformPathwayRate_neg (α β φ x : ℝ) :
    uniformPathwayRate α β (-φ) (-x) = -uniformPathwayRate α β φ x := by
  rw [uniformPathwayRate_def, uniformPathwayRate_def]; ring

@[simp, grind =]
theorem uniformPathwayRate_mul_alpha (κ α β φ x : ℝ) :
    uniformPathwayRate (κ * α) β φ x = κ * uniformPathwayRate α β φ x := by
  rw [uniformPathwayRate_def, uniformPathwayRate_def]; ring

private lemma uniform_denom_pos_of_abs_lt {β x : ℝ} (hx : |x| < 2 * β - 1) :
    0 < 2 * ((2 * β - 1) ^ 2 - x ^ 2) := by
  have h1 := pathway_denom_add_pos_of_abs_lt hx
  have h2 := pathway_denom_sub_pos_of_abs_lt hx
  have heq : 2 * ((2 * β - 1) ^ 2 - x ^ 2) = 2 * (2 * β - (1 + x)) * (2 * β - (1 - x)) := by ring
  rw [heq]; positivity

/-- **Complete classification of uniform candidate equilibria**: for `0 < α`, `1 < β`, and
`|x| < 2 * β - 1`, `uniformPathwayRate α β φ x = 0` holds if and only if `x = 1`, `x = -1`, or
`x = pathwaySeparatrix β φ`. -/
theorem uniformPathwayRate_eq_zero_iff {α β φ x : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (hx : |x| < 2 * β - 1) :
    uniformPathwayRate α β φ x = 0 ↔ x = 1 ∨ x = -1 ∨ x = pathwaySeparatrix β φ := by
  have hd : 2 * ((2 * β - 1) ^ 2 - x ^ 2) ≠ 0 := (uniform_denom_pos_of_abs_lt hx).ne'
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  constructor
  · intro hz
    rw [uniformPathwayRate_def, div_eq_zero_iff] at hz
    have hnum := hz.resolve_right hd
    have hfac : (1 - x) * ((1 + x) * (x - pathwaySeparatrix β φ)) = 0 := by
      have hαβ : α * β ≠ 0 := mul_ne_zero hα.ne' hβ0.ne'
      apply mul_left_cancel₀ hαβ
      rw [pathwaySeparatrix_def]
      linear_combination hnum
    rcases mul_eq_zero.mp hfac with h1 | hrest
    · exact Or.inl (by linarith)
    · rcases mul_eq_zero.mp hrest with h2 | h3
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
  · rintro (rfl | rfl | rfl) <;> simp

/-- On the open state interval `(-1, 1)`, `ODE.uniformPathwayRate` is strictly positive if and only
if `pathwaySeparatrix β φ < x` (for `0 < α` and `1 < β`). -/
theorem uniformPathwayRate_pos_iff_of_mem_Ioo {α β φ x : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (hx : x ∈ Ioo (-1) 1) :
    0 < uniformPathwayRate α β φ x ↔ pathwaySeparatrix β φ < x := by
  have hd : 0 < 2 * ((2 * β - 1) ^ 2 - x ^ 2) :=
    uniform_denom_pos_of_abs_lt (abs_lt_two_mul_sub_one_of_mem_Icc hβ (Ioo_subset_Icc_self hx))
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hpref : 0 < α * β * (1 - x ^ 2) := by positivity
  rw [uniformPathwayRate_def, pathwaySeparatrix_def, div_pos_iff_of_pos_right hd,
    mul_pos_iff_of_pos_left hpref]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- On the open state interval `(-1, 1)`, `ODE.uniformPathwayRate` is strictly negative if and only
if `x < pathwaySeparatrix β φ` (for `0 < α` and `1 < β`). -/
theorem uniformPathwayRate_neg_iff_of_mem_Ioo {α β φ x : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (hx : x ∈ Ioo (-1) 1) :
    uniformPathwayRate α β φ x < 0 ↔ x < pathwaySeparatrix β φ := by
  have h := uniformPathwayRate_pos_iff_of_mem_Ioo hα hβ (φ := -φ)
    (x := -x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [uniformPathwayRate_neg, pathwaySeparatrix_neg] at h
  exact ⟨fun hn ↦ by linarith [h.mp (neg_pos.mpr hn)], fun hl ↦ neg_pos.mp (h.mpr (by linarith))⟩

/-- **Interior separatrix criterion**: for `1 < β`, `pathwaySeparatrix β φ ∈ (-1, 1)` holds if and
only if `-pathwayCriticalBias β < φ ∧ φ < pathwayCriticalBias β` (Region 2). -/
theorem pathwaySeparatrix_mem_Ioo_iff {β φ : ℝ} (hβ : 1 < β) :
    pathwaySeparatrix β φ ∈ Ioo (-1) 1 ↔
      -pathwayCriticalBias β < φ ∧ φ < pathwayCriticalBias β := by
  have hB : 0 < 2 * β - 1 := by linarith
  have hneg : -(1 / (2 * β - 1)) = (-1) / (2 * β - 1) := by ring
  rw [pathwaySeparatrix_def, pathwayCriticalBias_def, mem_Ioo, hneg, div_lt_iff₀ hB, lt_div_iff₀ hB]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma hasDerivAt_zero_factor_mul {f g : ℝ → ℝ} {r f' g' : ℝ}
    (hfr : f r = 0) (hf : HasDerivAt f f' r) (hg : HasDerivAt g g' r) :
    HasDerivAt (fun x ↦ f x * g x) (f' * g r) r :=
  (hf.mul hg).congr_deriv (by rw [hfr, zero_mul, add_zero])

/-- Exact linear stability derivative of `ODE.uniformPathwayRate` at the active equilibrium
`x = 1` for `1 < β`. -/
theorem hasDerivAt_uniformPathwayRate_one {β : ℝ} (hβ : 1 < β) (α φ : ℝ) :
    HasDerivAt (uniformPathwayRate α β φ)
      (-α * (1 + φ * (2 * β - 1)) / (4 * (β - 1))) 1 := by
  have hβ1 : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
  have hd : 2 * ((2 * β - 1) ^ 2 - (1 : ℝ) ^ 2) ≠ 0 := by nlinarith
  let g : ℝ → ℝ := fun x ↦
    α * β * (1 + x) * (x + φ * (2 * β - 1)) / (2 * ((2 * β - 1) ^ 2 - x ^ 2))
  have hg_diff : DifferentiableAt ℝ g 1 := by
    dsimp [g]; exact DifferentiableAt.div (by fun_prop) (by fun_prop) hd
  have hf : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 1 :=
    ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 1)).congr_deriv (by ring)
  have hprod := hasDerivAt_zero_factor_mul (sub_self 1) hf hg_diff.hasDerivAt
  refine (hprod.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)).congr_deriv ?_
  · dsimp [g]; rw [uniformPathwayRate_def]; ring
  · dsimp [g]
    rw [← mul_div_assoc, div_eq_div_iff hd (mul_ne_zero four_ne_zero hβ1)]
    ring

/-- At `x = 1` (`0 < α`, `1 < β`), the linear stability eigenvalue is strictly negative (linearly
stable active equilibrium) if and only if `-pathwayCriticalBias β < φ`. -/
theorem deriv_uniformPathwayRate_one_neg_iff {α β φ : ℝ} (hα : 0 < α) (hβ : 1 < β) :
    deriv (uniformPathwayRate α β φ) 1 < 0 ↔ -pathwayCriticalBias β < φ := by
  rw [(hasDerivAt_uniformPathwayRate_one hβ α φ).deriv, pathwayCriticalBias_def]
  have hB : 0 < 2 * β - 1 := by linarith
  have hd : 0 < 4 * (β - 1) := by linarith
  have hneg : -(1 / (2 * β - 1)) = (-1) / (2 * β - 1) := by ring
  rw [div_lt_iff₀ hd, zero_mul, hneg, div_lt_iff₀ hB]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- At `x = 1` (`0 < α`, `1 < β`), the linear stability eigenvalue vanishes precisely at the lower
transcritical bifurcation point `φ = -pathwayCriticalBias β`. -/
theorem deriv_uniformPathwayRate_one_eq_zero_iff {α β φ : ℝ} (hα : 0 < α) (hβ : 1 < β) :
    deriv (uniformPathwayRate α β φ) 1 = 0 ↔ φ = -pathwayCriticalBias β := by
  rw [(hasDerivAt_uniformPathwayRate_one hβ α φ).deriv, pathwayCriticalBias_def]
  have hB : 2 * β - 1 ≠ 0 := by linarith
  have hd : 4 * (β - 1) ≠ 0 := by linarith
  rw [div_eq_zero_iff]
  simp only [hd, or_false]
  constructor <;> intro h
  · have hlin : 1 + φ * (2 * β - 1) = 0 := by nlinarith [hα]
    field_simp; linarith
  · rw [h]; field_simp; ring

/-- At `x = 1` (`0 < α`, `1 < β`), the linear stability eigenvalue is strictly positive (linearly
unstable active equilibrium) if and only if `φ < -pathwayCriticalBias β` (Region 1). -/
theorem deriv_uniformPathwayRate_one_pos_iff {α β φ : ℝ} (hα : 0 < α) (hβ : 1 < β) :
    0 < deriv (uniformPathwayRate α β φ) 1 ↔ φ < -pathwayCriticalBias β := by
  rw [(hasDerivAt_uniformPathwayRate_one hβ α φ).deriv, pathwayCriticalBias_def]
  have hB : 0 < 2 * β - 1 := by linarith
  have hd : 0 < 4 * (β - 1) := by linarith
  have hneg : -(1 / (2 * β - 1)) = (-1) / (2 * β - 1) := by ring
  rw [div_pos_iff_of_pos_right hd, hneg, lt_div_iff₀ hB]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Exact linear stability derivative of `ODE.uniformPathwayRate` at the inactive equilibrium
`x = -1` for `1 < β`. -/
theorem hasDerivAt_uniformPathwayRate_neg_one {β : ℝ} (hβ : 1 < β) (α φ : ℝ) :
    HasDerivAt (uniformPathwayRate α β φ)
      (α * (φ * (2 * β - 1) - 1) / (4 * (β - 1))) (-1) := by
  have hβ1 : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
  have hd : 2 * ((2 * β - 1) ^ 2 - (-1 : ℝ) ^ 2) ≠ 0 := by nlinarith
  let g : ℝ → ℝ := fun x ↦
    α * β * (1 - x) * (x + φ * (2 * β - 1)) / (2 * ((2 * β - 1) ^ 2 - x ^ 2))
  have hg_diff : DifferentiableAt ℝ g (-1) := by
    dsimp [g]; exact DifferentiableAt.div (by fun_prop) (by fun_prop) hd
  have hf : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 (-1) := by
    simpa using (hasDerivAt_id (-1 : ℝ)).const_add 1
  have hprod := hasDerivAt_zero_factor_mul (by ring) hf hg_diff.hasDerivAt
  refine (hprod.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)).congr_deriv ?_
  · dsimp [g]; rw [uniformPathwayRate_def]; ring
  · dsimp [g]
    rw [← mul_div_assoc, div_eq_div_iff hd (mul_ne_zero four_ne_zero hβ1)]
    ring

/-- At `x = -1` (`0 < α`, `1 < β`), the linear stability eigenvalue is strictly negative (linearly
stable inactive equilibrium) if and only if `φ < pathwayCriticalBias β`. -/
theorem deriv_uniformPathwayRate_neg_one_neg_iff {α β φ : ℝ} (hα : 0 < α) (hβ : 1 < β) :
    deriv (uniformPathwayRate α β φ) (-1) < 0 ↔ φ < pathwayCriticalBias β := by
  rw [(hasDerivAt_uniformPathwayRate_neg_one hβ α φ).deriv, pathwayCriticalBias_def]
  have hB : 0 < 2 * β - 1 := by linarith
  have hd : 0 < 4 * (β - 1) := by linarith
  rw [div_lt_iff₀ hd, zero_mul, lt_div_iff₀ hB]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- At `x = -1` (`0 < α`, `1 < β`), the linear stability eigenvalue vanishes precisely at the upper
transcritical bifurcation point `φ = pathwayCriticalBias β`. -/
theorem deriv_uniformPathwayRate_neg_one_eq_zero_iff {α β φ : ℝ} (hα : 0 < α) (hβ : 1 < β) :
    deriv (uniformPathwayRate α β φ) (-1) = 0 ↔ φ = pathwayCriticalBias β := by
  rw [(hasDerivAt_uniformPathwayRate_neg_one hβ α φ).deriv, pathwayCriticalBias_def]
  have hB : 2 * β - 1 ≠ 0 := by linarith
  have hd : 4 * (β - 1) ≠ 0 := by linarith
  rw [div_eq_zero_iff]
  simp only [hd, or_false]
  constructor <;> intro h
  · have hlin : φ * (2 * β - 1) - 1 = 0 := by nlinarith [hα]
    field_simp; linarith
  · rw [h]; field_simp; ring

/-- At `x = -1` (`0 < α`, `1 < β`), the linear stability eigenvalue is strictly positive (linearly
unstable inactive equilibrium) if and only if `pathwayCriticalBias β < φ` (Region 3). -/
theorem deriv_uniformPathwayRate_neg_one_pos_iff {α β φ : ℝ} (hα : 0 < α) (hβ : 1 < β) :
    0 < deriv (uniformPathwayRate α β φ) (-1) ↔ pathwayCriticalBias β < φ := by
  rw [(hasDerivAt_uniformPathwayRate_neg_one hβ α φ).deriv, pathwayCriticalBias_def]
  have hB : 0 < 2 * β - 1 := by linarith
  have hd : 0 < 4 * (β - 1) := by linarith
  rw [div_pos_iff_of_pos_right hd, div_lt_iff₀ hB]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma uniform_separatrix_denom_pos {β φ : ℝ} (hβ : 1 < β) (hφ : |φ| < 1) :
    0 < 2 * ((2 * β - 1) ^ 2 - (pathwaySeparatrix β φ) ^ 2) := by
  have hB : 0 < 2 * β - 1 := by linarith
  have hφ2 : φ ^ 2 < 1 := by nlinarith [abs_lt.mp hφ]
  rw [pathwaySeparatrix_def]
  have heq : 2 * ((2 * β - 1) ^ 2 - (-φ * (2 * β - 1)) ^ 2) =
      2 * (2 * β - 1) ^ 2 * (1 - φ ^ 2) := by ring
  rw [heq]
  exact mul_pos (by positivity) (by linarith)

/-- Exact linear stability derivative of `ODE.uniformPathwayRate` at the separatrix
`pathwaySeparatrix β φ` whenever `1 < β` and `|φ| < 1`. -/
theorem hasDerivAt_uniformPathwayRate_separatrix {β φ : ℝ} (hβ : 1 < β) (hφ : |φ| < 1) (α : ℝ) :
    HasDerivAt (uniformPathwayRate α β φ)
      (α * β * (1 - (pathwaySeparatrix β φ) ^ 2) /
        (2 * ((2 * β - 1) ^ 2 - (pathwaySeparatrix β φ) ^ 2)))
      (pathwaySeparatrix β φ) := by
  have hd : 2 * ((2 * β - 1) ^ 2 - (pathwaySeparatrix β φ) ^ 2) ≠ 0 :=
    (uniform_separatrix_denom_pos hβ hφ).ne'
  let g : ℝ → ℝ := fun x ↦ α * β * (1 - x ^ 2) / (2 * ((2 * β - 1) ^ 2 - x ^ 2))
  have hg_diff : DifferentiableAt ℝ g (pathwaySeparatrix β φ) := by
    dsimp [g]; exact DifferentiableAt.div (by fun_prop) (by fun_prop) hd
  have hf : HasDerivAt (fun x : ℝ ↦ x + φ * (2 * β - 1)) 1 (pathwaySeparatrix β φ) := by
    simpa using (hasDerivAt_id (pathwaySeparatrix β φ)).add_const (φ * (2 * β - 1))
  have hprod := hasDerivAt_zero_factor_mul (by rw [pathwaySeparatrix_def]; ring) hf
    hg_diff.hasDerivAt
  refine (hprod.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)).congr_deriv ?_
  · dsimp [g]; rw [uniformPathwayRate_def]; ring
  · dsimp [g]; ring

/-- For `0 < α`, `1 < β`, and `|φ| < 1`, the separatrix `pathwaySeparatrix β φ` is linearly
unstable (`deriv > 0`) if and only if `-pathwayCriticalBias β < φ ∧ φ < pathwayCriticalBias β`
(Region 2). -/
theorem deriv_uniformPathwayRate_separatrix_pos_iff {α β φ : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (hφ : |φ| < 1) :
    0 < deriv (uniformPathwayRate α β φ) (pathwaySeparatrix β φ) ↔
      -pathwayCriticalBias β < φ ∧ φ < pathwayCriticalBias β := by
  rw [(hasDerivAt_uniformPathwayRate_separatrix hβ hφ α).deriv, ← pathwaySeparatrix_mem_Ioo_iff hβ]
  have hd := uniform_separatrix_denom_pos hβ hφ
  rw [div_pos_iff_of_pos_right hd, mul_pos_iff_of_pos_left (mul_pos hα (zero_lt_one.trans hβ)),
    mem_Ioo]
  exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by nlinarith⟩

/-- For `0 < α`, `1 < β`, and `|φ| < 1`, the separatrix eigenvalue vanishes precisely at the two
transcritical bifurcation values `φ = pathwayCriticalBias β` and `φ = -pathwayCriticalBias β`. -/
theorem deriv_uniformPathwayRate_separatrix_eq_zero_iff {α β φ : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (hφ : |φ| < 1) :
    deriv (uniformPathwayRate α β φ) (pathwaySeparatrix β φ) = 0 ↔
      φ = pathwayCriticalBias β ∨ φ = -pathwayCriticalBias β := by
  rw [(hasDerivAt_uniformPathwayRate_separatrix hβ hφ α).deriv]
  have hB : 0 < 2 * β - 1 := by linarith
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hd := (uniform_separatrix_denom_pos hβ hφ).ne'
  rw [div_eq_zero_iff]
  simp only [hd, or_false, mul_eq_zero, hα.ne', hβ0.ne', false_or]
  rw [pathwaySeparatrix_def, pathwayCriticalBias_def]
  have hfac : 1 - (-φ * (2 * β - 1)) ^ 2 =
      (1 - φ * (2 * β - 1)) * (1 + φ * (2 * β - 1)) := by ring
  rw [hfac, mul_eq_zero]
  constructor
  · rintro (h1 | h2)
    · left; field_simp; linarith
    · right; field_simp; linarith
  · rintro (rfl | rfl)
    · left; field_simp; ring
    · right; field_simp; ring

/-- Transcritical exchange of stability for `0 < α`, `1 < β`, and `|φ| < 1`: outside the bistable
window, `pathwayCriticalBias β < |φ|` makes the unphysical exterior equilibrium
`pathwaySeparatrix β φ` linearly stable (`deriv < 0`). -/
theorem deriv_uniformPathwayRate_separatrix_neg_iff {α β φ : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (hφ : |φ| < 1) :
    deriv (uniformPathwayRate α β φ) (pathwaySeparatrix β φ) < 0 ↔
      pathwayCriticalBias β < |φ| := by
  rw [(hasDerivAt_uniformPathwayRate_separatrix hβ hφ α).deriv]
  have hB : 0 < 2 * β - 1 := by linarith
  have hpos_ab : 0 < α * β := mul_pos hα (zero_lt_one.trans hβ)
  have hd := uniform_separatrix_denom_pos hβ hφ
  rw [div_lt_iff₀ hd, zero_mul, pathwaySeparatrix_def, pathwayCriticalBias_def, div_lt_iff₀ hB]
  constructor
  · intro h1
    have hsq : 1 < (-φ * (2 * β - 1)) ^ 2 := by nlinarith
    have := Real.sqrt_lt_sqrt zero_le_one hsq
    rwa [Real.sqrt_one, Real.sqrt_sq_eq_abs, abs_mul, abs_neg, abs_of_pos hB] at this
  · intro habs
    have hsq : 1 < (|φ| * (2 * β - 1)) ^ 2 := by nlinarith [abs_nonneg φ]
    have heq : (|φ| * (2 * β - 1)) ^ 2 = (-φ * (2 * β - 1)) ^ 2 := by
      rw [mul_pow, sq_abs, mul_pow, neg_sq]
    rw [heq] at hsq
    nlinarith

/-! ### 4. Global Nonlinear Trajectory Existence and Convergence Across Regions 1–3 -/

private lemma exists_lipschitzWith_clamped_uniformPathwayRate {β : ℝ} (hβ : 1 < β) (α φ : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun z ↦ uniformPathwayRate α β φ (clampUnit z)) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_pathwayEdgeRate hβ α φ
  refine ⟨K, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  let p₁ : ℝ × ℝ := (clampUnit y₁, clampUnit y₁)
  let p₂ : ℝ × ℝ := (clampUnit y₂, clampUnit y₂)
  have hp₁ : p₁ ∈ Icc (-1) 1 ×ˢ Icc (-1) 1 := ⟨clampUnit_mem_Icc y₁, clampUnit_mem_Icc y₁⟩
  have hp₂ : p₂ ∈ Icc (-1) 1 ×ˢ Icc (-1) 1 := ⟨clampUnit_mem_Icc y₂, clampUnit_mem_Icc y₂⟩
  rw [← pathwayEdgeRate_self_eq_uniformPathwayRate_of_mem_Icc hβ (clampUnit_mem_Icc y₁),
    ← pathwayEdgeRate_self_eq_uniformPathwayRate_of_mem_Icc hβ (clampUnit_mem_Icc y₂)]
  refine (hK.dist_le_mul p₁ hp₁ p₂ hp₂).trans (mul_le_mul_of_nonneg_left ?_ K.2)
  simpa [p₁, p₂, Prod.dist_eq, Real.dist_eq] using abs_clampUnit_sub_le y₁ y₂

/-- **Global forward existence in `[-1, 1]` for the uniform pathway ODE**: for `1 < β`, any real
parameters `α, φ : ℝ`, and any initial state `x₀ ∈ [-1, 1]`, there exists a trajectory `x : ℝ → ℝ`
with `x 0 = x₀`, `x t ∈ [-1, 1]` for all `t ≥ 0`, and `dx/dt = uniformPathwayRate α β φ (x t)`
for all `t ≥ 0`. -/
theorem exists_uniformPathwayRate_solution {β : ℝ} (hβ : 1 < β) (α φ : ℝ)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-1) 1) :
    ∃ x : ℝ → ℝ, x 0 = x₀ ∧ (∀ t ≥ 0, x t ∈ Icc (-1) 1) ∧
      ∀ t ≥ 0, HasDerivAt x (uniformPathwayRate α β φ (x t)) t := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_clamped_uniformPathwayRate hβ α φ
  let w : ℝ → ℝ := fun z ↦ uniformPathwayRate α β φ (clampUnit z)
  let x : ℝ → ℝ := fun t ↦ TauCeti.flowOfLipschitz w hK t x₀
  have hx_zero : x 0 = x₀ := Flow.map_zero_apply _ _
  have hderiv : ∀ t : ℝ, HasDerivAt x (w (x t)) t := TauCeti.hasDerivAt_flowOfLipschitz hK x₀
  have hw_ulip : ∀ (T : ℝ), ∀ s ∈ Ioo 0 T, ∀ y₁ y₂, y₂ ≤ y₁ →
      w y₁ - w y₂ ≤ (K : ℝ) * (y₁ - y₂) := fun _ _ _ y₁ y₂ hy ↦
    (le_abs_self _).trans (by
      simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy)] using hK.dist_le_mul y₁ y₂)
  have hx_mem : ∀ t ≥ 0, x t ∈ Icc (-1) 1 := fun T hT ↦ by
    have hxc : ContinuousOn x (Icc 0 T) := fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt
    refine ⟨ODE.ode_comparison_le_of_le (F := fun _ z ↦ w z) K.2 continuousOn_const hxc
        (fun s _ ↦ hasDerivAt_const s (-1 : ℝ)) (fun s _ ↦ hderiv s) (hw_ulip T)
        (fun _ _ ↦ by dsimp [w]; rw [clampUnit_eq_of_mem_Icc ⟨le_rfl, by norm_num⟩,
          uniformPathwayRate_neg_one]) (fun _ _ ↦ le_rfl) (hx_zero ▸ hx₀.1) T ⟨hT, le_rfl⟩,
      ODE.ode_comparison_le_of_le (F := fun _ z ↦ w z) K.2 hxc continuousOn_const
        (fun s _ ↦ hderiv s) (fun s _ ↦ hasDerivAt_const s (1 : ℝ)) (hw_ulip T) (fun _ _ ↦ le_rfl)
        (fun _ _ ↦ by dsimp [w]; rw [clampUnit_eq_of_mem_Icc ⟨by norm_num, le_rfl⟩,
          uniformPathwayRate_one]) (hx_zero ▸ hx₀.2) T ⟨hT, le_rfl⟩⟩
  refine ⟨x, hx_zero, hx_mem, fun t ht ↦ ?_⟩
  have hw_eq : w (x t) = uniformPathwayRate α β φ (x t) := by
    dsimp [w]; rw [clampUnit_eq_of_mem_Icc (hx_mem t ht)]
  exact hw_eq ▸ hderiv t

private lemma tendsto_neg_one_of_neg_on_Ioo {α β φ b : ℝ} {x : ℝ → ℝ} (hβ : 1 < β)
    (hb_le : b ≤ 1) (hfb_neg : ∀ z ∈ Ioo (-1) b, uniformPathwayRate α β φ z < 0)
    (hx_sub : ∀ t ≥ 0, x t ∈ Ico (-1) b)
    (hsol : ∀ t ≥ 0, HasDerivAt x (uniformPathwayRate α β φ (x t)) t) :
    Tendsto x atTop (𝓝 (-1)) := by
  have hx_nonpos : ∀ t ≥ 0, uniformPathwayRate α β φ (x t) ≤ 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le (hx_sub t ht).1 with h1 | h1
    · rw [← h1, uniformPathwayRate_neg_one]
    · exact (hfb_neg (x t) ⟨h1, (hx_sub t ht).2⟩).le
  have hanti : AntitoneOn x (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht ↦ (hsol t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hsol t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by rw [(hsol t (interior_subset ht)).deriv]; exact hx_nonpos t (interior_subset ht)
  let y : ℝ → ℝ := fun t ↦ x (max t 0)
  have hy_anti : Antitone y := fun s t hst ↦
    hanti (le_max_right s 0) (le_max_right t 0) (max_le_max_right 0 hst)
  have hy_bdd : BddBelow (range y) :=
    ⟨-1, by rintro _ ⟨t, rfl⟩; exact (hx_sub _ (le_max_right t 0)).1⟩
  have hy_tend : Tendsto y atTop (𝓝 (⨅ t, y t)) := tendsto_atTop_ciInf hy_anti hy_bdd
  have hx_tend : Tendsto x atTop (𝓝 (⨅ t, y t)) :=
    hy_tend.congr' (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht; simp [y, max_eq_left ht])
  set L : ℝ := ⨅ t, y t
  have hL_ge : -1 ≤ L := ge_of_tendsto hx_tend
    (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht; exact (hx_sub t ht).1)
  have hL_le : L ≤ x 0 := le_of_tendsto hx_tend
    (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht; exact hanti le_rfl ht ht)
  have hL_lt_b : L < b := hL_le.trans_lt (hx_sub 0 le_rfl).2
  suffices hL_eq : L = -1 from hL_eq ▸ hx_tend
  by_contra hne
  have hL_gt : -1 < L := lt_of_le_of_ne' hL_ge hne
  have hfL_neg : uniformPathwayRate α β φ L < 0 := hfb_neg L ⟨hL_gt, hL_lt_b⟩
  have hf_cont : ContinuousAt (uniformPathwayRate α β φ) L := by
    have hL_abs : |L| < 2 * β - 1 :=
      abs_lt_two_mul_sub_one_of_mem_Icc hβ ⟨hL_ge, hL_lt_b.le.trans hb_le⟩
    rw [funext fun z ↦ uniformPathwayRate_def α β φ z]
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (uniform_denom_pos_of_abs_lt hL_abs).ne'
  let ε : ℝ := -uniformPathwayRate α β φ L / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hev : ∀ᶠ t in atTop, uniformPathwayRate α β φ (x t) < -ε :=
    (hf_cont.tendsto.comp hx_tend).eventually (gt_mem_nhds (by dsimp [ε]; linarith))
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hev.and (Ici_mem_atTop (0 : ℝ)))
  have hT0 : 0 ≤ T := (hT T le_rfl).2
  let T₁ : ℝ := T + (x T + 2) / ε
  have hT₁_gt : T < T₁ := by
    have hxT : -1 ≤ x T := (hx_sub T hT0).1
    dsimp [T₁]; linarith [div_pos (by linarith : 0 < x T + 2) hε_pos]
  have hcomp := ODE.ode_comparison_le_of_le (a := T) (b := T₁) (K := 0) (F := fun _ _ ↦ -ε)
    le_rfl (fun s hs ↦ (hsol s (hT0.trans hs.1)).continuousAt.continuousWithinAt)
    (by fun_prop : Continuous fun s ↦ x T - ε * (s - T)).continuousOn
    (fun s hs ↦ hsol s (hT0.trans hs.1.le))
    (fun s _ ↦ ((hasDerivAt_const s (x T)).sub
      (((hasDerivAt_id s).sub_const T).const_mul ε)).congr_deriv (by ring))
    (fun _ _ _ _ _ ↦ by simp) (fun s hs ↦ (hT s hs.1.le).1.le) (fun _ _ ↦ le_rfl)
    (by simp) T₁ ⟨hT₁_gt.le, le_rfl⟩
  have hval : x T - ε * (T₁ - T) = -2 := by dsimp [T₁]; field_simp; ring
  linarith [(hx_sub T₁ (hT0.trans hT₁_gt.le)).1, hcomp, hval]

/-- **Global nonlinear convergence in Region 1 (`φ < -pathwayCriticalBias β`)**: every trajectory
of `dx/dt = uniformPathwayRate α β φ x` in `[-1, 1]` starting at `x 0 ∈ [-1, 1)` converges to the
globally attracting inactive state `-1` as `t → ∞`. -/
theorem tendsto_neg_one_of_uniformPathwayRate_region_one {α β φ : ℝ} {x : ℝ → ℝ}
    (hα : 0 < α) (hβ : 1 < β) (hφ : φ < -pathwayCriticalBias β)
    (hx_mem : ∀ t ≥ 0, x t ∈ Icc (-1) 1) (hx0 : x 0 ∈ Ico (-1) 1)
    (hsol : ∀ t ≥ 0, HasDerivAt x (uniformPathwayRate α β φ (x t)) t) :
    Tendsto x atTop (𝓝 (-1)) := by
  have hξ_gt : 1 < pathwaySeparatrix β φ := by
    have hB : 0 < 2 * β - 1 := by linarith
    have hneg : -(1 / (2 * β - 1)) = (-1) / (2 * β - 1) := by ring
    rw [pathwayCriticalBias_def, hneg, lt_div_iff₀ hB] at hφ
    rw [pathwaySeparatrix_def]; linarith
  obtain ⟨K, hK⟩ := exists_lipschitzWith_clamped_uniformPathwayRate hβ α φ
  let w : ℝ → ℝ := fun z ↦ uniformPathwayRate α β φ (clampUnit z)
  have hx_lt_one : ∀ t ≥ 0, x t < 1 := fun T hT ↦
    ODE.ode_comparison_lt_of_lt (F := fun _ z ↦ w z) K.2
      (fun s hs ↦ (hsol s hs.1).continuousAt.continuousWithinAt) continuousOn_const
      (fun s hs ↦ hsol s hs.1.le) (fun s _ ↦ hasDerivAt_const s (1 : ℝ))
      (fun _ _ y₁ y₂ ↦ by simpa [Real.dist_eq] using hK.dist_le_mul y₁ y₂)
      (fun s hs ↦ by dsimp [w]; rw [clampUnit_eq_of_mem_Icc (hx_mem s hs.1.le)])
      (fun _ _ ↦ by dsimp [w]; rw [clampUnit_eq_of_mem_Icc ⟨by norm_num, le_rfl⟩,
        uniformPathwayRate_one])
      hx0.2 T ⟨hT, le_rfl⟩
  exact tendsto_neg_one_of_neg_on_Ioo hβ le_rfl
    (fun z hz ↦ (uniformPathwayRate_neg_iff_of_mem_Ioo hα hβ hz).mpr (hz.2.trans hξ_gt))
    (fun t ht ↦ ⟨(hx_mem t ht).1, hx_lt_one t ht⟩) hsol

/-- **Global nonlinear convergence in Region 3 (`pathwayCriticalBias β < φ`)**: every trajectory
of `dx/dt = uniformPathwayRate α β φ x` in `[-1, 1]` starting at `x 0 ∈ (-1, 1]` converges to the
globally attracting active state `1` as `t → ∞`. -/
theorem tendsto_one_of_uniformPathwayRate_region_three {α β φ : ℝ} {x : ℝ → ℝ}
    (hα : 0 < α) (hβ : 1 < β) (hφ : pathwayCriticalBias β < φ)
    (hx_mem : ∀ t ≥ 0, x t ∈ Icc (-1) 1) (hx0 : x 0 ∈ Ioc (-1) 1)
    (hsol : ∀ t ≥ 0, HasDerivAt x (uniformPathwayRate α β φ (x t)) t) :
    Tendsto x atTop (𝓝 1) := by
  have hy := tendsto_neg_one_of_uniformPathwayRate_region_one hα hβ (φ := -φ)
    (x := fun t ↦ -x t) (neg_lt_neg hφ)
    (fun t ht ↦ ⟨by linarith [(hx_mem t ht).2], by linarith [(hx_mem t ht).1]⟩)
    ⟨by linarith [hx0.2], by linarith [hx0.1]⟩
    (fun t ht ↦ by simpa [uniformPathwayRate_neg] using hasDerivAt_neg_fun (hsol t ht))
  simpa using hy.neg

/-- **Region 2 lower basin convergence (`x 0 ∈ [-1, pathwaySeparatrix β φ)`)**: in the bistable
regime `-pathwayCriticalBias β < φ < pathwayCriticalBias β`, every trajectory starting strictly
below the separatrix converges to `-1` as `t → ∞`. -/
theorem tendsto_neg_one_of_uniformPathwayRate_below_separatrix {α β φ : ℝ} {x : ℝ → ℝ}
    (hα : 0 < α) (hβ : 1 < β)
    (hφ_low : -pathwayCriticalBias β < φ) (hφ_high : φ < pathwayCriticalBias β)
    (hx_mem : ∀ t ≥ 0, x t ∈ Icc (-1) 1)
    (hx0 : x 0 ∈ Ico (-1) (pathwaySeparatrix β φ))
    (hsol : ∀ t ≥ 0, HasDerivAt x (uniformPathwayRate α β φ (x t)) t) :
    Tendsto x atTop (𝓝 (-1)) := by
  have hξ_mem : pathwaySeparatrix β φ ∈ Ioo (-1) 1 :=
    (pathwaySeparatrix_mem_Ioo_iff hβ).mpr ⟨hφ_low, hφ_high⟩
  obtain ⟨K, hK⟩ := exists_lipschitzWith_clamped_uniformPathwayRate hβ α φ
  let w : ℝ → ℝ := fun z ↦ uniformPathwayRate α β φ (clampUnit z)
  have hx_lt_ξ : ∀ t ≥ 0, x t < pathwaySeparatrix β φ := fun T hT ↦
    ODE.ode_comparison_lt_of_lt (F := fun _ z ↦ w z) K.2
      (fun s hs ↦ (hsol s hs.1).continuousAt.continuousWithinAt) continuousOn_const
      (fun s hs ↦ hsol s hs.1.le)
      (fun s _ ↦ hasDerivAt_const s (pathwaySeparatrix β φ))
      (fun _ _ y₁ y₂ ↦ by simpa [Real.dist_eq] using hK.dist_le_mul y₁ y₂)
      (fun s hs ↦ by dsimp [w]; rw [clampUnit_eq_of_mem_Icc (hx_mem s hs.1.le)])
      (fun _ _ ↦ by
        dsimp [w]; rw [clampUnit_eq_of_mem_Icc (Ioo_subset_Icc_self hξ_mem),
          uniformPathwayRate_separatrix])
      hx0.2 T ⟨hT, le_rfl⟩
  exact tendsto_neg_one_of_neg_on_Ioo hβ hξ_mem.2.le
    (fun z hz ↦ (uniformPathwayRate_neg_iff_of_mem_Ioo hα hβ ⟨hz.1, hz.2.trans hξ_mem.2⟩).mpr hz.2)
    (fun t ht ↦ ⟨(hx_mem t ht).1, hx_lt_ξ t ht⟩) hsol

/-- **Stationarity on the separatrix (`x 0 = pathwaySeparatrix β φ`)**: any trajectory of
`dx/dt = uniformPathwayRate α β φ x` in `[-1, 1]` initialized at `pathwaySeparatrix β φ` remains
equal to `pathwaySeparatrix β φ` for all `t ≥ 0`. -/
theorem eq_pathwaySeparatrix_of_uniformPathwayRate {α β φ : ℝ} {x : ℝ → ℝ} (hβ : 1 < β)
    (hx_mem : ∀ t ≥ 0, x t ∈ Icc (-1) 1) (hx0 : x 0 = pathwaySeparatrix β φ)
    (hsol : ∀ t ≥ 0, HasDerivAt x (uniformPathwayRate α β φ (x t)) t) :
    ∀ t ≥ 0, x t = pathwaySeparatrix β φ := by
  have hξ_mem : pathwaySeparatrix β φ ∈ Icc (-1) 1 := hx0 ▸ hx_mem 0 le_rfl
  obtain ⟨K, hK⟩ := exists_lipschitzWith_clamped_uniformPathwayRate hβ α φ
  let w : ℝ → ℝ := fun z ↦ uniformPathwayRate α β φ (clampUnit z)
  have hw_ξ : w (pathwaySeparatrix β φ) = 0 := by
    dsimp [w]; rw [clampUnit_eq_of_mem_Icc hξ_mem, uniformPathwayRate_separatrix]
  intro T hT
  have hxc : ContinuousOn x (Icc 0 T) :=
    fun s hs ↦ (hsol s hs.1).continuousAt.continuousWithinAt
  have hle : x T ≤ pathwaySeparatrix β φ :=
    ODE.ode_comparison_le_of_le (F := fun _ z ↦ w z) K.2 hxc continuousOn_const
      (fun s hs ↦ hsol s hs.1.le) (fun s _ ↦ hasDerivAt_const s (pathwaySeparatrix β φ))
      (fun _ _ y₁ y₂ hy ↦ (le_abs_self _).trans (by
        simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy)] using hK.dist_le_mul y₁ y₂))
      (fun s hs ↦ by dsimp [w]; rw [clampUnit_eq_of_mem_Icc (hx_mem s hs.1.le)])
      (fun _ _ ↦ by rw [hw_ξ])
      hx0.le T ⟨hT, le_rfl⟩
  have hge : pathwaySeparatrix β φ ≤ x T :=
    ODE.ode_comparison_le_of_le (F := fun _ z ↦ w z) K.2 continuousOn_const hxc
      (fun s _ ↦ hasDerivAt_const s (pathwaySeparatrix β φ)) (fun s hs ↦ hsol s hs.1.le)
      (fun _ _ y₁ y₂ hy ↦ (le_abs_self _).trans (by
        simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy)] using hK.dist_le_mul y₁ y₂))
      (fun _ _ ↦ by rw [hw_ξ])
      (fun s hs ↦ by dsimp [w]; rw [clampUnit_eq_of_mem_Icc (hx_mem s hs.1.le)])
      hx0.ge T ⟨hT, le_rfl⟩
  exact le_antisymm hle hge

/-- **Region 2 upper basin convergence (`x 0 ∈ (pathwaySeparatrix β φ, 1]`)**: in the bistable
regime `-pathwayCriticalBias β < φ < pathwayCriticalBias β`, every trajectory starting strictly
above the separatrix converges to `1` as `t → ∞`. -/
theorem tendsto_one_of_uniformPathwayRate_above_separatrix {α β φ : ℝ} {x : ℝ → ℝ}
    (hα : 0 < α) (hβ : 1 < β)
    (hφ_low : -pathwayCriticalBias β < φ) (hφ_high : φ < pathwayCriticalBias β)
    (hx_mem : ∀ t ≥ 0, x t ∈ Icc (-1) 1)
    (hx0 : x 0 ∈ Ioc (pathwaySeparatrix β φ) 1)
    (hsol : ∀ t ≥ 0, HasDerivAt x (uniformPathwayRate α β φ (x t)) t) :
    Tendsto x atTop (𝓝 1) := by
  have hy := tendsto_neg_one_of_uniformPathwayRate_below_separatrix hα hβ (φ := -φ)
    (x := fun t ↦ -x t) (neg_lt_neg hφ_high) (by linarith)
    (fun t ht ↦ ⟨by linarith [(hx_mem t ht).2], by linarith [(hx_mem t ht).1]⟩)
    ⟨by linarith [hx0.2], by rw [pathwaySeparatrix_neg]; linarith [hx0.1]⟩
    (fun t ht ↦ by simpa [uniformPathwayRate_neg] using hasDerivAt_neg_fun (hsol t ht))
  simpa using hy.neg

end Papers.arxiv_2604_15716

end
