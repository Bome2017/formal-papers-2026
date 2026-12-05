module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Maria Cavallazzi, Miguel Pérez
   Cuadrado, Alfredo Pinelli, "Restoring Convergence Order in Explicit Runge-Kutta Integration
   of Hyperbolic PDE with Time-Dependent Boundary Conditions", arXiv:2604.09183 (v1),
   https://arxiv.org/abs/2604.09183. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.NhdsWithin

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Spatial Near-Boundary Stencil Framework, Consistency Manifold, and Taylor Truncation Theory

This module formalizes the uniform-grid spatial finite-difference framework of Cavallazzi,
Pérez Cuadrado, and Pinelli (`arXiv:2604.09183v1`) under standard Lean axioms:

* Five-point near-boundary closures (`boundaryStencilRaw`, `boundaryStencilOp`) at `m ∈ {1, 2}`
  and the six-point fifth-order upwind-biased interior stencil (`upwind5Weights`, `upwind5Raw`,
  `upwind5StencilOp`) for `m ≥ 3`, assembled into `dimensionlessDeriv`, `semiDiscreteDeriv`, and
  the homogeneous-boundary interior operator `interiorStencilOp`.
* First-derivative consistency predicates (`IsConsistentBoundaryStencil`,
  `IsConsistentClosurePair`), the true second-moment truncation coefficient `secondMomentCoeff`
  and nodal vector `secondMomentVec`, the explicit Vandermonde parameterization
  `makeConsistentStencil`, the six-dimensional consistency affine subspace
  `consistencyAffineSubspace` (`Module.finrank = 6`), and surjectivity of the moment map.
* Exact polynomial reproduction identities (`dimensionlessDeriv_const`,
  `dimensionlessDeriv_natCast`, `dimensionlessDeriv_half_sq`), classical Taylor and optimized
  closures (`standardStencil1`, `standardStencil2`, `taylor3Stencil1`, `taylor4Stencil1`,
  `taylor4Stencil2`, `centered2Stencil2`, `sspRK3AccOnlyRaw1`, `sspRK3AccOnlyRaw2`,
  `sspRK3AccStabRaw1`, `sspRK3AccStabRaw2`), a counterexample to the shifted second-moment
  formula (`paperSigma_counterexample_on_taylor_stencil`), and repaired $C^2$, $C^3$, and $C^6$
  Taylor truncation theorems (`boundaryStencilOp_taylor_at_isBigO`,
  `boundaryStencilOp_taylor_grid_isBigO`, `upwind5StencilOp_taylor_at_isBigO`,
  `semiDiscreteDeriv_taylor_grid_isBigO`, `semiDiscreteDeriv_firstOrder_grid_isBigO`).

## Main declarations

* `Papers.«arxiv-2604.09183».boundaryStencilRaw`, `Papers.«arxiv-2604.09183».boundaryStencilOp`
* `Papers.«arxiv-2604.09183».upwind5Weights`, `Papers.«arxiv-2604.09183».upwind5Raw`,
  `Papers.«arxiv-2604.09183».upwind5StencilOp`
* `Papers.«arxiv-2604.09183».dimensionlessDeriv`, `Papers.«arxiv-2604.09183».semiDiscreteDeriv`,
  `Papers.«arxiv-2604.09183».interiorStencilOp`
* `Papers.«arxiv-2604.09183».IsConsistentBoundaryStencil`,
  `Papers.«arxiv-2604.09183».IsConsistentClosurePair`,
  `Papers.«arxiv-2604.09183».secondMomentCoeff`, `Papers.«arxiv-2604.09183».secondMomentVec`,
  `Papers.«arxiv-2604.09183».makeConsistentStencil`
* `Papers.«arxiv-2604.09183».consistencyAffineSubspace`,
  `Papers.«arxiv-2604.09183».consistencyDirectionEquiv`,
  `Papers.«arxiv-2604.09183».finrank_direction_consistencyAffineSubspace`,
  `Papers.«arxiv-2604.09183».surjective_closureMomentMap`
* `Papers.«arxiv-2604.09183».paperSigma`,
  `Papers.«arxiv-2604.09183».paperSigma_counterexample_on_taylor_stencil`
* `Papers.«arxiv-2604.09183».boundaryStencilOp_taylor_at_isBigO`,
  `Papers.«arxiv-2604.09183».boundaryStencilOp_taylor_grid_isBigO`,
  `Papers.«arxiv-2604.09183».upwind5StencilOp_taylor_at_isBigO`

## Source correspondence

* `\label{eq:stencil-def}`, `\label{fig:stencil}` (`main.tex`
  lines 89–93, 331–369): `boundaryStencilRaw`, `boundaryStencilOp`, `upwind5Weights`,
  `upwind5Raw`, `upwind5StencilOp`, `dimensionlessDeriv`, `semiDiscreteDeriv`,
  `interiorStencilOp`.
* `\label{eq:cons0}`, `\label{eq:cons1}` (lines 95–102, 325–330): `IsConsistentBoundaryStencil`,
  `IsConsistentClosurePair`, `makeConsistentStencil`, `consistencyAffineSubspace`,
  `finrank_direction_consistencyAffineSubspace`, `surjective_closureMomentMap`.
* `\label{eq:stencil-action-main}`, `\label{eq:sigmam}`, `\label{eq:app-taylor-space}`,
  `\label{eq:app-stencil-action}` (lines 103–114, 708–733): `secondMomentCoeff`,
  `secondMomentVec`, `paperSigma`, `dimensionlessDeriv_half_sq`,
  `paperSigma_counterexample_on_taylor_stencil`, `boundaryStencilOp_taylor_at_isBigO`,
  `boundaryStencilOp_taylor_grid_isBigO`, `upwind5StencilOp_taylor_at_isBigO`.
* `\label{tab:weights}`, `\label{tab:residuals}` (lines 400–417, 819–836): `standardStencil1`,
  `standardStencil2`, `taylor3Stencil1`, `taylor4Stencil1`, `taylor4Stencil2`,
  `centered2Stencil2`, `sspRK3AccOnlyRaw1`, `sspRK3AccOnlyRaw2`, `sspRK3AccStabRaw1`,
  `sspRK3AccStabRaw2`.
-/

@[expose] public section

open scoped Topology Nat

namespace Papers.arxiv_2604_09183

/-! ### 1. Near-boundary 5-point closures and 6-point 5th-order upwind interior operator -/

/-- Unscaled 5-point near-boundary finite-difference sum $\sum_{j=0}^4 w_j f_j$. -/
def boundaryStencilRaw (w : Fin 5 → ℝ) (f : ℕ → ℝ) : ℝ := ∑ j : Fin 5, w j * f j.1

theorem boundaryStencilRaw_def (w : Fin 5 → ℝ) (f : ℕ → ℝ) :
    boundaryStencilRaw w f = ∑ j : Fin 5, w j * f j.1 := rfl

@[simp] theorem boundaryStencilRaw_zero_right (w : Fin 5 → ℝ) :
    boundaryStencilRaw w (fun _ ↦ 0) = 0 := by simp [boundaryStencilRaw]

theorem boundaryStencilRaw_add (w : Fin 5 → ℝ) (f g : ℕ → ℝ) :
    boundaryStencilRaw w (fun j ↦ f j + g j) =
      boundaryStencilRaw w f + boundaryStencilRaw w g := by
  simp [boundaryStencilRaw, mul_add, Finset.sum_add_distrib]

theorem boundaryStencilRaw_sub (w : Fin 5 → ℝ) (f g : ℕ → ℝ) :
    boundaryStencilRaw w (fun j ↦ f j - g j) =
      boundaryStencilRaw w f - boundaryStencilRaw w g := by
  simp [boundaryStencilRaw, mul_sub, Finset.sum_sub_distrib]

theorem boundaryStencilRaw_const_mul (w : Fin 5 → ℝ) (c : ℝ) (f : ℕ → ℝ) :
    boundaryStencilRaw w (fun j ↦ c * f j) = c * boundaryStencilRaw w f := by
  simp only [boundaryStencilRaw, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem boundaryStencilRaw_const (w : Fin 5 → ℝ) (c : ℝ) :
    boundaryStencilRaw w (fun _ ↦ c) = (∑ j : Fin 5, w j) * c := by
  rw [boundaryStencilRaw, Finset.sum_mul]

/-- Scaled 5-point near-boundary first-derivative operator $\Delta x^{-1} \sum_{j=0}^4 w_j f_j$. -/
noncomputable def boundaryStencilOp (w : Fin 5 → ℝ) (Δx : ℝ) (f : ℕ → ℝ) : ℝ :=
  Δx⁻¹ * boundaryStencilRaw w f

theorem boundaryStencilOp_def (w : Fin 5 → ℝ) (Δx : ℝ) (f : ℕ → ℝ) :
    boundaryStencilOp w Δx f = Δx⁻¹ * boundaryStencilRaw w f := rfl

@[simp] theorem boundaryStencilOp_zero_right (w : Fin 5 → ℝ) (Δx : ℝ) :
    boundaryStencilOp w Δx (fun _ ↦ 0) = 0 := by simp [boundaryStencilOp]

theorem boundaryStencilOp_add (w : Fin 5 → ℝ) (Δx : ℝ) (f g : ℕ → ℝ) :
    boundaryStencilOp w Δx (fun j ↦ f j + g j) =
      boundaryStencilOp w Δx f + boundaryStencilOp w Δx g := by
  rw [boundaryStencilOp, boundaryStencilRaw_add, mul_add]; rfl

theorem boundaryStencilOp_sub (w : Fin 5 → ℝ) (Δx : ℝ) (f g : ℕ → ℝ) :
    boundaryStencilOp w Δx (fun j ↦ f j - g j) =
      boundaryStencilOp w Δx f - boundaryStencilOp w Δx g := by
  rw [boundaryStencilOp, boundaryStencilRaw_sub, mul_sub]; rfl

theorem boundaryStencilOp_const_mul (w : Fin 5 → ℝ) (Δx c : ℝ) (f : ℕ → ℝ) :
    boundaryStencilOp w Δx (fun j ↦ c * f j) = c * boundaryStencilOp w Δx f := by
  rw [boundaryStencilOp, boundaryStencilRaw_const_mul, boundaryStencilOp]; ring

/-- Weights `(-1/30, 1/4, -1, 1/3, 1/2, -1/20)` of the 6-point fifth-order upwind-biased interior
first-derivative stencil on nodal offsets `(-3, -2, -1, 0, 1, 2)`. -/
noncomputable def upwind5Weights (i : Fin 6) : ℝ :=
  match i.1 with
  | 0 => -1 / 30
  | 1 => 1 / 4
  | 2 => -1
  | 3 => 1 / 3
  | 4 => 1 / 2
  | _ => -1 / 20

@[simp, grind =] theorem upwind5Weights_zero : upwind5Weights 0 = -1 / 30 := rfl
@[simp, grind =] theorem upwind5Weights_one : upwind5Weights 1 = 1 / 4 := rfl
@[simp, grind =] theorem upwind5Weights_two : upwind5Weights 2 = -1 := rfl
@[simp, grind =] theorem upwind5Weights_three : upwind5Weights 3 = 1 / 3 := rfl
@[simp, grind =] theorem upwind5Weights_four : upwind5Weights 4 = 1 / 2 := rfl
@[simp, grind =] theorem upwind5Weights_five : upwind5Weights 5 = -1 / 20 := rfl

/-- Zero-sum consistency identity for `upwind5Weights`. -/
theorem sum_upwind5Weights : (∑ i : Fin 6, upwind5Weights i) = 0 := by
  rw [Fin.sum_univ_six]; norm_num

/-- Unit first-moment consistency identity for `upwind5Weights`. -/
theorem sum_firstMoment_upwind5Weights :
    (∑ i : Fin 6, ((i.1 : ℝ) - 3) * upwind5Weights i) = 1 := by
  rw [Fin.sum_univ_six]; norm_num

/-- Vanishing of moments `q ∈ {2, 3, 4, 5}` for `upwind5Weights`. -/
theorem sum_higherMoment_upwind5Weights :
    ∀ q ∈ ({2, 3, 4, 5} : Set ℕ),
      (∑ i : Fin 6, ((i.1 : ℝ) - 3) ^ q * upwind5Weights i) = 0 := by
  intro q hq; rcases hq with rfl | rfl | rfl | rfl <;> (rw [Fin.sum_univ_six]; norm_num)

/-- Nonzero sixth moment `-12` of `upwind5Weights`, witnessing sharpness of fifth-order accuracy. -/
theorem sum_sixthMoment_upwind5Weights :
    (∑ i : Fin 6, ((i.1 : ℝ) - 3) ^ 6 * upwind5Weights i) = -12 := by
  rw [Fin.sum_univ_six]; norm_num

/-- Scaled sixth-moment factor `(1 / 5) * ∑ (i - 3)^6 w_i = -12 / 5` of `upwind5Weights`. -/
theorem fifth_mul_sum_sixthMoment_upwind5Weights :
    (1 / 5 : ℝ) * (∑ i : Fin 6, ((i.1 : ℝ) - 3) ^ 6 * upwind5Weights i) = -12 / 5 := by
  rw [sum_sixthMoment_upwind5Weights]; norm_num

theorem sum_sixthMoment_upwind5Weights_ne_zero :
    (∑ i : Fin 6, ((i.1 : ℝ) - 3) ^ 6 * upwind5Weights i) ≠ 0 := by
  rw [sum_sixthMoment_upwind5Weights]; norm_num

/-- Unscaled 6-point fifth-order upwind finite-difference sum at interior node `m`. -/
noncomputable def upwind5Raw (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i : Fin 6, upwind5Weights i * f (m - 3 + i.1)

theorem upwind5Raw_def (m : ℕ) (f : ℕ → ℝ) :
    upwind5Raw m f = ∑ i : Fin 6, upwind5Weights i * f (m - 3 + i.1) := rfl

@[simp] theorem upwind5Raw_zero_right (m : ℕ) : upwind5Raw m (fun _ ↦ 0) = 0 := by simp [upwind5Raw]

theorem upwind5Raw_add (m : ℕ) (f g : ℕ → ℝ) :
    upwind5Raw m (fun j ↦ f j + g j) = upwind5Raw m f + upwind5Raw m g := by
  simp [upwind5Raw, mul_add, Finset.sum_add_distrib]

theorem upwind5Raw_sub (m : ℕ) (f g : ℕ → ℝ) :
    upwind5Raw m (fun j ↦ f j - g j) = upwind5Raw m f - upwind5Raw m g := by
  simp [upwind5Raw, mul_sub, Finset.sum_sub_distrib]

theorem upwind5Raw_const_mul (m : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    upwind5Raw m (fun j ↦ c * f j) = c * upwind5Raw m f := by
  simp only [upwind5Raw, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem upwind5Raw_const (m : ℕ) (c : ℝ) : upwind5Raw m (fun _ ↦ c) = 0 := by
  rw [upwind5Raw, ← Finset.sum_mul, sum_upwind5Weights, zero_mul]

/-- Scaled 6-point fifth-order upwind first-derivative operator at interior node `m`. -/
noncomputable def upwind5StencilOp (m : ℕ) (Δx : ℝ) (f : ℕ → ℝ) : ℝ :=
  Δx⁻¹ * upwind5Raw m f

theorem upwind5StencilOp_def (m : ℕ) (Δx : ℝ) (f : ℕ → ℝ) :
    upwind5StencilOp m Δx f = Δx⁻¹ * upwind5Raw m f := rfl

@[simp] theorem upwind5StencilOp_zero_right (m : ℕ) (Δx : ℝ) :
    upwind5StencilOp m Δx (fun _ ↦ 0) = 0 := by simp [upwind5StencilOp]

theorem upwind5StencilOp_add (m : ℕ) (Δx : ℝ) (f g : ℕ → ℝ) :
    upwind5StencilOp m Δx (fun j ↦ f j + g j) =
      upwind5StencilOp m Δx f + upwind5StencilOp m Δx g := by
  rw [upwind5StencilOp, upwind5Raw_add, mul_add]; rfl

theorem upwind5StencilOp_sub (m : ℕ) (Δx : ℝ) (f g : ℕ → ℝ) :
    upwind5StencilOp m Δx (fun j ↦ f j - g j) =
      upwind5StencilOp m Δx f - upwind5StencilOp m Δx g := by
  rw [upwind5StencilOp, upwind5Raw_sub, mul_sub]; rfl

theorem upwind5StencilOp_const_mul (m : ℕ) (Δx c : ℝ) (f : ℕ → ℝ) :
    upwind5StencilOp m Δx (fun j ↦ c * f j) = c * upwind5StencilOp m Δx f := by
  rw [upwind5StencilOp, upwind5Raw_const_mul, upwind5StencilOp]; ring

theorem upwind5StencilOp_const (m : ℕ) (Δx c : ℝ) :
    upwind5StencilOp m Δx (fun _ ↦ c) = 0 := by
  rw [upwind5StencilOp, upwind5Raw_const, mul_zero]

/-- Global unscaled spatial difference operator on `ℕ → ℝ`, vanishing at `m = 0`, applying the
5-point closures `w₁`, `w₂` at `m = 1, 2`, and applying `upwind5Raw` for `m ≥ 3`. -/
noncomputable def dimensionlessDeriv (w₁ w₂ : Fin 5 → ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => boundaryStencilRaw w₁ f
  | 2 => boundaryStencilRaw w₂ f
  | m + 3 => upwind5Raw (m + 3) f

@[simp, grind =] theorem dimensionlessDeriv_zero (w₁ w₂ : Fin 5 → ℝ) (f : ℕ → ℝ) :
    dimensionlessDeriv w₁ w₂ f 0 = 0 := rfl

@[simp, grind =] theorem dimensionlessDeriv_one (w₁ w₂ : Fin 5 → ℝ) (f : ℕ → ℝ) :
    dimensionlessDeriv w₁ w₂ f 1 = boundaryStencilRaw w₁ f := rfl

@[simp, grind =] theorem dimensionlessDeriv_two (w₁ w₂ : Fin 5 → ℝ) (f : ℕ → ℝ) :
    dimensionlessDeriv w₁ w₂ f 2 = boundaryStencilRaw w₂ f := rfl

@[simp, grind =] theorem dimensionlessDeriv_add_three (w₁ w₂ : Fin 5 → ℝ) (f : ℕ → ℝ) (m : ℕ) :
    dimensionlessDeriv w₁ w₂ f (m + 3) = upwind5Raw (m + 3) f := rfl

theorem dimensionlessDeriv_of_three_le (w₁ w₂ : Fin 5 → ℝ) (f : ℕ → ℝ) {m : ℕ} (hm : 3 ≤ m) :
    dimensionlessDeriv w₁ w₂ f m = upwind5Raw m f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; rw [add_comm 3 k]; rfl

@[simp] theorem dimensionlessDeriv_zero_right (w₁ w₂ : Fin 5 → ℝ) (m : ℕ) :
    dimensionlessDeriv w₁ w₂ (fun _ ↦ 0) m = 0 := by
  rcases m with _ | _ | _ | k <;> simp

theorem dimensionlessDeriv_add (w₁ w₂ : Fin 5 → ℝ) (f g : ℕ → ℝ) (m : ℕ) :
    dimensionlessDeriv w₁ w₂ (fun j ↦ f j + g j) m =
      dimensionlessDeriv w₁ w₂ f m + dimensionlessDeriv w₁ w₂ g m := by
  rcases m with _ | _ | _ | k
  · simp
  · exact boundaryStencilRaw_add w₁ f g
  · exact boundaryStencilRaw_add w₂ f g
  · exact upwind5Raw_add (k + 3) f g

theorem dimensionlessDeriv_sub (w₁ w₂ : Fin 5 → ℝ) (f g : ℕ → ℝ) (m : ℕ) :
    dimensionlessDeriv w₁ w₂ (fun j ↦ f j - g j) m =
      dimensionlessDeriv w₁ w₂ f m - dimensionlessDeriv w₁ w₂ g m := by
  rcases m with _ | _ | _ | k
  · simp
  · exact boundaryStencilRaw_sub w₁ f g
  · exact boundaryStencilRaw_sub w₂ f g
  · exact upwind5Raw_sub (k + 3) f g

theorem dimensionlessDeriv_const_mul (w₁ w₂ : Fin 5 → ℝ) (c : ℝ) (f : ℕ → ℝ) (m : ℕ) :
    dimensionlessDeriv w₁ w₂ (fun j ↦ c * f j) m = c * dimensionlessDeriv w₁ w₂ f m := by
  rcases m with _ | _ | _ | k
  · simp
  · exact boundaryStencilRaw_const_mul w₁ c f
  · exact boundaryStencilRaw_const_mul w₂ c f
  · exact upwind5Raw_const_mul (k + 3) c f

/-- `dimensionlessDeriv` bundled as an `ℝ`-linear endomorphism of `ℕ → ℝ`. -/
noncomputable def dimensionlessDerivLinearMap (w₁ w₂ : Fin 5 → ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun := dimensionlessDeriv w₁ w₂
  map_add' f g := by ext m; exact dimensionlessDeriv_add w₁ w₂ f g m
  map_smul' c f := by ext m; exact dimensionlessDeriv_const_mul w₁ w₂ c f m

@[simp, grind =] theorem dimensionlessDerivLinearMap_apply (w₁ w₂ : Fin 5 → ℝ) (f : ℕ → ℝ) (m : ℕ) :
    dimensionlessDerivLinearMap w₁ w₂ f m = dimensionlessDeriv w₁ w₂ f m := rfl

/-- Semi-discrete spatial first-derivative operator $\Delta x^{-1} (\mathcal{D} f)_m$. -/
noncomputable def semiDiscreteDeriv (w₁ w₂ : Fin 5 → ℝ) (Δx : ℝ) (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  Δx⁻¹ * dimensionlessDeriv w₁ w₂ f m

theorem semiDiscreteDeriv_def (w₁ w₂ : Fin 5 → ℝ) (Δx : ℝ) (f : ℕ → ℝ) (m : ℕ) :
    semiDiscreteDeriv w₁ w₂ Δx f m = Δx⁻¹ * dimensionlessDeriv w₁ w₂ f m := rfl

@[simp, grind =] theorem semiDiscreteDeriv_zero (w₁ w₂ : Fin 5 → ℝ) (Δx : ℝ) (f : ℕ → ℝ) :
    semiDiscreteDeriv w₁ w₂ Δx f 0 = 0 := by simp [semiDiscreteDeriv]

@[simp, grind =] theorem semiDiscreteDeriv_one (w₁ w₂ : Fin 5 → ℝ) (Δx : ℝ) (f : ℕ → ℝ) :
    semiDiscreteDeriv w₁ w₂ Δx f 1 = boundaryStencilOp w₁ Δx f := rfl

@[simp, grind =] theorem semiDiscreteDeriv_two (w₁ w₂ : Fin 5 → ℝ) (Δx : ℝ) (f : ℕ → ℝ) :
    semiDiscreteDeriv w₁ w₂ Δx f 2 = boundaryStencilOp w₂ Δx f := rfl

@[simp, grind =] theorem semiDiscreteDeriv_add_three (w₁ w₂ : Fin 5 → ℝ) (Δx : ℝ) (f : ℕ → ℝ)
    (m : ℕ) : semiDiscreteDeriv w₁ w₂ Δx f (m + 3) = upwind5StencilOp (m + 3) Δx f := rfl

theorem semiDiscreteDeriv_of_three_le (w₁ w₂ : Fin 5 → ℝ) (Δx : ℝ) (f : ℕ → ℝ) {m : ℕ}
    (hm : 3 ≤ m) : semiDiscreteDeriv w₁ w₂ Δx f m = upwind5StencilOp m Δx f := by
  rw [semiDiscreteDeriv, dimensionlessDeriv_of_three_le w₁ w₂ f hm, upwind5StencilOp]

@[simp] theorem semiDiscreteDeriv_zero_right (w₁ w₂ : Fin 5 → ℝ) (Δx : ℝ) (m : ℕ) :
    semiDiscreteDeriv w₁ w₂ Δx (fun _ ↦ 0) m = 0 := by simp [semiDiscreteDeriv]

theorem semiDiscreteDeriv_add (w₁ w₂ : Fin 5 → ℝ) (Δx : ℝ) (f g : ℕ → ℝ) (m : ℕ) :
    semiDiscreteDeriv w₁ w₂ Δx (fun j ↦ f j + g j) m =
      semiDiscreteDeriv w₁ w₂ Δx f m + semiDiscreteDeriv w₁ w₂ Δx g m := by
  rw [semiDiscreteDeriv, dimensionlessDeriv_add, mul_add]; rfl

theorem semiDiscreteDeriv_sub (w₁ w₂ : Fin 5 → ℝ) (Δx : ℝ) (f g : ℕ → ℝ) (m : ℕ) :
    semiDiscreteDeriv w₁ w₂ Δx (fun j ↦ f j - g j) m =
      semiDiscreteDeriv w₁ w₂ Δx f m - semiDiscreteDeriv w₁ w₂ Δx g m := by
  rw [semiDiscreteDeriv, dimensionlessDeriv_sub, mul_sub]; rfl

theorem semiDiscreteDeriv_const_mul (w₁ w₂ : Fin 5 → ℝ) (Δx c : ℝ) (f : ℕ → ℝ) (m : ℕ) :
    semiDiscreteDeriv w₁ w₂ Δx (fun j ↦ c * f j) m = c * semiDiscreteDeriv w₁ w₂ Δx f m := by
  rw [semiDiscreteDeriv, dimensionlessDeriv_const_mul, semiDiscreteDeriv]; ring

/-- `semiDiscreteDeriv` bundled as an `ℝ`-linear endomorphism of `ℕ → ℝ`. -/
noncomputable def semiDiscreteDerivLinearMap (w₁ w₂ : Fin 5 → ℝ) (Δx : ℝ) :
    (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun := semiDiscreteDeriv w₁ w₂ Δx
  map_add' f g := by ext m; exact semiDiscreteDeriv_add w₁ w₂ Δx f g m
  map_smul' c f := by ext m; exact semiDiscreteDeriv_const_mul w₁ w₂ Δx c f m

@[simp, grind =] theorem semiDiscreteDerivLinearMap_apply (w₁ w₂ : Fin 5 → ℝ) (Δx : ℝ) (f : ℕ → ℝ)
    (m : ℕ) : semiDiscreteDerivLinearMap w₁ w₂ Δx f m = semiDiscreteDeriv w₁ w₂ Δx f m := rfl

/-- Homogeneous-boundary interior difference operator acting on `e` after zeroing node `j = 0`. -/
noncomputable def interiorStencilOp (w₁ w₂ : Fin 5 → ℝ) (e : ℕ → ℝ) : ℕ → ℝ :=
  dimensionlessDeriv w₁ w₂ (fun j ↦ if j = 0 then 0 else e j)

theorem interiorStencilOp_def (w₁ w₂ : Fin 5 → ℝ) (e : ℕ → ℝ) :
    interiorStencilOp w₁ w₂ e =
      dimensionlessDeriv w₁ w₂ (fun j ↦ if j = 0 then 0 else e j) := rfl

@[simp, grind =] theorem interiorStencilOp_zero (w₁ w₂ : Fin 5 → ℝ) (e : ℕ → ℝ) :
    interiorStencilOp w₁ w₂ e 0 = 0 := rfl

@[simp] theorem interiorStencilOp_zero_right (w₁ w₂ : Fin 5 → ℝ) (m : ℕ) :
    interiorStencilOp w₁ w₂ (fun _ ↦ 0) m = 0 := by simp [interiorStencilOp]

theorem interiorStencilOp_congr (w₁ w₂ : Fin 5 → ℝ) {e₁ e₂ : ℕ → ℝ}
    (h : ∀ j : ℕ, j ≠ 0 → e₁ j = e₂ j) :
    interiorStencilOp w₁ w₂ e₁ = interiorStencilOp w₁ w₂ e₂ := by
  have hfun : (fun j ↦ if j = 0 then 0 else e₁ j) = (fun j ↦ if j = 0 then 0 else e₂ j) := by
    ext j; split_ifs with hj <;> [rfl; exact h j hj]
  rw [interiorStencilOp, interiorStencilOp, hfun]

theorem interiorStencilOp_add (w₁ w₂ : Fin 5 → ℝ) (e₁ e₂ : ℕ → ℝ) (m : ℕ) :
    interiorStencilOp w₁ w₂ (fun j ↦ e₁ j + e₂ j) m =
      interiorStencilOp w₁ w₂ e₁ m + interiorStencilOp w₁ w₂ e₂ m := by
  have hfun : (fun j ↦ if j = 0 then (0 : ℝ) else e₁ j + e₂ j) =
      fun j ↦ (if j = 0 then 0 else e₁ j) + (if j = 0 then 0 else e₂ j) := by
    ext j; split_ifs <;> ring
  rw [interiorStencilOp, hfun, dimensionlessDeriv_add]; rfl

theorem interiorStencilOp_sub (w₁ w₂ : Fin 5 → ℝ) (e₁ e₂ : ℕ → ℝ) (m : ℕ) :
    interiorStencilOp w₁ w₂ (fun j ↦ e₁ j - e₂ j) m =
      interiorStencilOp w₁ w₂ e₁ m - interiorStencilOp w₁ w₂ e₂ m := by
  have hfun : (fun j ↦ if j = 0 then (0 : ℝ) else e₁ j - e₂ j) =
      fun j ↦ (if j = 0 then 0 else e₁ j) - (if j = 0 then 0 else e₂ j) := by
    ext j; split_ifs <;> ring
  rw [interiorStencilOp, hfun, dimensionlessDeriv_sub]; rfl

theorem interiorStencilOp_const_mul (w₁ w₂ : Fin 5 → ℝ) (c : ℝ) (e : ℕ → ℝ) (m : ℕ) :
    interiorStencilOp w₁ w₂ (fun j ↦ c * e j) m = c * interiorStencilOp w₁ w₂ e m := by
  have hfun : (fun j ↦ if j = 0 then (0 : ℝ) else c * e j) =
      fun j ↦ c * (if j = 0 then 0 else e j) := by ext j; split_ifs <;> ring
  rw [interiorStencilOp, hfun, dimensionlessDeriv_const_mul]; rfl

/-- `interiorStencilOp` bundled as an `ℝ`-linear endomorphism of `ℕ → ℝ`. -/
noncomputable def interiorStencilOpLinearMap (w₁ w₂ : Fin 5 → ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun := interiorStencilOp w₁ w₂
  map_add' e₁ e₂ := by ext m; exact interiorStencilOp_add w₁ w₂ e₁ e₂ m
  map_smul' c e := by ext m; exact interiorStencilOp_const_mul w₁ w₂ c e m

@[simp, grind =] theorem interiorStencilOpLinearMap_apply (w₁ w₂ : Fin 5 → ℝ) (e : ℕ → ℝ) (m : ℕ) :
    interiorStencilOpLinearMap w₁ w₂ e m = interiorStencilOp w₁ w₂ e m := rfl

/-- Boundary/interior split of `dimensionlessDeriv` at node `1`. -/
theorem dimensionlessDeriv_one_eq_add_interiorStencilOp (w₁ w₂ : Fin 5 → ℝ) (f : ℕ → ℝ) :
    dimensionlessDeriv w₁ w₂ f 1 = w₁ 0 * f 0 + interiorStencilOp w₁ w₂ f 1 := by
  simp only [dimensionlessDeriv_one, interiorStencilOp, boundaryStencilRaw, Fin.sum_univ_five]
  norm_num; ring

/-- Boundary/interior split of `dimensionlessDeriv` at node `2`. -/
theorem dimensionlessDeriv_two_eq_add_interiorStencilOp (w₁ w₂ : Fin 5 → ℝ) (f : ℕ → ℝ) :
    dimensionlessDeriv w₁ w₂ f 2 = w₂ 0 * f 0 + interiorStencilOp w₁ w₂ f 2 := by
  simp only [dimensionlessDeriv_two, interiorStencilOp, boundaryStencilRaw, Fin.sum_univ_five]
  norm_num; ring

/-- Boundary/interior split of `dimensionlessDeriv` at node `3`. -/
theorem dimensionlessDeriv_three_eq_add_interiorStencilOp (w₁ w₂ : Fin 5 → ℝ) (f : ℕ → ℝ) :
    dimensionlessDeriv w₁ w₂ f 3 = (-1 / 30 : ℝ) * f 0 + interiorStencilOp w₁ w₂ f 3 := by
  change upwind5Raw 3 f = (-1 / 30 : ℝ) * f 0 + upwind5Raw 3 (fun j ↦ if j = 0 then 0 else f j)
  simp only [upwind5Raw, Fin.sum_univ_six, upwind5Weights_zero, upwind5Weights_one,
    upwind5Weights_two, upwind5Weights_three, upwind5Weights_four, upwind5Weights_five]
  norm_num; ring

/-- For `m + 4 ≥ 4`, `dimensionlessDeriv` agrees identically with `interiorStencilOp`. -/
theorem dimensionlessDeriv_add_four_eq_interiorStencilOp (w₁ w₂ : Fin 5 → ℝ) (f : ℕ → ℝ)
    (m : ℕ) : dimensionlessDeriv w₁ w₂ f (m + 4) = interiorStencilOp w₁ w₂ f (m + 4) := by
  change upwind5Raw (m + 4) f = upwind5Raw (m + 4) (fun j ↦ if j = 0 then 0 else f j)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : m + 4 - 3 + i.1 ≠ 0 := by omega
  dsimp only
  split_ifs with h
  · exact absurd h hne
  · rfl

/-- At node `1`, `interiorStencilOp` applied to `1` yields `-w₁ 0` when `∑ w₁ = 0`. -/
theorem interiorStencilOp_const_one_at_one {w₁ : Fin 5 → ℝ} (w₂ : Fin 5 → ℝ)
    (hw₁ : (∑ j : Fin 5, w₁ j) = 0) : (interiorStencilOp w₁ w₂ (fun _ ↦ 1)) 1 = -w₁ 0 := by
  have h0 : (∑ j : Fin 5, w₁ j) = w₁ 0 + w₁ 1 + w₁ 2 + w₁ 3 + w₁ 4 := Fin.sum_univ_five w₁
  simp only [interiorStencilOp, dimensionlessDeriv_one, boundaryStencilRaw, Fin.sum_univ_five]
  norm_num; linarith

/-- At node `2`, `interiorStencilOp` applied to `1` yields `-w₂ 0` when `∑ w₂ = 0`. -/
theorem interiorStencilOp_const_one_at_two (w₁ : Fin 5 → ℝ) {w₂ : Fin 5 → ℝ}
    (hw₂ : (∑ j : Fin 5, w₂ j) = 0) : (interiorStencilOp w₁ w₂ (fun _ ↦ 1)) 2 = -w₂ 0 := by
  have h0 : (∑ j : Fin 5, w₂ j) = w₂ 0 + w₂ 1 + w₂ 2 + w₂ 3 + w₂ 4 := Fin.sum_univ_five w₂
  simp only [interiorStencilOp, dimensionlessDeriv_two, boundaryStencilRaw, Fin.sum_univ_five]
  norm_num; linarith

/-- At node `3`, `interiorStencilOp` applied to `1` yields `1 / 30 = -upwind5Weights 0`. -/
theorem interiorStencilOp_const_one_at_three (w₁ w₂ : Fin 5 → ℝ) :
    (interiorStencilOp w₁ w₂ (fun _ ↦ 1)) 3 = 1 / 30 := by
  change upwind5Raw 3 (fun j ↦ if j = 0 then (0 : ℝ) else 1) = 1 / 30
  rw [upwind5Raw, Fin.sum_univ_six]; norm_num

/-- At nodes `m + 4 ≥ 4`, `interiorStencilOp` applied to `1` vanishes identically. -/
theorem interiorStencilOp_const_one_at_add_four (w₁ w₂ : Fin 5 → ℝ) (m : ℕ) :
    (interiorStencilOp w₁ w₂ (fun _ ↦ 1)) (m + 4) = 0 := by
  rw [← dimensionlessDeriv_add_four_eq_interiorStencilOp]; exact upwind5Raw_const (m + 4) 1

/-! ### 2. Consistency conditions, Vandermonde parameterization, and 6D consistency manifold -/

/-- First-derivative consistency of a 5-point stencil `w` centered at grid node `m`. -/
def IsConsistentBoundaryStencil (m : ℕ) (w : Fin 5 → ℝ) : Prop :=
  (∑ j : Fin 5, w j) = 0 ∧ (∑ j : Fin 5, ((j.1 : ℝ) - (m : ℝ)) * w j) = 1

theorem isConsistentBoundaryStencil_def (m : ℕ) (w : Fin 5 → ℝ) :
    IsConsistentBoundaryStencil m w ↔
      (∑ j : Fin 5, w j) = 0 ∧ (∑ j : Fin 5, ((j.1 : ℝ) - (m : ℝ)) * w j) = 1 := Iff.rfl

/-- Joint first-derivative consistency of the near-boundary closure pair `(w₁, w₂)` at `m = 1, 2`.
-/
def IsConsistentClosurePair (w₁ w₂ : Fin 5 → ℝ) : Prop :=
  IsConsistentBoundaryStencil 1 w₁ ∧ IsConsistentBoundaryStencil 2 w₂

theorem isConsistentClosurePair_def (w₁ w₂ : Fin 5 → ℝ) :
    IsConsistentClosurePair w₁ w₂ ↔
      IsConsistentBoundaryStencil 1 w₁ ∧ IsConsistentBoundaryStencil 2 w₂ := Iff.rfl

/-- True second-moment truncation coefficient $\frac{1}{2}\sum_{j=0}^4 (j - m)^2 w_j$. -/
noncomputable def secondMomentCoeff (m : ℕ) (w : Fin 5 → ℝ) : ℝ :=
  (1 / 2) * ∑ j : Fin 5, ((j.1 : ℝ) - (m : ℝ)) ^ 2 * w j

theorem secondMomentCoeff_def (m : ℕ) (w : Fin 5 → ℝ) :
    secondMomentCoeff m w = (1 / 2) * ∑ j : Fin 5, ((j.1 : ℝ) - (m : ℝ)) ^ 2 * w j := rfl

@[simp] theorem secondMomentCoeff_zero (m : ℕ) : secondMomentCoeff m 0 = 0 := by
  simp [secondMomentCoeff]

theorem secondMomentCoeff_add (m : ℕ) (u v : Fin 5 → ℝ) :
    secondMomentCoeff m (u + v) = secondMomentCoeff m u + secondMomentCoeff m v := by
  simp [secondMomentCoeff, mul_add, Finset.sum_add_distrib]

theorem secondMomentCoeff_sub (m : ℕ) (u v : Fin 5 → ℝ) :
    secondMomentCoeff m (u - v) = secondMomentCoeff m u - secondMomentCoeff m v := by
  simp [secondMomentCoeff, mul_sub, Finset.sum_sub_distrib]

theorem secondMomentCoeff_smul (m : ℕ) (c : ℝ) (w : Fin 5 → ℝ) :
    secondMomentCoeff m (c • w) = c * secondMomentCoeff m w := by
  simp only [secondMomentCoeff, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nodal vector of second-moment truncation coefficients across `m : ℕ`. -/
noncomputable def secondMomentVec (w₁ w₂ : Fin 5 → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => secondMomentCoeff 1 w₁
  | 2 => secondMomentCoeff 2 w₂
  | _ + 3 => 0

@[simp, grind =] theorem secondMomentVec_zero (w₁ w₂ : Fin 5 → ℝ) :
    secondMomentVec w₁ w₂ 0 = 0 := rfl

@[simp, grind =] theorem secondMomentVec_one (w₁ w₂ : Fin 5 → ℝ) :
    secondMomentVec w₁ w₂ 1 = secondMomentCoeff 1 w₁ := rfl

@[simp, grind =] theorem secondMomentVec_two (w₁ w₂ : Fin 5 → ℝ) :
    secondMomentVec w₁ w₂ 2 = secondMomentCoeff 2 w₂ := rfl

@[simp, grind =] theorem secondMomentVec_add_three (w₁ w₂ : Fin 5 → ℝ) (m : ℕ) :
    secondMomentVec w₁ w₂ (m + 3) = 0 := rfl

theorem secondMomentVec_of_three_le (w₁ w₂ : Fin 5 → ℝ) {m : ℕ} (hm : 3 ≤ m) :
    secondMomentVec w₁ w₂ m = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; rw [add_comm 3 k]; rfl

/-- Explicit solution of the $3 \times 3$ Vandermonde moment system on `j ∈ {1, 2, 3}`,
constructing for any `m : ℕ` and `(w₀, μ, w₄)` the unique consistent 5-point stencil with
boundary weight `w₀`, second-moment coefficient `μ`, and trailing weight `w₄`. -/
noncomputable def makeConsistentStencil (m : ℕ) (w₀ μ w₄ : ℝ) : Fin 5 → ℝ :=
  ![w₀,
    μ + (m : ℝ) - 5 / 2 - 3 * w₀ - w₄,
    -2 * μ - 2 * (m : ℝ) + 4 + 3 * w₀ + 3 * w₄,
    μ + (m : ℝ) - 3 / 2 - w₀ - 3 * w₄,
    w₄]

theorem makeConsistentStencil_def (m : ℕ) (w₀ μ w₄ : ℝ) :
    makeConsistentStencil m w₀ μ w₄ =
      ![w₀, μ + (m : ℝ) - 5 / 2 - 3 * w₀ - w₄, -2 * μ - 2 * (m : ℝ) + 4 + 3 * w₀ + 3 * w₄,
        μ + (m : ℝ) - 3 / 2 - w₀ - 3 * w₄, w₄] := rfl

@[simp, grind =] theorem makeConsistentStencil_zero (m : ℕ) (w₀ μ w₄ : ℝ) :
    makeConsistentStencil m w₀ μ w₄ 0 = w₀ := rfl

@[simp, grind =] theorem makeConsistentStencil_one (m : ℕ) (w₀ μ w₄ : ℝ) :
    makeConsistentStencil m w₀ μ w₄ 1 = μ + (m : ℝ) - 5 / 2 - 3 * w₀ - w₄ := rfl

@[simp, grind =] theorem makeConsistentStencil_two (m : ℕ) (w₀ μ w₄ : ℝ) :
    makeConsistentStencil m w₀ μ w₄ 2 = -2 * μ - 2 * (m : ℝ) + 4 + 3 * w₀ + 3 * w₄ := rfl

@[simp, grind =] theorem makeConsistentStencil_three (m : ℕ) (w₀ μ w₄ : ℝ) :
    makeConsistentStencil m w₀ μ w₄ 3 = μ + (m : ℝ) - 3 / 2 - w₀ - 3 * w₄ := rfl

@[simp, grind =] theorem makeConsistentStencil_four (m : ℕ) (w₀ μ w₄ : ℝ) :
    makeConsistentStencil m w₀ μ w₄ 4 = w₄ := rfl

/-- Every stencil produced by `makeConsistentStencil` satisfies `IsConsistentBoundaryStencil m`. -/
theorem isConsistentBoundaryStencil_makeConsistentStencil (m : ℕ) (w₀ μ w₄ : ℝ) :
    IsConsistentBoundaryStencil m (makeConsistentStencil m w₀ μ w₄) := by
  refine ⟨?_, ?_⟩
  · rw [Fin.sum_univ_five]
    simp only [makeConsistentStencil_zero, makeConsistentStencil_one, makeConsistentStencil_two,
      makeConsistentStencil_three, makeConsistentStencil_four]; ring
  · rw [Fin.sum_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
      makeConsistentStencil_zero, makeConsistentStencil_one, makeConsistentStencil_two,
      makeConsistentStencil_three, makeConsistentStencil_four]
    norm_num; ring

/-- The second-moment coefficient of `makeConsistentStencil m w₀ μ w₄` equals `μ`. -/
@[simp, grind =]
theorem secondMomentCoeff_makeConsistentStencil (m : ℕ) (w₀ μ w₄ : ℝ) :
    secondMomentCoeff m (makeConsistentStencil m w₀ μ w₄) = μ := by
  rw [secondMomentCoeff, Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    makeConsistentStencil_zero, makeConsistentStencil_one, makeConsistentStencil_two,
    makeConsistentStencil_three, makeConsistentStencil_four]
  norm_num; ring

private theorem eq_zero_of_zero_moments (m : ℕ) {u : Fin 5 → ℝ}
    (hu0 : u 0 = 0) (hu4 : u 4 = 0) (hs0 : (∑ j : Fin 5, u j) = 0)
    (hs1 : (∑ j : Fin 5, ((j.1 : ℝ) - (m : ℝ)) * u j) = 0)
    (hs2 : secondMomentCoeff m u = 0) : u = 0 := by
  have hm1 : (∑ j : Fin 5, (j.1 : ℝ) * u j) = 0 := by
    have hsplit : (∑ j : Fin 5, (j.1 : ℝ) * u j) =
        (∑ j : Fin 5, ((j.1 : ℝ) - (m : ℝ)) * u j) + (m : ℝ) * ∑ j : Fin 5, u j := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, hs1, hs0]; ring
  have hm2 : (∑ j : Fin 5, (j.1 : ℝ) ^ 2 * u j) = 0 := by
    have hsplit : (∑ j : Fin 5, (j.1 : ℝ) ^ 2 * u j) =
        2 * secondMomentCoeff m u + 2 * (m : ℝ) * (∑ j : Fin 5, (j.1 : ℝ) * u j) -
          (m : ℝ) ^ 2 * ∑ j : Fin 5, u j := by
      simp only [secondMomentCoeff, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, hs2, hm1, hs0]; ring
  rw [Fin.sum_univ_five] at hs0 hm1 hm2
  norm_num [hu0, hu4] at hs0 hm1 hm2
  ext i; fin_cases i
  · exact hu0
  · change u 1 = 0; linarith
  · change u 2 = 0; linarith
  · change u 3 = 0; linarith
  · exact hu4

/-- Uniqueness of the Vandermonde moment parameterization: every consistent 5-point stencil `w` at
node `m` equals `makeConsistentStencil m (w 0) (secondMomentCoeff m w) (w 4)`. -/
theorem eq_makeConsistentStencil_of_isConsistentBoundaryStencil {m : ℕ} {w : Fin 5 → ℝ}
    (hw : IsConsistentBoundaryStencil m w) :
    w = makeConsistentStencil m (w 0) (secondMomentCoeff m w) (w 4) := by
  let w' := makeConsistentStencil m (w 0) (secondMomentCoeff m w) (w 4)
  have hw' := isConsistentBoundaryStencil_makeConsistentStencil m (w 0) (secondMomentCoeff m w)
    (w 4)
  refine sub_eq_zero.mp (eq_zero_of_zero_moments m (sub_self _) (sub_self _) ?_ ?_ ?_)
  · simp [Finset.sum_sub_distrib, hw.1, hw'.1]
  · simp [mul_sub, Finset.sum_sub_distrib, hw.2, hw'.2]
  · rw [secondMomentCoeff_sub, secondMomentCoeff_makeConsistentStencil, sub_self]

/-- Six-dimensional affine subspace of `((Fin 5 → ℝ) × (Fin 5 → ℝ))` consisting of all consistent
near-boundary closure pairs `(w₁, w₂)`. -/
def consistencyAffineSubspace : AffineSubspace ℝ ((Fin 5 → ℝ) × (Fin 5 → ℝ)) where
  carrier := {p | IsConsistentClosurePair p.1 p.2}
  smul_vsub_vadd_mem' c {p₁ p₂ p₃} hp₁ hp₂ hp₃ := by
    have hstep : ∀ (m : ℕ) {u₁ u₂ u₃ : Fin 5 → ℝ},
        IsConsistentBoundaryStencil m u₁ → IsConsistentBoundaryStencil m u₂ →
        IsConsistentBoundaryStencil m u₃ → IsConsistentBoundaryStencil m (c • (u₁ - u₂) + u₃) := by
      intro m u₁ u₂ u₃ hu₁ hu₂ hu₃; refine ⟨?_, ?_⟩
      · have hs : (∑ j : Fin 5, (c • (u₁ - u₂) + u₃) j) =
            c * ((∑ j, u₁ j) - (∑ j, u₂ j)) + ∑ j, u₃ j := by
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        rw [hs, hu₁.1, hu₂.1, hu₃.1]; ring
      · have hm : (∑ j : Fin 5, ((j.1 : ℝ) - (m : ℝ)) * (c • (u₁ - u₂) + u₃) j) =
            c * ((∑ j, ((j.1 : ℝ) - (m : ℝ)) * u₁ j) - (∑ j, ((j.1 : ℝ) - (m : ℝ)) * u₂ j)) +
              ∑ j, ((j.1 : ℝ) - (m : ℝ)) * u₃ j := by
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_add, mul_sub,
            Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hm, hu₁.2, hu₂.2, hu₃.2]; ring
    exact ⟨hstep 1 hp₁.1 hp₂.1 hp₃.1, hstep 2 hp₁.2 hp₂.2 hp₃.2⟩

@[simp] theorem consistencyAffineSubspace_carrier :
    (consistencyAffineSubspace : Set ((Fin 5 → ℝ) × (Fin 5 → ℝ))) =
      {p | IsConsistentClosurePair p.1 p.2} := rfl

@[simp, grind =] theorem mem_consistencyAffineSubspace {p : (Fin 5 → ℝ) × (Fin 5 → ℝ)} :
    p ∈ consistencyAffineSubspace ↔ IsConsistentClosurePair p.1 p.2 := Iff.rfl

theorem nonempty_consistencyAffineSubspace :
    Set.Nonempty (consistencyAffineSubspace : Set ((Fin 5 → ℝ) × (Fin 5 → ℝ))) :=
  ⟨(makeConsistentStencil 1 0 0 0, makeConsistentStencil 2 0 0 0),
    ⟨isConsistentBoundaryStencil_makeConsistentStencil 1 0 0 0,
      isConsistentBoundaryStencil_makeConsistentStencil 2 0 0 0⟩⟩

/-- Nonemptiness of the six-dimensional boundary consistency affine subspace. -/
instance instNonemptyConsistencyAffineSubspace : Nonempty consistencyAffineSubspace :=
  ⟨⟨(makeConsistentStencil 1 0 0 0, makeConsistentStencil 2 0 0 0),
    ⟨isConsistentBoundaryStencil_makeConsistentStencil 1 0 0 0,
      isConsistentBoundaryStencil_makeConsistentStencil 2 0 0 0⟩⟩⟩

/-- Explicit characterization of `consistencyAffineSubspace.direction`. -/
theorem mem_direction_consistencyAffineSubspace {v : (Fin 5 → ℝ) × (Fin 5 → ℝ)} :
    v ∈ consistencyAffineSubspace.direction ↔
      ((∑ j : Fin 5, v.1 j) = 0 ∧ (∑ j : Fin 5, ((j.1 : ℝ) - (1 : ℕ)) * v.1 j) = 0) ∧
        ((∑ j : Fin 5, v.2 j) = 0 ∧ (∑ j : Fin 5, ((j.1 : ℝ) - (2 : ℕ)) * v.2 j) = 0) := by
  let p₀ : (Fin 5 → ℝ) × (Fin 5 → ℝ) :=
    (makeConsistentStencil 1 0 0 0, makeConsistentStencil 2 0 0 0)
  have hp₀ : p₀ ∈ consistencyAffineSubspace :=
    ⟨isConsistentBoundaryStencil_makeConsistentStencil 1 0 0 0,
      isConsistentBoundaryStencil_makeConsistentStencil 2 0 0 0⟩
  have hdir : v ∈ consistencyAffineSubspace.direction ↔ v + p₀ ∈ consistencyAffineSubspace := by
    simpa [vsub_eq_sub, add_sub_cancel_right] using
      (AffineSubspace.vsub_right_mem_direction_iff_mem hp₀ (v + p₀))
  rw [hdir, mem_consistencyAffineSubspace, IsConsistentClosurePair,
    IsConsistentBoundaryStencil, IsConsistentBoundaryStencil]
  have hs1 : (∑ j : Fin 5, (v + p₀).1 j) = (∑ j, v.1 j) + ∑ j, p₀.1 j := by
    simp [Finset.sum_add_distrib]
  have hs2 : (∑ j : Fin 5, (v + p₀).2 j) = (∑ j, v.2 j) + ∑ j, p₀.2 j := by
    simp [Finset.sum_add_distrib]
  have hm1 : (∑ j : Fin 5, ((j.1 : ℝ) - (1 : ℕ)) * (v + p₀).1 j) =
      (∑ j, ((j.1 : ℝ) - (1 : ℕ)) * v.1 j) + ∑ j, ((j.1 : ℝ) - (1 : ℕ)) * p₀.1 j := by
    simp [mul_add, Finset.sum_add_distrib]
  have hm2 : (∑ j : Fin 5, ((j.1 : ℝ) - (2 : ℕ)) * (v + p₀).2 j) =
      (∑ j, ((j.1 : ℝ) - (2 : ℕ)) * v.2 j) + ∑ j, ((j.1 : ℝ) - (2 : ℕ)) * p₀.2 j := by
    simp [mul_add, Finset.sum_add_distrib]
  rw [hs1, hs2, hm1, hm2, hp₀.1.1, hp₀.1.2, hp₀.2.1, hp₀.2.2]
  exact ⟨fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- Homogeneous 5-point stencil variation parameterized by `(v 0, secondMomentCoeff m v, v 4)`. -/
noncomputable def makeHomogeneousStencil (q : Fin 3 → ℝ) (i : Fin 5) : ℝ :=
  match i.1 with
  | 0 => q 0
  | 1 => q 1 - 3 * q 0 - q 2
  | 2 => -2 * q 1 + 3 * q 0 + 3 * q 2
  | 3 => q 1 - q 0 - 3 * q 2
  | _ => q 2

private theorem sum_makeHomogeneousStencil (q : Fin 3 → ℝ) :
    (∑ j : Fin 5, makeHomogeneousStencil q j) = 0 := by
  rw [Fin.sum_univ_five]; dsimp [makeHomogeneousStencil]; norm_num; ring

private theorem firstMoment_makeHomogeneousStencil (m : ℕ) (q : Fin 3 → ℝ) :
    (∑ j : Fin 5, ((j.1 : ℝ) - (m : ℝ)) * makeHomogeneousStencil q j) = 0 := by
  rw [Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one]
  dsimp [makeHomogeneousStencil]; norm_num; ring

private theorem secondMomentCoeff_makeHomogeneousStencil (m : ℕ) (q : Fin 3 → ℝ) :
    secondMomentCoeff m (makeHomogeneousStencil q) = q 1 := by
  rw [secondMomentCoeff, Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one]
  dsimp [makeHomogeneousStencil]; norm_num; ring

private theorem eq_makeHomogeneousStencil_of_moments (m : ℕ) {u : Fin 5 → ℝ}
    (h0 : (∑ j : Fin 5, u j) = 0)
    (h1 : (∑ j : Fin 5, ((j.1 : ℝ) - (m : ℝ)) * u j) = 0) :
    u = makeHomogeneousStencil ![u 0, secondMomentCoeff m u, u 4] := by
  let u' := makeHomogeneousStencil ![u 0, secondMomentCoeff m u, u 4]
  refine sub_eq_zero.mp (eq_zero_of_zero_moments m (sub_self _) (sub_self _) ?_ ?_ ?_)
  · simp [Finset.sum_sub_distrib, h0, sum_makeHomogeneousStencil]
  · simp [mul_sub, Finset.sum_sub_distrib, h1, firstMoment_makeHomogeneousStencil]
  · simp [secondMomentCoeff_sub, secondMomentCoeff_makeHomogeneousStencil]

/-- Explicit linear isomorphism between `consistencyAffineSubspace.direction` and
`(Fin 3 → ℝ) × (Fin 3 → ℝ)` extracting `(v 0, secondMomentCoeff m v, v 4)` on each component. -/
noncomputable def consistencyDirectionEquiv :
    consistencyAffineSubspace.direction ≃ₗ[ℝ] (Fin 3 → ℝ) × (Fin 3 → ℝ) where
  toFun d :=
    (![d.1.1 0, secondMomentCoeff 1 d.1.1, d.1.1 4],
     ![d.1.2 0, secondMomentCoeff 2 d.1.2, d.1.2 4])
  invFun q :=
    ⟨(makeHomogeneousStencil q.1, makeHomogeneousStencil q.2), by
      exact mem_direction_consistencyAffineSubspace.mpr
        ⟨⟨sum_makeHomogeneousStencil q.1, firstMoment_makeHomogeneousStencil 1 q.1⟩,
         ⟨sum_makeHomogeneousStencil q.2, firstMoment_makeHomogeneousStencil 2 q.2⟩⟩⟩
  left_inv d := by
    obtain ⟨⟨h10, h11⟩, ⟨h20, h21⟩⟩ := mem_direction_consistencyAffineSubspace.mp d.2
    ext1
    exact Prod.ext (eq_makeHomogeneousStencil_of_moments 1 h10 h11).symm
      (eq_makeHomogeneousStencil_of_moments 2 h20 h21).symm
  right_inv q := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · fin_cases i <;> [rfl; exact secondMomentCoeff_makeHomogeneousStencil 1 q.1; rfl]
    · fin_cases i <;> [rfl; exact secondMomentCoeff_makeHomogeneousStencil 2 q.2; rfl]
  map_add' d₁ d₂ := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · fin_cases i <;> [rfl; exact secondMomentCoeff_add 1 d₁.1.1 d₂.1.1; rfl]
    · fin_cases i <;> [rfl; exact secondMomentCoeff_add 2 d₁.1.2 d₂.1.2; rfl]
  map_smul' c d := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · fin_cases i <;> [rfl; exact secondMomentCoeff_smul 1 c d.1.1; rfl]
    · fin_cases i <;> [rfl; exact secondMomentCoeff_smul 2 c d.1.2; rfl]

/-- The consistency affine manifold of 5-point closure pairs `(w₁, w₂)` has dimension `6`. -/
theorem finrank_direction_consistencyAffineSubspace :
    Module.finrank ℝ consistencyAffineSubspace.direction = 6 := by
  rw [LinearEquiv.finrank_eq consistencyDirectionEquiv, Module.finrank_prod,
    Module.finrank_fin_fun]

/-- Surjectivity of `(w₁, w₂) ↦ (w₁ 0, secondMomentCoeff 1 w₁, w₂ 0, secondMomentCoeff 2 w₂)`
from `{p | IsConsistentClosurePair p.1 p.2}` onto `ℝ × ℝ × ℝ × ℝ`. -/
theorem surjective_closureMomentMap :
    Function.Surjective
      (fun p : {p : (Fin 5 → ℝ) × (Fin 5 → ℝ) | IsConsistentClosurePair p.1 p.2} ↦
        (p.1.1 0, secondMomentCoeff 1 p.1.1, p.1.2 0, secondMomentCoeff 2 p.1.2)) := by
  rintro ⟨a₁, μ₁, a₂, μ₂⟩
  exact ⟨⟨(makeConsistentStencil 1 a₁ μ₁ 0, makeConsistentStencil 2 a₂ μ₂ 0),
    ⟨isConsistentBoundaryStencil_makeConsistentStencil 1 a₁ μ₁ 0,
      isConsistentBoundaryStencil_makeConsistentStencil 2 a₂ μ₂ 0⟩⟩, by simp⟩

/-- Surjectivity of the boundary-weight and second-moment map on `consistencyAffineSubspace`. -/
theorem surjective_consistencyAffineSubspace_momentMap :
    Function.Surjective
      (fun p : consistencyAffineSubspace ↦
        (p.1.1 0, secondMomentCoeff 1 p.1.1, p.1.2 0, secondMomentCoeff 2 p.1.2)) :=
  surjective_closureMomentMap

/-! ### 3. Exact polynomial action, benchmark closures, and shifted second-moment counterexample -/

/-- Under `IsConsistentClosurePair w₁ w₂`, `dimensionlessDeriv` annihilates constants. -/
theorem dimensionlessDeriv_const {w₁ w₂ : Fin 5 → ℝ} (hw : IsConsistentClosurePair w₁ w₂)
    (c : ℝ) (m : ℕ) : dimensionlessDeriv w₁ w₂ (fun _ ↦ c) m = 0 := by
  rcases m with _ | _ | _ | k
  · rfl
  · rw [dimensionlessDeriv_one, boundaryStencilRaw_const, hw.1.1, zero_mul]
  · rw [dimensionlessDeriv_two, boundaryStencilRaw_const, hw.2.1, zero_mul]
  · exact upwind5Raw_const (k + 3) c

/-- Under `IsConsistentClosurePair w₁ w₂`, `semiDiscreteDeriv` annihilates constants. -/
theorem semiDiscreteDeriv_const {w₁ w₂ : Fin 5 → ℝ} (hw : IsConsistentClosurePair w₁ w₂)
    (Δx c : ℝ) (m : ℕ) : semiDiscreteDeriv w₁ w₂ Δx (fun _ ↦ c) m = 0 := by
  rw [semiDiscreteDeriv, dimensionlessDeriv_const hw c m, mul_zero]

private theorem boundaryStencilRaw_natCast_of_consistent {m : ℕ} {w : Fin 5 → ℝ}
    (hw : IsConsistentBoundaryStencil m w) : boundaryStencilRaw w (fun j ↦ (j : ℝ)) = 1 := by
  have hsplit : boundaryStencilRaw w (fun j ↦ (j : ℝ)) =
      (∑ j : Fin 5, ((j.1 : ℝ) - (m : ℝ)) * w j) + (m : ℝ) * ∑ j : Fin 5, w j := by
    simp only [boundaryStencilRaw, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, hw.1, hw.2]; ring

/-- Exact linear reproduction: `dimensionlessDeriv w₁ w₂ (fun j ↦ (j : ℝ)) m = 1` for `1 ≤ m`. -/
theorem dimensionlessDeriv_natCast {w₁ w₂ : Fin 5 → ℝ} (hw : IsConsistentClosurePair w₁ w₂)
    {m : ℕ} (hm : 1 ≤ m) : dimensionlessDeriv w₁ w₂ (fun j ↦ (j : ℝ)) m = 1 := by
  match m with
  | 0 => omega
  | 1 => exact boundaryStencilRaw_natCast_of_consistent hw.1
  | 2 => exact boundaryStencilRaw_natCast_of_consistent hw.2
  | k + 3 =>
    rw [dimensionlessDeriv_add_three, upwind5Raw]
    have hcast : ∀ i : Fin 6, ((k + 3 - 3 + i.1 : ℕ) : ℝ) = (k + 3 : ℕ) + ((i.1 : ℝ) - 3) := by
      intro i; have hk : k + 3 - 3 + i.1 = k + i.1 := by omega
      rw [hk]; push_cast; ring
    have hsplit : (∑ i : Fin 6, upwind5Weights i * ((k + 3 - 3 + i.1 : ℕ) : ℝ)) =
        ((k + 3 : ℕ) : ℝ) * (∑ i : Fin 6, upwind5Weights i) +
          ∑ i : Fin 6, ((i.1 : ℝ) - 3) * upwind5Weights i := by
      simp only [hcast, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, sum_upwind5Weights, sum_firstMoment_upwind5Weights]; ring

private theorem boundaryStencilRaw_half_sq_of_consistent {m : ℕ} {w : Fin 5 → ℝ}
    (hw : IsConsistentBoundaryStencil m w) :
    boundaryStencilRaw w (fun j ↦ (1 / 2 : ℝ) * (j : ℝ) ^ 2) =
      (m : ℝ) + secondMomentCoeff m w := by
  have hsplit : boundaryStencilRaw w (fun j ↦ (1 / 2 : ℝ) * (j : ℝ) ^ 2) =
      (1 / 2 : ℝ) * (m : ℝ) ^ 2 * (∑ j : Fin 5, w j) +
        (m : ℝ) * (∑ j : Fin 5, ((j.1 : ℝ) - (m : ℝ)) * w j) + secondMomentCoeff m w := by
    simp only [boundaryStencilRaw, secondMomentCoeff, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, hw.1, hw.2]; ring

/-- Exact quadratic reproduction: on `j ↦ (1 / 2) * j ^ 2`, `dimensionlessDeriv` at `1 ≤ m` yields
`m + secondMomentVec w₁ w₂ m`. -/
theorem dimensionlessDeriv_half_sq {w₁ w₂ : Fin 5 → ℝ} (hw : IsConsistentClosurePair w₁ w₂)
    {m : ℕ} (hm : 1 ≤ m) :
    dimensionlessDeriv w₁ w₂ (fun j ↦ (1 / 2 : ℝ) * (j : ℝ) ^ 2) m =
      (m : ℝ) + secondMomentVec w₁ w₂ m := by
  match m with
  | 0 => omega
  | 1 => exact boundaryStencilRaw_half_sq_of_consistent hw.1
  | 2 => exact boundaryStencilRaw_half_sq_of_consistent hw.2
  | k + 3 =>
    rw [dimensionlessDeriv_add_three, secondMomentVec_add_three, add_zero, upwind5Raw]
    have hcast : ∀ i : Fin 6, ((k + 3 - 3 + i.1 : ℕ) : ℝ) = (k + 3 : ℕ) + ((i.1 : ℝ) - 3) := by
      intro i; have hk : k + 3 - 3 + i.1 = k + i.1 := by omega
      rw [hk]; push_cast; ring
    have hsplit :
        (∑ i : Fin 6, upwind5Weights i * ((1 / 2 : ℝ) * ((k + 3 - 3 + i.1 : ℕ) : ℝ) ^ 2)) =
          (1 / 2 : ℝ) * ((k + 3 : ℕ) : ℝ) ^ 2 * (∑ i : Fin 6, upwind5Weights i) +
            ((k + 3 : ℕ) : ℝ) * (∑ i : Fin 6, ((i.1 : ℝ) - 3) * upwind5Weights i) +
            (1 / 2 : ℝ) * ∑ i : Fin 6, ((i.1 : ℝ) - 3) ^ 2 * upwind5Weights i := by
      simp only [hcast, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, sum_upwind5Weights, sum_firstMoment_upwind5Weights,
      sum_higherMoment_upwind5Weights 2 (by simp)]; ring

/-- The literal shifted second-moment expression
$\frac{1}{2}\left[\sum_{j=0}^4 (j - m)^2 w_j - 1\right]$ printed in the compiled preprint. -/
noncomputable def paperSigma (m : ℕ) (w : Fin 5 → ℝ) : ℝ :=
  (1 / 2) * ((∑ j : Fin 5, ((j.1 : ℝ) - (m : ℝ)) ^ 2 * w j) - 1)

theorem paperSigma_def (m : ℕ) (w : Fin 5 → ℝ) :
    paperSigma m w = (1 / 2) * ((∑ j : Fin 5, ((j.1 : ℝ) - (m : ℝ)) ^ 2 * w j) - 1) := rfl

theorem paperSigma_eq_secondMomentCoeff_sub_half (m : ℕ) (w : Fin 5 → ℝ) :
    paperSigma m w = secondMomentCoeff m w - 1 / 2 := by rw [paperSigma, secondMomentCoeff]; ring

/-- Standard baseline closure `[-3/2, 2, -1/2, 0, 0]` at node `m = 1`. -/
noncomputable def standardStencil1 : Fin 5 → ℝ := ![-3 / 2, 2, -1 / 2, 0, 0]

/-- Standard third-order upwind-biased Taylor closure `[1/6, -1, 1/2, 1/3, 0]` at node `m = 2`. -/
noncomputable def standardStencil2 : Fin 5 → ℝ := ![1 / 6, -1, 1 / 2, 1 / 3, 0]

/-- Classical 4-point third-order Taylor closure `[-1/3, -1/2, 1, -1/6, 0]` at node `m = 1`. -/
noncomputable def taylor3Stencil1 : Fin 5 → ℝ := ![-1 / 3, -1 / 2, 1, -1 / 6, 0]

/-- Classical 5-point fourth-order Taylor closure `[-1/4, -5/6, 3/2, -1/2, 1/12]` at `m = 1`. -/
noncomputable def taylor4Stencil1 : Fin 5 → ℝ := ![-1 / 4, -5 / 6, 3 / 2, -1 / 2, 1 / 12]

/-- Classical 5-point fourth-order central Taylor closure `[1/12, -2/3, 0, 2/3, -1/12]` at `m = 2`.
-/
noncomputable def taylor4Stencil2 : Fin 5 → ℝ := ![1 / 12, -2 / 3, 0, 2 / 3, -1 / 12]

/-- Classical 3-point second-order centered closure `[0, -1/2, 0, 1/2, 0]` at node `m = 2`. -/
noncomputable def centered2Stencil2 : Fin 5 → ℝ := ![0, -1 / 2, 0, 1 / 2, 0]

/-- Exact rationalized 4-decimal accuracy-only SSP-RK3 closure weights at node `m = 1`. -/
noncomputable def sspRK3AccOnlyRaw1 : Fin 5 → ℝ :=
  ![-3813 / 10000, -10401 / 10000, 28808 / 10000, -21158 / 10000, 6565 / 10000]

/-- Exact rationalized 4-decimal accuracy-only SSP-RK3 closure weights at node `m = 2`. -/
noncomputable def sspRK3AccOnlyRaw2 : Fin 5 → ℝ :=
  ![13259 / 10000, -41180 / 10000, 26053 / 10000, 8400 / 10000, -6533 / 10000]

/-- Exact rationalized 4-decimal stability-augmented SSP-RK3 closure weights at node `m = 1`. -/
noncomputable def sspRK3AccStabRaw1 : Fin 5 → ℝ :=
  ![-17107 / 10000, 19061 / 10000, 468 / 10000, 274 / 10000, -2695 / 10000]

/-- Exact rationalized 4-decimal stability-augmented SSP-RK3 closure weights at node `m = 2`. -/
noncomputable def sspRK3AccStabRaw2 : Fin 5 → ℝ :=
  ![-11578 / 10000, 10039 / 10000, 11578 / 10000, -16957 / 10000, 6917 / 10000]

theorem isConsistentBoundaryStencil_standardStencil1 :
    IsConsistentBoundaryStencil 1 standardStencil1 := by
  simp only [IsConsistentBoundaryStencil, standardStencil1, Fin.sum_univ_five]; norm_num

theorem isConsistentBoundaryStencil_standardStencil2 :
    IsConsistentBoundaryStencil 2 standardStencil2 := by
  simp only [IsConsistentBoundaryStencil, standardStencil2, Fin.sum_univ_five]; norm_num

theorem isConsistentClosurePair_standard :
    IsConsistentClosurePair standardStencil1 standardStencil2 :=
  ⟨isConsistentBoundaryStencil_standardStencil1, isConsistentBoundaryStencil_standardStencil2⟩

theorem isConsistentBoundaryStencil_taylor3Stencil1 :
    IsConsistentBoundaryStencil 1 taylor3Stencil1 := by
  simp only [IsConsistentBoundaryStencil, taylor3Stencil1, Fin.sum_univ_five]; norm_num

theorem isConsistentBoundaryStencil_taylor4Stencil1 :
    IsConsistentBoundaryStencil 1 taylor4Stencil1 := by
  simp only [IsConsistentBoundaryStencil, taylor4Stencil1, Fin.sum_univ_five]; norm_num

theorem isConsistentBoundaryStencil_taylor4Stencil2 :
    IsConsistentBoundaryStencil 2 taylor4Stencil2 := by
  simp only [IsConsistentBoundaryStencil, taylor4Stencil2, Fin.sum_univ_five]; norm_num

theorem isConsistentClosurePair_taylor4 :
    IsConsistentClosurePair taylor4Stencil1 taylor4Stencil2 :=
  ⟨isConsistentBoundaryStencil_taylor4Stencil1, isConsistentBoundaryStencil_taylor4Stencil2⟩

theorem isConsistentBoundaryStencil_centered2Stencil2 :
    IsConsistentBoundaryStencil 2 centered2Stencil2 := by
  simp only [IsConsistentBoundaryStencil, centered2Stencil2, Fin.sum_univ_five]; norm_num

/-- Four-decimal rounding sum bounds for the printed SSP-RK3 optimized closure vectors. -/
theorem abs_sum_sspRK3Raw_le :
    |∑ j : Fin 5, sspRK3AccOnlyRaw1 j| ≤ 1 / 10000 ∧
      |∑ j : Fin 5, sspRK3AccOnlyRaw2 j| ≤ 1 / 10000 ∧
      |∑ j : Fin 5, sspRK3AccStabRaw1 j| ≤ 1 / 10000 ∧
      |∑ j : Fin 5, sspRK3AccStabRaw2 j| ≤ 1 / 10000 := by
  simp only [sspRK3AccOnlyRaw1, sspRK3AccOnlyRaw2, sspRK3AccStabRaw1, sspRK3AccStabRaw2,
    Fin.sum_univ_five]; norm_num

@[simp] theorem secondMomentCoeff_standardStencil1 : secondMomentCoeff 1 standardStencil1 = -1 := by
  simp only [secondMomentCoeff, standardStencil1, Fin.sum_univ_five]; norm_num

@[simp] theorem secondMomentCoeff_standardStencil2 : secondMomentCoeff 2 standardStencil2 = 0 := by
  simp only [secondMomentCoeff, standardStencil2, Fin.sum_univ_five]; norm_num

/-- Exact one-hop and two-hop actions of `interiorStencilOp standardStencil1 standardStencil2` on
`secondMomentVec standardStencil1 standardStencil2` at the near-boundary nodes `m ∈ {1, 2}`. -/
theorem interiorStencilOp_standard_secondMomentVec :
    interiorStencilOp standardStencil1 standardStencil2
        (secondMomentVec standardStencil1 standardStencil2) 1 = -2 ∧
      interiorStencilOp standardStencil1 standardStencil2
        (secondMomentVec standardStencil1 standardStencil2) 2 = 1 ∧
      ((interiorStencilOp standardStencil1 standardStencil2)^[2]
        (secondMomentVec standardStencil1 standardStencil2)) 1 = -9 / 2 ∧
      ((interiorStencilOp standardStencil1 standardStencil2)^[2]
        (secondMomentVec standardStencil1 standardStencil2)) 2 = 29 / 12 := by
  have hf5 : (0 : Fin 5).1 = 0 ∧ (1 : Fin 5).1 = 1 ∧ (2 : Fin 5).1 = 2 ∧
      (3 : Fin 5).1 = 3 ∧ (4 : Fin 5).1 = 4 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hf6 : (0 : Fin 6).1 = 0 ∧ (1 : Fin 6).1 = 1 ∧ (2 : Fin 6).1 = 2 ∧
      (3 : Fin 6).1 = 3 ∧ (4 : Fin 6).1 = 4 ∧ (5 : Fin 6).1 = 5 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hs1 : standardStencil1 0 = -3 / 2 ∧ standardStencil1 1 = 2 ∧ standardStencil1 2 = -1 / 2 ∧
      standardStencil1 3 = 0 ∧ standardStencil1 4 = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hs1_0, hs1_1, hs1_2, hs1_3, hs1_4⟩ := hs1
  have hs2 : standardStencil2 0 = 1 / 6 ∧ standardStencil2 1 = -1 ∧ standardStencil2 2 = 1 / 2 ∧
      standardStencil2 3 = 1 / 3 ∧ standardStencil2 4 = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hs2_0, hs2_1, hs2_2, hs2_3, hs2_4⟩ := hs2
  have hσ1 := secondMomentCoeff_standardStencil1
  have hσ2 := secondMomentCoeff_standardStencil2
  have hd1 : interiorStencilOp standardStencil1 standardStencil2
      (secondMomentVec standardStencil1 standardStencil2) 1 = -2 := by
    rw [interiorStencilOp_def, dimensionlessDeriv_one, boundaryStencilRaw_def, Fin.sum_univ_five]
    simp only [hf5, Nat.one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte, secondMomentVec_one,
      secondMomentVec_two, show secondMomentVec standardStencil1 standardStencil2 3 = 0 from rfl,
      show secondMomentVec standardStencil1 standardStencil2 4 = 0 from rfl,
      hσ1, hσ2, hs1_0, hs1_1, hs1_2, hs1_3, hs1_4]
    norm_num
  have hd2 : interiorStencilOp standardStencil1 standardStencil2
      (secondMomentVec standardStencil1 standardStencil2) 2 = 1 := by
    rw [interiorStencilOp_def, dimensionlessDeriv_two, boundaryStencilRaw_def, Fin.sum_univ_five]
    simp only [hf5, Nat.one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte, secondMomentVec_one,
      secondMomentVec_two, show secondMomentVec standardStencil1 standardStencil2 3 = 0 from rfl,
      show secondMomentVec standardStencil1 standardStencil2 4 = 0 from rfl,
      hσ1, hσ2, hs2_0, hs2_1, hs2_2, hs2_3, hs2_4]
    norm_num
  have hd3 : interiorStencilOp standardStencil1 standardStencil2
      (secondMomentVec standardStencil1 standardStencil2) 3 = -1 / 4 := by
    change upwind5Raw (0 + 3)
      (fun j ↦ if j = 0 then 0 else secondMomentVec standardStencil1 standardStencil2 j) = -1 / 4
    rw [upwind5Raw_def, Fin.sum_univ_six]
    simp only [hf6, Nat.sub_self, zero_add, Nat.one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte,
      secondMomentVec_one, secondMomentVec_two,
      show secondMomentVec standardStencil1 standardStencil2 3 = 0 from rfl,
      show secondMomentVec standardStencil1 standardStencil2 4 = 0 from rfl,
      show secondMomentVec standardStencil1 standardStencil2 5 = 0 from rfl, hσ1, hσ2,
      upwind5Weights_zero, upwind5Weights_one, upwind5Weights_two, upwind5Weights_three,
      upwind5Weights_four, upwind5Weights_five]
    norm_num
  have hd4 : interiorStencilOp standardStencil1 standardStencil2
      (secondMomentVec standardStencil1 standardStencil2) 4 = 1 / 30 := by
    change upwind5Raw (1 + 3)
      (fun j ↦ if j = 0 then 0 else secondMomentVec standardStencil1 standardStencil2 j) = 1 / 30
    rw [upwind5Raw_def, Fin.sum_univ_six]
    simp only [hf6, show 1 + 3 - 3 = 1 from rfl, show 1 + 0 = 1 from rfl, show 1 + 1 = 2 from rfl,
      show 1 + 2 = 3 from rfl, show 1 + 3 = 4 from rfl, show 1 + 4 = 5 from rfl,
      show 1 + 5 = 6 from rfl, Nat.one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte,
      secondMomentVec_one, secondMomentVec_two,
      show secondMomentVec standardStencil1 standardStencil2 3 = 0 from rfl,
      show secondMomentVec standardStencil1 standardStencil2 4 = 0 from rfl,
      show secondMomentVec standardStencil1 standardStencil2 5 = 0 from rfl,
      show secondMomentVec standardStencil1 standardStencil2 6 = 0 from rfl, hσ1, hσ2,
      upwind5Weights_zero, upwind5Weights_one, upwind5Weights_two, upwind5Weights_three,
      upwind5Weights_four, upwind5Weights_five]
    norm_num
  refine ⟨hd1, hd2, ?_, ?_⟩
  · rw [Function.iterate_succ_apply', Function.iterate_one,
      interiorStencilOp_def _ _ (interiorStencilOp _ _ _), dimensionlessDeriv_one,
      boundaryStencilRaw_def, Fin.sum_univ_five]
    simp only [hf5, Nat.one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte]
    rw [hd1, hd2, hd3, hd4, hs1_0, hs1_1, hs1_2, hs1_3, hs1_4]; norm_num
  · rw [Function.iterate_succ_apply', Function.iterate_one,
      interiorStencilOp_def _ _ (interiorStencilOp _ _ _), dimensionlessDeriv_two,
      boundaryStencilRaw_def, Fin.sum_univ_five]
    simp only [hf5, Nat.one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte]
    rw [hd1, hd2, hd3, hd4, hs2_0, hs2_1, hs2_2, hs2_3, hs2_4]; norm_num

@[simp] theorem secondMomentCoeff_taylor3Stencil1 : secondMomentCoeff 1 taylor3Stencil1 = 0 := by
  simp only [secondMomentCoeff, taylor3Stencil1, Fin.sum_univ_five]; norm_num

@[simp] theorem secondMomentCoeff_taylor4Stencil1 : secondMomentCoeff 1 taylor4Stencil1 = 0 := by
  simp only [secondMomentCoeff, taylor4Stencil1, Fin.sum_univ_five]; norm_num

@[simp] theorem secondMomentCoeff_taylor4Stencil2 : secondMomentCoeff 2 taylor4Stencil2 = 0 := by
  simp only [secondMomentCoeff, taylor4Stencil2, Fin.sum_univ_five]; norm_num

@[simp] theorem secondMomentCoeff_centered2Stencil2 :
    secondMomentCoeff 2 centered2Stencil2 = 0 := by
  simp only [secondMomentCoeff, centered2Stencil2, Fin.sum_univ_five]; norm_num

@[simp] theorem paperSigma_standardStencil2 : paperSigma 2 standardStencil2 = -1 / 2 := by
  rw [paperSigma_eq_secondMomentCoeff_sub_half, secondMomentCoeff_standardStencil2]; norm_num

private theorem not_const_mul_isBigO_sq {c : ℝ} (hc : c ≠ 0) :
    ¬ ((fun Δx : ℝ ↦ c * Δx) =O[𝓝[>] (0 : ℝ)] (fun Δx : ℝ ↦ Δx ^ 2)) := by
  intro hO
  obtain ⟨C, hCs⟩ := Asymptotics.isBigO_iff.mp hO
  let M : ℝ := max C 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hrpos : 0 < |c| / (2 * M) := div_pos (abs_pos.mpr hc) (mul_pos two_pos hMpos)
  obtain ⟨δ, hbound, hδpos, hδle⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem hCs (Ioc_mem_nhdsGT hrpos))
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hδpos] at hbound
  have h1 : |c| * δ ≤ M * δ ^ 2 :=
    hbound.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (sq_nonneg δ))
  have h2 : |c| ≤ M * δ := by nlinarith
  have h3 : M * δ ≤ |c| / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hδle (le_of_lt hMpos)
    have hsimp : M * (|c| / (2 * M)) = |c| / 2 := by field_simp [ne_of_gt hMpos]
    linarith
  have hcpos : 0 < |c| := abs_pos.mpr hc
  linarith

/-- Counterexample refuting `paperSigma` on the genuine consistent closure `standardStencil2`:
for every `Δx > 0` and smooth quadratic `u(x) = (1 / 2) * (x - 2 * Δx) ^ 2` (as well as fixed
`q(x) = (1 / 2) * x ^ 2`), `standardStencil2` differentiates the profile with zero error, whereas
`paperSigma 2 standardStencil2 = -1 / 2` leaves an exact `(1 / 2) * Δx` discrepancy that is not
`=O[𝓝[>] 0] (fun Δx ↦ Δx ^ 2)`. -/
theorem paperSigma_counterexample_on_taylor_stencil :
    IsConsistentBoundaryStencil 2 standardStencil2 ∧
      paperSigma 2 standardStencil2 = -1 / 2 ∧
      (∀ Δx > 0,
        let u := fun x : ℝ ↦ (1 / 2) * (x - 2 * Δx) ^ 2
        boundaryStencilOp standardStencil2 Δx (fun j ↦ u ((j : ℝ) * Δx)) =
          deriv u (2 * Δx) ∧
        boundaryStencilOp standardStencil2 Δx (fun j ↦ u ((j : ℝ) * Δx)) -
          deriv u (2 * Δx) -
          paperSigma 2 standardStencil2 * Δx * iteratedDeriv 2 u (2 * Δx) =
          (1 / 2) * Δx) ∧
      ¬ ((fun Δx : ℝ ↦
          let u := fun x : ℝ ↦ (1 / 2) * (x - 2 * Δx) ^ 2
          boundaryStencilOp standardStencil2 Δx (fun j ↦ u ((j : ℝ) * Δx)) -
            deriv u (2 * Δx) -
            paperSigma 2 standardStencil2 * Δx * iteratedDeriv 2 u (2 * Δx))
        =O[𝓝[>] (0 : ℝ)] (fun Δx : ℝ ↦ Δx ^ 2)) ∧
      ¬ ((fun Δx : ℝ ↦
          let q := fun x : ℝ ↦ (1 / 2) * x ^ 2
          boundaryStencilOp standardStencil2 Δx (fun j ↦ q ((j : ℝ) * Δx)) -
            deriv q (2 * Δx) -
            paperSigma 2 standardStencil2 * Δx * iteratedDeriv 2 q (2 * Δx))
        =O[𝓝[>] (0 : ℝ)] (fun Δx : ℝ ↦ Δx ^ 2)) := by
  have hderiv_shift : ∀ a x : ℝ,
      deriv (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - a) ^ 2) x = x - a := by
    intro a x
    have hd : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - a) ^ 2)
        ((1 / 2 : ℝ) * (2 * (x - a) ^ 1 * 1)) x :=
      (((hasDerivAt_id x).sub_const a).pow 2).const_mul (1 / 2 : ℝ)
    rw [hd.deriv]; ring
  have hderiv2_shift : ∀ a x : ℝ,
      iteratedDeriv 2 (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - a) ^ 2) x = 1 := by
    intro a x
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext (hderiv_shift a)]
    exact ((hasDerivAt_id x).sub_const a).deriv
  have hpoint : ∀ Δx > 0,
      let u := fun x : ℝ ↦ (1 / 2) * (x - 2 * Δx) ^ 2
      boundaryStencilOp standardStencil2 Δx (fun j ↦ u ((j : ℝ) * Δx)) = deriv u (2 * Δx) ∧
      boundaryStencilOp standardStencil2 Δx (fun j ↦ u ((j : ℝ) * Δx)) - deriv u (2 * Δx) -
        paperSigma 2 standardStencil2 * Δx * iteratedDeriv 2 u (2 * Δx) = (1 / 2) * Δx := by
    intro Δx _; dsimp only
    have h3 : ((3 : Fin 5).1 : ℝ) = 3 := by norm_num
    have h4 : ((4 : Fin 5).1 : ℝ) = 4 := by norm_num
    have hraw : boundaryStencilRaw standardStencil2
        (fun j ↦ (1 / 2 : ℝ) * ((j : ℝ) * Δx - 2 * Δx) ^ 2) = 0 := by
      rw [boundaryStencilRaw, Fin.sum_univ_five]
      simp only [standardStencil2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.val_zero, Fin.val_one, Fin.val_two, h3, h4, Nat.cast_zero, Nat.cast_one]
      ring
    rw [boundaryStencilOp, hraw, mul_zero, hderiv_shift (2 * Δx) (2 * Δx),
      hderiv2_shift (2 * Δx) (2 * Δx), paperSigma_standardStencil2]
    exact ⟨by ring, by ring⟩
  have hpoint_fixed : ∀ Δx > 0,
      let q := fun x : ℝ ↦ (1 / 2) * x ^ 2
      boundaryStencilOp standardStencil2 Δx (fun j ↦ q ((j : ℝ) * Δx)) - deriv q (2 * Δx) -
        paperSigma 2 standardStencil2 * Δx * iteratedDeriv 2 q (2 * Δx) = (1 / 2) * Δx := by
    intro Δx hΔx; dsimp only
    have hne : Δx ≠ 0 := ne_of_gt hΔx
    have hq_eq : (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) = fun x ↦ (1 / 2 : ℝ) * (x - 0) ^ 2 := by
      ext x; ring
    have h3 : ((3 : Fin 5).1 : ℝ) = 3 := by norm_num
    have h4 : ((4 : Fin 5).1 : ℝ) = 4 := by norm_num
    have hraw : boundaryStencilRaw standardStencil2
        (fun j ↦ (1 / 2 : ℝ) * ((j : ℝ) * Δx) ^ 2) = 2 * Δx ^ 2 := by
      rw [boundaryStencilRaw, Fin.sum_univ_five]
      simp only [standardStencil2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.val_zero, Fin.val_one, Fin.val_two, h3, h4, Nat.cast_zero, Nat.cast_one]
      ring
    rw [boundaryStencilOp, hraw, hq_eq, hderiv_shift 0 (2 * Δx), hderiv2_shift 0 (2 * Δx),
      paperSigma_standardStencil2]
    field_simp [hne]; ring
  refine ⟨isConsistentBoundaryStencil_standardStencil2, paperSigma_standardStencil2, hpoint,
    fun hO ↦ ?_, fun hO ↦ ?_⟩
  · have hev : Filter.EventuallyEq (𝓝[>] (0 : ℝ)) (fun Δx : ℝ ↦ (1 / 2 : ℝ) * Δx) _ :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun Δx hΔx ↦ ((hpoint Δx hΔx).2).symm
    exact not_const_mul_isBigO_sq (by norm_num) (hev.trans_isBigO hO)
  · have hev : Filter.EventuallyEq (𝓝[>] (0 : ℝ)) (fun Δx : ℝ ↦ (1 / 2 : ℝ) * Δx) _ :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun Δx hΔx ↦ (hpoint_fixed Δx hΔx).symm
    exact not_const_mul_isBigO_sq (by norm_num) (hev.trans_isBigO hO)

/-! ### 4. Lagrange Taylor remainders and repaired $C^2$ / $C^3$ / $C^6$ truncation theorems -/

/-- Exact Lagrange Taylor remainder on `ℝ` for arbitrary step sign. -/
theorem exists_lagrange_taylor_remainder {n : ℕ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ (n + 1 : ℕ) u) (y h : ℝ) :
    ∃ ξ ∈ Set.uIcc y (y + h),
      u (y + h) -
        (∑ k ∈ Finset.range (n + 1), ((k ! : ℝ)⁻¹ * h ^ k) * iteratedDeriv k u y) =
        iteratedDeriv (n + 1) u ξ * h ^ (n + 1) / (n + 1)! := by
  by_cases hh : h = 0
  · refine ⟨y, Set.left_mem_uIcc, ?_⟩
    subst hh; rw [Finset.sum_range_succ']; simp [iteratedDeriv_zero]
  · have hy : y ≠ y + h := fun heq ↦ hh (by linarith)
    obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hy hu.contDiffOn
    refine ⟨ξ, Set.uIoo_subset_uIcc_self hξ, ?_⟩
    have hpoly : taylorWithinEval u n (Set.uIcc y (y + h)) y (y + h) =
        ∑ k ∈ Finset.range (n + 1), ((k ! : ℝ)⁻¹ * h ^ k) * iteratedDeriv k u y := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : (k : WithTop ℕ∞) ≤ (n + 1 : ℕ) := by exact_mod_cast (Finset.mem_range.mp hk).le
      have hderiv := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hy)
        ((hu.of_le hk_le).contDiffAt) Set.left_mem_uIcc
      simp [hderiv, smul_eq_mul]
    rw [add_sub_cancel_left] at hrem
    rw [← hpoly]; exact hrem

/-- Uniform Taylor remainder bound on any compact interval `[a, b]`. -/
theorem abs_lagrange_taylor_remainder_le_of_Icc {n : ℕ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ (n + 1 : ℕ) u) {a b M : ℝ}
    (hM : ∀ ξ ∈ Set.Icc a b, |iteratedDeriv (n + 1) u ξ| ≤ M)
    {y h : ℝ} (hy : y ∈ Set.Icc a b) (hyh : y + h ∈ Set.Icc a b) :
    |u (y + h) -
        ∑ k ∈ Finset.range (n + 1), ((k ! : ℝ)⁻¹ * h ^ k) * iteratedDeriv k u y| ≤
      M / ((n + 1)! : ℝ) * |h| ^ (n + 1) := by
  obtain ⟨ξ, hξu, hrem⟩ := exists_lagrange_taylor_remainder hu y h
  have hξ : ξ ∈ Set.Icc a b :=
    Set.Icc_subset_Icc (le_min hy.1 hyh.1) (max_le hy.2 hyh.2) hξu
  have hfac_pos : (0 : ℝ) < ((n + 1)! : ℝ) := by positivity
  rw [hrem, abs_div, abs_mul, abs_pow, abs_of_pos hfac_pos, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hM ξ hξ) (pow_nonneg (abs_nonneg h) _))
    (le_of_lt hfac_pos)

private theorem abs_stencil_taylor_sub_le {ι : Type*} [Fintype ι]
    (α s : ι → ℝ) (q : ℕ) {u : ℝ → ℝ} (hu : ContDiff ℝ (q + 2 : ℕ) u)
    (h0 : (∑ i : ι, α i) = 0) (h1 : (∑ i : ι, s i * α i) = 1)
    {a b M : ℝ} (hM : ∀ ξ ∈ Set.Icc a b, |iteratedDeriv (q + 2) u ξ| ≤ M)
    {y Δx : ℝ} (hΔx : 0 < Δx) (hy : y ∈ Set.Icc a b)
    (hnodes : ∀ i : ι, y + s i * Δx ∈ Set.Icc a b) :
    |Δx⁻¹ * (∑ i : ι, α i * u (y + s i * Δx)) - deriv u y -
        ∑ l ∈ Finset.range q,
          (((l + 2)! : ℝ)⁻¹ * ∑ i : ι, (s i) ^ (l + 2) * α i) *
            Δx ^ (l + 1) * iteratedDeriv (l + 2) u y| ≤
      (M / ((q + 2)! : ℝ) * ∑ i : ι, |α i| * |s i| ^ (q + 2)) * Δx ^ (q + 1) := by
  let P : ι → ℝ := fun i ↦
    ∑ k ∈ Finset.range (q + 2), ((k ! : ℝ)⁻¹ * (s i * Δx) ^ k) * iteratedDeriv k u y
  let R : ι → ℝ := fun i ↦ u (y + s i * Δx) - P i
  have hne : Δx ≠ 0 := ne_of_gt hΔx
  have hPsum : (∑ i : ι, α i * P i) = Δx * deriv u y +
      Δx * ∑ l ∈ Finset.range q,
        (((l + 2)! : ℝ)⁻¹ * ∑ i : ι, (s i) ^ (l + 2) * α i) *
          Δx ^ (l + 1) * iteratedDeriv (l + 2) u y := by
    have hexch : (∑ i : ι, α i * P i) = ∑ k ∈ Finset.range (q + 2),
        ((k ! : ℝ)⁻¹ * ∑ i : ι, (s i) ^ k * α i) * Δx ^ k * iteratedDeriv k u y := by
      simp only [P, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow]; ring
    have htail : (∑ l ∈ Finset.range q,
        (((l + 2)! : ℝ)⁻¹ * ∑ i : ι, (s i) ^ (l + 2) * α i) *
          Δx ^ (l + 2) * iteratedDeriv (l + 2) u y) =
      Δx * ∑ l ∈ Finset.range q,
        (((l + 2)! : ℝ)⁻¹ * ∑ i : ι, (s i) ^ (l + 2) * α i) *
          Δx ^ (l + 1) * iteratedDeriv (l + 2) u y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [pow_succ' Δx (l + 1)]; ring
    rw [hexch, Finset.sum_range_succ', Finset.sum_range_succ']
    have hs0 : (∑ i : ι, (s i) ^ 0 * α i) = 0 := by simpa using h0
    have hs1 : (∑ i : ι, (s i) ^ (0 + 1) * α i) = 1 := by simpa using h1
    rw [hs0, hs1, htail, Nat.zero_add, pow_one, Nat.factorial_one, Nat.cast_one, inv_one,
      iteratedDeriv_one]
    ring
  have hdecomp : Δx⁻¹ * (∑ i : ι, α i * u (y + s i * Δx)) - deriv u y -
      (∑ l ∈ Finset.range q,
        (((l + 2)! : ℝ)⁻¹ * ∑ i : ι, (s i) ^ (l + 2) * α i) *
          Δx ^ (l + 1) * iteratedDeriv (l + 2) u y) =
      Δx⁻¹ * ∑ i : ι, α i * R i := by
    have hraw : (∑ i : ι, α i * u (y + s i * Δx)) =
        (∑ i : ι, α i * P i) + ∑ i : ι, α i * R i := by
      simp only [R, mul_sub, Finset.sum_sub_distrib]; ring
    rw [hraw, hPsum]; field_simp [hne]; ring
  rw [hdecomp, abs_mul, abs_inv, abs_of_pos hΔx]
  have hsum : |∑ i : ι, α i * R i| ≤
      (M / ((q + 2)! : ℝ) * ∑ i : ι, |α i| * |s i| ^ (q + 2)) * Δx ^ (q + 2) := by
    calc
      |∑ i : ι, α i * R i| ≤ ∑ i : ι, |α i * R i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, |α i| * (M / ((q + 2)! : ℝ) * |s i| ^ (q + 2) * Δx ^ (q + 2)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (α i))
          have hrem := abs_lagrange_taylor_remainder_le_of_Icc (n := q + 1) hu hM hy (hnodes i)
          rw [abs_mul, abs_of_pos hΔx, mul_pow] at hrem
          simpa [R, P, mul_assoc] using hrem
      _ = (M / ((q + 2)! : ℝ) * ∑ i : ι, |α i| * |s i| ^ (q + 2)) * Δx ^ (q + 2) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc
    Δx⁻¹ * |∑ i : ι, α i * R i|
        ≤ Δx⁻¹ * ((M / ((q + 2)! : ℝ) * ∑ i : ι, |α i| * |s i| ^ (q + 2)) * Δx ^ (q + 2)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt hΔx))
    _ = (M / ((q + 2)! : ℝ) * ∑ i : ι, |α i| * |s i| ^ (q + 2)) * Δx ^ (q + 1) := by
          rw [pow_succ' Δx (q + 1)]; field_simp [hne]

private theorem isBigO_stencil_affine {ι : Type*} [Fintype ι]
    (α s : ι → ℝ) (q : ℕ) {u : ℝ → ℝ} (hu : ContDiff ℝ (q + 2 : ℕ) u)
    (h0 : (∑ i : ι, α i) = 0) (h1 : (∑ i : ι, s i * α i) = 1) (x₀ c : ℝ) :
    (fun Δx ↦
      Δx⁻¹ * (∑ i : ι, α i * u (x₀ + c * Δx + s i * Δx)) - deriv u (x₀ + c * Δx) -
        ∑ l ∈ Finset.range q,
          (((l + 2)! : ℝ)⁻¹ * ∑ i : ι, (s i) ^ (l + 2) * α i) *
            Δx ^ (l + 1) * iteratedDeriv (l + 2) u (x₀ + c * Δx))
      =O[𝓝[>] (0 : ℝ)] (fun Δx ↦ Δx ^ (q + 1)) := by
  let S : ℝ := |c| + ∑ i : ι, |s i|
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu.continuous_iteratedDeriv' (q + 2)).abs.continuousOn (s := Set.Icc (x₀ - S) (x₀ + S))
  let M : ℝ := max C 0
  have hM : ∀ ξ ∈ Set.Icc (x₀ - S) (x₀ + S), |iteratedDeriv (q + 2) u ξ| ≤ M := fun ξ hξ ↦ by
    have h1 := hC ξ hξ; rw [Real.norm_eq_abs, abs_abs] at h1; exact h1.trans (le_max_left C 0)
  refine Asymptotics.IsBigO.of_bound
    (M / ((q + 2)! : ℝ) * ∑ i : ι, |α i| * |s i| ^ (q + 2)) ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with Δx ⟨hΔx0, hΔx1⟩
  have hSsum : 0 ≤ ∑ i : ι, |s i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (s i)
  have hc_abs : -|c| ≤ c ∧ c ≤ |c| := abs_le.mp le_rfl
  have hy : x₀ + c * Δx ∈ Set.Icc (x₀ - S) (x₀ + S) :=
    ⟨by dsimp [S]; nlinarith [abs_nonneg c], by dsimp [S]; nlinarith [abs_nonneg c]⟩
  have hnodes : ∀ i : ι, x₀ + c * Δx + s i * Δx ∈ Set.Icc (x₀ - S) (x₀ + S) := by
    intro i
    have hsi : |s i| ≤ ∑ j : ι, |s j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (s j)) (Finset.mem_univ i)
    have hs_abs : -|s i| ≤ s i ∧ s i ≤ |s i| := abs_le.mp le_rfl
    exact ⟨by dsimp [S]; nlinarith [abs_nonneg c, abs_nonneg (s i)],
      by dsimp [S]; nlinarith [abs_nonneg c, abs_nonneg (s i)]⟩
  have hb := abs_stencil_taylor_sub_le α s q hu h0 h1 hM hΔx0 hy hnodes
  simpa [Real.norm_eq_abs, abs_of_pos hΔx0] using hb

/-- Fixed-basepoint $C^3$ Taylor truncation theorem for consistent 5-point closures. -/
theorem boundaryStencilOp_taylor_at_isBigO
    {m : ℕ} {w : Fin 5 → ℝ} (hw : IsConsistentBoundaryStencil m w)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) (x₀ : ℝ) :
    (fun Δx ↦
      boundaryStencilOp w Δx (fun j ↦ u (x₀ + ((j : ℝ) - (m : ℝ)) * Δx))
        - deriv u x₀
        - secondMomentCoeff m w * Δx * iteratedDeriv 2 u x₀)
      =O[𝓝[>] (0 : ℝ)] (fun Δx ↦ Δx ^ 2) := by
  have hb := isBigO_stencil_affine w (fun j : Fin 5 ↦ (j.1 : ℝ) - (m : ℝ)) 1 (u := u) hu
    hw.1 hw.2 x₀ 0
  have h2 : ((2 ! : ℝ))⁻¹ = (1 / 2 : ℝ) := by norm_num
  simpa only [boundaryStencilOp, boundaryStencilRaw, zero_mul, add_zero, Finset.sum_range_one,
    zero_add, pow_one, h2, ← secondMomentCoeff_def] using hb

/-- Grid-node $C^3$ Taylor truncation theorem for consistent 5-point closures around `m * Δx`. -/
theorem boundaryStencilOp_taylor_grid_isBigO
    {m : ℕ} {w : Fin 5 → ℝ} (hw : IsConsistentBoundaryStencil m w)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) :
    (fun Δx ↦
      boundaryStencilOp w Δx (fun j ↦ u ((j : ℝ) * Δx))
        - deriv u ((m : ℝ) * Δx)
        - secondMomentCoeff m w * Δx * iteratedDeriv 2 u ((m : ℝ) * Δx))
      =O[𝓝[>] (0 : ℝ)] (fun Δx ↦ Δx ^ 2) := by
  have hb := isBigO_stencil_affine w (fun j : Fin 5 ↦ (j.1 : ℝ) - (m : ℝ)) 1 (u := u) hu
    hw.1 hw.2 0 (m : ℝ)
  have h2 : ((2 ! : ℝ))⁻¹ = (1 / 2 : ℝ) := by norm_num
  refine (Filter.EventuallyEq.of_eq (funext fun Δx ↦ ?_)).trans_isBigO hb
  simp only [boundaryStencilOp, boundaryStencilRaw, zero_add, Finset.sum_range_one, pow_one,
    h2, ← secondMomentCoeff_def]
  congr 2; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by congr 2; ring

/-- Interior 5th-order $C^6$ Taylor truncation theorem at fixed basepoint `x₀`. -/
theorem upwind5StencilOp_taylor_at_isBigO
    {m : ℕ} (hm : 3 ≤ m) {u : ℝ → ℝ} (hu : ContDiff ℝ 6 u) (x₀ : ℝ) :
    (fun Δx ↦
      upwind5StencilOp m Δx (fun j ↦ u (x₀ + ((j : ℝ) - (m : ℝ)) * Δx)) - deriv u x₀)
      =O[𝓝[>] (0 : ℝ)] (fun Δx ↦ Δx ^ 5) := by
  let s : Fin 6 → ℝ := fun i ↦ (i.1 : ℝ) - 3
  have hb := isBigO_stencil_affine upwind5Weights s 4 (u := u) hu
    sum_upwind5Weights sum_firstMoment_upwind5Weights x₀ 0
  refine (Filter.EventuallyEq.of_eq (funext fun Δx ↦ ?_)).trans_isBigO hb
  have hvanish : (∑ l ∈ Finset.range 4,
      (((l + 2)! : ℝ)⁻¹ * ∑ i : Fin 6, (s i) ^ (l + 2) * upwind5Weights i) *
        Δx ^ (l + 1) * iteratedDeriv (l + 2) u (x₀ + 0 * Δx)) = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hl4 : l < 4 := Finset.mem_range.mp hl
    rw [sum_higherMoment_upwind5Weights (l + 2) (by simp; omega)]; ring
  rw [hvanish, sub_zero]
  simp only [upwind5StencilOp, upwind5Raw, zero_mul, add_zero, s]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  have hnat : ((m - 3 + i.1 : ℕ) : ℝ) = (m : ℝ) - 3 + (i.1 : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hm]; norm_num
  rw [hnat]; ring

/-- Interior 5th-order $C^6$ Taylor truncation theorem at moving grid node `m * Δx`. -/
theorem upwind5StencilOp_taylor_grid_isBigO
    {m : ℕ} (hm : 3 ≤ m) {u : ℝ → ℝ} (hu : ContDiff ℝ 6 u) :
    (fun Δx ↦
      upwind5StencilOp m Δx (fun j ↦ u ((j : ℝ) * Δx)) - deriv u ((m : ℝ) * Δx))
      =O[𝓝[>] (0 : ℝ)] (fun Δx ↦ Δx ^ 5) := by
  let s : Fin 6 → ℝ := fun i ↦ (i.1 : ℝ) - 3
  have hb := isBigO_stencil_affine upwind5Weights s 4 (u := u) hu
    sum_upwind5Weights sum_firstMoment_upwind5Weights 0 (m : ℝ)
  refine (Filter.EventuallyEq.of_eq (funext fun Δx ↦ ?_)).trans_isBigO hb
  have hvanish : (∑ l ∈ Finset.range 4,
      (((l + 2)! : ℝ)⁻¹ * ∑ i : Fin 6, (s i) ^ (l + 2) * upwind5Weights i) *
        Δx ^ (l + 1) * iteratedDeriv (l + 2) u (0 + (m : ℝ) * Δx)) = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hl4 : l < 4 := Finset.mem_range.mp hl
    rw [sum_higherMoment_upwind5Weights (l + 2) (by simp; omega)]; ring
  rw [hvanish, sub_zero]
  simp only [upwind5StencilOp, upwind5Raw, zero_add, s]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  have hnat : ((m - 3 + i.1 : ℕ) : ℝ) = (m : ℝ) - 3 + (i.1 : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hm]; norm_num
  rw [hnat]; ring

/-- Unified $C^3$ grid-node Taylor expansion for `semiDiscreteDeriv` across all nodes `1 ≤ m`. -/
theorem semiDiscreteDeriv_taylor_grid_isBigO
    {w₁ w₂ : Fin 5 → ℝ} (hw : IsConsistentClosurePair w₁ w₂)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) {m : ℕ} (hm : 1 ≤ m) :
    (fun Δx ↦
      semiDiscreteDeriv w₁ w₂ Δx (fun j ↦ u ((j : ℝ) * Δx)) m
        - deriv u ((m : ℝ) * Δx)
        - secondMomentVec w₁ w₂ m * Δx * iteratedDeriv 2 u ((m : ℝ) * Δx))
      =O[𝓝[>] (0 : ℝ)] (fun Δx ↦ Δx ^ 2) := by
  match m with
  | 0 => omega
  | 1 => simpa using boundaryStencilOp_taylor_grid_isBigO hw.1 hu
  | 2 => simpa using boundaryStencilOp_taylor_grid_isBigO hw.2 hu
  | k + 3 =>
    have hmk : 3 ≤ k + 3 := by omega
    have hb := isBigO_stencil_affine upwind5Weights (fun i : Fin 6 ↦ (i.1 : ℝ) - 3) 1 (u := u) hu
      sum_upwind5Weights sum_firstMoment_upwind5Weights 0 ((k + 3 : ℕ) : ℝ)
    have hm2 := sum_higherMoment_upwind5Weights 2 (by simp)
    refine (Filter.EventuallyEq.of_eq (funext fun Δx ↦ ?_)).trans_isBigO hb
    simp only [semiDiscreteDeriv_add_three, secondMomentVec_add_three, upwind5StencilOp,
      upwind5Raw, Finset.sum_range_one, zero_add, hm2, mul_zero, zero_mul, sub_zero]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    have hnat : ((k + 3 - 3 + i.1 : ℕ) : ℝ) = ((k + 3 : ℕ) : ℝ) - 3 + (i.1 : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hmk]; norm_num
    rw [hnat]; ring

/-- First-order $C^2$ grid-node Taylor expansion for `semiDiscreteDeriv` across all `1 ≤ m`. -/
theorem semiDiscreteDeriv_firstOrder_grid_isBigO
    {w₁ w₂ : Fin 5 → ℝ} (hw : IsConsistentClosurePair w₁ w₂)
    {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) {m : ℕ} (hm : 1 ≤ m) :
    (fun Δx ↦
      semiDiscreteDeriv w₁ w₂ Δx (fun j ↦ v ((j : ℝ) * Δx)) m - deriv v ((m : ℝ) * Δx))
      =O[𝓝[>] (0 : ℝ)] (fun Δx ↦ Δx) := by
  have hg : (fun Δx : ℝ ↦ Δx) = fun Δx : ℝ ↦ Δx ^ (0 + 1) := by ext Δx; simp
  rw [hg]
  match m with
  | 0 => omega
  | 1 =>
    have hb := isBigO_stencil_affine w₁ (fun j : Fin 5 ↦ (j.1 : ℝ) - (1 : ℕ)) 0 (u := v) hv
      hw.1.1 hw.1.2 0 (1 : ℕ)
    refine (Filter.EventuallyEq.of_eq (funext fun Δx ↦ ?_)).trans_isBigO hb
    simp only [semiDiscreteDeriv_one, boundaryStencilOp, boundaryStencilRaw, Finset.range_zero,
      Finset.sum_empty, sub_zero, zero_add]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by congr 2; ring
  | 2 =>
    have hb := isBigO_stencil_affine w₂ (fun j : Fin 5 ↦ (j.1 : ℝ) - (2 : ℕ)) 0 (u := v) hv
      hw.2.1 hw.2.2 0 (2 : ℕ)
    refine (Filter.EventuallyEq.of_eq (funext fun Δx ↦ ?_)).trans_isBigO hb
    simp only [semiDiscreteDeriv_two, boundaryStencilOp, boundaryStencilRaw, Finset.range_zero,
      Finset.sum_empty, sub_zero, zero_add]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by congr 2; ring
  | k + 3 =>
    have hmk : 3 ≤ k + 3 := by omega
    have hb := isBigO_stencil_affine upwind5Weights (fun i : Fin 6 ↦ (i.1 : ℝ) - 3) 0 (u := v) hv
      sum_upwind5Weights sum_firstMoment_upwind5Weights 0 ((k + 3 : ℕ) : ℝ)
    refine (Filter.EventuallyEq.of_eq (funext fun Δx ↦ ?_)).trans_isBigO hb
    simp only [semiDiscreteDeriv_add_three, upwind5StencilOp, upwind5Raw, Finset.range_zero,
      Finset.sum_empty, sub_zero, zero_add]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    have hnat : ((k + 3 - 3 + i.1 : ℕ) : ℝ) = ((k + 3 : ℕ) : ℝ) - 3 + (i.1 : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hmk]; norm_num
    rw [hnat]; ring

end Papers.arxiv_2604_09183
