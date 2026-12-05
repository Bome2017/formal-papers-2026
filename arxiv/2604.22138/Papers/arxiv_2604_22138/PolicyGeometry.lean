module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhojan A. Rodriguez-Gil, César A. Uribe,
   "Training Dynamics and Induced Preconditioning of ReLU Policy Gradient for Scalar LQR",
   arXiv:2604.22138 (v2), https://arxiv.org/abs/2604.22138. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2604_22138.ValueLandscape
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Strong

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# State-Action Value, Discounted Occupancy Moments, and Policy Gradient Structure

This module formalizes the controller-level structural identities from Section 3
(`\label{section_policy_level}`) of Jhojan A. Rodriguez-Gil and César A. Uribe,
*Training Dynamics and Induced Preconditioning of ReLU Policy Gradient for Scalar LQR*
(`arXiv:2604.22138v2`, `main.tex`, up to `\end{document}`),
supporting the smoothness and PL/quadratic-growth proofs of Lemma 2 (`lemma_J_geometry`):

- State-action value function `stateActionValue` ($Q_\mu(x, u)$), its piecewise-quadratic expansion
  `stateActionValue_eq_piecewiseQuad`, `C¹` regularity `contDiff_stateActionValue`, global
  `2r`-strong convexity in `u` `strongConvexOn_stateActionValue`, and the 1D half-line ratio
  `halfLineActionRatio` ($\phi_i(z) = Q(x, zx) / x^2$) with its derivative, strong convexity
  modulus `2 * (r + γ * b ^ 2 * P_star)`, and PL bound `halfLineActionRatio_sub_le`.
- Unnormalized half-line discounted state-occupancy moments `posOccupancyMoment` ($d_1(\mathbf{K})$)
  and `negOccupancyMoment` ($d_2(\mathbf{K})$), their vector `occupancyMomentVec`, the exact linear
  system identity `occupancyMomentVec_eq`
  ($\mathbf{d}(\mathbf{K}) = ((\mathbf{I} - \gamma \mathbf{A}(\mathbf{K}))^{-1})^\top
  [\sigma_1^2, \sigma_2^2]^\top$), uniform lower bounds `posOccupancyMoment_ge`,
  `negOccupancyMoment_ge`, and safe-set upper bounds `posOccupancyMoment_le`,
  `negOccupancyMoment_le`.
- Explicit asymmetric policy gradient `policyGrad` ($\nabla_{\mathbf{K}} \mathcal{J}(\mathbf{K})$)
  built from `stageCostVecDeriv`, `transitionMatrixDeriv`, and `valueCoeffVecDeriv`, the
  occupancy-gradient factorization `policyGrad_apply_zero_eq_occupancy`,
  `policyGrad_apply_one_eq_occupancy` (Eq. `eq_occupancy_gradient`), the inward rate `inwardRate`
  ($R_i(\mathbf{K})$) and inward target `inwardTarget` ($\widehat{K}_i(\mathbf{K})$), and the
  inward stability bound `abs_add_mul_inwardTarget_le`
  ($|a + b \widehat{K}_i(\mathbf{K})| \le |a + b K^\star|$).

## Main declarations

- `Papers.«arxiv-2604.22138».hasDerivAt_posPartSq`,
  `Papers.«arxiv-2604.22138».convexOn_posPartSq_affine`,
  `Papers.«arxiv-2604.22138».strongConvexOn_quadratic_lower_bound_deriv`,
  `Papers.«arxiv-2604.22138».strongConvexOn_quadratic_lower_bound`,
  `Papers.«arxiv-2604.22138».strongConvexOn_sub_le_sq_deriv`.
- `Papers.«arxiv-2604.22138».stateActionValue`,
  `Papers.«arxiv-2604.22138».stateActionValue_eq_piecewiseQuad`,
  `Papers.«arxiv-2604.22138».contDiff_stateActionValue`,
  `Papers.«arxiv-2604.22138».strongConvexOn_stateActionValue`,
  `Papers.«arxiv-2604.22138».hasDerivAt_stateActionValue_action`.
- `Papers.«arxiv-2604.22138».halfLineActionRatio`,
  `Papers.«arxiv-2604.22138».stateActionValue_div_sq_eq_halfLineActionRatio_of_pos`,
  `Papers.«arxiv-2604.22138».stateActionValue_div_sq_eq_halfLineActionRatio_of_neg`,
  `Papers.«arxiv-2604.22138».hasDerivAt_halfLineActionRatio`,
  `Papers.«arxiv-2604.22138».strongConvexOn_halfLineActionRatio`,
  `Papers.«arxiv-2604.22138».halfLineActionRatio_sub_le`.
- `Papers.«arxiv-2604.22138».posOccupancyMoment`,
  `Papers.«arxiv-2604.22138».negOccupancyMoment`,
  `Papers.«arxiv-2604.22138».occupancyMomentVec`,
  `Papers.«arxiv-2604.22138».occupancy_terms_properties`,
  `Papers.«arxiv-2604.22138».occupancyMomentVec_eq`,
  `Papers.«arxiv-2604.22138».posOccupancyMoment_ge`,
  `Papers.«arxiv-2604.22138».negOccupancyMoment_ge`,
  `Papers.«arxiv-2604.22138».posOccupancyMoment_le`,
  `Papers.«arxiv-2604.22138».negOccupancyMoment_le`.
- `Papers.«arxiv-2604.22138».stageCostVecDeriv`,
  `Papers.«arxiv-2604.22138».transitionMatrixDeriv`,
  `Papers.«arxiv-2604.22138».valueCoeffVecDeriv`,
  `Papers.«arxiv-2604.22138».policyGrad`,
  `Papers.«arxiv-2604.22138».nextValueCoeff`,
  `Papers.«arxiv-2604.22138».inwardRate`,
  `Papers.«arxiv-2604.22138».inwardTarget`,
  `Papers.«arxiv-2604.22138».policyGrad_apply_zero_eq_occupancy`,
  `Papers.«arxiv-2604.22138».policyGrad_apply_one_eq_occupancy`,
  `Papers.«arxiv-2604.22138».abs_add_mul_inwardTarget_le`.

## Source correspondence

- `main.tex` (Section 3 `\label{section_policy_level}`):
  - Discounted occupancy moments and bounds (lines 322–334): `posOccupancyMoment`,
    `negOccupancyMoment`, `occupancyMomentVec`, `occupancyMomentVec_eq`,
    `posOccupancyMoment_ge`, `negOccupancyMoment_ge`, `posOccupancyMoment_le`,
    `negOccupancyMoment_le`.
  - Occupancy-gradient factorization and inward targets Eq. `\label{eq_occupancy_gradient}`
    (lines 334–345): `stageCostVecDeriv`, `transitionMatrixDeriv`, `valueCoeffVecDeriv`,
    `policyGrad`, `nextValueCoeff`, `inwardRate`, `inwardTarget`,
    `policyGrad_apply_zero_eq_occupancy`, `policyGrad_apply_one_eq_occupancy`,
    `policyGrad_apply_zero_eq_inwardTarget`, `policyGrad_apply_one_eq_inwardTarget`,
    `abs_add_mul_inwardTarget_le`.
  - State-action value and half-line ratio `\phi_i(z) = Q(x, zx) / x^2` (Lemma 2(iii) proof,
    lines 430–438): `stateActionValue`, `halfLineActionRatio`, `hasDerivAt_halfLineActionRatio`,
    `strongConvexOn_halfLineActionRatio`, `halfLineActionRatio_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real Topology
open scoped Matrix BigOperators InnerProductSpace

namespace Papers.arxiv_2604_22138

/-! ### Smoothness and convexity of squared half-line activations -/

/-- Derivative of the squared positive part `t ↦ (max 0 t) ^ 2`: its derivative at `z` is
`2 * max 0 z`. -/
theorem hasDerivAt_posPartSq (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max 0 t) ^ 2) (2 * max 0 z) z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hmax : max 0 z = 0 := max_eq_left hz.le
    rw [hmax, mul_zero]
    have hev : (fun t : ℝ ↦ (max 0 t) ^ 2) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds hz] with t ht
      rw [max_eq_left ht.le, zero_pow two_ne_zero]
    exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hbound : ∀ t : ℝ, ‖slope (fun s : ℝ ↦ (max 0 s) ^ 2) 0 t‖ ≤ ‖t‖ := by
      intro t
      rw [slope_def_field, max_self, zero_pow two_ne_zero, sub_zero, sub_zero, Real.norm_eq_abs,
        abs_div, abs_sq]
      rcases le_total 0 t with ht | ht
      · rw [max_eq_right ht, abs_of_nonneg ht]
        by_cases ht0 : t = 0
        · simp [ht0]
        · rw [sq, mul_div_cancel_right₀ _ ht0, Real.norm_eq_abs, abs_of_nonneg ht]
      · rw [max_eq_left ht]
        simp
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
      (tendsto_norm_zero.mono_left nhdsWithin_le_nhds)
  · have hmax : max 0 z = z := max_eq_right hz.le
    rw [hmax]
    have hev : (fun t : ℝ ↦ (max 0 t) ^ 2) =ᶠ[𝓝 z] fun t : ℝ ↦ t ^ 2 := by
      filter_upwards [eventually_gt_nhds hz] with t ht
      rw [max_eq_right ht.le]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z)
    exact hd.congr_of_eventuallyEq hev

/-- `C¹` regularity of `t ↦ (max 0 t) ^ 2` on `ℝ`. -/
theorem contDiff_posPartSq : ContDiff ℝ 1 (fun t : ℝ ↦ (max 0 t) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_posPartSq z).differentiableAt, ?_⟩
  have hderiv : deriv (fun t : ℝ ↦ (max 0 t) ^ 2) = fun z : ℝ ↦ 2 * max 0 z :=
    funext fun z ↦ (hasDerivAt_posPartSq z).deriv
  rw [hderiv]
  fun_prop

/-- Global convexity of `u ↦ (max 0 (c * u + d)) ^ 2` on `ℝ`. -/
theorem convexOn_posPartSq_affine (c d : ℝ) :
    ConvexOn ℝ Set.univ (fun u : ℝ ↦ (max 0 (c * u + d)) ^ 2) := by
  have hlin : ConvexOn ℝ Set.univ (fun u : ℝ ↦ c * u + d) :=
    (LinearMap.mulLeft ℝ c).convexOn convex_univ |>.add (convexOn_const d convex_univ)
  have hmax : ConvexOn ℝ Set.univ (fun u : ℝ ↦ max 0 (c * u + d)) :=
    (convexOn_const (0 : ℝ) convex_univ).sup hlin
  have hsq : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) := Even.convexOn_pow (by decide : Even 2)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : max 0 (c * (a • x + b • y) + d) ≤
      a * max 0 (c * x + d) + b * max 0 (c * y + d) :=
    hmax.2 (mem_univ x) (mem_univ y) ha hb hab
  have h2 : (a * max 0 (c * x + d) + b * max 0 (c * y + d)) ^ 2 ≤
      a * (max 0 (c * x + d)) ^ 2 + b * (max 0 (c * y + d)) ^ 2 :=
    hsq.2 (mem_univ _) (mem_univ _) ha hb hab
  have hsq_le : (max 0 (c * (a • x + b • y) + d)) ^ 2 ≤
      (a * max 0 (c * x + d) + b * max 0 (c * y + d)) ^ 2 := by
    nlinarith [le_max_left (0 : ℝ) (c * (a • x + b • y) + d),
      add_nonneg (mul_nonneg ha (le_max_left 0 (c * x + d)))
        (mul_nonneg hb (le_max_left 0 (c * y + d)))]
  exact hsq_le.trans h2

/-- Decomposition `(max 0 z) ^ 2 + (max 0 (-z)) ^ 2 = z ^ 2`. -/
theorem posPartSq_add_negPartSq_eq (z : ℝ) :
    (max 0 z) ^ 2 + (max 0 (-z)) ^ 2 = z ^ 2 := by
  rcases le_total 0 z with hz | hz
  · rw [max_eq_right hz, max_eq_left (neg_nonpos.mpr hz), zero_pow two_ne_zero, add_zero]
  · rw [max_eq_left hz, max_eq_right (neg_nonneg.mpr hz), zero_pow two_ne_zero, zero_add, neg_sq]

/-- First-order quadratic lower bound at a stationary point (`HasDerivAt g 0 u₀`) of a globally
`m`-strongly convex function `g : ℝ → ℝ`. -/
theorem strongConvexOn_quadratic_lower_bound {g : ℝ → ℝ} {m u₀ : ℝ}
    (hconv : StrongConvexOn Set.univ m g) (hderiv : HasDerivAt g 0 u₀) (u : ℝ) :
    g u₀ + m / 2 * (u - u₀) ^ 2 ≤ g u := by
  by_cases hu : u = u₀
  · subst hu; simp
  · have hslope : Tendsto (fun t : ℝ ↦ (g (u₀ + t * (u - u₀)) - g u₀) / t)
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ g (u₀ + t * (u - u₀))) (0 * (u - u₀)) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ u₀ + t * (u - u₀)) (u - u₀) 0 := by
          convert (hasDerivAt_const (0 : ℝ) u₀).add
            ((hasDerivAt_id (0 : ℝ)).mul_const (u - u₀)) using 1
          · ext t; simp
          · ring
        have hderiv' : HasDerivAt g 0 (u₀ + 0 * (u - u₀)) := by simpa using hderiv
        have hcomp := hderiv'.comp (0 : ℝ) hlin
        simpa [Function.comp_def] using hcomp
      rw [zero_mul, hasDerivAt_iff_tendsto_slope] at h1
      have hsub : Tendsto (slope (fun t : ℝ ↦ g (u₀ + t * (u - u₀))) 0) (𝓝[>] 0) (𝓝 0) :=
        h1.mono_left (nhdsWithin_mono 0 fun t ht ↦ ne_of_gt ht)
      refine hsub.congr fun t ↦ ?_
      simp [slope_def_field]
    have hineq : ∀ᶠ t : ℝ in 𝓝[>] 0,
        (g (u₀ + t * (u - u₀)) - g u₀) / t + m / 2 * (1 - t) * (u - u₀) ^ 2 ≤ g u - g u₀ := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      have hsc := hconv.2 (mem_univ u₀) (mem_univ u) (sub_nonneg.mpr ht.2.le) ht.1.le
        (sub_add_cancel 1 t)
      have hpt : (1 - t) • u₀ + t • u = u₀ + t * (u - u₀) := by simp [smul_eq_mul]; ring
      dsimp only at hsc
      rw [hpt, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, abs_sub_comm, sq_abs] at hsc
      have hmul : g (u₀ + t * (u - u₀)) - g u₀ ≤
          t * (g u - g u₀ - m / 2 * (1 - t) * (u - u₀) ^ 2) := by linarith
      have hdiv := (div_le_iff₀ ht.1).mpr (by linarith : g (u₀ + t * (u - u₀)) - g u₀ ≤
        (g u - g u₀ - m / 2 * (1 - t) * (u - u₀) ^ 2) * t)
      linarith
    have hid_tendsto : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hlim : Tendsto (fun t : ℝ ↦
        (g (u₀ + t * (u - u₀)) - g u₀) / t + m / 2 * (1 - t) * (u - u₀) ^ 2)
        (𝓝[>] 0) (𝓝 (0 + m / 2 * (1 - 0) * (u - u₀) ^ 2)) :=
      hslope.add (((tendsto_const_nhds.sub hid_tendsto).const_mul (m / 2)).mul_const ((u - u₀) ^ 2))
    have hle := le_of_tendsto hlim hineq
    linarith

/-- General first-order quadratic lower bound at an arbitrary point `u₀` with derivative `c` of a
globally `m`-strongly convex function `g : ℝ → ℝ`:
`g u₀ + c * (u - u₀) + m / 2 * (u - u₀) ^ 2 ≤ g u`. -/
theorem strongConvexOn_quadratic_lower_bound_deriv {g : ℝ → ℝ} {m c u₀ : ℝ}
    (hconv : StrongConvexOn Set.univ m g) (hderiv : HasDerivAt g c u₀) (u : ℝ) :
    g u₀ + c * (u - u₀) + m / 2 * (u - u₀) ^ 2 ≤ g u := by
  let h : ℝ → ℝ := fun t ↦ g t - c * t
  have hconv_h : StrongConvexOn Set.univ m h := by
    rw [strongConvexOn_iff_convex] at hconv ⊢
    have hlin : ConvexOn ℝ Set.univ (fun t : ℝ ↦ (-c) * t) :=
      (LinearMap.mulLeft ℝ (-c)).convexOn convex_univ
    have heq : (fun t : ℝ ↦ h t - m / 2 * ‖t‖ ^ 2) =
        fun t : ℝ ↦ (g t - m / 2 * ‖t‖ ^ 2) + (-c) * t := by
      ext t; dsimp [h]; ring
    rw [heq]
    exact hconv.add hlin
  have hderiv_h : HasDerivAt h 0 u₀ := by
    have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c u₀ := by
      simpa using (hasDerivAt_id u₀).const_mul c
    convert hderiv.sub hlin using 1
    ring
  have hlb := strongConvexOn_quadratic_lower_bound hconv_h hderiv_h u
  dsimp [h] at hlb
  linarith

/-- 1D Polyak–Łojasiewicz suboptimality bound for a globally `m`-strongly convex function `g` with
`0 < m`: if `HasDerivAt g c u₀`, then `g u₀ - g u ≤ c ^ 2 / (2 * m)` for every `u : ℝ`. -/
theorem strongConvexOn_sub_le_sq_deriv {g : ℝ → ℝ} {m c u₀ : ℝ}
    (hm : 0 < m) (hconv : StrongConvexOn Set.univ m g) (hderiv : HasDerivAt g c u₀) (u : ℝ) :
    g u₀ - g u ≤ c ^ 2 / (2 * m) := by
  have hlb := strongConvexOn_quadratic_lower_bound_deriv hconv hderiv u
  have hsq : 0 ≤ m / 2 * (u - u₀ + c / m) ^ 2 := by positivity
  have hid : c * (u - u₀) + m / 2 * (u - u₀) ^ 2 =
      m / 2 * (u - u₀ + c / m) ^ 2 - c ^ 2 / (2 * m) := by
    field_simp [hm.ne']
    ring
  linarith

/-! ### State-action value function and 1D half-line action ratio -/

/-- State-action value function `Q_μ(x, u) = q * x^2 + r * u^2 + γ * J_μ(a * x + b * u)`. -/
def stateActionValue (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (x u : ℝ) : ℝ :=
  q * x ^ 2 + r * u ^ 2 + γ * stateValue a b q r γ (twoGainPolicy μ) (a * x + b * u)

/-- Defining formula for `stateActionValue`. -/
theorem stateActionValue_def (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (x u : ℝ) :
    stateActionValue a b q r γ μ x u =
      q * x ^ 2 + r * u ^ 2 + γ * stateValue a b q r γ (twoGainPolicy μ) (a * x + b * u) := rfl

/-- Piecewise-quadratic expansion of the state-action value function:
`Q_μ(x, u) = q * x^2 + r * u^2 + γ * P₁ * (a * x + b * u)_+^2 + γ * P₂ * (-(a * x + b * u))_+^2`.
-/
theorem stateActionValue_eq_piecewiseQuad {a b q r γ : ℝ} {μ : EuclideanSpace ℝ (Fin 2)}
    (hγ0 : 0 ≤ γ) (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) (x u : ℝ) :
    stateActionValue a b q r γ μ x u =
      q * x ^ 2 + r * u ^ 2 +
        γ * valueCoeff1 a b q r γ μ * (max 0 (a * x + b * u)) ^ 2 +
        γ * valueCoeff2 a b q r γ μ * (max 0 (-(a * x + b * u))) ^ 2 := by
  rw [stateActionValue_def, stateValue_twoGainPolicy hγ0 ha0 ha1 (a * x + b * u)]
  set z := a * x + b * u
  rcases le_total 0 z with hz | hz
  · rw [ite_eq_left_iff.2 fun h ↦ absurd hz h, max_eq_right hz,
      max_eq_left (neg_nonpos.mpr hz)]
    ring
  · rcases eq_or_lt_of_le hz with h0 | hlt
    · simp [h0]
    · rw [ite_eq_right_iff.2 fun h ↦ absurd hlt (not_lt.mpr h), max_eq_left hlt.le,
        max_eq_right (neg_nonneg.mpr hlt.le)]
      ring

/-- `C¹` regularity of `(x, u) ↦ Q_μ(x, u)` on `ℝ × ℝ`. -/
theorem contDiff_stateActionValue {a b q r γ : ℝ} {μ : EuclideanSpace ℝ (Fin 2)}
    (hγ0 : 0 ≤ γ) (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ stateActionValue a b q r γ μ p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ stateActionValue a b q r γ μ p.1 p.2) =
      fun p : ℝ × ℝ ↦ q * p.1 ^ 2 + r * p.2 ^ 2 +
        γ * valueCoeff1 a b q r γ μ * (max 0 (a * p.1 + b * p.2)) ^ 2 +
        γ * valueCoeff2 a b q r γ μ * (max 0 (-(a * p.1 + b * p.2))) ^ 2 :=
    funext fun p ↦ stateActionValue_eq_piecewiseQuad hγ0 ha0 ha1 p.1 p.2
  rw [heq]
  have hlin1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) :=
    (contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)
  have hlin2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ -(a * p.1 + b * p.2)) := hlin1.neg
  have hc1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (max 0 (a * p.1 + b * p.2)) ^ 2) :=
    ContDiff.comp contDiff_posPartSq hlin1
  have hc2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (max 0 (-(a * p.1 + b * p.2))) ^ 2) :=
    ContDiff.comp contDiff_posPartSq hlin2
  have hq1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ q * p.1 ^ 2 + r * p.2 ^ 2) :=
    (contDiff_const.mul (contDiff_fst.pow 2)).add (contDiff_const.mul (contDiff_snd.pow 2))
  exact (hq1.add (contDiff_const.mul hc1)).add (contDiff_const.mul hc2)

private lemma valueCoeff_nonneg {a b q r γ : ℝ} {μ : EuclideanSpace ℝ (Fin 2)}
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hγ0 : 0 ≤ γ)
    (ha0 : γ * (a + b * μ 0) ^ 2 < 1) (ha1 : γ * (a + b * μ 1) ^ 2 < 1) :
    0 ≤ valueCoeff1 a b q r γ μ ∧ 0 ≤ valueCoeff2 a b q r γ μ := by
  set a₁ := a + b * μ 0
  set a₂ := a + b * μ 1
  have hd0 : 0 < 1 - γ * a₁ ^ 2 := by linarith
  have hd1 : 0 < 1 - γ * a₂ ^ 2 := by linarith
  have hd2 : 0 < 1 - γ ^ 2 * a₁ ^ 2 * a₂ ^ 2 := by
    have hnn1 : 0 ≤ γ * a₂ ^ 2 := mul_nonneg hγ0 (sq_nonneg _)
    have hprod : γ ^ 2 * a₁ ^ 2 * a₂ ^ 2 < 1 := by
      calc
        γ ^ 2 * a₁ ^ 2 * a₂ ^ 2 = (γ * a₁ ^ 2) * (γ * a₂ ^ 2) := by ring
        _ ≤ 1 * (γ * a₂ ^ 2) := mul_le_mul_of_nonneg_right ha0.le hnn1
        _ < 1 := by linarith
    linarith
  have hf1 : 0 ≤ q + r * μ 0 ^ 2 := by positivity
  have hf2 : 0 ≤ q + r * μ 1 ^ 2 := by positivity
  constructor
  · rw [valueCoeff1_def]
    split_ifs <;> positivity
  · rw [valueCoeff2_def]
    split_ifs <;> positivity

/-- Global `2r`-strong convexity of `u ↦ Q_μ(x, u)` on `ℝ`. -/
theorem strongConvexOn_stateActionValue {a b q r γ : ℝ} {μ : EuclideanSpace ℝ (Fin 2)}
    (hq : 0 ≤ q) (hr : 0 < r) (hγ0 : 0 ≤ γ)
    (ha0 : γ * (a + b * μ 0) ^ 2 < 1) (ha1 : γ * (a + b * μ 1) ^ 2 < 1) (x : ℝ) :
    StrongConvexOn Set.univ (2 * r) (stateActionValue a b q r γ μ x) := by
  rw [strongConvexOn_iff_convex]
  have hP := valueCoeff_nonneg hq hr.le hγ0 ha0 ha1
  have heq : (fun u : ℝ ↦ stateActionValue a b q r γ μ x u - (2 * r) / 2 * ‖u‖ ^ 2) =
      fun u : ℝ ↦ q * x ^ 2 +
        (γ * valueCoeff1 a b q r γ μ) * (max 0 (b * u + a * x)) ^ 2 +
        (γ * valueCoeff2 a b q r γ μ) * (max 0 ((-b) * u + (-a * x))) ^ 2 := by
    ext u
    rw [stateActionValue_eq_piecewiseQuad hγ0 ha0 ha1 x u, Real.norm_eq_abs, sq_abs]
    have h1 : a * x + b * u = b * u + a * x := by ring
    have h2 : -(a * x + b * u) = (-b) * u + (-a * x) := by ring
    rw [h2, h1]
    ring
  rw [heq]
  exact ((convexOn_const (q * x ^ 2) convex_univ).add
    ((convexOn_posPartSq_affine b (a * x)).smul (mul_nonneg hγ0 hP.1))).add
    ((convexOn_posPartSq_affine (-b) (-a * x)).smul (mul_nonneg hγ0 hP.2))

/-- Action derivative of `u ↦ Q_μ(x, u)` at `u`. -/
theorem hasDerivAt_stateActionValue_action {a b q r γ : ℝ} {μ : EuclideanSpace ℝ (Fin 2)}
    (hγ0 : 0 ≤ γ) (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) (x u : ℝ) :
    HasDerivAt (stateActionValue a b q r γ μ x)
      (2 * r * u +
        2 * γ * b * valueCoeff1 a b q r γ μ * max 0 (a * x + b * u) -
        2 * γ * b * valueCoeff2 a b q r γ μ * max 0 (-(a * x + b * u))) u := by
  have heq : stateActionValue a b q r γ μ x =
      fun v : ℝ ↦ (q * x ^ 2 + r * v ^ 2 +
        γ * valueCoeff1 a b q r γ μ * ((fun t : ℝ ↦ (max 0 t) ^ 2) (a * x + b * v))) +
        γ * valueCoeff2 a b q r γ μ * ((fun t : ℝ ↦ (max 0 t) ^ 2) (-(a * x + b * v))) :=
    funext (stateActionValue_eq_piecewiseQuad hγ0 ha0 ha1 x)
  rw [heq]
  have ha1' : HasDerivAt (fun v : ℝ ↦ a * x + b * v) b u := by
    convert (hasDerivAt_const u (a * x)).add ((hasDerivAt_id u).const_mul b) using 1
    · ext v; simp
    · ring
  have ha2' : HasDerivAt (fun v : ℝ ↦ -(a * x + b * v)) (-b) u := ha1'.neg
  have hc1 := (hasDerivAt_posPartSq (a * x + b * u)).comp u ha1'
  have hc2 := (hasDerivAt_posPartSq (-(a * x + b * u))).comp u ha2'
  have hquad : HasDerivAt (fun v : ℝ ↦ q * x ^ 2 + r * v ^ 2) (2 * r * u) u := by
    have hpow : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    convert (hasDerivAt_const u (q * x ^ 2)).add (hpow.const_mul r) using 1
    ring
  convert (hquad.add (hc1.const_mul (γ * valueCoeff1 a b q r γ μ))).add
    (hc2.const_mul (γ * valueCoeff2 a b q r γ μ)) using 1
  · ext v; simp
  · ring

/-- 1D half-line state-action ratio
`φ(z) = q + r z^2 + γ Ppos (a + b z)_+^2 + γ Pneg (-(a + b z))_+^2`, capturing
`Q_μ(x, z * x) / x^2` independently of `|x|` on each half-line (Lemma 2(iii) proof). -/
def halfLineActionRatio (a b q r γ Ppos Pneg z : ℝ) : ℝ :=
  q + r * z ^ 2 + γ * Ppos * (max 0 (a + b * z)) ^ 2 + γ * Pneg * (max 0 (-(a + b * z))) ^ 2

/-- Defining formula for `halfLineActionRatio`. -/
theorem halfLineActionRatio_def (a b q r γ Ppos Pneg z : ℝ) :
    halfLineActionRatio a b q r γ Ppos Pneg z =
      q + r * z ^ 2 + γ * Ppos * (max 0 (a + b * z)) ^ 2 +
        γ * Pneg * (max 0 (-(a + b * z))) ^ 2 := rfl

private lemma max_zero_mul_of_nonneg (t : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    max 0 (t * x) = max 0 t * x := by
  rw [← zero_mul x, ← max_mul_of_nonneg 0 t hx, zero_mul]

/-- On the nonnegative half-line `0 ≤ x`,
`Q_μ(x, z * x) = halfLineActionRatio a b q r γ P₁ P₂ z * x ^ 2`. -/
theorem stateActionValue_mul_eq_halfLineActionRatio_of_nonneg {a b q r γ : ℝ}
    {μ : EuclideanSpace ℝ (Fin 2)} (hγ0 : 0 ≤ γ)
    (ha0 : γ * (a + b * μ 0) ^ 2 < 1) (ha1 : γ * (a + b * μ 1) ^ 2 < 1)
    {x : ℝ} (hx : 0 ≤ x) (z : ℝ) :
    stateActionValue a b q r γ μ x (z * x) =
      halfLineActionRatio a b q r γ (valueCoeff1 a b q r γ μ) (valueCoeff2 a b q r γ μ) z *
        x ^ 2 := by
  rw [stateActionValue_eq_piecewiseQuad hγ0 ha0 ha1 x (z * x), halfLineActionRatio_def]
  have hstep : a * x + b * (z * x) = (a + b * z) * x := by ring
  have hneg : -(a * x + b * (z * x)) = (-(a + b * z)) * x := by ring
  rw [hneg, hstep, max_zero_mul_of_nonneg _ hx, max_zero_mul_of_nonneg _ hx, mul_pow, mul_pow]
  ring

/-- On the nonpositive half-line `x ≤ 0`,
`Q_μ(x, z * x) = halfLineActionRatio a b q r γ P₂ P₁ z * x ^ 2`. -/
theorem stateActionValue_mul_eq_halfLineActionRatio_of_nonpos {a b q r γ : ℝ}
    {μ : EuclideanSpace ℝ (Fin 2)} (hγ0 : 0 ≤ γ)
    (ha0 : γ * (a + b * μ 0) ^ 2 < 1) (ha1 : γ * (a + b * μ 1) ^ 2 < 1)
    {x : ℝ} (hx : x ≤ 0) (z : ℝ) :
    stateActionValue a b q r γ μ x (z * x) =
      halfLineActionRatio a b q r γ (valueCoeff2 a b q r γ μ) (valueCoeff1 a b q r γ μ) z *
        x ^ 2 := by
  rw [stateActionValue_eq_piecewiseQuad hγ0 ha0 ha1 x (z * x), halfLineActionRatio_def]
  have hx' : 0 ≤ -x := neg_nonneg.mpr hx
  have hstep : a * x + b * (z * x) = (-(a + b * z)) * (-x) := by ring
  have hneg : -(a * x + b * (z * x)) = (a + b * z) * (-x) := by ring
  rw [hneg, hstep, max_zero_mul_of_nonneg _ hx', max_zero_mul_of_nonneg _ hx', mul_pow, mul_pow,
    neg_sq]
  ring

/-- For `0 < x`, `Q_μ(x, z * x) / x ^ 2 = halfLineActionRatio a b q r γ P₁ P₂ z`. -/
theorem stateActionValue_div_sq_eq_halfLineActionRatio_of_pos {a b q r γ : ℝ}
    {μ : EuclideanSpace ℝ (Fin 2)} (hγ0 : 0 ≤ γ)
    (ha0 : γ * (a + b * μ 0) ^ 2 < 1) (ha1 : γ * (a + b * μ 1) ^ 2 < 1)
    {x : ℝ} (hx : 0 < x) (z : ℝ) :
    stateActionValue a b q r γ μ x (z * x) / x ^ 2 =
      halfLineActionRatio a b q r γ (valueCoeff1 a b q r γ μ) (valueCoeff2 a b q r γ μ) z := by
  rw [stateActionValue_mul_eq_halfLineActionRatio_of_nonneg hγ0 ha0 ha1 hx.le z,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 hx.ne')]

/-- For `x < 0`, `Q_μ(x, z * x) / x ^ 2 = halfLineActionRatio a b q r γ P₂ P₁ z`. -/
theorem stateActionValue_div_sq_eq_halfLineActionRatio_of_neg {a b q r γ : ℝ}
    {μ : EuclideanSpace ℝ (Fin 2)} (hγ0 : 0 ≤ γ)
    (ha0 : γ * (a + b * μ 0) ^ 2 < 1) (ha1 : γ * (a + b * μ 1) ^ 2 < 1)
    {x : ℝ} (hx : x < 0) (z : ℝ) :
    stateActionValue a b q r γ μ x (z * x) / x ^ 2 =
      halfLineActionRatio a b q r γ (valueCoeff2 a b q r γ μ) (valueCoeff1 a b q r γ μ) z := by
  rw [stateActionValue_mul_eq_halfLineActionRatio_of_nonpos hγ0 ha0 ha1 hx.le z,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 hx.ne)]

/-- Derivative of `z ↦ halfLineActionRatio a b q r γ Ppos Pneg z` at `z`. -/
theorem hasDerivAt_halfLineActionRatio (a b q r γ Ppos Pneg z : ℝ) :
    HasDerivAt (halfLineActionRatio a b q r γ Ppos Pneg)
      (2 * (r * z + γ * b * (a + b * z) * (if 0 ≤ a + b * z then Ppos else Pneg))) z := by
  have heq : halfLineActionRatio a b q r γ Ppos Pneg =
      fun v : ℝ ↦ (q + r * v ^ 2 +
        γ * Ppos * ((fun t : ℝ ↦ (max 0 t) ^ 2) (a + b * v))) +
        γ * Pneg * ((fun t : ℝ ↦ (max 0 t) ^ 2) (-(a + b * v))) :=
    funext (halfLineActionRatio_def a b q r γ Ppos Pneg)
  rw [heq]
  have ha1' : HasDerivAt (fun v : ℝ ↦ a + b * v) b z := by
    convert (hasDerivAt_const z a).add ((hasDerivAt_id z).const_mul b) using 1
    · ext v; simp
    · ring
  have ha2' : HasDerivAt (fun v : ℝ ↦ -(a + b * v)) (-b) z := ha1'.neg
  have hc1 := (hasDerivAt_posPartSq (a + b * z)).comp z ha1'
  have hc2 := (hasDerivAt_posPartSq (-(a + b * z))).comp z ha2'
  have hquad : HasDerivAt (fun v : ℝ ↦ q + r * v ^ 2) (2 * r * z) z := by
    have hpow : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    convert (hasDerivAt_const z q).add (hpow.const_mul r) using 1
    ring
  convert (hquad.add (hc1.const_mul (γ * Ppos))).add (hc2.const_mul (γ * Pneg)) using 1
  · ext v; simp
  · split_ifs with hz
    · rw [max_eq_right hz, max_eq_left (neg_nonpos.mpr hz)]
      ring
    · have hlt : a + b * z < 0 := not_le.mp hz
      rw [max_eq_left hlt.le, max_eq_right (neg_nonneg.mpr hlt.le)]
      ring

/-- Global `2 * (r + γ * b ^ 2 * P_star)`-strong convexity of `halfLineActionRatio` whenever
`0 ≤ γ`, `P_star ≤ Ppos`, and `P_star ≤ Pneg`. -/
theorem strongConvexOn_halfLineActionRatio {a b q r γ Ppos Pneg P_star : ℝ}
    (hγ0 : 0 ≤ γ) (hPpos : P_star ≤ Ppos) (hPneg : P_star ≤ Pneg) :
    StrongConvexOn Set.univ (2 * (r + γ * b ^ 2 * P_star))
      (halfLineActionRatio a b q r γ Ppos Pneg) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun z : ℝ ↦
      halfLineActionRatio a b q r γ Ppos Pneg z -
        (2 * (r + γ * b ^ 2 * P_star)) / 2 * ‖z‖ ^ 2) =
      fun z : ℝ ↦ ((q + γ * P_star * a ^ 2) + (2 * γ * P_star * a * b) * z) +
        (γ * (Ppos - P_star)) * (max 0 (b * z + a)) ^ 2 +
        (γ * (Pneg - P_star)) * (max 0 ((-b) * z + (-a))) ^ 2 := by
    ext z
    rw [halfLineActionRatio_def, Real.norm_eq_abs, sq_abs]
    have hsq := posPartSq_add_negPartSq_eq (a + b * z)
    have h1 : a + b * z = b * z + a := by ring
    have h2 : -(a + b * z) = (-b) * z + (-a) := by ring
    rw [← h1, ← h2]
    linear_combination γ * P_star * hsq
  rw [heq]
  have haff : ConvexOn ℝ Set.univ
      (fun z : ℝ ↦ (q + γ * P_star * a ^ 2) + (2 * γ * P_star * a * b) * z) :=
    (convexOn_const _ convex_univ).add
      ((LinearMap.mulLeft ℝ (2 * γ * P_star * a * b)).convexOn convex_univ)
  exact (haff.add ((convexOn_posPartSq_affine b a).smul
    (mul_nonneg hγ0 (sub_nonneg.mpr hPpos)))).add
    ((convexOn_posPartSq_affine (-b) (-a)).smul
      (mul_nonneg hγ0 (sub_nonneg.mpr hPneg)))

/-- 1D strong-convexity suboptimality bound for `halfLineActionRatio` (Lemma 2(iii) proof):
`φ(z) - φ(z₀) ≤ φ'(z) ^ 2 / (4 * (r + γ * b ^ 2 * P_star))`. -/
theorem halfLineActionRatio_sub_le {a b q r γ Ppos Pneg P_star : ℝ}
    (hγ0 : 0 ≤ γ) (hPpos : P_star ≤ Ppos) (hPneg : P_star ≤ Pneg)
    (hR : 0 < r + γ * b ^ 2 * P_star) (z z₀ : ℝ) :
    halfLineActionRatio a b q r γ Ppos Pneg z -
      halfLineActionRatio a b q r γ Ppos Pneg z₀ ≤
      (2 * (r * z + γ * b * (a + b * z) * (if 0 ≤ a + b * z then Ppos else Pneg))) ^ 2 /
        (4 * (r + γ * b ^ 2 * P_star)) := by
  have hsc := strongConvexOn_halfLineActionRatio (a := a) (b := b) (q := q) (r := r)
    hγ0 hPpos hPneg
  have hd := hasDerivAt_halfLineActionRatio a b q r γ Ppos Pneg z
  have hbound := strongConvexOn_sub_le_sq_deriv (by linarith : 0 < 2 * (r + γ * b ^ 2 * P_star))
    hsc hd z₀
  convert hbound using 2
  ring

/-! ### Unnormalized discounted occupancy moments -/

/-- Unnormalized positive-half-line discounted state-occupancy moment
`d₁(μ) = ∑_{t ≥ 0} γ^t E[x_t^2 1_{x_t ≥ 0}]` (Section 3, `section_policy_level`). -/
def posOccupancyMoment (a b γ : ℝ) (ρ : Measure ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑' t : ℕ, γ ^ t *
    ∫ x₀, (if 0 ≤ closedLoopTraj a b (twoGainPolicy μ) x₀ t then
      closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) ∂ρ

/-- Unnormalized negative-half-line discounted state-occupancy moment
`d₂(μ) = ∑_{t ≥ 0} γ^t E[x_t^2 1_{x_t < 0}]` (Section 3, `section_policy_level`). -/
def negOccupancyMoment (a b γ : ℝ) (ρ : Measure ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑' t : ℕ, γ ^ t *
    ∫ x₀, (if closedLoopTraj a b (twoGainPolicy μ) x₀ t < 0 then
      closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) ∂ρ

/-- Defining formula for `posOccupancyMoment`. -/
theorem posOccupancyMoment_def (a b γ : ℝ) (ρ : Measure ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    posOccupancyMoment a b γ ρ μ =
      ∑' t : ℕ, γ ^ t *
        ∫ x₀, (if 0 ≤ closedLoopTraj a b (twoGainPolicy μ) x₀ t then
          closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) ∂ρ := rfl

/-- Defining formula for `negOccupancyMoment`. -/
theorem negOccupancyMoment_def (a b γ : ℝ) (ρ : Measure ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    negOccupancyMoment a b γ ρ μ =
      ∑' t : ℕ, γ ^ t *
        ∫ x₀, (if closedLoopTraj a b (twoGainPolicy μ) x₀ t < 0 then
          closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) ∂ρ := rfl

/-- Discounted occupancy moment vector `d(μ) = [d₁(μ), d₂(μ)] : Fin 2 → ℝ`. -/
def occupancyMomentVec (a b γ : ℝ) (ρ : Measure ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![posOccupancyMoment a b γ ρ μ, negOccupancyMoment a b γ ρ μ]

/-- Defining formula for `occupancyMomentVec`. -/
theorem occupancyMomentVec_def (a b γ : ℝ) (ρ : Measure ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    occupancyMomentVec a b γ ρ μ =
      ![posOccupancyMoment a b γ ρ μ, negOccupancyMoment a b γ ρ μ] := rfl

/-- First coordinate of `occupancyMomentVec`. -/
@[simp, grind =]
theorem occupancyMomentVec_zero (a b γ : ℝ) (ρ : Measure ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    occupancyMomentVec a b γ ρ μ 0 = posOccupancyMoment a b γ ρ μ := rfl

/-- Second coordinate of `occupancyMomentVec`. -/
@[simp, grind =]
theorem occupancyMomentVec_one (a b γ : ℝ) (ρ : Measure ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    occupancyMomentVec a b γ ρ μ 1 = negOccupancyMoment a b γ ρ μ := rfl

/-- Measurability of the time-`t` closed-loop trajectory map under `twoGainPolicy μ`. -/
theorem measurable_closedLoopTraj_twoGainPolicy (a b : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    Measurable (fun x₀ : ℝ ↦ closedLoopTraj a b (twoGainPolicy μ) x₀ t) := by
  induction t with
  | zero => exact measurable_id
  | succ t ih =>
    have hstep : (fun x₀ : ℝ ↦ closedLoopTraj a b (twoGainPolicy μ) x₀ (t + 1)) =
        fun x₀ : ℝ ↦ a * closedLoopTraj a b (twoGainPolicy μ) x₀ t +
          b * twoGainPolicy μ (closedLoopTraj a b (twoGainPolicy μ) x₀ t) :=
      funext (closedLoopTraj_succ a b (twoGainPolicy μ) · t)
    rw [hstep]
    exact (measurable_const.mul ih).add
      (measurable_const.mul ((measurable_twoGainPolicy μ).comp ih))

/-- Integrability and summability of the half-line discounted occupancy series terms under
`HasInitialMoments ρ σ₁Sq σ₂Sq` and `γ * (a + b * μ i) ^ 2 < 1`. -/
theorem occupancy_terms_properties {a b γ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) :
    (∀ t : ℕ, Integrable (fun x₀ : ℝ ↦
      if 0 ≤ closedLoopTraj a b (twoGainPolicy μ) x₀ t then
        closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) ρ) ∧
    (∀ t : ℕ, Integrable (fun x₀ : ℝ ↦
      if closedLoopTraj a b (twoGainPolicy μ) x₀ t < 0 then
        closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) ρ) ∧
    Summable (fun t : ℕ ↦ γ ^ t *
      ∫ x₀, (if 0 ≤ closedLoopTraj a b (twoGainPolicy μ) x₀ t then
        closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) ∂ρ) ∧
    Summable (fun t : ℕ ↦ γ ^ t *
      ∫ x₀, (if closedLoopTraj a b (twoGainPolicy μ) x₀ t < 0 then
        closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) ∂ρ) := by
  set M := max |a + b * μ 0| |a + b * μ 1|
  have hM0 : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  have hγM2 : γ * M ^ 2 < 1 := by
    rcases le_max_iff.mp (le_rfl : M ≤ max |a + b * μ 0| |a + b * μ 1|) with hM | hM
    · rw [le_antisymm hM (le_max_left _ _), sq_abs]; exact ha0
    · rw [le_antisymm hM (le_max_right _ _), sq_abs]; exact ha1
  have hxt2 : ∀ t x₀, closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 ≤ (M ^ 2) ^ t * x₀ ^ 2 := by
    intro t x₀
    have hx := abs_closedLoopTraj_twoGainPolicy_le (a := a) (b := b) (μ := μ)
      (le_max_left _ _) (le_max_right _ _) x₀ t
    rw [← sq_abs (closedLoopTraj a b (twoGainPolicy μ) x₀ t), ← sq_abs x₀]
    calc
      |closedLoopTraj a b (twoGainPolicy μ) x₀ t| ^ 2 ≤ (M ^ t * |x₀|) ^ 2 := by gcongr
      _ = (M ^ 2) ^ t * |x₀| ^ 2 := by ring
  have hint_of (P : ℝ → Prop) [DecidablePred P] (hP : MeasurableSet {x : ℝ | P x}) (t : ℕ) :
      Integrable (fun x₀ : ℝ ↦
        if P (closedLoopTraj a b (twoGainPolicy μ) x₀ t) then
          closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) ρ := by
    have hm := measurable_closedLoopTraj_twoGainPolicy a b μ t
    refine Integrable.mono' (hρ.integrable_sq.const_mul ((M ^ 2) ^ t))
      ((Measurable.ite (hP.preimage hm) (hm.pow_const 2)
        measurable_const).aestronglyMeasurable) (Filter.Eventually.of_forall fun x₀ ↦ ?_)
    rw [Real.norm_eq_abs]
    split_ifs
    · rw [abs_sq]; exact hxt2 t x₀
    · rw [abs_zero]; positivity
  have hsum_of (P : ℝ → Prop) [DecidablePred P] (hP : MeasurableSet {x : ℝ | P x}) :
      Summable (fun t : ℕ ↦ γ ^ t *
        ∫ x₀, (if P (closedLoopTraj a b (twoGainPolicy μ) x₀ t) then
          closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) ∂ρ) := by
    refine Summable.of_nonneg_of_le
      (fun t ↦ mul_nonneg (pow_nonneg hγ0 t) (integral_nonneg fun x₀ ↦ by split_ifs <;> positivity))
      (fun t ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) hγM2).mul_right
        (totalSecondMoment σ₁Sq σ₂Sq))
    have hle : (∫ x₀, (if P (closedLoopTraj a b (twoGainPolicy μ) x₀ t) then
        closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) ∂ρ) ≤
        (M ^ 2) ^ t * totalSecondMoment σ₁Sq σ₂Sq := by
      calc
        (∫ x₀, (if P (closedLoopTraj a b (twoGainPolicy μ) x₀ t) then
            closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) ∂ρ)
            ≤ ∫ x₀, (M ^ 2) ^ t * x₀ ^ 2 ∂ρ :=
              integral_mono (hint_of P hP t) (hρ.integrable_sq.const_mul _) fun x₀ ↦ by
                split_ifs
                · exact hxt2 t x₀
                · positivity
        _ = (M ^ 2) ^ t * totalSecondMoment σ₁Sq σ₂Sq := by
              rw [integral_const_mul, hρ.integral_sq_eq_totalSecondMoment]
    calc
      γ ^ t * (∫ x₀, (if P (closedLoopTraj a b (twoGainPolicy μ) x₀ t) then
          closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) ∂ρ)
          ≤ γ ^ t * ((M ^ 2) ^ t * totalSecondMoment σ₁Sq σ₂Sq) :=
            mul_le_mul_of_nonneg_left hle (pow_nonneg hγ0 t)
      _ = (γ * M ^ 2) ^ t * totalSecondMoment σ₁Sq σ₂Sq := by rw [mul_pow]; ring
  exact ⟨hint_of (0 ≤ ·) measurableSet_Ici, hint_of (· < 0) measurableSet_Iio,
    hsum_of (0 ≤ ·) measurableSet_Ici, hsum_of (· < 0) measurableSet_Iio⟩

/-- Integrability of the positive-half-line occupancy integrand at step `t`. -/
theorem integrable_posOccupancy_term {a b γ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) (t : ℕ) :
    Integrable (fun x₀ : ℝ ↦
      if 0 ≤ closedLoopTraj a b (twoGainPolicy μ) x₀ t then
        closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) ρ :=
  (occupancy_terms_properties hρ hγ0 ha0 ha1).1 t

/-- Integrability of the negative-half-line occupancy integrand at step `t`. -/
theorem integrable_negOccupancy_term {a b γ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) (t : ℕ) :
    Integrable (fun x₀ : ℝ ↦
      if closedLoopTraj a b (twoGainPolicy μ) x₀ t < 0 then
        closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) ρ :=
  (occupancy_terms_properties hρ hγ0 ha0 ha1).2.1 t

/-- Summability of the discounted positive-half-line occupancy series. -/
theorem summable_posOccupancy_term {a b γ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) :
    Summable (fun t : ℕ ↦ γ ^ t *
      ∫ x₀, (if 0 ≤ closedLoopTraj a b (twoGainPolicy μ) x₀ t then
        closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) ∂ρ) :=
  (occupancy_terms_properties hρ hγ0 ha0 ha1).2.2.1

/-- Summability of the discounted negative-half-line occupancy series. -/
theorem summable_negOccupancy_term {a b γ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) :
    Summable (fun t : ℕ ↦ γ ^ t *
      ∫ x₀, (if closedLoopTraj a b (twoGainPolicy μ) x₀ t < 0 then
        closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) ∂ρ) :=
  (occupancy_terms_properties hρ hγ0 ha0 ha1).2.2.2

/-- Lower bound `σ₁Sq ≤ posOccupancyMoment a b γ ρ μ` (Section 3, `section_policy_level`). -/
theorem posOccupancyMoment_ge {a b γ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) :
    σ₁Sq ≤ posOccupancyMoment a b γ ρ μ := by
  have hsum := summable_posOccupancy_term hρ hγ0 ha0 ha1
  have hle := hsum.le_tsum (0 : ℕ) fun t _ ↦
    mul_nonneg (pow_nonneg hγ0 t) (integral_nonneg fun x₀ ↦ by split_ifs <;> positivity)
  have hfn0 : (fun x₀ : ℝ ↦
      if 0 ≤ closedLoopTraj a b (twoGainPolicy μ) x₀ 0 then
        closedLoopTraj a b (twoGainPolicy μ) x₀ 0 ^ 2 else 0) =
      (Ici (0 : ℝ)).indicator (fun x₀ : ℝ ↦ x₀ ^ 2) := by
    ext x₀
    rw [closedLoopTraj_zero]
    by_cases hx : 0 ≤ x₀ <;> simp [Set.indicator, hx]
  have heq0 : γ ^ 0 * (∫ x₀, (if 0 ≤ closedLoopTraj a b (twoGainPolicy μ) x₀ 0 then
      closedLoopTraj a b (twoGainPolicy μ) x₀ 0 ^ 2 else 0) ∂ρ) = σ₁Sq := by
    rw [hfn0, pow_zero, one_mul, integral_indicator measurableSet_Ici, hρ.2.2.1]
  rw [posOccupancyMoment_def]
  linarith

/-- Lower bound `σ₂Sq ≤ negOccupancyMoment a b γ ρ μ` (Section 3, `section_policy_level`). -/
theorem negOccupancyMoment_ge {a b γ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) :
    σ₂Sq ≤ negOccupancyMoment a b γ ρ μ := by
  have hsum := summable_negOccupancy_term hρ hγ0 ha0 ha1
  have hle := hsum.le_tsum (0 : ℕ) fun t _ ↦
    mul_nonneg (pow_nonneg hγ0 t) (integral_nonneg fun x₀ ↦ by split_ifs <;> positivity)
  have hfn0 : (fun x₀ : ℝ ↦
      if closedLoopTraj a b (twoGainPolicy μ) x₀ 0 < 0 then
        closedLoopTraj a b (twoGainPolicy μ) x₀ 0 ^ 2 else 0) =
      (Iio (0 : ℝ)).indicator (fun x₀ : ℝ ↦ x₀ ^ 2) := by
    ext x₀
    rw [closedLoopTraj_zero]
    by_cases hx : x₀ < 0 <;> simp [Set.indicator, hx]
  have heq0 : γ ^ 0 * (∫ x₀, (if closedLoopTraj a b (twoGainPolicy μ) x₀ 0 < 0 then
      closedLoopTraj a b (twoGainPolicy μ) x₀ 0 ^ 2 else 0) ∂ρ) = σ₂Sq := by
    rw [hfn0, pow_zero, one_mul, integral_indicator measurableSet_Iio, hρ.2.2.2]
  rw [negOccupancyMoment_def]
  linarith

/-- Safe-set specialization of `posOccupancyMoment_ge`. -/
theorem posOccupancyMoment_ge_of_mem_safeSet {a b γ δ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hδ0 : 0 < δ) (hδ2 : δ < 2) {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ safeSet a b δ) :
    σ₁Sq ≤ posOccupancyMoment a b γ ρ μ := by
  have ha := safeSet_contraction_lt_one hγ0 hγ1 hδ0 hδ2 hμ
  exact posOccupancyMoment_ge hρ hγ0 ha.1 ha.2

/-- Safe-set specialization of `negOccupancyMoment_ge`. -/
theorem negOccupancyMoment_ge_of_mem_safeSet {a b γ δ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hδ0 : 0 < δ) (hδ2 : δ < 2) {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ safeSet a b δ) :
    σ₂Sq ≤ negOccupancyMoment a b γ ρ μ := by
  have ha := safeSet_contraction_lt_one hγ0 hγ1 hδ0 hδ2 hμ
  exact negOccupancyMoment_ge hρ hγ0 ha.1 ha.2

private lemma one_step_pos_sq_eq (a b : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    (if 0 ≤ closedLoopNext a b (twoGainPolicy μ) x then
      closedLoopNext a b (twoGainPolicy μ) x ^ 2 else 0) =
      closedLoopTransitionMatrix a b μ 0 0 * (if 0 ≤ x then x ^ 2 else 0) +
        closedLoopTransitionMatrix a b μ 1 0 * (if x < 0 then x ^ 2 else 0) := by
  rw [closedLoopNext_def, twoGainPolicy_def, closedLoopTransitionMatrix_apply,
    closedLoopTransitionMatrix_apply]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hxnot : ¬ (0 ≤ x) := not_le.mpr hx
    have hstep : a * x + b * (μ 1 * x) = (a + b * μ 1) * x := by ring
    simp only [hxnot, hx, ↓reduceIte, mul_zero, zero_add, hstep]
    rcases lt_or_ge (a + b * μ 1) 0 with ha | ha
    · have hprod : 0 ≤ (a + b * μ 1) * x := (mul_pos_of_neg_of_neg ha hx).le
      simp only [ha, hprod, ↓reduceIte]
      ring
    · have hnot : ¬ (a + b * μ 1 < 0) := not_lt.mpr ha
      rcases eq_or_lt_of_le ha with h0 | hpos
      · simp [← h0]
      · have hprod : ¬ (0 ≤ (a + b * μ 1) * x) := not_le.mpr (mul_neg_of_pos_of_neg hpos hx)
        simp [hnot, hprod]
  · simp
  · have hxnot : ¬ (x < 0) := not_lt.mpr hx.le
    have hstep : a * x + b * (μ 0 * x) = (a + b * μ 0) * x := by ring
    simp only [hx.le, hxnot, ↓reduceIte, mul_zero, add_zero, hstep]
    rcases le_or_gt 0 (a + b * μ 0) with ha | ha
    · have hprod : 0 ≤ (a + b * μ 0) * x := mul_nonneg ha hx.le
      simp only [ha, hprod, ↓reduceIte]
      ring
    · have hanot : ¬ (0 ≤ a + b * μ 0) := not_le.mpr ha
      have hprod : ¬ (0 ≤ (a + b * μ 0) * x) := not_le.mpr (mul_neg_of_neg_of_pos ha hx)
      simp [hanot, hprod]

private lemma one_step_neg_sq_eq (a b : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    (if closedLoopNext a b (twoGainPolicy μ) x < 0 then
      closedLoopNext a b (twoGainPolicy μ) x ^ 2 else 0) =
      closedLoopTransitionMatrix a b μ 0 1 * (if 0 ≤ x then x ^ 2 else 0) +
        closedLoopTransitionMatrix a b μ 1 1 * (if x < 0 then x ^ 2 else 0) := by
  rw [closedLoopNext_def, twoGainPolicy_def, closedLoopTransitionMatrix_apply,
    closedLoopTransitionMatrix_apply]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hxnot : ¬ (0 ≤ x) := not_le.mpr hx
    have hstep : a * x + b * (μ 1 * x) = (a + b * μ 1) * x := by ring
    simp only [hxnot, hx, ↓reduceIte, mul_zero, zero_add, hstep]
    rcases le_or_gt 0 (a + b * μ 1) with ha | ha
    · rcases eq_or_lt_of_le ha with h0 | hpos
      · simp [← h0]
      · have hprod : (a + b * μ 1) * x < 0 := mul_neg_of_pos_of_neg hpos hx
        simp only [ha, hprod, ↓reduceIte]
        ring
    · have hanot : ¬ (0 ≤ a + b * μ 1) := not_le.mpr ha
      have hprod : ¬ ((a + b * μ 1) * x < 0) := not_lt.mpr (mul_pos_of_neg_of_neg ha hx).le
      simp [hanot, hprod]
  · simp
  · have hxnot : ¬ (x < 0) := not_lt.mpr hx.le
    have hstep : a * x + b * (μ 0 * x) = (a + b * μ 0) * x := by ring
    simp only [hx.le, hxnot, ↓reduceIte, mul_zero, add_zero, hstep]
    rcases lt_or_ge (a + b * μ 0) 0 with ha | ha
    · have hprod : (a + b * μ 0) * x < 0 := mul_neg_of_neg_of_pos ha hx
      simp only [ha, hprod, ↓reduceIte]
      ring
    · have hanot : ¬ (a + b * μ 0 < 0) := not_lt.mpr ha
      have hprod : ¬ ((a + b * μ 0) * x < 0) := not_lt.mpr (mul_nonneg ha hx.le)
      simp [hanot, hprod]

/-- **Matrix identity for discounted occupancy moments (Section 3, `section_policy_level`)**:
`d(μ) = ((I - γ A(μ))⁻¹)ᵀ *ᵥ [σ₁², σ₂²]ᵀ` whenever `HasInitialMoments ρ σ₁Sq σ₂Sq`, `0 ≤ γ`,
and `γ * (a + b * μ i) ^ 2 < 1` for `i = 0, 1`. -/
theorem occupancyMomentVec_eq {a b γ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) :
    occupancyMomentVec a b γ ρ μ =
      ((1 - γ • closedLoopTransitionMatrix a b μ)⁻¹)ᵀ *ᵥ ![σ₁Sq, σ₂Sq] := by
  have hprop := occupancy_terms_properties hρ hγ0 ha0 ha1
  set A := closedLoopTransitionMatrix a b μ
  let mPos : ℕ → ℝ := fun t ↦
    ∫ x₀, (if 0 ≤ closedLoopTraj a b (twoGainPolicy μ) x₀ t then
      closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) ∂ρ
  let mNeg : ℕ → ℝ := fun t ↦
    ∫ x₀, (if closedLoopTraj a b (twoGainPolicy μ) x₀ t < 0 then
      closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) ∂ρ
  have hmPos0 : mPos 0 = σ₁Sq := by
    have hfn : (fun x₀ : ℝ ↦
        if 0 ≤ closedLoopTraj a b (twoGainPolicy μ) x₀ 0 then
          closedLoopTraj a b (twoGainPolicy μ) x₀ 0 ^ 2 else 0) =
        (Ici (0 : ℝ)).indicator (fun x₀ : ℝ ↦ x₀ ^ 2) := by
      ext x₀; rw [closedLoopTraj_zero]; by_cases hx : 0 ≤ x₀ <;> simp [Set.indicator, hx]
    change (∫ x₀, (if 0 ≤ closedLoopTraj a b (twoGainPolicy μ) x₀ 0 then
      closedLoopTraj a b (twoGainPolicy μ) x₀ 0 ^ 2 else 0) ∂ρ) = σ₁Sq
    rw [hfn, integral_indicator measurableSet_Ici, hρ.2.2.1]
  have hmNeg0 : mNeg 0 = σ₂Sq := by
    have hfn : (fun x₀ : ℝ ↦
        if closedLoopTraj a b (twoGainPolicy μ) x₀ 0 < 0 then
          closedLoopTraj a b (twoGainPolicy μ) x₀ 0 ^ 2 else 0) =
        (Iio (0 : ℝ)).indicator (fun x₀ : ℝ ↦ x₀ ^ 2) := by
      ext x₀; rw [closedLoopTraj_zero]; by_cases hx : x₀ < 0 <;> simp [Set.indicator, hx]
    change (∫ x₀, (if closedLoopTraj a b (twoGainPolicy μ) x₀ 0 < 0 then
      closedLoopTraj a b (twoGainPolicy μ) x₀ 0 ^ 2 else 0) ∂ρ) = σ₂Sq
    rw [hfn, integral_indicator measurableSet_Iio, hρ.2.2.2]
  have hrecPos : ∀ t : ℕ, mPos (t + 1) = A 0 0 * mPos t + A 1 0 * mNeg t := by
    intro t
    dsimp [mPos, mNeg]
    have hfn : (fun x₀ : ℝ ↦
        if 0 ≤ closedLoopTraj a b (twoGainPolicy μ) x₀ (t + 1) then
          closedLoopTraj a b (twoGainPolicy μ) x₀ (t + 1) ^ 2 else 0) =
        fun x₀ : ℝ ↦
          A 0 0 * (if 0 ≤ closedLoopTraj a b (twoGainPolicy μ) x₀ t then
            closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) +
          A 1 0 * (if closedLoopTraj a b (twoGainPolicy μ) x₀ t < 0 then
            closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) := by
      ext x₀
      have hsucc : closedLoopTraj a b (twoGainPolicy μ) x₀ (t + 1) =
          closedLoopNext a b (twoGainPolicy μ) (closedLoopTraj a b (twoGainPolicy μ) x₀ t) := by
        rw [closedLoopTraj_succ, closedLoopNext_def]
      rw [hsucc]
      exact one_step_pos_sq_eq a b μ (closedLoopTraj a b (twoGainPolicy μ) x₀ t)
    rw [hfn, integral_add ((hprop.1 t).const_mul (A 0 0)) ((hprop.2.1 t).const_mul (A 1 0)),
      integral_const_mul, integral_const_mul]
  have hrecNeg : ∀ t : ℕ, mNeg (t + 1) = A 0 1 * mPos t + A 1 1 * mNeg t := by
    intro t
    dsimp [mPos, mNeg]
    have hfn : (fun x₀ : ℝ ↦
        if closedLoopTraj a b (twoGainPolicy μ) x₀ (t + 1) < 0 then
          closedLoopTraj a b (twoGainPolicy μ) x₀ (t + 1) ^ 2 else 0) =
        fun x₀ : ℝ ↦
          A 0 1 * (if 0 ≤ closedLoopTraj a b (twoGainPolicy μ) x₀ t then
            closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) +
          A 1 1 * (if closedLoopTraj a b (twoGainPolicy μ) x₀ t < 0 then
            closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) := by
      ext x₀
      have hsucc : closedLoopTraj a b (twoGainPolicy μ) x₀ (t + 1) =
          closedLoopNext a b (twoGainPolicy μ) (closedLoopTraj a b (twoGainPolicy μ) x₀ t) := by
        rw [closedLoopTraj_succ, closedLoopNext_def]
      rw [hsucc]
      exact one_step_neg_sq_eq a b μ (closedLoopTraj a b (twoGainPolicy μ) x₀ t)
    rw [hfn, integral_add ((hprop.1 t).const_mul (A 0 1)) ((hprop.2.1 t).const_mul (A 1 1)),
      integral_const_mul, integral_const_mul]
  have hsum1 : Summable (fun t : ℕ ↦ γ ^ t * mPos t) := hprop.2.2.1
  have hsum2 : Summable (fun t : ℕ ↦ γ ^ t * mNeg t) := hprop.2.2.2
  have hd0 : posOccupancyMoment a b γ ρ μ =
      σ₁Sq + γ * (A 0 0 * posOccupancyMoment a b γ ρ μ + A 1 0 * negOccupancyMoment a b γ ρ μ) := by
    have hshift : (fun t : ℕ ↦ γ ^ (t + 1) * mPos (t + 1)) =
        fun t : ℕ ↦ (γ * A 0 0) * (γ ^ t * mPos t) + (γ * A 1 0) * (γ ^ t * mNeg t) := by
      ext t; rw [hrecPos t, pow_succ']; ring
    calc
      posOccupancyMoment a b γ ρ μ = ∑' t : ℕ, γ ^ t * mPos t := rfl
      _ = γ ^ 0 * mPos 0 + ∑' t : ℕ, γ ^ (t + 1) * mPos (t + 1) := hsum1.tsum_eq_zero_add
      _ = σ₁Sq + ((γ * A 0 0) * (∑' t : ℕ, γ ^ t * mPos t) +
            (γ * A 1 0) * (∑' t : ℕ, γ ^ t * mNeg t)) := by
            rw [pow_zero, one_mul, hmPos0, hshift,
              (hsum1.mul_left (γ * A 0 0)).tsum_add (hsum2.mul_left (γ * A 1 0)),
              tsum_mul_left, tsum_mul_left]
      _ = σ₁Sq + γ * (A 0 0 * posOccupancyMoment a b γ ρ μ +
            A 1 0 * negOccupancyMoment a b γ ρ μ) := by
            rw [posOccupancyMoment_def, negOccupancyMoment_def]; ring
  have hd1 : negOccupancyMoment a b γ ρ μ =
      σ₂Sq + γ * (A 0 1 * posOccupancyMoment a b γ ρ μ + A 1 1 * negOccupancyMoment a b γ ρ μ) := by
    have hshift : (fun t : ℕ ↦ γ ^ (t + 1) * mNeg (t + 1)) =
        fun t : ℕ ↦ (γ * A 0 1) * (γ ^ t * mPos t) + (γ * A 1 1) * (γ ^ t * mNeg t) := by
      ext t; rw [hrecNeg t, pow_succ']; ring
    calc
      negOccupancyMoment a b γ ρ μ = ∑' t : ℕ, γ ^ t * mNeg t := rfl
      _ = γ ^ 0 * mNeg 0 + ∑' t : ℕ, γ ^ (t + 1) * mNeg (t + 1) := hsum2.tsum_eq_zero_add
      _ = σ₂Sq + ((γ * A 0 1) * (∑' t : ℕ, γ ^ t * mPos t) +
            (γ * A 1 1) * (∑' t : ℕ, γ ^ t * mNeg t)) := by
            rw [pow_zero, one_mul, hmNeg0, hshift,
              (hsum1.mul_left (γ * A 0 1)).tsum_add (hsum2.mul_left (γ * A 1 1)),
              tsum_mul_left, tsum_mul_left]
      _ = σ₂Sq + γ * (A 0 1 * posOccupancyMoment a b γ ρ μ +
            A 1 1 * negOccupancyMoment a b γ ρ μ) := by
            rw [posOccupancyMoment_def, negOccupancyMoment_def]; ring
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1 - γ • A
  have hsys : Mᵀ *ᵥ occupancyMomentVec a b γ ρ μ = ![σ₁Sq, σ₂Sq] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
        M, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, ↓reduceIte,
        one_ne_zero, occupancyMomentVec_zero, occupancyMomentVec_one, Matrix.cons_val_zero]
      linarith
    · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
        M, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, ↓reduceIte,
        zero_ne_one, occupancyMomentVec_zero, occupancyMomentVec_one, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      linarith
  have hunit : IsUnit M.det := by
    dsimp [M, A]
    rw [transitionDet_eq_det]
    exact (transitionDet_pos hγ0 ha0 ha1).ne'.isUnit
  have hmul : (M⁻¹)ᵀ * Mᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv M hunit, Matrix.transpose_one]
  calc
    occupancyMomentVec a b γ ρ μ = 1 *ᵥ occupancyMomentVec a b γ ρ μ := (Matrix.one_mulVec _).symm
    _ = ((M⁻¹)ᵀ * Mᵀ) *ᵥ occupancyMomentVec a b γ ρ μ := by rw [hmul]
    _ = (M⁻¹)ᵀ *ᵥ (Mᵀ *ᵥ occupancyMomentVec a b γ ρ μ) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (M⁻¹)ᵀ *ᵥ ![σ₁Sq, σ₂Sq] := by rw [hsys]

/-- Sum bound on the discounted occupancy moments on `safeSet a b δ`:
`d₁(μ) + d₂(μ) ≤ totalSecondMoment σ₁Sq σ₂Sq / (1 - γ * (1 - δ / 2) ^ 2)`. -/
theorem posOccupancyMoment_add_negOccupancyMoment_le {a b γ δ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hδ0 : 0 < δ) (hδ2 : δ < 2) {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ safeSet a b δ) :
    posOccupancyMoment a b γ ρ μ + negOccupancyMoment a b γ ρ μ ≤
      totalSecondMoment σ₁Sq σ₂Sq / (1 - γ * (1 - δ / 2) ^ 2) := by
  have ha := safeSet_contraction_lt_one hγ0 hγ1 hδ0 hδ2 hμ
  have hvec := occupancyMomentVec_eq hρ hγ0 ha.1 ha.2
  have hrow0 := inv_one_sub_transitionMatrix_row_sum_le hγ0 hγ1 hδ0 hδ2 hμ 0
  have hrow1 := inv_one_sub_transitionMatrix_row_sum_le hγ0 hγ1 hδ0 hδ2 hμ 1
  set M_inv := (1 - γ • closedLoopTransitionMatrix a b μ)⁻¹
  have hd0 : posOccupancyMoment a b γ ρ μ = M_inv 0 0 * σ₁Sq + M_inv 1 0 * σ₂Sq := by
    have h0 := congrFun hvec 0
    simpa [M_inv, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  have hd1 : negOccupancyMoment a b γ ρ μ = M_inv 0 1 * σ₁Sq + M_inv 1 1 * σ₂Sq := by
    have h1 := congrFun hvec 1
    simpa [M_inv, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  rw [hd0, hd1, totalSecondMoment_def, div_eq_mul_inv]
  have h1 : (M_inv 0 0 + M_inv 0 1) * σ₁Sq ≤ (1 - γ * (1 - δ / 2) ^ 2)⁻¹ * σ₁Sq :=
    mul_le_mul_of_nonneg_right hrow0 hρ.1.le
  have h2 : (M_inv 1 0 + M_inv 1 1) * σ₂Sq ≤ (1 - γ * (1 - δ / 2) ^ 2)⁻¹ * σ₂Sq :=
    mul_le_mul_of_nonneg_right hrow1 hρ.2.1.le
  linarith

/-- Safe-set upper bound `posOccupancyMoment a b γ ρ μ ≤ σ_𝒟² / d₀` (Section 3,
`section_policy_level`). -/
theorem posOccupancyMoment_le {a b γ δ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hδ0 : 0 < δ) (hδ2 : δ < 2) {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ safeSet a b δ) :
    posOccupancyMoment a b γ ρ μ ≤
      totalSecondMoment σ₁Sq σ₂Sq / (1 - γ * (1 - δ / 2) ^ 2) := by
  have hsum := posOccupancyMoment_add_negOccupancyMoment_le hρ hγ0 hγ1 hδ0 hδ2 hμ
  have hneg := negOccupancyMoment_ge_of_mem_safeSet hρ hγ0 hγ1 hδ0 hδ2 hμ
  linarith [hρ.2.1]

/-- Safe-set upper bound `negOccupancyMoment a b γ ρ μ ≤ σ_𝒟² / d₀` (Section 3,
`section_policy_level`). -/
theorem negOccupancyMoment_le {a b γ δ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hδ0 : 0 < δ) (hδ2 : δ < 2) {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ safeSet a b δ) :
    negOccupancyMoment a b γ ρ μ ≤
      totalSecondMoment σ₁Sq σ₂Sq / (1 - γ * (1 - δ / 2) ^ 2) := by
  have hsum := posOccupancyMoment_add_negOccupancyMoment_le hρ hγ0 hγ1 hδ0 hδ2 hμ
  have hpos := posOccupancyMoment_ge_of_mem_safeSet hρ hγ0 hγ1 hδ0 hδ2 hμ
  linarith [hρ.1]

/-! ### Explicit policy gradient, occupancy factorization, and inward targets -/

/-- Partial derivative `∂_{K_i} f(μ)` of the stage-cost vector `f(μ)`. -/
def stageCostVecDeriv (r : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : Fin 2 → ℝ :=
  match i with
  | 0 => ![2 * r * μ 0, 0]
  | 1 => ![0, 2 * r * μ 1]

/-- Partial derivative `∂_{K_i} A(μ)` of the closed-loop sign-transition matrix `A(μ)`. -/
def transitionMatrixDeriv (a b : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    match i, r, c with
    | 0, 0, 0 => 2 * b * max 0 (a + b * μ 0)
    | 0, 0, 1 => -2 * b * max 0 (-(a + b * μ 0))
    | 1, 1, 0 => -2 * b * max 0 (-(a + b * μ 1))
    | 1, 1, 1 => 2 * b * max 0 (a + b * μ 1)
    | _, _, _ => 0

/-- Partial derivative `∂_{K_i} P(μ) = (I - γ A(μ))⁻¹ (∂_{K_i} f(μ) + γ (∂_{K_i} A(μ)) P(μ))`. -/
def valueCoeffVecDeriv (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : Fin 2 → ℝ :=
  (1 - γ • closedLoopTransitionMatrix a b μ)⁻¹ *ᵥ
    (stageCostVecDeriv r μ i +
      γ • (transitionMatrixDeriv a b μ i *ᵥ valueCoeffVec a b q r γ μ))

/-- Explicit policy gradient `∇_K 𝓙(K) ∈ EuclideanSpace ℝ (Fin 2)` for arbitrary half-line second
moments `(σ₁Sq, σ₂Sq)`. -/
def policyGrad (a b q r γ σ₁Sq σ₂Sq : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  twoGain
    (σ₁Sq * valueCoeffVecDeriv a b q r γ μ 0 0 + σ₂Sq * valueCoeffVecDeriv a b q r γ μ 0 1)
    (σ₁Sq * valueCoeffVecDeriv a b q r γ μ 1 0 + σ₂Sq * valueCoeffVecDeriv a b q r γ μ 1 1)

/-- Defining formula for `policyGrad`. -/
theorem policyGrad_def (a b q r γ σ₁Sq σ₂Sq : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    policyGrad a b q r γ σ₁Sq σ₂Sq μ =
      twoGain
        (σ₁Sq * valueCoeffVecDeriv a b q r γ μ 0 0 + σ₂Sq * valueCoeffVecDeriv a b q r γ μ 0 1)
        (σ₁Sq * valueCoeffVecDeriv a b q r γ μ 1 0 +
          σ₂Sq * valueCoeffVecDeriv a b q r γ μ 1 1) := rfl

/-- First coordinate of `policyGrad`. -/
@[simp, grind =]
theorem policyGrad_apply_zero (a b q r γ σ₁Sq σ₂Sq : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    policyGrad a b q r γ σ₁Sq σ₂Sq μ 0 =
      σ₁Sq * valueCoeffVecDeriv a b q r γ μ 0 0 + σ₂Sq * valueCoeffVecDeriv a b q r γ μ 0 1 := rfl

/-- Second coordinate of `policyGrad`. -/
@[simp, grind =]
theorem policyGrad_apply_one (a b q r γ σ₁Sq σ₂Sq : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    policyGrad a b q r γ σ₁Sq σ₂Sq μ 1 =
      σ₁Sq * valueCoeffVecDeriv a b q r γ μ 1 0 + σ₂Sq * valueCoeffVecDeriv a b q r γ μ 1 1 := rfl

/-- Next-half-line value coefficient `P_{n(i)}(μ)` from Lemma 1 and Eq. (`eq_occupancy_gradient`),
where `n(i) = i` if `a + b * μ i ≥ 0` and `n(i) = 1 - i` otherwise. -/
def nextValueCoeff (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : ℝ :=
  match i with
  | 0 => if 0 ≤ a + b * μ 0 then valueCoeff1 a b q r γ μ else valueCoeff2 a b q r γ μ
  | 1 => if 0 ≤ a + b * μ 1 then valueCoeff2 a b q r γ μ else valueCoeff1 a b q r γ μ

/-- Defining formula for `nextValueCoeff`. -/
theorem nextValueCoeff_def (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    nextValueCoeff a b q r γ μ i =
      match i with
      | 0 => if 0 ≤ a + b * μ 0 then valueCoeff1 a b q r γ μ else valueCoeff2 a b q r γ μ
      | 1 => if 0 ≤ a + b * μ 1 then valueCoeff2 a b q r γ μ else valueCoeff1 a b q r γ μ := rfl

/-- Coordinate `0` of `nextValueCoeff`. -/
@[simp, grind =]
theorem nextValueCoeff_zero (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    nextValueCoeff a b q r γ μ 0 =
      if 0 ≤ a + b * μ 0 then valueCoeff1 a b q r γ μ else valueCoeff2 a b q r γ μ := rfl

/-- Coordinate `1` of `nextValueCoeff`. -/
@[simp, grind =]
theorem nextValueCoeff_one (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    nextValueCoeff a b q r γ μ 1 =
      if 0 ≤ a + b * μ 1 then valueCoeff2 a b q r γ μ else valueCoeff1 a b q r γ μ := rfl

/-- Inward curvature rate `R_i(μ) = r + γ * b ^ 2 * P_{n(i)}(μ)` from Eq. (`eq_occupancy_gradient`).
-/
def inwardRate (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : ℝ :=
  r + γ * b ^ 2 * nextValueCoeff a b q r γ μ i

/-- Defining formula for `inwardRate`. -/
theorem inwardRate_def (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    inwardRate a b q r γ μ i = r + γ * b ^ 2 * nextValueCoeff a b q r γ μ i := rfl

/-- Coordinate `0` of `inwardRate`. -/
@[simp, grind =]
theorem inwardRate_zero (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    inwardRate a b q r γ μ 0 =
      if 0 ≤ a + b * μ 0 then r + γ * b ^ 2 * valueCoeff1 a b q r γ μ
      else r + γ * b ^ 2 * valueCoeff2 a b q r γ μ := by
  rw [inwardRate_def, nextValueCoeff_zero]
  split_ifs <;> rfl

/-- Coordinate `1` of `inwardRate`. -/
@[simp, grind =]
theorem inwardRate_one (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    inwardRate a b q r γ μ 1 =
      if 0 ≤ a + b * μ 1 then r + γ * b ^ 2 * valueCoeff2 a b q r γ μ
      else r + γ * b ^ 2 * valueCoeff1 a b q r γ μ := by
  rw [inwardRate_def, nextValueCoeff_one]
  split_ifs <;> rfl

/-- Inward target gain `K̂_i(μ) = -(γ * a * b * P_{n(i)}(μ)) / R_i(μ)` from
Eq. (`eq_occupancy_gradient`). -/
def inwardTarget (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : ℝ :=
  -(γ * a * b * nextValueCoeff a b q r γ μ i) / inwardRate a b q r γ μ i

/-- Defining formula for `inwardTarget`. -/
theorem inwardTarget_def (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    inwardTarget a b q r γ μ i =
      -(γ * a * b * nextValueCoeff a b q r γ μ i) / inwardRate a b q r γ μ i := rfl

/-- Coordinate `0` of `inwardTarget`. -/
@[simp, grind =]
theorem inwardTarget_zero (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    inwardTarget a b q r γ μ 0 =
      if 0 ≤ a + b * μ 0 then
        -(γ * a * b * valueCoeff1 a b q r γ μ / (r + γ * b ^ 2 * valueCoeff1 a b q r γ μ))
      else
        -(γ * a * b * valueCoeff2 a b q r γ μ / (r + γ * b ^ 2 * valueCoeff2 a b q r γ μ)) := by
  rw [inwardTarget_def, nextValueCoeff_zero, inwardRate_zero]
  split_ifs <;> rw [neg_div]

/-- Coordinate `1` of `inwardTarget`. -/
@[simp, grind =]
theorem inwardTarget_one (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    inwardTarget a b q r γ μ 1 =
      if 0 ≤ a + b * μ 1 then
        -(γ * a * b * valueCoeff2 a b q r γ μ / (r + γ * b ^ 2 * valueCoeff2 a b q r γ μ))
      else
        -(γ * a * b * valueCoeff1 a b q r γ μ / (r + γ * b ^ 2 * valueCoeff1 a b q r γ μ)) := by
  rw [inwardTarget_def, nextValueCoeff_one, inwardRate_one]
  split_ifs <;> rw [neg_div]

/-- Riccati lower bound `riccatiCoeff a b q r γ ≤ nextValueCoeff a b q r γ μ i`. -/
theorem riccatiCoeff_le_nextValueCoeff {a b q r γ : ℝ} (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ : 0 < γ) {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) (i : Fin 2) :
    riccatiCoeff a b q r γ ≤ nextValueCoeff a b q r γ μ i := by
  have hP := riccatiCoeff_le_valueCoeff hb hq hr hγ ha0 ha1
  fin_cases i
  · change riccatiCoeff a b q r γ ≤ nextValueCoeff a b q r γ μ 0
    rw [nextValueCoeff_zero]; split_ifs <;> [exact hP.1; exact hP.2]
  · change riccatiCoeff a b q r γ ≤ nextValueCoeff a b q r γ μ 1
    rw [nextValueCoeff_one]; split_ifs <;> [exact hP.2; exact hP.1]

/-- Curvature lower bound `r + γ * b ^ 2 * P⋆ ≤ inwardRate a b q r γ μ i`. -/
theorem inwardRate_ge_riccati {a b q r γ : ℝ} (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ : 0 < γ) {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) (i : Fin 2) :
    r + γ * b ^ 2 * riccatiCoeff a b q r γ ≤ inwardRate a b q r γ μ i := by
  rw [inwardRate_def]
  have hP := riccatiCoeff_le_nextValueCoeff hb hq hr hγ ha0 ha1 i
  have hnn : 0 ≤ γ * b ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left hP hnn]

/-- Strict positivity of `inwardRate a b q r γ μ i` whenever `0 ≤ q`, `0 < r`, `0 ≤ γ`, and
`γ * (a + b * μ j) ^ 2 < 1`. -/
theorem inwardRate_pos {a b q r γ : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) (i : Fin 2) :
    0 < inwardRate a b q r γ μ i := by
  have hP := valueCoeff_nonneg hq hr.le hγ0 ha0 ha1
  have hnext : 0 ≤ nextValueCoeff a b q r γ μ i := by
    fin_cases i
    · change 0 ≤ nextValueCoeff a b q r γ μ 0
      rw [nextValueCoeff_zero]; split_ifs <;> [exact hP.1; exact hP.2]
    · change 0 ≤ nextValueCoeff a b q r γ μ 1
      rw [nextValueCoeff_one]; split_ifs <;> [exact hP.2; exact hP.1]
  rw [inwardRate_def]
  positivity

/-- Closed-loop factor at the inward target:
`a + b * inwardTarget a b q r γ μ i = a * r / inwardRate a b q r γ μ i` when
`inwardRate a b q r γ μ i ≠ 0`. -/
theorem add_mul_inwardTarget_eq {a b q r γ : ℝ} {μ : EuclideanSpace ℝ (Fin 2)} {i : Fin 2}
    (hR : inwardRate a b q r γ μ i ≠ 0) :
    a + b * inwardTarget a b q r γ μ i = a * r / inwardRate a b q r γ μ i := by
  rw [inwardTarget_def]
  have hdef : inwardRate a b q r γ μ i = r + γ * b ^ 2 * nextValueCoeff a b q r γ μ i :=
    inwardRate_def a b q r γ μ i
  field_simp [hR]
  rw [hdef]
  ring

/-- **Occupancy-gradient identity, coordinate `0` (Eq. `eq_occupancy_gradient`)**:
`g₀ = 2 * d₁(μ) * (r * μ 0 + γ * b * (a + b * μ 0) * P_{n(0)}(μ))`. -/
theorem policyGrad_apply_zero_eq_occupancy {a b q r γ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) :
    policyGrad a b q r γ σ₁Sq σ₂Sq μ 0 =
      2 * posOccupancyMoment a b γ ρ μ *
        (r * μ 0 + γ * b * (a + b * μ 0) * nextValueCoeff a b q r γ μ 0) := by
  have hvec := occupancyMomentVec_eq hρ hγ0 ha0 ha1
  set M_inv := (1 - γ • closedLoopTransitionMatrix a b μ)⁻¹
  have hd0 : posOccupancyMoment a b γ ρ μ = M_inv 0 0 * σ₁Sq + M_inv 1 0 * σ₂Sq := by
    have h0 := congrFun hvec 0
    simpa [M_inv, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  set v : Fin 2 → ℝ :=
    stageCostVecDeriv r μ 0 + γ • (transitionMatrixDeriv a b μ 0 *ᵥ valueCoeffVec a b q r γ μ)
  have hv0 : v 0 = 2 * (r * μ 0 + γ * b * (a + b * μ 0) * nextValueCoeff a b q r γ μ 0) := by
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stageCostVecDeriv, Matrix.cons_val_zero,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, transitionMatrixDeriv, Matrix.of_apply,
      valueCoeffVec_zero, valueCoeffVec_one, nextValueCoeff_zero]
    split_ifs with h0
    · rw [max_eq_right h0, max_eq_left (neg_nonpos.mpr h0)]; ring
    · have hlt : a + b * μ 0 < 0 := not_le.mp h0
      rw [max_eq_left hlt.le, max_eq_right (neg_nonneg.mpr hlt.le)]; ring
  have hv1 : v 1 = 0 := by
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stageCostVecDeriv, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two, transitionMatrixDeriv,
      Matrix.of_apply, zero_mul, mul_zero, add_zero]
  rw [policyGrad_apply_zero]
  change σ₁Sq * (M_inv *ᵥ v) 0 + σ₂Sq * (M_inv *ᵥ v) 1 = _
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1, mul_zero, add_zero]
  rw [hd0, hv0]
  ring

/-- **Occupancy-gradient identity, coordinate `1` (Eq. `eq_occupancy_gradient`)**:
`g₁ = 2 * d₂(μ) * (r * μ 1 + γ * b * (a + b * μ 1) * P_{n(1)}(μ))`. -/
theorem policyGrad_apply_one_eq_occupancy {a b q r γ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) :
    policyGrad a b q r γ σ₁Sq σ₂Sq μ 1 =
      2 * negOccupancyMoment a b γ ρ μ *
        (r * μ 1 + γ * b * (a + b * μ 1) * nextValueCoeff a b q r γ μ 1) := by
  have hvec := occupancyMomentVec_eq hρ hγ0 ha0 ha1
  set M_inv := (1 - γ • closedLoopTransitionMatrix a b μ)⁻¹
  have hd1 : negOccupancyMoment a b γ ρ μ = M_inv 0 1 * σ₁Sq + M_inv 1 1 * σ₂Sq := by
    have h1 := congrFun hvec 1
    simpa [M_inv, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  set v : Fin 2 → ℝ :=
    stageCostVecDeriv r μ 1 + γ • (transitionMatrixDeriv a b μ 1 *ᵥ valueCoeffVec a b q r γ μ)
  have hv0 : v 0 = 0 := by
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stageCostVecDeriv, Matrix.cons_val_zero,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, transitionMatrixDeriv, Matrix.of_apply, zero_mul,
      mul_zero, add_zero]
  have hv1 : v 1 = 2 * (r * μ 1 + γ * b * (a + b * μ 1) * nextValueCoeff a b q r γ μ 1) := by
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stageCostVecDeriv, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two, transitionMatrixDeriv,
      Matrix.of_apply, valueCoeffVec_zero, valueCoeffVec_one, nextValueCoeff_one]
    split_ifs with h1
    · rw [max_eq_right h1, max_eq_left (neg_nonpos.mpr h1)]; ring
    · have hlt : a + b * μ 1 < 0 := not_le.mp h1
      rw [max_eq_left hlt.le, max_eq_right (neg_nonneg.mpr hlt.le)]; ring
  rw [policyGrad_apply_one]
  change σ₁Sq * (M_inv *ᵥ v) 0 + σ₂Sq * (M_inv *ᵥ v) 1 = _
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv0, mul_zero, zero_add]
  rw [hd1, hv1]
  ring

/-- Unified coordinate occupancy-gradient identity (Eq. `eq_occupancy_gradient`):
`g_i = 2 * d_i(μ) * (r * μ i + γ * b * (a + b * μ i) * P_{n(i)}(μ))`. -/
theorem policyGrad_apply_eq_occupancy {a b q r γ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) (i : Fin 2) :
    policyGrad a b q r γ σ₁Sq σ₂Sq μ i =
      2 * occupancyMomentVec a b γ ρ μ i *
        (r * μ i + γ * b * (a + b * μ i) * nextValueCoeff a b q r γ μ i) := by
  fin_cases i
  · exact policyGrad_apply_zero_eq_occupancy hρ hγ0 ha0 ha1
  · exact policyGrad_apply_one_eq_occupancy hρ hγ0 ha0 ha1

private lemma linear_term_eq_inwardRate_mul_sub {a b q r γ : ℝ} {μ : EuclideanSpace ℝ (Fin 2)}
    {i : Fin 2} (hR : inwardRate a b q r γ μ i ≠ 0) :
    r * μ i + γ * b * (a + b * μ i) * nextValueCoeff a b q r γ μ i =
      inwardRate a b q r γ μ i * (μ i - inwardTarget a b q r γ μ i) := by
  rw [inwardTarget_def]
  have hdef : inwardRate a b q r γ μ i = r + γ * b ^ 2 * nextValueCoeff a b q r γ μ i :=
    inwardRate_def a b q r γ μ i
  field_simp [hR]
  rw [hdef]
  ring

/-- **Inward-target gradient factorization, coordinate `0` (Eq. `eq_occupancy_gradient`)**:
when `0 < inwardRate a b q r γ μ 0`,
`g₀ = 2 * d₁(μ) * R₀(μ) * (μ 0 - K̂₀(μ))`. -/
theorem policyGrad_apply_zero_eq_inwardTarget {a b q r γ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) (hR : 0 < inwardRate a b q r γ μ 0) :
    policyGrad a b q r γ σ₁Sq σ₂Sq μ 0 =
      2 * posOccupancyMoment a b γ ρ μ * inwardRate a b q r γ μ 0 *
        (μ 0 - inwardTarget a b q r γ μ 0) := by
  rw [policyGrad_apply_zero_eq_occupancy hρ hγ0 ha0 ha1,
    linear_term_eq_inwardRate_mul_sub hR.ne']
  ring

/-- **Inward-target gradient factorization, coordinate `1` (Eq. `eq_occupancy_gradient`)**:
when `0 < inwardRate a b q r γ μ 1`,
`g₁ = 2 * d₂(μ) * R₁(μ) * (μ 1 - K̂₁(μ))`. -/
theorem policyGrad_apply_one_eq_inwardTarget {a b q r γ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) (hR : 0 < inwardRate a b q r γ μ 1) :
    policyGrad a b q r γ σ₁Sq σ₂Sq μ 1 =
      2 * negOccupancyMoment a b γ ρ μ * inwardRate a b q r γ μ 1 *
        (μ 1 - inwardTarget a b q r γ μ 1) := by
  rw [policyGrad_apply_one_eq_occupancy hρ hγ0 ha0 ha1,
    linear_term_eq_inwardRate_mul_sub hR.ne']
  ring

/-- Unified inward-target gradient factorization (Eq. `eq_occupancy_gradient`):
when `0 < inwardRate a b q r γ μ i`,
`g_i = 2 * d_i(μ) * R_i(μ) * (μ i - K̂_i(μ))`. -/
theorem policyGrad_apply_eq_inwardTarget {a b q r γ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) (i : Fin 2) (hR : 0 < inwardRate a b q r γ μ i) :
    policyGrad a b q r γ σ₁Sq σ₂Sq μ i =
      2 * occupancyMomentVec a b γ ρ μ i * inwardRate a b q r γ μ i *
        (μ i - inwardTarget a b q r γ μ i) := by
  rw [policyGrad_apply_eq_occupancy hρ hγ0 ha0 ha1 i,
    linear_term_eq_inwardRate_mul_sub hR.ne']
  ring

/-- **Inward stability bound (Section 3, `section_policy_level`, line 344)**:
`|a + b * K̂_i(μ)| ≤ |a + b * K⋆|` whenever `b ≠ 0`, `q, r, γ > 0`, and
`γ * (a + b * μ j) ^ 2 < 1` for `j = 0, 1`. -/
theorem abs_add_mul_inwardTarget_le {a b q r γ : ℝ} (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ : 0 < γ) {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) (i : Fin 2) :
    |a + b * inwardTarget a b q r γ μ i| ≤ |a + b * optimalGain a b q r γ| := by
  have hPstar : 0 < riccatiCoeff a b q r γ := riccatiCoeff_pos (a := a) hb hq hr hγ
  have hRstar : 0 < r + γ * b ^ 2 * riccatiCoeff a b q r γ := by positivity
  have hRle : r + γ * b ^ 2 * riccatiCoeff a b q r γ ≤ inwardRate a b q r γ μ i :=
    inwardRate_ge_riccati hb hq hr hγ ha0 ha1 i
  have hRi : 0 < inwardRate a b q r γ μ i := lt_of_lt_of_le hRstar hRle
  rw [add_mul_inwardTarget_eq hRi.ne', add_mul_optimalGain_eq hb hq hr hγ,
    abs_div, abs_div, abs_mul, abs_of_pos hr, abs_of_pos hRi, abs_of_pos hRstar]
  exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg a) hr.le) hRstar hRle

end Papers.arxiv_2604_22138
