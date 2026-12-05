/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contador, Pedro Pérez-Aros, Emilio
   Vilches, "Sharp bounds for stochastic proximal and projection estimators via radial
   dominance", arXiv:2607.08670v2, https://arxiv.org/abs/2607.08670. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import Papers.arxiv_2607_08670.WeakConvexRate

import PaperLib.Analysis.FormalizedPaper.FejerMonotone
import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.MonotoneOperator.Perturbation
import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.MetricSpace.Contracting
import Papers.arxiv_2607_08670.PolyhedralAndRates

/-!
# Inexact Proximal-Gradient Iterations via Barycenter Approximation

Formalization of the exact and barycentric forward–backward operators, fixed-point optimality
equivalence, averagedness, and inexact proximal-gradient convergence (`\label{TeoConverAlg}`) from
Section 6.2 of Gonzalo Contador, Pedro Pérez-Aros, and Emilio Vilches, *Sharp bounds for
stochastic proximal and projection estimators via radial dominance* (`arXiv:2607.08670v2`,
`Rate.tex`, standard Lean axioms).

## Main declarations

- `Papers.arxiv_2607_08670.forwardBackwardOp`, `forwardBackwardOp_def`,
  `forwardBackwardOp_apply`, `barycentricFBStep`, `barycentricFBStep_def`,
  `barycentricFBStep_apply`, `barycentricFBIter`, `barycentricFBIter_def`,
  `barycentricFBIter_zero`, `barycentricFBIter_succ`.
- `Papers.arxiv_2607_08670.isFixedPt_forwardBackwardOp_iff_neg_mem_subdifferential`,
  `isFixedPt_forwardBackwardOp_iff_isMinOn`, `fixedPoints_forwardBackwardOp`.
- `Papers.arxiv_2607_08670.isCocoercive_of_convexOn_hasGradientAt`,
  `isAveraged_id_sub_smul_grad`, `lipschitzWith_one_id_sub_smul_grad`,
  `isAveraged_comp_of_isFirmlyNonexpansive`, `isAveraged_forwardBackwardOp`,
  `lipschitzWith_one_forwardBackwardOp`.
- `Papers.arxiv_2607_08670.norm_barycentricFBStep_sub_forwardBackwardOp_le`,
  `exists_isMinOn_and_tendsto_barycentricFBIter`.
- `Papers.arxiv_2607_08670.lipschitzWith_forwardBackwardOp_of_strongConvex`,
  `existsUnique_isMinOn_of_strongConvex`,
  `norm_barycentricFBStep_sub_forwardBackwardOp_le_of_strongConvex`,
  `norm_barycentricFBIter_sub_le_of_strongConvex`,
  `existsUnique_isMinOn_and_tendsto_barycentricFBIter_of_strongConvex`.

## Source correspondence

Anchored to `Rate.tex` (`arXiv:2607.08670v2`, Section 6.2,
lines 1377–1476):

- Exact and barycentric forward–backward operators, `Fix T = argmin(f + h)`, and averagedness
  (lines 1384–1403): `forwardBackwardOp`, `barycentricFBStep`, `barycentricFBIter`,
  `isFixedPt_forwardBackwardOp_iff_isMinOn`, `fixedPoints_forwardBackwardOp`,
  `isAveraged_id_sub_smul_grad`, `isAveraged_forwardBackwardOp`.
- `\label{TeoConverAlg}` (i) and (ii) (lines 1381–1476):
  `norm_barycentricFBStep_sub_forwardBackwardOp_le`,
  `exists_isMinOn_and_tendsto_barycentricFBIter`,
  `norm_barycentricFBIter_sub_le_of_strongConvex`,
  `existsUnique_isMinOn_and_tendsto_barycentricFBIter_of_strongConvex`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open PaperLib.Optimization.FirstOrder
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_08670

/-! ### Exact and Barycentric Forward–Backward Operators -/

section Operators

/-- Exact forward–backward proximal-gradient operator
`T(x) = proximalOp f ⟨lam, hlam.le⟩ (x - lam • gradH x)`. -/
@[expose] noncomputable def forwardBackwardOp {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (f : E → EReal) (gradH : E → E) (lam : ℝ) (hlam : 0 < lam) (x : E) : E :=
  VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ (x - lam • gradH x)

/-- Definitional unfolding of `forwardBackwardOp`. -/
theorem forwardBackwardOp_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (f : E → EReal) (gradH : E → E) (lam : ℝ) (hlam : 0 < lam) :
    forwardBackwardOp f gradH lam hlam =
      fun x ↦ VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ (x - lam • gradH x) :=
  rfl

/-- Pointwise evaluation of `forwardBackwardOp`. -/
@[simp, grind =]
theorem forwardBackwardOp_apply {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (f : E → EReal) (gradH : E → E) (lam : ℝ) (hlam : 0 < lam) (x : E) :
    forwardBackwardOp f gradH lam hlam x =
      VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ (x - lam • gradH x) :=
  rfl

/-- Single barycentric forward–backward step `m_δ(x - lam • gradH x; f)`. -/
@[expose] noncomputable def barycentricFBStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (f : E → EReal) (gradH : E → E) (δ lam : ℝ) (x : E) : E :=
  proxEstimator f δ lam (x - lam • gradH x)

/-- Definitional unfolding of `barycentricFBStep`. -/
theorem barycentricFBStep_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (f : E → EReal) (gradH : E → E) (δ lam : ℝ) :
    barycentricFBStep f gradH δ lam = fun x ↦ proxEstimator f δ lam (x - lam • gradH x) :=
  rfl

/-- Pointwise evaluation of `barycentricFBStep`. -/
@[simp, grind =]
theorem barycentricFBStep_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (f : E → EReal) (gradH : E → E) (δ lam : ℝ)
    (x : E) :
    barycentricFBStep f gradH δ lam x = proxEstimator f δ lam (x - lam • gradH x) :=
  rfl

/-- Barycentric forward–backward iterate sequence defined recursively by `x 0 = x₀` and
`x (k + 1) = barycentricFBStep f gradH (δ k) lam (x k)`. -/
noncomputable def barycentricFBIter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (f : E → EReal) (gradH : E → E) (δ : ℕ → ℝ)
    (lam : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => barycentricFBStep f gradH (δ k) lam (barycentricFBIter f gradH δ lam x₀ k)

/-- Recursive unfolding of `barycentricFBIter`. -/
theorem barycentricFBIter_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (f : E → EReal) (gradH : E → E) (δ : ℕ → ℝ)
    (lam : ℝ) (x₀ : E) (k : ℕ) :
    barycentricFBIter f gradH δ lam x₀ k =
      match k with
      | 0 => x₀
      | n + 1 => barycentricFBStep f gradH (δ n) lam (barycentricFBIter f gradH δ lam x₀ n) := by
  cases k <;> rfl

/-- Initial iterate of `barycentricFBIter`. -/
@[simp, grind =]
theorem barycentricFBIter_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (f : E → EReal) (gradH : E → E) (δ : ℕ → ℝ)
    (lam : ℝ) (x₀ : E) :
    barycentricFBIter f gradH δ lam x₀ 0 = x₀ := by
  rw [barycentricFBIter_def]

/-- Successor step of `barycentricFBIter`. -/
@[simp, grind =]
theorem barycentricFBIter_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (f : E → EReal) (gradH : E → E) (δ : ℕ → ℝ)
    (lam : ℝ) (x₀ : E) (k : ℕ) :
    barycentricFBIter f gradH δ lam x₀ (k + 1) =
      barycentricFBStep f gradH (δ k) lam (barycentricFBIter f gradH δ lam x₀ k) := by
  rw [barycentricFBIter_def]

end Operators

/-! ### Fixed-Point and Composite-Minimizer Equivalence -/

section FixedPoints

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Subdifferential characterization of fixed points of `forwardBackwardOp`: `T x = x` if and only
if `-gradH x ∈ subdifferential (innerₗ E) f x`. -/
theorem isFixedPt_forwardBackwardOp_iff_neg_mem_subdifferential {f : E → EReal} {gradH : E → E}
    {lam : ℝ} (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal 0 f) (hlam : 0 < lam) (x : E) :
    Function.IsFixedPt (forwardBackwardOp f gradH lam hlam) x ↔
      -gradH x ∈ TauCeti.subdifferential (innerₗ E) f x := by
  have hconv : Convex ℝ {q : E × ℝ | f q.1 ≤ q.2} := (isWeakConvexEReal_zero_iff f).mp hwc
  have hτ : (0 : ℝ≥0) < ⟨lam, hlam.le⟩ := hlam
  rw [Function.IsFixedPt, forwardBackwardOp_apply, eq_comm,
    VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hprop hconv hlsc hτ]
  have hsub : lam⁻¹ • ((x - lam • gradH x) - x) = -gradH x := by
    rw [sub_sub_cancel_left, smul_neg, inv_smul_smul₀ hlam.ne']
  change (lam⁻¹ • ((x - lam • gradH x) - x) ∈ TauCeti.subdifferential (innerₗ E) f x) ↔ _
  rw [hsub]

/-- Fixed-point optimality equivalence: for proper, lower semicontinuous, convex `f` and convex
differentiable `h` with gradient `gradH`, `x` is a fixed point of `forwardBackwardOp f gradH lam`
if and only if `x` minimizes `y ↦ f y + (h y : EReal)` over `E`. -/
theorem isFixedPt_forwardBackwardOp_iff_isMinOn {f : E → EReal} {h : E → ℝ} {gradH : E → E}
    {lam : ℝ} (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal 0 f) (hh : ConvexOn ℝ Set.univ h)
    (hg : ∀ z, HasGradientAt h (gradH z) z) (hlam : 0 < lam) (x : E) :
    Function.IsFixedPt (forwardBackwardOp f gradH lam hlam) x ↔
      IsMinOn (fun y ↦ f y + (h y : EReal)) Set.univ x := by
  rw [isFixedPt_forwardBackwardOp_iff_neg_mem_subdifferential hprop hlsc hwc hlam, isMinOn_univ_iff]
  have hconv : Convex ℝ {q : E × ℝ | f q.1 ≤ q.2} := (isWeakConvexEReal_zero_iff f).mp hwc
  have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ (fun z _ ↦ hg z)).mp hh
  constructor
  · intro hsub y
    have hfx_top : f x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hsub
    have hfx_bot : f x ≠ ⊥ := hprop.ne_bot x
    rcases eq_or_ne (f y) ⊤ with hfy_top | hfy_top
    · rw [hfy_top, EReal.top_add_coe]
      exact le_top
    · have hfy_bot : f y ≠ ⊥ := hprop.ne_bot y
      have hsub_y := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hsub hfy_top
      rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm] at hsub_y
      have htan_y := htan x (mem_univ x) y (mem_univ y)
      have hsum : (f x).toReal + h x ≤ (f y).toReal + h y := by linarith
      rw [← EReal.coe_toReal hfx_top hfx_bot, ← EReal.coe_toReal hfy_top hfy_bot,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hsum
  · intro hmin
    have hfx_top : f x ≠ ⊤ := by
      obtain ⟨z₀, hz₀⟩ := hprop.exists_ne_top
      have hz₀_add : f z₀ + (h z₀ : EReal) ≠ ⊤ := EReal.add_ne_top hz₀ (EReal.coe_ne_top _)
      intro htop
      apply hz₀_add
      exact top_unique ((htop ▸ hmin z₀).trans_eq' (EReal.top_add_coe (h x)).symm)
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hprop.ne_bot hfx_top]
    intro y hfy_top
    rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm]
    have hfderiv : HasFDerivAt h (innerSL ℝ (gradH x)) (x + (0 : ℝ) • (y - x)) := by
      rw [zero_smul, add_zero]
      exact hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg x)
    have haff : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hline_deriv : HasDerivAt (fun t : ℝ ↦ h (x + t • (y - x))) ⟪gradH x, y - x⟫ 0 := by
      have hc := hfderiv.comp_hasDerivAt 0 haff
      rw [innerSL_apply_apply] at hc
      exact hc
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (h (x + t • (y - x)) - h x))
        (𝓝[>] 0) (𝓝 ⟪gradH x, y - x⟫) := by
      simpa only [slope_def_module, zero_add, zero_smul, add_zero] using
        hline_deriv.tendsto_slope_zero_right
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        (f x).toReal - t⁻¹ • (h (x + t • (y - x)) - h x) ≤ (f y).toReal := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rcases ht with ⟨ht0, ht1⟩
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
      have hx_epi : (x, (f x).toReal) ∈ {q : E × ℝ | f q.1 ≤ (q.2 : EReal)} := by
        simp [EReal.coe_toReal hfx_top (hprop.ne_bot x)]
      have hy_epi : (y, (f y).toReal) ∈ {q : E × ℝ | f q.1 ≤ (q.2 : EReal)} := by
        simp [EReal.coe_toReal hfy_top (hprop.ne_bot y)]
      have hcomb := hconv hx_epi hy_epi h1t ht0.le (sub_add_cancel 1 t)
      have hpt_eq : (1 - t) • x + t • y = x + t • (y - x) := by module
      have hcomb' : f (x + t • (y - x)) ≤
          (((1 - t) * (f x).toReal + t * (f y).toReal : ℝ) : EReal) := by
        change f ((1 - t) • x + t • y) ≤
          (((1 - t) * (f x).toReal + t * (f y).toReal : ℝ) : EReal) at hcomb
        rwa [hpt_eq] at hcomb
      have hmin_t := hmin (x + t • (y - x))
      have hle_ereal : (((f x).toReal + h x : ℝ) : EReal) ≤
          ((((1 - t) * (f x).toReal + t * (f y).toReal) + h (x + t • (y - x)) : ℝ) : EReal) := by
        rw [EReal.coe_add, EReal.coe_toReal hfx_top (hprop.ne_bot x)]
        exact hmin_t.trans (by rw [EReal.coe_add]; exact add_le_add_left hcomb' _)
      have hle_real : (f x).toReal + h x ≤
          (1 - t) * (f x).toReal + t * (f y).toReal + h (x + t • (y - x)) :=
        EReal.coe_le_coe_iff.mp hle_ereal
      have hmul_t : t * ((f x).toReal - t⁻¹ * (h (x + t • (y - x)) - h x)) ≤ t * (f y).toReal := by
        calc t * ((f x).toReal - t⁻¹ * (h (x + t • (y - x)) - h x))
            = t * (f x).toReal - (t * t⁻¹) * (h (x + t • (y - x)) - h x) := by ring
          _ = t * (f x).toReal - (h (x + t • (y - x)) - h x) := by
              rw [mul_inv_cancel₀ ht0.ne', one_mul]
          _ ≤ t * (f y).toReal := by linarith
      simpa only [smul_eq_mul] using le_of_mul_le_mul_left hmul_t ht0
    have hlim : Tendsto (fun t : ℝ ↦ (f x).toReal - t⁻¹ • (h (x + t • (y - x)) - h x))
        (𝓝[>] 0) (𝓝 ((f x).toReal - ⟪gradH x, y - x⟫)) :=
      tendsto_const_nhds.sub hslope
    linarith [le_of_tendsto hlim hev]

/-- Set equality `Fix(T) = argmin(f + h)` for the forward–backward operator `T`. -/
theorem fixedPoints_forwardBackwardOp {f : E → EReal} {h : E → ℝ} {gradH : E → E} {lam : ℝ}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal 0 f) (hh : ConvexOn ℝ Set.univ h)
    (hg : ∀ z, HasGradientAt h (gradH z) z) (hlam : 0 < lam) :
    Function.fixedPoints (forwardBackwardOp f gradH lam hlam) =
      {x : E | IsMinOn (fun y ↦ f y + (h y : EReal)) Set.univ x} :=
  Set.ext fun x ↦ isFixedPt_forwardBackwardOp_iff_isMinOn hprop hlsc hwc hh hg hlam x

end FixedPoints

/-! ### Averagedness of the Forward Gradient Step and Forward–Backward Composition -/

section Averagedness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Composition of a firmly nonexpansive operator `P` with an `α`-averaged operator `S` is
`(1 / (2 - α))`-averaged. -/
theorem isAveraged_comp_of_isFirmlyNonexpansive {P S : E → E} {α : ℝ}
    (hP : IsFirmlyNonexpansive P) (hS : IsAveraged α S) :
    IsAveraged (1 / (2 - α)) (P ∘ S) := by
  obtain ⟨⟨hα0, hα1⟩, -⟩ := isAveraged_iff.mp hS
  set β : ℝ := 1 / (2 - α)
  have h2α : 0 < 2 - α := by linarith
  have hβ0 : 0 < β := div_pos one_pos h2α
  have hβ1 : β < 1 := (div_lt_one h2α).mpr (by linarith)
  rw [isAveraged_iff]
  refine ⟨⟨hβ0, hβ1⟩, fun x ↦ x - β⁻¹ • (x - P (S x)), ?_, fun x ↦ ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    set d : E := x - y
    set u : E := (x - S x) - (y - S y)
    set v : E := (S x - P (S x)) - (S y - P (S y))
    set w : E := (x - P (S x)) - (y - P (S y))
    have huv : u + v = w := by dsimp [u, v, w]; abel
    have hfirm := (isFirmlyNonexpansive_iff.mp hP) (S x) (S y)
    have havg := hS.norm_sub_sq_add_div_le x y
    have hquad_uv : (1 - α) * ‖w‖ ^ 2 ≤ (1 - α) / α * ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      have hnn : 0 ≤ ‖(1 - α) • u - α • v‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sub_pos.mpr hα1).le,
        Real.norm_of_nonneg hα0.le, mul_pow, mul_pow, real_inner_smul_left,
        real_inner_smul_right] at hnn
      have hw_sq : ‖w‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := by
        rw [← huv, norm_add_sq_real]
      have hmul_α : α * ((1 - α) * ‖w‖ ^ 2) ≤ (1 - α) * ‖u‖ ^ 2 + α * ‖v‖ ^ 2 := by
        rw [hw_sq]; linarith
      have hdiv := (le_div_iff₀' hα0).mpr hmul_α
      refine hdiv.trans_eq ?_
      field_simp [hα0.ne']
    have hT_ineq : ‖P (S x) - P (S y)‖ ^ 2 + (1 - α) * ‖w‖ ^ 2 ≤ ‖d‖ ^ 2 := by
      linarith
    set R : E → E := fun z ↦ z - β⁻¹ • (z - P (S z))
    have hR_diff : R x - R y = d - β⁻¹ • w := by dsimp only [R, d, w]; module
    have hbw : β • (β⁻¹ • w) = w := smul_inv_smul₀ hβ0.ne' w
    have hconv_id : (1 - β) • d + β • (R x - R y) = P (S x) - P (S y) := by
      rw [hR_diff, smul_sub β, hbw]
      dsimp only [d, w]
      module
    have hdR : d - (R x - R y) = β⁻¹ • w := by rw [hR_diff]; abel
    have hnorm_comb := norm_one_sub_smul_add_smul_sq β d (R x - R y)
    rw [hconv_id, hdR, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ0.le), mul_pow]
      at hnorm_comb
    have hβ_coeff : β * (1 - β) * ((β⁻¹) ^ 2 * ‖w‖ ^ 2) = (1 - α) * ‖w‖ ^ 2 := by
      have hbinv : β⁻¹ = 2 - α := by dsimp [β]; field_simp [h2α.ne']
      calc β * (1 - β) * ((β⁻¹) ^ 2 * ‖w‖ ^ 2)
          = (β * β⁻¹) * (β⁻¹ - β * β⁻¹) * ‖w‖ ^ 2 := by ring
        _ = (1 - α) * ‖w‖ ^ 2 := by rw [mul_inv_cancel₀ hβ0.ne', hbinv]; ring
    have hβ_R : β * ‖R x - R y‖ ^ 2 ≤ β * ‖d‖ ^ 2 := by linarith
    have hR_sq : ‖R x - R y‖ ^ 2 ≤ ‖d‖ ^ 2 := le_of_mul_le_mul_left hβ_R hβ0
    exact (abs_le_of_sq_le_sq' hR_sq (norm_nonneg _)).2
  · rw [Function.comp_apply, smul_sub, smul_inv_smul₀ hβ0.ne']
    module

variable [CompleteSpace E]

/-- Baillon–Haddad `(1 / L)`-cocoercivity of an `L`-Lipschitz gradient of a convex function. -/
theorem isCocoercive_of_convexOn_hasGradientAt {h : E → ℝ} {gradH : E → E} {L : ℝ}
    (hh : ConvexOn ℝ Set.univ h) (hg : ∀ x, HasGradientAt h (gradH x) x) (hL : 0 < L)
    (hLip : LipschitzWith ⟨L, hL.le⟩ gradH) :
    IsCocoercive (1 / L) gradH := by
  refine (baillon_haddad_isCocoercive_iff_of_hasGradientAt hL hg).mp ⟨hh, fun x y ↦ ?_⟩
  have hd : dist (gradH x) (gradH y) ≤ L * dist x y := hLip.dist_le_mul x y
  simpa only [dist_eq_norm] using hd

/-- For a convex function `h` with `L`-Lipschitz gradient (`0 < L`) and step size
`lam ∈ (0, 2 / L)`, the explicit gradient step `x ↦ x - lam • gradH x` is `(lam * L / 2)`-averaged.
-/
theorem isAveraged_id_sub_smul_grad {h : E → ℝ} {gradH : E → E} {L lam : ℝ}
    (hh : ConvexOn ℝ Set.univ h) (hg : ∀ x, HasGradientAt h (gradH x) x) (hL : 0 < L)
    (hLip : LipschitzWith ⟨L, hL.le⟩ gradH) (hlam0 : 0 < lam) (hlamL : lam < 2 / L) :
    IsAveraged (lam * L / 2) (fun x ↦ x - lam • gradH x) := by
  set α : ℝ := lam * L / 2
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by
    have hmul : lam * L < 2 := (lt_div_iff₀ hL).mp hlamL
    dsimp [α]; linarith
  rw [isAveraged_iff]
  refine ⟨⟨hα0, hα1⟩, fun x ↦ x - (2 / L) • gradH x, ?_, fun x ↦ ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hbh : ‖gradH x - gradH y‖ ^ 2 ≤ L * ⟪gradH x - gradH y, x - y⟫ :=
      baillon_haddad_of_hasGradientAt hh hg hLip y x
    have hsub : (x - (2 / L) • gradH x) - (y - (2 / L) • gradH y) =
        (x - y) - (2 / L) • (gradH x - gradH y) := by module
    have hsq : ‖(x - (2 / L) • gradH x) - (y - (2 / L) • gradH y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
        real_inner_smul_right, real_inner_comm]
      have hdiv : 0 ≤ 4 / L ^ 2 := by positivity
      have hprod : (4 / L ^ 2) * (‖gradH x - gradH y‖ ^ 2 - L * ⟪gradH x - gradH y, x - y⟫) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hdiv (by linarith)
      have hid : ‖x - y‖ ^ 2 - 2 * ((2 / L) * ⟪gradH x - gradH y, x - y⟫) +
          (2 / L) ^ 2 * ‖gradH x - gradH y‖ ^ 2 =
          ‖x - y‖ ^ 2 +
            (4 / L ^ 2) * (‖gradH x - gradH y‖ ^ 2 - L * ⟪gradH x - gradH y, x - y⟫) := by
        field_simp [hL.ne']; ring
      linarith
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
  · have hcoeff : α * (2 / L) = lam := by dsimp [α]; field_simp [hL.ne']
    rw [smul_sub, ← mul_smul, hcoeff]
    module

/-- Nonexpansiveness (`1`-Lipschitz continuity) of `x ↦ x - lam • gradH x` for `lam ∈ (0, 2 / L)`.
-/
theorem lipschitzWith_one_id_sub_smul_grad {h : E → ℝ} {gradH : E → E} {L lam : ℝ}
    (hh : ConvexOn ℝ Set.univ h) (hg : ∀ x, HasGradientAt h (gradH x) x) (hL : 0 < L)
    (hLip : LipschitzWith ⟨L, hL.le⟩ gradH) (hlam0 : 0 < lam) (hlamL : lam < 2 / L) :
    LipschitzWith 1 (fun x ↦ x - lam • gradH x) :=
  (isAveraged_id_sub_smul_grad hh hg hL hLip hlam0 hlamL).lipschitzWith_one

/-- Averagedness of `forwardBackwardOp f gradH lam hlam` with constant `2 / (4 - lam * L)` when `f`
is proper, lower semicontinuous, and convex, `h` is convex with `L`-Lipschitz gradient, and
`lam ∈ (0, 2 / L)`. -/
theorem isAveraged_forwardBackwardOp {f : E → EReal} {h : E → ℝ} {gradH : E → E}
    {L lam : ℝ} (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hwc : IsWeakConvexEReal 0 f) (hh : ConvexOn ℝ Set.univ h)
    (hg : ∀ x, HasGradientAt h (gradH x) x) (hL : 0 < L) (hLip : LipschitzWith ⟨L, hL.le⟩ gradH)
    (hlam0 : 0 < lam) (hlamL : lam < 2 / L) :
    IsAveraged (2 / (4 - lam * L)) (forwardBackwardOp f gradH lam hlam0) := by
  have hconv : Convex ℝ {q : E × ℝ | f q.1 ≤ q.2} := (isWeakConvexEReal_zero_iff f).mp hwc
  have hτ : (0 : ℝ≥0) < ⟨lam, hlam0.le⟩ := hlam0
  have hP := VariationalAnalysis.isFirmlyNonexpansive_proximalOp hprop hconv hlsc hτ
  have hS := isAveraged_id_sub_smul_grad hh hg hL hLip hlam0 hlamL
  have hcomp := isAveraged_comp_of_isFirmlyNonexpansive hP hS
  have hmul : lam * L < 2 := (lt_div_iff₀ hL).mp hlamL
  have hcoeff : 1 / (2 - lam * L / 2) = 2 / (4 - lam * L) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]
    ring
  rwa [hcoeff] at hcomp

/-- Nonexpansiveness (`1`-Lipschitz continuity) of `forwardBackwardOp f gradH lam hlam`. -/
theorem lipschitzWith_one_forwardBackwardOp {f : E → EReal} {h : E → ℝ}
    {gradH : E → E} {L lam : ℝ} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) (hwc : IsWeakConvexEReal 0 f) (hh : ConvexOn ℝ Set.univ h)
    (hg : ∀ x, HasGradientAt h (gradH x) x) (hL : 0 < L) (hLip : LipschitzWith ⟨L, hL.le⟩ gradH)
    (hlam0 : 0 < lam) (hlamL : lam < 2 / L) :
    LipschitzWith 1 (forwardBackwardOp f gradH lam hlam0) :=
  (isAveraged_forwardBackwardOp hprop hlsc hwc hh hg hL hLip hlam0 hlamL).lipschitzWith_one

end Averagedness

/-! ### Inexact Averaged Convergence under Summable Square-Root Temperatures -/

section InexactAveragedConvergence

private lemma exists_mem_and_tendsto_of_inexact_averaged {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ} {T : E → E}
    (hT : IsAveraged α T) (hfix : (Function.fixedPoints T).Nonempty) {x e : ℕ → E}
    (hstep : ∀ k, x (k + 1) = T (x k) + e k) (he_sum : Summable (fun k ↦ ‖e k‖)) :
    ∃ xStar ∈ Function.fixedPoints T, Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨⟨hα0, hα1⟩, -⟩ := isAveraged_iff.mp hT
  have hlip : LipschitzWith 1 T := hT.lipschitzWith_one
  have hqne : MonotoneOperator.IsQuasiNonexpansive T := hlip.isQuasiNonexpansive
  have hsqne : MonotoneOperator.IsStronglyQuasiNonexpansive ((1 - α) / α) T :=
    hT.isStronglyQuasiNonexpansive
  set c : ℝ := (1 - α) / α
  have hc_pos : 0 < c := div_pos (sub_pos.mpr hα1) hα0
  have hnorm_step : ∀ p ∈ Function.fixedPoints T, ∀ k,
      ‖x (k + 1) - p‖ ≤ ‖x k - p‖ + ‖e k‖ := fun p hp k ↦ by
    calc ‖x (k + 1) - p‖ = ‖(T (x k) - p) + e k‖ := by rw [hstep k]; congr 1; abel
      _ ≤ ‖T (x k) - p‖ + ‖e k‖ := norm_add_le _ _
      _ ≤ ‖x k - p‖ + ‖e k‖ := add_le_add_left (hqne (x k) p hp) _
  have hdist_lim : ∀ p ∈ Function.fixedPoints T,
      ∃ l ≥ 0, Tendsto (fun k ↦ ‖x k - p‖) atTop (𝓝 l) := fun p hp ↦
    (quasi_fejer_additive (u := fun k ↦ ‖x k - p‖) (b := fun _ ↦ 0) (ε := fun k ↦ ‖e k‖)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa only [sub_zero] using hnorm_step p hp k) he_sum).2.2
  obtain ⟨p₀, hp₀⟩ := hfix
  obtain ⟨M_raw, hM_raw⟩ := robbins_siegmund_bddAbove (u := fun k ↦ ‖x k - p₀‖) (α := fun _ ↦ 0)
    (b := fun _ ↦ 0) (ε := fun k ↦ ‖e k‖) (norm_nonneg _) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ ↦ norm_nonneg _) (fun k ↦ by simpa using hnorm_step p₀ hp₀ k) summable_zero he_sum
  set M₀ : ℝ := max 0 M_raw
  have hM₀ : ∀ k, ‖x k - p₀‖ ≤ M₀ := fun k ↦
    (hM_raw (mem_range_self k)).trans (le_max_right _ _)
  have he_sq_sum : Summable (fun k ↦ ‖e k‖ ^ 2) := by
    have he_lim : Tendsto (fun k ↦ ‖e k‖) atTop (𝓝 0) := he_sum.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp he_lim).2 1 zero_lt_one)
    refine (summable_nat_add_iff N).mp <|
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        ((summable_nat_add_iff N).mpr he_sum)
    have hle1 : ‖e (k + N)‖ ≤ 1 := (hN (k + N) (Nat.le_add_left N k)).le
    nlinarith [norm_nonneg (e (k + N))]
  have hres_sum : Summable (fun k ↦ c * ‖x k - T (x k)‖ ^ 2) := by
    have hrec_sq : ∀ k, ‖x (k + 1) - p₀‖ ^ 2 ≤
        ‖x k - p₀‖ ^ 2 - c * ‖x k - T (x k)‖ ^ 2 + (2 * M₀ * ‖e k‖ + ‖e k‖ ^ 2) := fun k ↦ by
      have hsq := (MonotoneOperator.isStronglyQuasiNonexpansive_iff.mp hsqne) (x k) p₀ hp₀
      have hTbd : ‖T (x k) - p₀‖ ≤ M₀ := (hqne (x k) p₀ hp₀).trans (hM₀ k)
      have hexp : ‖x (k + 1) - p₀‖ ^ 2 ≤
          ‖T (x k) - p₀‖ ^ 2 + 2 * ‖T (x k) - p₀‖ * ‖e k‖ + ‖e k‖ ^ 2 := by
        rw [hstep k, show T (x k) + e k - p₀ = (T (x k) - p₀) + e k by abel, norm_add_sq_real]
        linarith [real_inner_le_norm (T (x k) - p₀) (e k)]
      have hcross : 2 * ‖T (x k) - p₀‖ * ‖e k‖ ≤ 2 * M₀ * ‖e k‖ := by
        nlinarith [norm_nonneg (e k)]
      linarith
    exact (quasi_fejer_additive (u := fun k ↦ ‖x k - p₀‖ ^ 2)
      (b := fun k ↦ c * ‖x k - T (x k)‖ ^ 2) (ε := fun k ↦ 2 * M₀ * ‖e k‖ + ‖e k‖ ^ 2)
      (fun _ ↦ sq_nonneg _) (fun _ ↦ mul_nonneg hc_pos.le (sq_nonneg _))
      (fun _ ↦ by positivity) hrec_sq ((he_sum.mul_left (2 * M₀)).add he_sq_sum)).1
  have hres_sq_zero : Tendsto (fun k ↦ ‖x k - T (x k)‖ ^ 2) atTop (𝓝 0) := by
    simpa [inv_mul_cancel_left₀ hc_pos.ne'] using hres_sum.tendsto_atTop_zero.const_mul c⁻¹
  have hres_zero : Tendsto (fun k ↦ x k - T (x k)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hres_sq_zero
  have hK_cpt : IsCompact (Metric.closedBall p₀ M₀) := isCompact_closedBall p₀ M₀
  have hx_mem_ball : ∀ k, x k ∈ Metric.closedBall p₀ M₀ := fun k ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hM₀ k
  obtain ⟨xStar, -, φ₀, hφ₀, hlim₀⟩ := hK_cpt.tendsto_subseq hx_mem_ball
  have hcluster : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ z : E,
      Tendsto (x ∘ φ) atTop (𝓝 z) → z ∈ Function.fixedPoints T := fun φ hφ z hz ↦ by
    have hT_cont : Continuous T := hlip.continuous
    have hsub_lim : Tendsto (fun k ↦ x (φ k) - T (x (φ k))) atTop (𝓝 (z - T z)) :=
      hz.sub ((hT_cont.tendsto z).comp hz)
    have h0 : z - T z = 0 := tendsto_nhds_unique hsub_lim (hres_zero.comp hφ.tendsto_atTop)
    exact (sub_eq_zero.mp h0).symm
  have hxStar_mem : xStar ∈ Function.fixedPoints T := hcluster φ₀ hφ₀ xStar hlim₀
  obtain ⟨lStar, -, hlStar⟩ := hdist_lim xStar hxStar_mem
  have hlStar_zero : lStar = 0 := by
    have hnorm_sub : Tendsto (fun k ↦ ‖x (φ₀ k) - xStar‖) atTop (𝓝 0) := by
      simpa [sub_self] using (hlim₀.sub_const xStar).norm
    exact tendsto_nhds_unique (hlStar.comp hφ₀.tendsto_atTop) hnorm_sub
  rw [hlStar_zero] at hlStar
  exact ⟨xStar, hxStar_mem, tendsto_iff_norm_sub_tendsto_zero.mpr hlStar⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- One-step approximation bound between the barycentric forward–backward step and the exact
forward–backward operator for a proper, lower semicontinuous, convex potential `f` whose effective
domain has nonempty interior (`0 < δ`, `0 < lam`). -/
theorem norm_barycentricFBStep_sub_forwardBackwardOp_le [Nontrivial E] {f : E → EReal}
    (gradH : E → E) {δ lam : ℝ} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) (hwc : IsWeakConvexEReal 0 f)
    (hint : (interior {y : E | f y ≠ ⊤}).Nonempty) (hδ : 0 < δ) (hlam : 0 < lam) (x : E) :
    ‖barycentricFBStep f gradH δ lam x - forwardBackwardOp f gradH lam hlam x‖ ≤
      Real.sqrt (2 * lam * δ) *
        Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
  rw [barycentricFBStep_apply, forwardBackwardOp_apply]
  have h := norm_proxEstimator_sub_proximalOp_le_of_weakConvex hprop hlsc hwc hint hδ hlam
    (by simp : (0 : ℝ) * lam < 1) (x - lam • gradH x)
  have harg : 2 * δ / (lam⁻¹ - 0) = 2 * lam * δ := by
    rw [sub_zero, div_inv_eq_mul]
    ring
  rwa [harg] at h

/-- Convergence of the inexact barycentric forward–backward iteration to a minimizer of `f + h`
when `f` is proper, lower semicontinuous, and convex with `interior (dom f) ≠ ∅`, `h` is convex
with `L`-Lipschitz gradient, `lam ∈ (0, 2 / L)`, `argmin(f + h)` is nonempty, `0 < δ k`, and
`∑_k √(δ k) < ∞`. -/
theorem exists_isMinOn_and_tendsto_barycentricFBIter {f : E → EReal} {h : E → ℝ} {gradH : E → E}
    {L lam : ℝ} {δ : ℕ → ℝ} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) (hwc : IsWeakConvexEReal 0 f)
    (hint : (interior {y : E | f y ≠ ⊤}).Nonempty) (hh : ConvexOn ℝ Set.univ h)
    (hg : ∀ z, HasGradientAt h (gradH z) z) (hL : 0 < L) (hLip : LipschitzWith ⟨L, hL.le⟩ gradH)
    (hlam0 : 0 < lam) (hlamL : lam < 2 / L)
    (hmin : ∃ xMin : E, IsMinOn (fun y ↦ f y + (h y : EReal)) Set.univ xMin)
    (hδ_pos : ∀ k, 0 < δ k) (hδ_sum : Summable (fun k ↦ Real.sqrt (δ k))) (x₀ : E) :
    ∃ xStar : E,
      IsMinOn (fun y ↦ f y + (h y : EReal)) Set.univ xStar ∧
      Tendsto (barycentricFBIter f gradH δ lam x₀) atTop (𝓝 xStar) := by
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · obtain ⟨xMin, hxMin⟩ := hmin
    exact ⟨xMin, hxMin, tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _⟩
  · set T : E → E := forwardBackwardOp f gradH lam hlam0
    set x : ℕ → E := barycentricFBIter f gradH δ lam x₀
    set e : ℕ → E := fun k ↦ x (k + 1) - T (x k)
    have hT_avg : IsAveraged (2 / (4 - lam * L)) T :=
      isAveraged_forwardBackwardOp hprop hlsc hwc hh hg hL hLip hlam0 hlamL
    have hfix_eq :
        Function.fixedPoints T = {z : E | IsMinOn (fun y ↦ f y + (h y : EReal)) Set.univ z} :=
      fixedPoints_forwardBackwardOp hprop hlsc hwc hh hg hlam0
    have hfix_ne : (Function.fixedPoints T).Nonempty := hfix_eq ▸ hmin
    set c_lam : ℝ := Real.sqrt (2 * lam) *
      Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / 2) /
      Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)
    have he_bound : ∀ k, ‖e k‖ ≤ c_lam * Real.sqrt (δ k) := fun k ↦ by
      dsimp only [e, x, T]
      rw [barycentricFBIter_succ]
      refine (norm_barycentricFBStep_sub_forwardBackwardOp_le gradH hprop hlsc hwc hint
        (hδ_pos k) hlam0 (x k)).trans_eq ?_
      dsimp only [c_lam]
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * lam)]
      ring
    have he_sum : Summable (fun k ↦ ‖e k‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) he_bound (hδ_sum.mul_left c_lam)
    have hstep : ∀ k, x (k + 1) = T (x k) + e k := fun k ↦ by dsimp [e]; abel
    obtain ⟨xStar, hxStar_fix, hxStar_lim⟩ :=
      exists_mem_and_tendsto_of_inexact_averaged hT_avg hfix_ne hstep he_sum
    rw [hfix_eq] at hxStar_fix
    exact ⟨xStar, hxStar_fix, hxStar_lim⟩

end InexactAveragedConvergence

/-! ### Strongly Convex Contraction, Explicit Error Recursion, and Convergence -/

section StrongConvexConvergence

/-- Under `γ`-strong convexity of `f` (`0 < γ`) and `lam ∈ (0, 2 / L)`, the exact forward–backward
operator `forwardBackwardOp f gradH lam hlam0` is a `(1 / (1 + lam * γ))`-Lipschitz contraction. -/
theorem lipschitzWith_forwardBackwardOp_of_strongConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → EReal} {h : E → ℝ} {gradH : E → E}
    {γ L lam : ℝ} (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hγ : 0 < γ) (hsc : VariationalAnalysis.IsStronglyConvexWith γ f) (hh : ConvexOn ℝ Set.univ h)
    (hg : ∀ z, HasGradientAt h (gradH z) z) (hL : 0 < L) (hLip : LipschitzWith ⟨L, hL.le⟩ gradH)
    (hlam0 : 0 < lam) (hlamL : lam < 2 / L) :
    LipschitzWith ⟨1 / (1 + lam * γ), by positivity⟩
      (forwardBackwardOp f gradH lam hlam0) := by
  have hwc_neg : IsWeakConvexEReal (-γ) f := by
    rw [isWeakConvexEReal_def, neg_neg]
    exact hsc
  have hrho : (-γ) * lam < 1 := by nlinarith
  have hP := lipschitzWith_proximalOp_of_weakConvex hprop hlsc hwc_neg hlam0 hrho
  have hS := lipschitzWith_one_id_sub_smul_grad hh hg hL hLip hlam0 hlamL
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hdP : dist (VariationalAnalysis.proximalOp f ⟨lam, hlam0.le⟩ (x - lam • gradH x))
      (VariationalAnalysis.proximalOp f ⟨lam, hlam0.le⟩ (y - lam • gradH y)) ≤
      (1 - (-γ) * lam)⁻¹ * dist (x - lam • gradH x) (y - lam • gradH y) :=
    hP.dist_le_mul _ _
  have hdS : dist (x - lam • gradH x) (y - lam • gradH y) ≤ 1 * dist x y :=
    hS.dist_le_mul x y
  have hle := hdP.trans (mul_le_mul_of_nonneg_left (by linarith)
    (inv_nonneg.mpr (sub_pos.mpr hrho).le))
  refine hle.trans_eq ?_
  change (1 - (-γ) * lam)⁻¹ * dist x y = (1 / (1 + lam * γ)) * dist x y
  rw [one_div]
  congr 2
  ring

/-- Existence and uniqueness of the global minimizer of `f + h` when `f` is proper, lower
semicontinuous, and `γ`-strongly convex (`0 < γ`), and `h` is convex with `L`-Lipschitz gradient.
-/
theorem existsUnique_isMinOn_of_strongConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → EReal} {h : E → ℝ} {gradH : E → E}
    {γ L : ℝ} (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hγ : 0 < γ) (hsc : VariationalAnalysis.IsStronglyConvexWith γ f) (hh : ConvexOn ℝ Set.univ h)
    (hg : ∀ z, HasGradientAt h (gradH z) z) (hL : 0 < L) (hLip : LipschitzWith ⟨L, hL.le⟩ gradH) :
    ∃! xStar : E, IsMinOn (fun y ↦ f y + (h y : EReal)) Set.univ xStar := by
  set lam : ℝ := 1 / L
  have hlam0 : 0 < lam := div_pos one_pos hL
  have hlamL : lam < 2 / L := div_lt_div_of_pos_right one_lt_two hL
  have hwc_zero : IsWeakConvexEReal 0 f := by
    refine IsWeakConvexEReal.mono (ρ₁ := -γ) (ρ₂ := 0) (by linarith) ?_
    rw [isWeakConvexEReal_def, neg_neg]
    exact hsc
  set q_nn : ℝ≥0 := ⟨1 / (1 + lam * γ), by positivity⟩
  have hq_lt1 : q_nn < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    exact (div_lt_one (by positivity)).mpr (by nlinarith)
  set T : E → E := forwardBackwardOp f gradH lam hlam0
  have hcontr : ContractingWith q_nn T :=
    ⟨hq_lt1, lipschitzWith_forwardBackwardOp_of_strongConvex hprop hlsc hγ hsc hh hg hL hLip
      hlam0 hlamL⟩
  obtain ⟨xStar, hxStar_fix, -, -⟩ := hcontr.exists_fixedPoint (0 : E) (edist_ne_top 0 (T 0))
  have hiff : ∀ z : E, Function.IsFixedPt T z ↔
      IsMinOn (fun y ↦ f y + (h y : EReal)) Set.univ z :=
    isFixedPt_forwardBackwardOp_iff_isMinOn hprop hlsc hwc_zero hh hg hlam0
  refine ⟨xStar, (hiff xStar).mp hxStar_fix, fun y hy ↦ ?_⟩
  exact (hcontr.fixedPoint_unique ((hiff y).mpr hy)).trans
    (hcontr.fixedPoint_unique hxStar_fix).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Dimension-explicit one-step error bound `‖m_δ(x - λ ∇h(x); f) - T(x)‖ ≤ √(n δ / (γ + λ⁻¹))`
under `γ`-strong convexity of `f` (`0 < γ`, `0 < δ`, `0 < lam`). -/
theorem norm_barycentricFBStep_sub_forwardBackwardOp_le_of_strongConvex {f : E → EReal}
    (gradH : E → E) {γ δ lam : ℝ} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) (hγ : 0 < γ) (hsc : VariationalAnalysis.IsStronglyConvexWith γ f)
    (hint : (interior {y : E | f y ≠ ⊤}).Nonempty) (hδ : 0 < δ) (hlam : 0 < lam) (x : E) :
    ‖barycentricFBStep f gradH δ lam x - forwardBackwardOp f gradH lam hlam x‖ ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) * δ / (γ + lam⁻¹)) := by
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · rw [Subsingleton.elim (barycentricFBStep f gradH δ lam x)
      (forwardBackwardOp f gradH lam hlam x), sub_self, norm_zero]
    exact Real.sqrt_nonneg _
  · rw [barycentricFBStep_apply, forwardBackwardOp_apply]
    have hwc_neg : IsWeakConvexEReal (-γ) f := by
      rw [isWeakConvexEReal_def, neg_neg]
      exact hsc
    have hrho : (-γ) * lam < 1 := by nlinarith
    have hstep := norm_proxEstimator_sub_proximalOp_le_of_weakConvex hprop hlsc hwc_neg hint
      hδ hlam hrho (x - lam • gradH x)
    have hμ_eq : lam⁻¹ - (-γ) = γ + lam⁻¹ := by ring
    rw [hμ_eq] at hstep
    exact hstep.trans (sqrt_two_div_mul_Gamma_ratio_le
      (Nat.succ_le_of_lt Module.finrank_pos) hδ (by positivity : 0 < γ + lam⁻¹))

private lemma norm_barycentricFBIter_succ_sub_le_of_strongConvex {f : E → EReal} {h : E → ℝ}
    {gradH : E → E} {γ L lam : ℝ} {δ : ℕ → ℝ} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) (hγ : 0 < γ) (hsc : VariationalAnalysis.IsStronglyConvexWith γ f)
    (hint : (interior {y : E | f y ≠ ⊤}).Nonempty) (hh : ConvexOn ℝ Set.univ h)
    (hg : ∀ z, HasGradientAt h (gradH z) z) (hL : 0 < L) (hLip : LipschitzWith ⟨L, hL.le⟩ gradH)
    (hlam0 : 0 < lam) (hlamL : lam < 2 / L) (hδ_pos : ∀ k, 0 < δ k) {xStar : E}
    (hxStar : IsMinOn (fun y ↦ f y + (h y : EReal)) Set.univ xStar) (x₀ : E) (j : ℕ) :
    ‖barycentricFBIter f gradH δ lam x₀ (j + 1) - xStar‖ ≤
      (1 / (1 + lam * γ)) * ‖barycentricFBIter f gradH δ lam x₀ j - xStar‖ +
        Real.sqrt ((Module.finrank ℝ E : ℝ) * δ j / (γ + lam⁻¹)) := by
  have hwc_zero : IsWeakConvexEReal 0 f := by
    refine IsWeakConvexEReal.mono (ρ₁ := -γ) (ρ₂ := 0) (by linarith) ?_
    rw [isWeakConvexEReal_def, neg_neg]
    exact hsc
  have hT_fix : forwardBackwardOp f gradH lam hlam0 xStar = xStar :=
    (isFixedPt_forwardBackwardOp_iff_isMinOn hprop hlsc hwc_zero hh hg hlam0 xStar).mpr hxStar
  have hT_lip := lipschitzWith_forwardBackwardOp_of_strongConvex hprop hlsc hγ hsc hh hg hL hLip
    hlam0 hlamL
  set xj : E := barycentricFBIter f gradH δ lam x₀ j
  have hcontr : ‖forwardBackwardOp f gradH lam hlam0 xj - xStar‖ ≤
      (1 / (1 + lam * γ)) * ‖xj - xStar‖ := by
    have hd : dist (forwardBackwardOp f gradH lam hlam0 xj)
        (forwardBackwardOp f gradH lam hlam0 xStar) ≤
        (1 / (1 + lam * γ)) * dist xj xStar := hT_lip.dist_le_mul xj xStar
    simpa only [hT_fix, dist_eq_norm] using hd
  have herr := norm_barycentricFBStep_sub_forwardBackwardOp_le_of_strongConvex gradH hprop hlsc
    hγ hsc hint (hδ_pos j) hlam0 xj
  rw [barycentricFBIter_succ]
  change ‖barycentricFBStep f gradH (δ j) lam xj - xStar‖ ≤ _
  calc ‖barycentricFBStep f gradH (δ j) lam xj - xStar‖
      = ‖(forwardBackwardOp f gradH lam hlam0 xj - xStar) +
          (barycentricFBStep f gradH (δ j) lam xj - forwardBackwardOp f gradH lam hlam0 xj)‖ := by
        congr 1; abel
    _ ≤ ‖forwardBackwardOp f gradH lam hlam0 xj - xStar‖ +
          ‖barycentricFBStep f gradH (δ j) lam xj - forwardBackwardOp f gradH lam hlam0 xj‖ :=
        norm_add_le _ _
    _ ≤ (1 / (1 + lam * γ)) * ‖xj - xStar‖ +
          Real.sqrt ((Module.finrank ℝ E : ℝ) * δ j / (γ + lam⁻¹)) :=
        add_le_add hcontr herr

/-- Nonasymptotic unrolled error recursion for `barycentricFBIter` around the minimizer `xStar` of
`f + h` under `γ`-strong convexity of `f` (`0 < γ`, `lam ∈ (0, 2 / L)`, `0 < δ k`). -/
theorem norm_barycentricFBIter_sub_le_of_strongConvex {f : E → EReal} {h : E → ℝ} {gradH : E → E}
    {γ L lam : ℝ} {δ : ℕ → ℝ} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) (hγ : 0 < γ) (hsc : VariationalAnalysis.IsStronglyConvexWith γ f)
    (hint : (interior {y : E | f y ≠ ⊤}).Nonempty) (hh : ConvexOn ℝ Set.univ h)
    (hg : ∀ z, HasGradientAt h (gradH z) z) (hL : 0 < L) (hLip : LipschitzWith ⟨L, hL.le⟩ gradH)
    (hlam0 : 0 < lam) (hlamL : lam < 2 / L) (hδ_pos : ∀ k, 0 < δ k) {xStar : E}
    (hxStar : IsMinOn (fun y ↦ f y + (h y : EReal)) Set.univ xStar) (x₀ : E) (k : ℕ) :
    let q : ℝ := 1 / (1 + lam * γ)
    let ε : ℕ → ℝ := fun i ↦ Real.sqrt ((Module.finrank ℝ E : ℝ) * δ i / (γ + lam⁻¹))
    ‖barycentricFBIter f gradH δ lam x₀ k - xStar‖ ≤
      q ^ k * ‖x₀ - xStar‖ + ∑ i ∈ Finset.range k, q ^ (k - 1 - i) * ε i := by
  intro q ε
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  set x : ℕ → E := barycentricFBIter f gradH δ lam x₀
  induction k with
  | zero =>
    simp [x]
  | succ k ih =>
    have hone := norm_barycentricFBIter_succ_sub_le_of_strongConvex hprop hlsc hγ hsc hint hh hg
      hL hLip hlam0 hlamL hδ_pos hxStar x₀ k
    calc ‖x (k + 1) - xStar‖
        ≤ q * ‖x k - xStar‖ + ε k := hone
      _ ≤ q * (q ^ k * ‖x₀ - xStar‖ + ∑ i ∈ Finset.range k, q ^ (k - 1 - i) * ε i) + ε k :=
          add_le_add_left (mul_le_mul_of_nonneg_left ih hq0) (ε k)
      _ = q ^ (k + 1) * ‖x₀ - xStar‖ +
            ((∑ i ∈ Finset.range k, q * (q ^ (k - 1 - i) * ε i)) + ε k) := by
          rw [mul_add, Finset.mul_sum, ← mul_assoc, ← pow_succ']
          ring
      _ = q ^ (k + 1) * ‖x₀ - xStar‖ +
            ∑ i ∈ Finset.range (k + 1), q ^ (k + 1 - 1 - i) * ε i := by
          congr 1
          rw [Finset.sum_range_succ]
          have hsum_eq : (∑ i ∈ Finset.range k, q * (q ^ (k - 1 - i) * ε i)) =
              ∑ i ∈ Finset.range k, q ^ (k + 1 - 1 - i) * ε i := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi_lt : i < k := Finset.mem_range.mp hi
            rw [← mul_assoc, ← pow_succ', show k - 1 - i + 1 = k + 1 - 1 - i by omega]
          rw [hsum_eq, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]

/-- Strongly convex convergence and explicit error recursion: if `f` is proper, lower
semicontinuous, and `γ`-strongly convex (`0 < γ`) with `interior (dom f) ≠ ∅`, `h` is convex with
`L`-Lipschitz gradient, `lam ∈ (0, 2 / L)`, `0 < δ k`, and `δ k → 0`, then `f + h` admits a unique
minimizer `xStar`, `barycentricFBIter f gradH δ lam x₀` converges to `xStar`, and the explicit
nonasymptotic bound holds for every `k : ℕ`. -/
theorem existsUnique_isMinOn_and_tendsto_barycentricFBIter_of_strongConvex {f : E → EReal}
    {h : E → ℝ} {gradH : E → E} {γ L lam : ℝ} {δ : ℕ → ℝ}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hγ : 0 < γ) (hsc : VariationalAnalysis.IsStronglyConvexWith γ f)
    (hint : (interior {y : E | f y ≠ ⊤}).Nonempty) (hh : ConvexOn ℝ Set.univ h)
    (hg : ∀ z, HasGradientAt h (gradH z) z) (hL : 0 < L) (hLip : LipschitzWith ⟨L, hL.le⟩ gradH)
    (hlam0 : 0 < lam) (hlamL : lam < 2 / L) (hδ_pos : ∀ k, 0 < δ k)
    (hδ_lim : Tendsto δ atTop (𝓝 0)) (x₀ : E) :
    ∃ xStar : E,
      (∀ y : E, IsMinOn (fun z ↦ f z + (h z : EReal)) Set.univ y ↔ y = xStar) ∧
      Tendsto (barycentricFBIter f gradH δ lam x₀) atTop (𝓝 xStar) ∧
      ∀ k : ℕ,
        let q : ℝ := 1 / (1 + lam * γ)
        let ε : ℕ → ℝ := fun i ↦ Real.sqrt ((Module.finrank ℝ E : ℝ) * δ i / (γ + lam⁻¹))
        ‖barycentricFBIter f gradH δ lam x₀ k - xStar‖ ≤
          q ^ k * ‖x₀ - xStar‖ + ∑ i ∈ Finset.range k, q ^ (k - 1 - i) * ε i := by
  obtain ⟨xStar, hxStar, huniq⟩ :=
    existsUnique_isMinOn_of_strongConvex hprop hlsc hγ hsc hh hg hL hLip
  refine ⟨xStar, fun y ↦ ⟨fun hy ↦ huniq y hy, fun hy ↦ hy ▸ hxStar⟩, ?_, fun k ↦
    norm_barycentricFBIter_sub_le_of_strongConvex hprop hlsc hγ hsc hint hh hg hL hLip hlam0
      hlamL hδ_pos hxStar x₀ k⟩
  set q : ℝ := 1 / (1 + lam * γ)
  set ε : ℕ → ℝ := fun i ↦ Real.sqrt ((Module.finrank ℝ E : ℝ) * δ i / (γ + lam⁻¹))
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  have hrec : ∀ k, ‖barycentricFBIter f gradH δ lam x₀ (k + 1) - xStar‖ ≤
      q * ‖barycentricFBIter f gradH δ lam x₀ k - xStar‖ + 1 * ε k := fun k ↦ by
    rw [one_mul]
    exact norm_barycentricFBIter_succ_sub_le_of_strongConvex hprop hlsc hγ hsc hint hh hg hL
      hLip hlam0 hlamL hδ_pos hxStar x₀ k
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have harg_lim : Tendsto (fun i ↦ (Module.finrank ℝ E : ℝ) * δ i / (γ + lam⁻¹))
        atTop (𝓝 0) := by
      simpa using (hδ_lim.const_mul (Module.finrank ℝ E : ℝ)).div_const (γ + lam⁻¹)
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp harg_lim
  have hnorm_lim : Tendsto (fun k ↦ ‖barycentricFBIter f gradH δ lam x₀ k - xStar‖) atTop (𝓝 0) :=
    MonotoneOperator.tendsto_zero_of_le_mul_add_vanishing
      (fun _ ↦ norm_nonneg _) (fun _ ↦ Real.sqrt_nonneg _) hq0 hq1 zero_le_one hrec hε_lim
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim

end StrongConvexConvergence

end Papers.arxiv_2607_08670
