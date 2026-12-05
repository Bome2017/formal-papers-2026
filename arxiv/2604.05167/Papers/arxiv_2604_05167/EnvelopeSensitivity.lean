module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Shen, Hung-po Chao, Haihao Lu, Patrick
   Jaillet, "End-to-End Learning of Correlated Operating Reserve Requirements in
   Security-Constrained Economic Dispatch", arXiv:2604.05167, https://arxiv.org/abs/2604.05167.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2604_05167.Formulation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Sequences

/-!
# KKT/Envelope Sensitivity of the Robust Value Function

This module formalizes the Clarke variational-analytic framework and KKT/envelope sensitivity
theory for the robust dispatch value function in Lean with standard axioms:

1. **Clarke subdifferential gradient-limit bridge**: characterization of the Hilbert-space Clarke
   generalized gradient `VariationalAnalysis.clarkeGradSubdiff` in finite dimensions as the convex
   hull of sequential gradient limits at points of differentiability
   (`clarkeGradSubdiff_eq_convexHull_gradient_limits`).
2. **Support function smoothness and KKT/envelope sensitivity**: smooth support-function
   parameterization (`HasSupportSmoothness`), dual-weighted shape and radius sensitivity vectors
   (`envelopeShapeGrad`, `envelopeRadiusGrad`), local Lipschitz continuity of the robust value
   function (`locallyLipschitz_robustValue_prod`), Clarke generalized gradient inclusions and
   unique dual differentiability with respect to shape (`envelope_sensitivity_theta`) and radius
   (`envelope_sensitivity_rho`), joint Fréchet differentiability under dual uniqueness
   (`hasFDerivAt_robustValue_of_unique_dual`), and envelope derivative identification whenever
   the robust value function is differentiable (`hasFDerivAt_robustValue_of_differentiable`).

## Main declarations

- `Papers.arxiv_2604_05167.clarkeGradSubdiff_eq_convexHull_gradient_limits`
- `Papers.arxiv_2604_05167.HasSupportSmoothness`,
  `Papers.arxiv_2604_05167.envelopeShapeGrad`,
  `Papers.arxiv_2604_05167.envelopeRadiusGrad`,
  `Papers.arxiv_2604_05167.locallyLipschitz_robustValue_prod`,
  `Papers.arxiv_2604_05167.envelope_sensitivity_theta`,
  `Papers.arxiv_2604_05167.envelope_sensitivity_rho`,
  `Papers.arxiv_2604_05167.hasFDerivAt_robustValue_of_unique_dual`,
  `Papers.arxiv_2604_05167.hasFDerivAt_robustValue_of_differentiable`

## Source correspondence

- `Pre-print-2.tex`:
  - Appendix A: `clarkeGradSubdiff_eq_convexHull_gradient_limits`.
  - Section III.A and Appendix B: `HasSupportSmoothness`, `envelopeShapeGrad`,
    `envelopeRadiusGrad`, `locallyLipschitz_robustValue_prod`, `envelope_sensitivity_theta`,
    `envelope_sensitivity_rho`, `hasFDerivAt_robustValue_of_unique_dual`,
    `hasFDerivAt_robustValue_of_differentiable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_05167

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise

noncomputable section

/-! ### Section 1: Clarke Subdifferential Gradient-Limit Bridge -/

/-- In a finite-dimensional real inner product space, the Clarke generalized gradient of a locally
Lipschitz scalar function `h` at `x` equals the convex hull of limits of `gradient h (u k)` along
sequences `u k → x` of points where `h` is differentiable. -/
theorem clarkeGradSubdiff_eq_convexHull_gradient_limits
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {h : H → ℝ} {x : H} (hh : VariationalAnalysis.IsLocallyLipschitzAt h x) :
    VariationalAnalysis.clarkeGradSubdiff h x =
      convexHull ℝ {g : H | ∃ u : ℕ → H, Tendsto u atTop (𝓝 x) ∧
        (∀ k, DifferentiableAt ℝ h (u k)) ∧
        Tendsto (fun k ↦ gradient h (u k)) atTop (𝓝 g)} := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  let toDual := InnerProductSpace.toDual ℝ H
  have h_pre : VariationalAnalysis.clarkeGradSubdiff h x =
      toDual.symm '' VariationalAnalysis.clarkeJacobian h x := by
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_preimage_clarkeSubdiff,
      VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff hh]
    ext g; simp only [mem_preimage, mem_image]
    constructor
    · intro hg; refine ⟨innerSL ℝ g, hg, ?_⟩
      change toDual.symm (toDual g) = g; exact toDual.symm_apply_apply g
    · rintro ⟨ξ, hξ, rfl⟩
      have h_eq : innerSL ℝ (toDual.symm ξ) = ξ := by
        change toDual (toDual.symm ξ) = ξ; exact toDual.apply_symm_apply ξ
      rwa [h_eq]
  rw [h_pre, VariationalAnalysis.clarkeJacobian_def]
  change toDual.symm.toLinearEquiv.toLinearMap ''
      convexHull ℝ (VariationalAnalysis.bouligandJacobian h x) = _
  rw [LinearMap.image_convexHull]
  congr 1; ext g
  simp only [LinearEquiv.coe_coe, VariationalAnalysis.mem_bouligandJacobian_iff,
    mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨M, ⟨u, hux, hud, huf⟩, rfl⟩
    exact ⟨u, hux, hud, (toDual.symm.continuous.tendsto M).comp huf⟩
  · rintro ⟨u, hux, hud, hug⟩
    refine ⟨toDual g, ⟨u, hux, hud, ?_⟩, toDual.symm_apply_apply g⟩
    exact ((toDual.continuous.tendsto g).comp hug).congr fun k ↦ toDual_gradient

/-! ### Section 2: Support Function Smoothness and KKT/Envelope Sensitivity -/

/-- Smoothness of support functions with respect to the shape parameter: for every constraint
direction `w j` and every positive radius `ρ > 0`,
`θ ↦ Convex.supportFun (uncertaintySet (C θ) ρ) (w j)` is continuously differentiable on `Θ`. -/
def HasSupportSmoothness {d p m : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin p)))
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ j : Fin m, ∀ ρ : ℝ, 0 < ρ →
    ContDiffOn ℝ 1 (fun θ ↦ Convex.supportFun (uncertaintySet (C θ) ρ) (w j)) Θ

/-- Definitional characterization of `HasSupportSmoothness`. -/
theorem hasSupportSmoothness_def {d p m : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin p)))
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d)) :
    HasSupportSmoothness Θ C w ↔ ∀ j : Fin m, ∀ ρ : ℝ, 0 < ρ →
      ContDiffOn ℝ 1 (fun θ ↦ Convex.supportFun (uncertaintySet (C θ) ρ) (w j)) Θ := Iff.rfl

/-- Simp and grind characterization of `HasSupportSmoothness`. -/
@[simp, grind =]
theorem hasSupportSmoothness_iff {d p m : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} :
    HasSupportSmoothness Θ C w ↔ ∀ j : Fin m, ∀ ρ : ℝ, 0 < ρ →
      ContDiffOn ℝ 1 (fun θ ↦ Convex.supportFun (uncertaintySet (C θ) ρ) (w j)) Θ := Iff.rfl

/-- Dual-weighted shape sensitivity vector
`∑ j, μ j • ∇_θ Convex.supportFun (uncertaintySet (C θ) ρ) (w j)`. -/
def envelopeShapeGrad {d p m : ℕ} (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin p))
    (ρ : ℝ) (μ : Fin m → ℝ) : EuclideanSpace ℝ (Fin p) :=
  ∑ j : Fin m, μ j • gradient (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') ρ) (w j)) θ

/-- Definitional characterization of `envelopeShapeGrad`. -/
theorem envelopeShapeGrad_def {d p m : ℕ}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin p))
    (ρ : ℝ) (μ : Fin m → ℝ) :
    envelopeShapeGrad C w θ ρ μ = ∑ j : Fin m,
      μ j • gradient (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') ρ) (w j)) θ := rfl

/-- Evaluation lemma for `envelopeShapeGrad`. -/
@[simp, grind =]
theorem envelopeShapeGrad_apply {d p m : ℕ}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin p))
    (ρ : ℝ) (μ : Fin m → ℝ) :
    envelopeShapeGrad C w θ ρ μ = ∑ j : Fin m,
      μ j • gradient (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') ρ) (w j)) θ := rfl

/-- Dual-weighted radius sensitivity scalar
`∑ j, μ j * Convex.supportFun (uncertaintySet (C θ) 1) (w j)`. -/
def envelopeRadiusGrad {d p m : ℕ} (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin p)) (μ : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, μ j * Convex.supportFun (uncertaintySet (C θ) 1) (w j)

/-- Definitional characterization of `envelopeRadiusGrad`. -/
theorem envelopeRadiusGrad_def {d p m : ℕ}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin p)) (μ : Fin m → ℝ) :
    envelopeRadiusGrad C w θ μ =
      ∑ j : Fin m, μ j * Convex.supportFun (uncertaintySet (C θ) 1) (w j) := rfl

/-- Evaluation lemma for `envelopeRadiusGrad`. -/
@[simp, grind =]
theorem envelopeRadiusGrad_apply {d p m : ℕ}
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (w : Fin m → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin p)) (μ : Fin m → ℝ) :
    envelopeRadiusGrad C w θ μ =
      ∑ j : Fin m, μ j * Convex.supportFun (uncertaintySet (C θ) 1) (w j) := rfl

/-! #### General Parametric Envelope Sensitivity Engine -/

/-- Helper lemma: on a neighborhood of `z₀` where Slater's condition holds at `z₀` and each
support function is continuous at `z₀`, Slater's condition persists, the robust value is finite,
and dual optimizers are uniformly bounded. -/
private theorem parametric_slater_and_dual_bound
    {E : Type*} [TopologicalSpace E] {d n_x m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    (z₀ : E) (C_E : E → Set (EuclideanSpace ℝ (Fin d))) (ρ_E : E → ℝ) (hX : Convex ℝ X)
    (hf : Convex ℝ {p : EuclideanSpace ℝ (Fin n_x) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)})
    (ha : ∀ j, ConvexOn ℝ X (a j)) (hslater : HasSlaterCondition X f a w b (C_E z₀) (ρ_E z₀))
    (hcont : ∀ j : Fin m,
      ContinuousAt (fun z ↦ Convex.supportFun (uncertaintySet (C_E z) (ρ_E z)) (w j)) z₀) :
    ∃ (W : Set E) (B : Fin m → ℝ), W ∈ 𝓝 z₀ ∧ (∀ j, 0 ≤ B j) ∧
      (∀ z ∈ W, HasSlaterCondition X f a w b (C_E z) (ρ_E z)) ∧
      (∀ z ∈ W, (((robustValue X f a w b (C_E z) (ρ_E z)).toReal : EReal) =
        robustValue X f a w b (C_E z) (ρ_E z))) ∧
      (∀ z ∈ W, ∀ μ ∈ dualOptimizerSet X f a w b (C_E z) (ρ_E z),
        (∀ j, 0 ≤ μ j ∧ μ j ≤ B j) ∧
        lagrangeDual X f a w b (C_E z) (ρ_E z) μ =
          ((robustValue X f a w b (C_E z) (ρ_E z)).toReal : EReal)) := by
  classical
  obtain ⟨⟨M, hM⟩, xbar, hxbar_ri, hxbar_top, hxbar_strict⟩ := hslater
  obtain ⟨ybar, hybar⟩ : ∃ ybar : ℝ, f xbar = (ybar : WithTop ℝ) := by
    cases hfx : f xbar with | top => simp [hfx] at hxbar_top | coe y => exact ⟨y, rfl⟩
  let σ : E → Fin m → ℝ :=
    fun z j ↦ Convex.supportFun (uncertaintySet (C_E z) (ρ_E z)) (w j)
  let s : Fin m → ℝ := fun j ↦ b j - a j xbar - σ z₀ j
  have hs_pos : ∀ j, 0 < s j := fun j ↦ by dsimp only [s, σ]; linarith [hxbar_strict j]
  obtain ⟨W, hW_nhds, hW_slack⟩ := Filter.eventually_iff_exists_mem.1
    (eventually_all.2 fun j ↦ ((continuousAt_const.sub continuousAt_const).sub
      (hcont j)).eventually (Ioi_mem_nhds (half_lt_self (hs_pos j))))
  let B : Fin m → ℝ := fun j ↦ 2 * max 0 (ybar - M) / s j
  have hslater_W : ∀ z ∈ W, HasSlaterCondition X f a w b (C_E z) (ρ_E z) := fun z hz ↦
    ⟨⟨M, hM⟩, xbar, hxbar_ri, hxbar_top, fun j ↦ by
      have h1 := hW_slack z hz j; change s j / 2 < b j - a j xbar - σ z j at h1
      have h2 := half_pos (hs_pos j); linarith⟩
  have hval_W : ∀ z ∈ W, (((robustValue X f a w b (C_E z) (ρ_E z)).toReal : EReal) =
      robustValue X f a w b (C_E z) (ρ_E z)) := fun z hz ↦ by
    have hfin := (strong_duality_and_dual_attainment hX hf ha (hslater_W z hz)).1
    exact EReal.coe_toReal hfin.2.ne hfin.1.ne'
  refine ⟨W, B, hW_nhds,
    fun j ↦ div_nonneg (mul_nonneg zero_le_two (le_max_left 0 _)) (hs_pos j).le,
    hslater_W, hval_W, fun z hz μ hμ ↦ ⟨fun j ↦ ⟨hμ.1 j, ?_⟩, ?_⟩⟩
  · have h_M_le_zero : (M : EReal) ≤ lagrangeDual X f a w b (C_E z) (ρ_E z) 0 := by
      rw [lagrangeDual_eq_iInf]; refine le_iInf₂ fun x hx ↦ ?_
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, EReal.coe_zero, add_zero]
      exact (WithTop.toEReal_le_toEReal_iff.2 (hM x hx)).trans_eq' (WithTop.toEReal_coe M)
    have h_le_xbar : lagrangeDual X f a w b (C_E z) (ρ_E z) μ ≤
        ((ybar + ∑ k : Fin m, μ k * (a k xbar + σ z k - b k) : ℝ) : EReal) := by
      rw [lagrangeDual_eq_iInf]
      exact (iInf₂_le xbar (intrinsicInterior_subset hxbar_ri)).trans_eq
        (by rw [hybar, WithTop.toEReal_coe, ← EReal.coe_add])
    have h_real_le : M ≤ ybar + ∑ k : Fin m, μ k * (a k xbar + σ z k - b k) :=
      EReal.coe_le_coe_iff.1 ((h_M_le_zero.trans (hμ.2 0 fun _ ↦ le_rfl)).trans h_le_xbar)
    have h_sum_le : ∑ k : Fin m, μ k * (b k - a k xbar - σ z k) ≤ max 0 (ybar - M) := by
      have h_eq : ∑ k : Fin m, μ k * (b k - a k xbar - σ z k) =
          - ∑ k : Fin m, μ k * (a k xbar + σ z k - b k) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      linarith [le_max_right (0 : ℝ) (ybar - M)]
    have h_nonneg : ∀ k ∈ Finset.univ, 0 ≤ μ k * (b k - a k xbar - σ z k) := fun k _ ↦ by
      have h1 := hW_slack z hz k; change s k / 2 < b k - a k xbar - σ z k at h1
      have h2 := half_pos (hs_pos k); exact mul_nonneg (hμ.1 k) (by linarith)
    have h_single := Finset.single_le_sum h_nonneg (Finset.mem_univ j)
    have h_j : s j / 2 < b j - a j xbar - σ z j := hW_slack z hz j
    have h_mul := mul_le_mul_of_nonneg_left h_j.le (hμ.1 j)
    rw [le_div_iff₀ (hs_pos j)]; linarith
  · rw [(mem_dualOptimizerSet_iff_eq_iSup.1 hμ).2,
      (strong_duality_and_dual_attainment hX hf ha (hslater_W z hz)).2.2, hval_W z hz]

/-- Helper lemma: finite-real difference bound between two points in the Slater neighborhood. -/
private theorem parametric_value_diff_le
    {E : Type*} {d n_x m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    (C_E : E → Set (EuclideanSpace ℝ (Fin d))) (ρ_E : E → ℝ) {z₁ z₂ : E} {μ₁ : Fin m → ℝ}
    (hv₂ : (((robustValue X f a w b (C_E z₂) (ρ_E z₂)).toReal : EReal) =
      robustValue X f a w b (C_E z₂) (ρ_E z₂)))
    (hμ₁_nonneg : ∀ j, 0 ≤ μ₁ j)
    (h_dual₁ : lagrangeDual X f a w b (C_E z₁) (ρ_E z₁) μ₁ =
      ((robustValue X f a w b (C_E z₁) (ρ_E z₁)).toReal : EReal)) :
    (robustValue X f a w b (C_E z₁) (ρ_E z₁)).toReal -
        (robustValue X f a w b (C_E z₂) (ρ_E z₂)).toReal ≤
      ∑ j : Fin m, μ₁ j *
        (Convex.supportFun (uncertaintySet (C_E z₁) (ρ_E z₁)) (w j) -
          Convex.supportFun (uncertaintySet (C_E z₂) (ρ_E z₂)) (w j)) := by
  let v₁ := (robustValue X f a w b (C_E z₁) (ρ_E z₁)).toReal
  let v₂ := (robustValue X f a w b (C_E z₂) (ρ_E z₂)).toReal
  let c₁ : ℝ := ∑ j : Fin m,
    μ₁ j * (Convex.supportFun (uncertaintySet (C_E z₁) (ρ_E z₁)) (w j) - b j)
  let c₂ : ℝ := ∑ j : Fin m,
    μ₁ j * (Convex.supportFun (uncertaintySet (C_E z₂) (ρ_E z₂)) (w j) - b j)
  have h_ne_top : lagrangeDualBase X f a μ₁ ≠ ⊤ := fun htop ↦ EReal.coe_ne_top v₁
    (by rw [lagrangeDual_def, htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot c₁)] at h_dual₁
        exact h_dual₁.symm)
  have h_ne_bot : lagrangeDualBase X f a μ₁ ≠ ⊥ := fun hbot ↦ EReal.coe_ne_bot v₁
    (by rw [lagrangeDual_def, hbot, EReal.bot_add] at h_dual₁; exact h_dual₁.symm)
  let q₀ : ℝ := (lagrangeDualBase X f a μ₁).toReal
  have hq₀ : (q₀ : EReal) = lagrangeDualBase X f a μ₁ := EReal.coe_toReal h_ne_top h_ne_bot
  have hv₁_eq : v₁ = q₀ + c₁ := by
    rw [lagrangeDual_def, ← hq₀, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h_dual₁
    exact h_dual₁.symm
  have h_le_v₂ : q₀ + c₂ ≤ v₂ := by
    have h_w := (weak_duality X f a w b (C_E z₂) (ρ_E z₂) μ₁ hμ₁_nonneg).trans_eq hv₂.symm
    rw [lagrangeDual_def, ← hq₀, ← EReal.coe_add, EReal.coe_le_coe_iff] at h_w; exact h_w
  calc v₁ - v₂ ≤ c₁ - c₂ := by linarith
    _ = ∑ j : Fin m, μ₁ j *
          (Convex.supportFun (uncertaintySet (C_E z₁) (ρ_E z₁)) (w j) -
            Convex.supportFun (uncertaintySet (C_E z₂) (ρ_E z₂)) (w j)) := by
        simp only [c₁, c₂, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Helper lemma: one-sided Lipschitz bound from dual multiplier bounds. -/
private theorem parametric_value_sub_le_lip
    {E : Type*} [NormedAddCommGroup E] {d n_x m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    (C_E : E → Set (EuclideanSpace ℝ (Fin d))) (ρ_E : E → ℝ)
    {B K_pos : Fin m → ℝ} (hB : ∀ j, 0 ≤ B j) {z₁ z₂ : E} {μ₁ : Fin m → ℝ}
    (hv₂ : (((robustValue X f a w b (C_E z₂) (ρ_E z₂)).toReal : EReal) =
      robustValue X f a w b (C_E z₂) (ρ_E z₂)))
    (hμ₁_bd : ∀ j, 0 ≤ μ₁ j ∧ μ₁ j ≤ B j)
    (h_dual₁ : lagrangeDual X f a w b (C_E z₁) (ρ_E z₁) μ₁ =
      ((robustValue X f a w b (C_E z₁) (ρ_E z₁)).toReal : EReal))
    (hσ_lip : ∀ j, |Convex.supportFun (uncertaintySet (C_E z₁) (ρ_E z₁)) (w j) -
        Convex.supportFun (uncertaintySet (C_E z₂) (ρ_E z₂)) (w j)| ≤ K_pos j * ‖z₁ - z₂‖) :
    (robustValue X f a w b (C_E z₁) (ρ_E z₁)).toReal -
        (robustValue X f a w b (C_E z₂) (ρ_E z₂)).toReal ≤
      (∑ j : Fin m, B j * K_pos j) * ‖z₁ - z₂‖ := by
  calc (robustValue X f a w b (C_E z₁) (ρ_E z₁)).toReal -
        (robustValue X f a w b (C_E z₂) (ρ_E z₂)).toReal
      ≤ ∑ j : Fin m, μ₁ j *
          (Convex.supportFun (uncertaintySet (C_E z₁) (ρ_E z₁)) (w j) -
            Convex.supportFun (uncertaintySet (C_E z₂) (ρ_E z₂)) (w j)) :=
        parametric_value_diff_le C_E ρ_E hv₂ (fun j ↦ (hμ₁_bd j).1) h_dual₁
    _ ≤ ∑ j : Fin m, B j * (K_pos j * ‖z₁ - z₂‖) := Finset.sum_le_sum fun j _ ↦
        ((mul_le_mul_of_nonneg_left (le_abs_self _) (hμ₁_bd j).1).trans
          (mul_le_mul_of_nonneg_right (hμ₁_bd j).2 (abs_nonneg _))).trans
          (mul_le_mul_of_nonneg_left (hσ_lip j) (hB j))
    _ = (∑ j : Fin m, B j * K_pos j) * ‖z₁ - z₂‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Helper lemma: continuity of a dual-optimizer selector at a point with a unique dual
optimizer. -/
private theorem parametric_dual_tendsto_of_unique
    {E : Type*} [NormedAddCommGroup E] {d n_x m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    (C_E : E → Set (EuclideanSpace ℝ (Fin d))) (ρ_E : E → ℝ) {z₀ : E}
    {W : Set E} {B : Fin m → ℝ} (hW_nhds : W ∈ 𝓝 z₀)
    (hcont : ∀ j : Fin m,
      ContinuousAt (fun z ↦ Convex.supportFun (uncertaintySet (C_E z) (ρ_E z)) (w j)) z₀)
    (hv_cont : ContinuousAt
      (fun z ↦ (robustValue X f a w b (C_E z) (ρ_E z)).toReal) z₀)
    (hval_W : ∀ z ∈ W, (((robustValue X f a w b (C_E z) (ρ_E z)).toReal : EReal) =
      robustValue X f a w b (C_E z) (ρ_E z)))
    (hopt_W : ∀ z ∈ W, ∀ μ ∈ dualOptimizerSet X f a w b (C_E z) (ρ_E z),
      (∀ j, 0 ≤ μ j ∧ μ j ≤ B j) ∧
      lagrangeDual X f a w b (C_E z) (ρ_E z) μ =
        ((robustValue X f a w b (C_E z) (ρ_E z)).toReal : EReal))
    {μ : E → Fin m → ℝ}
    (hμ_mem : ∀ z ∈ W, μ z ∈ dualOptimizerSet X f a w b (C_E z) (ρ_E z))
    {μStar : Fin m → ℝ} (hμStar : μStar ∈ dualOptimizerSet X f a w b (C_E z₀) (ρ_E z₀))
    (huniq : Subsingleton (dualOptimizerSet X f a w b (C_E z₀) (ρ_E z₀))) :
    Tendsto μ (𝓝 z₀) (𝓝 μStar) := by
  let σ : E → Fin m → ℝ :=
    fun z j ↦ Convex.supportFun (uncertaintySet (C_E z) (ρ_E z)) (w j)
  let v : E → ℝ := fun z ↦ (robustValue X f a w b (C_E z) (ρ_E z)).toReal
  have hz₀_W : z₀ ∈ W := mem_of_mem_nhds hW_nhds
  rw [tendsto_iff_seq_tendsto]; intro u hu; by_contra hnot
  obtain ⟨U, hU_nhds, hU_freq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hnot
  obtain ⟨ψ, hψ_mono, hψ⟩ := extraction_of_frequently_atTop
    ((hU_freq.and_eventually (hu.eventually hW_nhds)).mono fun _ h ↦ h)
  obtain ⟨μ_tilde, hμ_tilde_box, η, hη_mono, hη_lim⟩ :=
    (isCompact_univ_pi fun j ↦ (isCompact_Icc : IsCompact (Set.Icc 0 (B j)))).tendsto_subseq
      (fun k j _ ↦ (hopt_W _ (hψ k).2 _ (hμ_mem _ (hψ k).2)).1 j)
  let w_seq : ℕ → E := fun k ↦ u (ψ (η k))
  let ν_seq : ℕ → Fin m → ℝ := fun k ↦ μ (w_seq k)
  have hw_lim : Tendsto w_seq atTop (𝓝 z₀) :=
    (hu.comp hψ_mono.tendsto_atTop).comp hη_mono.tendsto_atTop
  have hμ_tilde_opt : μ_tilde ∈ dualOptimizerSet X f a w b (C_E z₀) (ρ_E z₀) := by
    refine ⟨fun j ↦ (hμ_tilde_box j (mem_univ j)).1, fun ν hν ↦ ?_⟩
    refine ((weak_duality X f a w b (C_E z₀) (ρ_E z₀) ν hν).trans_eq
      (hval_W z₀ hz₀_W).symm).trans ?_
    rw [lagrangeDual_eq_iInf]; refine le_iInf₂ fun x hx ↦ ?_
    cases hfx : f x with
    | top => rw [WithTop.toEReal_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    | coe r =>
      rw [WithTop.toEReal_coe, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have h_le_k : ∀ k : ℕ,
          v (w_seq k) ≤ r + ∑ j : Fin m, ν_seq k j * (a j x + σ (w_seq k) j - b j) := fun k ↦
        EReal.coe_le_coe_iff.1 (by
          rw [← (hopt_W (w_seq k) (hψ (η k)).2 (ν_seq k) (hμ_mem (w_seq k) (hψ (η k)).2)).2,
            lagrangeDual_eq_iInf]
          exact (iInf₂_le x hx).trans_eq (by rw [hfx, WithTop.toEReal_coe, ← EReal.coe_add]))
      have h_sum_lim : ∀ s : Finset (Fin m),
          Tendsto (fun k ↦ ∑ j ∈ s, ν_seq k j * (a j x + σ (w_seq k) j - b j))
            atTop (𝓝 (∑ j ∈ s, μ_tilde j * (a j x + σ z₀ j - b j))) := by
        intro s; induction s using Finset.induction with
        | empty => simp
        | @insert j s hj ih =>
          simp_rw [Finset.sum_insert hj]
          exact (((continuous_apply j).tendsto μ_tilde |>.comp hη_lim).mul
            ((tendsto_const_nhds.add ((hcont j).tendsto.comp hw_lim)).sub
              tendsto_const_nhds)).add ih
      exact le_of_tendsto_of_tendsto (hv_cont.tendsto.comp hw_lim)
        (tendsto_const_nhds.add (h_sum_lim Finset.univ)) (.of_forall h_le_k)
  have h_eq_star : μ_tilde = μStar :=
    congrArg Subtype.val (Subsingleton.elim (⟨μ_tilde, hμ_tilde_opt⟩ :
      dualOptimizerSet X f a w b (C_E z₀) (ρ_E z₀)) ⟨μStar, hμStar⟩)
  rw [h_eq_star] at hη_lim
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hη_lim.eventually hU_nhds)
  exact (hψ (η N)).1 (hN N le_rfl)

/-- Helper lemma: general parametric envelope local Lipschitzness, Clarke subdifferential
inclusion, and Fréchet differentiability under unique dual optimizer. -/
private theorem parametric_envelope_engine
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d n_x m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    (z₀ : E) (C_E : E → Set (EuclideanSpace ℝ (Fin d))) (ρ_E : E → ℝ) (hX : Convex ℝ X)
    (hf : Convex ℝ {p : EuclideanSpace ℝ (Fin n_x) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)})
    (ha : ∀ j, ConvexOn ℝ X (a j)) (hslater : HasSlaterCondition X f a w b (C_E z₀) (ρ_E z₀))
    (hsmooth : ∀ j : Fin m,
      ContDiffAt ℝ 1 (fun z ↦ Convex.supportFun (uncertaintySet (C_E z) (ρ_E z)) (w j)) z₀) :
    VariationalAnalysis.IsLocallyLipschitzAt
      (fun z ↦ (robustValue X f a w b (C_E z) (ρ_E z)).toReal) z₀ ∧
    (∀ μStar ∈ dualOptimizerSet X f a w b (C_E z₀) (ρ_E z₀),
      (∑ j : Fin m, μStar j •
        fderiv ℝ (fun z ↦ Convex.supportFun (uncertaintySet (C_E z) (ρ_E z)) (w j)) z₀) ∈
        VariationalAnalysis.clarkeSubdiff
          (fun z ↦ (robustValue X f a w b (C_E z) (ρ_E z)).toReal) z₀) ∧
    (∀ μStar ∈ dualOptimizerSet X f a w b (C_E z₀) (ρ_E z₀),
      Subsingleton (dualOptimizerSet X f a w b (C_E z₀) (ρ_E z₀)) →
        HasFDerivAt (fun z ↦ (robustValue X f a w b (C_E z) (ρ_E z)).toReal)
          (∑ j : Fin m, μStar j •
            fderiv ℝ (fun z ↦ Convex.supportFun (uncertaintySet (C_E z) (ρ_E z)) (w j)) z₀)
          z₀) := by
  classical
  let σ : E → Fin m → ℝ :=
    fun z j ↦ Convex.supportFun (uncertaintySet (C_E z) (ρ_E z)) (w j)
  let v : E → ℝ := fun z ↦ (robustValue X f a w b (C_E z) (ρ_E z)).toReal
  have hcont : ∀ j, ContinuousAt (fun z ↦ σ z j) z₀ := fun j ↦ (hsmooth j).continuousAt
  obtain ⟨W, B, hW_nhds, hB_nonneg, hslater_W, hval_W, hopt_W⟩ :=
    parametric_slater_and_dual_bound z₀ C_E ρ_E hX hf ha hslater hcont
  have h_lip_j : ∀ j : Fin m, ∃ K : ℝ, ∃ U ∈ 𝓝 z₀,
      ∀ z₁ ∈ U, ∀ z₂ ∈ U, |σ z₁ j - σ z₂ j| ≤ K * ‖z₁ - z₂‖ := by
    intro j
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      (((hsmooth j).hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.bound zero_lt_one)
    let L := fderiv ℝ (fun z ↦ σ z j) z₀
    refine ⟨‖L‖ + 1, Metric.ball z₀ r, Metric.ball_mem_nhds z₀ hr, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    have hmem : (z₁, z₂) ∈ Metric.ball (z₀, z₀) r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.1 hz₁) (Metric.mem_ball.1 hz₂)
    have hbd : |σ z₁ j - σ z₂ j - L (z₁ - z₂)| ≤ ‖z₁ - z₂‖ := by
      simpa [one_mul, Real.norm_eq_abs] using hball hmem
    have h1 : |σ z₁ j - σ z₂ j| ≤ |σ z₁ j - σ z₂ j - L (z₁ - z₂)| + |L (z₁ - z₂)| := by
      simpa [sub_add_cancel] using abs_add_le (σ z₁ j - σ z₂ j - L (z₁ - z₂)) (L (z₁ - z₂))
    have h2 : |L (z₁ - z₂)| ≤ ‖L‖ * ‖z₁ - z₂‖ := by
      simpa [Real.norm_eq_abs] using L.le_opNorm (z₁ - z₂)
    linarith
  choose Kj Uj hUj_nhds hUj_lip using h_lip_j
  let K_pos : Fin m → ℝ := fun j ↦ max 0 (Kj j)
  have hv_lip : VariationalAnalysis.IsLocallyLipschitzAt v z₀ := by
    refine ⟨∑ j : Fin m, B j * K_pos j,
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB_nonneg j) (le_max_left 0 (Kj j)),
      W ∩ ⋂ j : Fin m, Uj j,
      Filter.inter_mem hW_nhds (Filter.iInter_mem.2 hUj_nhds), fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    obtain ⟨μ₁, hμ₁⟩ := (strong_duality_and_dual_attainment hX hf ha (hslater_W z₁ hz₁.1)).2.1
    obtain ⟨μ₂, hμ₂⟩ := (strong_duality_and_dual_attainment hX hf ha (hslater_W z₂ hz₂.1)).2.1
    obtain ⟨hμ₁_bd, hμ₁_eq⟩ := hopt_W z₁ hz₁.1 μ₁ hμ₁
    obtain ⟨hμ₂_bd, hμ₂_eq⟩ := hopt_W z₂ hz₂.1 μ₂ hμ₂
    have h_lip_pair : ∀ y₁ y₂, y₁ ∈ ⋂ j, Uj j → y₂ ∈ ⋂ j, Uj j →
        ∀ j, |σ y₁ j - σ y₂ j| ≤ K_pos j * ‖y₁ - y₂‖ := fun y₁ y₂ hy₁ hy₂ j ↦
      (hUj_lip j y₁ (mem_iInter.1 hy₁ j) y₂ (mem_iInter.1 hy₂ j)).trans
        (mul_le_mul_of_nonneg_right (le_max_right 0 (Kj j)) (norm_nonneg _))
    have h12 := parametric_value_sub_le_lip C_E ρ_E hB_nonneg (hval_W z₂ hz₂.1)
      hμ₁_bd hμ₁_eq (h_lip_pair z₁ z₂ hz₁.2 hz₂.2)
    have h21 := parametric_value_sub_le_lip C_E ρ_E hB_nonneg (hval_W z₁ hz₁.1)
      hμ₂_bd hμ₂_eq (h_lip_pair z₂ z₁ hz₂.2 hz₁.2)
    rw [norm_sub_rev z₂ z₁] at h21; exact abs_sub_le_iff.2 ⟨h12, h21⟩
  have hz₀_W : z₀ ∈ W := mem_of_mem_nhds hW_nhds
  refine ⟨hv_lip, fun μStar hμStar ↦ ?_, fun μStar hμStar huniq ↦ ?_⟩
  · intro d
    let L : E →L[ℝ] ℝ := ∑ j : Fin m, μStar j • fderiv ℝ (fun z ↦ σ z j) z₀
    let φ : E → ℝ := fun z ↦ ∑ j : Fin m, μStar j * σ z j
    have hφ_fderiv : HasFDerivAt φ L z₀ :=
      HasFDerivAt.fun_sum fun j _ ↦
        ((hsmooth j).differentiableAt one_ne_zero).hasFDerivAt.const_mul (μStar j)
    have h1 : HasFDerivAt φ L (z₀ + (0 : ℝ) • d) := by rw [zero_smul, add_zero]; exact hφ_fderiv
    have h2 : HasDerivAt (fun s : ℝ ↦ z₀ + s • d) d 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z₀
    let t : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    have ht_pos : ∀ k, 0 < t k := fun k ↦ inv_pos.2 (by positivity)
    have ht_tendsto_zero : Tendsto t atTop (𝓝 (0 : ℝ)) := by
      simpa [t, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h_slope_φ : Tendsto (fun k ↦ (φ (z₀ + t k • d) - φ z₀) / t k) atTop (𝓝 (L d)) :=
      ((hasDerivAt_iff_tendsto_slope.1 (h1.comp_hasDerivAt 0 h2)).comp
        (tendsto_nhdsWithin_iff.2 ⟨ht_tendsto_zero, .of_forall fun k ↦ (ht_pos k).ne'⟩)).congr
        fun k ↦ by simp [slope, smul_eq_mul, div_eq_inv_mul]
    have h_step_tendsto : Tendsto (fun k ↦ z₀ + t k • d) atTop (𝓝 z₀) := by
      simpa using (tendsto_const_nhds (x := z₀)).add (ht_tendsto_zero.smul tendsto_const_nhds)
    have h_ev_le : ∀ᶠ k in atTop,
        (((φ (z₀ + t k • d) - φ z₀) / t k : ℝ) : EReal) ≤
          (((v (z₀ + t k • d) - v z₀) / t k : ℝ) : EReal) := by
      filter_upwards [h_step_tendsto.eventually hW_nhds] with k hkW
      rw [EReal.coe_le_coe_iff]; refine div_le_div_of_nonneg_right ?_ (ht_pos k).le
      have hdiff := parametric_value_diff_le C_E ρ_E (hval_W _ hkW)
        hμStar.1 (hopt_W z₀ hz₀_W μStar hμStar).2
      have h_eq : ∑ j : Fin m, μStar j * (σ z₀ j - σ (z₀ + t k • d) j) =
          φ z₀ - φ (z₀ + t k • d) := by
        simp only [φ, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have h_coe_tendsto : Tendsto (fun r : ℝ ↦ (r : EReal)) (𝓝 (L d)) (𝓝 (L d : EReal)) :=
      (EReal.continuous_coe_iff.2 continuous_id).tendsto (L d)
    have h_limsup_le : (L d : EReal) ≤
        Filter.limsup (fun k ↦ (((v (z₀ + t k • d) - v z₀) / t k : ℝ) : EReal)) atTop := by
      rw [← (h_coe_tendsto.comp h_slope_φ).limsup_eq]; exact Filter.limsup_le_limsup h_ev_le
    refine h_limsup_le.trans ?_
    rw [VariationalAnalysis.clarkeDirDeriv_def, Filter.limsup_eq, Filter.limsup_eq]
    exact sInf_le_sInf fun _ ha ↦
      (tendsto_const_nhds.prodMk
        (tendsto_nhdsWithin_iff.2 ⟨ht_tendsto_zero, .of_forall ht_pos⟩)).eventually ha
  · let L : E →L[ℝ] ℝ := ∑ j : Fin m, μStar j • fderiv ℝ (fun z ↦ σ z j) z₀
    let φ : E → ℝ := fun z ↦ ∑ j : Fin m, μStar j * σ z j
    have hφ_fderiv : HasFDerivAt φ L z₀ :=
      HasFDerivAt.fun_sum fun j _ ↦
        ((hsmooth j).differentiableAt one_ne_zero).hasFDerivAt.const_mul (μStar j)
    let μ : E → Fin m → ℝ := fun z ↦
      if hz : z ∈ W then (strong_duality_and_dual_attainment hX hf ha (hslater_W z hz)).2.1.some
      else 0
    have hμ_mem : ∀ z ∈ W, μ z ∈ dualOptimizerSet X f a w b (C_E z) (ρ_E z) := fun z hz ↦ by
      simp only [μ, hz, ↓reduceDIte]
      exact (strong_duality_and_dual_attainment hX hf ha (hslater_W z hz)).2.1.some_mem
    have hμ_tendsto : Tendsto μ (𝓝 z₀) (𝓝 μStar) :=
      parametric_dual_tendsto_of_unique C_E ρ_E hW_nhds hcont hv_lip.continuousAt hval_W hopt_W
        hμ_mem hμStar huniq
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have h_bigO_j : ∀ j : Fin m, ∃ Cj > 0, ∀ᶠ y in 𝓝 z₀, |σ y j - σ z₀ j| ≤ Cj * ‖y - z₀‖ := by
      intro j
      obtain ⟨Cj, hCj⟩ := ((hsmooth j).differentiableAt one_ne_zero).isBigO_sub.bound
      refine ⟨max 1 Cj, lt_of_lt_of_le zero_lt_one (le_max_left 1 Cj), ?_⟩
      filter_upwards [hCj] with y hy; rw [Real.norm_eq_abs] at hy
      exact hy.trans (mul_le_mul_of_nonneg_right (le_max_right 1 Cj) (norm_nonneg _))
    choose Cj hCj_pos hCj_ev using h_bigO_j
    let M_sum : ℝ := ∑ j : Fin m, Cj j
    let M_pos : ℝ := M_sum + 1
    have hM_sum_nonneg : 0 ≤ M_sum := Finset.sum_nonneg fun j _ ↦ (hCj_pos j).le
    have hM_pos : 0 < M_pos := by linarith
    have hφ_ev : ∀ᶠ y in 𝓝 z₀, |φ y - φ z₀ - L (y - z₀)| ≤ (ε / 2) * ‖y - z₀‖ := by
      filter_upwards [(hasFDerivAt_iff_isLittleO.1 hφ_fderiv).bound (half_pos hε)] with y hy
      simpa [Real.norm_eq_abs] using hy
    have hμ_ev : ∀ j : Fin m, ∀ᶠ y in 𝓝 z₀, |μ y j - μStar j| ≤ (ε / 2) / M_pos := fun j ↦
      (Metric.tendsto_nhds.1 ((continuous_apply j).tendsto μStar |>.comp hμ_tendsto)
        ((ε / 2) / M_pos) (div_pos (half_pos hε) hM_pos)).mono fun y hy ↦
        (Real.dist_eq _ _ ▸ hy).le
    filter_upwards [hW_nhds, hφ_ev, eventually_all.2 hCj_ev, eventually_all.2 hμ_ev] with
      y hyW hyφ hyC hyμ
    obtain ⟨hμy_bd, hμy_eq⟩ := hopt_W y hyW (μ y) (hμ_mem y hyW)
    have h_low : φ y - φ z₀ ≤ v y - v z₀ := by
      have hdiff := parametric_value_diff_le C_E ρ_E (hval_W y hyW)
        hμStar.1 (hopt_W z₀ hz₀_W μStar hμStar).2
      have h_eq : ∑ j : Fin m, μStar j * (σ z₀ j - σ y j) = φ z₀ - φ y := by
        simp only [φ, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have h_high : v y - v z₀ ≤
        (φ y - φ z₀) + ∑ j : Fin m, (μ y j - μStar j) * (σ y j - σ z₀ j) := by
      have hdiff := parametric_value_diff_le C_E ρ_E (hval_W z₀ hz₀_W)
        (fun j ↦ (hμy_bd j).1) hμy_eq
      have h_eq : ∑ j : Fin m, μ y j * (σ y j - σ z₀ j) =
          (φ y - φ z₀) + ∑ j : Fin m, (μ y j - μStar j) * (σ y j - σ z₀ j) := by
        dsimp only [φ]; rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have h_err_sum : |∑ j : Fin m, (μ y j - μStar j) * (σ y j - σ z₀ j)| ≤
        (ε / 2) * ‖y - z₀‖ :=
      calc |∑ j : Fin m, (μ y j - μStar j) * (σ y j - σ z₀ j)|
          ≤ ∑ j : Fin m, |(μ y j - μStar j) * (σ y j - σ z₀ j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin m, |μ y j - μStar j| * |σ y j - σ z₀ j| :=
          Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ ∑ j : Fin m, ((ε / 2) / M_pos) * (Cj j * ‖y - z₀‖) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul (hyμ j) (hyC j) (abs_nonneg _) (div_nonneg (half_pos hε).le hM_pos.le)
        _ = ((ε / 2) * (M_sum / M_pos)) * ‖y - z₀‖ := by
          simp only [M_sum, ← Finset.mul_sum, ← Finset.sum_mul]; ring
        _ ≤ ((ε / 2) * 1) * ‖y - z₀‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((div_le_one hM_pos).2 (by linarith)) (half_pos hε).le) (norm_nonneg _)
        _ = (ε / 2) * ‖y - z₀‖ := by ring
    rw [Real.norm_eq_abs, abs_le]
    have h_abs1 := abs_le.1 hyφ; have h_abs2 := abs_le.1 h_err_sum
    constructor <;> linarith

/-- Helper lemma: inner-product-space specialization of the parametric envelope engine. -/
private theorem parametric_envelope_inner
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {d n_x m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    (z₀ : H) (C_H : H → Set (EuclideanSpace ℝ (Fin d))) (ρ_H : H → ℝ) (hX : Convex ℝ X)
    (hf : Convex ℝ {p : EuclideanSpace ℝ (Fin n_x) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)})
    (ha : ∀ j, ConvexOn ℝ X (a j)) (hslater : HasSlaterCondition X f a w b (C_H z₀) (ρ_H z₀))
    (hsmooth : ∀ j : Fin m,
      ContDiffAt ℝ 1 (fun z ↦ Convex.supportFun (uncertaintySet (C_H z) (ρ_H z)) (w j)) z₀)
    {μStar : Fin m → ℝ} (hμ : μStar ∈ dualOptimizerSet X f a w b (C_H z₀) (ρ_H z₀)) :
    let v : H → ℝ := fun z ↦ (robustValue X f a w b (C_H z) (ρ_H z)).toReal
    let g : H := ∑ j : Fin m, μStar j •
      gradient (fun z ↦ Convex.supportFun (uncertaintySet (C_H z) (ρ_H z)) (w j)) z₀
    g ∈ VariationalAnalysis.clarkeGradSubdiff v z₀ ∧
      (Subsingleton (dualOptimizerSet X f a w b (C_H z₀) (ρ_H z₀)) → HasGradientAt v g z₀) := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  obtain ⟨_, hclarke, hfderiv⟩ := parametric_envelope_engine z₀ C_H ρ_H hX hf ha hslater hsmooth
  let g : H := ∑ j : Fin m, μStar j •
    gradient (fun z ↦ Convex.supportFun (uncertaintySet (C_H z) (ρ_H z)) (w j)) z₀
  let L : H →L[ℝ] ℝ := ∑ j : Fin m, μStar j •
    fderiv ℝ (fun z ↦ Convex.supportFun (uncertaintySet (C_H z) (ρ_H z)) (w j)) z₀
  have hL_eq : innerSL ℝ g = L := by
    simp only [g, L, map_sum, map_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by congr 1; exact toDual_gradient
  refine ⟨?_, fun huniq ↦ ?_⟩
  · rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff, hL_eq]; exact hclarke μStar hμ
  · rw [hasGradientAt_iff_hasFDerivAt]; change HasFDerivAt _ (innerSL ℝ g) z₀
    rw [hL_eq]; exact hfderiv μStar hμ huniq

/-- Helper lemma: joint support function
`q ↦ Convex.supportFun (uncertaintySet (C q.1) q.2) (w j)` is `C^1` at `(θ, ρ)` whenever
`θ ∈ interior Θ`, `C` is an origin convex body on `Θ`, `0 < ρ`, and
`HasSupportSmoothness Θ C w`. -/
private theorem contDiffAt_supportFun_prod {d p m : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {θ : EuclideanSpace ℝ (Fin p)} {ρ : ℝ}
    (hθ : θ ∈ interior Θ) (hC : ∀ θ' ∈ Θ, Convex.IsOriginConvexBody (C θ')) (hρ : 0 < ρ)
    (hsmooth : HasSupportSmoothness Θ C w) (j : Fin m) :
    ContDiffAt ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
      Convex.supportFun (uncertaintySet (C q.1) q.2) (w j)) (θ, ρ) := by
  let s₁ : EuclideanSpace ℝ (Fin p) → ℝ :=
    fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') 1) (w j)
  have hs₁_cd : ContDiffAt ℝ 1 s₁ θ :=
    (hsmooth j 1 zero_lt_one).contDiffAt (mem_interior_iff_mem_nhds.1 hθ)
  have h_nhds : (Θ ×ˢ Set.Ioi (0 : ℝ)) ∈ 𝓝 (θ, ρ) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (mem_interior_iff_mem_nhds.1 hθ) (isOpen_Ioi.mem_nhds hρ)
  refine (contDiffAt_snd.mul (hs₁_cd.comp (θ, ρ) contDiffAt_fst)).congr_of_eventuallyEq ?_
  filter_upwards [h_nhds] with q ⟨hq1, hq2⟩
  rw [supportFun_uncertaintySet_eq_mul (hC q.1 hq1) hq2 (w j)]
  dsimp only [s₁, Function.comp_apply]
  rw [supportFun_uncertaintySet_eq_mul (hC q.1 hq1) zero_lt_one (w j), one_mul]

/-- Helper lemma: exact joint Fréchet derivative of the support function at `(θ, ρ)`. -/
private theorem hasFDerivAt_supportFun_prod {d p m : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {θ : EuclideanSpace ℝ (Fin p)} {ρ : ℝ}
    (hθ : θ ∈ interior Θ) (hC : ∀ θ' ∈ Θ, Convex.IsOriginConvexBody (C θ')) (hρ : 0 < ρ)
    (hsmooth : HasSupportSmoothness Θ C w) (j : Fin m) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
        Convex.supportFun (uncertaintySet (C q.1) q.2) (w j))
      ((innerSL ℝ (gradient (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') ρ) (w j)) θ)).coprod
        (Convex.supportFun (uncertaintySet (C θ) 1) (w j) • ContinuousLinearMap.id ℝ ℝ))
      (θ, ρ) := by
  let s₁ : EuclideanSpace ℝ (Fin p) → ℝ :=
    fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') 1) (w j)
  have hs₁_fd : HasFDerivAt s₁ (fderiv ℝ s₁ θ) θ :=
    (((hsmooth j 1 zero_lt_one).contDiffAt (mem_interior_iff_mem_nhds.1 hθ)).differentiableAt
      one_ne_zero).hasFDerivAt
  have h_nhds : (Θ ×ˢ Set.Ioi (0 : ℝ)) ∈ 𝓝 (θ, ρ) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (mem_interior_iff_mem_nhds.1 hθ) (isOpen_Ioi.mem_nhds hρ)
  have h_ev : (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
        Convex.supportFun (uncertaintySet (C q.1) q.2) (w j)) =ᶠ[𝓝 (θ, ρ)]
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ q.2 * s₁ q.1) := by
    filter_upwards [h_nhds] with q ⟨hq1, hq2⟩
    rw [supportFun_uncertaintySet_eq_mul (hC q.1 hq1) hq2 (w j)]
    dsimp only [s₁]; rw [supportFun_uncertaintySet_eq_mul (hC q.1 hq1) zero_lt_one (w j), one_mul]
  have h_ev_th : (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') ρ) (w j)) =ᶠ[𝓝 θ]
      (fun θ' ↦ ρ * s₁ θ') := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hθ] with θ' hθ'
    rw [supportFun_uncertaintySet_eq_mul (hC θ' hθ') hρ (w j)]
    dsimp only [s₁]; rw [supportFun_uncertaintySet_eq_mul (hC θ' hθ') zero_lt_one (w j), one_mul]
  have hprod_fd :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin p)) (F := ℝ) (p := (θ, ρ))).mul
      (hs₁_fd.comp (θ, ρ)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin p)) (F := ℝ) (p := (θ, ρ))))
  refine (hprod_fd.congr_of_eventuallyEq h_ev).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dθ, dr⟩ ↦ ?_
  have h_theta_eq :
      inner ℝ (gradient (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') ρ) (w j)) θ) dθ =
      ρ * fderiv ℝ s₁ θ dθ := by
    rw [inner_gradient_left, h_ev_th.fderiv_eq, (hs₁_fd.const_mul ρ).fderiv, smul_apply,
      smul_eq_mul]
  rw [add_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply]
  change ρ * fderiv ℝ s₁ θ dθ + s₁ θ * dr =
    inner ℝ (gradient (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') ρ) (w j)) θ) dθ +
      s₁ θ * dr
  rw [h_theta_eq]

/-- Helper lemma: joint Fréchet derivative of the dual-weighted support sum at `(θ, ρ)`. -/
private theorem hasFDerivAt_dual_weighted_support {d p m : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {θ : EuclideanSpace ℝ (Fin p)} {ρ : ℝ}
    (μStar : Fin m → ℝ) (hθ : θ ∈ interior Θ)
    (hC : ∀ θ' ∈ Θ, Convex.IsOriginConvexBody (C θ'))
    (hρ : 0 < ρ) (hsmooth : HasSupportSmoothness Θ C w) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
        ∑ j : Fin m, μStar j * Convex.supportFun (uncertaintySet (C q.1) q.2) (w j))
      ((innerSL ℝ (envelopeShapeGrad C w θ ρ μStar)).coprod
        (envelopeRadiusGrad C w θ μStar • ContinuousLinearMap.id ℝ ℝ)) (θ, ρ) := by
  have h_term : ∀ j ∈ Finset.univ, HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
        μStar j * Convex.supportFun (uncertaintySet (C q.1) q.2) (w j))
      (μStar j •
        ((innerSL ℝ
          (gradient (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') ρ) (w j)) θ)).coprod
          (Convex.supportFun (uncertaintySet (C θ) 1) (w j) • ContinuousLinearMap.id ℝ ℝ)))
      (θ, ρ) :=
    fun j _ ↦ (hasFDerivAt_supportFun_prod hθ hC hρ hsmooth j).const_mul (μStar j)
  refine (HasFDerivAt.fun_sum h_term).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dθ, dr⟩ ↦ ?_
  rw [sum_apply]
  simp_rw [smul_apply, ContinuousLinearMap.coprod_apply, smul_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [envelopeShapeGrad_apply, envelopeRadiusGrad_apply, sum_inner, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left]; ring

/-- Local Lipschitz continuity of the finite-valued robust dispatch objective
`(θ', r) ↦ (robustValue X f a w b (C θ') r).toReal` near `(θ, ρ)` under gauge regularity,
convexity, local Slater condition, and support function smoothness. -/
theorem locallyLipschitz_robustValue_prod {d p n_x m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))}
    {θ : EuclideanSpace ℝ (Fin p)} {ρ : ℝ}
    (hθ : θ ∈ interior Θ) (hC : ∀ θ' ∈ Θ, Convex.IsOriginConvexBody (C θ')) (hρ : 0 < ρ)
    (hX : Convex ℝ X)
    (hf : Convex ℝ {p : EuclideanSpace ℝ (Fin n_x) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)})
    (ha : ∀ j, ConvexOn ℝ X (a j)) (hslater : HasSlaterCondition X f a w b (C θ) ρ)
    (hsmooth : HasSupportSmoothness Θ C w) :
    VariationalAnalysis.IsLocallyLipschitzAt
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ (robustValue X f a w b (C q.1) q.2).toReal)
      (θ, ρ) :=
  (parametric_envelope_engine (θ, ρ) (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ C q.1) Prod.snd
    hX hf ha hslater (contDiffAt_supportFun_prod hθ hC hρ hsmooth)).1

/-- **KKT/Envelope sensitivity in shape `θ`**: under gauge regularity, convexity, local Slater
condition, and support function smoothness, for any optimal dual multiplier `μStar`, the
dual-weighted support gradient `envelopeShapeGrad C w θ ρ μStar` belongs to the Clarke
generalized gradient of `θ' ↦ (robustValue X f a w b (C θ') ρ).toReal` at `θ`. Moreover,
if `μStar` is the unique dual optimizer, the value function is Fréchet differentiable at `θ` with
gradient `envelopeShapeGrad C w θ ρ μStar`. -/
theorem envelope_sensitivity_theta {d p n_x m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))}
    {θ : EuclideanSpace ℝ (Fin p)} {ρ : ℝ} {μStar : Fin m → ℝ}
    (hθ : θ ∈ interior Θ) (hC : ∀ θ' ∈ Θ, Convex.IsOriginConvexBody (C θ')) (hρ : 0 < ρ)
    (hX : Convex ℝ X)
    (hf : Convex ℝ {p : EuclideanSpace ℝ (Fin n_x) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)})
    (ha : ∀ j, ConvexOn ℝ X (a j)) (hslater : HasSlaterCondition X f a w b (C θ) ρ)
    (hsmooth : HasSupportSmoothness Θ C w) (hμ : μStar ∈ dualOptimizerSet X f a w b (C θ) ρ) :
    envelopeShapeGrad C w θ ρ μStar ∈
        VariationalAnalysis.clarkeGradSubdiff
          (fun θ' ↦ (robustValue X f a w b (C θ') ρ).toReal) θ ∧
      (Subsingleton (dualOptimizerSet X f a w b (C θ) ρ) →
        HasGradientAt (fun θ' ↦ (robustValue X f a w b (C θ') ρ).toReal)
          (envelopeShapeGrad C w θ ρ μStar) θ) := by
  have hsmooth_theta : ∀ j : Fin m,
      ContDiffAt ℝ 1 (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') ρ) (w j)) θ := fun j ↦ by
    have h_ev : (fun θ' ↦ Convex.supportFun (uncertaintySet (C θ') ρ) (w j)) =ᶠ[𝓝 θ]
        (fun θ' ↦ ρ * Convex.supportFun (uncertaintySet (C θ') 1) (w j)) := by
      filter_upwards [mem_interior_iff_mem_nhds.1 hθ] with θ' hθ'
      rw [supportFun_uncertaintySet_eq_mul (hC θ' hθ') hρ (w j),
        supportFun_uncertaintySet_eq_mul (hC θ' hθ') zero_lt_one (w j), one_mul]
    exact (((hsmooth j 1 zero_lt_one).contDiffAt
      (mem_interior_iff_mem_nhds.1 hθ)).const_smul ρ).congr_of_eventuallyEq h_ev
  exact parametric_envelope_inner θ C (fun _ ↦ ρ) hX hf ha hslater hsmooth_theta hμ

/-- Joint Fréchet differentiability of `(θ', r) ↦ (robustValue X f a w b (C θ') r).toReal`
at `(θ, ρ)` when the dual optimizer `μStar` is unique. -/
theorem hasFDerivAt_robustValue_of_unique_dual {d p n_x m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))}
    {θ : EuclideanSpace ℝ (Fin p)} {ρ : ℝ} {μStar : Fin m → ℝ}
    (hθ : θ ∈ interior Θ) (hC : ∀ θ' ∈ Θ, Convex.IsOriginConvexBody (C θ')) (hρ : 0 < ρ)
    (hX : Convex ℝ X)
    (hf : Convex ℝ {p : EuclideanSpace ℝ (Fin n_x) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)})
    (ha : ∀ j, ConvexOn ℝ X (a j)) (hslater : HasSlaterCondition X f a w b (C θ) ρ)
    (hsmooth : HasSupportSmoothness Θ C w) (hμ : μStar ∈ dualOptimizerSet X f a w b (C θ) ρ)
    (huniq : Subsingleton (dualOptimizerSet X f a w b (C θ) ρ)) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ (robustValue X f a w b (C q.1) q.2).toReal)
      ((innerSL ℝ (envelopeShapeGrad C w θ ρ μStar)).coprod
        (envelopeRadiusGrad C w θ μStar • ContinuousLinearMap.id ℝ ℝ)) (θ, ρ) := by
  have hfd := (parametric_envelope_engine (θ, ρ)
    (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ C q.1) Prod.snd hX hf ha hslater
    (contDiffAt_supportFun_prod hθ hC hρ hsmooth)).2.2 μStar hμ huniq
  have hsum := hasFDerivAt_dual_weighted_support μStar hθ hC hρ hsmooth
  have h1 : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
        ∑ j : Fin m, μStar j * Convex.supportFun (uncertaintySet (C q.1) q.2) (w j))
      (∑ j : Fin m, μStar j • fderiv ℝ
        (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
          Convex.supportFun (uncertaintySet (C q.1) q.2) (w j))
        (θ, ρ)) (θ, ρ) :=
    HasFDerivAt.fun_sum fun j _ ↦
      ((contDiffAt_supportFun_prod hθ hC hρ hsmooth j).differentiableAt
        one_ne_zero).hasFDerivAt.const_mul (μStar j)
  exact hfd.congr_fderiv (h1.unique hsum)

/-- Joint Fréchet differentiability of `(θ', r) ↦ (robustValue X f a w b (C θ') r).toReal`
at `(θ, ρ)` whenever the robust value function is differentiable at `(θ, ρ)`, with derivative
determined by any optimal dual multiplier `μStar`. -/
theorem hasFDerivAt_robustValue_of_differentiable {d p n_x m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))}
    {θ : EuclideanSpace ℝ (Fin p)} {ρ : ℝ} {μStar : Fin m → ℝ}
    (hθ : θ ∈ interior Θ) (hC : ∀ θ' ∈ Θ, Convex.IsOriginConvexBody (C θ')) (hρ : 0 < ρ)
    (hX : Convex ℝ X)
    (hf : Convex ℝ {p : EuclideanSpace ℝ (Fin n_x) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)})
    (ha : ∀ j, ConvexOn ℝ X (a j)) (hslater : HasSlaterCondition X f a w b (C θ) ρ)
    (hsmooth : HasSupportSmoothness Θ C w) (hμ : μStar ∈ dualOptimizerSet X f a w b (C θ) ρ)
    (hdiff : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
        (robustValue X f a w b (C q.1) q.2).toReal) (θ, ρ)) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ (robustValue X f a w b (C q.1) q.2).toReal)
      ((innerSL ℝ (envelopeShapeGrad C w θ ρ μStar)).coprod
        (envelopeRadiusGrad C w θ μStar • ContinuousLinearMap.id ℝ ℝ)) (θ, ρ) := by
  obtain ⟨W, _, hW_nhds, _, _, hval_W, hopt_W⟩ :=
    parametric_slater_and_dual_bound (θ, ρ) (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ C q.1) Prod.snd
      hX hf ha hslater fun j ↦ (contDiffAt_supportFun_prod hθ hC hρ hsmooth j).continuousAt
  let V : EuclideanSpace ℝ (Fin p) × ℝ → ℝ :=
    fun q ↦ (robustValue X f a w b (C q.1) q.2).toReal
  obtain ⟨_, hμ_eq⟩ := hopt_W (θ, ρ) (mem_of_mem_nhds hW_nhds) μStar hμ
  let L_V : (EuclideanSpace ℝ (Fin p) × ℝ) →L[ℝ] ℝ :=
    (innerSL ℝ (envelopeShapeGrad C w θ ρ μStar)).coprod
      (envelopeRadiusGrad C w θ μStar • ContinuousLinearMap.id ℝ ℝ)
  let Φ : EuclideanSpace ℝ (Fin p) × ℝ → ℝ := fun q ↦
    ∑ j : Fin m, μStar j * Convex.supportFun (uncertaintySet (C q.1) q.2) (w j)
  have h_loc_min : IsLocalMin (fun q ↦ V q - Φ q) (θ, ρ) := by
    filter_upwards [hW_nhds] with q hqW
    have hdiff_val := parametric_value_diff_le
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ C q.1) Prod.snd (hval_W q hqW) hμ.1 hμ_eq
    dsimp only at hdiff_val
    have h_eq : ∑ j : Fin m, μStar j *
        (Convex.supportFun (uncertaintySet (C θ) ρ) (w j) -
          Convex.supportFun (uncertaintySet (C q.1) q.2) (w j)) = Φ (θ, ρ) - Φ q := by
      simp only [Φ, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have h_sub_zero : fderiv ℝ V (θ, ρ) - L_V = 0 :=
    h_loc_min.hasFDerivAt_eq_zero
      (hdiff.hasFDerivAt.sub (hasFDerivAt_dual_weighted_support μStar hθ hC hρ hsmooth))
  exact hdiff.hasFDerivAt.congr_fderiv (sub_eq_zero.1 h_sub_zero)

/-- **KKT/Envelope sensitivity in radius `ρ`**: under gauge regularity, convexity, local Slater
condition, and support function smoothness, for any optimal dual multiplier `μStar`,
`envelopeRadiusGrad C w θ μStar` belongs to the Clarke generalized gradient of
`r ↦ (robustValue X f a w b (C θ) r).toReal` at `ρ`. Moreover, if `μStar` is the unique
dual optimizer, the value function is differentiable in `r` at `ρ` with derivative
`envelopeRadiusGrad C w θ μStar`. -/
theorem envelope_sensitivity_rho {d p n_x m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))}
    {θ : EuclideanSpace ℝ (Fin p)} {ρ : ℝ} {μStar : Fin m → ℝ}
    (hθ : θ ∈ interior Θ) (hC : ∀ θ' ∈ Θ, Convex.IsOriginConvexBody (C θ')) (hρ : 0 < ρ)
    (hX : Convex ℝ X)
    (hf : Convex ℝ {p : EuclideanSpace ℝ (Fin n_x) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)})
    (ha : ∀ j, ConvexOn ℝ X (a j)) (hslater : HasSlaterCondition X f a w b (C θ) ρ)
    (hsmooth : HasSupportSmoothness Θ C w) (hμ : μStar ∈ dualOptimizerSet X f a w b (C θ) ρ) :
    envelopeRadiusGrad C w θ μStar ∈
        VariationalAnalysis.clarkeGradSubdiff
          (fun r ↦ (robustValue X f a w b (C θ) r).toReal) ρ ∧
      (Subsingleton (dualOptimizerSet X f a w b (C θ) ρ) →
        HasDerivAt (fun r ↦ (robustValue X f a w b (C θ) r).toReal)
          (envelopeRadiusGrad C w θ μStar) ρ) := by
  have hθ_reg : Convex.IsOriginConvexBody (C θ) := hC θ (interior_subset hθ)
  have h_ev_r : ∀ j : Fin m,
      (fun r ↦ Convex.supportFun (uncertaintySet (C θ) r) (w j)) =ᶠ[𝓝 ρ]
      (fun r ↦ r * Convex.supportFun (uncertaintySet (C θ) 1) (w j)) := fun j ↦ by
    filter_upwards [isOpen_Ioi.mem_nhds hρ] with r hr
    rw [supportFun_uncertaintySet_eq_mul hθ_reg hr (w j),
      supportFun_uncertaintySet_eq_mul hθ_reg zero_lt_one (w j), one_mul]
  have hsmooth_r : ∀ j : Fin m,
      ContDiffAt ℝ 1 (fun r ↦ Convex.supportFun (uncertaintySet (C θ) r) (w j)) ρ := fun j ↦
    (contDiffAt_id.mul contDiffAt_const).congr_of_eventuallyEq (h_ev_r j)
  have h_inner := parametric_envelope_inner ρ (fun _ : ℝ ↦ C θ) id hX hf ha hslater hsmooth_r hμ
  have hg_eq : (∑ j : Fin m,
      μStar j • gradient (fun r ↦ Convex.supportFun (uncertaintySet (C θ) r) (w j)) ρ) =
      envelopeRadiusGrad C w θ μStar := by
    rw [envelopeRadiusGrad_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, gradient_eq_deriv']
    have hd : HasDerivAt (fun r ↦ Convex.supportFun (uncertaintySet (C θ) r) (w j))
        (Convex.supportFun (uncertaintySet (C θ) 1) (w j)) ρ := by
      have h0 := ((hasDerivAt_id ρ).mul_const
        (Convex.supportFun (uncertaintySet (C θ) 1) (w j))).congr_of_eventuallyEq (h_ev_r j)
      rwa [one_mul] at h0
    rw [hd.deriv]
  refine ⟨hg_eq ▸ h_inner.1, fun huniq ↦ ?_⟩
  have hfd_joint :=
    hasFDerivAt_robustValue_of_unique_dual hθ hC hρ hX hf ha hslater hsmooth hμ huniq
  have h_line : HasFDerivAt (fun r : ℝ ↦ (θ, r))
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin p)).prod (ContinuousLinearMap.id ℝ ℝ)) ρ :=
    (hasFDerivAt_const θ ρ).prodMk (hasFDerivAt_id ρ)
  have h_deriv_val :
      (((innerSL ℝ (envelopeShapeGrad C w θ ρ μStar)).coprod
          (envelopeRadiusGrad C w θ μStar • ContinuousLinearMap.id ℝ ℝ)).comp
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin p)).prod (ContinuousLinearMap.id ℝ ℝ))) 1 =
        envelopeRadiusGrad C w θ μStar := by simp [smul_eq_mul]
  exact (hfd_joint.comp ρ h_line).hasDerivAt.congr_deriv h_deriv_val

end

end Papers.arxiv_2604_05167
