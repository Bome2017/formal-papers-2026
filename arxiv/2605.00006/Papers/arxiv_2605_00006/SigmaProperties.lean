module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Roychowdhury, "Discrete
   Quantization on Spherical Geometries: Explicit Models, Computations, and Didactic
   Exposition", arXiv:2605.00006, https://arxiv.org/abs/2605.00006. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00006.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Analytic Properties of the Equal-Latitude Geodesic Offset and Block Distortion

This module establishes the analytic properties of the equal-latitude geodesic offset kernel
`sigma` and the small-circle contiguous block distortion `smallCircleBlockDist` for
`arXiv:2605.00006` (`Revisioin2.tex`), proved under standard Lean
axioms.

## Main declarations

- `sigma_eq_two_arcsin`, `sigma_sq_eq_four_arcsin_sq`, `continuous_sigma`: exact arcsine
  representation `σ(φ₀, Δθ) = 2 arcsin(cos φ₀ |sin(Δθ / 2)|)` and continuity.
- `strictMonoOn_sigma_right`, `strictAntiOn_sigma_left`, `hasDerivAt_sigma_left`: monotonicity
  in longitudinal separation and latitude, including `∂σ/∂φ < 0`.
- `strictConcaveOn_sigma`, `sigma_lt_cos_mul_abs`, `sigma_le_cos_mul_abs`,
  `strictConvexOn_sigma_sq_half`, `sigma_sq_add_pi_sub_lt`, `sigma_sq_add_pi_sub_le`:
  concavity of `σ` on `[0, π]`, sharp linear upper bound `σ(φ₀, Δθ) ≤ cos φ₀ |Δθ|`, strict
  convexity of `σ²` on `[-π/2, π/2]`, and the complementary-angle bound on `[0, π]`.
- `two_cos_abs_sin_half_le_sigma`, `sigma_le_abs`, `two_div_pi_cos_mul_abs_le_sigma`: global
  two-sided bounds on `σ`.
- `cos_mul_abs_sub_sigma_le`, `cos_sq_mul_sq_sub_sigma_sq_le`, `sigma_sub_cos_mul_abs_isBigO`,
  `sigma_sq_sub_cos_sq_isBigO`: uniform small-angle bounds and `O(|Δθ|³)` / `O(Δθ⁴)` expansions.
- `sum_centered_sq`, `smallCircleBlockDist_zero_lat`, `smallCircleBlockDist_zero_lat_avg`,
  `smallCircleBlockDist_global_bounds`, `smallCircleBlockDist_global_bounds_div`,
  `smallCircleBlockDist_asym_bounds`, `smallCircleBlockDist_isBigO`: centered square-sum
  identity, equatorial reduction, global block bounds, and sharp small-angle block estimates.

## Source correspondence

- `\label{rem:basic-sigma}` (`Revisioin2.tex:393-424`), `\label{eq:A-expansion}` (Appendix A,
  `Revisioin2.tex:2198-2354`).
- `\label{eq:centersum}` (`Revisioin2.tex:495-498`): `sum_centered_sq`.
- `\label{lem:BoundsBlock}` (`Revisioin2.tex:1149-1190`), `\label{prop:smallcircle-global}`
  (`Revisioin2.tex:1582-1605`): `smallCircleBlockDist_global_bounds`.
- `\label{Rem:LocalSharpBound}` (`Revisioin2.tex:1191-1247`), `\label{prop:smallcircle-asym}`
  (`Revisioin2.tex:1607-1617`): `smallCircleBlockDist_asym_bounds`, `smallCircleBlockDist_isBigO`.
- Section 7.2 (`Revisioin2.tex:1762-1778`): `hasDerivAt_sigma_left`, `strictConcaveOn_sigma`.
-/

namespace Papers.arxiv_2605_00006

open scoped Topology

noncomputable section

public section

/-! ### 1. Exact arcsine representation and continuity -/

/-- Exact arcsine representation `σ(φ₀, Δθ) = 2 arcsin(cos φ₀ |sin(Δθ / 2)|)` for
`φ₀ ∈ [0, π / 2]`. -/
theorem sigma_eq_two_arcsin {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ ≤ Real.pi / 2) (Δθ : ℝ) :
    sigma φ₀ Δθ = 2 * Real.arcsin (Real.cos φ₀ * |Real.sin (Δθ / 2)|) := by
  set s : ℝ := Real.cos φ₀ * |Real.sin (Δθ / 2)|
  have hc0 : 0 ≤ Real.cos φ₀ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hπ⟩
  have hs0 : 0 ≤ s := mul_nonneg hc0 (abs_nonneg _)
  have hs1 : s ≤ 1 := by
    calc s ≤ 1 * 1 :=
        mul_le_mul (Real.cos_le_one φ₀) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have ha0 : 0 ≤ Real.arcsin s := Real.arcsin_nonneg.mpr hs0
  have haπ : Real.arcsin s ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two s
  have harg : Real.sin φ₀ ^ 2 + Real.cos φ₀ ^ 2 * Real.cos Δθ =
      Real.cos (2 * Real.arcsin s) := by
    have hcos_half : Real.cos Δθ = 1 - 2 * Real.sin (Δθ / 2) ^ 2 := by
      have h1 : Real.cos (2 * (Δθ / 2)) = 1 - 2 * Real.sin (Δθ / 2) ^ 2 := by
        rw [Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (Δθ / 2)]
      simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h1
    have hcos_arc : Real.cos (2 * Real.arcsin s) = 1 - 2 * s ^ 2 := by
      have hsin : Real.sin (Real.arcsin s) = s := Real.sin_arcsin (by linarith) hs1
      have hsc := Real.sin_sq_add_cos_sq (Real.arcsin s)
      rw [Real.cos_two_mul', hsin]
      rw [hsin] at hsc
      linarith
    have hs_sq : s ^ 2 = Real.cos φ₀ ^ 2 * Real.sin (Δθ / 2) ^ 2 := by
      simp only [s, mul_pow, sq_abs]
    rw [hcos_half, hcos_arc, hs_sq]
    linear_combination Real.sin_sq_add_cos_sq φ₀
  rw [sigma_def, harg, Real.arccos_cos (by linarith) (by linarith)]

/-- Squared geodesic offset written without absolute value:
`σ(φ₀, Δθ)² = (2 arcsin(cos φ₀ sin(Δθ / 2)))²` for all `Δθ ∈ ℝ` and `φ₀ ∈ [0, π / 2]`. -/
theorem sigma_sq_eq_four_arcsin_sq {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ ≤ Real.pi / 2) (Δθ : ℝ) :
    sigma φ₀ Δθ ^ 2 = (2 * Real.arcsin (Real.cos φ₀ * Real.sin (Δθ / 2))) ^ 2 := by
  rw [sigma_eq_two_arcsin h0 hπ Δθ]
  rcases le_or_gt 0 (Real.sin (Δθ / 2)) with hs | hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_neg hs, mul_neg, Real.arcsin_neg, mul_neg, neg_sq]

/-- For fixed latitude `φ₀`, `Δθ ↦ σ(φ₀, Δθ)` is continuous on `ℝ`. -/
theorem continuous_sigma (φ₀ : ℝ) : Continuous (sigma φ₀) := by
  have hfun : sigma φ₀ = fun Δθ ↦
      Real.arccos (Real.sin φ₀ ^ 2 + Real.cos φ₀ ^ 2 * Real.cos Δθ) :=
    funext fun Δθ ↦ sigma_def φ₀ Δθ
  rw [hfun]
  exact Real.continuous_arccos.comp
    (continuous_const.add (continuous_const.mul Real.continuous_cos))

/-! ### 2. Monotonicity in longitudinal separation and latitude -/

/-- For `φ₀ ∈ [0, π / 2)`, `Δθ ↦ σ(φ₀, Δθ)` is strictly increasing on `[0, π]`. -/
theorem strictMonoOn_sigma_right {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2) :
    StrictMonoOn (sigma φ₀) (Set.Icc 0 Real.pi) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [sigma_def, sigma_def]
  have hc : 0 < Real.cos φ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩
  have hcos_lt : Real.cos t₂ < Real.cos t₁ := Real.strictAntiOn_cos ht₁ ht₂ hlt
  have hmem : ∀ t, Real.sin φ₀ ^ 2 + Real.cos φ₀ ^ 2 * Real.cos t ∈ Set.Icc (-1 : ℝ) 1 := fun t ↦ by
    have hsc := Real.sin_sq_add_cos_sq φ₀
    exact ⟨by nlinarith [Real.neg_one_le_cos t, sq_nonneg (Real.cos φ₀), sq_nonneg (Real.sin φ₀)],
      by nlinarith [Real.cos_le_one t, sq_nonneg (Real.cos φ₀)]⟩
  exact Real.strictAntiOn_arccos (hmem t₂) (hmem t₁) (by nlinarith [sq_pos_of_pos hc])

/-- For `Δθ ∈ (0, π]`, `φ ↦ σ(φ, Δθ)` is strictly decreasing on `[0, π / 2]`. -/
theorem strictAntiOn_sigma_left {Δθ : ℝ} (h0 : 0 < Δθ) (hπ : Δθ ≤ Real.pi) :
    StrictAntiOn (fun φ ↦ sigma φ Δθ) (Set.Icc 0 (Real.pi / 2)) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hlt
  dsimp only
  rw [sigma_eq_two_arcsin hφ₁.1 hφ₁.2, sigma_eq_two_arcsin hφ₂.1 hφ₂.2]
  have hsin_pos : 0 < Real.sin (Δθ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_lt : Real.cos φ₂ < Real.cos φ₁ :=
    Real.strictAntiOn_cos ⟨hφ₁.1, by linarith [hφ₁.2]⟩ ⟨hφ₂.1, by linarith [hφ₂.2]⟩ hlt
  have hc2 : 0 ≤ Real.cos φ₂ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ₂.1], hφ₂.2⟩
  rw [abs_of_pos hsin_pos]
  have harg_lt : Real.cos φ₂ * Real.sin (Δθ / 2) < Real.cos φ₁ * Real.sin (Δθ / 2) :=
    mul_lt_mul_of_pos_right hcos_lt hsin_pos
  have hlo : -1 ≤ Real.cos φ₂ * Real.sin (Δθ / 2) := by nlinarith
  have hhi : Real.cos φ₁ * Real.sin (Δθ / 2) ≤ 1 := by
    nlinarith [Real.cos_le_one φ₁, Real.sin_le_one (Δθ / 2)]
  linarith [Real.arcsin_lt_arcsin hlo harg_lt hhi]

/-- Partial derivative with respect to latitude is strictly negative:
`∂σ/∂φ(φ₀, Δθ) < 0` for `φ₀ ∈ (0, π / 2)` and `Δθ ∈ (0, π)`. -/
theorem hasDerivAt_sigma_left {φ₀ Δθ : ℝ} (h0 : 0 < φ₀) (hπ : φ₀ < Real.pi / 2)
    (hΔ0 : 0 < Δθ) (hΔπ : Δθ < Real.pi) :
    deriv (fun φ ↦ sigma φ Δθ) φ₀ < 0 := by
  set g : ℝ → ℝ := fun φ ↦ Real.sin φ ^ 2 + Real.cos φ ^ 2 * Real.cos Δθ
  have hfun : (fun φ ↦ sigma φ Δθ) = Real.arccos ∘ g := funext fun φ ↦ sigma_def φ Δθ
  have hsφ : 0 < Real.sin φ₀ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hcφ : 0 < Real.cos φ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩
  have hcos_lt1 : Real.cos Δθ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hΔ0.le, hΔπ.le⟩ hΔ0
  have hcos_gtm1 : -1 < Real.cos Δθ := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨hΔ0.le, hΔπ.le⟩ ⟨Real.pi_pos.le, le_refl _⟩ hΔπ
  have hg_lt1 : g φ₀ < 1 := by nlinarith [Real.sin_sq_add_cos_sq φ₀, sq_pos_of_pos hcφ]
  have hg_gtm1 : -1 < g φ₀ := by
    nlinarith [Real.sin_sq_add_cos_sq φ₀, sq_pos_of_pos hcφ, sq_pos_of_pos hsφ]
  have hg_deriv : HasDerivAt g (2 * Real.sin φ₀ * Real.cos φ₀ * (1 - Real.cos Δθ)) φ₀ := by
    have h1 := (Real.hasDerivAt_sin φ₀).pow 2
    have h2 := ((Real.hasDerivAt_cos φ₀).pow 2).mul_const (Real.cos Δθ)
    exact (h1.add h2).congr_deriv (by ring)
  have hcomp := (Real.hasDerivAt_arccos hg_gtm1.ne' hg_lt1.ne).comp φ₀ hg_deriv
  rw [hfun, hcomp.deriv]
  have hD : 0 < 1 - g φ₀ ^ 2 := by nlinarith
  have hnum : 0 < 2 * Real.sin φ₀ * Real.cos φ₀ * (1 - Real.cos Δθ) := by
    have : 0 < 1 - Real.cos Δθ := by linarith
    positivity
  have hinv : 0 < 1 / √(1 - g φ₀ ^ 2) := by positivity
  nlinarith

/-! ### 3. Smooth arcsine helper, concavity of `σ`, and local convexity of `σ²` -/

private def smoothSigma (φ₀ t : ℝ) : ℝ :=
  2 * Real.arcsin (Real.cos φ₀ * Real.sin (t / 2))

private def smoothSigmaD1 (φ₀ t : ℝ) : ℝ :=
  Real.cos φ₀ * Real.cos (t / 2) / √(1 - (Real.cos φ₀ * Real.sin (t / 2)) ^ 2)

private def smoothSigmaD2 (φ₀ t : ℝ) : ℝ :=
  -(Real.cos φ₀ * Real.sin φ₀ ^ 2 * Real.sin (t / 2)) /
    (2 * (1 - (Real.cos φ₀ * Real.sin (t / 2)) ^ 2) *
      √(1 - (Real.cos φ₀ * Real.sin (t / 2)) ^ 2))

private lemma smoothSigma_denom_pos {φ₀ : ℝ} (h0 : 0 < φ₀) (hπ : φ₀ < Real.pi / 2) (t : ℝ) :
    0 < 1 - (Real.cos φ₀ * Real.sin (t / 2)) ^ 2 := by
  have hc_lt1 : Real.cos φ₀ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨h0.le, by linarith⟩ h0
  have hc_pos : 0 < Real.cos φ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩
  rw [mul_pow]
  nlinarith [Real.sin_sq_le_one (t / 2), sq_nonneg (Real.cos φ₀), sq_nonneg (Real.sin (t / 2))]

private lemma hasDerivAt_smoothSigma {φ₀ : ℝ} (h0 : 0 < φ₀) (hπ : φ₀ < Real.pi / 2) (t : ℝ) :
    HasDerivAt (smoothSigma φ₀) (smoothSigmaD1 φ₀ t) t := by
  have hD : 0 < 1 - (Real.cos φ₀ * Real.sin (t / 2)) ^ 2 := smoothSigma_denom_pos h0 hπ t
  have hne1 : Real.cos φ₀ * Real.sin (t / 2) ≠ 1 := fun h ↦ by rw [h] at hD; norm_num at hD
  have hnem1 : Real.cos φ₀ * Real.sin (t / 2) ≠ -1 := fun h ↦ by rw [h] at hD; norm_num at hD
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  have hsin0 := Real.hasDerivAt_sin (t / 2)
  have hinner := (hsin0.comp t hdiv).const_mul (Real.cos φ₀)
  have harc0 := Real.hasDerivAt_arcsin hnem1 hne1
  have harc := harc0.comp t hinner
  exact (harc.const_mul 2).congr_deriv (by simp only [smoothSigmaD1]; ring)

private lemma hasDerivAt_smoothSigmaD1 {φ₀ : ℝ} (h0 : 0 < φ₀) (hπ : φ₀ < Real.pi / 2) (t : ℝ) :
    HasDerivAt (smoothSigmaD1 φ₀) (smoothSigmaD2 φ₀ t) t := by
  have hD : 0 < 1 - (Real.cos φ₀ * Real.sin (t / 2)) ^ 2 := smoothSigma_denom_pos h0 hπ t
  have hsqrt : 0 < √(1 - (Real.cos φ₀ * Real.sin (t / 2)) ^ 2) := Real.sqrt_pos.mpr hD
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  have hcos0 := Real.hasDerivAt_cos (t / 2)
  have hsin0 := Real.hasDerivAt_sin (t / 2)
  have hnum := (hcos0.comp t hdiv).const_mul (Real.cos φ₀)
  have hsin_mul := (hsin0.comp t hdiv).const_mul (Real.cos φ₀)
  have hD_deriv := (hsin_mul.pow 2).const_sub 1
  have hsqrt0 := Real.hasDerivAt_sqrt hD.ne'
  have hden := hsqrt0.comp t hD_deriv
  have hquot : HasDerivAt (smoothSigmaD1 φ₀) _ t := hnum.div hden hsqrt.ne'
  refine hquot.congr_deriv ?_
  simp only [smoothSigmaD2]
  have hsq : √(1 - (Real.cos φ₀ * Real.sin (t / 2)) ^ 2) ^ 2 =
      1 - (Real.cos φ₀ * Real.sin (t / 2)) ^ 2 := Real.sq_sqrt hD.le
  rw [mul_pow] at hsq hD hsqrt ⊢
  field_simp [hsqrt.ne', hD.ne']
  rw [hsq]
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring_nf
  have hS : Real.sin φ₀ ^ 2 = 1 - Real.cos φ₀ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ₀]
  have hC : Real.cos (t * (1 / 2)) ^ 2 = 1 - Real.sin (t * (1 / 2)) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (t * (1 / 2))]
  rw [hS, hC]
  ring

private lemma sigma_eq_smoothSigma_of_Icc {φ₀ t : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ ≤ Real.pi / 2)
    (ht0 : 0 ≤ t) (ht2π : t ≤ 2 * Real.pi) :
    sigma φ₀ t = smoothSigma φ₀ t := by
  rw [sigma_eq_two_arcsin h0 hπ t, smoothSigma,
    abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]

/-- For `φ₀ ∈ (0, π / 2)`, `Δθ ↦ σ(φ₀, Δθ)` is strictly concave on `[0, π]`. -/
theorem strictConcaveOn_sigma {φ₀ : ℝ} (h0 : 0 < φ₀) (hπ : φ₀ < Real.pi / 2) :
    StrictConcaveOn ℝ (Set.Icc 0 Real.pi) (sigma φ₀) := by
  apply strictConcaveOn_of_deriv2_neg (convex_Icc 0 Real.pi) (continuous_sigma φ₀).continuousOn
  intro t ht
  rw [interior_Icc] at ht
  have hev : sigma φ₀ =ᶠ[𝓝 t] smoothSigma φ₀ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact sigma_eq_smoothSigma_of_Icc h0.le hπ.le hx.1.le (by linarith [hx.2])
  have hderiv_ev : deriv (sigma φ₀) =ᶠ[𝓝 t] smoothSigmaD1 φ₀ := by
    have h1 := hev.deriv
    have h2 : deriv (smoothSigma φ₀) = smoothSigmaD1 φ₀ :=
      funext fun x ↦ (hasDerivAt_smoothSigma h0 hπ x).deriv
    rwa [h2] at h1
  have hd2 : (deriv^[2] (sigma φ₀)) t = smoothSigmaD2 φ₀ t := by
    change deriv (deriv (sigma φ₀)) t = smoothSigmaD2 φ₀ t
    rw [hderiv_ev.deriv_eq, (hasDerivAt_smoothSigmaD1 h0 hπ t).deriv]
  rw [hd2, smoothSigmaD2]
  have hc : 0 < Real.cos φ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩
  have hsφ : 0 < Real.sin φ₀ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hsu : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hD : 0 < 1 - (Real.cos φ₀ * Real.sin (t / 2)) ^ 2 := smoothSigma_denom_pos h0 hπ t
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)

/-- Strict linear upper bound `σ(φ₀, Δθ) < cos φ₀ |Δθ|` for `φ₀ ∈ (0, π / 2)` and
`0 ≠ Δθ ∈ [-π, π]`. -/
theorem sigma_lt_cos_mul_abs {φ₀ : ℝ} (h0 : 0 < φ₀) (hπ : φ₀ < Real.pi / 2)
    {Δθ : ℝ} (hne : Δθ ≠ 0) (hlo : -Real.pi ≤ Δθ) (hhi : Δθ ≤ Real.pi) :
    sigma φ₀ Δθ < Real.cos φ₀ * |Δθ| := by
  have ht_pos : 0 < |Δθ| := abs_pos.mpr hne
  have ht_le : |Δθ| ≤ Real.pi := abs_le.mpr ⟨hlo, hhi⟩
  have hsym : sigma φ₀ Δθ = sigma φ₀ |Δθ| := by
    rcases le_or_gt 0 Δθ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, sigma_neg_right]
  rw [hsym, sigma_eq_smoothSigma_of_Icc h0.le hπ.le ht_pos.le (by linarith)]
  set h : ℝ → ℝ := fun x ↦ Real.cos φ₀ * x - smoothSigma φ₀ x
  have hh_deriv : ∀ x, HasDerivAt h (Real.cos φ₀ - smoothSigmaD1 φ₀ x) x := fun x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ Real.cos φ₀ * y) (Real.cos φ₀) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.cos φ₀)
    exact hlin.sub (hasDerivAt_smoothSigma h0 hπ x)
  have hmono : StrictMonoOn h (Set.Icc 0 Real.pi) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi)
      (fun x _ ↦ (hh_deriv x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hh_deriv x).deriv, smoothSigmaD1]
    have hc : 0 < Real.cos φ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩
    have hsφ : 0 < Real.sin φ₀ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
    have hsu : 0 < Real.sin (x / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
    have hcu : 0 < Real.cos (x / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hD : 0 < 1 - (Real.cos φ₀ * Real.sin (x / 2)) ^ 2 := smoothSigma_denom_pos h0 hπ x
    have hsqrt : 0 < √(1 - (Real.cos φ₀ * Real.sin (x / 2)) ^ 2) := Real.sqrt_pos.mpr hD
    have hcos_lt : Real.cos (x / 2) < √(1 - (Real.cos φ₀ * Real.sin (x / 2)) ^ 2) := by
      rw [← Real.sqrt_sq hcu.le]
      apply Real.sqrt_lt_sqrt (sq_nonneg _)
      have hpos : 0 < Real.sin φ₀ ^ 2 * Real.sin (x / 2) ^ 2 := by positivity
      nlinarith [Real.sin_sq_add_cos_sq φ₀, Real.sin_sq_add_cos_sq (x / 2),
        mul_pow (Real.cos φ₀) (Real.sin (x / 2)) 2]
    have hfrac : Real.cos (x / 2) / √(1 - (Real.cos φ₀ * Real.sin (x / 2)) ^ 2) < 1 :=
      (div_lt_one hsqrt).mpr hcos_lt
    rw [mul_div_assoc]
    nlinarith
  have hlt := hmono ⟨le_refl 0, Real.pi_pos.le⟩ ⟨ht_pos.le, ht_le⟩ ht_pos
  have h0_val : h 0 = 0 := by simp [h, smoothSigma]
  rw [h0_val] at hlt
  linarith [hlt]

/-- Sharp linear upper bound `σ(φ₀, Δθ) ≤ cos φ₀ |Δθ|` for `φ₀ ∈ [0, π / 2]` and
`Δθ ∈ [-π, π]`. -/
theorem sigma_le_cos_mul_abs {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ ≤ Real.pi / 2)
    {Δθ : ℝ} (hlo : -Real.pi ≤ Δθ) (hhi : Δθ ≤ Real.pi) :
    sigma φ₀ Δθ ≤ Real.cos φ₀ * |Δθ| := by
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · rw [sigma_zero_left hlo hhi, Real.cos_zero, one_mul]
  rcases eq_or_lt_of_le hπ with rfl | hπ'
  · rw [sigma_eq_two_arcsin h0 hπ Δθ, Real.cos_pi_div_two]; simp
  rcases eq_or_ne Δθ 0 with rfl | hne
  · simp
  · exact (sigma_lt_cos_mul_abs h0' hπ' hne hlo hhi).le

private lemma mul_cos_lt_sin {y : ℝ} (hy0 : 0 < y) (hyπ : y < Real.pi / 2) :
    y * Real.cos y < Real.sin y := by
  set φ : ℝ → ℝ := fun z ↦ Real.sin z - z * Real.cos z
  have hderiv : ∀ z, HasDerivAt φ (z * Real.sin z) z := fun z ↦ by
    have h1 := Real.hasDerivAt_sin z
    have h2 : HasDerivAt (fun w ↦ w * Real.cos w) (1 * Real.cos z + z * -Real.sin z) z :=
      (hasDerivAt_id z).mul (Real.hasDerivAt_cos z)
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : StrictMonoOn φ (Set.Icc 0 (Real.pi / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      (fun z _ ↦ (hderiv z).continuousAt.continuousWithinAt)
    intro z hz
    rw [interior_Icc] at hz
    rw [(hderiv z).deriv]
    exact mul_pos hz.1 (Real.sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2]))
  have hlt := hmono ⟨le_refl 0, by linarith⟩ ⟨hy0.le, hyπ.le⟩ hy0
  simp only [φ, Real.sin_zero, zero_mul, sub_zero] at hlt
  linarith

private lemma arcsin_mul_sqrt_lt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.arcsin x * √(1 - x ^ 2) < x := by
  have h := mul_cos_lt_sin (Real.arcsin_pos.mpr hx0) (Real.arcsin_lt_pi_div_two.mpr hx1)
  rwa [Real.cos_arcsin, Real.sin_arcsin (by linarith) hx1.le] at h

/-- For `φ₀ ∈ [0, π / 2)`, `t ↦ σ(φ₀, t)²` is strictly convex on `[-π / 2, π / 2]`. -/
theorem strictConvexOn_sigma_sq_half {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2) :
    StrictConvexOn ℝ (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) (fun t ↦ sigma φ₀ t ^ 2) := by
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · have hcongr : Set.EqOn (fun t : ℝ ↦ t ^ 2) (fun t ↦ sigma 0 t ^ 2)
        (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) := fun t ht ↦ by
      dsimp only
      rw [sigma_zero_left (by linarith [ht.1, Real.pi_pos]) (by linarith [ht.2, Real.pi_pos]),
        sq_abs]
    have hsq : StrictConvexOn ℝ (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) (fun t : ℝ ↦ t ^ 2) := by
      apply strictConvexOn_of_deriv2_pos (convex_Icc _ _) (continuous_pow 2).continuousOn
      intro t _
      have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x := by
        funext x; simp
      change 0 < deriv (deriv (fun x : ℝ ↦ x ^ 2)) t
      rw [hd1]
      have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      rw [hd2.deriv]
      norm_num
    exact hsq.congr hcongr
  · have hfun : (fun t ↦ sigma φ₀ t ^ 2) = fun t ↦ smoothSigma φ₀ t ^ 2 :=
      funext fun t ↦ sigma_sq_eq_four_arcsin_sq h0'.le hπ.le t
    rw [hfun]
    have hcont : ContinuousOn (fun t ↦ smoothSigma φ₀ t ^ 2)
        (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
      ((continuous_sigma φ₀).pow 2).continuousOn.congr fun t _ ↦
        (sigma_sq_eq_four_arcsin_sq h0'.le hπ.le t).symm
    apply strictConvexOn_of_deriv2_pos (convex_Icc _ _) hcont
    intro t ht
    rw [interior_Icc] at ht
    have hd1_eq : deriv (fun x ↦ smoothSigma φ₀ x ^ 2) =
        fun x ↦ 2 * smoothSigma φ₀ x * smoothSigmaD1 φ₀ x :=
      funext fun x ↦ ((hasDerivAt_smoothSigma h0' hπ x).pow 2).congr_deriv (by ring) |>.deriv
    have hd2_at : HasDerivAt (fun x ↦ 2 * smoothSigma φ₀ x * smoothSigmaD1 φ₀ x)
        (2 * (smoothSigmaD1 φ₀ t ^ 2 + smoothSigma φ₀ t * smoothSigmaD2 φ₀ t)) t :=
      (((hasDerivAt_smoothSigma h0' hπ t).const_mul 2).mul
        (hasDerivAt_smoothSigmaD1 h0' hπ t)).congr_deriv (by ring)
    change 0 < deriv (deriv (fun x ↦ smoothSigma φ₀ x ^ 2)) t
    rw [hd1_eq, hd2_at.deriv]
    suffices hpos : ∀ s : ℝ, 0 ≤ s → s < Real.pi / 2 →
        0 < smoothSigmaD1 φ₀ s ^ 2 + smoothSigma φ₀ s * smoothSigmaD2 φ₀ s by
      rcases le_or_gt 0 t with ht0 | ht0
      · linarith [hpos t ht0 ht.2]
      · have hneg := hpos (-t) (by linarith) (by linarith [ht.1])
        have hg_neg : smoothSigma φ₀ (-t) = -smoothSigma φ₀ t := by
          simp [smoothSigma, neg_div, Real.sin_neg, mul_neg, Real.arcsin_neg]
        have hd1_neg : smoothSigmaD1 φ₀ (-t) = smoothSigmaD1 φ₀ t := by
          simp [smoothSigmaD1, neg_div, Real.cos_neg, Real.sin_neg]
        have hd2_neg : smoothSigmaD2 φ₀ (-t) = -smoothSigmaD2 φ₀ t := by
          simp [smoothSigmaD2, neg_div, Real.sin_neg]
        rw [hg_neg, hd1_neg, hd2_neg] at hneg
        linarith
    intro s hs0 hsπ
    have hc : 0 < Real.cos φ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simp only [smoothSigma, smoothSigmaD1, smoothSigmaD2, zero_div, Real.sin_zero,
        Real.cos_zero, mul_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_one, Real.arcsin_zero,
        div_one, mul_one, zero_mul, add_zero]
      positivity
    · set c := Real.cos φ₀
      set D := 1 - (c * Real.sin (s / 2)) ^ 2
      have hD : 0 < D := smoothSigma_denom_pos h0' hπ s
      have hsqrt : 0 < √D := Real.sqrt_pos.mpr hD
      have hsu : 0 < Real.sin (s / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hcu : 0 < Real.cos (s / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have harc_lt : Real.arcsin (c * Real.sin (s / 2)) * √D < c * Real.sin (s / 2) :=
        arcsin_mul_sqrt_lt (mul_pos hc hsu)
          (by nlinarith [Real.cos_le_one φ₀, Real.sin_le_one (s / 2)])
      have hsin_lt_cos : Real.sin (s / 2) ^ 2 < Real.cos (s / 2) ^ 2 := by
        have hcos2 : 0 < Real.cos (2 * (s / 2)) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        rw [Real.cos_two_mul'] at hcos2
        linarith [Real.sin_sq_add_cos_sq (s / 2)]
      have hsin_sq_lt1 : Real.sin (s / 2) ^ 2 < 1 := by
        linarith [Real.sin_sq_add_cos_sq (s / 2), sq_pos_of_pos hcu]
      have hsinφ_pos : 0 < Real.sin φ₀ ^ 2 :=
        sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi h0' (by linarith))
      have hD_gt : Real.sin φ₀ ^ 2 < D := by
        rw [show D = 1 - c ^ 2 * Real.sin (s / 2) ^ 2 by simp only [D, mul_pow]]
        nlinarith [Real.sin_sq_add_cos_sq φ₀, sq_pos_of_pos hc]
      have hkey : Real.sin φ₀ ^ 2 * Real.sin (s / 2) *
          (Real.arcsin (c * Real.sin (s / 2)) * √D) < c * Real.cos (s / 2) ^ 2 * D := by
        have h1 := mul_lt_mul_of_pos_left harc_lt (mul_pos hsinφ_pos hsu)
        have h2 : Real.sin φ₀ ^ 2 * Real.sin (s / 2) ^ 2 < D * Real.cos (s / 2) ^ 2 := by
          nlinarith [sq_pos_of_pos hsu, sq_pos_of_pos hcu]
        nlinarith
      have hmul_sqrt : Real.sin φ₀ ^ 2 * Real.sin (s / 2) *
          Real.arcsin (c * Real.sin (s / 2)) * √D < c * Real.cos (s / 2) ^ 2 * √D * √D := by
        calc Real.sin φ₀ ^ 2 * Real.sin (s / 2) * Real.arcsin (c * Real.sin (s / 2)) * √D
            = Real.sin φ₀ ^ 2 * Real.sin (s / 2) *
                (Real.arcsin (c * Real.sin (s / 2)) * √D) := by ring
          _ < c * Real.cos (s / 2) ^ 2 * D := hkey
          _ = c * Real.cos (s / 2) ^ 2 * (√D * √D) := by rw [Real.mul_self_sqrt hD.le]
          _ = c * Real.cos (s / 2) ^ 2 * √D * √D := by ring
      have hnum_pos : 0 < c * (c * Real.cos (s / 2) ^ 2 * √D -
          Real.sin φ₀ ^ 2 * Real.sin (s / 2) * Real.arcsin (c * Real.sin (s / 2))) :=
        mul_pos hc (by linarith [lt_of_mul_lt_mul_right hmul_sqrt hsqrt.le])
      have hrewrite : smoothSigmaD1 φ₀ s ^ 2 + smoothSigma φ₀ s * smoothSigmaD2 φ₀ s =
          c * (c * Real.cos (s / 2) ^ 2 * √D -
            Real.sin φ₀ ^ 2 * Real.sin (s / 2) * Real.arcsin (c * Real.sin (s / 2))) /
            (D * √D) := by
        simp only [smoothSigma, smoothSigmaD1, smoothSigmaD2, c, D]
        have hD' : 0 < 1 - Real.cos φ₀ ^ 2 * Real.sin (s / 2) ^ 2 := by
          simpa only [D, c, mul_pow] using hD
        have hsqrt' : 0 < √(1 - Real.cos φ₀ ^ 2 * Real.sin (s / 2) ^ 2) := Real.sqrt_pos.mpr hD'
        have hsq : √(1 - Real.cos φ₀ ^ 2 * Real.sin (s / 2) ^ 2) ^ 2 =
            1 - Real.cos φ₀ ^ 2 * Real.sin (s / 2) ^ 2 := Real.sq_sqrt hD'.le
        rw [mul_pow]
        field_simp [hsqrt'.ne', hD'.ne']
        linear_combination Real.cos φ₀ ^ 2 * Real.cos (s / 2) ^ 2 * hsq.symm
      rw [hrewrite]
      exact div_pos hnum_pos (mul_pos hD hsqrt)

private lemma strictMonoOn_arcsin_div :
    StrictMonoOn (fun y : ℝ ↦ Real.arcsin y / y) (Set.Ioo 0 1) := by
  have hderiv : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun z : ℝ ↦ Real.arcsin z / z)
        ((y / √(1 - y ^ 2) - Real.arcsin y) / y ^ 2) y := fun y hy ↦ by
    have h1 := Real.hasDerivAt_arcsin (by linarith [hy.1]) hy.2.ne
    exact (h1.div (hasDerivAt_id y) hy.1.ne').congr_deriv (by simp only [id_eq]; ring)
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun y hy ↦ (hderiv y hy).continuousAt.continuousWithinAt)
  intro y hy
  rw [interior_Ioo] at hy
  rw [(hderiv y hy).deriv]
  have hsqrt : 0 < √(1 - y ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])
  have harc : Real.arcsin y < y / √(1 - y ^ 2) :=
    (lt_div_iff₀ hsqrt).mpr (arcsin_mul_sqrt_lt hy.1 hy.2)
  exact div_pos (by linarith) (sq_pos_of_pos hy.1)

/-- Strict complementary-angle squared-distance bound: for `φ₀ ∈ [0, π / 2)` and `t ∈ (0, π)`,
`σ(φ₀, t)² + σ(φ₀, π - t)² < (π - 2 φ₀)²`. -/
theorem sigma_sq_add_pi_sub_lt {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {t : ℝ} (ht0 : 0 < t) (htπ : t < Real.pi) :
    sigma φ₀ t ^ 2 + sigma φ₀ (Real.pi - t) ^ 2 < (Real.pi - 2 * φ₀) ^ 2 := by
  set c : ℝ := Real.cos φ₀
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩
  have hc_le1 : c ≤ 1 := Real.cos_le_one φ₀
  set ψ : ℝ → ℝ := fun x ↦ 4 * Real.arcsin (c * √x) ^ 2
  have hψ_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt ψ (4 * c ^ 2 * (Real.arcsin (c * √x) / (c * √x)) *
        (1 / √(1 - (c * √x) ^ 2))) x := fun x hx ↦ by
    have hsqrt_pos : 0 < √x := Real.sqrt_pos.mpr hx.1
    have hsqrt_lt1 : √x < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le hx.2
    have hy_pos : 0 < c * √x := mul_pos hc_pos hsqrt_pos
    have hy_lt1 : c * √x < 1 := by nlinarith
    have hinner : HasDerivAt (fun z ↦ c * √z) (c * (1 / (2 * √x))) x :=
      (Real.hasDerivAt_sqrt hx.1.ne').const_mul c
    have harc0 := Real.hasDerivAt_arcsin (x := c * √x) (by linarith) hy_lt1.ne
    have harc := harc0.comp x hinner
    exact ((harc.pow 2).const_mul 4).congr_deriv
      (by simp only [Function.comp_apply]; field_simp [hc_pos.ne', hsqrt_pos.ne']; ring)
  have hψ_strictMono : StrictMonoOn (deriv ψ) (Set.Ioo 0 1) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    rw [(hψ_deriv x₁ hx₁).deriv, (hψ_deriv x₂ hx₂).deriv]
    have hs1 : 0 < √x₁ := Real.sqrt_pos.mpr hx₁.1
    have hs2 : 0 < √x₂ := Real.sqrt_pos.mpr hx₂.1
    have hs_lt : √x₁ < √x₂ := Real.sqrt_lt_sqrt hx₁.1.le hlt
    have hs2_lt1 : √x₂ < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx₂.1.le hx₂.2
    set y₁ := c * √x₁
    set y₂ := c * √x₂
    have hy1_mem : y₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨mul_pos hc_pos hs1, by nlinarith⟩
    have hy2_mem : y₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨mul_pos hc_pos hs2, by nlinarith⟩
    have hy_lt : y₁ < y₂ := mul_lt_mul_of_pos_left hs_lt hc_pos
    have hratio_lt := strictMonoOn_arcsin_div hy1_mem hy2_mem hy_lt
    have hratio1_pos : 0 < Real.arcsin y₁ / y₁ :=
      div_pos (Real.arcsin_pos.mpr hy1_mem.1) hy1_mem.1
    have hD1 : 0 < 1 - y₁ ^ 2 := by nlinarith [hy1_mem.1, hy1_mem.2]
    have hD2 : 0 < 1 - y₂ ^ 2 := by nlinarith [hy2_mem.1, hy2_mem.2]
    have hinv_lt : 1 / √(1 - y₁ ^ 2) < 1 / √(1 - y₂ ^ 2) :=
      one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hD2)
        (Real.sqrt_lt_sqrt hD2.le (by nlinarith [hy1_mem.1, hy_lt]))
    have hprod := mul_lt_mul'' hratio_lt hinv_lt hratio1_pos.le (by positivity)
    have h4c2 : 0 < 4 * c ^ 2 := by positivity
    nlinarith
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) := by
    have h : Continuous (fun x : ℝ ↦ Real.arcsin (c * √x)) :=
      Real.continuous_arcsin.comp (continuous_const.mul Real.continuous_sqrt)
    exact (continuous_const.mul (h.pow 2)).continuousOn
  have hψ_conv : StrictConvexOn ℝ (Set.Icc 0 1) ψ :=
    (interior_Icc (a := (0 : ℝ)) (b := 1) ▸ hψ_strictMono).strictConvexOn_of_deriv
      (convex_Icc 0 1) hψ_cont
  set x : ℝ := Real.sin (t / 2) ^ 2
  have hsin_pos : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_pos : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hx0 : 0 < x := sq_pos_of_pos hsin_pos
  have hx1 : x < 1 := by linarith [Real.sin_sq_add_cos_sq (t / 2), sq_pos_of_pos hcos_pos]
  have h1mx : 1 - x = Real.cos (t / 2) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (t / 2)]
  have hσt : sigma φ₀ t ^ 2 = ψ x := by
    rw [sigma_eq_two_arcsin h0 hπ.le t, abs_of_pos hsin_pos]
    simp only [ψ, x, Real.sqrt_sq hsin_pos.le]; ring
  have hσpt : sigma φ₀ (Real.pi - t) ^ 2 = ψ (1 - x) := by
    have hsin_pt : Real.sin ((Real.pi - t) / 2) = Real.cos (t / 2) := by
      rw [show (Real.pi - t) / 2 = Real.pi / 2 - t / 2 by ring, Real.sin_pi_div_two_sub]
    rw [sigma_eq_two_arcsin h0 hπ.le (Real.pi - t), hsin_pt, abs_of_pos hcos_pos]
    simp only [ψ, h1mx, Real.sqrt_sq hcos_pos.le]; ring
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = (Real.pi - 2 * φ₀) ^ 2 := by
    simp only [ψ, Real.sqrt_one, mul_one, c]
    rw [← Real.sin_pi_div_two_sub φ₀, Real.arcsin_sin (by linarith) (by linarith)]; ring
  have hlt1 := hψ_conv.2 ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_ne_one
    (sub_pos.mpr hx1) hx0 (by ring)
  have hlt2 := hψ_conv.2 ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_ne_one
    hx0 (sub_pos.mpr hx1) (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hlt1 hlt2
  rw [hσt, hσpt]
  linarith [hlt1, hlt2, hψ0, hψ1]

/-- Complementary-angle squared-distance bound: for `φ₀ ∈ [0, π / 2]` and `t ∈ [0, π]`,
`σ(φ₀, t)² + σ(φ₀, π - t)² ≤ (π - 2 φ₀)²`. -/
theorem sigma_sq_add_pi_sub_le {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ ≤ Real.pi / 2)
    {t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi) :
    sigma φ₀ t ^ 2 + sigma φ₀ (Real.pi - t) ^ 2 ≤ (Real.pi - 2 * φ₀) ^ 2 := by
  rcases eq_or_lt_of_le hπ with rfl | hπ'
  · rw [sigma_eq_two_arcsin h0 hπ t, sigma_eq_two_arcsin h0 hπ (Real.pi - t), Real.cos_pi_div_two]
    simp only [zero_mul, Real.arcsin_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    positivity
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp [sigma_pi_right h0 hπ]
  rcases eq_or_lt_of_le htπ with rfl | htπ'
  · simp [sigma_pi_right h0 hπ]
  exact (sigma_sq_add_pi_sub_lt h0 hπ' ht0' htπ').le

/-! ### 4. Global two-sided bounds on `σ` -/

private lemma abs_sin_half_eq {Δθ : ℝ} (hlo : -Real.pi ≤ Δθ) (hhi : Δθ ≤ Real.pi) :
    |Real.sin (Δθ / 2)| = Real.sin (|Δθ| / 2) := by
  rcases le_or_gt 0 Δθ with h | h
  · rw [abs_of_nonneg h,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
  · rw [abs_of_neg h, neg_div, Real.sin_neg]
    have hnonpos : Real.sin (Δθ / 2) ≤ 0 := by
      have hpos := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(Δθ / 2)) (by linarith) (by linarith)
      rw [Real.sin_neg] at hpos
      linarith
    exact abs_of_nonpos hnonpos

/-- Global trigonometric lower bound `2 cos φ₀ |sin(Δθ / 2)| ≤ σ(φ₀, Δθ)` for
`φ₀ ∈ [0, π / 2]`. -/
theorem two_cos_abs_sin_half_le_sigma {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ ≤ Real.pi / 2) (Δθ : ℝ) :
    2 * Real.cos φ₀ * |Real.sin (Δθ / 2)| ≤ sigma φ₀ Δθ := by
  rw [sigma_eq_two_arcsin h0 hπ Δθ]
  set u := Real.cos φ₀ * |Real.sin (Δθ / 2)|
  have hc0 : 0 ≤ Real.cos φ₀ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hπ⟩
  have hu0 : 0 ≤ u := mul_nonneg hc0 (abs_nonneg _)
  have hu1 : u ≤ 1 := by
    calc u ≤ 1 * 1 :=
        mul_le_mul (Real.cos_le_one φ₀) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hle : u ≤ Real.arcsin u := by
    have h := Real.sin_le (Real.arcsin_nonneg.mpr hu0)
    rwa [Real.sin_arcsin (by linarith) hu1] at h
  linarith [show 2 * Real.cos φ₀ * |Real.sin (Δθ / 2)| = 2 * u by ring]

/-- Global upper bound `σ(φ₀, Δθ) ≤ |Δθ|` for `φ₀ ∈ [0, π / 2]` and `Δθ ∈ [-π, π]`. -/
theorem sigma_le_abs {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ ≤ Real.pi / 2)
    {Δθ : ℝ} (hlo : -Real.pi ≤ Δθ) (hhi : Δθ ≤ Real.pi) :
    sigma φ₀ Δθ ≤ |Δθ| :=
  calc sigma φ₀ Δθ ≤ Real.cos φ₀ * |Δθ| := sigma_le_cos_mul_abs h0 hπ hlo hhi
    _ ≤ 1 * |Δθ| := mul_le_mul_of_nonneg_right (Real.cos_le_one φ₀) (abs_nonneg _)
    _ = |Δθ| := one_mul _

/-- Global linear lower bound `(2 / π) cos φ₀ |Δθ| ≤ σ(φ₀, Δθ)` for `φ₀ ∈ [0, π / 2]` and
`Δθ ∈ [-π, π]`. -/
theorem two_div_pi_cos_mul_abs_le_sigma {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ ≤ Real.pi / 2)
    {Δθ : ℝ} (hlo : -Real.pi ≤ Δθ) (hhi : Δθ ≤ Real.pi) :
    (2 / Real.pi) * Real.cos φ₀ * |Δθ| ≤ sigma φ₀ Δθ := by
  have hxπ : |Δθ| / 2 ≤ Real.pi / 2 := by linarith [abs_le.mpr ⟨hlo, hhi⟩]
  have hmul : 2 / Real.pi * (|Δθ| / 2) ≤ Real.sin (|Δθ| / 2) :=
    Real.mul_le_sin (by positivity) hxπ
  have hc0 : 0 ≤ Real.cos φ₀ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hπ⟩
  calc (2 / Real.pi) * Real.cos φ₀ * |Δθ|
      = 2 * Real.cos φ₀ * (2 / Real.pi * (|Δθ| / 2)) := by ring
    _ ≤ 2 * Real.cos φ₀ * Real.sin (|Δθ| / 2) := by gcongr
    _ = 2 * Real.cos φ₀ * |Real.sin (Δθ / 2)| := by rw [abs_sin_half_eq hlo hhi]
    _ ≤ sigma φ₀ Δθ := two_cos_abs_sin_half_le_sigma h0 hπ Δθ

/-! ### 5. Small-angle uniform error bounds and asymptotic expansions -/

/-- Uniform small-angle error bound on `[-π, π]`:
`0 ≤ cos φ₀ |Δθ| - σ(φ₀, Δθ) ≤ (cos φ₀ / 24) |Δθ|³`. -/
theorem cos_mul_abs_sub_sigma_le {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ ≤ Real.pi / 2)
    {Δθ : ℝ} (hlo : -Real.pi ≤ Δθ) (hhi : Δθ ≤ Real.pi) :
    0 ≤ Real.cos φ₀ * |Δθ| - sigma φ₀ Δθ ∧
      Real.cos φ₀ * |Δθ| - sigma φ₀ Δθ ≤ (Real.cos φ₀ / 24) * |Δθ| ^ 3 := by
  refine ⟨sub_nonneg.mpr (sigma_le_cos_mul_abs h0 hπ hlo hhi), ?_⟩
  rcases eq_or_ne Δθ 0 with rfl | hne
  · simp
  have hcube : |Δθ| / 2 - (|Δθ| / 2) ^ 3 / 6 ≤ Real.sin (|Δθ| / 2) :=
    (Real.sin_gt_sub_cube (by positivity)).le
  have hc0 : 0 ≤ Real.cos φ₀ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hπ⟩
  have hlow := two_cos_abs_sin_half_le_sigma h0 hπ Δθ
  rw [abs_sin_half_eq hlo hhi] at hlow
  have h2 := (mul_le_mul_of_nonneg_left hcube (by linarith : 0 ≤ 2 * Real.cos φ₀)).trans hlow
  linarith [show 2 * Real.cos φ₀ * (|Δθ| / 2 - (|Δθ| / 2) ^ 3 / 6) =
      Real.cos φ₀ * |Δθ| - (Real.cos φ₀ / 24) * |Δθ| ^ 3 by ring]

/-- Uniform small-angle squared-distance error bound on `[-π, π]`:
`0 ≤ cos² φ₀ Δθ² - σ(φ₀, Δθ)² ≤ (cos² φ₀ / 12) Δθ⁴`. -/
theorem cos_sq_mul_sq_sub_sigma_sq_le {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ ≤ Real.pi / 2)
    {Δθ : ℝ} (hlo : -Real.pi ≤ Δθ) (hhi : Δθ ≤ Real.pi) :
    0 ≤ Real.cos φ₀ ^ 2 * Δθ ^ 2 - sigma φ₀ Δθ ^ 2 ∧
      Real.cos φ₀ ^ 2 * Δθ ^ 2 - sigma φ₀ Δθ ^ 2 ≤ (Real.cos φ₀ ^ 2 / 12) * Δθ ^ 4 := by
  have hlin := cos_mul_abs_sub_sigma_le h0 hπ hlo hhi
  have hupper := sigma_le_cos_mul_abs h0 hπ hlo hhi
  have hnonneg : 0 ≤ sigma φ₀ Δθ := sigma_nonneg φ₀ Δθ
  have hc0 : 0 ≤ Real.cos φ₀ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hπ⟩
  have hfact : Real.cos φ₀ ^ 2 * Δθ ^ 2 - sigma φ₀ Δθ ^ 2 =
      (Real.cos φ₀ * |Δθ| - sigma φ₀ Δθ) * (Real.cos φ₀ * |Δθ| + sigma φ₀ Δθ) := by
    linear_combination Real.cos φ₀ ^ 2 * (sq_abs Δθ).symm
  have hsum_nn : 0 ≤ Real.cos φ₀ * |Δθ| + sigma φ₀ Δθ := by positivity
  refine ⟨by rw [hfact]; exact mul_nonneg hlin.1 hsum_nn, ?_⟩
  rw [hfact]
  calc (Real.cos φ₀ * |Δθ| - sigma φ₀ Δθ) * (Real.cos φ₀ * |Δθ| + sigma φ₀ Δθ)
      ≤ ((Real.cos φ₀ / 24) * |Δθ| ^ 3) * (2 * Real.cos φ₀ * |Δθ|) :=
        mul_le_mul hlin.2 (by linarith) hsum_nn (by positivity)
    _ = (Real.cos φ₀ ^ 2 / 12) * (|Δθ| ^ 2) ^ 2 := by ring
    _ = (Real.cos φ₀ ^ 2 / 12) * Δθ ^ 4 := by rw [sq_abs]; ring

/-- Small-angle asymptotic expansion `σ(φ₀, Δθ) = cos φ₀ |Δθ| + O(|Δθ|³)` as `Δθ → 0`. -/
theorem sigma_sub_cos_mul_abs_isBigO {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ ≤ Real.pi / 2) :
    (fun Δθ ↦ sigma φ₀ Δθ - Real.cos φ₀ * |Δθ|) =O[nhds 0] (fun Δθ ↦ |Δθ| ^ 3) := by
  refine Asymptotics.IsBigO.of_bound (Real.cos φ₀ / 24) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) Real.pi_pos] with Δθ hΔθ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hΔθ
  have hb := cos_mul_abs_sub_sigma_le h0 hπ (abs_le.mp hΔθ.le).1 (abs_le.mp hΔθ.le).2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hb.1,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ |Δθ| ^ 3)]
  exact hb.2

/-- Small-angle squared asymptotic expansion `σ(φ₀, Δθ)² = cos² φ₀ Δθ² + O(Δθ⁴)` as `Δθ → 0`. -/
theorem sigma_sq_sub_cos_sq_isBigO {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ ≤ Real.pi / 2) :
    (fun Δθ ↦ sigma φ₀ Δθ ^ 2 - Real.cos φ₀ ^ 2 * Δθ ^ 2) =O[nhds 0] (fun Δθ ↦ Δθ ^ 4) := by
  refine Asymptotics.IsBigO.of_bound (Real.cos φ₀ ^ 2 / 12) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) Real.pi_pos] with Δθ hΔθ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hΔθ
  have hb := cos_sq_mul_sq_sub_sigma_sq_le h0 hπ (abs_le.mp hΔθ.le).1 (abs_le.mp hΔθ.le).2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hb.1,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ Δθ ^ 4)]
  exact hb.2

/-! ### 6. Centered square-sum identity and equatorial block reduction -/

private lemma sum_fin_cast (m : ℕ) :
    ∑ j : Fin m, (j : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; push_cast; ring

private lemma sum_fin_cast_sq (m : ℕ) :
    ∑ j : Fin m, (j : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; push_cast; ring

/-- Centered square-sum identity: `∑_{j=0}^{m-1} (j - (m - 1)/2)² = m(m² - 1) / 12`. -/
theorem sum_centered_sq (m : ℕ) :
    ∑ j : Fin m, ((j : ℝ) - ((m : ℝ) - 1) / 2) ^ 2 = (m : ℝ) * ((m : ℝ) ^ 2 - 1) / 12 := by
  have hexp : ∀ j : Fin m, ((j : ℝ) - ((m : ℝ) - 1) / 2) ^ 2 =
      (j : ℝ) ^ 2 - ((m : ℝ) - 1) * (j : ℝ) + (((m : ℝ) - 1) / 2) ^ 2 := fun j ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_fin_cast_sq m, sum_fin_cast m]
  ring

private lemma centered_offset_abs_le {s : ℕ} (j : Fin s) :
    |(j : ℝ) - ((s : ℝ) - 1) / 2| ≤ ((s : ℝ) - 1) / 2 := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have hj1 : ((j : ℕ) : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast (j.isLt : (j : ℕ) + 1 ≤ s)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma centered_offset_mul_mem_Icc {s : ℕ} {Δ : ℝ}
    (hspan : ((s : ℝ) - 1) * |Δ| ≤ 2 * Real.pi) (j : Fin s) :
    -Real.pi ≤ ((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ ∧
      ((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ ≤ Real.pi := by
  have habs : |((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ| ≤ Real.pi := by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_right (centered_offset_abs_le j) (abs_nonneg Δ)
    linarith
  exact abs_le.mp habs

/-- Along the equator (`φ₀ = 0`), `smallCircleBlockDist` coincides with `blockTotalDistEquator`
whenever the block spans at most `2π`. -/
theorem smallCircleBlockDist_zero_lat {Δ : ℝ} {s : ℕ} (hΔ : 0 ≤ Δ)
    (hspan : ((s : ℝ) - 1) * Δ ≤ 2 * Real.pi) :
    smallCircleBlockDist 0 Δ s = blockTotalDistEquator Δ s := by
  rw [smallCircleBlockDist_def, blockTotalDistEquator_def]
  have hspan' : ((s : ℝ) - 1) * |Δ| ≤ 2 * Real.pi := by rwa [abs_of_nonneg hΔ]
  have hterm : ∀ j : Fin s,
      (sigma 0 (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ)) ^ 2 =
        ((j : ℝ) - ((s : ℝ) - 1) / 2) ^ 2 * Δ ^ 2 := fun j ↦ by
    have hj := centered_offset_mul_mem_Icc hspan' j
    rw [sigma_zero_left hj.1 hj.2, sq_abs, mul_pow]
  simp_rw [hterm, ← Finset.sum_mul, sum_centered_sq s]
  ring

/-- Equatorial per-point block distortion attains the exact value `(Δ² / 12) (s² - 1)` for `s ≥ 1`
when the block spans at most `2π`. -/
theorem smallCircleBlockDist_zero_lat_avg {Δ : ℝ} {s : ℕ} (hΔ : 0 ≤ Δ) (hs : 1 ≤ s)
    (hspan : ((s : ℝ) - 1) * Δ ≤ 2 * Real.pi) :
    (1 / (s : ℝ)) * smallCircleBlockDist 0 Δ s = Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1) := by
  rw [smallCircleBlockDist_zero_lat hΔ hspan, blockTotalDistEquator_def]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  field_simp [hs_pos.ne']

/-! ### 7. Global block distortion bounds -/

/-- Global two-sided bounds for per-point small-circle block distortion:
`(4 / π²) cos² φ₀ · (Δ² / 12)(s² - 1) ≤ (1 / s) S(s, φ₀) ≤ cos² φ₀ · (Δ² / 12)(s² - 1)
≤ (Δ² / 12)(s² - 1)`. -/
theorem smallCircleBlockDist_global_bounds {φ₀ Δ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    (hΔ : 0 < Δ) {s : ℕ} (hs : 2 ≤ s) (hspan : ((s : ℝ) - 1) * Δ ≤ 2 * Real.pi) :
    (4 / Real.pi ^ 2) * Real.cos φ₀ ^ 2 * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1)) ≤
        (1 / (s : ℝ)) * smallCircleBlockDist φ₀ Δ s ∧
      (1 / (s : ℝ)) * smallCircleBlockDist φ₀ Δ s ≤
        Real.cos φ₀ ^ 2 * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1)) ∧
      (1 / (s : ℝ)) * smallCircleBlockDist φ₀ Δ s ≤ Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hc0 : 0 ≤ Real.cos φ₀ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hπ.le⟩
  have hspan' : ((s : ℝ) - 1) * |Δ| ≤ 2 * Real.pi := by rwa [abs_of_pos hΔ]
  have hsum_sq : ∑ j : Fin s, (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ) ^ 2 =
      (s : ℝ) * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1)) := by
    simp_rw [mul_pow, ← Finset.sum_mul, sum_centered_sq s]; ring
  have hlow_sum : (4 / Real.pi ^ 2) * Real.cos φ₀ ^ 2 *
      ((s : ℝ) * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1))) ≤ smallCircleBlockDist φ₀ Δ s := by
    rw [smallCircleBlockDist_def, ← hsum_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj := centered_offset_mul_mem_Icc hspan' j
    have h1 := two_div_pi_cos_mul_abs_le_sigma h0 hπ.le hj.1 hj.2
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, mul_pow, sq_abs] at hsq
    have h4 : (2 / Real.pi) ^ 2 = 4 / Real.pi ^ 2 := by ring
    rwa [h4] at hsq
  have hhi_sum : smallCircleBlockDist φ₀ Δ s ≤
      Real.cos φ₀ ^ 2 * ((s : ℝ) * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1))) := by
    rw [smallCircleBlockDist_def, ← hsum_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj := centered_offset_mul_mem_Icc hspan' j
    have hsq := pow_le_pow_left₀ (sigma_nonneg _ _) (sigma_le_cos_mul_abs h0 hπ.le hj.1 hj.2) 2
    rwa [mul_pow, sq_abs] at hsq
  have hlow : (4 / Real.pi ^ 2) * Real.cos φ₀ ^ 2 * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1)) ≤
      (1 / (s : ℝ)) * smallCircleBlockDist φ₀ Δ s := by
    have h := mul_le_mul_of_nonneg_left hlow_sum (by positivity : (0 : ℝ) ≤ 1 / (s : ℝ))
    have hlhs : (1 / (s : ℝ)) * ((4 / Real.pi ^ 2) * Real.cos φ₀ ^ 2 *
        ((s : ℝ) * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1)))) =
        (4 / Real.pi ^ 2) * Real.cos φ₀ ^ 2 * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1)) := by
      field_simp [hs_pos.ne']
    linarith
  have hhi1 : (1 / (s : ℝ)) * smallCircleBlockDist φ₀ Δ s ≤
      Real.cos φ₀ ^ 2 * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1)) := by
    have h := mul_le_mul_of_nonneg_left hhi_sum (by positivity : (0 : ℝ) ≤ 1 / (s : ℝ))
    have hrhs : (1 / (s : ℝ)) * (Real.cos φ₀ ^ 2 * ((s : ℝ) * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1)))) =
        Real.cos φ₀ ^ 2 * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1)) := by
      field_simp [hs_pos.ne']
    linarith
  have hhi2 : (1 / (s : ℝ)) * smallCircleBlockDist φ₀ Δ s ≤ Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1) := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
    have hs_sq : (0 : ℝ) ≤ (s : ℝ) ^ 2 - 1 := by nlinarith
    have hterm_nn : 0 ≤ Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1) := by positivity
    nlinarith [Real.cos_sq_le_one φ₀]
  exact ⟨hlow, hhi1, hhi2⟩

/-- Global block bounds specialized to uniform `N`-point spacing `Δ = 2π / N` with
`2 ≤ s ≤ N`. -/
theorem smallCircleBlockDist_global_bounds_div {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N s : ℕ} (hs : 2 ≤ s) (hsN : s ≤ N) :
    (4 / Real.pi ^ 2) * Real.cos φ₀ ^ 2 * ((2 * Real.pi / (N : ℝ)) ^ 2 / 12 * ((s : ℝ) ^ 2 - 1)) ≤
        (1 / (s : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) s ∧
      (1 / (s : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) s ≤
        Real.cos φ₀ ^ 2 * ((2 * Real.pi / (N : ℝ)) ^ 2 / 12 * ((s : ℝ) ^ 2 - 1)) ∧
      (1 / (s : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) s ≤
        (2 * Real.pi / (N : ℝ)) ^ 2 / 12 * ((s : ℝ) ^ 2 - 1) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsN_real : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsN
  have hspan : ((s : ℝ) - 1) * (2 * Real.pi / (N : ℝ)) ≤ 2 * Real.pi := by
    calc ((s : ℝ) - 1) * (2 * Real.pi / (N : ℝ))
        ≤ (N : ℝ) * (2 * Real.pi / (N : ℝ)) := by gcongr; linarith
      _ = 2 * Real.pi := mul_div_cancel₀ _ hN_pos.ne'
  exact smallCircleBlockDist_global_bounds h0 hπ (div_pos (by positivity) hN_pos) hs hspan

/-! ### 8. Asymptotically sharp small-angle block distortion estimate -/

/-- Explicit uniform remainder bound for per-point small-circle block distortion whenever
`(s - 1) |Δ| ≤ 2π`:
`0 ≤ cos² φ₀ · (Δ² / 12)(s² - 1) - (1 / s) S(s, φ₀) ≤ (cos² φ₀ / 192) Δ⁴ s⁴`. -/
theorem smallCircleBlockDist_asym_bounds {φ₀ Δ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ ≤ Real.pi / 2)
    {s : ℕ} (hs : 2 ≤ s) (hspan : ((s : ℝ) - 1) * |Δ| ≤ 2 * Real.pi) :
    0 ≤ Real.cos φ₀ ^ 2 * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1)) -
        (1 / (s : ℝ)) * smallCircleBlockDist φ₀ Δ s ∧
      Real.cos φ₀ ^ 2 * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1)) -
        (1 / (s : ℝ)) * smallCircleBlockDist φ₀ Δ s ≤
        (Real.cos φ₀ ^ 2 / 192) * (Δ ^ 4 * (s : ℝ) ^ 4) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hlead : Real.cos φ₀ ^ 2 * ((s : ℝ) * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1))) =
      ∑ j : Fin s, Real.cos φ₀ ^ 2 * (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ) ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, sum_centered_sq s]; ring
  have hdiff_sum : Real.cos φ₀ ^ 2 * ((s : ℝ) * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1))) -
      smallCircleBlockDist φ₀ Δ s =
      ∑ j : Fin s, (Real.cos φ₀ ^ 2 * (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ) ^ 2 -
        sigma φ₀ (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ) ^ 2) := by
    rw [hlead, smallCircleBlockDist_def, Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin s,
      0 ≤ Real.cos φ₀ ^ 2 * (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ) ^ 2 -
          sigma φ₀ (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ) ^ 2 ∧
        Real.cos φ₀ ^ 2 * (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ) ^ 2 -
          sigma φ₀ (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ) ^ 2 ≤
          (Real.cos φ₀ ^ 2 / 192) * (Δ ^ 4 * (s : ℝ) ^ 4) := fun j ↦ by
    have hj := centered_offset_mul_mem_Icc hspan j
    have hb := cos_sq_mul_sq_sub_sigma_sq_le h0 hπ hj.1 hj.2
    refine ⟨hb.1, hb.2.trans ?_⟩
    have hcj_half : |(j : ℝ) - ((s : ℝ) - 1) / 2| ≤ (s : ℝ) / 2 := by
      linarith [centered_offset_abs_le j]
    have hcj4 : ((j : ℝ) - ((s : ℝ) - 1) / 2) ^ 4 ≤ ((s : ℝ) / 2) ^ 4 := by
      have hsq : ((j : ℝ) - ((s : ℝ) - 1) / 2) ^ 2 ≤ ((s : ℝ) / 2) ^ 2 :=
        sq_abs ((j : ℝ) - ((s : ℝ) - 1) / 2) ▸ pow_le_pow_left₀ (abs_nonneg _) hcj_half 2
      have h4 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
      linarith [show (((j : ℝ) - ((s : ℝ) - 1) / 2) ^ 2) ^ 2 =
            ((j : ℝ) - ((s : ℝ) - 1) / 2) ^ 4 by ring,
        show (((s : ℝ) / 2) ^ 2) ^ 2 = ((s : ℝ) / 2) ^ 4 by ring]
    have hprod4 : (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ) ^ 4 ≤ ((s : ℝ) / 2) ^ 4 * Δ ^ 4 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hcj4 (by positivity)
    have hscaled :=
      mul_le_mul_of_nonneg_left hprod4 (by positivity : (0 : ℝ) ≤ Real.cos φ₀ ^ 2 / 12)
    linarith [show (Real.cos φ₀ ^ 2 / 12) * (((s : ℝ) / 2) ^ 4 * Δ ^ 4) =
        (Real.cos φ₀ ^ 2 / 192) * (Δ ^ 4 * (s : ℝ) ^ 4) by ring]
  have hsum_nonneg : 0 ≤ Real.cos φ₀ ^ 2 * ((s : ℝ) * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1))) -
      smallCircleBlockDist φ₀ Δ s := by
    rw [hdiff_sum]; exact Finset.sum_nonneg fun j _ ↦ (hterm j).1
  have hsum_le : Real.cos φ₀ ^ 2 * ((s : ℝ) * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1))) -
      smallCircleBlockDist φ₀ Δ s ≤
      (s : ℝ) * ((Real.cos φ₀ ^ 2 / 192) * (Δ ^ 4 * (s : ℝ) ^ 4)) := by
    rw [hdiff_sum]
    calc ∑ j : Fin s, (Real.cos φ₀ ^ 2 * (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ) ^ 2 -
            sigma φ₀ (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ) ^ 2)
        ≤ ∑ _j : Fin s, (Real.cos φ₀ ^ 2 / 192) * (Δ ^ 4 * (s : ℝ) ^ 4) :=
          Finset.sum_le_sum fun j _ ↦ (hterm j).2
      _ = (s : ℝ) * ((Real.cos φ₀ ^ 2 / 192) * (Δ ^ 4 * (s : ℝ) ^ 4)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hdiv : Real.cos φ₀ ^ 2 * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1)) -
      (1 / (s : ℝ)) * smallCircleBlockDist φ₀ Δ s =
      (1 / (s : ℝ)) * (Real.cos φ₀ ^ 2 * ((s : ℝ) * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1))) -
        smallCircleBlockDist φ₀ Δ s) := by
    field_simp [hs_pos.ne']
  rw [hdiv]
  refine ⟨mul_nonneg (by positivity) hsum_nonneg, ?_⟩
  have h := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (s : ℝ))
  have hrhs : (1 / (s : ℝ)) * ((s : ℝ) * ((Real.cos φ₀ ^ 2 / 192) * (Δ ^ 4 * (s : ℝ) ^ 4))) =
      (Real.cos φ₀ ^ 2 / 192) * (Δ ^ 4 * (s : ℝ) ^ 4) := by
    field_simp [hs_pos.ne']
  linarith

/-- Asymptotically sharp block estimate as `Δ → 0` for fixed `s ≥ 2`:
`(1 / s) S(s, φ₀) = cos² φ₀ · (Δ² / 12)(s² - 1) + O(Δ⁴ s⁴)`. -/
theorem smallCircleBlockDist_isBigO {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {s : ℕ} (hs : 2 ≤ s) :
    (fun Δ ↦ (1 / (s : ℝ)) * smallCircleBlockDist φ₀ Δ s -
        Real.cos φ₀ ^ 2 * (Δ ^ 2 / 12 * ((s : ℝ) ^ 2 - 1))) =O[nhds 0]
      (fun Δ ↦ Δ ^ 4 * (s : ℝ) ^ 4) := by
  refine Asymptotics.IsBigO.of_bound (Real.cos φ₀ ^ 2 / 192) ?_
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hr_pos : 0 < 2 * Real.pi / ((s : ℝ) - 1) := div_pos (by positivity) hs1_pos
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with Δ hΔ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hΔ
  have hspan : ((s : ℝ) - 1) * |Δ| ≤ 2 * Real.pi := by
    have h := mul_le_mul_of_nonneg_left hΔ.le hs1_pos.le
    rwa [mul_div_cancel₀ _ hs1_pos.ne'] at h
  have hb := smallCircleBlockDist_asym_bounds h0 hπ.le hs hspan
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hb.1,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ Δ ^ 4 * (s : ℝ) ^ 4)]
  exact hb.2

end

end

end Papers.arxiv_2605_00006
