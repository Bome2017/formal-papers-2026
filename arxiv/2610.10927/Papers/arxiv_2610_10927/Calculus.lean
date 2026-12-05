module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abbas Khademi, Felipe Lara, "Weakly
   Quasar-Convex Optimization", arXiv:2610.10927, https://arxiv.org/abs/2610.10927v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abbas Khademi and Felipe Lara,
"Weakly Quasar-Convex Optimization", arXiv:2610.10927 (v1),
https://arxiv.org/abs/2610.10927v1. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2610_10927/README.md.
-/

public import Papers.arxiv_2610_10927.Defs

import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Calculus, First-Order Characterizations, and Regularity of Weakly Quasar-Convex Functions

Basic calculus rules, ray and separable characterizations, quadratic shift equivalence, Clarke and
smooth first-order characterizations, absence of spurious stationary points, and restricted secant
inequalities under local quadratic growth for weakly and strongly quasar-convex functions.

## Main declarations

- `NonsmoothOptimization.radialAngularProduct`,
  `NonsmoothOptimization.zero_mem_argminUniv_radialAngularProduct`,
  `NonsmoothOptimization.isWeaklyQuasarConvex_radialAngularProduct`: radial–angular product
  construction preserving weak quasar-convexity.
- `NonsmoothOptimization.raySlice`, `NonsmoothOptimization.isWeaklyQuasarConvex_iff_raySlice`,
  `NonsmoothOptimization.isWeaklyQuasarConvex_iff_raySlice_ineq`: ray-restriction
  characterization of global weak quasar-convexity.
- `NonsmoothOptimization.isWeaklyQuasarConvex_finset_sum`,
  `NonsmoothOptimization.isWeaklyQuasarConvex_sum_fin`: nonnegative finite linear combinations.
- `NonsmoothOptimization.quasarQuadraticShift`,
  `NonsmoothOptimization.mem_argminOn_quasarQuadraticShift`,
  `NonsmoothOptimization.mem_argminUniv_quasarQuadraticShift`,
  `NonsmoothOptimization.isWeaklyQuasarConvexOn_iff_isQuasarConvexOn_shift`,
  `NonsmoothOptimization.isWeaklyQuasarConvex_iff_isQuasarConvex_shift`: equivalence between
  `(ρ, γ)`-weak quasar-convexity and `γ`-quasar-convexity of the quadratic shift.
- `NonsmoothOptimization.IsWeaklyQuasarConvex.comp_continuousLinearMap`,
  `NonsmoothOptimization.IsWeaklyQuasarConvex.comp_linearMap`: composition with linear operators.
- `NonsmoothOptimization.isWeaklyQuasarConvex_piLp_sum_iff`: separable sums on `PiLp 2`.
- `NonsmoothOptimization.isWeaklyQuasarConvexOn_iff_clarkeGradSet`,
  `NonsmoothOptimization.isWeaklyQuasarConvexOn_iff_clarkeGradSet_forall`,
  `NonsmoothOptimization.isWeaklyQuasarConvex_iff_clarkeGradSet`,
  `NonsmoothOptimization.isWeaklyQuasarConvex_iff_clarkeGradSet_forall`: Clarke first-order
  characterizations on open convex sets and globally.
- `NonsmoothOptimization.isStronglyQuasarConvexOn_iff_gradient`,
  `NonsmoothOptimization.isStronglyQuasarConvex_iff_gradient`,
  `NonsmoothOptimization.isWeaklyQuasarConvexOn_iff_gradient`,
  `NonsmoothOptimization.isWeaklyQuasarConvex_iff_gradient`,
  `NonsmoothOptimization.isWeaklyQuasarConvexOn_iff_gradient_of_contDiffOn`,
  `NonsmoothOptimization.isWeaklyQuasarConvex_iff_gradient_of_contDiff`: differentiable and `C¹`
  first-order characterizations.
- `NonsmoothOptimization.hasRestrictedSecantIneqOn_of_hasLocalQuadraticGrowth`,
  `NonsmoothOptimization.hasRestrictedSecantIneqOn_of_hasLocalQuadraticGrowth_of_contDiff`,
  `NonsmoothOptimization.not_isSpuriousStationaryPt_of_hasLocalQuadraticGrowth`,
  `NonsmoothOptimization.not_isSpuriousStationaryPt_of_hasLocalQuadraticGrowth_of_contDiff`,
  `NonsmoothOptimization.IsStronglyQuasarConvex.quadraticGrowth`,
  `NonsmoothOptimization.IsStronglyQuasarConvex.hasLocalQuadraticGrowth`,
  `NonsmoothOptimization.IsStronglyQuasarConvex.hasERealGlobalQuadraticGrowth`,
  `NonsmoothOptimization.IsStronglyQuasarConvex.hasRestrictedSecantIneqOn`: local quadratic growth,
  restricted secant inequality, and absence of spurious stationary points.

## Source correspondence

Read against `arXiv:2610.10927v1`:
- `\label{char:qconvex}`: `NonsmoothOptimization.isStronglyQuasarConvexOn_iff_gradient`,
  `NonsmoothOptimization.isStronglyQuasarConvex_iff_gradient`
- `\label{prop:wqcx-radial}`: `NonsmoothOptimization.radialAngularProduct`,
  `NonsmoothOptimization.isWeaklyQuasarConvex_radialAngularProduct`
- `\label{prop:quasar-ray}`, `\label{1d:char}`: `NonsmoothOptimization.raySlice`,
  `NonsmoothOptimization.isWeaklyQuasarConvex_iff_raySlice`,
  `NonsmoothOptimization.isWeaklyQuasarConvex_iff_raySlice_ineq`
- `\label{prop:quasar-sum}`: `NonsmoothOptimization.isWeaklyQuasarConvex_finset_sum`,
  `NonsmoothOptimization.isWeaklyQuasarConvex_sum_fin`
- `\label{prop:weak-quasar-shift}`: `NonsmoothOptimization.quasarQuadraticShift`,
  `NonsmoothOptimization.isWeaklyQuasarConvexOn_iff_isQuasarConvexOn_shift`,
  `NonsmoothOptimization.isWeaklyQuasarConvex_iff_isQuasarConvex_shift`
- `\label{prop:quasar-composition}`:
  `NonsmoothOptimization.IsWeaklyQuasarConvex.comp_continuousLinearMap`,
  `NonsmoothOptimization.IsWeaklyQuasarConvex.comp_linearMap`
- `\label{theo:quasar-sepa}`: `NonsmoothOptimization.isWeaklyQuasarConvex_piLp_sum_iff`
- `\label{theo:char}`: `NonsmoothOptimization.isWeaklyQuasarConvexOn_iff_clarkeGradSet`,
  `NonsmoothOptimization.isWeaklyQuasarConvex_iff_clarkeGradSet`
- `\label{cor:star-first_order}`: `NonsmoothOptimization.isWeaklyQuasarConvexOn_iff_gradient`,
  `NonsmoothOptimization.isWeaklyQuasarConvex_iff_gradient`,
  `NonsmoothOptimization.isWeaklyQuasarConvexOn_iff_gradient_of_contDiffOn`,
  `NonsmoothOptimization.isWeaklyQuasarConvex_iff_gradient_of_contDiff`
- `\label{prop:no_spurious_stationary_points}`:
  `NonsmoothOptimization.not_isSpuriousStationaryPt_of_hasLocalQuadraticGrowth`,
  `NonsmoothOptimization.not_isSpuriousStationaryPt_of_hasLocalQuadraticGrowth_of_contDiff`
- `\label{rem:alternative_sufficient_QG}`:
  `NonsmoothOptimization.IsStronglyQuasarConvex.quadraticGrowth`,
  `NonsmoothOptimization.IsStronglyQuasarConvex.hasLocalQuadraticGrowth`,
  `NonsmoothOptimization.IsStronglyQuasarConvex.hasERealGlobalQuadraticGrowth`,
  `NonsmoothOptimization.IsStronglyQuasarConvex.hasRestrictedSecantIneqOn`
- `\label{prop:LQG_WQC_implies_RSI}`:
  `NonsmoothOptimization.hasRestrictedSecantIneqOn_of_hasLocalQuadraticGrowth`,
  `NonsmoothOptimization.hasRestrictedSecantIneqOn_of_hasLocalQuadraticGrowth_of_contDiff`

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Gradient Pointwise

namespace NonsmoothOptimization

private lemma quadCoef_nonneg {γ lam : ℝ} (hγ : γ ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ (γ / 2) * lam * (1 - lam / (2 - γ)) := by
  have h2γ_pos : 0 < 2 - γ := by linarith [hγ.2]
  have h1 : 0 ≤ 1 - lam / (2 - γ) := by
    linarith [(div_le_one h2γ_pos).2 (hlam.2.trans (by linarith [hγ.2] : 1 ≤ 2 - γ))]
  have hγ0 : 0 ≤ γ := hγ.1.le; have hlam0 : 0 ≤ lam := hlam.1
  positivity

private lemma rpow_le_one_sub_mul {γ lam : ℝ} (hγ : γ ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) : (1 - lam) ^ γ ≤ 1 - γ * lam := by
  have hgm := Real.geom_mean_le_arith_mean2_weighted hγ.1.le (sub_nonneg.2 hγ.2)
    (sub_nonneg.2 hlam.2) zero_le_one (add_sub_cancel γ 1)
  rw [Real.one_rpow, mul_one] at hgm; linarith

/-! ### Radial–Angular Product Construction -/

section RadialAngularProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial–angular product `x ↦ if x = 0 then 0 else f ‖x‖ * g (‖x‖⁻¹ • x)`. -/
noncomputable def radialAngularProduct (f : ℝ → ℝ) (g : E → ℝ) (x : E) : ℝ :=
  @ite ℝ (x = 0) (Classical.propDecidable _) 0 (f ‖x‖ * g (‖x‖⁻¹ • x))

theorem radialAngularProduct_def (f : ℝ → ℝ) (g : E → ℝ) (x : E) :
    radialAngularProduct f g x =
      @ite ℝ (x = 0) (Classical.propDecidable _) 0 (f ‖x‖ * g (‖x‖⁻¹ • x)) := rfl

@[simp] theorem radialAngularProduct_zero (f : ℝ → ℝ) (g : E → ℝ) :
    radialAngularProduct f g 0 = 0 := by
  rw [radialAngularProduct_def]; exact ite_eq_left rfl

theorem radialAngularProduct_of_ne_zero (f : ℝ → ℝ) (g : E → ℝ) {x : E} (hx : x ≠ 0) :
    radialAngularProduct f g x = f ‖x‖ * g (‖x‖⁻¹ • x) := by
  rw [radialAngularProduct_def]; exact ite_eq_right hx

/-- If `0 ∈ argminUniv f`, `f 0 = 0`, and `0 ≤ g u` everywhere, then `0` minimizes
`radialAngularProduct f g` globally. -/
theorem zero_mem_argminUniv_radialAngularProduct {f : ℝ → ℝ} {g : E → ℝ}
    (hf0 : f 0 = 0) (hfmin : (0 : ℝ) ∈ argminUniv f) (hg : ∀ u : E, 0 ≤ g u) :
    (0 : E) ∈ argminUniv (radialAngularProduct f g) := by
  rw [mem_argminUniv_iff]; intro x; rw [radialAngularProduct_zero]
  by_cases hx : x = 0
  · subst hx; rw [radialAngularProduct_zero]
  · rw [radialAngularProduct_of_ne_zero f g hx]
    have hfx : 0 ≤ f ‖x‖ := by linarith [(mem_argminUniv_iff.1 hfmin) ‖x‖, hf0]
    exact mul_nonneg hfx (hg (‖x‖⁻¹ • x))

/-- Radial–angular scaling preserves weak quasar-convexity at `0` with modulus `M * ρ`. -/
theorem isWeaklyQuasarConvex_radialAngularProduct {f : ℝ → ℝ} {g : E → ℝ} {ρ γ M : ℝ}
    (hf0 : f 0 = 0) (hf : IsWeaklyQuasarConvex ρ γ f 0) (hM : 0 < M)
    (hg : ∀ u : E, 1 ≤ g u ∧ g u ≤ M) :
    IsWeaklyQuasarConvex (M * ρ) γ (radialAngularProduct f g) 0 := by
  rcases isWeaklyQuasarConvex_iff.1 hf with ⟨hρ, hγ, hfmin, hfor⟩
  have hmin0 := zero_mem_argminUniv_radialAngularProduct (g := g) hf0 hfmin fun u ↦ by
    linarith [(hg u).1]
  refine isWeaklyQuasarConvex_iff.2 ⟨mul_nonneg hM.le hρ, hγ, hmin0, fun x lam hlam ↦ ?_⟩
  rw [smul_zero, zero_add, radialAngularProduct_zero, mul_zero, zero_add, sub_zero]
  by_cases hx : x = 0
  · subst hx; simp [radialAngularProduct_zero]
  · rcases eq_or_lt_of_le hlam.2 with rfl | hlam1
    · rw [sub_self, zero_smul, radialAngularProduct_zero]
      have hx_nn : 0 ≤ radialAngularProduct f g x := by
        simpa [radialAngularProduct_zero] using (mem_argminUniv_iff.1 hmin0) x
      have hqc := quadCoef_nonneg hγ hlam
      have hcoef : 0 ≤ (γ * (M * ρ) / 2) * 1 * (1 - 1 / (2 - γ)) * ‖x‖ ^ 2 := by
        rw [show (γ * (M * ρ) / 2) * 1 * (1 - 1 / (2 - γ)) =
          (M * ρ) * ((γ / 2) * 1 * (1 - 1 / (2 - γ))) by ring]; positivity
      nlinarith [hγ.2]
    · have h1lam_pos : 0 < 1 - lam := sub_pos.2 hlam1
      have hsmul_ne : (1 - lam) • x ≠ 0 := smul_ne_zero h1lam_pos.ne' hx
      have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hunit : ‖(1 - lam) • x‖⁻¹ • ((1 - lam) • x) = ‖x‖⁻¹ • x := by
        rw [norm_smul, Real.norm_of_nonneg h1lam_pos.le, mul_inv_rev, smul_smul]
        congr 1; field_simp
      rw [radialAngularProduct_of_ne_zero f g hsmul_ne, radialAngularProduct_of_ne_zero f g hx,
        hunit, norm_smul, Real.norm_of_nonneg h1lam_pos.le]
      have hfineq := hfor ‖x‖ lam hlam
      simp only [smul_eq_mul, mul_zero, zero_add, hf0, sub_zero] at hfineq
      rw [Real.norm_of_nonneg (norm_nonneg x)] at hfineq
      set u : E := ‖x‖⁻¹ • x
      have hguM : g u ≤ M := (hg u).2
      have hgu_nn : 0 ≤ g u := by linarith [(hg u).1]
      have hmul := mul_le_mul_of_nonneg_right hfineq hgu_nn
      have hqc := quadCoef_nonneg hγ hlam
      have hquad_nn : 0 ≤ (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖x‖ ^ 2 := by
        rw [show (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) =
          ρ * ((γ / 2) * lam * (1 - lam / (2 - γ))) by ring]; positivity
      have hle_M : (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖x‖ ^ 2 * g u ≤
          (γ * (M * ρ) / 2) * lam * (1 - lam / (2 - γ)) * ‖x‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left hguM hquad_nn).trans_eq (by ring)
      linarith

end RadialAngularProduct

/-! ### Ray Restriction Characterization -/

section RaySlice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ray restriction `t ↦ h (xBar + t • d)` starting at `xBar` along direction `d`. -/
def raySlice (h : E → ℝ) (xBar d : E) (t : ℝ) : ℝ := h (xBar + t • d)

theorem raySlice_def (h : E → ℝ) (xBar d : E) (t : ℝ) :
    raySlice h xBar d t = h (xBar + t • d) := rfl

@[simp] theorem raySlice_apply (h : E → ℝ) (xBar d : E) (t : ℝ) :
    raySlice h xBar d t = h (xBar + t • d) := rfl

theorem raySlice_zero (h : E → ℝ) (xBar d : E) : raySlice h xBar d 0 = h xBar := by simp

/-- Global `(ρ, γ)`-weak quasar-convexity of `h` at `xBar` is equivalent to `(ρ, γ)`-weak
quasar-convexity of every unit-ray slice `t ↦ h (xBar + t • d)` on `[0, ∞)` at `0`. -/
theorem isWeaklyQuasarConvex_iff_raySlice {h : E → ℝ} {xBar : E} {ρ γ : ℝ}
    (hρ : 0 ≤ ρ) (hγ : γ ∈ Set.Ioc 0 1) (hxBar : xBar ∈ argminUniv h) :
    IsWeaklyQuasarConvex ρ γ h xBar ↔
      ∀ d : E, ‖d‖ = 1 → IsWeaklyQuasarConvexOn ρ γ (Set.Ici (0 : ℝ)) (raySlice h xBar d) 0 := by
  constructor
  · intro hh d hd
    have hfor := (isWeaklyQuasarConvex_iff.1 hh).2.2.2
    refine isWeaklyQuasarConvexOn_iff.2 ⟨hρ, hγ, ⟨le_rfl, fun t _ ↦ ?_⟩, fun t ht lam hlam ↦ ?_⟩
    · simpa [raySlice_zero] using (mem_argminUniv_iff.1 hxBar) (xBar + t • d)
    · have ht0 : 0 ≤ t := ht
      refine ⟨by simpa [smul_eq_mul] using mul_nonneg (sub_nonneg.2 hlam.2) ht0, ?_⟩
      have hcombo : lam • xBar + (1 - lam) • (xBar + t • d) =
          xBar + (lam * 0 + (1 - lam) * t) • d := by
        rw [mul_zero, zero_add, smul_add, smul_smul, ← add_assoc, ← add_smul, add_sub_cancel,
          one_smul]
      have hnorm : ‖(xBar + t • d) - xBar‖ = t := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0, hd, mul_one]
      have hineq := hfor (xBar + t • d) lam hlam
      rw [hcombo, hnorm] at hineq
      simpa [raySlice_apply, smul_eq_mul] using hineq
  · intro hray
    refine isWeaklyQuasarConvex_iff.2 ⟨hρ, hγ, hxBar, fun x lam hlam ↦ ?_⟩
    by_cases hx : x = xBar
    · subst hx
      rw [← add_smul, add_sub_cancel, one_smul, sub_self, norm_zero, zero_pow two_ne_zero,
        mul_zero, add_zero]; linarith
    · set t : ℝ := ‖x - xBar‖
      have ht_pos : 0 < t := norm_pos_iff.2 (sub_ne_zero.2 hx)
      set d : E := t⁻¹ • (x - xBar)
      have hd : ‖d‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht_pos.le), inv_mul_cancel₀ ht_pos.ne']
      have hxd : xBar + t • d = x := by
        rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul, add_sub_cancel]
      have hcombo : lam • xBar + (1 - lam) • x = xBar + (lam • (0 : ℝ) + (1 - lam) • t) • d := by
        rw [smul_zero, zero_add, ← hxd, smul_add, smul_smul, ← add_assoc, ← add_smul,
          add_sub_cancel, one_smul, smul_eq_mul]
      have hineq := ((isWeaklyQuasarConvexOn_iff.1 (hray d hd)).2.2.2 t ht_pos.le lam hlam).2
      simp only [raySlice_apply, zero_smul, add_zero, sub_zero, Real.norm_eq_abs, sq_abs] at hineq
      rw [hxd] at hineq; rw [hcombo]; exact hineq

/-- Explicit inequality form of the ray-slice characterization of weak quasar-convexity. -/
theorem isWeaklyQuasarConvex_iff_raySlice_ineq {h : E → ℝ} {xBar : E} {ρ γ : ℝ}
    (hρ : 0 ≤ ρ) (hγ : γ ∈ Set.Ioc 0 1) (hxBar : xBar ∈ argminUniv h) :
    IsWeaklyQuasarConvex ρ γ h xBar ↔
      ∀ d : E, ‖d‖ = 1 → ∀ t ≥ (0 : ℝ), ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        raySlice h xBar d ((1 - lam) * t) ≤ γ * lam * raySlice h xBar d 0 +
          (1 - γ * lam) * raySlice h xBar d t +
          (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * t ^ 2 := by
  rw [isWeaklyQuasarConvex_iff_raySlice hρ hγ hxBar]
  refine forall₂_congr fun d _ ↦ ?_
  rw [isWeaklyQuasarConvexOn_iff]
  refine ⟨fun ⟨_, _, _, hfor⟩ t ht lam hlam ↦ ?_,
    fun hfor ↦ ⟨hρ, hγ, ⟨le_rfl, fun t _ ↦ ?_⟩, fun t ht lam hlam ↦ ?_⟩⟩
  · simpa [smul_eq_mul, Real.norm_eq_abs, sq_abs] using (hfor t ht lam hlam).2
  · simpa [raySlice_zero] using (mem_argminUniv_iff.1 hxBar) (xBar + t • d)
  · exact ⟨by simpa [smul_eq_mul] using mul_nonneg (sub_nonneg.2 hlam.2) ht,
      by simpa [smul_eq_mul, Real.norm_eq_abs, sq_abs] using hfor t ht lam hlam⟩

end RaySlice

/-! ### Nonnegative Linear Combinations -/

section LinearCombinations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonnegative finite linear combinations preserve weak quasar-convexity at a shared global
minimizer `xBar`, with modulus `∑ i ∈ s, α i * ρ i`. -/
theorem isWeaklyQuasarConvex_finset_sum {ι : Type*} (s : Finset ι)
    {ρ α : ι → ℝ} {γ : ℝ} {h : ι → E → ℝ} {xBar : E} (hγ : γ ∈ Set.Ioc 0 1)
    (hh : ∀ i ∈ s, IsWeaklyQuasarConvex (ρ i) γ (h i) xBar)
    (hα : ∀ i ∈ s, 0 ≤ α i) :
    IsWeaklyQuasarConvex (∑ i ∈ s, α i * ρ i) γ (fun x ↦ ∑ i ∈ s, α i * h i x) xBar := by
  have hρ_nn : 0 ≤ ∑ i ∈ s, α i * ρ i :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hα i hi) (isWeaklyQuasarConvex_iff.1 (hh i hi)).1
  have hmin : xBar ∈ argminUniv (fun x ↦ ∑ i ∈ s, α i * h i x) :=
    mem_argminUniv_iff.2 fun y ↦ Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left
        ((mem_argminUniv_iff.1 (isWeaklyQuasarConvex_iff.1 (hh i hi)).2.2.1) y) (hα i hi)
  refine isWeaklyQuasarConvex_iff.2 ⟨hρ_nn, hγ, hmin, fun x lam hlam ↦ ?_⟩
  have hsum_le : (∑ i ∈ s, α i * h i (lam • xBar + (1 - lam) • x)) ≤
      ∑ i ∈ s, α i * (γ * lam * h i xBar + (1 - γ * lam) * h i x +
        (γ * ρ i / 2) * lam * (1 - lam / (2 - γ)) * ‖x - xBar‖ ^ 2) :=
    Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
      ((isWeaklyQuasarConvex_iff.1 (hh i hi)).2.2.2 x lam hlam) (hα i hi)
  refine hsum_le.trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · congr 1 <;> [rw [Finset.mul_sum]; rw [Finset.mul_sum]] <;>
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [show (γ * (∑ i ∈ s, α i * ρ i) / 2) * lam * (1 - lam / (2 - γ)) * ‖x - xBar‖ ^ 2 =
        (∑ i ∈ s, α i * ρ i) * ((γ / 2) * lam * (1 - lam / (2 - γ)) * ‖x - xBar‖ ^ 2) by ring,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Specialization of `isWeaklyQuasarConvex_finset_sum` to `Fin m`. -/
theorem isWeaklyQuasarConvex_sum_fin {m : ℕ} {ρ α : Fin m → ℝ} {γ : ℝ}
    {h : Fin m → E → ℝ} {xBar : E} (hγ : γ ∈ Set.Ioc 0 1)
    (hh : ∀ i : Fin m, IsWeaklyQuasarConvex (ρ i) γ (h i) xBar)
    (hα : ∀ i : Fin m, 0 ≤ α i) :
    IsWeaklyQuasarConvex (∑ i : Fin m, α i * ρ i) γ (fun x ↦ ∑ i : Fin m, α i * h i x) xBar :=
  isWeaklyQuasarConvex_finset_sum Finset.univ hγ (fun i _ ↦ hh i) (fun i _ ↦ hα i)

end LinearCombinations

/-! ### Quadratic Shift Equivalence -/

section QuadraticShift

variable {E : Type*} [NormedAddCommGroup E]

/-- Quadratic shift `x ↦ h x + (γ * ρ / (2 * (2 - γ))) * ‖x - xBar‖ ^ 2`. -/
noncomputable def quasarQuadraticShift (ρ γ : ℝ) (h : E → ℝ) (xBar x : E) : ℝ :=
  h x + (γ * ρ / (2 * (2 - γ))) * ‖x - xBar‖ ^ 2

theorem quasarQuadraticShift_def (ρ γ : ℝ) (h : E → ℝ) (xBar x : E) :
    quasarQuadraticShift ρ γ h xBar x = h x + (γ * ρ / (2 * (2 - γ))) * ‖x - xBar‖ ^ 2 := rfl

@[simp] theorem quasarQuadraticShift_apply (ρ γ : ℝ) (h : E → ℝ) (xBar x : E) :
    quasarQuadraticShift ρ γ h xBar x = h x + (γ * ρ / (2 * (2 - γ))) * ‖x - xBar‖ ^ 2 := rfl

/-- If `xBar ∈ argminOn K h`, `0 ≤ ρ`, and `γ ∈ Ioc 0 1`, then `xBar` also minimizes
`quasarQuadraticShift ρ γ h xBar` on `K`. -/
theorem mem_argminOn_quasarQuadraticShift {ρ γ : ℝ} {K : Set E} {h : E → ℝ} {xBar : E}
    (hρ : 0 ≤ ρ) (hγ : γ ∈ Set.Ioc 0 1) (hxBar : xBar ∈ argminOn K h) :
    xBar ∈ argminOn K (quasarQuadraticShift ρ γ h xBar) := by
  rcases mem_argminOn_iff.1 hxBar with ⟨hxBarK, hmin⟩
  refine mem_argminOn_iff.2 ⟨hxBarK, fun y hy ↦ ?_⟩
  have h2γ : 0 < 2 - γ := by linarith [hγ.2]
  have hc : 0 ≤ γ * ρ / (2 * (2 - γ)) := div_nonneg (mul_nonneg hγ.1.le hρ) (by positivity)
  have hsq : 0 ≤ (γ * ρ / (2 * (2 - γ))) * ‖y - xBar‖ ^ 2 := mul_nonneg hc (sq_nonneg _)
  simp only [quasarQuadraticShift_apply, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
    add_zero]
  linarith [hmin y hy]

/-- Global minimizer preservation under `quasarQuadraticShift`. -/
theorem mem_argminUniv_quasarQuadraticShift {ρ γ : ℝ} {h : E → ℝ} {xBar : E}
    (hρ : 0 ≤ ρ) (hγ : γ ∈ Set.Ioc 0 1) (hxBar : xBar ∈ argminUniv h) :
    xBar ∈ argminUniv (quasarQuadraticShift ρ γ h xBar) := by
  rw [← argminOn_univ] at hxBar ⊢; exact mem_argminOn_quasarQuadraticShift hρ hγ hxBar

variable [NormedSpace ℝ E]

/-- On any set `K`, `h` is `(ρ, γ)`-weakly quasar-convex at `xBar` if and only if
`quasarQuadraticShift ρ γ h xBar` is `γ`-quasar-convex at `xBar`. -/
theorem isWeaklyQuasarConvexOn_iff_isQuasarConvexOn_shift {ρ γ : ℝ} {K : Set E} {h : E → ℝ}
    {xBar : E} (hρ : 0 ≤ ρ) (hγ : γ ∈ Set.Ioc 0 1) (hxBar : xBar ∈ argminOn K h) :
    IsWeaklyQuasarConvexOn ρ γ K h xBar ↔
      IsQuasarConvexOn γ K (quasarQuadraticShift ρ γ h xBar) xBar := by
  have hxBar_shift := mem_argminOn_quasarQuadraticShift hρ hγ hxBar
  have h2γ_ne : 2 - γ ≠ 0 := by linarith [hγ.2]
  rw [isWeaklyQuasarConvexOn_iff, isQuasarConvexOn_iff]
  have hnorm_eq : ∀ (x : E) (lam : ℝ),
      ‖lam • xBar + (1 - lam) • x - xBar‖ ^ 2 = (1 - lam) ^ 2 * ‖x - xBar‖ ^ 2 := fun x lam ↦ by
    rw [show (lam • xBar + (1 - lam) • x) - xBar = (1 - lam) • (x - xBar) by module,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hcoef : ∀ lam : ℝ, (γ * ρ / (2 * (2 - γ))) * ((1 - γ * lam) - (1 - lam) ^ 2) =
      (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) := fun lam ↦ by field_simp; ring
  refine ⟨fun ⟨_, _, _, hfor⟩ ↦ ⟨hγ, hxBar_shift, fun x hx lam hlam ↦ ?_⟩,
    fun ⟨_, _, hfor⟩ ↦ ⟨hρ, hγ, hxBar, fun x hx lam hlam ↦ ?_⟩⟩
  · obtain ⟨hmem, hineq⟩ := hfor x hx lam hlam
    refine ⟨hmem, ?_⟩
    simp only [quasarQuadraticShift_apply, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
      add_zero, hnorm_eq]
    nlinarith [hcoef lam]
  · obtain ⟨hmem, hineq⟩ := hfor x hx lam hlam
    refine ⟨hmem, ?_⟩
    simp only [quasarQuadraticShift_apply, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
      add_zero, hnorm_eq] at hineq
    nlinarith [hcoef lam]

/-- Global equivalence between `(ρ, γ)`-weak quasar-convexity of `h` at `xBar` and
`γ`-quasar-convexity of `quasarQuadraticShift ρ γ h xBar` at `xBar`. -/
theorem isWeaklyQuasarConvex_iff_isQuasarConvex_shift {ρ γ : ℝ} {h : E → ℝ} {xBar : E}
    (hρ : 0 ≤ ρ) (hγ : γ ∈ Set.Ioc 0 1) (hxBar : xBar ∈ argminUniv h) :
    IsWeaklyQuasarConvex ρ γ h xBar ↔
      IsQuasarConvex γ (quasarQuadraticShift ρ γ h xBar) xBar := by
  rw [isWeaklyQuasarConvex_def, isQuasarConvex_def]
  exact isWeaklyQuasarConvexOn_iff_isQuasarConvexOn_shift hρ hγ (by simpa using hxBar)

end QuadraticShift

/-! ### Linear Composition -/

section LinearComposition

/-- Precomposition with a continuous linear map `A : E →L[ℝ] F` mapping `xBar` to `yBar`
preserves weak quasar-convexity with scaled modulus `ρ * ‖A‖ ^ 2`. -/
theorem IsWeaklyQuasarConvex.comp_continuousLinearMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ γ : ℝ} {h : F → ℝ} {yBar : F} (hh : IsWeaklyQuasarConvex ρ γ h yBar)
    (A : E →L[ℝ] F) {xBar : E} (hAx : A xBar = yBar) :
    IsWeaklyQuasarConvex (ρ * ‖A‖ ^ 2) γ (fun x ↦ h (A x)) xBar := by
  rcases isWeaklyQuasarConvex_iff.1 hh with ⟨hρ, hγ, hyBar, hfor⟩
  have hmin : xBar ∈ argminUniv (fun x ↦ h (A x)) :=
    mem_argminUniv_iff.2 fun x ↦ by rw [hAx]; exact (mem_argminUniv_iff.1 hyBar) (A x)
  refine isWeaklyQuasarConvex_iff.2 ⟨mul_nonneg hρ (sq_nonneg _), hγ, hmin, fun x lam hlam ↦ ?_⟩
  have hcomp : A (lam • xBar + (1 - lam) • x) = lam • yBar + (1 - lam) • A x := by
    rw [map_add, map_smul, map_smul, hAx]
  have hineq := hfor (A x) lam hlam
  rw [← hcomp, ← hAx] at hineq
  have hnorm_sq : ‖A x - A xBar‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖x - xBar‖ ^ 2 := by
    rw [← map_sub, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (x - xBar)) 2
  have hcoef : (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖A x - A xBar‖ ^ 2 ≤
      (γ * (ρ * ‖A‖ ^ 2) / 2) * lam * (1 - lam / (2 - γ)) * ‖x - xBar‖ ^ 2 := by
    rw [show (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) =
        ρ * ((γ / 2) * lam * (1 - lam / (2 - γ))) by ring,
      show (γ * (ρ * ‖A‖ ^ 2) / 2) * lam * (1 - lam / (2 - γ)) * ‖x - xBar‖ ^ 2 =
        ρ * ((γ / 2) * lam * (1 - lam / (2 - γ))) * (‖A‖ ^ 2 * ‖x - xBar‖ ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left hnorm_sq (mul_nonneg hρ (quadCoef_nonneg hγ hlam))
  linarith

/-- Finite-dimensional linear-map composition rule for weak quasar-convexity. -/
theorem IsWeaklyQuasarConvex.comp_linearMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ γ : ℝ} {h : F → ℝ} {yBar : F} (hh : IsWeaklyQuasarConvex ρ γ h yBar)
    (A : E →ₗ[ℝ] F) {xBar : E} (hAx : A xBar = yBar) :
    IsWeaklyQuasarConvex (ρ * ‖A.toContinuousLinearMap‖ ^ 2) γ (fun x ↦ h (A x)) xBar := by
  simpa only [LinearMap.coe_toContinuousLinearMap'] using
    hh.comp_continuousLinearMap A.toContinuousLinearMap (by simpa using hAx)

end LinearComposition

/-! ### Separable Sums on `PiLp 2` -/

section SeparableSum

/-- A separable sum `x ↦ ∑ i, h_i i (x i)` on `PiLp 2 E` is `(ρ, γ)`-weakly quasar-convex at
`xBar` if and only if each component `h_i i` is `(ρ, γ)`-weakly quasar-convex at `xBar i` with
the same parameters `ρ ≥ 0` and `γ ∈ (0, 1]`. -/
theorem isWeaklyQuasarConvex_piLp_sum_iff {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : γ ∈ Set.Ioc 0 1) (h_i : ∀ i, E i → ℝ) (xBar : PiLp 2 E) :
    IsWeaklyQuasarConvex ρ γ (fun x : PiLp 2 E ↦ ∑ i, h_i i (x i)) xBar ↔
      ∀ i, IsWeaklyQuasarConvex ρ γ (h_i i) (xBar i) := by
  classical
  constructor
  · intro hh i
    rcases isWeaklyQuasarConvex_iff.1 hh with ⟨_, _, hmin, hfor⟩
    have hsplit : ∀ f : ι → ℝ, ∑ j, f j = f i + ∑ j ∈ Finset.univ.erase i, f j := fun f ↦
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).symm
    have hi_min : xBar i ∈ argminUniv (h_i i) := by
      refine mem_argminUniv_iff.2 fun y ↦ ?_
      let x : PiLp 2 E := (WithLp.equiv 2 (∀ j, E j)).symm (Function.update xBar i y)
      have hx_le := (mem_argminUniv_iff.1 hmin) x
      rw [hsplit (fun j ↦ h_i j (xBar j)), hsplit (fun j ↦ h_i j (x j))] at hx_le
      have hx_i : x i = y := by simp [x]
      have hx_ne : ∑ j ∈ Finset.univ.erase i, h_i j (x j) =
          ∑ j ∈ Finset.univ.erase i, h_i j (xBar j) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [x, Function.update_of_ne (Finset.mem_erase.1 hj).1]
      rw [hx_i, hx_ne] at hx_le; linarith
    refine isWeaklyQuasarConvex_iff.2 ⟨hρ, hγ, hi_min, fun y lam hlam ↦ ?_⟩
    let x : PiLp 2 E := (WithLp.equiv 2 (∀ j, E j)).symm (Function.update xBar i y)
    have hineq := hfor x lam hlam
    have hx_i : x i = y := by simp [x]
    have hx_ne : ∀ j, j ≠ i → x j = xBar j := fun j hji ↦ by simp [x, Function.update_of_ne hji]
    have hnorm_sq : ‖x - xBar‖ ^ 2 = ‖y - xBar i‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [PiLp.sub_apply, hx_i]
      have h0 : ∑ j ∈ Finset.univ.erase i, ‖x j - xBar j‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [hx_ne j (Finset.mem_erase.1 hj).1, sub_self, norm_zero, zero_pow two_ne_zero]
      linarith
    rw [hnorm_sq, hsplit (fun j ↦ h_i j ((lam • xBar + (1 - lam) • x) j)),
      hsplit (fun j ↦ h_i j (xBar j)), hsplit (fun j ↦ h_i j (x j))] at hineq
    have hleft_i : (lam • xBar + (1 - lam) • x) i = lam • xBar i + (1 - lam) • y := by simp [hx_i]
    have hleft_ne : ∑ j ∈ Finset.univ.erase i, h_i j ((lam • xBar + (1 - lam) • x) j) =
        ∑ j ∈ Finset.univ.erase i, h_i j (xBar j) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [hx_ne j (Finset.mem_erase.1 hj).1, ← add_smul]
    have hright_ne : ∑ j ∈ Finset.univ.erase i, h_i j (x j) =
        ∑ j ∈ Finset.univ.erase i, h_i j (xBar j) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hx_ne j (Finset.mem_erase.1 hj).1]
    rw [hleft_i, hleft_ne, hx_i, hright_ne] at hineq; linarith
  · intro hcomp
    have hmin : xBar ∈ argminUniv (fun x : PiLp 2 E ↦ ∑ i, h_i i (x i)) :=
      mem_argminUniv_iff.2 fun x ↦ Finset.sum_le_sum fun i _ ↦
        (mem_argminUniv_iff.1 (isWeaklyQuasarConvex_iff.1 (hcomp i)).2.2.1) (x i)
    refine isWeaklyQuasarConvex_iff.2 ⟨hρ, hγ, hmin, fun x lam hlam ↦ ?_⟩
    have hsum_le : (∑ i, h_i i ((lam • xBar + (1 - lam) • x) i)) ≤
        ∑ i, (γ * lam * h_i i (xBar i) + (1 - γ * lam) * h_i i (x i) +
          (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖x i - xBar i‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ by
        simpa using (isWeaklyQuasarConvex_iff.1 (hcomp i)).2.2.2 (x i) lam hlam
    refine hsum_le.trans_eq ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hnorm_sq : ‖x - xBar‖ ^ 2 = ∑ i, ‖x i - xBar i‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp
    rw [hnorm_sq]

end SeparableSum

/-! ### Clarke First-Order Characterization -/

section ClarkeFirstOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma clarkeGradSet_eq_clarkeGradSubdiff (f : H → ℝ) (x : H) :
    clarkeGradSet f x = VariationalAnalysis.clarkeGradSubdiff f x := by
  ext v; rw [mem_clarkeGradSet_iff, VariationalAnalysis.mem_clarkeGradSubdiff_iff]
  have hdual : InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by ext u; simp
  rw [hdual]

omit [CompleteSpace H] in
private lemma isLocallyLipschitzAt_of_hasStrictFDerivAt' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (hf : HasStrictFDerivAt f L x) :
    VariationalAnalysis.IsLocallyLipschitzAt f x := by
  obtain ⟨K, U, hU, hlip⟩ := hf.exists_lipschitzOnWith
  exact ⟨(K : ℝ), VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
    ⟨U, hU, hlip⟩⟩

omit [CompleteSpace H] in
private lemma hasStrictFDerivAt_mul_norm_sq_sub (c : ℝ) (xBar x : H) :
    HasStrictFDerivAt (fun z : H ↦ c * ‖z - xBar‖ ^ 2) (innerSL ℝ ((2 * c) • (x - xBar))) x := by
  have h := ((hasStrictFDerivAt_norm_sq (x - xBar)).comp x
    ((hasStrictFDerivAt_id x).sub_const xBar)).const_mul c
  exact (fun {f' : H →L[ℝ] ℝ} (h' : HasStrictFDerivAt (fun z : H ↦ c * ‖z - xBar‖ ^ 2) f' x)
      (heq : f' = innerSL ℝ ((2 * c) • (x - xBar))) ↦ heq ▸ h') h (by ext v; simp; ring)

private lemma clarkeGradSet_quasarQuadraticShift {ρ γ : ℝ} {h : H → ℝ} {xBar x : H} :
    clarkeGradSet (quasarQuadraticShift ρ γ h xBar) x =
      clarkeGradSet h x + ({(2 * (γ * ρ / (2 * (2 - γ)))) • (x - xBar)} : Set H) := by
  set c : ℝ := γ * ρ / (2 * (2 - γ))
  have hsum : quasarQuadraticShift ρ γ h xBar = h + fun z ↦ c * ‖z - xBar‖ ^ 2 := by
    ext z; simp [quasarQuadraticShift_apply, c]
  rw [clarkeGradSet_eq_clarkeGradSubdiff, clarkeGradSet_eq_clarkeGradSubdiff, hsum]
  exact VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt
    (hasStrictFDerivAt_mul_norm_sq_sub c xBar x)

omit [CompleteSpace H] in
private lemma shift_firstOrder_iff {ρ γ : ℝ} (hγ0 : γ ≠ 0) (h2γ : 2 - γ ≠ 0)
    (h : H → ℝ) (xBar x v : H) :
    quasarQuadraticShift ρ γ h xBar x +
        (1 / γ) * ⟪v + (2 * (γ * ρ / (2 * (2 - γ)))) • (x - xBar), xBar - x⟫_ℝ ≤
          quasarQuadraticShift ρ γ h xBar xBar ↔
      h x + (1 / γ) * ⟪v, xBar - x⟫_ℝ - (ρ / 2) * ‖x - xBar‖ ^ 2 ≤ h xBar := by
  set c : ℝ := γ * ρ / (2 * (2 - γ))
  have h1 : ⟪(2 * c) • (x - xBar), xBar - x⟫_ℝ = -(2 * c) * ‖x - xBar‖ ^ 2 := by
    rw [real_inner_smul_left, show xBar - x = -(x - xBar) by abel, inner_neg_right,
      real_inner_self_eq_norm_sq]; ring
  have hin : ⟪v + (2 * c) • (x - xBar), xBar - x⟫_ℝ =
      ⟪v, xBar - x⟫_ℝ - 2 * c * ‖x - xBar‖ ^ 2 := by rw [inner_add_left, h1]; ring
  have hcoef : c - (1 / γ) * (2 * c) = -(ρ / 2) := by
    dsimp [c]; field_simp [hγ0, h2γ]; ring
  simp only [quasarQuadraticShift_apply, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
    add_zero, hin]
  have hid : (h x + c * ‖x - xBar‖ ^ 2) + (1 / γ) * (⟪v, xBar - x⟫_ℝ - 2 * c * ‖x - xBar‖ ^ 2) =
      h x + (1 / γ) * ⟪v, xBar - x⟫_ℝ - (ρ / 2) * ‖x - xBar‖ ^ 2 := by
    linear_combination ‖x - xBar‖ ^ 2 * hcoef
  rw [hid]

private lemma clarkeGradSet_sub_const (g : H → ℝ) (a : ℝ) (x : H) :
    clarkeGradSet (fun z ↦ g z - a) x = clarkeGradSet g x := by
  have hdir : ∀ d : H, VariationalAnalysis.clarkeDirDeriv (fun z ↦ g z - a) x d =
      VariationalAnalysis.clarkeDirDeriv g x d := fun d ↦ by
    rw [VariationalAnalysis.clarkeDirDeriv_def, VariationalAnalysis.clarkeDirDeriv_def]
    congr 1; ext p; congr 2; ring
  ext v; rw [mem_clarkeGradSet_iff_forall_inner_le, mem_clarkeGradSet_iff_forall_inner_le]
  exact forall_congr' fun d ↦ by rw [hdir d]

omit [CompleteSpace H] in
private lemma isLocallyLipschitzAt_mul_real {f g : ℝ → ℝ} {t : ℝ}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f t)
    (hg : VariationalAnalysis.IsLocallyLipschitzAt g t) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun s ↦ f s * g s) t := by
  rcases hf with ⟨Kf, hKf0, Uf, hUf, hlipf⟩
  rcases hg with ⟨Kg, hKg0, Ug, hUg, hlipg⟩
  have hcontf := VariationalAnalysis.IsLocallyLipschitzWithAt.continuousAt ⟨hKf0, Uf, hUf, hlipf⟩
  have hcontg := VariationalAnalysis.IsLocallyLipschitzWithAt.continuousAt ⟨hKg0, Ug, hUg, hlipg⟩
  have hbddf : ∀ᶠ s in 𝓝 t, |f s| ≤ |f t| + 1 :=
    (hcontf.abs.eventually (gt_mem_nhds (by linarith : |f t| < |f t| + 1))).mono fun _ h ↦ h.le
  have hbddg : ∀ᶠ s in 𝓝 t, |g s| ≤ |g t| + 1 :=
    (hcontg.abs.eventually (gt_mem_nhds (by linarith : |g t| < |g t| + 1))).mono fun _ h ↦ h.le
  let M : ℝ := (|f t| + 1) * Kg + (|g t| + 1) * Kf
  refine ⟨M, by positivity, Uf ∩ Ug ∩ ({s | |f s| ≤ |f t| + 1} ∩ {s | |g s| ≤ |g t| + 1}),
    Filter.inter_mem (Filter.inter_mem hUf hUg) (Filter.inter_mem hbddf hbddg),
    fun y hy z hz ↦ ?_⟩
  have hsplit : f y * g y - f z * g z = f y * (g y - g z) + (f y - f z) * g z := by ring
  calc |f y * g y - f z * g z|
      = |f y * (g y - g z) + (f y - f z) * g z| := by rw [hsplit]
    _ ≤ |f y * (g y - g z)| + |(f y - f z) * g z| := abs_add_le _ _
    _ = |f y| * |g y - g z| + |f y - f z| * |g z| := by rw [abs_mul, abs_mul]
    _ ≤ (|f t| + 1) * (Kg * ‖y - z‖) + (Kf * ‖y - z‖) * (|g t| + 1) :=
        add_le_add (mul_le_mul hy.2.1 (hlipg y hy.1.2 z hz.1.2) (abs_nonneg _) (by positivity))
          (mul_le_mul (hlipf y hy.1.1 z hz.1.1) hz.2.2 (abs_nonneg _) (by positivity))
    _ = M * ‖y - z‖ := by dsimp [M]; ring

omit [CompleteSpace H] in
private lemma isLocallyLipschitzAt_comp_line {g : H → ℝ} {xBar x : H} {t : ℝ}
    (hg : VariationalAnalysis.IsLocallyLipschitzAt g (xBar + t • (x - xBar))) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun s : ℝ ↦ g (xBar + s • (x - xBar))) t := by
  rcases hg with ⟨K, hK0, U, hU, hlip⟩
  let γ : ℝ → H := fun s ↦ xBar + s • (x - xBar)
  refine ⟨K * ‖x - xBar‖, mul_nonneg hK0 (norm_nonneg _), γ ⁻¹' U,
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds hU,
    fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  have hdiff : γ s₁ - γ s₂ = (s₁ - s₂) • (x - xBar) := by
    simp only [γ]; rw [add_sub_add_left_eq_sub, ← sub_smul]
  calc |g (γ s₁) - g (γ s₂)| ≤ K * ‖γ s₁ - γ s₂‖ := hlip _ hs₁ _ hs₂
    _ = K * ‖(s₁ - s₂) • (x - xBar)‖ := by rw [hdiff]
    _ = (K * ‖x - xBar‖) * ‖s₁ - s₂‖ := by rw [norm_smul]; ring

private lemma ereal_le_of_forall_pos_add {a b : EReal} (hb_top : b ≠ ⊤) (hb_bot : b ≠ ⊥)
    (h : ∀ δ : ℝ, 0 < δ → a ≤ b + (δ : EReal)) : a ≤ b := by
  cases a with
  | bot => exact bot_le
  | top =>
    have h1 := h 1 zero_lt_one; rw [← EReal.coe_toReal hb_top hb_bot, ← EReal.coe_add] at h1
    exact absurd h1 (not_le.2 (EReal.coe_lt_top _))
  | coe r =>
    rw [← EReal.coe_toReal hb_top hb_bot, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have h1 := h δ hδ
    rwa [← EReal.coe_toReal hb_top hb_bot, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1

private lemma tendsto_add_smul_nhdsGT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x d : E) : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • d) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 x) := by
  have hcont : Continuous (fun p : E × ℝ ↦ p.1 + p.2 • d) := by fun_prop
  have h0 : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • d) (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
    simpa using hcont.tendsto (x, (0 : ℝ))
  exact h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)

private lemma clarkeDirDeriv_mul_neg_one_le {f₁ φ : ℝ → ℝ} {f₁' t : ℝ}
    (hf₁ : HasStrictDerivAt f₁ f₁' t) (hf₁_nn : 0 ≤ f₁ t)
    (hφ : VariationalAnalysis.IsLocallyLipschitzAt φ t) :
    VariationalAnalysis.clarkeDirDeriv (fun s ↦ f₁ s * φ s) t (-1) ≤
      (f₁ t : EReal) * VariationalAnalysis.clarkeDirDeriv φ t (-1) +
        ((-f₁' * φ t : ℝ) : EReal) := by
  rcases hφ with ⟨K, hK0, U, hU, hlip⟩
  have hK_lip : VariationalAnalysis.IsLocallyLipschitzWithAt K φ t := ⟨hK0, U, hU, hlip⟩
  have hrhs_fin :
      ((f₁ t : EReal) * VariationalAnalysis.clarkeDirDeriv φ t (-1) + ((-f₁' * φ t : ℝ) : EReal)) ≠
          ⊤ ∧
        ((f₁ t : EReal) * VariationalAnalysis.clarkeDirDeriv φ t (-1) +
            ((-f₁' * φ t : ℝ) : EReal)) ≠ ⊥ := by
    rw [← hK_lip.coe_toReal_clarkeDirDeriv (-1), ← EReal.coe_mul, ← EReal.coe_add]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  refine ereal_le_of_forall_pos_add hrhs_fin.1 hrhs_fin.2 fun δ hδ ↦ ?_
  let q : ℝ × ℝ → ℝ := fun p ↦ (φ (p.1 + p.2 • (-1 : ℝ)) - φ p.1) / p.2
  have hshear := tendsto_add_smul_nhdsGT t (-1 : ℝ)
  have hpair_tend : Tendsto (fun p : ℝ × ℝ ↦ (p.1 + p.2 • (-1 : ℝ), p.1))
      (𝓝 t ×ˢ 𝓝[>] 0) (𝓝 (t, t)) := by
    rw [nhds_prod_eq]; exact hshear.prodMk (tendsto_fst (g := 𝓝[>] (0 : ℝ)))
  have h1 := (hf₁.hasDerivAt.continuousAt.tendsto.comp hshear).eventually
    (Metric.ball_mem_nhds (f₁ t) (by positivity : 0 < δ / (3 * (K + 1))))
  have h2_lip : ∀ᶠ p : ℝ × ℝ in 𝓝 t ×ˢ 𝓝[>] 0, |q p| ≤ K := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    filter_upwards [prod_mem_prod (Metric.ball_mem_nhds t (half_pos hr))
      (Ioo_mem_nhdsGT (half_pos hr))] with p ⟨hp1, ht0, ht1⟩
    have hp1U : p.1 ∈ U := hball (Metric.ball_subset_ball (half_le_self hr.le) hp1)
    have hp1' : |p.1 - t| < r / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hp1
    have hp2U : p.1 + p.2 • (-1 : ℝ) ∈ U := hball <| Metric.mem_ball.2 <| by
      rw [Real.dist_eq, show p.1 + p.2 • (-1 : ℝ) - t = (p.1 - t) - p.2 by simp; ring]
      exact (abs_sub _ _).trans_lt (by rw [abs_of_pos ht0]; linarith)
    rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
    have hl := hlip _ hp2U _ hp1U
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, show ‖(-1 : ℝ)‖ = 1 by simp,
      mul_one] at hl; linarith
  have h3 : ∀ᶠ p : ℝ × ℝ in 𝓝 t ×ˢ 𝓝[>] 0, |φ p.1| ≤ |φ t| + 1 :=
    ((hK_lip.continuousAt.abs.tendsto.comp tendsto_fst).eventually
      (gt_mem_nhds (by linarith))).mono fun _ h ↦ h.le
  have h4 := (hK_lip.continuousAt.tendsto.comp (tendsto_fst (g := 𝓝[>] (0 : ℝ)))).eventually
    (Metric.ball_mem_nhds (φ t) (by positivity : 0 < δ / (3 * (|f₁'| + 1))))
  let ε₂ : ℝ := δ / (3 * (|φ t| + 2))
  have h5 : ∀ᶠ p : ℝ × ℝ in 𝓝 t ×ˢ 𝓝[>] 0,
      |(f₁ (p.1 + p.2 • (-1 : ℝ)) - f₁ p.1) / p.2 + f₁'| ≤ ε₂ := by
    filter_upwards [hpair_tend.eventually (hf₁.isLittleO.bound (by positivity : 0 < ε₂)),
      prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with p hbd hp_pos
    have ht0 : 0 < p.2 := hp_pos.2
    rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, smul_eq_mul,
      show p.1 + p.2 * -1 - p.1 = -p.2 by ring, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_neg, abs_of_pos ht0] at hbd
    rw [smul_eq_mul, show (f₁ (p.1 + p.2 * -1) - f₁ p.1) / p.2 + f₁' =
      (f₁ (p.1 + p.2 * -1) - f₁ p.1 - (-p.2) * f₁') / p.2 by field_simp; ring,
      abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
    exact hbd
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 t ×ˢ 𝓝[>] 0,
      (((f₁ (p.1 + p.2 • (-1 : ℝ)) * φ (p.1 + p.2 • (-1 : ℝ)) - f₁ p.1 * φ p.1) / p.2 : ℝ) :
        EReal) ≤ (((f₁ t * q p + (-f₁' * φ t + δ) : ℝ) : EReal)) := by
    filter_upwards [h1, h2_lip, h3, h4, h5,
      prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))]
      with p hp1 hp2 hp3 hp4 hp5 hp_pos
    have hp0 : 0 < p.2 := hp_pos.2
    rw [EReal.coe_le_coe_iff]
    have hdecomp :
        (f₁ (p.1 + p.2 • (-1 : ℝ)) * φ (p.1 + p.2 • (-1 : ℝ)) - f₁ p.1 * φ p.1) / p.2 -
          (f₁ t * q p + (-f₁' * φ t)) =
        (f₁ (p.1 + p.2 • (-1 : ℝ)) - f₁ t) * q p +
          ((f₁ (p.1 + p.2 • (-1 : ℝ)) - f₁ p.1) / p.2 + f₁') * φ p.1 +
          (-f₁') * (φ p.1 - φ t) := by
      dsimp only [q]; field_simp [hp0.ne']; ring
    have ht1 : |(f₁ (p.1 + p.2 • (-1 : ℝ)) - f₁ t) * q p| < δ / 3 := by
      rw [abs_mul]
      calc |f₁ (p.1 + p.2 • (-1 : ℝ)) - f₁ t| * |q p|
          ≤ (δ / (3 * (K + 1))) * K := mul_le_mul hp1.le hp2 (abs_nonneg _) (by positivity)
        _ < (δ / (3 * (K + 1))) * (K + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = δ / 3 := by field_simp
    have ht2 : |((f₁ (p.1 + p.2 • (-1 : ℝ)) - f₁ p.1) / p.2 + f₁') * φ p.1| < δ / 3 := by
      rw [abs_mul]
      calc |(f₁ (p.1 + p.2 • (-1 : ℝ)) - f₁ p.1) / p.2 + f₁'| * |φ p.1|
          ≤ ε₂ * (|φ t| + 1) := mul_le_mul hp5 hp3 (abs_nonneg _) (by positivity)
        _ < ε₂ * (|φ t| + 2) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = δ / 3 := by dsimp [ε₂]; field_simp
    have ht3 : |(-f₁') * (φ p.1 - φ t)| < δ / 3 := by
      rw [abs_mul, abs_neg]
      calc |f₁'| * |φ p.1 - φ t|
          ≤ |f₁'| * (δ / (3 * (|f₁'| + 1))) := mul_le_mul_of_nonneg_left hp4.le (abs_nonneg _)
        _ < (|f₁'| + 1) * (δ / (3 * (|f₁'| + 1))) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = δ / 3 := by field_simp
    have htri := abs_add_three ((f₁ (p.1 + p.2 • (-1 : ℝ)) - f₁ t) * q p)
      (((f₁ (p.1 + p.2 • (-1 : ℝ)) - f₁ p.1) / p.2 + f₁') * φ p.1) ((-f₁') * (φ p.1 - φ t))
    linarith [(le_abs_self _).trans (hdecomp ▸ htri)]
  have hls : Filter.limsup (fun p : ℝ × ℝ ↦
      (((f₁ (p.1 + p.2 • (-1 : ℝ)) * φ (p.1 + p.2 • (-1 : ℝ)) - f₁ p.1 * φ p.1) / p.2 : ℝ) :
        EReal)) (𝓝 t ×ˢ 𝓝[>] 0) ≤
      Filter.limsup (fun p : ℝ × ℝ ↦ ((f₁ t * q p + (-f₁' * φ t + δ) : ℝ) : EReal))
        (𝓝 t ×ˢ 𝓝[>] 0) := by
    rw [Filter.limsup_eq, Filter.limsup_eq]
    exact sInf_le_sInf fun b hb ↦ (hev.and hb).mono fun x ⟨hx1, hx2⟩ ↦ hx1.trans hx2
  rw [VariationalAnalysis.clarkeDirDeriv_def]
  calc _ ≤ Filter.limsup (fun p : ℝ × ℝ ↦
          (f₁ t : EReal) * (q p : EReal) + ((-f₁' * φ t + δ : ℝ) : EReal)) (𝓝 t ×ˢ 𝓝[>] 0) := by
        simpa only [EReal.coe_add, EReal.coe_mul] using hls
    _ ≤ Filter.limsup (fun p : ℝ × ℝ ↦ (f₁ t : EReal) * (q p : EReal)) (𝓝 t ×ˢ 𝓝[>] 0) +
          ((-f₁' * φ t + δ : ℝ) : EReal) := by
        have htop : Filter.limsup (fun _ : ℝ × ℝ ↦ ((-f₁' * φ t + δ : ℝ) : EReal))
            (𝓝 t ×ˢ 𝓝[>] 0) ≠ ⊤ := by rw [Filter.limsup_const]; exact EReal.coe_ne_top _
        have hbot : Filter.limsup (fun _ : ℝ × ℝ ↦ ((-f₁' * φ t + δ : ℝ) : EReal))
            (𝓝 t ×ˢ 𝓝[>] 0) ≠ ⊥ := by rw [Filter.limsup_const]; exact EReal.coe_ne_bot _
        exact (EReal.limsup_add_le (.inr htop) (.inr hbot)).trans_eq (by rw [Filter.limsup_const])
    _ = (f₁ t : EReal) * VariationalAnalysis.clarkeDirDeriv φ t (-1) +
          ((-f₁' * φ t + δ : ℝ) : EReal) := by
        rw [EReal.limsup_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hf₁_nn)
          (EReal.coe_ne_top _), VariationalAnalysis.clarkeDirDeriv_def]
    _ = ((f₁ t : EReal) * VariationalAnalysis.clarkeDirDeriv φ t (-1) +
          ((-f₁' * φ t : ℝ) : EReal)) + (δ : EReal) := by rw [add_assoc, ← EReal.coe_add]

private lemma isQuasarConvexOn_clarkeGradSet_forward {K : Set H} (hK_open : IsOpen K)
    {g : H → ℝ} (hlip : ∀ x ∈ K, VariationalAnalysis.IsLocallyLipschitzAt g x)
    {γ : ℝ} {xBar : H} (hg : IsQuasarConvexOn γ K g xBar) :
    ∀ x ∈ K, ∀ v ∈ clarkeGradSet g x, g x + (1 / γ) * ⟪v, xBar - x⟫_ℝ ≤ g xBar := by
  rcases isQuasarConvexOn_iff.1 hg with ⟨hγ, _, hfor⟩
  intro x hx v hv
  suffices hinner : ⟪v, xBar - x⟫_ℝ ≤ γ * (g xBar - g x) by
    have hmul := mul_le_mul_of_nonneg_left hinner (one_div_nonneg.2 hγ.1.le)
    rw [one_div, inv_mul_cancel_left₀ hγ.1.ne'] at hmul; rw [one_div]; linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases hlip x hx with ⟨L, hL0, U, hU, hlipU⟩
  have hg_cont : ContinuousAt g x :=
    VariationalAnalysis.IsLocallyLipschitzWithAt.continuousAt ⟨hL0, U, hU, hlipU⟩
  have hdir_le : VariationalAnalysis.clarkeDirDeriv g x (xBar - x) ≤
      ((γ * (g xBar - g x) + ε : ℝ) : EReal) := by
    rw [VariationalAnalysis.clarkeDirDeriv_def]
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    have h1 : ∀ᶠ p : H × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, p.1 ∈ K :=
      tendsto_fst.eventually (hK_open.mem_nhds hx)
    have h2 : ∀ᶠ p : H × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, p.1 + p.2 • (xBar - x) ∈ U :=
      (tendsto_add_smul_nhdsGT x (xBar - x)).eventually hU
    have h3 : ∀ᶠ p : H × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, p.1 + p.2 • (xBar - p.1) ∈ U := by
      have hcont : Continuous (fun p : H × ℝ ↦ p.1 + p.2 • (xBar - p.1)) := by fun_prop
      have h0 : Tendsto (fun p : H × ℝ ↦ p.1 + p.2 • (xBar - p.1)) (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
        simpa using hcont.tendsto (x, (0 : ℝ))
      exact (h0.mono_left (by
        rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)).eventually hU
    have h4 : ∀ᶠ p : H × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
      (tendsto_snd (f := 𝓝 x) (g := 𝓝[>] (0 : ℝ))).eventually (Ioo_mem_nhdsGT zero_lt_one)
    have h5 : ∀ᶠ p : H × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, L * ‖p.1 - x‖ ≤ ε / 2 := by
      have hcont : Continuous (fun y : H ↦ L * ‖y - x‖) := by fun_prop
      have h0 : Tendsto (fun p : H × ℝ ↦ L * ‖p.1 - x‖) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 0) := by
        simpa [Function.comp_def] using
          (hcont.tendsto x).comp (tendsto_fst (g := 𝓝[>] (0 : ℝ)))
      exact (h0.eventually (gt_mem_nhds (half_pos hε))).mono fun _ h ↦ h.le
    have h6 : ∀ᶠ p : H × ℝ in 𝓝 x ×ˢ 𝓝[>] 0,
        γ * (g xBar - g p.1) ≤ γ * (g xBar - g x) + ε / 2 := by
      have hcont_val : ContinuousAt (fun y : H ↦ γ * (g xBar - g y)) x :=
        continuousAt_const.mul (continuousAt_const.sub hg_cont)
      exact ((hcont_val.tendsto.comp tendsto_fst).eventually
        (gt_mem_nhds (by change γ * (g xBar - g x) < _; linarith [half_pos hε]))).mono
          fun _ h ↦ h.le
    filter_upwards [h1, h2, h3, h4, h5, h6] with p hp1K hp2U hp3U ⟨ht0, ht1⟩ hp5 hp6
    rw [EReal.coe_le_coe_iff, div_le_iff₀ ht0]
    have hcombo : p.2 • xBar + (1 - p.2) • p.1 = p.1 + p.2 • (xBar - p.1) := by module
    have hq := (hfor p.1 hp1K p.2 ⟨ht0.le, ht1.le⟩).2
    rw [hcombo] at hq
    have hdiff : (p.1 + p.2 • (xBar - x)) - (p.1 + p.2 • (xBar - p.1)) = p.2 • (p.1 - x) := by
      module
    have hlip_bd : g (p.1 + p.2 • (xBar - x)) - g (p.1 + p.2 • (xBar - p.1)) ≤
        p.2 * (L * ‖p.1 - x‖) := by
      calc g (p.1 + p.2 • (xBar - x)) - g (p.1 + p.2 • (xBar - p.1))
          ≤ |g (p.1 + p.2 • (xBar - x)) - g (p.1 + p.2 • (xBar - p.1))| := le_abs_self _
        _ ≤ L * ‖(p.1 + p.2 • (xBar - x)) - (p.1 + p.2 • (xBar - p.1))‖ := hlipU _ hp2U _ hp3U
        _ = p.2 * (L * ‖p.1 - x‖) := by
            rw [hdiff, norm_smul, Real.norm_of_nonneg ht0.le]; ring
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hp6 hp5) ht0.le]
  exact EReal.coe_le_coe_iff.1 ((mem_clarkeGradSet_iff_forall_inner_le.1 hv (xBar - x)).trans
    hdir_le)

private lemma isQuasarConvexOn_clarkeGradSet_backward {K : Set H} (hK_conv : Convex ℝ K)
    {g : H → ℝ} (hlip : ∀ x ∈ K, VariationalAnalysis.IsLocallyLipschitzAt g x)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) {xBar : H} (hxBar : xBar ∈ argminOn K g)
    (hsub : ∀ x ∈ K, x ≠ xBar → ∀ v ∈ clarkeGradSet g x, g x + (1 / γ) * ⟪v, xBar - x⟫_ℝ ≤ g xBar) :
    IsQuasarConvexOn γ K g xBar := by
  have hxBarK : xBar ∈ K := (mem_argminOn_iff.1 hxBar).1
  refine isQuasarConvexOn_iff.2 ⟨hγ, hxBar, fun x hxK lam hlam ↦ ?_⟩
  refine ⟨hK_conv hxBarK hxK hlam.1 (sub_nonneg.2 hlam.2) (add_sub_cancel _ _), ?_⟩
  by_cases hx : x = xBar
  · subst hx; rw [← add_smul, add_sub_cancel, one_smul]; linarith
  rcases eq_or_lt_of_le hlam.1 with rfl | hlam0
  · simp
  rcases eq_or_lt_of_le hlam.2 with rfl | hlam1
  · simp only [one_smul, sub_self, zero_smul, add_zero, mul_one]
    linarith [mul_nonneg (sub_nonneg.2 hγ.2) (sub_nonneg.2 ((mem_argminOn_iff.1 hxBar).2 x hxK))]
  let a : ℝ := 1 - lam
  have ha_pos : 0 < a := sub_pos.2 hlam1
  let g₀ : H → ℝ := fun z ↦ g z - g xBar
  let φ : ℝ → ℝ := fun s ↦ g₀ (xBar + s • (x - xBar))
  let θ : ℝ → ℝ := fun s ↦ s ^ (-γ) * φ s
  have hline_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, xBar + s • (x - xBar) ∈ K := fun s hs ↦ by
    rw [show xBar + s • (x - xBar) = (1 - s) • xBar + s • x by module]
    exact hK_conv hxBarK hxK (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  have hg₀_at : ∀ z ∈ K, VariationalAnalysis.IsLocallyLipschitzAt g₀ z := fun z hz ↦ by
    rcases hlip z hz with ⟨Kg, hKg0, Ug, hUg, hlipg⟩
    exact ⟨Kg, hKg0, Ug, hUg, fun y hy u hu ↦ by
      simpa [g₀, sub_sub_sub_cancel_right] using hlipg y hy u hu⟩
  have hθ_lip : ∀ s ∈ segment ℝ a 1, VariationalAnalysis.IsLocallyLipschitzAt θ s := fun s hs ↦ by
    rw [segment_eq_Icc (by dsimp [a]; linarith : a ≤ 1)] at hs
    have hs_pos : 0 < s := ha_pos.trans_le hs.1
    exact isLocallyLipschitzAt_mul_real
      (isLocallyLipschitzAt_of_hasStrictFDerivAt' (Real.hasStrictDerivAt_rpow_const_of_ne
        hs_pos.ne' (-γ)).hasStrictFDerivAt)
      (isLocallyLipschitzAt_comp_line (hg₀_at _ (hline_mem s ⟨hs_pos.le, hs.2⟩)))
  obtain ⟨t, ht_open, η, hη, hMVT⟩ :=
    VariationalAnalysis.exists_mem_openSegment_clarkeSubdiff_eq (by dsimp [a]; linarith : a ≠ 1)
      hθ_lip
  rw [openSegment_eq_Ioo (by dsimp [a]; linarith : a < 1)] at ht_open
  have ht_pos : 0 < t := ha_pos.trans ht_open.1
  let z : H := xBar + t • (x - xBar)
  have hzK : z ∈ K := hline_mem t ⟨ht_pos.le, ht_open.2.le⟩
  have hz_ne : z ≠ xBar := fun heq ↦ by
    have h0 : t • (x - xBar) = 0 := by
      calc t • (x - xBar) = z - xBar := (add_sub_cancel_left xBar _).symm
        _ = 0 := sub_eq_zero.2 heq
    exact hx (sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left ht_pos.ne'))
  rcases hg₀_at z hzK with ⟨Kg, hKg⟩
  obtain ⟨w, hw, hw_eq⟩ := exists_mem_clarkeGradSet_inner_eq hKg (-(x - xBar))
  have hsub_z := hsub z hzK hz_ne w (by rwa [clarkeGradSet_sub_const] at hw)
  have hinner_w : t * ⟪w, -(x - xBar)⟫_ℝ ≤ -γ * φ t := by
    rw [← real_inner_smul_right, ← show xBar - z = t • (-(x - xBar)) by
      dsimp [z]; rw [smul_neg]; abel]
    have hmul := mul_le_mul_of_nonneg_left hsub_z hγ.1.le
    rw [mul_add, ← mul_assoc, mul_one_div_cancel hγ.1.ne', one_mul] at hmul
    change γ * g z + ⟪w, xBar - z⟫_ℝ ≤ γ * g xBar at hmul; dsimp [φ, g₀, z]; linarith
  have hw_le : ⟪w, -(x - xBar)⟫_ℝ ≤ -γ * t⁻¹ * φ t := by
    have := mul_le_mul_of_nonneg_left hinner_w (inv_pos.2 ht_pos).le
    rw [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul] at this; linarith
  have hφ_dir : VariationalAnalysis.clarkeDirDeriv φ t (-1) ≤
      VariationalAnalysis.clarkeDirDeriv g₀ z (-(x - xBar)) := by
    rw [VariationalAnalysis.clarkeDirDeriv_def, VariationalAnalysis.clarkeDirDeriv_def]
    let Φ : ℝ × ℝ → H × ℝ := fun p ↦ (xBar + p.1 • (x - xBar), p.2)
    have hΦ : Tendsto Φ (𝓝 t ×ˢ 𝓝[>] 0) (𝓝 z ×ˢ 𝓝[>] 0) :=
      Tendsto.prodMk
        (((continuous_const.add (continuous_id.smul continuous_const)).tendsto t).comp tendsto_fst)
        tendsto_snd
    have hcomp : Filter.limsup (fun p : ℝ × ℝ ↦
        (((g₀ ((Φ p).1 + (Φ p).2 • (-(x - xBar))) - g₀ (Φ p).1) / (Φ p).2 : ℝ) : EReal))
        (𝓝 t ×ˢ 𝓝[>] 0) ≤
        Filter.limsup (fun q : H × ℝ ↦
          (((g₀ (q.1 + q.2 • (-(x - xBar))) - g₀ q.1) / q.2 : ℝ) : EReal))
          (𝓝 z ×ˢ 𝓝[>] 0) := by
      rw [Filter.limsup_eq, Filter.limsup_eq]; exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha
    refine le_of_eq_of_le ?_ hcomp
    congr 1; ext p; dsimp only [Φ, φ]
    rw [show xBar + (p.1 + p.2 • (-1 : ℝ)) • (x - xBar) =
      xBar + p.1 • (x - xBar) + p.2 • (-(x - xBar)) by
        rw [smul_eq_mul, mul_neg_one, add_smul, neg_smul, ← add_assoc, smul_neg]]
  have hθ_dir := (VariationalAnalysis.mem_clarkeSubdiff_iff.1 hη (-1)).trans
    (clarkeDirDeriv_mul_neg_one_le (Real.hasStrictDerivAt_rpow_const_of_ne ht_pos.ne' (-γ))
      (Real.rpow_nonneg ht_pos.le _) (isLocallyLipschitzAt_comp_line ⟨Kg, hKg⟩))
  have hφ_dir' : VariationalAnalysis.clarkeDirDeriv φ t (-1) ≤ ((-γ * t⁻¹ * φ t : ℝ) : EReal) :=
    hφ_dir.trans (hw_eq ▸ EReal.coe_le_coe_iff.2 hw_le)
  have hθ_le0 : (η (-1) : EReal) ≤ (0 : EReal) := by
    refine hθ_dir.trans ?_
    calc ((t ^ (-γ) : ℝ) : EReal) * VariationalAnalysis.clarkeDirDeriv φ t (-1) +
          ((-((-γ) * t ^ (-γ - 1)) * φ t : ℝ) : EReal)
        ≤ ((t ^ (-γ) : ℝ) : EReal) * ((-γ * t⁻¹ * φ t : ℝ) : EReal) +
            ((-((-γ) * t ^ (-γ - 1)) * φ t : ℝ) : EReal) :=
          add_le_add (mul_le_mul_of_nonneg_left hφ_dir' (EReal.coe_nonneg.2
            (Real.rpow_nonneg ht_pos.le _))) le_rfl
      _ = ((t ^ (-γ) * (-γ * t⁻¹ * φ t) + -((-γ) * t ^ (-γ - 1)) * φ t : ℝ) : EReal) := by
          rw [← EReal.coe_mul, ← EReal.coe_add]
      _ = (0 : EReal) := by
          congr 1
          have hrp : t ^ (-γ) * t⁻¹ = t ^ (-γ - 1) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add ht_pos, sub_eq_add_neg]
          linear_combination -γ * φ t * hrp
  have hη1 : 0 ≤ η 1 := by
    have hηneg := EReal.coe_le_coe_iff.1 hθ_le0; rw [η.map_neg] at hηneg; linarith
  have hθ_le : θ a ≤ θ 1 := by
    have hmul : η (1 - a) = (1 - a) * η 1 := by simpa [smul_eq_mul] using η.map_smul (1 - a) (1 : ℝ)
    linarith [mul_nonneg hlam0.le hη1]
  have hφ1_nn : 0 ≤ φ 1 := by
    dsimp [φ, g₀]; rw [one_smul, add_sub_cancel]; linarith [(mem_argminOn_iff.1 hxBar).2 x hxK]
  have hφa_le : φ a ≤ a ^ γ * φ 1 := by
    have hθa : a ^ (-γ) * φ a ≤ φ 1 := by simpa [θ, Real.one_rpow] using hθ_le
    have hmul := mul_le_mul_of_nonneg_left hθa (Real.rpow_pos_of_pos ha_pos γ).le
    rwa [← mul_assoc, ← Real.rpow_add ha_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
  have hφa_le' := hφa_le.trans (mul_le_mul_of_nonneg_right
    (by simpa [a] using rpow_le_one_sub_mul hγ hlam) hφ1_nn)
  dsimp [φ, g₀] at hφa_le'
  rw [show xBar + a • (x - xBar) = lam • xBar + (1 - lam) • x by dsimp [a]; module,
    one_smul, add_sub_cancel] at hφa_le'
  linarith

/-- Clarke first-order characterization of `(ρ, γ)`-weak quasar-convexity on an open convex set
`K`, using strict points `x ≠ xBar`. -/
theorem isWeaklyQuasarConvexOn_iff_clarkeGradSet {K : Set H} (hK_open : IsOpen K)
    (hK_conv : Convex ℝ K) {h : H → ℝ}
    (hlip : ∀ x ∈ K, VariationalAnalysis.IsLocallyLipschitzAt h x) {ρ γ : ℝ} (hρ : 0 ≤ ρ)
    (hγ : γ ∈ Set.Ioc 0 1) {xBar : H} (hxBar : xBar ∈ argminOn K h) :
    IsWeaklyQuasarConvexOn ρ γ K h xBar ↔
      ∀ x ∈ K, x ≠ xBar → ∀ v ∈ clarkeGradSet h x,
        h x + (1 / γ) * ⟪v, xBar - x⟫_ℝ - (ρ / 2) * ‖x - xBar‖ ^ 2 ≤ h xBar := by
  let g : H → ℝ := quasarQuadraticShift ρ γ h xBar
  let c : ℝ := γ * ρ / (2 * (2 - γ))
  have hg_lip : ∀ x ∈ K, VariationalAnalysis.IsLocallyLipschitzAt g x := fun x hx ↦ by
    rw [show g = h + fun z ↦ c * ‖z - xBar‖ ^ 2 by ext z; simp [g, c, quasarQuadraticShift_apply]]
    exact (hlip x hx).add (isLocallyLipschitzAt_of_hasStrictFDerivAt'
      (hasStrictFDerivAt_mul_norm_sq_sub c xBar x))
  have hxBar_g := mem_argminOn_quasarQuadraticShift hρ hγ hxBar
  have h2γ_ne : 2 - γ ≠ 0 := by linarith [hγ.2]
  rw [isWeaklyQuasarConvexOn_iff_isQuasarConvexOn_shift hρ hγ hxBar]
  constructor
  · intro hg x hx _ v hv
    have hw : v + (2 * c) • (x - xBar) ∈ clarkeGradSet g x := by
      dsimp [g]; rw [clarkeGradSet_quasarQuadraticShift]; exact Set.add_mem_add hv rfl
    exact (shift_firstOrder_iff hγ.1.ne' h2γ_ne h xBar x v).1
      (isQuasarConvexOn_clarkeGradSet_forward hK_open hg_lip hg x hx _ hw)
  · intro hsub
    refine isQuasarConvexOn_clarkeGradSet_backward hK_conv hg_lip hγ hxBar_g fun x hx hne w hw ↦ ?_
    dsimp [g] at hw; rw [clarkeGradSet_quasarQuadraticShift] at hw
    obtain ⟨v, hv, _, rfl, rfl⟩ := Set.mem_add.1 hw
    exact (shift_firstOrder_iff hγ.1.ne' h2γ_ne h xBar x v).2 (hsub x hx hne v hv)

/-- Clarke first-order characterization of `(ρ, γ)`-weak quasar-convexity on an open convex set
`K`, quantified over all `x ∈ K`. -/
theorem isWeaklyQuasarConvexOn_iff_clarkeGradSet_forall {K : Set H} (hK_open : IsOpen K)
    (hK_conv : Convex ℝ K) {h : H → ℝ}
    (hlip : ∀ x ∈ K, VariationalAnalysis.IsLocallyLipschitzAt h x) {ρ γ : ℝ} (hρ : 0 ≤ ρ)
    (hγ : γ ∈ Set.Ioc 0 1) {xBar : H} (hxBar : xBar ∈ argminOn K h) :
    IsWeaklyQuasarConvexOn ρ γ K h xBar ↔
      ∀ x ∈ K, ∀ v ∈ clarkeGradSet h x,
        h x + (1 / γ) * ⟪v, xBar - x⟫_ℝ - (ρ / 2) * ‖x - xBar‖ ^ 2 ≤ h xBar := by
  rw [isWeaklyQuasarConvexOn_iff_clarkeGradSet hK_open hK_conv hlip hρ hγ hxBar]
  refine ⟨fun hsub x hx v hv ↦ ?_, fun hsub x hx _ ↦ hsub x hx⟩
  by_cases hne : x = xBar
  · subst hne; simp
  · exact hsub x hx hne v hv

/-- Global Clarke first-order characterization of `(ρ, γ)`-weak quasar-convexity, using
`x ≠ xBar`. -/
theorem isWeaklyQuasarConvex_iff_clarkeGradSet {h : H → ℝ}
    (hlip : ∀ x : H, VariationalAnalysis.IsLocallyLipschitzAt h x) {ρ γ : ℝ} (hρ : 0 ≤ ρ)
    (hγ : γ ∈ Set.Ioc 0 1) {xBar : H} (hxBar : xBar ∈ argminUniv h) :
    IsWeaklyQuasarConvex ρ γ h xBar ↔
      ∀ x : H, x ≠ xBar → ∀ v ∈ clarkeGradSet h x,
        h x + (1 / γ) * ⟪v, xBar - x⟫_ℝ - (ρ / 2) * ‖x - xBar‖ ^ 2 ≤ h xBar := by
  simpa [isWeaklyQuasarConvex_def] using
    isWeaklyQuasarConvexOn_iff_clarkeGradSet isOpen_univ convex_univ (fun x _ ↦ hlip x) hρ hγ
      (by simpa using hxBar)

/-- Global Clarke first-order characterization of `(ρ, γ)`-weak quasar-convexity, quantified over
all `x : H`. -/
theorem isWeaklyQuasarConvex_iff_clarkeGradSet_forall {h : H → ℝ}
    (hlip : ∀ x : H, VariationalAnalysis.IsLocallyLipschitzAt h x) {ρ γ : ℝ} (hρ : 0 ≤ ρ)
    (hγ : γ ∈ Set.Ioc 0 1) {xBar : H} (hxBar : xBar ∈ argminUniv h) :
    IsWeaklyQuasarConvex ρ γ h xBar ↔
      ∀ x : H, ∀ v ∈ clarkeGradSet h x,
        h x + (1 / γ) * ⟪v, xBar - x⟫_ℝ - (ρ / 2) * ‖x - xBar‖ ^ 2 ≤ h xBar := by
  simpa [isWeaklyQuasarConvex_def] using
    isWeaklyQuasarConvexOn_iff_clarkeGradSet_forall isOpen_univ convex_univ (fun x _ ↦ hlip x) hρ hγ
      (by simpa using hxBar)

end ClarkeFirstOrder

/-! ### Differentiable and `C¹` First-Order Characterizations -/

section SmoothFirstOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma isStronglyQuasarConvexOn_of_gradient {K : Set H} (hK_open : IsOpen K)
    (hK_conv : Convex ℝ K) {h : H → ℝ} (hdiff : DifferentiableOn ℝ h K) {ρ γ : ℝ} (hρ : 0 ≤ ρ)
    (hγ : γ ∈ Set.Ioc 0 1) {xBar : H} (hxBar : xBar ∈ argminOn K h)
    (hgrad_ineq :
      ∀ y ∈ K, h y + (1 / γ) * ⟪gradient h y, xBar - y⟫_ℝ + (ρ / 2) * ‖y - xBar‖ ^ 2 ≤ h xBar) :
    IsStronglyQuasarConvexOn ρ γ K h xBar := by
  have hxBarK : xBar ∈ K := (mem_argminOn_iff.1 hxBar).1
  refine isStronglyQuasarConvexOn_iff.2 ⟨hρ, hγ, hxBar, fun y hyK lam hlam ↦ ?_⟩
  refine ⟨hK_conv hxBarK hyK hlam.1 (sub_nonneg.2 hlam.2) (add_sub_cancel _ _), ?_⟩
  let c : ℝ := γ * ρ / (2 * (2 - γ))
  have h2γ_pos : 0 < 2 - γ := by linarith [hγ.2]
  let ψ : ℝ → ℝ := fun t ↦ (h (xBar + t • (y - xBar)) - h xBar) - c * t ^ 2 * ‖y - xBar‖ ^ 2
  let θ : ℝ → ℝ := fun t ↦ t ^ (-γ) * ψ t
  let θ' : ℝ → ℝ := fun t ↦ ((-γ) * t ^ (-γ - 1)) * ψ t +
    t ^ (-γ) * (⟪gradient h (xBar + t • (y - xBar)), y - xBar⟫_ℝ - 2 * c * t * ‖y - xBar‖ ^ 2)
  have hline_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, xBar + t • (y - xBar) ∈ K := fun t ht ↦ by
    rw [show xBar + t • (y - xBar) = (1 - t) • xBar + t • y by
      rw [sub_smul, one_smul, smul_sub]; abel]
    exact hK_conv hxBarK hyK (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hθ_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt θ (θ' t) t ∧ 0 ≤ θ' t := fun t ht ↦ by
    let z : H := xBar + t • (y - xBar)
    have hzK : z ∈ K := hline_mem t ⟨ht.1.le, ht.2⟩
    have hz_grad := hdiff.hasGradientAt (hK_open.mem_nhds hzK)
    have hline : HasDerivAt (fun s : ℝ ↦ xBar + s • (y - xBar)) (y - xBar) t := by
      simpa using (hasDerivAt_id t |>.smul_const (y - xBar)).const_add xBar
    have hcomp : HasDerivAt (fun s : ℝ ↦ h (xBar + s • (y - xBar)))
        ⟪gradient h z, y - xBar⟫_ℝ t := by
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hz_grad.hasFDerivAt.comp_hasDerivAt t hline
    have hquad : HasDerivAt (fun s : ℝ ↦ c * s ^ 2 * ‖y - xBar‖ ^ 2)
        (2 * c * t * ‖y - xBar‖ ^ 2) t := by
      convert ((hasDerivAt_pow 2 t).const_mul c).mul_const (‖y - xBar‖ ^ 2) using 1; ring
    have hψ := (hcomp.sub_const (h xBar)).sub hquad
    refine ⟨(Real.hasDerivAt_rpow_const (.inl ht.1.ne')).mul hψ, ?_⟩
    have hrp_eq : t ^ (-γ) = t ^ (-γ - 1) * t := by
      rw [← Real.rpow_add_one ht.1.ne', sub_add_cancel]
    have hinner_z : ⟪gradient h z, xBar - z⟫_ℝ = -t * ⟪gradient h z, y - xBar⟫_ℝ := by
      rw [show xBar - z = (-t) • (y - xBar) by dsimp [z]; rw [neg_smul]; abel,
        real_inner_smul_right]
    have hnorm_z : ‖z - xBar‖ ^ 2 = t ^ 2 * ‖y - xBar‖ ^ 2 := by
      dsimp [z]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le, mul_pow]
    have hmul := mul_le_mul_of_nonneg_left (hgrad_ineq z hzK) hγ.1.le
    rw [mul_add, mul_add, one_div, mul_inv_cancel_left₀ hγ.1.ne', hinner_z, hnorm_z] at hmul
    have hnum_nn :
        0 ≤ -γ * ψ t + t * (⟪gradient h z, y - xBar⟫_ℝ - 2 * c * t * ‖y - xBar‖ ^ 2) := by
      have h1 : γ * ρ / 2 - 2 * c + γ * c = 0 := by
        dsimp [c]; field_simp [h2γ_pos.ne']; ring
      have h2 : -γ * ψ t + t * (⟪gradient h z, y - xBar⟫_ℝ - 2 * c * t * ‖y - xBar‖ ^ 2) =
          γ * h xBar - (γ * h z + -t * ⟪gradient h z, y - xBar⟫_ℝ +
            γ * (ρ / 2 * (t ^ 2 * ‖y - xBar‖ ^ 2))) +
          t ^ 2 * ‖y - xBar‖ ^ 2 * (γ * ρ / 2 - 2 * c + γ * c) := by
        dsimp [ψ]; ring
      rw [h2, h1, mul_zero, add_zero]; linarith
    have heq : θ' t = t ^ (-γ - 1) *
        (-γ * ψ t + t * (⟪gradient h z, y - xBar⟫_ℝ - 2 * c * t * ‖y - xBar‖ ^ 2)) := by
      dsimp [θ', z]; rw [hrp_eq]; ring
    rw [heq]; exact mul_nonneg (Real.rpow_nonneg ht.1.le _) hnum_nn
  have hmono : MonotoneOn θ (Set.Ioc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 1)
      (fun t ht ↦ (hθ_deriv t ht).1.continuousAt.continuousWithinAt)
      (fun t ht ↦ (hθ_deriv t (interior_subset ht)).1.hasDerivWithinAt)
      (fun t ht ↦ (hθ_deriv t (interior_subset ht)).2)
  have hθ_nonneg : ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ θ s := fun s hs ↦ by
    have hle_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, -(c * ‖y - xBar‖ ^ 2 * ε ^ (2 - γ)) ≤ θ s := by
      filter_upwards [Ioo_mem_nhdsGT hs.1] with ε ⟨hε0, hεs⟩
      have hε_mem : ε ∈ Set.Ioc (0 : ℝ) 1 := ⟨hε0, hεs.le.trans hs.2⟩
      have hmin_ε : 0 ≤ h (xBar + ε • (y - xBar)) - h xBar := by
        linarith [(mem_argminOn_iff.1 hxBar).2 _ (hline_mem ε ⟨hε0.le, hε_mem.2⟩)]
      have hrp_prod : ε ^ (-γ) * ε ^ 2 = ε ^ (2 - γ) := by
        rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε0]; congr 1; ring
      have h0 : 0 ≤ ε ^ (-γ) * (h (xBar + ε • (y - xBar)) - h xBar) :=
        mul_nonneg (Real.rpow_nonneg hε0.le _) hmin_ε
      have heq_ε : θ ε = ε ^ (-γ) * (h (xBar + ε • (y - xBar)) - h xBar) -
          c * ‖y - xBar‖ ^ 2 * ε ^ (2 - γ) := by
        dsimp [θ, ψ]; linear_combination -c * ‖y - xBar‖ ^ 2 * hrp_prod
      have hε_lb : -(c * ‖y - xBar‖ ^ 2 * ε ^ (2 - γ)) ≤ θ ε := by linarith
      exact hε_lb.trans (hmono hε_mem hs hεs.le)
    have htend : Tendsto (fun ε : ℝ ↦ -(c * ‖y - xBar‖ ^ 2 * ε ^ (2 - γ))) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun ε : ℝ ↦ -(c * ‖y - xBar‖ ^ 2 * ε ^ (2 - γ))) :=
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr h2γ_pos.le)).neg
      have h0 : -(c * ‖y - xBar‖ ^ 2 * (0 : ℝ) ^ (2 - γ)) = 0 := by
        rw [Real.zero_rpow h2γ_pos.ne']; ring
      simpa [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto htend tendsto_const_nhds hle_ev
  have hψ1_nn : 0 ≤ ψ 1 := by simpa [θ, Real.one_rpow] using hθ_nonneg 1 ⟨zero_lt_one, le_rfl⟩
  rcases eq_or_lt_of_le hlam.1 with rfl | hlam0
  · simp
  rcases eq_or_lt_of_le hlam.2 with rfl | hlam1
  · have h1γ := mul_nonneg (sub_nonneg.2 hγ.2) hψ1_nn
    dsimp [ψ] at h1γ; rw [one_smul, add_sub_cancel, one_pow, mul_one] at h1γ
    have hcoef : c * (1 - γ) - (γ * ρ / 2) * 1 * (1 - 1 / (2 - γ)) = 0 := by
      dsimp [c]; field_simp [h2γ_pos.ne']; ring
    have heq_1 : γ * 1 * h xBar + (1 - γ * 1) * h y -
          (γ * ρ / 2) * 1 * (1 - 1 / (2 - γ)) * ‖y - xBar‖ ^ 2 - h xBar =
        (1 - γ) * (h y - h xBar - c * ‖y - xBar‖ ^ 2) +
          ‖y - xBar‖ ^ 2 * (c * (1 - γ) - (γ * ρ / 2) * 1 * (1 - 1 / (2 - γ))) := by ring
    rw [hcoef, mul_zero, add_zero] at heq_1
    simp only [one_smul, sub_self, zero_smul, add_zero]
    linarith
  · have ha_mem : 1 - lam ∈ Set.Ioc (0 : ℝ) 1 := ⟨sub_pos.2 hlam1, by linarith⟩
    have hθ_le : (1 - lam) ^ (-γ) * ψ (1 - lam) ≤ ψ 1 := by
      simpa [θ, Real.one_rpow] using hmono ha_mem ⟨zero_lt_one, le_rfl⟩ (by linarith)
    have hψa : ψ (1 - lam) ≤ (1 - lam) ^ γ * ψ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hθ_le (Real.rpow_pos_of_pos ha_mem.1 γ).le
      rwa [← mul_assoc, ← Real.rpow_add ha_mem.1, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
    have hψa' := hψa.trans (mul_le_mul_of_nonneg_right (rpow_le_one_sub_mul hγ hlam) hψ1_nn)
    have hcoef : c * ((1 - γ * lam) - (1 - lam) ^ 2) -
        (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) = 0 := by
      dsimp [c]; field_simp [h2γ_pos.ne']; ring
    dsimp [ψ] at hψa'
    rw [show xBar + (1 - lam) • (y - xBar) = lam • xBar + (1 - lam) • y by module,
      one_smul, add_sub_cancel, one_pow, mul_one] at hψa'
    have heq_lam : γ * lam * h xBar + (1 - γ * lam) * h y -
          (γ * ρ / 2) * lam * (1 - lam / (2 - γ)) * ‖y - xBar‖ ^ 2 -
          h (lam • xBar + (1 - lam) • y) =
        (1 - γ * lam) * (h y - h xBar - c * ‖y - xBar‖ ^ 2) -
          (h (lam • xBar + (1 - lam) • y) - h xBar - c * (1 - lam) ^ 2 * ‖y - xBar‖ ^ 2) +
          ‖y - xBar‖ ^ 2 * (c * ((1 - γ * lam) - (1 - lam) ^ 2) -
            (γ * ρ / 2) * lam * (1 - lam / (2 - γ))) := by ring
    rw [hcoef, mul_zero, add_zero] at heq_lam; linarith

/-- First-order gradient characterization of `(ρ, γ)`-strong quasar-convexity on an open convex
set `K` for differentiable functions. -/
theorem isStronglyQuasarConvexOn_iff_gradient {K : Set H} (hK_open : IsOpen K)
    (hK_conv : Convex ℝ K) {h : H → ℝ} (hdiff : DifferentiableOn ℝ h K) {ρ γ : ℝ} (hρ : 0 ≤ ρ)
    (hγ : γ ∈ Set.Ioc 0 1) {xBar : H} (hxBar : xBar ∈ argminOn K h) :
    IsStronglyQuasarConvexOn ρ γ K h xBar ↔
      ∀ y ∈ K, h y + (1 / γ) * ⟪gradient h y, xBar - y⟫_ℝ + (ρ / 2) * ‖y - xBar‖ ^ 2 ≤ h xBar := by
  refine ⟨fun hh y hy ↦ ?_,
    isStronglyQuasarConvexOn_of_gradient hK_open hK_conv hdiff hρ hγ hxBar⟩
  rcases isStronglyQuasarConvexOn_iff.1 hh with ⟨_, _, _, hfor⟩
  have hgrad := hdiff.hasGradientAt (hK_open.mem_nhds hy)
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • (xBar - y)) (xBar - y) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ) |>.smul_const (xBar - y)).const_add y
  have hderiv : HasDerivAt (fun t : ℝ ↦ h (y + t • (xBar - y))) ⟪gradient h y, xBar - y⟫_ℝ 0 := by
    have hgrad' : HasFDerivAt h (InnerProductSpace.toDual ℝ H (gradient h y))
        (y + (0 : ℝ) • (xBar - y)) := by simpa using hgrad.hasFDerivAt
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hgrad'.comp_hasDerivAt 0 hline
  have htend_lhs : Tendsto (fun t : ℝ ↦ (h (y + t • (xBar - y)) - h y) / t) (𝓝[>] 0)
      (𝓝 ⟪gradient h y, xBar - y⟫_ℝ) := by
    have ht := hderiv.tendsto_slope_zero
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div] at ht
    exact ht.mono_left (nhdsWithin_mono 0 fun _ (ht0 : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt ht0)
  have htend_rhs : Tendsto (fun t : ℝ ↦
      γ * (h xBar - h y) - (γ * ρ / 2) * (1 - t / (2 - γ)) * ‖y - xBar‖ ^ 2) (𝓝[>] 0)
      (𝓝 (γ * (h xBar - h y) - (γ * ρ / 2) * ‖y - xBar‖ ^ 2)) := by
    have hcont : Continuous (fun t : ℝ ↦
        γ * (h xBar - h y) - (γ * ρ / 2) * (1 - t / (2 - γ)) * ‖y - xBar‖ ^ 2) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (h (y + t • (xBar - y)) - h y) / t ≤
        γ * (h xBar - h y) - (γ * ρ / 2) * (1 - t / (2 - γ)) * ‖y - xBar‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hineq := (hfor y hy t ⟨ht0.le, ht1.le⟩).2
    rw [show t • xBar + (1 - t) • y = y + t • (xBar - y) by module] at hineq
    rw [div_le_iff₀ ht0]; nlinarith
  have hinner := le_of_tendsto_of_tendsto htend_lhs htend_rhs hle_ev
  have hmul := mul_le_mul_of_nonneg_left hinner (one_div_nonneg.2 hγ.1.le)
  have hid : γ⁻¹ * ((γ * ρ / 2) * ‖y - xBar‖ ^ 2) = (ρ / 2) * ‖y - xBar‖ ^ 2 := by
    field_simp [hγ.1.ne']
  rw [one_div] at hmul ⊢
  rw [mul_sub, inv_mul_cancel_left₀ hγ.1.ne', hid] at hmul
  linarith

/-- Global first-order gradient characterization of `(ρ, γ)`-strong quasar-convexity for
differentiable functions. -/
theorem isStronglyQuasarConvex_iff_gradient {h : H → ℝ} (hdiff : Differentiable ℝ h) {ρ γ : ℝ}
    (hρ : 0 ≤ ρ) (hγ : γ ∈ Set.Ioc 0 1) {xBar : H} (hxBar : xBar ∈ argminUniv h) :
    IsStronglyQuasarConvex ρ γ h xBar ↔
      ∀ y : H, h y + (1 / γ) * ⟪gradient h y, xBar - y⟫_ℝ + (ρ / 2) * ‖y - xBar‖ ^ 2 ≤ h xBar := by
  simpa [isStronglyQuasarConvex_def] using
    isStronglyQuasarConvexOn_iff_gradient isOpen_univ convex_univ hdiff.differentiableOn hρ hγ
      (by simpa using hxBar)

/-- First-order gradient characterization of `(ρ, γ)`-weak quasar-convexity on an open convex set
`K` for differentiable functions. -/
theorem isWeaklyQuasarConvexOn_iff_gradient {K : Set H} (hK_open : IsOpen K)
    (hK_conv : Convex ℝ K) {h : H → ℝ} (hdiff : DifferentiableOn ℝ h K) {ρ γ : ℝ} (hρ : 0 ≤ ρ)
    (hγ : γ ∈ Set.Ioc 0 1) {xBar : H} (hxBar : xBar ∈ argminOn K h) :
    IsWeaklyQuasarConvexOn ρ γ K h xBar ↔
      ∀ x ∈ K, h x + (1 / γ) * ⟪gradient h x, xBar - x⟫_ℝ - (ρ / 2) * ‖x - xBar‖ ^ 2 ≤ h xBar := by
  let c : ℝ := γ * ρ / (2 * (2 - γ))
  let g : H → ℝ := quasarQuadraticShift ρ γ h xBar
  have h2γ_ne : 2 - γ ≠ 0 := by linarith [hγ.2]
  have hg_diff : DifferentiableOn ℝ g K := fun x hx ↦ by
    have hq := (hasStrictFDerivAt_mul_norm_sq_sub c xBar x).hasFDerivAt.differentiableAt
    exact (hdiff x hx).add hq.differentiableWithinAt
  have hg_grad : ∀ x ∈ K, gradient g x = gradient h x + (2 * c) • (x - xBar) := fun x hx ↦ by
    have hh_grad := hdiff.hasGradientAt (hK_open.mem_nhds hx)
    have hq_grad : HasGradientAt (fun z : H ↦ c * ‖z - xBar‖ ^ 2) ((2 * c) • (x - xBar)) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert (hasStrictFDerivAt_mul_norm_sq_sub c xBar x).hasFDerivAt using 1; ext v; simp
    have hsum : HasGradientAt (fun z : H ↦ h z + c * ‖z - xBar‖ ^ 2)
        (gradient h x + (2 * c) • (x - xBar)) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_add]
      exact hh_grad.hasFDerivAt.add hq_grad.hasFDerivAt
    have hq_eq : g = fun z : H ↦ h z + c * ‖z - xBar‖ ^ 2 :=
      funext fun z ↦ quasarQuadraticShift_apply ρ γ h xBar z
    rw [hq_eq]; exact hsum.gradient
  have hxBar_g := mem_argminOn_quasarQuadraticShift hρ hγ hxBar
  have h0eq : IsWeaklyQuasarConvexOn 0 γ K g xBar ↔ IsStronglyQuasarConvexOn 0 γ K g xBar := by simp
  rw [isWeaklyQuasarConvexOn_iff_isQuasarConvexOn_shift hρ hγ hxBar, isQuasarConvexOn_def, h0eq,
    isStronglyQuasarConvexOn_iff_gradient hK_open hK_conv hg_diff le_rfl hγ hxBar_g]
  refine forall₂_congr fun x hx ↦ ?_
  rw [hg_grad x hx, zero_div, zero_mul, add_zero]
  exact shift_firstOrder_iff hγ.1.ne' h2γ_ne h xBar x (gradient h x)

/-- Global first-order gradient characterization of `(ρ, γ)`-weak quasar-convexity for
differentiable functions. -/
theorem isWeaklyQuasarConvex_iff_gradient {h : H → ℝ} (hdiff : Differentiable ℝ h) {ρ γ : ℝ}
    (hρ : 0 ≤ ρ) (hγ : γ ∈ Set.Ioc 0 1) {xBar : H} (hxBar : xBar ∈ argminUniv h) :
    IsWeaklyQuasarConvex ρ γ h xBar ↔
      ∀ x : H, h x + (1 / γ) * ⟪gradient h x, xBar - x⟫_ℝ - (ρ / 2) * ‖x - xBar‖ ^ 2 ≤ h xBar := by
  simpa [isWeaklyQuasarConvex_def] using
    isWeaklyQuasarConvexOn_iff_gradient isOpen_univ convex_univ hdiff.differentiableOn hρ hγ
      (by simpa using hxBar)

/-- First-order gradient characterization of `(ρ, γ)`-weak quasar-convexity for `C¹` functions
on an open convex set `K`, deduced via the Clarke characterization. -/
theorem isWeaklyQuasarConvexOn_iff_gradient_of_contDiffOn {K : Set H} (hK_open : IsOpen K)
    (hK_conv : Convex ℝ K) {h : H → ℝ} (hc1 : ContDiffOn ℝ 1 h K) {ρ γ : ℝ} (hρ : 0 ≤ ρ)
    (hγ : γ ∈ Set.Ioc 0 1) {xBar : H} (hxBar : xBar ∈ argminOn K h) :
    IsWeaklyQuasarConvexOn ρ γ K h xBar ↔
      ∀ x ∈ K, h x + (1 / γ) * ⟪gradient h x, xBar - x⟫_ℝ - (ρ / 2) * ‖x - xBar‖ ^ 2 ≤ h xBar := by
  have hstrict : ∀ x ∈ K, HasStrictFDerivAt h (InnerProductSpace.toDual ℝ H (gradient h x)) x :=
    fun x hx ↦ by
      have hsf := (hc1.contDiffAt (hK_open.mem_nhds hx)).hasStrictFDerivAt_fderiv one_ne_zero
      rwa [← hsf.hasFDerivAt.unique hsf.hasFDerivAt.differentiableAt.hasGradientAt.hasFDerivAt]
  rw [isWeaklyQuasarConvexOn_iff_clarkeGradSet_forall hK_open hK_conv
    (fun x hx ↦ isLocallyLipschitzAt_of_hasStrictFDerivAt' (hstrict x hx)) hρ hγ hxBar]
  refine forall₂_congr fun x hx ↦ ?_
  rw [(hstrict x hx).clarkeGradSet_eq_singleton]; simp

/-- Global first-order gradient characterization of `(ρ, γ)`-weak quasar-convexity for `C¹`
functions, deduced via the Clarke characterization. -/
theorem isWeaklyQuasarConvex_iff_gradient_of_contDiff {h : H → ℝ} (hc1 : ContDiff ℝ 1 h)
    {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : γ ∈ Set.Ioc 0 1) {xBar : H} (hxBar : xBar ∈ argminUniv h) :
    IsWeaklyQuasarConvex ρ γ h xBar ↔
      ∀ x : H, h x + (1 / γ) * ⟪gradient h x, xBar - x⟫_ℝ - (ρ / 2) * ‖x - xBar‖ ^ 2 ≤ h xBar := by
  simpa [isWeaklyQuasarConvex_def] using
    isWeaklyQuasarConvexOn_iff_gradient_of_contDiffOn isOpen_univ convex_univ hc1.contDiffOn hρ hγ
      (by simpa using hxBar)

end SmoothFirstOrder

/-! ### Restricted Secant Inequality, Local Quadratic Growth, and Stationary Points -/

section RegularityAndStationaryPoints

/-- Combining `(ρ, γ)`-weak quasar-convexity with `μ`-local quadratic growth on `zetaSublevel ζ h
xBar` (`ρ < μ`) yields the restricted secant inequality with parameter `γ * (μ - ρ) / 2 > 0`. -/
theorem hasRestrictedSecantIneqOn_of_hasLocalQuadraticGrowth {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {h : H → ℝ} (hdiff : Differentiable ℝ h) {ρ γ μ ζ : ℝ} {xBar : H}
    (hwqc : IsWeaklyQuasarConvex ρ γ h xBar) (hqg : HasLocalQuadraticGrowth μ ζ h xBar)
    (hρμ : ρ < μ) :
    0 < γ * (μ - ρ) / 2 ∧
      HasRestrictedSecantIneqOn (γ * (μ - ρ) / 2) h (zetaSublevel ζ h xBar) xBar := by
  rcases isWeaklyQuasarConvex_iff.1 hwqc with ⟨hρ, hγ, hxBar, _⟩
  refine ⟨div_pos (mul_pos hγ.1 (sub_pos.2 hρμ)) two_pos,
    hasRestrictedSecantIneqOn_iff.2 fun x hx ↦ ?_⟩
  have hfirst := (isWeaklyQuasarConvex_iff_gradient hdiff hρ hγ hxBar).1 hwqc x
  have hqg_x := (hasLocalQuadraticGrowth_iff.1 hqg).2 x hx
  have hmul := mul_le_mul_of_nonneg_left hfirst hγ.1.le
  rw [mul_sub, mul_add, one_div, mul_inv_cancel_left₀ hγ.1.ne',
    show xBar - x = -(x - xBar) by abel, inner_neg_right] at hmul
  linarith [mul_le_mul_of_nonneg_left hqg_x hγ.1.le]

/-- `ContDiff ℝ 1` corollary of `hasRestrictedSecantIneqOn_of_hasLocalQuadraticGrowth`. -/
theorem hasRestrictedSecantIneqOn_of_hasLocalQuadraticGrowth_of_contDiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {h : H → ℝ} (hc1 : ContDiff ℝ 1 h) {ρ γ μ ζ : ℝ} {xBar : H}
    (hwqc : IsWeaklyQuasarConvex ρ γ h xBar) (hqg : HasLocalQuadraticGrowth μ ζ h xBar)
    (hρμ : ρ < μ) :
    0 < γ * (μ - ρ) / 2 ∧
      HasRestrictedSecantIneqOn (γ * (μ - ρ) / 2) h (zetaSublevel ζ h xBar) xBar :=
  hasRestrictedSecantIneqOn_of_hasLocalQuadraticGrowth (hc1.differentiable one_ne_zero) hwqc hqg
    hρμ

/-- Under `(ρ, γ)`-weak quasar-convexity and `μ`-local quadratic growth with `ρ < μ`, the sublevel
set `zetaSublevel ζ h xBar` contains no spurious stationary points relative to `xBar`. -/
theorem not_isSpuriousStationaryPt_of_hasLocalQuadraticGrowth {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {h : H → ℝ} (hdiff : Differentiable ℝ h) {ρ γ μ ζ : ℝ} {xBar : H}
    (hwqc : IsWeaklyQuasarConvex ρ γ h xBar) (hqg : HasLocalQuadraticGrowth μ ζ h xBar)
    (hρμ : ρ < μ) :
    ∀ x ∈ zetaSublevel ζ h xBar, ¬ IsSpuriousStationaryPt h xBar x := by
  obtain ⟨hν_pos, hrsi⟩ := hasRestrictedSecantIneqOn_of_hasLocalQuadraticGrowth hdiff hwqc hqg hρμ
  intro x hx hspur
  rcases isSpuriousStationaryPt_iff.1 hspur with ⟨hgrad0, hne⟩
  have hineq := (hasRestrictedSecantIneqOn_iff.1 hrsi) x hx
  rw [hgrad0, inner_zero_left] at hineq
  linarith [mul_pos hν_pos (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)))]

/-- `ContDiff ℝ 1` corollary of `not_isSpuriousStationaryPt_of_hasLocalQuadraticGrowth`. -/
theorem not_isSpuriousStationaryPt_of_hasLocalQuadraticGrowth_of_contDiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {h : H → ℝ} (hc1 : ContDiff ℝ 1 h) {ρ γ μ ζ : ℝ} {xBar : H}
    (hwqc : IsWeaklyQuasarConvex ρ γ h xBar) (hqg : HasLocalQuadraticGrowth μ ζ h xBar)
    (hρμ : ρ < μ) :
    ∀ x ∈ zetaSublevel ζ h xBar, ¬ IsSpuriousStationaryPt h xBar x :=
  not_isSpuriousStationaryPt_of_hasLocalQuadraticGrowth (hc1.differentiable one_ne_zero) hwqc hqg
    hρμ

/-- Every `(ρ, γ)`-strongly quasar-convex function satisfies global quadratic growth at `xBar` with
modulus `γ * ρ / (2 - γ)`. -/
theorem IsStronglyQuasarConvex.quadraticGrowth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ γ : ℝ} {h : E → ℝ} {xBar : E}
    (hh : IsStronglyQuasarConvex ρ γ h xBar) :
    ∀ x : E, ((γ * ρ / (2 - γ)) / 2) * ‖x - xBar‖ ^ 2 ≤ h x - h xBar := by
  rcases isStronglyQuasarConvex_iff.1 hh with ⟨hρ, hγ, hxBar, hfor⟩
  intro x
  have h2γ_pos : 0 < 2 - γ := by linarith [hγ.2]
  rcases eq_or_lt_of_le hγ.2 with rfl | hγ1
  · have hle_ev : ∀ᶠ lam : ℝ in 𝓝[<] 1, lam * ((ρ / 2) * ‖x - xBar‖ ^ 2) ≤ h x - h xBar := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with lam ⟨hlam0, hlam1⟩
      have hmin : h xBar ≤ h (lam • xBar + (1 - lam) • x) := (mem_argminUniv_iff.1 hxBar) _
      have hineq := hfor x lam ⟨hlam0.le, hlam1.le⟩
      have h1 : (1 - lam) * (lam * ((ρ / 2) * ‖x - xBar‖ ^ 2)) ≤ (1 - lam) * (h x - h xBar) := by
        rw [show 1 - lam / (2 - 1) = 1 - lam by ring] at hineq; linarith
      exact le_of_mul_le_mul_left h1 (sub_pos.2 hlam1)
    have htend : Tendsto (fun lam : ℝ ↦ lam * ((ρ / 2) * ‖x - xBar‖ ^ 2)) (𝓝[<] 1)
        (𝓝 ((ρ / 2) * ‖x - xBar‖ ^ 2)) := by
      have hc : Continuous (fun lam : ℝ ↦ lam * ((ρ / 2) * ‖x - xBar‖ ^ 2)) := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    convert le_of_tendsto_of_tendsto htend tendsto_const_nhds hle_ev using 2; norm_num
  · have hineq := hfor x 1 ⟨zero_le_one, le_rfl⟩
    rw [one_smul, sub_self, zero_smul, add_zero, mul_one, mul_one] at hineq
    have hid : (1 - γ) * ((γ * ρ / (2 - γ)) / 2) = (γ * ρ / 2) * (1 - 1 / (2 - γ)) := by
      field_simp [h2γ_pos.ne']; ring
    have hmul :
        (1 - γ) * (((γ * ρ / (2 - γ)) / 2) * ‖x - xBar‖ ^ 2) ≤ (1 - γ) * (h x - h xBar) := by
      rw [← mul_assoc, hid]; linarith
    exact le_of_mul_le_mul_left hmul (sub_pos.2 hγ1)

/-- `(ρ, γ)`-strong quasar-convexity implies `HasLocalQuadraticGrowth (γ * ρ / (2 - γ)) ζ h xBar`
for every `ζ > 0`. -/
theorem IsStronglyQuasarConvex.hasLocalQuadraticGrowth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ γ ζ : ℝ} {h : E → ℝ} {xBar : E}
    (hh : IsStronglyQuasarConvex ρ γ h xBar) (hζ : 0 < ζ) :
    HasLocalQuadraticGrowth (γ * ρ / (2 - γ)) ζ h xBar :=
  hasLocalQuadraticGrowth_iff.2 ⟨hζ, fun x _ ↦ hh.quadraticGrowth x⟩

/-- `(ρ, γ)`-strong quasar-convexity implies `HasERealGlobalQuadraticGrowth` with modulus
`γ * ρ / (2 - γ)`. -/
theorem IsStronglyQuasarConvex.hasERealGlobalQuadraticGrowth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ γ : ℝ} {h : E → ℝ} {xBar : E}
    (hh : IsStronglyQuasarConvex ρ γ h xBar) :
    HasERealGlobalQuadraticGrowth (γ * ρ / (2 - γ)) (fun x ↦ (h x : EReal)) xBar :=
  hasERealGlobalQuadraticGrowth_iff.2 fun _ hζ ↦
    hasERealLocalQuadraticGrowth_coe_iff.2 (hh.hasLocalQuadraticGrowth hζ)

/-- Differentiable `(ρ, γ)`-strong quasar-convexity implies the global restricted secant inequality
with parameter `γ * ρ / 2`. -/
theorem IsStronglyQuasarConvex.hasRestrictedSecantIneqOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ρ γ : ℝ} {h : H → ℝ} {xBar : H} (hh : IsStronglyQuasarConvex ρ γ h xBar)
    (hdiff : Differentiable ℝ h) :
    HasRestrictedSecantIneqOn (γ * ρ / 2) h Set.univ xBar := by
  rcases isStronglyQuasarConvex_iff.1 hh with ⟨hρ, hγ, hxBar, _⟩
  refine hasRestrictedSecantIneqOn_iff.2 fun y _ ↦ ?_
  have hfirst := (isStronglyQuasarConvex_iff_gradient hdiff hρ hγ hxBar).1 hh y
  have hmin : 0 ≤ h y - h xBar := sub_nonneg.2 ((mem_argminUniv_iff.1 hxBar) y)
  have hmul := mul_le_mul_of_nonneg_left hfirst hγ.1.le
  rw [mul_add, mul_add, one_div, mul_inv_cancel_left₀ hγ.1.ne',
    show xBar - y = -(y - xBar) by abel, inner_neg_right] at hmul
  linarith [mul_nonneg hγ.1.le hmin]

end RegularityAndStationaryPoints

end NonsmoothOptimization
