/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, Ba Khiet Le, "Stationarity
   Floors and Vanishing Perturbations in Sharpness-Aware Minimization", arXiv:2608.06692,
   https://arxiv.org/abs/2608.06692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06692.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exact Stationarity Floor and Clipped Recursion on a 1D Quadratic

Section 3.2 and Section 5.1 clipped quadratic recursion from Samir Adly
and Ba Khiet Le, *Stationarity Floors and Vanishing Perturbations in Sharpness-Aware Minimization*
(`arXiv:2608.06692`, 2026-08-07), on the smooth quadratic objective `quadObj L x = L * x ^ 2 / 2`
over `ℝ`.

## Main declarations

All declarations live in `Papers.arxiv_2608_06692`:

* Quadratic objective: `quadObj`, `quadObj_def`, `quadObj_apply`, `quadObj_nonneg`,
  `quadObj_zero`, `bddBelow_range_quadObj`, `sInf_range_quadObj`, `hasDerivAt_quadObj`,
  `deriv_quadObj`, `hasGradientAt_quadObj`, `gradient_quadObj`, `norm_gradient_quadObj`,
  `abs_deriv_quadObj_eq_norm_gradient`, `hasLipschitzGrad_quadObj`.
* Constant-$\rho$ $\mathrm{SAM}_\alpha$ on `quadObj L`: `samAlphaPerturb_quadObj_of_ne`,
  `samAlphaStep_quadObj_eq_sub_perturb`, `samAlphaStep_quadObj_of_ne`,
  `quadratic_samAlpha_ne_zero`, `quadratic_samAlpha_recursion`,
  `quadratic_samAlpha_eq_of_alpha_one`, `quadratic_samAlpha_limit`.
* Unnormalized SAM ($\alpha = 0$) on `quadObj L`: `quadratic_usam_recursion`,
  `quadratic_usam_eq_pow`, `quadratic_usam_tendsto_zero`, `quadratic_usam_const`,
  `quadratic_usam_tendsto_atTop`, `quadratic_usam_behavior`, `quadratic_usam_trichotomy`.
* Clipped $\mathrm{SAM}_\alpha$ on `quadObj L`: `clippedSamStep_quadObj_of_le`,
  `quadratic_clipped_recursion`, `quadratic_clipped_ne_zero`, `quadratic_clipped_active_persist`,
  `quadratic_clipped_eq_pow_of_active`, `quadratic_clipped_tendsto_zero_of_active`.

## Source correspondence

From `Adly_Le_2026.tex` (`arXiv:2608.06692`, 2026-08-07):

* Section 3.2, : `quadratic_samAlpha_recursion`, `quadratic_samAlpha_limit`,
  `quadratic_usam_recursion`, `quadratic_usam_behavior`, `quadratic_usam_trichotomy`.
* Section 5.1 (Quadratic floor, `s_{k+1} = θ s_k` once clipped): `quadratic_clipped_recursion`,
  `quadratic_clipped_active_persist`, `quadratic_clipped_tendsto_zero_of_active`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set TauCeti Topology

namespace Papers.arxiv_2608_06692

/-! ### 1D quadratic objective `quadObj L x = L * x ^ 2 / 2` -/

section QuadraticObjective

/-- One-dimensional quadratic objective $f(x) = \frac{L}{2} x^2$. -/
def quadObj (L x : ℝ) : ℝ :=
  L * x ^ 2 / 2

/-- Definitional formula for `quadObj`. -/
theorem quadObj_def (L x : ℝ) : quadObj L x = L * x ^ 2 / 2 := by rfl

/-- Pointwise evaluation of `quadObj`. -/
@[simp, grind =]
theorem quadObj_apply (L x : ℝ) : quadObj L x = L * x ^ 2 / 2 := by rfl

/-- When `0 ≤ L`, `quadObj L` is everywhere nonnegative. -/
theorem quadObj_nonneg {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : 0 ≤ quadObj L x := by
  rw [quadObj_def]
  positivity

/-- At `0`, `quadObj L` vanishes. -/
theorem quadObj_zero (L : ℝ) : quadObj L 0 = 0 := by
  simp

/-- When `0 ≤ L`, the range of `quadObj L` is bounded below by `0`. -/
theorem bddBelow_range_quadObj {L : ℝ} (hL : 0 ≤ L) : BddBelow (Set.range (quadObj L)) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact quadObj_nonneg hL x⟩

/-- When `0 ≤ L`, the global infimum of `quadObj L` is `0`. -/
theorem sInf_range_quadObj {L : ℝ} (hL : 0 ≤ L) : sInf (Set.range (quadObj L)) = 0 := by
  refine le_antisymm ?_ ?_
  · exact csInf_le (bddBelow_range_quadObj hL) ⟨0, quadObj_zero L⟩
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    exact quadObj_nonneg hL x

/-- Real derivative witness for `quadObj L` at `x`. -/
theorem hasDerivAt_quadObj (L x : ℝ) : HasDerivAt (quadObj L) (L * x) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ L * y ^ 2 / 2) (L * ((2 : ℕ) * x ^ (2 - 1)) / 2) x :=
    ((hasDerivAt_pow 2 x).const_mul L).div_const 2
  have hslope : L * ((2 : ℕ) * x ^ (2 - 1)) / 2 = L * x := by
    norm_num
    ring
  rw [hslope] at hd
  have hfun : (fun y : ℝ ↦ L * y ^ 2 / 2) = quadObj L := funext (quadObj_apply L)
  rwa [hfun] at hd

/-- Real derivative of `quadObj L` at `x` is `L * x`. -/
theorem deriv_quadObj (L x : ℝ) : deriv (quadObj L) x = L * x :=
  (hasDerivAt_quadObj L x).deriv

/-- Gradient witness for `quadObj L` at `x`. -/
theorem hasGradientAt_quadObj (L x : ℝ) : HasGradientAt (quadObj L) (L * x) x :=
  (hasDerivAt_quadObj L x).hasGradientAt'

/-- Gradient of `quadObj L` at `x` is `L * x`. -/
theorem gradient_quadObj (L x : ℝ) : gradient (quadObj L) x = L * x :=
  (hasGradientAt_quadObj L x).gradient

/-- Norm of the gradient of `quadObj L` at `x`. -/
theorem norm_gradient_quadObj (L x : ℝ) : ‖gradient (quadObj L) x‖ = |L| * |x| := by
  rw [gradient_quadObj, Real.norm_eq_abs, abs_mul]

/-- Absolute value of `deriv (quadObj L) x` equals `‖gradient (quadObj L) x‖`. -/
theorem abs_deriv_quadObj_eq_norm_gradient (L x : ℝ) :
    |deriv (quadObj L) x| = ‖gradient (quadObj L) x‖ := by
  rw [deriv_quadObj, gradient_quadObj, Real.norm_eq_abs]

/-- When `0 ≤ L`, `quadObj L` satisfies `TauCeti.HasLipschitzGrad L`. -/
theorem hasLipschitzGrad_quadObj {L : ℝ} (hL : 0 ≤ L) :
    HasLipschitzGrad L (quadObj L) (gradient (quadObj L)) := by
  refine hasLipschitzGrad_iff.2 ⟨hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_quadObj]
    exact hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_quadObj L x)
  · rw [gradient_quadObj, gradient_quadObj, ← mul_sub, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hL]

end QuadraticObjective

/-! ### Section 3.2: Constant-`ρ` `SAM_α` on `quadObj L` (`thm:quadratic`) -/

section ConstantAlphaQuadratic

private lemma eq_abs_mul_sign (x : ℝ) : x = |x| * Real.sign x := by
  obtain hn | rfl | hp := lt_trichotomy x 0
  · rw [abs_of_neg hn, Real.sign_of_neg hn]
    ring
  · simp
  · rw [abs_of_pos hp, Real.sign_of_pos hp]
    ring

private lemma abs_sign_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |Real.sign x| = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> simp [h]

private lemma rpow_one_sub_eq_mul_inv {a α : ℝ} (ha : 0 < a) :
    a ^ (1 - α) = a * (a ^ α)⁻¹ := by
  rw [sub_eq_add_neg, Real.rpow_add ha, Real.rpow_one, Real.rpow_neg ha.le]

/-- Explicit perturbation formula for constant-`ρ` `SAM_α` on `quadObj L` when `0 < L` and
`x ≠ 0`:
`samAlphaPerturb (quadObj L) ρ α x = x + ρ * L ^ (1 - α) * |x| ^ (1 - α) * Real.sign x`. -/
theorem samAlphaPerturb_quadObj_of_ne {L ρ α x : ℝ} (hL : 0 < L) (hx : x ≠ 0) :
    samAlphaPerturb (quadObj L) ρ α x =
      x + ρ * L ^ (1 - α) * |x| ^ (1 - α) * Real.sign x := by
  have hg : gradient (quadObj L) x ≠ 0 := by
    rw [gradient_quadObj]
    exact mul_ne_zero hL.ne' hx
  rw [samAlphaPerturb_of_grad_ne_zero ρ α hg, gradient_quadObj, Real.norm_eq_abs, abs_mul,
    abs_of_pos hL, Real.mul_rpow hL.le (abs_nonneg x), smul_eq_mul]
  have hxpos : 0 < |x| := abs_pos.2 hx
  have hLpow : L ^ (1 - α) = L * (L ^ α)⁻¹ := rpow_one_sub_eq_mul_inv hL
  have hxpow : |x| ^ (1 - α) = |x| * (|x| ^ α)⁻¹ := rpow_one_sub_eq_mul_inv hxpos
  conv_lhs => rhs; rhs; rw [eq_abs_mul_sign x]
  rw [hLpow, hxpow, div_eq_mul_inv, mul_inv]
  ring

/-- For stepsize `h = 1 / L` (`0 < L`), one step of constant-`ρ` `SAM_α` on `quadObj L` equals
`x - samAlphaPerturb (quadObj L) ρ α x`. -/
theorem samAlphaStep_quadObj_eq_sub_perturb {L ρ α x : ℝ} (hL : 0 < L) :
    samAlphaStep (quadObj L) (1 / L) ρ α x = x - samAlphaPerturb (quadObj L) ρ α x := by
  by_cases hx : x = 0
  · subst hx
    have hg : gradient (quadObj L) 0 = 0 := by rw [gradient_quadObj, mul_zero]
    rw [samAlphaStep_of_grad_eq_zero _ _ _ hg, samAlphaPerturb_of_grad_eq_zero _ _ hg, sub_zero]
  · have hg : gradient (quadObj L) x ≠ 0 := by
      rw [gradient_quadObj]
      exact mul_ne_zero hL.ne' hx
    rw [samAlphaStep_of_grad_ne_zero _ _ _ hg, gradient_quadObj, smul_eq_mul,
      ← mul_assoc, one_div_mul_cancel hL.ne', one_mul]

/-- Explicit step formula for constant-`ρ` `SAM_α` on `quadObj L` when `0 < L` and `x ≠ 0`. -/
theorem samAlphaStep_quadObj_of_ne {L ρ α x : ℝ} (hL : 0 < L) (hx : x ≠ 0) :
    samAlphaStep (quadObj L) (1 / L) ρ α x =
      -(ρ * L ^ (1 - α) * |x| ^ (1 - α) * Real.sign x) := by
  rw [samAlphaStep_quadObj_eq_sub_perturb hL, samAlphaPerturb_quadObj_of_ne hL hx]
  ring

/-- For `0 < L`, `0 < ρ`, and `x₀ ≠ 0`, every iterate of constant-`ρ` `SAM_α` on `quadObj L`
with `h = 1 / L` remains nonzero. -/
theorem quadratic_samAlpha_ne_zero {L ρ α x₀ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hx₀ : x₀ ≠ 0)
    (k : ℕ) : samAlphaIter (quadObj L) (1 / L) ρ α x₀ k ≠ 0 := by
  induction k with
  | zero =>
    rw [samAlphaIter_zero]
    exact hx₀
  | succ k ih =>
    rw [samAlphaIter_succ, samAlphaStep_quadObj_of_ne hL ih, neg_ne_zero]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero hρ.ne' ?_) ?_) ?_
    · exact (Real.rpow_pos_of_pos hL (1 - α)).ne'
    · exact (Real.rpow_pos_of_pos (abs_pos.2 ih) (1 - α)).ne'
    · exact Real.sign_eq_zero_iff.not.2 ih

private lemma norm_gradient_samAlphaIter_pos {L ρ α x₀ : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (hx₀ : x₀ ≠ 0) (k : ℕ) :
    0 < ‖gradient (quadObj L) (samAlphaIter (quadObj L) (1 / L) ρ α x₀ k)‖ := by
  rw [norm_gradient_quadObj, abs_of_pos hL]
  exact mul_pos hL (abs_pos.2 (quadratic_samAlpha_ne_zero hL hρ hx₀ k))

/-- **Theorem 7 (quadratic gradient-norm recursion):** for `0 < L`, `0 < ρ`, `x₀ ≠ 0`, and any
`α : ℝ`, the sequence `s_k = ‖gradient (quadObj L) (x k)‖` along `h = 1 / L` satisfies
`s (k + 1) = L * ρ * s k ^ (1 - α)`. -/
theorem quadratic_samAlpha_recursion {L ρ α x₀ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hx₀ : x₀ ≠ 0)
    (k : ℕ) :
    ‖gradient (quadObj L) (samAlphaIter (quadObj L) (1 / L) ρ α x₀ (k + 1))‖ =
      L * ρ * ‖gradient (quadObj L) (samAlphaIter (quadObj L) (1 / L) ρ α x₀ k)‖ ^ (1 - α) := by
  set x := samAlphaIter (quadObj L) (1 / L) ρ α x₀
  have hxk : x k ≠ 0 := quadratic_samAlpha_ne_zero hL hρ hx₀ k
  have hstep : x (k + 1) = -(ρ * L ^ (1 - α) * |x k| ^ (1 - α) * Real.sign (x k)) := by
    rw [show x (k + 1) = samAlphaIter (quadObj L) (1 / L) ρ α x₀ (k + 1) from rfl,
      samAlphaIter_succ, samAlphaStep_quadObj_of_ne hL hxk]
  have hrhs_nn : 0 ≤ ρ * L ^ (1 - α) * |x k| ^ (1 - α) :=
    mul_nonneg (mul_nonneg hρ.le (Real.rpow_nonneg hL.le _))
      (Real.rpow_nonneg (abs_nonneg _) _)
  rw [norm_gradient_quadObj, norm_gradient_quadObj, hstep, abs_of_pos hL, abs_neg, abs_mul,
    abs_of_nonneg hrhs_nn, abs_sign_of_ne_zero hxk, mul_one, Real.mul_rpow hL.le (abs_nonneg _)]
  ring

/-- For `α = 1` (normalized SAM), after the first step `s (k + 1) = L * ρ` identically. -/
theorem quadratic_samAlpha_eq_of_alpha_one {L ρ x₀ : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (hx₀ : x₀ ≠ 0) (k : ℕ) :
    ‖gradient (quadObj L) (samAlphaIter (quadObj L) (1 / L) ρ 1 x₀ (k + 1))‖ = L * ρ := by
  have hrec := quadratic_samAlpha_recursion (α := 1) hL hρ hx₀ k
  simpa [sub_self, Real.rpow_zero] using hrec

/-- **Theorem 7 (quadratic stationarity floor limit):** for `0 < L`, `0 < ρ`, `0 < α ≤ 1`,
and `x₀ ≠ 0`, `‖gradient (quadObj L) (samAlphaIter (quadObj L) (1 / L) ρ α x₀ k)‖` converges to
`(L * ρ) ^ (1 / α)`. Handles both `α = 1` and `0 < α < 1`. -/
theorem quadratic_samAlpha_limit {L ρ α x₀ : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hx₀ : x₀ ≠ 0) :
    Tendsto (fun k ↦ ‖gradient (quadObj L) (samAlphaIter (quadObj L) (1 / L) ρ α x₀ k)‖)
      atTop (𝓝 ((L * ρ) ^ (1 / α))) := by
  set s : ℕ → ℝ := fun k ↦ ‖gradient (quadObj L) (samAlphaIter (quadObj L) (1 / L) ρ α x₀ k)‖
  rcases hα1.eq_or_lt with rfl | hα_lt
  · rw [div_one, Real.rpow_one]
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
    exact quadratic_samAlpha_eq_of_alpha_one hL hρ hx₀ m
  · have hLr_pos : 0 < L * ρ := mul_pos hL hρ
    have hs_pos : ∀ k, 0 < s k := norm_gradient_samAlphaIter_pos hL hρ hx₀
    let r : ℝ := 1 - α
    let c : ℝ := Real.log (L * ρ)
    let uStar : ℝ := α⁻¹ * c
    have hr0 : 0 ≤ r := sub_nonneg.2 hα_lt.le
    have hr1 : r < 1 := sub_lt_self 1 hα0
    have hlog_rec : ∀ k, Real.log (s (k + 1)) = c + r * Real.log (s k) := by
      intro k
      have hrec : s (k + 1) = L * ρ * s k ^ r := quadratic_samAlpha_recursion hL hρ hx₀ k
      rw [hrec, Real.log_mul hLr_pos.ne' (Real.rpow_pos_of_pos (hs_pos k) r).ne',
        Real.log_rpow (hs_pos k) r]
    have hfixed : uStar = c + r * uStar := by
      dsimp only [uStar, r]
      field_simp [hα0.ne']
      ring
    have hlog_closed : ∀ k, Real.log (s k) = uStar + r ^ k * (Real.log (s 0) - uStar) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc Real.log (s (k + 1))
            = c + r * Real.log (s k) := hlog_rec k
          _ = c + r * (uStar + r ^ k * (Real.log (s 0) - uStar)) := by rw [ih]
          _ = (c + r * uStar) + r ^ (k + 1) * (Real.log (s 0) - uStar) := by
              rw [pow_succ']
              ring
          _ = uStar + r ^ (k + 1) * (Real.log (s 0) - uStar) := by rw [← hfixed]
    have hlog_tend : Tendsto (fun k ↦ Real.log (s k)) atTop (𝓝 uStar) := by
      have hrpow : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
      have haff : Tendsto (fun k : ℕ ↦ uStar + r ^ k * (Real.log (s 0) - uStar)) atTop
          (𝓝 (uStar + 0 * (Real.log (s 0) - uStar))) :=
        tendsto_const_nhds.add (hrpow.mul_const _)
      simpa only [zero_mul, add_zero, ← hlog_closed] using haff
    have hexp_tend : Tendsto (fun k ↦ Real.exp (Real.log (s k))) atTop (𝓝 (Real.exp uStar)) :=
      (Real.continuous_exp.continuousAt).tendsto.comp hlog_tend
    have hexp_lhs : (fun k ↦ Real.exp (Real.log (s k))) = s :=
      funext fun k ↦ Real.exp_log (hs_pos k)
    have hexp_rhs : Real.exp uStar = (L * ρ) ^ (1 / α) := by
      rw [Real.rpow_def_of_pos hLr_pos, one_div, mul_comm]
    rwa [hexp_lhs, hexp_rhs] at hexp_tend

end ConstantAlphaQuadratic

/-! ### Section 3.2: Unnormalized SAM (`α = 0`) on `quadObj L` -/

section UnnormalizedSamQuadratic

/-- For `α = 0`, `0 < L`, and `0 ≤ ρ`, `s (k + 1) = L * ρ * s k`. -/
theorem quadratic_usam_recursion {L ρ : ℝ} (hL : 0 < L) (hρ : 0 ≤ ρ) (x₀ : ℝ) (k : ℕ) :
    ‖gradient (quadObj L) (samAlphaIter (quadObj L) (1 / L) ρ 0 x₀ (k + 1))‖ =
      L * ρ * ‖gradient (quadObj L) (samAlphaIter (quadObj L) (1 / L) ρ 0 x₀ k)‖ := by
  set xk := samAlphaIter (quadObj L) (1 / L) ρ 0 x₀ k
  have hstep : samAlphaIter (quadObj L) (1 / L) ρ 0 x₀ (k + 1) = -(L * ρ) * xk := by
    rw [samAlphaIter_succ, samAlphaStep_zero_alpha, gradient_quadObj, gradient_quadObj]
    change xk - (1 / L) * (L * (xk + ρ * (L * xk))) = -(L * ρ) * xk
    field_simp [hL.ne']
    ring
  rw [hstep, norm_gradient_quadObj, norm_gradient_quadObj, abs_of_pos hL, abs_mul, abs_neg,
    abs_mul, abs_of_pos hL, abs_of_nonneg hρ]
  ring

/-- Closed form for `α = 0`: `s k = (L * ρ) ^ k * s 0`. -/
theorem quadratic_usam_eq_pow {L ρ : ℝ} (hL : 0 < L) (hρ : 0 ≤ ρ) (x₀ : ℝ) (k : ℕ) :
    ‖gradient (quadObj L) (samAlphaIter (quadObj L) (1 / L) ρ 0 x₀ k)‖ =
      (L * ρ) ^ k * ‖gradient (quadObj L) x₀‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [quadratic_usam_recursion hL hρ x₀ k, ih, pow_succ']
    ring

/-- For `α = 0`, if `L * ρ < 1` then the gradient norm converges to `0`. -/
theorem quadratic_usam_tendsto_zero {L ρ : ℝ} (hL : 0 < L) (hρ : 0 ≤ ρ) (hlr : L * ρ < 1)
    (x₀ : ℝ) :
    Tendsto (fun k ↦ ‖gradient (quadObj L) (samAlphaIter (quadObj L) (1 / L) ρ 0 x₀ k)‖)
      atTop (𝓝 0) := by
  simp_rw [quadratic_usam_eq_pow hL hρ x₀]
  have hpow : Tendsto (fun k : ℕ ↦ (L * ρ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hL.le hρ) hlr
  simpa using hpow.mul_const ‖gradient (quadObj L) x₀‖

/-- For `α = 0`, if `L * ρ = 1` then the gradient norm remains constant. -/
theorem quadratic_usam_const {L ρ : ℝ} (hL : 0 < L) (hρ : 0 ≤ ρ) (hlr : L * ρ = 1)
    (x₀ : ℝ) (k : ℕ) :
    ‖gradient (quadObj L) (samAlphaIter (quadObj L) (1 / L) ρ 0 x₀ k)‖ =
      ‖gradient (quadObj L) x₀‖ := by
  rw [quadratic_usam_eq_pow hL hρ x₀ k, hlr, one_pow, one_mul]

/-- For `α = 0`, if `1 < L * ρ` and `x₀ ≠ 0`, then the gradient norm diverges to `+∞`. -/
theorem quadratic_usam_tendsto_atTop {L ρ x₀ : ℝ} (hL : 0 < L) (hlr : 1 < L * ρ) (hx₀ : x₀ ≠ 0) :
    Tendsto (fun k ↦ ‖gradient (quadObj L) (samAlphaIter (quadObj L) (1 / L) ρ 0 x₀ k)‖)
      atTop atTop := by
  have hρ : 0 ≤ ρ := by
    by_contra! hneg
    have : L * ρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL.le hneg.le
    linarith
  simp_rw [quadratic_usam_eq_pow hL hρ x₀]
  have hg0 : 0 < ‖gradient (quadObj L) x₀‖ := by
    rw [norm_gradient_quadObj, abs_of_pos hL]
    exact mul_pos hL (abs_pos.2 hx₀)
  exact (tendsto_pow_atTop_atTop_of_one_lt hlr).atTop_mul_const hg0

/-- **Theorem 7 (`α = 0` trichotomy in gradient-norm form):** for `0 < L`, `0 < ρ`, and `x₀ ≠ 0`,
the unnormalized SAM gradient norm converges to `0` if `L * ρ < 1`, stays constant if
`L * ρ = 1`, and diverges to `atTop` if `1 < L * ρ`. -/
theorem quadratic_usam_behavior {L ρ x₀ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hx₀ : x₀ ≠ 0) :
    (L * ρ < 1 →
      Tendsto (fun k ↦ ‖gradient (quadObj L) (samAlphaIter (quadObj L) (1 / L) ρ 0 x₀ k)‖)
        atTop (𝓝 0)) ∧
    (L * ρ = 1 →
      ∀ k, ‖gradient (quadObj L) (samAlphaIter (quadObj L) (1 / L) ρ 0 x₀ k)‖ =
        ‖gradient (quadObj L) x₀‖) ∧
    (1 < L * ρ →
      Tendsto (fun k ↦ ‖gradient (quadObj L) (samAlphaIter (quadObj L) (1 / L) ρ 0 x₀ k)‖)
        atTop atTop) :=
  ⟨fun hlt ↦ quadratic_usam_tendsto_zero hL hρ.le hlt x₀,
   fun heq k ↦ quadratic_usam_const hL hρ.le heq x₀ k,
   fun hgt ↦ quadratic_usam_tendsto_atTop hL hgt hx₀⟩

/-- **Theorem 7 (`α = 0` trichotomy in scalar derivative form `s_k = |f'(x_k)|`).** -/
theorem quadratic_usam_trichotomy {L ρ x₀ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hx₀ : x₀ ≠ 0) :
    (L * ρ < 1 →
      Tendsto (fun k ↦ |deriv (quadObj L) (samAlphaIter (quadObj L) (1 / L) ρ 0 x₀ k)|)
        atTop (𝓝 0)) ∧
    (L * ρ = 1 →
      ∀ k, |deriv (quadObj L) (samAlphaIter (quadObj L) (1 / L) ρ 0 x₀ k)| =
        |deriv (quadObj L) x₀|) ∧
    (1 < L * ρ →
      Tendsto (fun k ↦ |deriv (quadObj L) (samAlphaIter (quadObj L) (1 / L) ρ 0 x₀ k)|)
        atTop atTop) := by
  simp_rw [abs_deriv_quadObj_eq_norm_gradient]
  exact quadratic_usam_behavior hL hρ hx₀

end UnnormalizedSamQuadratic

/-! ### Section 5.1: Clipped `SAM_α` recursion on `quadObj L` -/

section ClippedSamQuadratic

/-- When clipping is active (`θ / L * ‖gradient (quadObj L) x‖ ^ α ≤ ρ`) and `0 < L`, one step
of clipped `SAM_α` on `quadObj L` with `h = 1 / L` maps `x` to `-θ * x`. -/
theorem clippedSamStep_quadObj_of_le {L ρ α θ x : ℝ} (hL : 0 < L)
    (hclip : θ / L * ‖gradient (quadObj L) x‖ ^ α ≤ ρ) :
    clippedSamStep (quadObj L) L (1 / L) ρ α θ x = -θ * x := by
  by_cases hx : x = 0
  · subst hx
    have hg : gradient (quadObj L) 0 = 0 := by rw [gradient_quadObj, mul_zero]
    rw [clippedSamStep_of_grad_eq_zero _ _ _ _ _ hg, mul_zero]
  · have hg : gradient (quadObj L) x ≠ 0 := by
      rw [gradient_quadObj]
      exact mul_ne_zero hL.ne' hx
    rw [clippedSamStep_of_grad_ne_zero _ _ _ _ _ hg, clippedSamPerturb_eq_add_smul_of_le hclip,
      gradient_quadObj, gradient_quadObj, smul_eq_mul, smul_eq_mul]
    field_simp [hL.ne']
    ring

/-- **Section 5.1 (clipped quadratic recursion):** whenever clipping is active at step `k`,
`‖gradient (quadObj L) (x (k + 1))‖ = θ * ‖gradient (quadObj L) (x k)‖`. -/
theorem quadratic_clipped_recursion {L ρ α θ x₀ : ℝ} (hL : 0 < L) (hθ : 0 ≤ θ) (k : ℕ)
    (hclip : θ / L *
      ‖gradient (quadObj L) (clippedSamIter (quadObj L) L (1 / L) ρ α θ x₀ k)‖ ^ α ≤ ρ) :
    ‖gradient (quadObj L) (clippedSamIter (quadObj L) L (1 / L) ρ α θ x₀ (k + 1))‖ =
      θ * ‖gradient (quadObj L) (clippedSamIter (quadObj L) L (1 / L) ρ α θ x₀ k)‖ := by
  rw [clippedSamIter_succ, clippedSamStep_quadObj_of_le hL hclip, gradient_quadObj,
    gradient_quadObj, Real.norm_eq_abs, Real.norm_eq_abs,
    show L * (-θ * clippedSamIter (quadObj L) L (1 / L) ρ α θ x₀ k) =
      θ * (-(L * clippedSamIter (quadObj L) L (1 / L) ρ α θ x₀ k)) by ring,
    abs_mul, abs_of_nonneg hθ, abs_neg]

/-- For `0 < L`, `0 < ρ`, `0 < θ`, and `x₀ ≠ 0`, every iterate of clipped `SAM_α` on
`quadObj L` with `h = 1 / L` stays nonzero. -/
theorem quadratic_clipped_ne_zero {L ρ α θ x₀ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hx₀ : x₀ ≠ 0) (k : ℕ) :
    clippedSamIter (quadObj L) L (1 / L) ρ α θ x₀ k ≠ 0 := by
  induction k with
  | zero =>
    rw [clippedSamIter_zero]
    exact hx₀
  | succ k ih =>
    rw [clippedSamIter_succ]
    set xk := clippedSamIter (quadObj L) L (1 / L) ρ α θ x₀ k
    rcases le_or_gt (θ / L * ‖gradient (quadObj L) xk‖ ^ α) ρ with hclip | hunclip
    · rw [clippedSamStep_quadObj_of_le hL hclip, neg_mul, neg_ne_zero]
      exact mul_ne_zero hθ.ne' ih
    · rw [clippedSamStep_eq_samAlphaStep_of_le (1 / L) hunclip.le,
        samAlphaStep_quadObj_of_ne hL ih, neg_ne_zero]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero hρ.ne' ?_) ?_) ?_
      · exact (Real.rpow_pos_of_pos hL (1 - α)).ne'
      · exact (Real.rpow_pos_of_pos (abs_pos.2 ih) (1 - α)).ne'
      · exact Real.sign_eq_zero_iff.not.2 ih

/-- For `0 < L`, `0 ≤ θ ≤ 1`, and `0 ≤ α`, once clipping is active at step `k`, it remains active
for every future iterate `m ≥ k`. -/
theorem quadratic_clipped_active_persist {L ρ α θ x₀ : ℝ} (hL : 0 < L) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hα : 0 ≤ α) {k : ℕ}
    (hclip : θ / L *
      ‖gradient (quadObj L) (clippedSamIter (quadObj L) L (1 / L) ρ α θ x₀ k)‖ ^ α ≤ ρ) :
    ∀ {m : ℕ}, k ≤ m →
      θ / L *
        ‖gradient (quadObj L) (clippedSamIter (quadObj L) L (1 / L) ρ α θ x₀ m)‖ ^ α ≤ ρ := by
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simpa using hclip
  | succ d ih =>
    have hkd : k ≤ k + d := Nat.le_add_right k d
    have hprev := ih hkd
    have hrec := quadratic_clipped_recursion hL hθ0 (k + d) hprev
    rw [← add_assoc, hrec]
    have hle : ‖gradient (quadObj L) (clippedSamIter (quadObj L) L (1 / L) ρ α θ x₀ (k + d))‖ *
        θ ≤ ‖gradient (quadObj L) (clippedSamIter (quadObj L) L (1 / L) ρ α θ x₀ (k + d))‖ :=
      mul_le_of_le_one_right (norm_nonneg _) hθ1
    rw [mul_comm] at hle
    have hrpow :
        (θ * ‖gradient (quadObj L) (clippedSamIter (quadObj L) L (1 / L) ρ α θ x₀ (k + d))‖) ^ α
          ≤ ‖gradient (quadObj L) (clippedSamIter (quadObj L) L (1 / L) ρ α θ x₀ (k + d))‖ ^ α :=
      Real.rpow_le_rpow (mul_nonneg hθ0 (norm_nonneg _)) hle hα
    exact (mul_le_mul_of_nonneg_left hrpow (div_nonneg hθ0 hL.le)).trans hprev

/-- Once clipping is active at step `k` (with `0 < L`, `0 ≤ θ ≤ 1`, `0 ≤ α`), the gradient norm
decays geometrically as `s (k + d) = θ ^ d * s k`. -/
theorem quadratic_clipped_eq_pow_of_active {L ρ α θ x₀ : ℝ} (hL : 0 < L) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hα : 0 ≤ α) {k : ℕ}
    (hclip : θ / L *
      ‖gradient (quadObj L) (clippedSamIter (quadObj L) L (1 / L) ρ α θ x₀ k)‖ ^ α ≤ ρ)
    (d : ℕ) :
    ‖gradient (quadObj L) (clippedSamIter (quadObj L) L (1 / L) ρ α θ x₀ (k + d))‖ =
      θ ^ d * ‖gradient (quadObj L) (clippedSamIter (quadObj L) L (1 / L) ρ α θ x₀ k)‖ := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hkd : k ≤ k + d := Nat.le_add_right k d
    have hact := quadratic_clipped_active_persist hL hθ0 hθ1 hα hclip hkd
    rw [← add_assoc, quadratic_clipped_recursion hL hθ0 (k + d) hact, ih, pow_succ', mul_assoc]

/-- Once clipping is active at step `k` (with `0 < L`, `0 ≤ θ < 1`, `0 ≤ α`), the clipped
gradient norms converge to `0`. -/
theorem quadratic_clipped_tendsto_zero_of_active {L ρ α θ x₀ : ℝ} (hL : 0 < L) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hα : 0 ≤ α) {k : ℕ}
    (hclip : θ / L *
      ‖gradient (quadObj L) (clippedSamIter (quadObj L) L (1 / L) ρ α θ x₀ k)‖ ^ α ≤ ρ) :
    Tendsto
      (fun m ↦ ‖gradient (quadObj L) (clippedSamIter (quadObj L) L (1 / L) ρ α θ x₀ m)‖)
      atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat k]
  have heq :
      (fun d ↦ ‖gradient (quadObj L)
        (clippedSamIter (quadObj L) L (1 / L) ρ α θ x₀ (d + k))‖) =
        fun d ↦ θ ^ d *
          ‖gradient (quadObj L) (clippedSamIter (quadObj L) L (1 / L) ρ α θ x₀ k)‖ := by
    ext d
    rw [add_comm d k]
    exact quadratic_clipped_eq_pow_of_active hL hθ0 hθ1.le hα hclip d
  rw [heq]
  have hpow : Tendsto (fun d : ℕ ↦ θ ^ d) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1
  simpa using hpow.mul_const
    ‖gradient (quadObj L) (clippedSamIter (quadObj L) L (1 / L) ρ α θ x₀ k)‖

/-- For `0 < L` and `0 < θ`, the clipping threshold `θ / L * ‖gradient (quadObj L) x‖ ^ α ≤ ρ`
is equivalent to `|L * x| ^ α ≤ L * ρ / θ`. -/
theorem quadratic_clipped_cond_iff {L ρ α θ x : ℝ} (hL : 0 < L) (hθ : 0 < θ) :
    θ / L * ‖gradient (quadObj L) x‖ ^ α ≤ ρ ↔ |L * x| ^ α ≤ L * ρ / θ := by
  rw [gradient_quadObj, Real.norm_eq_abs, mul_comm (θ / L),
    ← le_div_iff₀ (div_pos hθ hL), div_div_eq_mul_div, mul_comm ρ L]

/-- Once `|L * x_k| ^ α ≤ L * ρ / θ` holds (with `0 < L`, `0 < θ ≤ 1`, `0 ≤ α`), the threshold
remains satisfied for all future iterates `m ≥ k`. -/
theorem quadratic_clipped_active_persist_of_abs_le {L ρ α θ x₀ : ℝ} (hL : 0 < L)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hα : 0 ≤ α) {k : ℕ}
    (habs : |L * clippedSamIter (quadObj L) L (1 / L) ρ α θ x₀ k| ^ α ≤ L * ρ / θ) :
    ∀ {m : ℕ}, k ≤ m →
      |L * clippedSamIter (quadObj L) L (1 / L) ρ α θ x₀ m| ^ α ≤ L * ρ / θ := by
  have hclip := (quadratic_clipped_cond_iff (ρ := ρ) (α := α) hL hθ0).2 habs
  intro m hm
  exact (quadratic_clipped_cond_iff (ρ := ρ) (α := α) hL hθ0).1
    (quadratic_clipped_active_persist hL hθ0.le hθ1 hα hclip hm)

end ClippedSamQuadratic

end Papers.arxiv_2608_06692

end
