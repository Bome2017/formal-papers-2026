/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Yu Ye, Xiao-Liu Wang, "Type-II
   Singularities of Immersed Locally Convex Curves Evolving under Generalized Anisotropic Gage
   Area-Preserving Flows with Slow Curvature Speeds", arXiv:2610.35064,
   https://arxiv.org/abs/2610.35064. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2610_35064.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Parabolic Calculus, Smooth Cutoffs, and Auxiliary PDE Identities

Calculus helpers, one-dimensional extremum derivative conditions, smooth lower clamping, and
linearized auxiliary PDE identities for `w = u^{-p} u_t` and `U_x^2 = (u^{-p} u_x)^2` used in the
interior parabolic Bernstein and regularity estimates for `u_t = a(x) u^p (u_{xx} + u - η(t))`.

## Main declarations

* `Papers.«arxiv-2610.35064».deriv_eq_zero_of_isMaxOn_Ioo`,
  `Papers.«arxiv-2610.35064».second_deriv_nonpos_of_isMaxOn_Ioo`,
  `Papers.«arxiv-2610.35064».deriv_nonneg_of_isMaxOn_Ioc`: first- and second-derivative conditions
  at interior and right-endpoint local maxima.
* `Papers.«arxiv-2610.35064».contDiffAt_space`, `Papers.«arxiv-2610.35064».contDiffAt_time`,
  `Papers.«arxiv-2610.35064».contDiffAt_deriv_space`,
  `Papers.«arxiv-2610.35064».contDiffAt_deriv_time`,
  `Papers.«arxiv-2610.35064».deriv_time_deriv_space_eq`: smoothness slicing and Schwarz mixed
  partial derivative interchange.
* `Papers.«arxiv-2610.35064».smoothClampBelow`,
  `Papers.«arxiv-2610.35064».contDiff_smoothClampBelow`,
  `Papers.«arxiv-2610.35064».smoothClampBelow_ge`,
  `Papers.«arxiv-2610.35064».smoothClampBelow_eq_of_ge`: smooth positive lower clamping on
  `[u_min, ∞)`.
* `Papers.«arxiv-2610.35064».interior_w_pde`, `Papers.«arxiv-2610.35064».interior_UxSq_pde`:
  parabolic evolution equation for `w = u^{-p} u_t` and differential inequality for
  `U_x^2 = (u^{-p} u_x)^2`.

## Source correspondence

* Source: `Type-II_Singularitiy_under_Anisotropic_Gage_flow.tex`
  (`arXiv:2610.35064`), Section 4.5 (`\eqref{eq:smooth-positive}`).

-/

public section

noncomputable section

namespace Papers.arxiv_2610_35064

open Filter Function Metric Set Topology
open scoped ContDiff NNReal Real

/-! ### Calculus, smooth clamping, and maximum principle helpers -/

/-- First derivative vanishes at an interior maximum on a closed interval. -/
lemma deriv_eq_zero_of_isMaxOn_Ioo {f : ℝ → ℝ} {a b x : ℝ}
    (hmax : IsMaxOn f (Icc a b) x) (hx : x ∈ Ioo a b) : deriv f x = 0 :=
  (hmax.isLocalMax (Icc_mem_nhds hx.1 hx.2)).deriv_eq_zero

/-- Second derivative is nonpositive at an interior maximum of a `C³` function on `[a, b]`. -/
lemma second_deriv_nonpos_of_isMaxOn_Ioo {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hmax : IsMaxOn f (Icc a b) x) (hx : x ∈ Ioo a b) :
    deriv (deriv f) x ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hf1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by decide)
  have hf' : ContDiffAt ℝ 2 (deriv f) x := by
    have hclm : ContDiffAt ℝ 2 (fun y : ℝ ↦ fderiv ℝ f y (1 : ℝ)) x :=
      (hf.fderiv_right (m := 2) (by decide)).clm_apply contDiffAt_const
    exact hclm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      simp [fderiv_eq_smul_deriv])
  have hf'1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (deriv f) y :=
    (hf'.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by decide)
  have hf'' : ContinuousAt (deriv (deriv f)) x := by
    have hclm : ContDiffAt ℝ 1 (fun y : ℝ ↦ fderiv ℝ (deriv f) y (1 : ℝ)) x :=
      (hf'.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
    exact (hclm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      simp [fderiv_eq_smul_deriv])).continuousAt
  have hev_all : ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ (deriv f) y ∧
        deriv (deriv f) x / 2 < deriv (deriv f) y :=
    hf1.and (hf'1.and (hf''.eventually (lt_mem_nhds (half_lt_self hpos))))
  obtain ⟨r, hr_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev_all
  let δ : ℝ := min (r / 2) ((b - x) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hx.2))
  have hsub_ball : Icc x (x + δ) ⊆ Metric.ball x r := fun y hy ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
    have : δ ≤ r / 2 := min_le_left _ _
    linarith [hy.2]
  have hsub_icc : Icc x (x + δ) ⊆ Icc a b := fun y hy ↦ by
    have : δ ≤ (b - x) / 2 := min_le_right _ _
    exact ⟨hx.1.le.trans hy.1, by linarith [hy.2, hx.2]⟩
  have hderiv_pos : ∀ y ∈ Ioo x (x + δ), 0 < deriv f y := fun y hy ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f)) hy.1
      (fun z hz ↦
        (hball (hsub_ball ⟨hz.1, hz.2.trans hy.2.le⟩)).2.1.continuousAt.continuousWithinAt)
      (fun z hz ↦ ((hball (hsub_ball ⟨hz.1.le, hz.2.le.trans hy.2.le⟩)).2.1).hasDerivAt)
    have hc_pos : 0 < deriv (deriv f) c :=
      lt_trans (half_pos hpos) (hball (hsub_ball ⟨hc.1.le, hc.2.le.trans hy.2.le⟩)).2.2
    rw [deriv_eq_zero_of_isMaxOn_Ioo hmax hx, sub_zero] at hslope
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hy.1)).mp (hslope ▸ hc_pos)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) (by linarith : x < x + δ)
    (fun z hz ↦ (hball (hsub_ball hz)).1.continuousAt.continuousWithinAt)
    (fun z hz ↦ ((hball (hsub_ball (Ioo_subset_Icc_self hz))).1).hasDerivAt)
  have hdiv : 0 < (f (x + δ) - f x) / δ := by
    have h0 : 0 < (f (x + δ) - f x) / (x + δ - x) := hslope ▸ hderiv_pos c hc
    simpa only [add_sub_cancel_left] using h0
  have hlt : f x < f (x + δ) := by
    linarith [(div_pos_iff_of_pos_right hδ_pos).mp hdiv]
  have hle : f (x + δ) ≤ f x := hmax (hsub_icc ⟨by linarith, le_rfl⟩)
  linarith

/-- Second derivative is nonpositive at a global maximum of a `C³` function on `ℝ`. -/
lemma second_deriv_nonpos_of_isMaxOn_univ {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hmax : IsMaxOn f univ x) :
    deriv (deriv f) x ≤ 0 :=
  second_deriv_nonpos_of_isMaxOn_Ioo hf (fun y _ ↦ hmax (mem_univ y))
    ⟨sub_one_lt x, lt_add_one x⟩

/-- Derivative is nonnegative at a maximum on `[a, b]` attained at `s₀ ∈ (a, b]`. -/
lemma deriv_nonneg_of_isMaxOn_Ioc {f : ℝ → ℝ} {a b s₀ f' : ℝ}
    (has₀ : a < s₀) (hs₀b : s₀ ≤ b) (hmax : IsMaxOn f (Icc a b) s₀)
    (hderiv : HasDerivAt f f' s₀) : 0 ≤ f' := by
  by_contra hneg
  push Not at hneg
  have hlim := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  obtain ⟨δ, hδ, hball⟩ := hlim (|f'| / 2) (half_pos (abs_pos.mpr hneg.ne))
  let h : ℝ := min (δ / 2) ((s₀ - a) / 2)
  have hh_pos : 0 < h := lt_min (half_pos hδ) (half_pos (sub_pos.mpr has₀))
  have hs_mem : s₀ - h ∈ Icc a b :=
    ⟨by have : h ≤ (s₀ - a) / 2 := min_le_right _ _; linarith, by linarith⟩
  have hne : -h ≠ 0 := neg_ne_zero.mpr hh_pos.ne'
  have hdist : dist (-h) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hh_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hsl := hball hne hdist
  rw [Real.dist_eq, smul_eq_mul, inv_mul_eq_div, ← sub_eq_add_neg, abs_lt] at hsl
  have habs_neg : |f'| = -f' := abs_of_neg hneg
  have hdiv_lt : (f (s₀ - h) - f s₀) / (-h) < f' / 2 := by linarith [hsl.2]
  have hlt : f s₀ < f (s₀ - h) := by
    have h1 := mul_lt_mul_of_neg_right hdiv_lt (neg_lt_zero.mpr hh_pos)
    have hcancel : (f (s₀ - h) - f s₀) / (-h) * (-h) = f (s₀ - h) - f s₀ :=
      div_mul_cancel₀ _ hne
    have hpos_prod : 0 < (-f' / 2) * h := mul_pos (half_pos (neg_pos.mpr hneg)) hh_pos
    rw [hcancel] at h1
    linarith
  have hle : f (s₀ - h) ≤ f s₀ := hmax hs_mem
  linarith

/-- Two differentiable functions agreeing on `(a, b]` have equal derivatives at `s₀ ∈ (a, b]`. -/
lemma deriv_eq_of_eqOn_Ioc {f g : ℝ → ℝ} {a b s₀ : ℝ}
    (_hab : a < b) (hs₀ : s₀ ∈ Ioc a b)
    (hf : DifferentiableAt ℝ f s₀) (hg : DifferentiableAt ℝ g s₀)
    (heq : EqOn f g (Ioc a b)) : deriv f s₀ = deriv g s₀ := by
  have hud : UniqueDiffWithinAt ℝ (Ioc a b) s₀ := uniqueDiffOn_Ioc a b s₀ hs₀
  rw [← hf.hasDerivAt.hasDerivWithinAt.derivWithin hud,
    ← hg.hasDerivAt.hasDerivWithinAt.derivWithin hud]
  exact derivWithin_congr heq (heq hs₀)

/-- Spatial slice `y ↦ u y t` inherits `ContDiffAt ℝ k` from `uncurry u` at `(x, t)`. -/
lemma contDiffAt_space {u : ℝ → ℝ → ℝ} {x t : ℝ} {k : WithTop ℕ∞}
    (hu : ContDiffAt ℝ k (uncurry u) (x, t)) : ContDiffAt ℝ k (fun y ↦ u y t) x :=
  hu.comp x (contDiffAt_id.prodMk contDiffAt_const)

/-- Time slice `s ↦ u x s` inherits `ContDiffAt ℝ k` from `uncurry u` at `(x, t)`. -/
lemma contDiffAt_time {u : ℝ → ℝ → ℝ} {x t : ℝ} {k : WithTop ℕ∞}
    (hu : ContDiffAt ℝ k (uncurry u) (x, t)) : ContDiffAt ℝ k (u x) t :=
  hu.comp t (contDiffAt_const.prodMk contDiffAt_id)

/-- One-dimensional derivative `deriv f` is `C^k` at `x` when `f` is `C^{k+1}` at `x`. -/
lemma contDiffAt_deriv_1d {f : ℝ → ℝ} {x : ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) f x) : ContDiffAt ℝ k (deriv f) x := by
  have hsm : ContDiffAt ℝ k ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ f) x :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp x
      (hf.fderiv_right (m := k) (by norm_cast))
  exact hsm.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp [fderiv_eq_smul_deriv])

/-- Spatial partial derivative `(y, s) ↦ ∂_y u(y, s)` is `C^k` at `(x, t)` when `u` is `C^{k+1}`. -/
lemma contDiffAt_deriv_space {u : ℝ → ℝ → ℝ} {x t : ℝ} {k : ℕ}
    (hu : ContDiffAt ℝ (k + 1 : ℕ) (uncurry u) (x, t)) :
    ContDiffAt ℝ k (uncurry fun y s ↦ deriv (fun z ↦ u z s) y) (x, t) := by
  have hev : (uncurry fun y s ↦ deriv (fun z ↦ u z s) y) =ᶠ[𝓝 (x, t)]
      fun w : ℝ × ℝ ↦ fderiv ℝ (uncurry u) w ((1 : ℝ), (0 : ℝ)) := by
    filter_upwards [hu.eventually (by simp)] with w hw
    have hd := (hw.differentiableAt (by norm_cast)).hasFDerivAt
    have hcomp := ((hd.comp w.1 ((hasFDerivAt_id (𝕜 := ℝ) w.1).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) w.2 w.1))).hasDerivAt).deriv
    simpa [uncurry, Function.comp_def] using hcomp
  have hsm : ContDiffAt ℝ k
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) ∘ fderiv ℝ (uncurry u)) (x, t) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp
      (x, t) (hu.fderiv_right (m := k) (by norm_cast))
  exact hsm.congr_of_eventuallyEq hev

/-- Time partial derivative `(y, s) ↦ ∂_s u(y, s)` is `C^k` at `(x, t)` when `u` is `C^{k+1}`. -/
lemma contDiffAt_deriv_time {u : ℝ → ℝ → ℝ} {x t : ℝ} {k : ℕ}
    (hu : ContDiffAt ℝ (k + 1 : ℕ) (uncurry u) (x, t)) :
    ContDiffAt ℝ k (uncurry fun y s ↦ deriv (u y) s) (x, t) := by
  have hev : (uncurry fun y s ↦ deriv (u y) s) =ᶠ[𝓝 (x, t)]
      fun w : ℝ × ℝ ↦ fderiv ℝ (uncurry u) w ((0 : ℝ), (1 : ℝ)) := by
    filter_upwards [hu.eventually (by simp)] with w hw
    have hd := (hw.differentiableAt (by norm_cast)).hasFDerivAt
    have hcomp := ((hd.comp w.2 ((hasFDerivAt_const (𝕜 := ℝ) w.1 w.2).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) w.2))).hasDerivAt).deriv
    simpa [uncurry, Function.comp_def] using hcomp
  have hsm : ContDiffAt ℝ k
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) ∘ fderiv ℝ (uncurry u)) (x, t) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp
      (x, t) (hu.fderiv_right (m := k) (by norm_cast))
  exact hsm.congr_of_eventuallyEq hev

/-- Iterated spatial derivative `(y, s) ↦ ∂_y^k u(y, s)` is `C^∞` at `(x, t)` when `u` is `C^∞`. -/
lemma contDiffAt_iteratedDeriv_space {u : ℝ → ℝ → ℝ} {x t : ℝ} (k : ℕ)
    (hu : ContDiffAt ℝ ∞ (uncurry u) (x, t)) :
    ContDiffAt ℝ ∞ (uncurry fun y s ↦ iteratedDeriv k (fun z ↦ u z s) y) (x, t) := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    have hcongr : (uncurry fun y s ↦ iteratedDeriv (k + 1) (fun z ↦ u z s) y) =
        uncurry fun y s ↦ deriv (fun z ↦ iteratedDeriv k (fun w ↦ u w s) z) y := by
      ext ⟨y, s⟩; simp [iteratedDeriv_succ]
    rw [hcongr, contDiffAt_infty]
    intro n
    exact contDiffAt_deriv_space ((contDiffAt_infty.mp ih (n + 1)))

/-- Schwarz mixed partial symmetry `∂_t ∂_x u(x, t) = ∂_x ∂_t u(x, t)` for `C²` functions. -/
lemma deriv_time_deriv_space_eq {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 2 (uncurry u) (x, t)) :
    deriv (fun s ↦ deriv (fun y ↦ u y s) x) t = deriv (fun y ↦ deriv (u y) t) x := by
  have hsymm := hu.isSymmSndFDerivAt (by simp) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
  have hL_diff : DifferentiableAt ℝ (fderiv ℝ (uncurry u)) (x, t) :=
    (hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hev : ∀ᶠ w : ℝ × ℝ in 𝓝 (x, t), DifferentiableAt ℝ (uncurry u) w :=
    (hu.eventually (by decide)).mono fun w hw ↦ hw.differentiableAt (by decide)
  have h1 : HasDerivAt (fun s ↦ deriv (fun y ↦ u y s) x)
      (fderiv ℝ (fderiv ℝ (uncurry u)) (x, t) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))) t := by
    have hd1 : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry u) p ((1 : ℝ), (0 : ℝ)))
        ((fderiv ℝ (fderiv ℝ (uncurry u)) (x, t)).flip ((1 : ℝ), (0 : ℝ))) (x, t) :=
      (hL_diff.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (x, t))).congr_fderiv
        (by simp)
    have hd1_t : HasDerivAt (fun s ↦ fderiv ℝ (uncurry u) (x, s) ((1 : ℝ), (0 : ℝ)))
        (fderiv ℝ (fderiv ℝ (uncurry u)) (x, t) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))) t := by
      simpa [Function.comp_def] using ((hd1.comp t ((hasFDerivAt_const (𝕜 := ℝ) x t).prodMk
        (hasFDerivAt_id (𝕜 := ℝ) t))).hasDerivAt)
    refine hd1_t.congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hev] with s hs
    simpa [Function.comp_def, uncurry] using ((hs.hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) s x))).hasDerivAt).deriv
  have h2 : HasDerivAt (fun y ↦ deriv (u y) t)
      (fderiv ℝ (fderiv ℝ (uncurry u)) (x, t) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) x := by
    have hd1 : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry u) p ((0 : ℝ), (1 : ℝ)))
        ((fderiv ℝ (fderiv ℝ (uncurry u)) (x, t)).flip ((0 : ℝ), (1 : ℝ))) (x, t) :=
      (hL_diff.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) (x, t))).congr_fderiv
        (by simp)
    have hd1_y : HasDerivAt (fun y ↦ fderiv ℝ (uncurry u) (y, t) ((0 : ℝ), (1 : ℝ)))
        (fderiv ℝ (fderiv ℝ (uncurry u)) (x, t) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) x := by
      simpa [Function.comp_def] using ((hd1.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) t x))).hasDerivAt)
    refine hd1_y.congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hev] with y hy
    simpa [Function.comp_def, uncurry] using ((hy.hasFDerivAt.comp t
      ((hasFDerivAt_const (𝕜 := ℝ) y t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t))).hasDerivAt).deriv
  rw [h1.deriv, h2.deriv, hsymm]

/-- Commutation `∂_t ∂_x^k u(x, t) = ∂_x^k ∂_t u(x, t)` for smooth functions. -/
lemma deriv_time_iteratedDeriv_space_eq {u : ℝ → ℝ → ℝ} {x t : ℝ} (k : ℕ)
    (hu : ∀ y, ContDiffAt ℝ ∞ (uncurry u) (y, t)) :
    deriv (fun s ↦ iteratedDeriv k (fun y ↦ u y s) x) t =
      iteratedDeriv k (fun y ↦ deriv (u y) t) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    have heq : (iteratedDeriv k fun y ↦ deriv (u y) t) =
        fun y ↦ deriv (fun s ↦ iteratedDeriv k (fun z ↦ u z s) y) t :=
      funext fun y ↦ (@ih y).symm
    rw [heq]
    exact deriv_time_deriv_space_eq ((contDiffAt_iteratedDeriv_space k (hu x)).of_le (by simp))

/-- Smooth transition function equal to `z` for `z ≥ u_min` and bounded below by `u_min / 2`. -/
def smoothClampBelow (u_min z : ℝ) : ℝ :=
  let χ := Real.smoothTransition ((z - u_min / 2) / (u_min / 2))
  (1 - χ) * (u_min / 2) + χ * z

/-- Definitional unfolding of `smoothClampBelow`. -/
theorem smoothClampBelow_def (u_min : ℝ) :
    smoothClampBelow u_min = fun z : ℝ ↦
      let χ := Real.smoothTransition ((z - u_min / 2) / (u_min / 2))
      (1 - χ) * (u_min / 2) + χ * z := by
  ext z; rw [smoothClampBelow]

/-- Pointwise evaluation of `smoothClampBelow`. -/
@[simp]
theorem smoothClampBelow_apply (u_min z : ℝ) :
    smoothClampBelow u_min z =
      let χ := Real.smoothTransition ((z - u_min / 2) / (u_min / 2))
      (1 - χ) * (u_min / 2) + χ * z := by
  rw [smoothClampBelow]

/-- `smoothClampBelow u_min` is `C^∞` on `ℝ`. -/
lemma contDiff_smoothClampBelow (u_min : ℝ) : ContDiff ℝ ∞ (smoothClampBelow u_min) := by
  rw [smoothClampBelow_def]
  have hlin : ContDiff ℝ ∞ (fun z : ℝ ↦ (z - u_min / 2) / (u_min / 2)) :=
    (contDiff_id.sub contDiff_const).div_const _
  have hχ : ContDiff ℝ ∞ (fun z : ℝ ↦ Real.smoothTransition ((z - u_min / 2) / (u_min / 2))) :=
    Real.smoothTransition.contDiff.comp hlin
  exact ((contDiff_const.sub hχ).mul contDiff_const).add (hχ.mul contDiff_id)

/-- For `u_min > 0`, `smoothClampBelow u_min z ≥ u_min / 2` for all `z : ℝ`. -/
lemma smoothClampBelow_ge {u_min : ℝ} (hu : 0 < u_min) (z : ℝ) :
    u_min / 2 ≤ smoothClampBelow u_min z := by
  rw [smoothClampBelow_apply]
  dsimp only
  set χ := Real.smoothTransition ((z - u_min / 2) / (u_min / 2))
  have hχ0 : 0 ≤ χ := Real.smoothTransition.nonneg _
  have hχ1 : χ ≤ 1 := Real.smoothTransition.le_one _
  by_cases hz : z ≤ u_min / 2
  · have hχ_zero : χ = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    rw [hχ_zero]; ring_nf; linarith
  · push Not at hz
    nlinarith

/-- For `u_min > 0` and `z ≥ u_min`, `smoothClampBelow u_min z = z`. -/
lemma smoothClampBelow_eq_of_ge {u_min : ℝ} (hu : 0 < u_min) {z : ℝ} (hz : u_min ≤ z) :
    smoothClampBelow u_min z = z := by
  rw [smoothClampBelow_apply]
  dsimp only
  have hge1 : 1 ≤ (z - u_min / 2) / (u_min / 2) :=
    (le_div_iff₀ (half_pos hu)).mpr (by linarith)
  have hχ1 : Real.smoothTransition ((z - u_min / 2) / (u_min / 2)) = 1 :=
    Real.smoothTransition.one_of_one_le hge1
  rw [hχ1]; ring

/-- Every iterated derivative of a `P`-periodic function is `P`-periodic. -/
lemma periodic_iteratedDeriv {f : ℝ → ℝ} {P : ℝ} (hper : Periodic f P) (k : ℕ) :
    Periodic (iteratedDeriv k f) P := by
  intro θ
  have h := congr_fun (iteratedDeriv_comp_add_const k f P) θ
  have heq : (fun z ↦ f (z + P)) = f := funext hper
  rw [heq] at h
  exact h.symm

/-! ### 1. 1D Interior Time-Derivative Bernstein Estimate -/

/-- Monotonicity bound `u^{-q} ≤ u_min^{-q}` for `0 < u_min ≤ u` and `0 ≤ q`. -/
lemma rpow_neg_le_of_bounds {u u_min q : ℝ}
    (hu_min : 0 < u_min) (hu_lo : u_min ≤ u) (hq : 0 ≤ q) :
    u ^ (-q) ≤ u_min ^ (-q) := by
  rw [Real.rpow_neg (hu_min.le.trans hu_lo), Real.rpow_neg hu_min.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hu_min q) (Real.rpow_le_rpow hu_min.le hu_lo hq)

/-- Finite-order smoothness of `y ↦ f y ^ p` near a point where `f x ≠ 0`. -/
lemma contDiffAt_nat_rpow_of_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (n : ℕ) (hf : ContDiffAt ℝ ∞ f x) (hne : f x ≠ 0) (p : ℝ) :
    ContDiffAt ℝ n (fun y ↦ f y ^ p) x := by
  induction n generalizing p with
  | zero =>
    obtain ⟨u, hu_nhds, hu_cont⟩ := contDiffAt_zero.mp (hf.of_le (by simp : (0 : WithTop ℕ∞) ≤ ∞))
    obtain ⟨v, hv_ne, hv_open, hxv⟩ :=
      _root_.eventually_nhds_iff.mp (hf.continuousAt.eventually_ne hne)
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨u ∩ v, inter_mem hu_nhds (hv_open.mem_nhds hxv),
      fun y hy ↦ ((hu_cont y hy.1).mono inter_subset_left).rpow_const (Or.inl (hv_ne y hy.2))⟩
  | succ n ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    have h4 : ContDiffAt ℝ (n + 1 : ℕ) f x := hf.of_le (by simp)
    have hev_ne : ∀ᶠ y in 𝓝 x, f y ≠ 0 := hf.continuousAt.eventually_ne hne
    have hev_cd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (n + 1 : ℕ) f y := h4.eventually (by simp)
    obtain ⟨u, hu_all, hu_open, hxu⟩ := _root_.eventually_nhds_iff.mp (hev_ne.and hev_cd)
    refine ⟨(fun y ↦ (p * f y ^ (p - 1)) • fderiv ℝ f y),
      ⟨u, hu_open.mem_nhds hxu, fun y hy ↦ ?_⟩, ?_⟩
    · have hd1 : HasDerivAt (fun z : ℝ ↦ z ^ p) (p * f y ^ (p - 1)) (f y) :=
        Real.hasDerivAt_rpow_const (Or.inl (hu_all y hy).1)
      have hd2 : HasFDerivAt f (fderiv ℝ f y) y :=
        ((hu_all y hy).2.differentiableAt (by norm_cast)).hasFDerivAt
      refine (hd1.hasFDerivAt.comp y hd2).congr_fderiv ?_
      ext; simp [smul_eq_mul, mul_comm]
    · exact ((contDiffAt_const (c := p)).mul (ih (p - 1))).smul (hf.fderiv_right (m := n) (by simp))

/-- Smoothness (`C^∞`) of `y ↦ f y ^ p` near a point where `f x ≠ 0`. -/
lemma contDiffAt_rpow_of_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {p : ℝ} (hf : ContDiffAt ℝ ∞ f x) (hne : f x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y ↦ f y ^ p) x :=
  contDiffAt_infty.mpr fun n ↦ contDiffAt_nat_rpow_of_ne n hf hne p

/-- Evolution PDE satisfied by `w(x, t) = u(x, t)^{-p} ∂_t u(x, t)` for solutions of
`u_t = a(x) u^p (u_{xx} + u - η(t))`. -/
theorem interior_w_pde {u : ℝ → ℝ → ℝ} {a η : ℝ → ℝ} {t₁ t₂ p x t : ℝ}
    (ht₁₂ : t₁ < t₂) (ht_ioc : t ∈ Ioc t₁ t₂)
    (hu_pos_ioc : ∀ s ∈ Ioc t₁ t₂, 0 < u x s)
    (hu_sm : ContDiffAt ℝ ∞ (uncurry u) (x, t))
    (hη_sm : ContDiffAt ℝ ∞ η t)
    (hpde_ioc : ∀ s ∈ Ioc t₁ t₂, deriv (u x) s =
      a x * (u x s) ^ p * (deriv (deriv (fun y ↦ u y s)) x + u x s - η s)) :
    let w : ℝ → ℝ → ℝ := fun y s ↦ (u y s) ^ (-p) * deriv (u y) s
    deriv (w x) t - a x * (u x t) ^ p * deriv (deriv (fun y ↦ w y t)) x =
      2 * p * a x * (u x t) ^ (p - 1) * deriv (fun y ↦ u y t) x * deriv (fun y ↦ w y t) x +
      p * (u x t) ^ (p - 1) * (w x t) ^ 2 +
      (a x * (u x t) ^ p - p * a x * (u x t) ^ p +
        p * a x * (u x t) ^ (p - 1) * η t +
        p * (p - 1) * a x * (u x t) ^ (p - 2) * (deriv (fun y ↦ u y t) x) ^ 2) * w x t -
      a x * deriv η t := by
  intro w
  have hu_pos : 0 < u x t := hu_pos_ioc t ht_ioc
  have hux_sm : ContDiffAt ℝ ∞ (fun y ↦ u y t) x := contDiffAt_space hu_sm
  have hux_ev_pos : ∀ᶠ y in 𝓝 x, 0 < u y t := hux_sm.continuousAt.eventually (lt_mem_nhds hu_pos)
  have hw_t_eq_ut : ∀ᶠ y in 𝓝 x, deriv (u y) t = (u y t) ^ p * w y t := by
    filter_upwards [hux_ev_pos] with y hy_pos
    dsimp only [w]
    rw [Real.rpow_neg hy_pos.le]
    have hne : (u y t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hy_pos p).ne'
    field_simp [hne]
  have hux1_sm : ContDiffAt ℝ ∞ (deriv (fun y ↦ u y t)) x :=
    contDiffAt_infty.mpr fun n ↦ contDiffAt_deriv_1d (hux_sm.of_le (by simp))
  have hw_x_sm : ContDiffAt ℝ ∞ (fun y ↦ w y t) x := by
    have hut_x : ContDiffAt ℝ ∞ (fun y ↦ deriv (u y) t) x :=
      contDiffAt_infty.mpr fun n ↦
        contDiffAt_space (contDiffAt_deriv_time (k := n) (hu_sm.of_le (by simp)))
    exact (contDiffAt_rpow_of_ne hux_sm hu_pos.ne').mul hut_x
  have hw_x1_sm : ContDiffAt ℝ 2 (deriv (fun y ↦ w y t)) x :=
    contDiffAt_deriv_1d (hw_x_sm.of_le (by simp))
  have hut_x2 : deriv (deriv (fun y ↦ deriv (u y) t)) x =
      (u x t) ^ p * deriv (deriv (fun y ↦ w y t)) x +
        2 * p * (u x t) ^ (p - 1) * deriv (fun y ↦ u y t) x * deriv (fun y ↦ w y t) x +
        p * (u x t) ^ (p - 1) * deriv (deriv (fun y ↦ u y t)) x * w x t +
        p * (p - 1) * (u x t) ^ (p - 2) * (deriv (fun y ↦ u y t) x) ^ 2 * w x t := by
    have hev_d1 : deriv (fun y ↦ deriv (u y) t) =ᶠ[𝓝 x]
        fun y ↦ p * (u y t) ^ (p - 1) * deriv (fun z ↦ u z t) y * w y t +
          (u y t) ^ p * deriv (fun z ↦ w z t) y := by
      have hux4 : ContDiffAt ℝ 4 (fun y ↦ u y t) x := hux_sm.of_le (by simp)
      have hw4 : ContDiffAt ℝ 4 (fun y ↦ w y t) x := hw_x_sm.of_le (by simp)
      filter_upwards [hux_ev_pos, hux4.eventually (by decide), hw4.eventually (by decide)] with
        y hy hyu hyw
      have hev_y : ∀ᶠ z in 𝓝 y, deriv (u z) t = (u z t) ^ p * w z t := by
        filter_upwards [hyu.continuousAt.eventually (lt_mem_nhds hy)] with z hz
        dsimp only [w]
        rw [Real.rpow_neg hz.le]
        have hne : (u z t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hz p).ne'
        field_simp [hne]
      rw [Filter.EventuallyEq.deriv_eq hev_y]
      have hd1 : HasDerivAt (fun z ↦ (u z t) ^ p)
          (p * (u y t) ^ (p - 1) * deriv (fun z ↦ u z t) y) y := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          ((hyu.differentiableAt (by decide)).hasDerivAt).rpow_const (p := p) (Or.inl hy.ne')
      have hd2 : HasDerivAt (fun z ↦ w z t) (deriv (fun z ↦ w z t) y) y :=
        (hyw.differentiableAt (by decide)).hasDerivAt
      convert (hd1.mul hd2).deriv using 1
    rw [Filter.EventuallyEq.deriv_eq hev_d1]
    have hup1 : HasDerivAt (fun y ↦ p * (u y t) ^ (p - 1))
        (p * ((p - 1) * (u x t) ^ (p - 1 - 1) * deriv (fun y ↦ u y t) x)) x := by
      have hd := ((hux_sm.differentiableAt (by simp)).hasDerivAt).rpow_const (p := p - 1)
        (Or.inl hu_pos.ne')
      simpa [mul_comm, mul_left_comm, mul_assoc] using hd.const_mul p
    have hux_d : HasDerivAt (deriv (fun y ↦ u y t)) (deriv (deriv (fun y ↦ u y t)) x) x :=
      (hux1_sm.differentiableAt (by simp)).hasDerivAt
    have hwx_d : HasDerivAt (fun y ↦ w y t) (deriv (fun y ↦ w y t) x) x :=
      (hw_x_sm.differentiableAt (by simp)).hasDerivAt
    have hup : HasDerivAt (fun y ↦ (u y t) ^ p)
        (p * (u x t) ^ (p - 1) * deriv (fun y ↦ u y t) x) x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((hux_sm.differentiableAt (by simp)).hasDerivAt).rpow_const (p := p) (Or.inl hu_pos.ne')
    have hwx2_d : HasDerivAt (deriv (fun y ↦ w y t)) (deriv (deriv (fun y ↦ w y t)) x) x :=
      (hw_x1_sm.differentiableAt (by decide)).hasDerivAt
    convert (((hup1.mul hux_d).mul hwx_d).add (hup.mul hwx2_d)).deriv using 1
    simp only [Pi.mul_apply]
    rw [show p - 1 - 1 = p - 2 by ring]; ring
  let rhs : ℝ → ℝ := fun s ↦ a x * (deriv (deriv (fun y ↦ u y s)) x + u x s - η s)
  have hux2_t_sm : ContDiffAt ℝ ∞ (uncurry fun y s ↦ deriv (deriv (fun z ↦ u z s)) y) (x, t) :=
    contDiffAt_infty.mpr fun n ↦
      contDiffAt_deriv_space (k := n) (contDiffAt_deriv_space (k := n + 1) (hu_sm.of_le (by simp)))
  have hw_t_diff : DifferentiableAt ℝ (w x) t := by
    have hw_t_sm : ContDiffAt ℝ ∞ (w x) t :=
      (contDiffAt_rpow_of_ne (contDiffAt_time hu_sm) hu_pos.ne').mul
        (contDiffAt_infty.mpr fun n ↦
          contDiffAt_time (contDiffAt_deriv_time (k := n) (hu_sm.of_le (by simp))))
    exact hw_t_sm.differentiableAt (by simp)
  have hrhs_diff : DifferentiableAt ℝ rhs t := by
    have hrhs_sm : ContDiffAt ℝ ∞ rhs t :=
      contDiffAt_const.mul (((contDiffAt_time hux2_t_sm).add (contDiffAt_time hu_sm)).sub hη_sm)
    exact hrhs_sm.differentiableAt (by simp)
  have hw_eq_rhs_on : EqOn (w x) rhs (Ioc t₁ t₂) := fun s hs ↦ by
    dsimp only [w, rhs]
    have hpos_s := hu_pos_ioc s hs
    rw [hpde_ioc s hs, Real.rpow_neg hpos_s.le]
    have hne : (u x s) ^ p ≠ 0 := (Real.rpow_pos_of_pos hpos_s p).ne'
    field_simp [hne]
  have hwt_eval : deriv (w x) t =
      a x * (deriv (deriv (fun y ↦ deriv (u y) t)) x + deriv (u x) t - deriv η t) := by
    rw [deriv_eq_of_eqOn_Ioc ht₁₂ ht_ioc hw_t_diff hrhs_diff hw_eq_rhs_on]
    have hmix1 : deriv (fun s ↦ deriv (deriv (fun y ↦ u y s)) x) t =
        deriv (fun y ↦ deriv (fun s ↦ deriv (fun z ↦ u z s) y) t) x :=
      deriv_time_deriv_space_eq
        (contDiffAt_deriv_space (k := 2)
          (hu_sm.of_le (by decide : ((2 + 1 : ℕ) : WithTop ℕ∞) ≤ ∞)))
    have hev_u2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (uncurry u) (y, t) :=
      (continuousAt_id.prodMk continuousAt_const).eventually
        ((hu_sm.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by decide))
    have hmix2 : (fun y ↦ deriv (fun s ↦ deriv (fun z ↦ u z s) y) t) =ᶠ[𝓝 x]
        fun y ↦ deriv (fun z ↦ deriv (u z) t) y :=
      hev_u2.mono fun y hy ↦ deriv_time_deriv_space_eq hy
    have hd_ux2 : HasDerivAt (fun s ↦ deriv (deriv (fun y ↦ u y s)) x)
        (deriv (deriv (fun y ↦ deriv (u y) t)) x) t := by
      have hd := ((contDiffAt_time hux2_t_sm).differentiableAt (by simp)).hasDerivAt
      rwa [hmix1, hmix2.deriv_eq] at hd
    have hd_u : HasDerivAt (u x) (deriv (u x) t) t :=
      ((contDiffAt_time hu_sm).differentiableAt (by simp)).hasDerivAt
    have hd_η : HasDerivAt η (deriv η t) t :=
      (hη_sm.differentiableAt (by simp)).hasDerivAt
    convert (((hd_ux2.add hd_u).sub hd_η).const_mul (a x)).deriv using 1
  have hw_eq0 : w x t = a x * (deriv (deriv (fun y ↦ u y t)) x + u x t - η t) :=
    hw_eq_rhs_on ht_ioc
  have hut_eq0 : deriv (u x) t = (u x t) ^ p * w x t := hw_t_eq_ut.self_of_nhds
  rw [hwt_eval, hut_x2, hut_eq0]
  have ha_uxx : a x * deriv (deriv (fun y ↦ u y t)) x = w x t - a x * u x t + a x * η t := by
    linarith
  calc a x * ((u x t) ^ p * deriv (deriv (fun y ↦ w y t)) x +
        2 * p * (u x t) ^ (p - 1) * deriv (fun y ↦ u y t) x * deriv (fun y ↦ w y t) x +
        p * (u x t) ^ (p - 1) * deriv (deriv (fun y ↦ u y t)) x * w x t +
        p * (p - 1) * (u x t) ^ (p - 2) * (deriv (fun y ↦ u y t) x) ^ 2 * w x t +
        (u x t) ^ p * w x t - deriv η t) -
      a x * (u x t) ^ p * deriv (deriv (fun y ↦ w y t)) x
    _ = 2 * p * a x * (u x t) ^ (p - 1) * deriv (fun y ↦ u y t) x * deriv (fun y ↦ w y t) x +
        p * (u x t) ^ (p - 1) * (a x * deriv (deriv (fun y ↦ u y t)) x) * w x t +
        (a x * (u x t) ^ p +
          p * (p - 1) * a x * (u x t) ^ (p - 2) * (deriv (fun y ↦ u y t) x) ^ 2) * w x t -
        a x * deriv η t := by ring
    _ = 2 * p * a x * (u x t) ^ (p - 1) * deriv (fun y ↦ u y t) x * deriv (fun y ↦ w y t) x +
        p * (u x t) ^ (p - 1) * (w x t - a x * u x t + a x * η t) * w x t +
        (a x * (u x t) ^ p +
          p * (p - 1) * a x * (u x t) ^ (p - 2) * (deriv (fun y ↦ u y t) x) ^ 2) * w x t -
        a x * deriv η t := by rw [ha_uxx]
    _ = _ := by
        have hup_split : (u x t) ^ (p - 1) * u x t = (u x t) ^ p := by
          have : p = (p - 1) + 1 := by ring
          conv_rhs => rw [this, Real.rpow_add hu_pos, Real.rpow_one]
        calc 2 * p * a x * (u x t) ^ (p - 1) * deriv (fun y ↦ u y t) x * deriv (fun y ↦ w y t) x +
            p * (u x t) ^ (p - 1) * (w x t - a x * u x t + a x * η t) * w x t +
            (a x * (u x t) ^ p +
              p * (p - 1) * a x * (u x t) ^ (p - 2) * (deriv (fun y ↦ u y t) x) ^ 2) * w x t -
            a x * deriv η t
          _ = 2 * p * a x * (u x t) ^ (p - 1) * deriv (fun y ↦ u y t) x * deriv (fun y ↦ w y t) x +
              p * (u x t) ^ (p - 1) * (w x t) ^ 2 +
              (a x * (u x t) ^ p - p * a x * ((u x t) ^ (p - 1) * u x t) +
                p * a x * (u x t) ^ (p - 1) * η t +
                p * (p - 1) * a x * (u x t) ^ (p - 2) * (deriv (fun y ↦ u y t) x) ^ 2) * w x t -
              a x * deriv η t := by ring
          _ = _ := by rw [hup_split]

/-- Parabolic differential inequality for `U_x^2` where `U = u^{1-p} / (1 - p)`, yielding the
good coercive `-a(x) u^p U_{xx}^2` dissipation term used in the Bernstein barrier. -/
theorem interior_UxSq_pde {u : ℝ → ℝ → ℝ} {a η : ℝ → ℝ}
    {p u_min M₀ M₁ a_min a_max M_a M_η x t : ℝ}
    (hp : 2 ≤ p) (hu_min : 0 < u_min) (ha_min : 0 < a_min)
    (hM₁ : 0 ≤ M₁) (ha_max : a_min ≤ a_max) (hMa : 0 ≤ M_a) (hMη : 0 ≤ M_η)
    (hu_sm : ContDiffAt ℝ ∞ (uncurry u) (x, t))
    (ha_sm : ContDiffAt ℝ ∞ a x)
    (hu_bd : u_min ≤ u x t ∧ u x t ≤ M₀ ∧ |deriv (fun y ↦ u y t) x| ≤ M₁)
    (ha_bd : a_min ≤ a x ∧ a x ≤ a_max ∧ |deriv a x| ≤ M_a)
    (hη_bd : |η t| ≤ M_η)
    (hpde_x : ∀ᶠ y in 𝓝 x, deriv (u y) t =
      a y * (u y t) ^ p * (deriv (deriv (fun z ↦ u z t)) y + u y t - η t)) :
    let U : ℝ → ℝ → ℝ := fun y s ↦ (u y s) ^ (1 - p) / (1 - p)
    let A_min : ℝ := a_min * u_min ^ p
    let M_Ux : ℝ := u_min ^ (-p) * M₁
    let M_Ax : ℝ := M_a * M₀ ^ p + p * a_max * M₀ ^ (p - 1) * M₁
    let M_Gx1 : ℝ := 2 * p * a_max * M₀ ^ (p - 1) * M₁
    let M_Gx0 : ℝ := M_a * p * u_min ^ (-1 : ℝ) * M₁ ^ 2 +
      p * a_max * u_min ^ (-2 : ℝ) * M₁ ^ 3 +
      2 * p ^ 2 * a_max * u_min ^ (-2 : ℝ) * M₁ ^ 3 +
      M_a * (M₀ + M_η) + a_max * M₁
    deriv (fun s ↦ (deriv (fun y ↦ U y s) x) ^ 2) t -
      a x * (u x t) ^ p * deriv (deriv (fun y ↦ (deriv (fun z ↦ U z t) y) ^ 2)) x ≤
      -a x * (u x t) ^ p * (deriv (deriv (fun y ↦ U y t)) x) ^ 2 +
        (((M_Ax + M_Gx1) * M_Ux) ^ 2 / A_min + 2 * M_Gx0 * M_Ux) := by
  intro U A_min M_Ux M_Ax M_Gx1 M_Gx0
  have hp_pos : 0 < p := by linarith
  have hp1_nn : 0 ≤ p - 1 := by linarith
  have h1mp_ne : 1 - p ≠ 0 := by linarith
  have hu_pos : 0 < u x t := hu_min.trans_le hu_bd.1
  have hu_nn : 0 ≤ u x t := hu_pos.le
  have ha_pos : 0 < a x := ha_min.trans_le ha_bd.1
  have hA_pos : 0 < a x * (u x t) ^ p := mul_pos ha_pos (Real.rpow_pos_of_pos hu_pos p)
  have hAmin_pos : 0 < A_min := mul_pos ha_min (Real.rpow_pos_of_pos hu_min p)
  have hAmin_le : A_min ≤ a x * (u x t) ^ p :=
    mul_le_mul ha_bd.1 (Real.rpow_le_rpow hu_min.le hu_bd.1 hp_pos.le)
      (Real.rpow_nonneg hu_min.le p) ha_pos.le
  have hu4 : ContDiffAt ℝ 4 (uncurry u) (x, t) := hu_sm.of_le (by simp)
  have hu_ev : ∀ᶠ w : ℝ × ℝ in 𝓝 (x, t), ContDiffAt ℝ 4 (uncurry u) w := hu4.eventually (by decide)
  have hux_sm : ContDiffAt ℝ ∞ (fun y ↦ u y t) x := contDiffAt_space hu_sm
  have hux4 : ContDiffAt ℝ 4 (fun y ↦ u y t) x := hux_sm.of_le (by simp)
  have hux1_sm : ContDiffAt ℝ ∞ (deriv (fun y ↦ u y t)) x :=
    contDiffAt_infty.mpr fun n ↦ contDiffAt_deriv_1d (hux_sm.of_le (by simp))
  have hux1_4 : ContDiffAt ℝ 4 (deriv (fun y ↦ u y t)) x := hux1_sm.of_le (by simp)
  have hux_ev_pos : ∀ᶠ y in 𝓝 x, 0 < u y t := hux_sm.continuousAt.eventually (lt_mem_nhds hu_pos)
  have hUx_ev : ∀ᶠ y in 𝓝 x,
      deriv (fun z ↦ U z t) y = (u y t) ^ (-p) * deriv (fun z ↦ u z t) y := by
    filter_upwards [hux_ev_pos, hux4.eventually (by decide)] with y hy hyu
    have hd : HasDerivAt (fun z ↦ U z t)
        ((1 - p) * (u y t) ^ (1 - p - 1) * deriv (fun z ↦ u z t) y / (1 - p)) y := by
      simpa [U, mul_comm, mul_left_comm, mul_assoc] using
        (((hyu.differentiableAt (by decide)).hasDerivAt).rpow_const (p := 1 - p)
          (Or.inl hy.ne')).div_const (1 - p)
    rw [hd.deriv, show 1 - p - 1 = -p by ring]; field_simp [h1mp_ne]
  have hUx0 : deriv (fun y ↦ U y t) x = (u x t) ^ (-p) * deriv (fun y ↦ u y t) x :=
    hUx_ev.self_of_nhds
  have hUxx_ev : ∀ᶠ y in 𝓝 x, deriv (deriv (fun z ↦ U z t)) y =
      (u y t) ^ (-p) * deriv (deriv (fun z ↦ u z t)) y -
        p * (u y t) ^ (-p - 1) * (deriv (fun z ↦ u z t) y) ^ 2 := by
    have hev_eq : ∀ᶠ y in 𝓝 x, deriv (deriv (fun z ↦ U z t)) y =
        deriv (fun z ↦ (u z t) ^ (-p) * deriv (fun w ↦ u w t) z) y :=
      (Filter.EventuallyEq.eventuallyEq_nhds hUx_ev).mono fun y hy ↦ Filter.EventuallyEq.deriv_eq hy
    filter_upwards [hev_eq, hux_ev_pos, hux4.eventually (by decide), hux1_4.eventually (by decide)]
      with y hy hy_pos hyu hyu1
    rw [hy]
    have hd1 : HasDerivAt (fun z ↦ (u z t) ^ (-p))
        ((-p) * (u y t) ^ (-p - 1) * deriv (fun z ↦ u z t) y) y := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((hyu.differentiableAt (by decide)).hasDerivAt).rpow_const (p := -p)
          (Or.inl hy_pos.ne')
    have hd2 : HasDerivAt (deriv (fun z ↦ u z t)) (deriv (deriv (fun z ↦ u z t)) y) y :=
      (hyu1.differentiableAt (by decide)).hasDerivAt
    convert (hd1.mul hd2).deriv using 1; ring
  have hUxx0 := hUxx_ev.self_of_nhds
  let G : ℝ → ℝ := fun y ↦
    p * a y * (u y t) ^ (-1 : ℝ) * (deriv (fun z ↦ u z t) y) ^ 2 + a y * (u y t - η t)
  have hUt_ev : ∀ᶠ y in 𝓝 x,
      deriv (U y) t = a y * (u y t) ^ p * deriv (deriv (fun z ↦ U z t)) y + G y := by
    have hu_y_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 4 (uncurry u) (y, t) :=
      (continuousAt_id.prodMk continuousAt_const).eventually hu_ev
    filter_upwards [hux_ev_pos, hpde_x, hUxx_ev, hu_y_ev] with y hy hpde_y hUxx_y hy_cd
    have hUt_y : deriv (U y) t = (u y t) ^ (-p) * deriv (u y) t := by
      have hd : HasDerivAt (U y)
          ((1 - p) * (u y t) ^ (1 - p - 1) * deriv (u y) t / (1 - p)) t := by
        simpa [U, mul_comm, mul_left_comm, mul_assoc] using
          ((((contDiffAt_time hy_cd).differentiableAt (by decide)).hasDerivAt).rpow_const
            (p := 1 - p) (Or.inl hy.ne')).div_const (1 - p)
      rw [hd.deriv, show 1 - p - 1 = -p by ring]; field_simp [h1mp_ne]
    rw [hUt_y, hpde_y, hUxx_y]; dsimp only [G]
    have h1 : (u y t) ^ (-p) * (u y t) ^ p = 1 := by
      rw [← Real.rpow_add hy, neg_add_cancel, Real.rpow_zero]
    have h2 : (u y t) ^ p * (u y t) ^ (-p) = 1 := by
      rw [← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero]
    have h3 : (u y t) ^ p * (u y t) ^ (-p - 1) = (u y t) ^ (-1 : ℝ) := by
      have hexp : p + (-p - 1) = -1 := by ring
      rw [← Real.rpow_add hy, hexp]
    calc (u y t) ^ (-p) * (a y * (u y t) ^ p *
          (deriv (deriv (fun z ↦ u z t)) y + u y t - η t))
        = a y * ((u y t) ^ (-p) * (u y t) ^ p) *
            (deriv (deriv (fun z ↦ u z t)) y + u y t - η t) := by ring
      _ = a y * (deriv (deriv (fun z ↦ u z t)) y + u y t - η t) := by rw [h1, mul_one]
      _ = a y * ((u y t) ^ p * (u y t) ^ (-p)) * deriv (deriv (fun z ↦ u z t)) y -
            p * a y * ((u y t) ^ p * (u y t) ^ (-p - 1)) * (deriv (fun z ↦ u z t) y) ^ 2 +
            p * a y * (u y t) ^ (-1 : ℝ) * (deriv (fun z ↦ u z t) y) ^ 2 +
            a y * (u y t - η t) := by
          rw [h2, h3]; ring
      _ = _ := by ring
  have hU_sm : ContDiffAt ℝ ∞ (uncurry U) (x, t) :=
    (contDiffAt_rpow_of_ne hu_sm hu_pos.ne').div_const _
  have hUx_sm : ContDiffAt ℝ 5 (uncurry fun y s ↦ deriv (fun z ↦ U z s) y) (x, t) :=
    contDiffAt_deriv_space (k := 5) (hU_sm.of_le (by simp))
  have hUx_sm4 : ContDiffAt ℝ 4 (uncurry fun y s ↦ deriv (fun z ↦ U z s) y) (x, t) :=
    hUx_sm.of_le (by decide)
  have hUxx_sm : ContDiffAt ℝ 3 (fun y ↦ deriv (deriv (fun z ↦ U z t)) y) x :=
    contDiffAt_space (u := fun y s ↦ deriv (deriv (fun z ↦ U z s)) y)
      (contDiffAt_deriv_space (k := 3) (by exact_mod_cast hUx_sm4))
  have hG_d : HasDerivAt G
      (deriv a x * (p * (u x t) ^ (-1 : ℝ) * (deriv (fun y ↦ u y t) x) ^ 2 + (u x t - η t)) +
        a x * (-p * (u x t) ^ (-2 : ℝ) * (deriv (fun y ↦ u y t) x) ^ 3 +
          2 * p * (u x t) ^ (-1 : ℝ) * deriv (fun y ↦ u y t) x *
            deriv (deriv (fun y ↦ u y t)) x + deriv (fun y ↦ u y t) x)) x := by
    have ha_d : HasDerivAt a (deriv a x) x := (ha_sm.differentiableAt (by simp)).hasDerivAt
    have hu_d : HasDerivAt (fun y ↦ u y t) (deriv (fun y ↦ u y t) x) x :=
      (hux_sm.differentiableAt (by simp)).hasDerivAt
    have hux_d : HasDerivAt (deriv (fun y ↦ u y t)) (deriv (deriv (fun y ↦ u y t)) x) x :=
      (hux1_sm.differentiableAt (by simp)).hasDerivAt
    have hum1_d : HasDerivAt (fun y ↦ (u y t) ^ (-1 : ℝ))
        ((-1 : ℝ) * (u x t) ^ (-2 : ℝ) * deriv (fun y ↦ u y t) x) x := by
      have hd := hu_d.rpow_const (p := (-1 : ℝ)) (Or.inl hu_pos.ne')
      rw [show (-1 : ℝ) - 1 = -2 by norm_num] at hd
      simpa [mul_comm, mul_left_comm, mul_assoc] using hd
    have huxsq_d : HasDerivAt (fun y ↦ (deriv (fun z ↦ u z t) y) ^ 2)
        (2 * deriv (fun y ↦ u y t) x * deriv (deriv (fun y ↦ u y t)) x) x := by
      convert hux_d.pow 2 using 1; norm_num
    have hterm1 := ((ha_d.const_mul p).mul hum1_d).mul huxsq_d
    have hterm2 := ha_d.mul (hu_d.sub_const (η t))
    convert hterm1.add hterm2 using 1
    simp only [Pi.mul_apply]; ring
  have hA_d : HasDerivAt (fun y ↦ a y * (u y t) ^ p)
      (deriv a x * (u x t) ^ p + a x * (p * (u x t) ^ (p - 1) * deriv (fun y ↦ u y t) x)) x := by
    have hup_d : HasDerivAt (fun y ↦ (u y t) ^ p)
        (p * (u x t) ^ (p - 1) * deriv (fun y ↦ u y t) x) x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((hux_sm.differentiableAt (by simp)).hasDerivAt).rpow_const (p := p) (Or.inl hu_pos.ne')
    convert ((ha_sm.differentiableAt (by simp)).hasDerivAt).mul hup_d using 1
  have hUxt_eval : deriv (fun s ↦ deriv (fun y ↦ U y s) x) t =
      (deriv a x * (u x t) ^ p + p * a x * (u x t) ^ (p - 1) * deriv (fun y ↦ u y t) x) *
        deriv (deriv (fun y ↦ U y t)) x +
      a x * (u x t) ^ p * deriv (deriv (deriv (fun y ↦ U y t))) x + deriv G x := by
    rw [deriv_time_deriv_space_eq (hU_sm.of_le (by simp)), Filter.EventuallyEq.deriv_eq hUt_ev]
    have hUxx_d : HasDerivAt (fun y ↦ deriv (deriv (fun z ↦ U z t)) y)
        (deriv (deriv (deriv (fun y ↦ U y t))) x) x :=
      (hUxx_sm.differentiableAt (by decide)).hasDerivAt
    convert ((hA_d.mul hUxx_d).add hG_d).deriv using 1
    rw [hG_d.deriv]; ring
  have hd_t : deriv (fun s ↦ (deriv (fun y ↦ U y s) x) ^ 2) t =
      2 * deriv (fun y ↦ U y t) x * deriv (fun s ↦ deriv (fun y ↦ U y s) x) t := by
    have hd := ((contDiffAt_time hUx_sm).differentiableAt (by decide)).hasDerivAt
    convert (hd.pow 2).deriv using 1; norm_num
  have hd_xx : deriv (deriv (fun y ↦ (deriv (fun z ↦ U z t) y) ^ 2)) x =
      2 * (deriv (deriv (fun y ↦ U y t)) x) ^ 2 +
        2 * deriv (fun y ↦ U y t) x * deriv (deriv (deriv (fun y ↦ U y t))) x := by
    have hUx_sp_sm : ContDiffAt ℝ 4 (fun y ↦ deriv (fun z ↦ U z t) y) x :=
      contDiffAt_space (u := fun y s ↦ deriv (fun z ↦ U z s) y) hUx_sm4
    have hev1 : deriv (fun y ↦ (deriv (fun z ↦ U z t) y) ^ 2) =ᶠ[𝓝 x]
        fun y ↦ 2 * deriv (fun z ↦ U z t) y * deriv (deriv (fun z ↦ U z t)) y := by
      filter_upwards [hUx_sp_sm.eventually (by decide)] with y hy
      convert ((hy.differentiableAt (by decide)).hasDerivAt.pow 2).deriv using 1; norm_num
    rw [Filter.EventuallyEq.deriv_eq hev1]
    have hd1 : HasDerivAt (fun y ↦ 2 * deriv (fun z ↦ U z t) y)
        (2 * deriv (deriv (fun y ↦ U y t)) x) x :=
      ((hUx_sp_sm.differentiableAt (by decide)).hasDerivAt).const_mul 2
    have hd2 : HasDerivAt (fun y ↦ deriv (deriv (fun z ↦ U z t)) y)
        (deriv (deriv (deriv (fun y ↦ U y t))) x) x :=
      (hUxx_sm.differentiableAt (by decide)).hasDerivAt
    convert (hd1.mul hd2).deriv using 1; ring
  rw [hd_t, hd_xx, hUxt_eval, hG_d.deriv]
  have huxx_sub : a x * (u x t) ^ (-1 : ℝ) * deriv (deriv (fun y ↦ u y t)) x =
      a x * (u x t) ^ (p - 1) * deriv (deriv (fun y ↦ U y t)) x +
        p * a x * (u x t) ^ (-2 : ℝ) * (deriv (fun y ↦ u y t) x) ^ 2 := by
    rw [hUxx0]
    have h1 : (u x t) ^ (p - 1) * (u x t) ^ (-p) = (u x t) ^ (-1 : ℝ) := by
      have hexp : (p - 1) + (-p) = -1 := by ring
      rw [← Real.rpow_add hu_pos, hexp]
    have h2 : (u x t) ^ (p - 1) * (u x t) ^ (-p - 1) = (u x t) ^ (-2 : ℝ) := by
      have hexp : (p - 1) + (-p - 1) = -2 := by ring
      rw [← Real.rpow_add hu_pos, hexp]
    calc a x * (u x t) ^ (-1 : ℝ) * deriv (deriv (fun y ↦ u y t)) x
        = a x * ((u x t) ^ (p - 1) * (u x t) ^ (-p)) *
            deriv (deriv (fun y ↦ u y t)) x := by rw [h1]
      _ = a x * (u x t) ^ (p - 1) *
            ((u x t) ^ (-p) * deriv (deriv (fun y ↦ u y t)) x -
              p * (u x t) ^ (-p - 1) * (deriv (fun y ↦ u y t) x) ^ 2) +
            p * a x * ((u x t) ^ (p - 1) * (u x t) ^ (-p - 1)) *
              (deriv (fun y ↦ u y t) x) ^ 2 := by ring
      _ = _ := by rw [h2]
  set Ax : ℝ := deriv a x * (u x t) ^ p + p * a x * (u x t) ^ (p - 1) * deriv (fun y ↦ u y t) x
  set Gx1 : ℝ := 2 * p * a x * (u x t) ^ (p - 1) * deriv (fun y ↦ u y t) x
  set Gx0 : ℝ :=
    deriv a x * (p * (u x t) ^ (-1 : ℝ) * (deriv (fun y ↦ u y t) x) ^ 2 + (u x t - η t)) +
    a x * (-p * (u x t) ^ (-2 : ℝ) * (deriv (fun y ↦ u y t) x) ^ 3 +
      2 * p ^ 2 * (u x t) ^ (-2 : ℝ) * (deriv (fun y ↦ u y t) x) ^ 3 + deriv (fun y ↦ u y t) x)
  have hdecomp : 2 * deriv (fun y ↦ U y t) x *
        (Ax * deriv (deriv (fun y ↦ U y t)) x +
          a x * (u x t) ^ p * deriv (deriv (deriv (fun y ↦ U y t))) x +
          (deriv a x * (p * (u x t) ^ (-1 : ℝ) * (deriv (fun y ↦ u y t) x) ^ 2 + (u x t - η t)) +
            a x * (-p * (u x t) ^ (-2 : ℝ) * (deriv (fun y ↦ u y t) x) ^ 3 +
              2 * p * (u x t) ^ (-1 : ℝ) * deriv (fun y ↦ u y t) x *
                deriv (deriv (fun y ↦ u y t)) x + deriv (fun y ↦ u y t) x))) -
      a x * (u x t) ^ p *
        (2 * (deriv (deriv (fun y ↦ U y t)) x) ^ 2 +
          2 * deriv (fun y ↦ U y t) x * deriv (deriv (deriv (fun y ↦ U y t))) x) =
      -2 * (a x * (u x t) ^ p) * (deriv (deriv (fun y ↦ U y t)) x) ^ 2 +
        2 * ((Ax + Gx1) * deriv (fun y ↦ U y t) x) * deriv (deriv (fun y ↦ U y t)) x +
        2 * Gx0 * deriv (fun y ↦ U y t) x := by
    have hterm : a x * (2 * p * (u x t) ^ (-1 : ℝ) * deriv (fun y ↦ u y t) x *
          deriv (deriv (fun y ↦ u y t)) x) =
        Gx1 * deriv (deriv (fun y ↦ U y t)) x +
          2 * p ^ 2 * a x * (u x t) ^ (-2 : ℝ) * (deriv (fun y ↦ u y t) x) ^ 3 := by
      have h1 : a x * (2 * p * (u x t) ^ (-1 : ℝ) * deriv (fun y ↦ u y t) x *
          deriv (deriv (fun y ↦ u y t)) x) =
          2 * p * (a x * (u x t) ^ (-1 : ℝ) * deriv (deriv (fun y ↦ u y t)) x) *
            deriv (fun y ↦ u y t) x := by ring
      rw [h1, huxx_sub]; dsimp only [Gx1]; ring
    calc 2 * deriv (fun y ↦ U y t) x *
          (Ax * deriv (deriv (fun y ↦ U y t)) x +
            a x * (u x t) ^ p * deriv (deriv (deriv (fun y ↦ U y t))) x +
            (deriv a x * (p * (u x t) ^ (-1 : ℝ) * (deriv (fun y ↦ u y t) x) ^ 2 + (u x t - η t)) +
              a x * (-p * (u x t) ^ (-2 : ℝ) * (deriv (fun y ↦ u y t) x) ^ 3 +
                2 * p * (u x t) ^ (-1 : ℝ) * deriv (fun y ↦ u y t) x *
                  deriv (deriv (fun y ↦ u y t)) x + deriv (fun y ↦ u y t) x))) -
        a x * (u x t) ^ p *
          (2 * (deriv (deriv (fun y ↦ U y t)) x) ^ 2 +
            2 * deriv (fun y ↦ U y t) x * deriv (deriv (deriv (fun y ↦ U y t))) x)
      _ = 2 * deriv (fun y ↦ U y t) x *
            (Ax * deriv (deriv (fun y ↦ U y t)) x +
              a x * (u x t) ^ p * deriv (deriv (deriv (fun y ↦ U y t))) x +
              (deriv a x *
                  (p * (u x t) ^ (-1 : ℝ) * (deriv (fun y ↦ u y t) x) ^ 2 + (u x t - η t)) +
                a x * (-p * (u x t) ^ (-2 : ℝ) * (deriv (fun y ↦ u y t) x) ^ 3) +
                a x * (2 * p * (u x t) ^ (-1 : ℝ) * deriv (fun y ↦ u y t) x *
                  deriv (deriv (fun y ↦ u y t)) x) +
                a x * deriv (fun y ↦ u y t) x)) -
          a x * (u x t) ^ p *
            (2 * (deriv (deriv (fun y ↦ U y t)) x) ^ 2 +
              2 * deriv (fun y ↦ U y t) x * deriv (deriv (deriv (fun y ↦ U y t))) x) := by ring
      _ = 2 * deriv (fun y ↦ U y t) x *
            (Ax * deriv (deriv (fun y ↦ U y t)) x +
              a x * (u x t) ^ p * deriv (deriv (deriv (fun y ↦ U y t))) x +
              (deriv a x *
                  (p * (u x t) ^ (-1 : ℝ) * (deriv (fun y ↦ u y t) x) ^ 2 + (u x t - η t)) +
                a x * (-p * (u x t) ^ (-2 : ℝ) * (deriv (fun y ↦ u y t) x) ^ 3) +
                (Gx1 * deriv (deriv (fun y ↦ U y t)) x +
                  2 * p ^ 2 * a x * (u x t) ^ (-2 : ℝ) * (deriv (fun y ↦ u y t) x) ^ 3) +
                a x * deriv (fun y ↦ u y t) x)) -
          a x * (u x t) ^ p *
            (2 * (deriv (deriv (fun y ↦ U y t)) x) ^ 2 +
              2 * deriv (fun y ↦ U y t) x * deriv (deriv (deriv (fun y ↦ U y t))) x) := by
          rw [hterm]
      _ = _ := by dsimp only [Gx0]; ring
  rw [hdecomp]
  have ha_abs : |a x| ≤ a_max := (abs_of_pos ha_pos).symm ▸ ha_bd.2.1
  have hu_abs : |u x t| ≤ M₀ := (abs_of_pos hu_pos).symm ▸ hu_bd.2.1
  have hM0_nn : 0 ≤ M₀ := hu_min.le.trans (hu_bd.1.trans hu_bd.2.1)
  have hM0p1 : 0 ≤ M₀ ^ (p - 1) := Real.rpow_nonneg hM0_nn _
  have ha_max_nn : 0 ≤ a_max := ha_min.le.trans ha_max
  have hum1_le : (u x t) ^ (-1 : ℝ) ≤ u_min ^ (-1 : ℝ) :=
    rpow_neg_le_of_bounds hu_min hu_bd.1 (by norm_num)
  have hum2_le : (u x t) ^ (-2 : ℝ) ≤ u_min ^ (-2 : ℝ) :=
    rpow_neg_le_of_bounds hu_min hu_bd.1 (by norm_num)
  have hUx_abs : |deriv (fun y ↦ U y t) x| ≤ M_Ux := by
    rw [hUx0, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
    exact mul_le_mul (rpow_neg_le_of_bounds hu_min hu_bd.1 hp_pos.le) hu_bd.2.2
      (abs_nonneg _) (Real.rpow_nonneg hu_min.le _)
  have hAx_abs : |Ax| ≤ M_Ax := by
    dsimp only [Ax, M_Ax]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hu_nn _)]
      exact mul_le_mul ha_bd.2.2 (Real.rpow_le_rpow hu_nn hu_bd.2.1 hp_pos.le)
        (Real.rpow_nonneg hu_nn _) hMa
    · rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp_pos,
        abs_of_nonneg (Real.rpow_nonneg hu_nn _)]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha_abs hp_pos.le)
        (Real.rpow_le_rpow hu_nn hu_bd.2.1 hp1_nn) (Real.rpow_nonneg hu_nn _) (by positivity))
        hu_bd.2.2 (abs_nonneg _) (by positivity)
  have hGx1_abs : |Gx1| ≤ M_Gx1 := by
    dsimp only [Gx1, M_Gx1]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * p),
      abs_of_nonneg (Real.rpow_nonneg hu_nn _)]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha_abs (by positivity))
      (Real.rpow_le_rpow hu_nn hu_bd.2.1 hp1_nn) (Real.rpow_nonneg hu_nn _) (by positivity))
      hu_bd.2.2 (abs_nonneg _) (by positivity)
  have hGx0_abs : |Gx0| ≤ M_Gx0 := by
    dsimp only [Gx0, M_Gx0]
    have hcub : |deriv (fun y ↦ u y t) x| ^ 3 ≤ M₁ ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hu_bd.2.2 3
    have h1 :
        |deriv a x * (p * (u x t) ^ (-1 : ℝ) * (deriv (fun y ↦ u y t) x) ^ 2 + (u x t - η t))| ≤
        M_a * (p * u_min ^ (-1 : ℝ) * M₁ ^ 2 + (M₀ + M_η)) := by
      rw [abs_mul]
      refine mul_le_mul ha_bd.2.2 ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) hMa
      · rw [abs_mul, abs_mul, abs_of_pos hp_pos,
          abs_of_nonneg (Real.rpow_nonneg hu_nn _), abs_pow]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hum1_le hp_pos.le)
          (pow_le_pow_left₀ (abs_nonneg _) hu_bd.2.2 2) (sq_nonneg _) (by positivity)
      · exact (abs_sub _ _).trans (add_le_add hu_abs hη_bd)
    have h2 : |a x * (-p * (u x t) ^ (-2 : ℝ) * (deriv (fun y ↦ u y t) x) ^ 3 +
          2 * p ^ 2 * (u x t) ^ (-2 : ℝ) * (deriv (fun y ↦ u y t) x) ^ 3 +
          deriv (fun y ↦ u y t) x)| ≤
        a_max * (p * u_min ^ (-2 : ℝ) * M₁ ^ 3 +
          2 * p ^ 2 * u_min ^ (-2 : ℝ) * M₁ ^ 3 + M₁) := by
      rw [abs_mul]
      refine mul_le_mul ha_abs (((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)).trans ?_) (abs_nonneg _) ha_max_nn
      refine add_le_add (add_le_add ?_ ?_) hu_bd.2.2
      · rw [abs_mul, abs_mul, abs_neg, abs_of_pos hp_pos,
          abs_of_nonneg (Real.rpow_nonneg hu_nn _), abs_pow]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hum2_le hp_pos.le)
          hcub (pow_nonneg (abs_nonneg _) 3) (by positivity)
      · rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * p ^ 2),
          abs_of_nonneg (Real.rpow_nonneg hu_nn _), abs_pow]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hum2_le (by positivity))
          hcub (pow_nonneg (abs_nonneg _) 3) (by positivity)
    exact (abs_add_le _ _).trans (by linarith)
  set A : ℝ := a x * (u x t) ^ p
  set Y : ℝ := deriv (deriv (fun y ↦ U y t)) x
  set B : ℝ := (Ax + Gx1) * deriv (fun y ↦ U y t) x
  have hMUx_nn : 0 ≤ M_Ux := by dsimp only [M_Ux]; positivity
  have hB_abs : |B| ≤ (M_Ax + M_Gx1) * M_Ux := by
    dsimp only [B]; rw [abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (add_le_add hAx_abs hGx1_abs))
      hUx_abs (abs_nonneg _) (by positivity)
  have hyoung : 2 * B * Y ≤ A * Y ^ 2 + ((M_Ax + M_Gx1) * M_Ux) ^ 2 / A_min := by
    have hsq : 0 ≤ A * (Y - B / A) ^ 2 := mul_nonneg hA_pos.le (sq_nonneg _)
    have hident : A * (Y - B / A) ^ 2 = A * Y ^ 2 - 2 * B * Y + B ^ 2 / A := by
      field_simp [hA_pos.ne']; ring
    have hB2 : B ^ 2 ≤ ((M_Ax + M_Gx1) * M_Ux) ^ 2 := by
      rw [← sq_abs B]; exact pow_le_pow_left₀ (abs_nonneg _) hB_abs 2
    have hdiv : B ^ 2 / A ≤ ((M_Ax + M_Gx1) * M_Ux) ^ 2 / A_min :=
      div_le_div₀ (sq_nonneg _) hB2 hAmin_pos hAmin_le
    linarith
  have hlin_term : 2 * Gx0 * deriv (fun y ↦ U y t) x ≤ 2 * M_Gx0 * M_Ux := by
    have hMGx0_nn : 0 ≤ M_Gx0 := by dsimp only [M_Gx0]; positivity
    calc 2 * Gx0 * deriv (fun y ↦ U y t) x
        ≤ |2 * Gx0 * deriv (fun y ↦ U y t) x| := le_abs_self _
      _ = 2 * |Gx0| * |deriv (fun y ↦ U y t) x| := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * M_Gx0 * M_Ux :=
          mul_le_mul (mul_le_mul_of_nonneg_left hGx0_abs two_pos.le) hUx_abs
            (abs_nonneg _) (by positivity)
  linarith

end Papers.arxiv_2610_35064

end
