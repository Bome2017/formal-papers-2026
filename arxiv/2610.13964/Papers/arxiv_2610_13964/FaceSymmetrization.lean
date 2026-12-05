module

/- Source paper attribution (adapted work):
   Adapted from: Yunjiang Jiang, "A 0.41275 lower bound for the
   three-dimensional Blaschke--Lebesgue problem", arXiv:2610.13964v1,
   https://arxiv.org/abs/2610.13964v1. Copyright (c) 2026 Yunjiang Jiang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2610_13964.FaceMoments

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Face Symmetrization and Regular-Face Comparison (`arXiv:2610.13964`)

Formalization of Sections 4.2 and 4.3 of Yunjiang Jiang, *A $0.41275$ lower bound for the
three-dimensional Blaschke--Lebesgue problem*
(`Blaschke_Lebesgue_ANALYTIC_FINAL.tex`, lines 287--383).

## Main declarations

- **Face-volume height function, Taylor bound, anisotropy & Jensen symmetrization**:
  `Papers.«arxiv-2610.13964».faceHeight`, `Papers.«arxiv-2610.13964».kappaS`,
  `Papers.«arxiv-2610.13964».κ_s_def`,
  `Papers.«arxiv-2610.13964».sBar`, `Papers.«arxiv-2610.13964».s_bar_def`,
  `Papers.«arxiv-2610.13964».faceHeight_antitone_kappa`,
  `Papers.«arxiv-2610.13964».faceHeight_mono_W`,
  `Papers.«arxiv-2610.13964».concaveOn_faceHeight`,
  `Papers.«arxiv-2610.13964».faceHeight_taylor_lower`,
  `Papers.«arxiv-2610.13964».κ_s_gt_point_eight`, `Papers.«arxiv-2610.13964».faceHeight_le_κ_s`,
  `Papers.«arxiv-2610.13964».baryExpect_faceHeight_ge`,
  `Papers.«arxiv-2610.13964».baryExpect_faceHeight_s_W₀_le`,
  `Papers.«arxiv-2610.13964».face_anisotropy`,
  `Papers.«arxiv-2610.13964».convexOn_s_mul_faceHeight`,
  `Papers.«arxiv-2610.13964».faces_first_of_face_deficits`,
  `Papers.«arxiv-2610.13964».faces_first_of_edge_deficits`.
- **Regular-face comparison and 5-moment bound on `iReg`**:
  `Papers.«arxiv-2610.13964».iReg`, `Papers.«arxiv-2610.13964».I_reg_def`,
  `Papers.«arxiv-2610.13964».binomSqrtCoeff`, `Papers.«arxiv-2610.13964».kappa_s_bar_sub_bounds`,
  `Papers.«arxiv-2610.13964».deriv_faceHeight_kappa`,
  `Papers.«arxiv-2610.13964».faceHeight_sub_faceHeight_le`,
  `Papers.«arxiv-2610.13964».regular_face_comparison`,
  `Papers.«arxiv-2610.13964».faces_final_of_face_deficits`,
  `Papers.«arxiv-2610.13964».faces_final_of_edge_deficits`,
  `Papers.«arxiv-2610.13964».sqrt_one_sub_ge_binom5`,
  `Papers.«arxiv-2610.13964».sqrt_three_gt_rational`,
  `Papers.«arxiv-2610.13964».sqrt_two_thirds_lt_rational`,
  `Papers.«arxiv-2610.13964».I_reg_ge_five_moment`, `Papers.«arxiv-2610.13964».I_reg_gt`.

## Source correspondence

Source file: `Blaschke_Lebesgue_ANALYTIC_FINAL.tex` (lines 287--383):
- Section 4.2 (`Symmetrizing the faces`, `\eqref{eq:faceanisotropy}`, `\eqref{eq:facesfirst}`).
- Section 4.3 (`Comparison with the regular face`, `\eqref{eq:facesfinal}`, 5-moment bound on
  `iReg`).

-/

@[expose] public section

namespace Papers.arxiv_2610_13964

open Filter MeasureTheory Set
open scoped Topology

/-! ### Face-volume height function and Taylor lower bound -/

/-- Face-volume height function `f(κ, W) = √(κ² + W) - κ`. -/
noncomputable def faceHeight (κ W : ℝ) : ℝ :=
  √(κ ^ 2 + W) - κ

theorem faceHeight_def (κ W : ℝ) :
    faceHeight κ W = √(κ ^ 2 + W) - κ :=
  rfl

@[fun_prop]
lemma continuous_faceHeight (κ : ℝ) : Continuous (faceHeight κ) := by
  have hfe : faceHeight κ = fun W ↦ √(κ ^ 2 + W) - κ := funext (faceHeight_def κ)
  rw [hfe]
  fun_prop

lemma faceHeight_nonneg {κ W : ℝ} (hW : 0 ≤ W) : 0 ≤ faceHeight κ W := by
  rw [faceHeight_def]
  have h : κ ≤ √(κ ^ 2 + W) := Real.le_sqrt_of_sq_le (by linarith)
  linarith

lemma faceHeight_rationalize {κ W : ℝ} (hκ : 0 < κ) (hW : 0 ≤ W) :
    faceHeight κ W = W / (√(κ ^ 2 + W) + κ) := by
  rw [faceHeight_def]
  have hpos : 0 < √(κ ^ 2 + W) + κ := by positivity
  rw [eq_div_iff hpos.ne']
  have hsq : √(κ ^ 2 + W) ^ 2 = κ ^ 2 + W := Real.sq_sqrt (by positivity)
  nlinarith [hsq]

/-- Antitonicity of `faceHeight` in `κ > 0` for fixed `W ≥ 0`. -/
theorem faceHeight_antitone_kappa {κ₁ κ₂ W : ℝ} (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) (hW : 0 ≤ W) :
    faceHeight κ₂ W ≤ faceHeight κ₁ W := by
  have hκ₂ : 0 < κ₂ := lt_of_lt_of_le hκ₁ hκ
  rw [faceHeight_rationalize hκ₁ hW, faceHeight_rationalize hκ₂ hW]
  have h1 : 0 < √(κ₁ ^ 2 + W) + κ₁ := by positivity
  have hsq : κ₁ ^ 2 + W ≤ κ₂ ^ 2 + W := by nlinarith
  have hrt : √(κ₁ ^ 2 + W) ≤ √(κ₂ ^ 2 + W) := Real.sqrt_le_sqrt hsq
  exact div_le_div_of_nonneg_left hW h1 (by linarith)

/-- Monotonicity of `faceHeight` in `W ≥ 0`. -/
theorem faceHeight_mono_W {κ W₁ W₂ : ℝ} (hW₁ : 0 ≤ W₁) (hW : W₁ ≤ W₂) :
    faceHeight κ W₁ ≤ faceHeight κ W₂ := by
  rw [faceHeight_def, faceHeight_def]
  have hpos : 0 ≤ κ ^ 2 + W₁ := by positivity
  have hrt : √(κ ^ 2 + W₁) ≤ √(κ ^ 2 + W₂) := Real.sqrt_le_sqrt (by linarith)
  linarith

lemma hasDerivAt_faceHeight_W {κ W : ℝ} (hκ : 0 < κ) (hW : 0 ≤ W) :
    HasDerivAt (faceHeight κ) (1 / (2 * √(κ ^ 2 + W))) W := by
  have hpos : κ ^ 2 + W ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x ↦ κ ^ 2 + x) 1 W := (hasDerivAt_id W).const_add (κ ^ 2)
  have h2 : HasDerivAt (fun x ↦ √(κ ^ 2 + x)) (1 / (2 * √(κ ^ 2 + W))) W := by
    convert h1.sqrt hpos using 1
  have h3 := h2.sub_const κ
  convert h3 using 1
  ext x
  exact (faceHeight_def κ x).symm

lemma hasDerivAt_faceHeight_W_deriv {κ W : ℝ} (hκ : 0 < κ) (hW : 0 ≤ W) :
    HasDerivAt (fun x ↦ 1 / (2 * √(κ ^ 2 + x)))
      (-1 / (4 * (κ ^ 2 + W) * √(κ ^ 2 + W))) W := by
  have hpos : 0 < κ ^ 2 + W := by positivity
  have hsqrt : 0 < √(κ ^ 2 + W) := Real.sqrt_pos.mpr hpos
  have h1 : HasDerivAt (fun x ↦ κ ^ 2 + x) 1 W := (hasDerivAt_id W).const_add (κ ^ 2)
  have h2 : HasDerivAt (fun x ↦ 2 * √(κ ^ 2 + x)) (2 * (1 / (2 * √(κ ^ 2 + W)))) W := by
    convert (h1.sqrt hpos.ne').const_mul 2 using 1
  have h3 := h2.inv (by positivity : 2 * √(κ ^ 2 + W) ≠ 0)
  have hrew : (fun x ↦ 1 / (2 * √(κ ^ 2 + x))) = fun x ↦ (2 * √(κ ^ 2 + x))⁻¹ := by
    ext x; simp [one_div]
  rw [hrew]
  convert h3 using 1
  have hsq : √(κ ^ 2 + W) ^ 2 = κ ^ 2 + W := Real.sq_sqrt hpos.le
  field_simp
  nlinarith [hsq]

/-- Concavity of `W ↦ faceHeight κ W` on `[0, ∞)` for `κ > 0`. -/
theorem concaveOn_faceHeight {κ : ℝ} (hκ : 0 < κ) :
    ConcaveOn ℝ (Ici 0) (faceHeight κ) := by
  refine @concaveOn_of_hasDerivWithinAt2_nonpos (Ici 0) (convex_Ici 0) (faceHeight κ)
    (fun W ↦ 1 / (2 * √(κ ^ 2 + W)))
    (fun W ↦ -1 / (4 * (κ ^ 2 + W) * √(κ ^ 2 + W)))
    (continuous_faceHeight κ).continuousOn ?_ ?_ ?_
  · intro W hW
    rw [interior_Ici] at hW
    exact (hasDerivAt_faceHeight_W hκ hW.le).hasDerivWithinAt
  · intro W hW
    rw [interior_Ici] at hW
    exact (hasDerivAt_faceHeight_W_deriv hκ hW.le).hasDerivWithinAt
  · intro W hW
    rw [interior_Ici] at hW
    have hpos : 0 < κ ^ 2 + W := add_pos (sq_pos_of_pos hκ) hW
    have hsqrt : 0 < √(κ ^ 2 + W) := Real.sqrt_pos.mpr hpos
    have hden : 0 < 4 * (κ ^ 2 + W) * √(κ ^ 2 + W) := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hden.le

/-- Second-order Taylor lower bound for `faceHeight`:
`f(κ, W) ≥ f(κ, W₀) + f_W(κ, W₀) (W - W₀) - (W - W₀)² / (8 κ³)`. -/
theorem faceHeight_taylor_lower {κ W₀val W : ℝ} (hκ : 0 < κ) (hW₀ : 0 ≤ W₀val)
    (hW : 0 ≤ W) :
    faceHeight κ W₀val + (1 / (2 * √(κ ^ 2 + W₀val))) * (W - W₀val) -
        (W - W₀val) ^ 2 / (8 * κ ^ 3) ≤
      faceHeight κ W := by
  let a : ℝ := 1 / (2 * √(κ ^ 2 + W₀val))
  let h : ℝ → ℝ := fun t ↦
    faceHeight κ t - faceHeight κ W₀val - a * (t - W₀val) + (t - W₀val) ^ 2 / (8 * κ ^ 3)
  let h' : ℝ → ℝ := fun t ↦
    1 / (2 * √(κ ^ 2 + t)) - a + (t - W₀val) / (4 * κ ^ 3)
  let h'' : ℝ → ℝ := fun t ↦
    -1 / (4 * (κ ^ 2 + t) * √(κ ^ 2 + t)) + 1 / (4 * κ ^ 3)
  have hh_cont : ContinuousOn h (Ici 0) := by
    have h1 : Continuous h := by
      dsimp only [h]
      fun_prop
    exact h1.continuousOn
  have hh'_cont : ContinuousOn h' (Ici 0) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    have hkt : 0 < κ ^ 2 + t := by
      have ht0 : 0 ≤ t := ht
      linarith [sq_pos_of_pos hκ]
    have hpos : 2 * √(κ ^ 2 + t) ≠ 0 := (mul_pos two_pos (Real.sqrt_pos.mpr hkt)).ne'
    dsimp only [h']
    fun_prop (disch := exact hpos)
  have hh_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h (h' t) t := by
    intro t ht
    have h1 := hasDerivAt_faceHeight_W hκ ht.le
    have h2 : HasDerivAt (fun x ↦ a * (x - W₀val)) (a * 1) t :=
      ((hasDerivAt_id t).sub_const W₀val).const_mul a
    have h3 : HasDerivAt (fun x ↦ (x - W₀val) ^ 2 / (8 * κ ^ 3))
        (2 * (t - W₀val) ^ 1 * 1 / (8 * κ ^ 3)) t :=
      (((hasDerivAt_id t).sub_const W₀val).pow 2).div_const (8 * κ ^ 3)
    convert ((h1.sub_const (faceHeight κ W₀val)).sub h2).add h3 using 1
    simp only [h', pow_one, mul_one]
    field_simp
    ring
  have hh'_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h' (h'' t) t := by
    intro t ht
    have h1 := hasDerivAt_faceHeight_W_deriv hκ ht.le
    have h2 : HasDerivAt (fun x ↦ (x - W₀val) / (4 * κ ^ 3)) (1 / (4 * κ ^ 3)) t := by
      convert ((hasDerivAt_id' t).sub_const W₀val).div_const (4 * κ ^ 3) using 1
    convert (h1.sub_const a).add h2 using 1
  have hh''_nonneg : ∀ t ∈ interior (Ici (0 : ℝ)), 0 ≤ h'' t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 ≤ t := ht.le
    have hκ_le : κ ≤ √(κ ^ 2 + t) := Real.le_sqrt_of_sq_le (by linarith)
    have hpow : κ ^ 3 ≤ (κ ^ 2 + t) * √(κ ^ 2 + t) := by
      have hsq_le : κ ^ 2 ≤ κ ^ 2 + t := by linarith
      calc
        κ ^ 3 = κ ^ 2 * κ := by ring
        _ ≤ (κ ^ 2 + t) * √(κ ^ 2 + t) :=
          mul_le_mul hsq_le hκ_le hκ.le (by positivity)
    have hden_pos : 0 < 4 * κ ^ 3 := by positivity
    have h1 : 1 / (4 * (κ ^ 2 + t) * √(κ ^ 2 + t)) ≤ 1 / (4 * κ ^ 3) := by
      refine one_div_le_one_div_of_le hden_pos ?_
      linarith
    simp only [h'']
    rw [neg_div]
    linarith
  have hh'_mono : MonotoneOn h' (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hh'_cont ?_ hh''_nonneg
    intro t ht
    rw [interior_Ici] at ht
    exact (hh'_deriv t ht).hasDerivWithinAt
  have hh'0 : h' W₀val = 0 := by simp [h', a]
  have hgoal : 0 ≤ h W := by
    rcases le_total W₀val W with hle | hge
    · have hh_mono : MonotoneOn h (Icc W₀val W) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := h') (convex_Icc _ _)
          (hh_cont.mono (fun _ hx ↦ hW₀.trans hx.1)) ?_ ?_
        · intro t ht
          rw [interior_Icc] at ht
          exact (hh_deriv t (lt_of_le_of_lt hW₀ ht.1)).hasDerivWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have hmem : t ∈ Ici (0 : ℝ) := hW₀.trans ht.1.le
          rw [← hh'0]
          exact hh'_mono hW₀ hmem ht.1.le
      have hW₀_eq : h W₀val = 0 := by simp [h]
      rw [← hW₀_eq]
      exact hh_mono (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
    · have hh_anti : AntitoneOn h (Icc W W₀val) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := h') (convex_Icc _ _)
          (hh_cont.mono (fun _ hx ↦ le_trans hW hx.1)) ?_ ?_
        · intro t ht
          rw [interior_Icc] at ht
          exact (hh_deriv t (lt_of_le_of_lt hW ht.1)).hasDerivWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have hmem : t ∈ Ici (0 : ℝ) := hW.trans ht.1.le
          rw [← hh'0]
          exact hh'_mono hmem hW₀ ht.2.le
      have hW₀_eq : h W₀val = 0 := by simp [h]
      rw [← hW₀_eq]
      exact hh_anti (left_mem_Icc.mpr hge) (right_mem_Icc.mpr hge) hge
  dsimp [h] at hgoal
  linarith

/-! ### Face anisotropy `\eqref{eq:faceanisotropy}` and Jensen `\eqref{eq:facesfirst}` -/

/-- Symmetric circumsphere-height parameter `kappaS(R, s) = R + √(R² - s / 3)`. -/
noncomputable def kappaS (R s : ℝ) : ℝ :=
  R + √(R ^ 2 - s / 3)

theorem κ_s_def (R s : ℝ) :
    kappaS R s = R + √(R ^ 2 - s / 3) :=
  rfl

/-- Lower bound `kappaS(R, s) > 0.8` when `R ≥ 0.609` and `s ≤ 1`. -/
theorem κ_s_gt_point_eight {R s : ℝ} (hR : 0.609 ≤ R) (hs : s ≤ 1) :
    0.8 < kappaS R s := by
  rw [κ_s_def]
  have h1 : (0.191 : ℝ) ^ 2 < R ^ 2 - s / 3 := by nlinarith
  have h2 : (0.191 : ℝ) < √(R ^ 2 - s / 3) := Real.lt_sqrt_of_sq_lt h1
  linarith

/-- Comparison `f(kappaS, W) ≤ f(R + √(R² - q), W)` when `q ≥ s / 3`. -/
theorem faceHeight_le_κ_s {R q s W : ℝ} (hR : 0 < R) (hq_ge : s / 3 ≤ q) (hW : 0 ≤ W) :
    faceHeight (kappaS R s) W ≤ faceHeight (R + √(R ^ 2 - q)) W := by
  refine faceHeight_antitone_kappa (by positivity) ?_ hW
  rw [κ_s_def]
  gcongr

/-- Face anisotropy expectation lower bound:
`𝔼[f(kappaS, W)] ≥ 𝔼[f(kappaS, s W₀)] - τ² / (2160 kappaS³)`. -/
theorem baryExpect_faceHeight_ge {R a₁ a₂ a₃ : ℝ} (hR : 0.609 ≤ R) (ha₁₀ : 0 ≤ a₁)
    (ha₂₀ : 0 ≤ a₂) (ha₃₀ : 0 ≤ a₃) (ha₁ : a₁ ≤ 1) (ha₂ : a₂ ≤ 1) (ha₃ : a₃ ≤ 1) :
    let τ := 3 - (a₁ + a₂ + a₃)
    let s := 1 - τ / 3
    baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight (kappaS R s) (s * W₀ μ₁ μ₂ μ₃)) -
        τ ^ 2 / (2160 * kappaS R s ^ 3) ≤
      baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight (kappaS R s) (wFace a₁ a₂ a₃ μ₁ μ₂ μ₃)) := by
  dsimp only
  set τ := 3 - (a₁ + a₂ + a₃)
  set s := 1 - τ / 3
  set κ := kappaS R s
  have hs_eq : s = (a₁ + a₂ + a₃) / 3 := by dsimp [s, τ]; ring
  have hs₀ : 0 ≤ s := by rw [hs_eq]; linarith
  have hs₁ : s ≤ 1 := by rw [hs_eq]; linarith
  have hκ : 0.8 < κ := κ_s_gt_point_eight hR hs₁
  have hκ_pos : 0 < κ := by linarith
  let g : ℝ → ℝ := fun x ↦ 1 / (2 * √(κ ^ 2 + x))
  let F₁ : ℝ → ℝ → ℝ → ℝ := fun μ₁ μ₂ μ₃ ↦ faceHeight κ (s * W₀ μ₁ μ₂ μ₃)
  let F₂ : ℝ → ℝ → ℝ → ℝ := fun μ₁ μ₂ μ₃ ↦
    g (s * W₀ μ₁ μ₂ μ₃) * (wFace a₁ a₂ a₃ μ₁ μ₂ μ₃ - s * W₀ μ₁ μ₂ μ₃)
  let F₃ : ℝ → ℝ → ℝ → ℝ := fun μ₁ μ₂ μ₃ ↦
    (wFace a₁ a₂ a₃ μ₁ μ₂ μ₃ - s * W₀ μ₁ μ₂ μ₃) ^ 2 / (8 * κ ^ 3)
  let F_lhs : ℝ → ℝ → ℝ → ℝ := fun μ₁ μ₂ μ₃ ↦ F₁ μ₁ μ₂ μ₃ + F₂ μ₁ μ₂ μ₃ - F₃ μ₁ μ₂ μ₃
  let F_rhs : ℝ → ℝ → ℝ → ℝ := fun μ₁ μ₂ μ₃ ↦ faceHeight κ (wFace a₁ a₂ a₃ μ₁ μ₂ μ₃)
  have h_ptwise : ∀ p ∈ stdSimplex2,
      F_lhs p.1 p.2 (1 - p.1 - p.2) ≤ F_rhs p.1 p.2 (1 - p.1 - p.2) := by
    intro p hp
    have hμ₃ : 0 ≤ 1 - p.1 - p.2 := by linarith [hp.2.2]
    have hW₀ : 0 ≤ s * W₀ p.1 p.2 (1 - p.1 - p.2) :=
      mul_nonneg hs₀ (W₀_nonneg hp.1 hp.2.1 hμ₃)
    have hWf : 0 ≤ wFace a₁ a₂ a₃ p.1 p.2 (1 - p.1 - p.2) :=
      W_face_nonneg ha₁₀ ha₂₀ ha₃₀ hp.1 hp.2.1 hμ₃
    exact faceHeight_taylor_lower hκ_pos hW₀ hWf
  have hg_int : IntegrableOn (fun p : ℝ × ℝ ↦ g (s * W₀ p.1 p.2 (1 - p.1 - p.2))) stdSimplex2 := by
    apply ContinuousOn.integrableOn_compact isCompact_stdSimplex2
    intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    have hμ₃ : 0 ≤ 1 - p.1 - p.2 := by linarith [hp.2.2]
    have hW₀ : 0 ≤ s * W₀ p.1 p.2 (1 - p.1 - p.2) :=
      mul_nonneg hs₀ (W₀_nonneg hp.1 hp.2.1 hμ₃)
    have hpos :
        2 * √(κ ^ 2 + s * (p.1 * p.2 + p.2 * (1 - p.1 - p.2) + (1 - p.1 - p.2) * p.1)) ≠ 0 := by
      rw [← W₀_def]
      positivity
    dsimp only [g]
    simp_rw [W₀_def]
    fun_prop (disch := exact hpos)
  have hF₁_int : IntegrableOn (fun p : ℝ × ℝ ↦ F₁ p.1 p.2 (1 - p.1 - p.2)) stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by dsimp only [F₁]; fun_prop)
  have hF₂_int : IntegrableOn (fun p : ℝ × ℝ ↦ F₂ p.1 p.2 (1 - p.1 - p.2)) stdSimplex2 :=
    hg_int.mul_continuousOn (by fun_prop) isCompact_stdSimplex2
  have hF₃_int : IntegrableOn (fun p : ℝ × ℝ ↦ F₃ p.1 p.2 (1 - p.1 - p.2)) stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by dsimp only [F₃]; fun_prop)
  have hFrhs_int : IntegrableOn (fun p : ℝ × ℝ ↦ F_rhs p.1 p.2 (1 - p.1 - p.2)) stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by dsimp only [F_rhs]; fun_prop)
  have hmono := baryExpect_mono ((hF₁_int.add hF₂_int).sub hF₃_int) hFrhs_int h_ptwise
  rw [baryExpect_sub (hF₁_int.add hF₂_int) hF₃_int, baryExpect_add hF₁_int hF₂_int] at hmono
  have hlin : baryExpect F₂ = 0 := by
    dsimp [F₂]
    rw [hs_eq]
    refine baryExpect_symm_mul_W_face_sub ?_
    simpa [hs_eq] using hg_int
  have hvar : baryExpect F₃ ≤ τ ^ 2 / (2160 * κ ^ 3) := by
    have hrew :
        baryExpect F₃ =
          (1 / (8 * κ ^ 3)) *
            baryExpect (fun μ₁ μ₂ μ₃ ↦
              (wFace a₁ a₂ a₃ μ₁ μ₂ μ₃ - s * W₀ μ₁ μ₂ μ₃) ^ 2) := by
      rw [← baryExpect_const_mul]
      refine baryExpect_congr fun p _ ↦ ?_
      dsimp [F₃]
      ring
    rw [hrew]
    have hsq := baryExpect_W_face_sub_sq_le ha₁ ha₂ ha₃
    dsimp only at hsq
    calc
      (1 / (8 * κ ^ 3)) *
          baryExpect (fun μ₁ μ₂ μ₃ ↦ (wFace a₁ a₂ a₃ μ₁ μ₂ μ₃ - s * W₀ μ₁ μ₂ μ₃) ^ 2)
          ≤ (1 / (8 * κ ^ 3)) * (τ ^ 2 / 270) := by gcongr
      _ = τ ^ 2 / (2160 * κ ^ 3) := by ring
  linarith

/-- Concavity upper bound `𝔼[f(kappaS, s W₀)] ≤ √(0.8² + 1 / 4) - 0.8`. -/
theorem baryExpect_faceHeight_s_W₀_le {R s : ℝ} (hR : 0.609 ≤ R) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight (kappaS R s) (s * W₀ μ₁ μ₂ μ₃)) ≤
      √(0.8 ^ 2 + 1 / 4) - 0.8 := by
  have hκ : 0.8 < kappaS R s := κ_s_gt_point_eight hR hs₁
  have hF_int :
      IntegrableOn (fun p : ℝ × ℝ ↦ faceHeight (kappaS R s) (s * W₀ p.1 p.2 (1 - p.1 - p.2)))
        stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  have hG_int :
      IntegrableOn (fun p : ℝ × ℝ ↦ faceHeight 0.8 (s * W₀ p.1 p.2 (1 - p.1 - p.2)))
        stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  have h1 :
      baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight (kappaS R s) (s * W₀ μ₁ μ₂ μ₃)) ≤
        baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight 0.8 (s * W₀ μ₁ μ₂ μ₃)) := by
    refine baryExpect_mono hF_int hG_int fun p hp ↦ ?_
    have hμ₃ : 0 ≤ 1 - p.1 - p.2 := by linarith [hp.2.2]
    exact faceHeight_antitone_kappa (by norm_num) hκ.le
      (mul_nonneg hs₀ (W₀_nonneg hp.1 hp.2.1 hμ₃))
  have hconc : ConcaveOn ℝ (Ici 0) (faceHeight 0.8) := concaveOn_faceHeight (by norm_num)
  have hcont : ContinuousOn (faceHeight 0.8) (Ici 0) := (continuous_faceHeight 0.8).continuousOn
  have hW_int : IntegrableOn (fun p : ℝ × ℝ ↦ s * W₀ p.1 p.2 (1 - p.1 - p.2)) stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  have hvol0 : volume stdSimplex2 ≠ 0 := by
    intro h0
    have hr := volume_stdSimplex2_real
    rw [measureReal_def, h0] at hr
    norm_num at hr
  have hmem : ∀ᵐ p ∂(volume.restrict stdSimplex2),
      s * W₀ p.1 p.2 (1 - p.1 - p.2) ∈ Ici (0 : ℝ) := by
    refine (ae_restrict_iff' measurableSet_stdSimplex2).mpr ?_
    filter_upwards with p hp
    exact mul_nonneg hs₀ (W₀_nonneg hp.1 hp.2.1 (by linarith [hp.2.2]))
  have hjensen := hconc.le_map_set_average hcont isClosed_Ici hvol0 volume_stdSimplex2_ne_top
    hmem hW_int hG_int
  have h_lhs :
      (⨍ p in stdSimplex2, faceHeight 0.8 (s * W₀ p.1 p.2 (1 - p.1 - p.2))) =
        baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight 0.8 (s * W₀ μ₁ μ₂ μ₃)) := by
    simpa [Function.comp] using
      (baryExpect_eq_setAverage (fun μ₁ μ₂ μ₃ ↦ faceHeight 0.8 (s * W₀ μ₁ μ₂ μ₃))).symm
  have h_rhs :
      (⨍ p in stdSimplex2, s * W₀ p.1 p.2 (1 - p.1 - p.2)) = s / 4 := by
    rw [← baryExpect_eq_setAverage (fun μ₁ μ₂ μ₃ ↦ s * W₀ μ₁ μ₂ μ₃),
      baryExpect_const_mul, baryExpect_W₀]
    ring
  rw [h_lhs, h_rhs] at hjensen
  have hmono_s : faceHeight 0.8 (s / 4) ≤ faceHeight 0.8 (1 / 4) :=
    faceHeight_mono_W (by linarith) (by linarith)
  rw [faceHeight_def] at hmono_s
  exact h1.trans (hjensen.trans hmono_s)

/-- Face anisotropy lower bound `\eqref{eq:faceanisotropy}`:
`A * 𝔼[f(kappaS, W)] ≥ A₀ s 𝔼[f(kappaS, s W₀)] - 0.0154 τ²`. -/
theorem face_anisotropy {R a₁ a₂ a₃ : ℝ} (hR : 0.609 ≤ R) (ha₁₀ : 0 ≤ a₁) (ha₂₀ : 0 ≤ a₂)
    (ha₃₀ : 0 ≤ a₃) (ha₁ : a₁ ≤ 1) (ha₂ : a₂ ≤ 1) (ha₃ : a₃ ≤ 1)
    (hτ : 3 - (a₁ + a₂ + a₃) ≤ 0.06) :
    let τ := 3 - (a₁ + a₂ + a₃)
    let s := 1 - τ / 3
    A₀ * s * baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight (kappaS R s) (s * W₀ μ₁ μ₂ μ₃)) -
        0.0154 * τ ^ 2 ≤
      faceArea a₁ a₂ a₃ *
        baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight (kappaS R s) (wFace a₁ a₂ a₃ μ₁ μ₂ μ₃)) := by
  dsimp only
  set τ := 3 - (a₁ + a₂ + a₃)
  set s := 1 - τ / 3
  set E₀ := baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight (kappaS R s) (s * W₀ μ₁ μ₂ μ₃))
  have hs_eq : s = (a₁ + a₂ + a₃) / 3 := by dsimp [s, τ]; ring
  have hs₀ : 0 ≤ s := by rw [hs_eq]; linarith
  have hs₁ : s ≤ 1 := by rw [hs_eq]; linarith
  have hκ : 0.8 < kappaS R s := κ_s_gt_point_eight hR hs₁
  have hκ_pos : 0 < kappaS R s := by linarith
  have hE_nn : 0 ≤ E₀ := by
    refine baryExpect_nonneg fun p hp ↦ ?_
    exact faceHeight_nonneg (mul_nonneg hs₀ (W₀_nonneg hp.1 hp.2.1 (by linarith [hp.2.2])))
  have hE_le : E₀ ≤ 0.15 := by
    have h1 := baryExpect_faceHeight_s_W₀_le hR hs₀ hs₁
    have h2 : √((0.8 : ℝ) ^ 2 + 1 / 4) < 0.95 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith
  have hArea := faceArea_bounds ha₁ ha₂ ha₃ hτ
  dsimp only at hArea
  have hExp := baryExpect_faceHeight_ge hR ha₁₀ ha₂₀ ha₃₀ ha₁ ha₂ ha₃
  dsimp only at hExp
  have hA_nn : 0 ≤ faceArea a₁ a₂ a₃ := faceArea_nonneg a₁ a₂ a₃
  have h1 :
      faceArea a₁ a₂ a₃ * (E₀ - τ ^ 2 / (2160 * kappaS R s ^ 3)) ≤
        faceArea a₁ a₂ a₃ *
          baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight (kappaS R s) (wFace a₁ a₂ a₃ μ₁ μ₂ μ₃)) :=
    mul_le_mul_of_nonneg_left hExp hA_nn
  have h2 : (A₀ * s - (1 / 10) * τ ^ 2) * E₀ ≤ faceArea a₁ a₂ a₃ * E₀ :=
    mul_le_mul_of_nonneg_right hArea.1 hE_nn
  have h3 : (1 / 10 : ℝ) * E₀ * τ ^ 2 ≤ 0.015 * τ ^ 2 := by
    have hτ2 : 0 ≤ τ ^ 2 := sq_nonneg _
    nlinarith
  have hA₀_lt : A₀ < 1.74 / 4 := by
    rw [A₀_def]
    have hsqrt3 : √3 < 1.74 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith
  have h4 : faceArea a₁ a₂ a₃ * (τ ^ 2 / (2160 * kappaS R s ^ 3)) ≤ 0.0004 * τ ^ 2 := by
    have hτ2 : 0 ≤ τ ^ 2 := sq_nonneg _
    have hκ3 : (0.8 : ℝ) ^ 3 ≤ kappaS R s ^ 3 := by gcongr
    have hAs : faceArea a₁ a₂ a₃ ≤ A₀ := le_trans hArea.2 (mul_le_of_le_one_right A₀_pos.le hs₁)
    have hnum : faceArea a₁ a₂ a₃ ≤ 1.74 / 4 := le_trans hAs hA₀_lt.le
    have hconst : (1.74 / 4 : ℝ) / (2160 * 0.8 ^ 3) ≤ 0.0004 := by norm_num
    calc
      faceArea a₁ a₂ a₃ * (τ ^ 2 / (2160 * kappaS R s ^ 3))
          ≤ (1.74 / 4) * (τ ^ 2 / (2160 * (0.8 : ℝ) ^ 3)) := by gcongr
      _ = ((1.74 / 4 : ℝ) / (2160 * 0.8 ^ 3)) * τ ^ 2 := by ring
      _ ≤ 0.0004 * τ ^ 2 := mul_le_mul_of_nonneg_right hconst hτ2
  linarith

/-- Convexity of `s ↦ s f(R + √(R² - s / 3), s w)` on `[0.94, 1]` for `R ≥ 0.609` and
`w ∈ [0, 1 / 3]`. -/
theorem convexOn_s_mul_faceHeight {R w : ℝ} (hR : 0.609 ≤ R) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1 / 3) :
    ConvexOn ℝ (Icc (0.94 : ℝ) 1) (fun s ↦ s * faceHeight (kappaS R s) (s * w)) := by
  let u : ℝ → ℝ := fun s ↦ √(R ^ 2 - s / 3)
  let κ : ℝ → ℝ := fun s ↦ R + u s
  let κ' : ℝ → ℝ := fun s ↦ -1 / (6 * u s)
  let κ'' : ℝ → ℝ := fun s ↦ -1 / (36 * u s ^ 3)
  let g : ℝ → ℝ := fun s ↦ faceHeight (κ s) (s * w)
  let g' : ℝ → ℝ := fun s ↦ (w / 2 - κ' s * g s) / (g s + κ s)
  let g'' : ℝ → ℝ := fun s ↦ (-(g' s) ^ 2 - 2 * κ' s * g' s - κ'' s * g s) / (g s + κ s)
  let H : ℝ → ℝ := fun s ↦ s * g s
  let H' : ℝ → ℝ := fun s ↦ g s + s * g' s
  let H'' : ℝ → ℝ := fun s ↦ 2 * g' s + s * g'' s
  have hu_pos : ∀ s ∈ Icc (0.94 : ℝ) 1, 0 < u s := fun s hs ↦
    Real.sqrt_pos.mpr (by nlinarith [hs.2])
  have hκ_pos : ∀ s ∈ Icc (0.94 : ℝ) 1, 0 < κ s := fun s hs ↦ by
    have := hu_pos s hs; dsimp [κ]; linarith
  have hg_nn : ∀ s ∈ Icc (0.94 : ℝ) 1, 0 ≤ g s := fun s hs ↦
    faceHeight_nonneg (mul_nonneg (by linarith [hs.1]) hw₀)
  have hgk_pos : ∀ s ∈ Icc (0.94 : ℝ) 1, 0 < g s + κ s := fun s hs ↦
    by linarith [hg_nn s hs, hκ_pos s hs]
  have hu_deriv : ∀ s ∈ Ioo (0.94 : ℝ) 1, HasDerivAt u (κ' s) s := by
    intro s hs
    have hrad : R ^ 2 - s / 3 ≠ 0 := by nlinarith [hs.2]
    have hd : HasDerivAt (fun t ↦ R ^ 2 - t / 3) (-1 / 3) s := by
      convert ((hasDerivAt_id' s).div_const 3).const_sub (R ^ 2) using 1
      ring
    convert hd.sqrt hrad using 1
    simp only [u, κ']
    ring
  have hκ_deriv : ∀ s ∈ Ioo (0.94 : ℝ) 1, HasDerivAt κ (κ' s) s := by
    intro s hs
    simpa [κ] using (hu_deriv s hs).const_add R
  have hκ'_deriv : ∀ s ∈ Ioo (0.94 : ℝ) 1, HasDerivAt κ' (κ'' s) s := by
    intro s hs
    have hu0 : u s ≠ 0 := (hu_pos s (Ioo_subset_Icc_self hs)).ne'
    have hinv := (hu_deriv s hs).inv hu0
    have hc : (fun t ↦ (-1 / 6 : ℝ) * (u t)⁻¹) = κ' := by
      ext t; simp [κ']; ring
    rw [← hc]
    convert hinv.const_mul (-1 / 6 : ℝ) using 1
    simp only [κ', κ'']
    field_simp
    ring
  have hg_deriv : ∀ s ∈ Ioo (0.94 : ℝ) 1, HasDerivAt g (g' s) s := by
    intro s hs
    have hs_mem := Ioo_subset_Icc_self hs
    have hκp := hκ_pos s hs_mem
    have hsq_pos : 0 < κ s ^ 2 + s * w := by nlinarith [hs.1]
    have hrad : HasDerivAt (fun t ↦ κ t ^ 2 + t * w) (2 * κ s * κ' s + w) s := by
      have h1 := (hκ_deriv s hs).pow 2
      have h2 : HasDerivAt (fun t ↦ t * w) w s := by
        simpa using (hasDerivAt_id s).mul_const w
      convert h1.add h2 using 1
      ring
    have hsqrt_eq : √(κ s ^ 2 + s * w) = g s + κ s := by
      simp [g, faceHeight_def]
    have hsub := (hrad.sqrt hsq_pos.ne').sub (hκ_deriv s hs)
    have hfun : ((fun y ↦ √(κ y ^ 2 + y * w)) - κ) = g := by
      ext t; simp [g, faceHeight_def]
    rw [hfun] at hsub
    convert hsub using 1
    rw [hsqrt_eq]
    have hden : g s + κ s ≠ 0 := (hgk_pos s hs_mem).ne'
    simp only [g']
    field_simp
    ring
  have hg'_deriv : ∀ s ∈ Ioo (0.94 : ℝ) 1, HasDerivAt g' (g'' s) s := by
    intro s hs
    have hs_mem := Ioo_subset_Icc_self hs
    have hden : g s + κ s ≠ 0 := (hgk_pos s hs_mem).ne'
    have hnum :
        HasDerivAt (fun t ↦ w / 2 - κ' t * g t) (-(κ'' s * g s + κ' s * g' s)) s := by
      have hmul := (hκ'_deriv s hs).mul (hg_deriv s hs)
      convert hmul.const_sub (w / 2) using 1
    have hden_d : HasDerivAt (fun t ↦ g t + κ t) (g' s + κ' s) s :=
      (hg_deriv s hs).add (hκ_deriv s hs)
    convert hnum.div hden_d hden using 1
    have hid : w / 2 - κ' s * g s = g' s * (g s + κ s) := by
      simp only [g']
      field_simp
    simp only [g'']
    rw [hid]
    field_simp
    ring
  have hH_cont : ContinuousOn H (Icc (0.94 : ℝ) 1) := by
    have hfe : H = fun s ↦ s * (√((R + √(R ^ 2 - s / 3)) ^ 2 + s * w) - (R + √(R ^ 2 - s / 3))) :=
      funext fun s ↦ by dsimp [H, g, κ, u]; rw [faceHeight_def]
    rw [hfe]
    fun_prop
  have hH_deriv :
      ∀ s ∈ interior (Icc (0.94 : ℝ) 1),
        HasDerivWithinAt H (H' s) (interior (Icc 0.94 1)) s := by
    intro s hs
    rw [interior_Icc] at hs
    exact (((hasDerivAt_id s).mul (hg_deriv s hs)).congr_deriv (by simp [H'])).hasDerivWithinAt
  have hH'_deriv :
      ∀ s ∈ interior (Icc (0.94 : ℝ) 1),
        HasDerivWithinAt H' (H'' s) (interior (Icc 0.94 1)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hd := (hg_deriv s hs).add ((hasDerivAt_id' s).mul (hg'_deriv s hs))
    convert hd.hasDerivWithinAt using 1
    simp only [H'']
    ring
  have hH''_nn : ∀ s ∈ interior (Icc (0.94 : ℝ) 1), 0 ≤ H'' s := by
    intro s hs
    rw [interior_Icc] at hs
    have hs_mem := Ioo_subset_Icc_self hs
    have hus := hu_pos s hs_mem
    have hκs := hκ_pos s hs_mem
    have hgs := hg_nn s hs_mem
    have hgks := hgk_pos s hs_mem
    have hκ'_neg : κ' s < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    have hκ''_neg : κ'' s < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    have hg'_nn : 0 ≤ g' s := by
      dsimp [g']
      have hnum : 0 ≤ w / 2 - κ' s * g s := by nlinarith
      exact div_nonneg hnum hgks.le
    have hg'_le : g' s ≤ -κ' s := by
      dsimp [g']
      rw [div_le_iff₀ hgks]
      have h1 : w / 2 ≤ -κ' s * κ s := by
        have hkw : 3 * w * u s ≤ κ s := by
          have : 3 * w ≤ 1 := by linarith
          calc
            3 * w * u s ≤ 1 * u s := mul_le_mul_of_nonneg_right this hus.le
            _ ≤ R + u s := by linarith
        have heq : -κ' s * κ s = κ s / (6 * u s) := by simp [κ']; ring
        rw [heq, le_div_iff₀ (by positivity)]
        linarith
      linarith
    have hg''_nn : 0 ≤ g'' s := by
      dsimp [g'']
      have h1 : 0 ≤ -(g' s) ^ 2 - 2 * κ' s * g' s := by nlinarith
      have h2 : 0 ≤ -(κ'' s * g s) := by nlinarith
      exact div_nonneg (by linarith) hgks.le
    dsimp [H'']
    nlinarith [hs.1]
  have hconv := convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (0.94 : ℝ) 1) hH_cont hH_deriv
    hH'_deriv hH''_nn
  simpa only [H, g, κ, u, κ_s_def] using hconv

/-- Average squared-length parameter `sBar = 1 - D / 6`. -/
noncomputable def sBar (D : ℝ) : ℝ :=
  1 - D / 6

theorem s_bar_def (D : ℝ) : sBar D = 1 - D / 6 :=
  rfl

/-- Jensen symmetrization over the four faces `\eqref{eq:facesfirst}` in terms of face deficits. -/
theorem faces_first_of_face_deficits {R D : ℝ} {τ : Fin 4 → ℝ} (hR : 0.609 ≤ R)
    (hτ₀ : ∀ i, 0 ≤ τ i) (hτ_le : ∀ i, τ i ≤ 0.06) (hsum : ∑ i, τ i = 2 * D)
    (hsq : ∑ i, τ i ^ 2 ≤ 2 * D ^ 2) :
    let s : Fin 4 → ℝ := fun i ↦ 1 - τ i / 3
    4 * A₀ * sBar D *
          baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight (kappaS R (sBar D)) (sBar D * W₀ μ₁ μ₂ μ₃)) -
        0.031 * D ^ 2 ≤
      ∑ i, (A₀ * s i *
        baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight (kappaS R (s i)) (s i * W₀ μ₁ μ₂ μ₃)) -
          0.0154 * τ i ^ 2) := by
  dsimp only
  set s : Fin 4 → ℝ := fun i ↦ 1 - τ i / 3
  have hs_mem : ∀ i : Fin 4, s i ∈ Icc (0.94 : ℝ) 1 := by
    intro i
    have h1 := hτ₀ i
    have h2 := hτ_le i
    dsimp [s]
    exact ⟨by linarith, by linarith⟩
  have hs_avg : ∑ i : Fin 4, (1 / 4 : ℝ) • s i = sBar D := by
    rw [Fin.sum_univ_four]
    rw [Fin.sum_univ_four] at hsum
    dsimp [s]
    rw [s_bar_def]
    linarith
  have hjensen_pt : ∀ p ∈ stdSimplex2,
      sBar D * faceHeight (kappaS R (sBar D)) (sBar D * W₀ p.1 p.2 (1 - p.1 - p.2)) ≤
        ∑ i : Fin 4,
          (1 / 4 : ℝ) * (s i * faceHeight (kappaS R (s i)) (s i * W₀ p.1 p.2 (1 - p.1 - p.2))) := by
    intro p hp
    have hw₀ : 0 ≤ W₀ p.1 p.2 (1 - p.1 - p.2) := W₀_nonneg hp.1 hp.2.1 (by linarith [hp.2.2])
    have hw₁ : W₀ p.1 p.2 (1 - p.1 - p.2) ≤ 1 / 3 := W₀_le_one_third (by ring)
    have hconv := convexOn_s_mul_faceHeight hR hw₀ hw₁
    have hmap := hconv.map_sum_le (t := Finset.univ) (w := fun _ : Fin 4 ↦ (1 / 4 : ℝ))
      (p := s) (fun _ _ ↦ by norm_num) (by norm_num) (fun i _ ↦ hs_mem i)
    rw [hs_avg] at hmap
    simpa only [smul_eq_mul] using hmap
  have h_int_bar :
      IntegrableOn
        (fun p : ℝ × ℝ ↦
          sBar D * faceHeight (kappaS R (sBar D)) (sBar D * W₀ p.1 p.2 (1 - p.1 - p.2)))
        stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  have h_int_face : ∀ i : Fin 4,
      IntegrableOn
        (fun p : ℝ × ℝ ↦
          (1 / 4 : ℝ) * (s i * faceHeight (kappaS R (s i)) (s i * W₀ p.1 p.2 (1 - p.1 - p.2))))
        stdSimplex2 := fun i ↦
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  have h_int_sum :
      IntegrableOn
        (fun p : ℝ × ℝ ↦
          ∑ i : Fin 4,
            (1 / 4 : ℝ) * (s i * faceHeight (kappaS R (s i)) (s i * W₀ p.1 p.2 (1 - p.1 - p.2))))
        stdSimplex2 :=
    integrable_finsetSum Finset.univ (fun i _ ↦ h_int_face i)
  have hmono := baryExpect_mono (F := fun μ₁ μ₂ μ₃ ↦
      sBar D * faceHeight (kappaS R (sBar D)) (sBar D * W₀ μ₁ μ₂ μ₃))
    (G := fun μ₁ μ₂ μ₃ ↦ ∑ i : Fin 4,
      (1 / 4 : ℝ) * (s i * faceHeight (kappaS R (s i)) (s i * W₀ μ₁ μ₂ μ₃)))
    h_int_bar h_int_sum hjensen_pt
  rw [baryExpect_const_mul] at hmono
  rw [baryExpect_finset_sum Finset.univ _ (fun i _ ↦ h_int_face i)] at hmono
  have hterm : ∀ i : Fin 4,
      baryExpect (fun μ₁ μ₂ μ₃ ↦
        (1 / 4 : ℝ) * (s i * faceHeight (kappaS R (s i)) (s i * W₀ μ₁ μ₂ μ₃))) =
        (1 / 4 : ℝ) * (s i * baryExpect (fun μ₁ μ₂ μ₃ ↦
          faceHeight (kappaS R (s i)) (s i * W₀ μ₁ μ₂ μ₃))) := by
    intro i
    rw [baryExpect_const_mul, baryExpect_const_mul]
  simp_rw [hterm] at hmono
  have hA_mul :
      4 * A₀ * (sBar D *
          baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight (kappaS R (sBar D)) (sBar D * W₀ μ₁ μ₂ μ₃))) ≤
        4 * A₀ * ∑ i : Fin 4,
          (1 / 4 : ℝ) * (s i * baryExpect (fun μ₁ μ₂ μ₃ ↦
            faceHeight (kappaS R (s i)) (s i * W₀ μ₁ μ₂ μ₃))) :=
    mul_le_mul_of_nonneg_left hmono (by linarith [A₀_pos])
  have h_lhs_eq :
      4 * A₀ * (sBar D *
          baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight (kappaS R (sBar D)) (sBar D * W₀ μ₁ μ₂ μ₃))) =
        4 * A₀ * sBar D *
          baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight (kappaS R (sBar D)) (sBar D * W₀ μ₁ μ₂ μ₃)) := by
    ring
  have h_rhs_eq :
      4 * A₀ * ∑ i : Fin 4,
          (1 / 4 : ℝ) * (s i * baryExpect (fun μ₁ μ₂ μ₃ ↦
            faceHeight (kappaS R (s i)) (s i * W₀ μ₁ μ₂ μ₃))) =
        ∑ i : Fin 4, A₀ * s i *
          baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight (kappaS R (s i)) (s i * W₀ μ₁ μ₂ μ₃)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h_lhs_eq, h_rhs_eq] at hA_mul
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
  nlinarith

private lemma face_anisotropy_face_term {R d1 d2 d3 τ : ℝ} (hR : 0.609 ≤ R)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) (hτ_le : τ ≤ 0.06)
    (hτ_eq : τ = d1 + d2 + d3) :
    A₀ * (1 - τ / 3) *
        baryExpect (fun μ₁ μ₂ μ₃ ↦
          faceHeight (kappaS R (1 - τ / 3)) ((1 - τ / 3) * W₀ μ₁ μ₂ μ₃)) -
        0.0154 * τ ^ 2 ≤
      faceArea (1 - d1) (1 - d2) (1 - d3) *
        baryExpect (fun μ₁ μ₂ μ₃ ↦
          faceHeight (kappaS R (((1 - d1) + (1 - d2) + (1 - d3)) / 3))
            (wFace (1 - d1) (1 - d2) (1 - d3) μ₁ μ₂ μ₃)) := by
  have ha := face_anisotropy hR (by linarith : 0 ≤ 1 - d1) (by linarith : 0 ≤ 1 - d2)
    (by linarith : 0 ≤ 1 - d3) (by linarith) (by linarith) (by linarith) (by linarith)
  dsimp only at ha
  have hτ_rew : 3 - ((1 - d1) + (1 - d2) + (1 - d3)) = τ := by linarith
  have hs_rew : 1 - τ / 3 = ((1 - d1) + (1 - d2) + (1 - d3)) / 3 := by linarith
  rw [hτ_rew] at ha
  rwa [← hs_rew]

/-- Face-sum lower bound `\eqref{eq:facesfirst}` from the six nonnegative squared-edge deficits
of a tetrahedron with total deficit `D ≤ 0.06`. -/
theorem faces_first_of_edge_deficits {R δ₀₁ δ₀₂ δ₀₃ δ₁₂ δ₁₃ δ₂₃ : ℝ} (hR : 0.609 ≤ R)
    (h01 : 0 ≤ δ₀₁) (h02 : 0 ≤ δ₀₂) (h03 : 0 ≤ δ₀₃) (h12 : 0 ≤ δ₁₂) (h13 : 0 ≤ δ₁₃)
    (h23 : 0 ≤ δ₂₃) (hD : δ₀₁ + δ₀₂ + δ₀₃ + δ₁₂ + δ₁₃ + δ₂₃ ≤ 0.06) :
    let D := δ₀₁ + δ₀₂ + δ₀₃ + δ₁₂ + δ₁₃ + δ₂₃
    let a0 : ℝ × ℝ × ℝ := (1 - δ₁₂, 1 - δ₁₃, 1 - δ₂₃)
    let a1 : ℝ × ℝ × ℝ := (1 - δ₀₂, 1 - δ₀₃, 1 - δ₂₃)
    let a2 : ℝ × ℝ × ℝ := (1 - δ₀₁, 1 - δ₀₃, 1 - δ₁₃)
    let a3 : ℝ × ℝ × ℝ := (1 - δ₀₁, 1 - δ₀₂, 1 - δ₁₂)
    let faceVol : ℝ × ℝ × ℝ → ℝ := fun a ↦
      let s := (a.1 + a.2.1 + a.2.2) / 3
      faceArea a.1 a.2.1 a.2.2 *
        baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight (kappaS R s) (wFace a.1 a.2.1 a.2.2 μ₁ μ₂ μ₃))
    4 * A₀ * sBar D *
          baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight (kappaS R (sBar D)) (sBar D * W₀ μ₁ μ₂ μ₃)) -
        0.031 * D ^ 2 ≤
      faceVol a0 + faceVol a1 + faceVol a2 + faceVol a3 := by
  dsimp only
  set D := δ₀₁ + δ₀₂ + δ₀₃ + δ₁₂ + δ₁₃ + δ₂₃
  let τ : Fin 4 → ℝ := fun i ↦ match i with
    | 0 => δ₁₂ + δ₁₃ + δ₂₃
    | 1 => δ₀₂ + δ₀₃ + δ₂₃
    | 2 => δ₀₁ + δ₀₃ + δ₁₃
    | 3 => δ₀₁ + δ₀₂ + δ₁₂
  have hτ₀ : ∀ i, 0 ≤ τ i := fun i ↦ by fin_cases i <;> dsimp [τ] <;> linarith
  have hτ_le : ∀ i, τ i ≤ 0.06 := fun i ↦ by fin_cases i <;> dsimp [τ] <;> linarith
  have hτ_le_D : ∀ i, τ i ≤ D := fun i ↦ by fin_cases i <;> dsimp [τ] <;> linarith
  have hsum : ∑ i, τ i = 2 * D := by
    rw [Fin.sum_univ_four]
    dsimp [τ]
    ring
  have hsq : ∑ i, τ i ^ 2 ≤ 2 * D ^ 2 := by
    have hterm : ∀ i, τ i ^ 2 ≤ D * τ i := fun i ↦ by
      have h1 := hτ₀ i
      have h2 := hτ_le_D i
      nlinarith
    calc
      ∑ i, τ i ^ 2 ≤ ∑ i, D * τ i := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = D * ∑ i, τ i := by rw [← Finset.mul_sum]
      _ = 2 * D ^ 2 := by rw [hsum]; ring
  have hjen := faces_first_of_face_deficits hR hτ₀ hτ_le hsum hsq
  dsimp only at hjen
  rw [Fin.sum_univ_four] at hjen
  have hf0 := face_anisotropy_face_term hR h12 h13 h23 (hτ_le 0) rfl
  have hf1 := face_anisotropy_face_term hR h02 h03 h23 (hτ_le 1) rfl
  have hf2 := face_anisotropy_face_term hR h01 h03 h13 (hτ_le 2) rfl
  have hf3 := face_anisotropy_face_term hR h01 h02 h12 (hτ_le 3) rfl
  linarith

/-! ### Comparison with the regular face `\eqref{eq:facesfinal}` and 5-moment bound on `iReg` -/

/-- Regular face volume constant `iReg = A₀ 𝔼[√(2 / 3 + W₀) - √(2 / 3)]`. -/
noncomputable def iReg : ℝ :=
  A₀ * baryExpect (fun μ₁ μ₂ μ₃ ↦ √(2 / 3 + W₀ μ₁ μ₂ μ₃) - √(2 / 3))

theorem I_reg_def :
    iReg = A₀ * baryExpect (fun μ₁ μ₂ μ₃ ↦ √(2 / 3 + W₀ μ₁ μ₂ μ₃) - √(2 / 3)) :=
  rfl

/-- Rationalization estimate `0 ≤ κ_{sBar} - √(2 / 3) √sBar ≤ (4 √(2 / 3) / √sBar) |b|²`. -/
theorem kappa_s_bar_sub_bounds {R D b_sq : ℝ} (hR : 0.609 ≤ R) (hD : D ≤ 0.06) (hb₀ : 0 ≤ b_sq)
    (hR_sq : R ^ 2 = 3 / 8 * sBar D + b_sq) :
    let h₀ := √(2 / 3)
    0 ≤ kappaS R (sBar D) - h₀ * √(sBar D) ∧
      kappaS R (sBar D) - h₀ * √(sBar D) ≤ (4 * h₀ / √(sBar D)) * b_sq := by
  dsimp only
  set s := sBar D
  set h₀ := √(2 / 3)
  have hs_pos : 0 < s := by dsimp [s]; rw [s_bar_def]; linarith
  have hrt_s_pos : 0 < √s := Real.sqrt_pos.mpr hs_pos
  have hh₀_pos : 0 < h₀ := Real.sqrt_pos.mpr (by norm_num)
  have hh₀_sq : h₀ ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have h1_eq : √(3 / 8 * s) = 3 / 4 * h₀ * √s := by
    have hsq : (3 / 4 * h₀ * √s) ^ 2 = 3 / 8 * s := by
      calc
        (3 / 4 * h₀ * √s) ^ 2 = (9 / 16) * h₀ ^ 2 * √s ^ 2 := by ring
        _ = (9 / 16) * (2 / 3) * s := by rw [hh₀_sq, Real.sq_sqrt hs_pos.le]
        _ = 3 / 8 * s := by ring
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have h2_eq : √(3 / 8 * s - s / 3) = 1 / 4 * h₀ * √s := by
    have hsq : (1 / 4 * h₀ * √s) ^ 2 = 3 / 8 * s - s / 3 := by
      calc
        (1 / 4 * h₀ * √s) ^ 2 = (1 / 16) * h₀ ^ 2 * √s ^ 2 := by ring
        _ = (1 / 16) * (2 / 3) * s := by rw [hh₀_sq, Real.sq_sqrt hs_pos.le]
        _ = 3 / 8 * s - s / 3 := by ring
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hR_ge : √(3 / 8 * s) ≤ R := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ R)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrad_ge : √(3 / 8 * s - s / 3) ≤ √(R ^ 2 - s / 3) :=
    Real.sqrt_le_sqrt (by linarith)
  have hterm1 : R - √(3 / 8 * s) ≤ (h₀ / √s) * b_sq := by
    have hsum_ge : 3 / 2 * h₀ * √s ≤ R + √(3 / 8 * s) := by linarith
    have hsum_pos : 0 < 3 / 2 * h₀ * √s := by positivity
    have hmul : (R - √(3 / 8 * s)) * (R + √(3 / 8 * s)) = b_sq := by
      have hsq1 : √(3 / 8 * s) ^ 2 = 3 / 8 * s := Real.sq_sqrt (by positivity)
      linarith
    have hle : (R - √(3 / 8 * s)) * (3 / 2 * h₀ * √s) ≤ b_sq := by
      have := mul_le_mul_of_nonneg_left hsum_ge (sub_nonneg.mpr hR_ge)
      linarith
    have hinv : (h₀ / √s) * (3 / 2 * h₀ * √s) = 1 := by
      calc
        (h₀ / √s) * (3 / 2 * h₀ * √s) = 3 / 2 * h₀ ^ 2 * (√s / √s) := by ring
        _ = 3 / 2 * (2 / 3) * 1 := by rw [hh₀_sq, div_self hrt_s_pos.ne']
        _ = 1 := by ring
    calc
      R - √(3 / 8 * s)
          = (R - √(3 / 8 * s)) * ((h₀ / √s) * (3 / 2 * h₀ * √s)) := by rw [hinv, mul_one]
      _ = (h₀ / √s) * ((R - √(3 / 8 * s)) * (3 / 2 * h₀ * √s)) := by ring
      _ ≤ (h₀ / √s) * b_sq := mul_le_mul_of_nonneg_left hle (by positivity)
  have hterm2 : √(R ^ 2 - s / 3) - √(3 / 8 * s - s / 3) ≤ (3 * h₀ / √s) * b_sq := by
    have hsum_ge : 1 / 2 * h₀ * √s ≤ √(R ^ 2 - s / 3) + √(3 / 8 * s - s / 3) := by linarith
    have hmul : (√(R ^ 2 - s / 3) - √(3 / 8 * s - s / 3)) *
        (√(R ^ 2 - s / 3) + √(3 / 8 * s - s / 3)) = b_sq := by
      have h1 : √(R ^ 2 - s / 3) ^ 2 = R ^ 2 - s / 3 :=
        Real.sq_sqrt (by linarith [show 0 ≤ 3 / 8 * s - s / 3 by linarith])
      have h2 : √(3 / 8 * s - s / 3) ^ 2 = 3 / 8 * s - s / 3 := Real.sq_sqrt (by linarith)
      linarith
    have hle : (√(R ^ 2 - s / 3) - √(3 / 8 * s - s / 3)) * (1 / 2 * h₀ * √s) ≤ b_sq := by
      have := mul_le_mul_of_nonneg_left hsum_ge (sub_nonneg.mpr hrad_ge)
      linarith
    have hinv : (3 * h₀ / √s) * (1 / 2 * h₀ * √s) = 1 := by
      calc
        (3 * h₀ / √s) * (1 / 2 * h₀ * √s) = 3 / 2 * h₀ ^ 2 * (√s / √s) := by ring
        _ = 3 / 2 * (2 / 3) * 1 := by rw [hh₀_sq, div_self hrt_s_pos.ne']
        _ = 1 := by ring
    calc
      √(R ^ 2 - s / 3) - √(3 / 8 * s - s / 3)
          = (√(R ^ 2 - s / 3) - √(3 / 8 * s - s / 3)) *
              ((3 * h₀ / √s) * (1 / 2 * h₀ * √s)) := by rw [hinv, mul_one]
      _ = (3 * h₀ / √s) *
            ((√(R ^ 2 - s / 3) - √(3 / 8 * s - s / 3)) * (1 / 2 * h₀ * √s)) := by ring
      _ ≤ (3 * h₀ / √s) * b_sq := mul_le_mul_of_nonneg_left hle (by positivity)
  rw [κ_s_def]
  have hcomb :
      R + √(R ^ 2 - s / 3) - h₀ * √s =
        (R - √(3 / 8 * s)) + (√(R ^ 2 - s / 3) - √(3 / 8 * s - s / 3)) := by
    linarith
  rw [hcomb]
  refine ⟨by linarith, ?_⟩
  calc
    (R - √(3 / 8 * s)) + (√(R ^ 2 - s / 3) - √(3 / 8 * s - s / 3))
        ≤ (h₀ / √s) * b_sq + (3 * h₀ / √s) * b_sq := add_le_add hterm1 hterm2
    _ = 4 * h₀ / √s * b_sq := by ring

/-- Derivative of `κ ↦ faceHeight κ W` with bound `-f_κ(κ, W) ≤ W / (2 κ²)`. -/
theorem deriv_faceHeight_kappa {κ W : ℝ} (hκ : 0 < κ) (hW : 0 ≤ W) :
    HasDerivAt (fun x ↦ faceHeight x W) (κ / √(κ ^ 2 + W) - 1) κ ∧
      -(κ / √(κ ^ 2 + W) - 1) ≤ W / (2 * κ ^ 2) := by
  constructor
  · have hpos : κ ^ 2 + W ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x ↦ x ^ 2 + W) (2 * κ) κ := by
      convert (hasDerivAt_pow 2 κ).add_const W using 1
      ring
    have h2 : HasDerivAt (fun x ↦ √(x ^ 2 + W)) (κ / √(κ ^ 2 + W)) κ := by
      convert h1.sqrt hpos using 1
      ring
    have h3 := h2.sub (hasDerivAt_id κ)
    convert h3 using 1
    ext x
    exact (faceHeight_def x W).symm
  · have hrt_ge : κ ≤ √(κ ^ 2 + W) := Real.le_sqrt_of_sq_le (by linarith)
    have hrt_pos : 0 < √(κ ^ 2 + W) := by linarith
    have hden : 2 * κ ^ 2 ≤ (√(κ ^ 2 + W) + κ) * √(κ ^ 2 + W) := by nlinarith
    have hrat : faceHeight κ W = W / (√(κ ^ 2 + W) + κ) := faceHeight_rationalize hκ hW
    have hdiff : -(κ / √(κ ^ 2 + W) - 1) = faceHeight κ W / √(κ ^ 2 + W) := by
      rw [faceHeight_def]
      field_simp
      ring
    rw [hdiff, hrat, div_div]
    exact div_le_div_of_nonneg_left hW (by positivity) hden

/-- Pointwise comparison bound `f(κ₁, W) - f(κ₂, W) ≤ (κ₂ - κ₁) W / (2 κ₁²)` for
`0 < κ₁ ≤ κ₂` and `W ≥ 0`. -/
theorem faceHeight_sub_faceHeight_le {κ₁ κ₂ W : ℝ} (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) (hW : 0 ≤ W) :
    faceHeight κ₁ W - faceHeight κ₂ W ≤ (κ₂ - κ₁) * W / (2 * κ₁ ^ 2) := by
  have hκ₂ : 0 < κ₂ := lt_of_lt_of_le hκ₁ hκ
  have hrt₁_ge : κ₁ ≤ √(κ₁ ^ 2 + W) := Real.le_sqrt_of_sq_le (by linarith)
  have hrt₂_ge : κ₂ ≤ √(κ₂ ^ 2 + W) := Real.le_sqrt_of_sq_le (by linarith)
  have hsum_pos : 0 < √(κ₂ ^ 2 + W) + √(κ₁ ^ 2 + W) := by linarith
  have h1 : faceHeight κ₁ W ≤ W / (2 * κ₁) := by
    rw [faceHeight_rationalize hκ₁ hW]
    exact div_le_div_of_nonneg_left hW (by positivity) (by linarith)
  have h2 : faceHeight κ₂ W ≤ W / (2 * κ₁) := by
    rw [faceHeight_rationalize hκ₂ hW]
    exact div_le_div_of_nonneg_left hW (by positivity) (by linarith)
  have hid :
      (faceHeight κ₁ W - faceHeight κ₂ W) * (√(κ₂ ^ 2 + W) + √(κ₁ ^ 2 + W)) =
        (κ₂ - κ₁) * (faceHeight κ₁ W + faceHeight κ₂ W) := by
    rw [faceHeight_def, faceHeight_def]
    have hsq1 : √(κ₁ ^ 2 + W) ^ 2 = κ₁ ^ 2 + W := Real.sq_sqrt (by positivity)
    have hsq2 : √(κ₂ ^ 2 + W) ^ 2 = κ₂ ^ 2 + W := Real.sq_sqrt (by positivity)
    nlinarith [hsq1, hsq2]
  have hnum : faceHeight κ₁ W + faceHeight κ₂ W ≤ W / κ₁ := by
    calc
      faceHeight κ₁ W + faceHeight κ₂ W ≤ W / (2 * κ₁) + W / (2 * κ₁) := add_le_add h1 h2
      _ = W / κ₁ := by ring
  have hmul :
      (faceHeight κ₁ W - faceHeight κ₂ W) * (2 * κ₁) ≤
        (faceHeight κ₁ W - faceHeight κ₂ W) * (√(κ₂ ^ 2 + W) + √(κ₁ ^ 2 + W)) :=
    mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr (faceHeight_antitone_kappa hκ₁ hκ hW))
  have hbound : (faceHeight κ₁ W - faceHeight κ₂ W) * (2 * κ₁) ≤ (κ₂ - κ₁) * (W / κ₁) :=
    hmul.trans (hid ▸ mul_le_mul_of_nonneg_left hnum (sub_nonneg.mpr hκ))
  rw [le_div_iff₀ (by positivity)]
  calc
    (faceHeight κ₁ W - faceHeight κ₂ W) * (2 * κ₁ ^ 2)
        = ((faceHeight κ₁ W - faceHeight κ₂ W) * (2 * κ₁)) * κ₁ := by ring
    _ ≤ ((κ₂ - κ₁) * (W / κ₁)) * κ₁ := mul_le_mul_of_nonneg_right hbound hκ₁.le
    _ = (κ₂ - κ₁) * W := by field_simp

/-- Regular-face comparison bound:
`4 A₀ sBar 𝔼[f(κ_{sBar}, sBar W₀)] ≥ 4 iReg (1 - D / 6)^(3/2) - (3 √2 / 128) D²`. -/
theorem regular_face_comparison {R D b_sq : ℝ} (hR : 0.609 ≤ R) (hD₀ : 0 ≤ D) (hD : D ≤ 0.06)
    (hb₀ : 0 ≤ b_sq) (hb : b_sq ≤ D ^ 2 / 32) (hR_sq : R ^ 2 = 3 / 8 * sBar D + b_sq) :
    4 * iReg * (1 - D / 6) ^ (3 / 2 : ℝ) - (3 * √2 / 128) * D ^ 2 ≤
      4 * A₀ * sBar D *
        baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight (kappaS R (sBar D)) (sBar D * W₀ μ₁ μ₂ μ₃)) := by
  set s := sBar D
  set h₀ := √(2 / 3)
  set κ₁ := h₀ * √s
  set κ₂ := kappaS R s
  have hs_eq : s = 1 - D / 6 := s_bar_def D
  have hs_pos : 0 < s := by linarith
  have hs_le : s ≤ 1 := by linarith
  have hrt_s_pos : 0 < √s := Real.sqrt_pos.mpr hs_pos
  have hrt_s_le : √s ≤ 1 := Real.sqrt_le_one.mpr hs_le
  have hh₀_pos : 0 < h₀ := Real.sqrt_pos.mpr (by norm_num)
  have hh₀_sq : h₀ ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hκ₁_pos : 0 < κ₁ := by positivity
  have hkap := kappa_s_bar_sub_bounds hR hD hb₀ hR_sq
  dsimp only at hkap
  have hκ_le : κ₁ ≤ κ₂ := by linarith [hkap.1]
  have hpt : ∀ p ∈ stdSimplex2,
      √s * (√(2 / 3 + W₀ p.1 p.2 (1 - p.1 - p.2)) - h₀) -
          (κ₂ - κ₁) * (3 / 4 * W₀ p.1 p.2 (1 - p.1 - p.2)) ≤
        faceHeight κ₂ (s * W₀ p.1 p.2 (1 - p.1 - p.2)) := by
    intro p hp
    have hw₀ : 0 ≤ W₀ p.1 p.2 (1 - p.1 - p.2) := W₀_nonneg hp.1 hp.2.1 (by linarith [hp.2.2])
    have hsub := faceHeight_sub_faceHeight_le hκ₁_pos hκ_le (mul_nonneg hs_pos.le hw₀)
    have hscale :
        faceHeight κ₁ (s * W₀ p.1 p.2 (1 - p.1 - p.2)) =
          √s * (√(2 / 3 + W₀ p.1 p.2 (1 - p.1 - p.2)) - h₀) := by
      rw [faceHeight_def]
      have hsq : κ₁ ^ 2 + s * W₀ p.1 p.2 (1 - p.1 - p.2) =
          s * (2 / 3 + W₀ p.1 p.2 (1 - p.1 - p.2)) := by
        calc
          (h₀ * √s) ^ 2 + s * W₀ p.1 p.2 (1 - p.1 - p.2)
              = h₀ ^ 2 * √s ^ 2 + s * W₀ p.1 p.2 (1 - p.1 - p.2) := by ring
          _ = (2 / 3) * s + s * W₀ p.1 p.2 (1 - p.1 - p.2) := by
            rw [hh₀_sq, Real.sq_sqrt hs_pos.le]
          _ = s * (2 / 3 + W₀ p.1 p.2 (1 - p.1 - p.2)) := by ring
      rw [hsq, Real.sqrt_mul hs_pos.le]
      dsimp [κ₁]
      ring
    have hsimp :
        (κ₂ - κ₁) * (s * W₀ p.1 p.2 (1 - p.1 - p.2)) / (2 * κ₁ ^ 2) =
          (κ₂ - κ₁) * (3 / 4 * W₀ p.1 p.2 (1 - p.1 - p.2)) := by
      have hκ₁_sq : κ₁ ^ 2 = 2 / 3 * s := by
        dsimp [κ₁]
        rw [mul_pow, hh₀_sq, Real.sq_sqrt hs_pos.le]
      rw [hκ₁_sq]
      field_simp
      norm_num
    linarith
  have hi_reg :
      IntegrableOn (fun p : ℝ × ℝ ↦ √s * (√(2 / 3 + W₀ p.1 p.2 (1 - p.1 - p.2)) - h₀))
        stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  have hi_err :
      IntegrableOn (fun p : ℝ × ℝ ↦ (κ₂ - κ₁) * (3 / 4 * W₀ p.1 p.2 (1 - p.1 - p.2)))
        stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  have hi_rhs :
      IntegrableOn (fun p : ℝ × ℝ ↦ faceHeight κ₂ (s * W₀ p.1 p.2 (1 - p.1 - p.2)))
        stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  have hmono := baryExpect_mono (F := fun μ₁ μ₂ μ₃ ↦
      √s * (√(2 / 3 + W₀ μ₁ μ₂ μ₃) - h₀) - (κ₂ - κ₁) * (3 / 4 * W₀ μ₁ μ₂ μ₃))
    (G := fun μ₁ μ₂ μ₃ ↦ faceHeight κ₂ (s * W₀ μ₁ μ₂ μ₃))
    (hi_reg.sub hi_err) hi_rhs hpt
  rw [baryExpect_sub hi_reg hi_err, baryExpect_const_mul, baryExpect_const_mul,
    baryExpect_const_mul, baryExpect_W₀] at hmono
  have hmul :
      4 * A₀ * s *
          (√s * baryExpect (fun μ₁ μ₂ μ₃ ↦ √(2 / 3 + W₀ μ₁ μ₂ μ₃) - h₀) -
            (κ₂ - κ₁) * (3 / 4 * (1 / 4))) ≤
        4 * A₀ * s * baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight κ₂ (s * W₀ μ₁ μ₂ μ₃)) :=
    mul_le_mul_of_nonneg_left hmono (by positivity [A₀_pos])
  have hrpow : s * √s = (1 - D / 6) ^ (3 / 2 : ℝ) := by
    have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [← hs_eq, h32, Real.rpow_add hs_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  have hmain :
      4 * A₀ * s * (√s * baryExpect (fun μ₁ μ₂ μ₃ ↦ √(2 / 3 + W₀ μ₁ μ₂ μ₃) - h₀)) =
        4 * iReg * (1 - D / 6) ^ (3 / 2 : ℝ) := by
    rw [I_reg_def, ← hrpow]
    ring
  have herr :
      4 * A₀ * s * ((κ₂ - κ₁) * (3 / 4 * (1 / 4))) ≤ (3 * √2 / 128) * D ^ 2 := by
    have hrt_prod : √3 * h₀ = √2 := by
      dsimp [h₀]
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    have hkap_b : κ₂ - κ₁ ≤ (4 * h₀ / √s) * (D ^ 2 / 32) :=
      le_trans hkap.2 (mul_le_mul_of_nonneg_left hb (by positivity))
    have h1 :
        4 * A₀ * s * ((κ₂ - κ₁) * (3 / 4 * (1 / 4))) ≤
          4 * A₀ * s * (((4 * h₀ / √s) * (D ^ 2 / 32)) * (3 / 16)) := by
      gcongr
      · positivity [A₀_pos]
      · norm_num
    have h2 :
        4 * A₀ * s * (((4 * h₀ / √s) * (D ^ 2 / 32)) * (3 / 16)) =
          (3 * √2 / 128) * √s * D ^ 2 := by
      rw [A₀_def]
      have hs_rt : s / √s = √s := by
        rw [div_eq_iff hrt_s_pos.ne', Real.mul_self_sqrt hs_pos.le]
      calc
        4 * (√3 / 4) * s * (((4 * h₀ / √s) * (D ^ 2 / 32)) * (3 / 16))
            = (3 * (√3 * h₀) / 128) * (s / √s) * D ^ 2 := by ring
        _ = (3 * √2 / 128) * √s * D ^ 2 := by rw [hrt_prod, hs_rt]
    have h3 : (3 * √2 / 128) * √s * D ^ 2 ≤ (3 * √2 / 128) * D ^ 2 := by
      have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
      calc
        (3 * √2 / 128) * √s * D ^ 2 = ((3 * √2 / 128) * D ^ 2) * √s := by ring
        _ ≤ ((3 * √2 / 128) * D ^ 2) * 1 := mul_le_mul_of_nonneg_left hrt_s_le (by positivity)
        _ = (3 * √2 / 128) * D ^ 2 := by ring
    linarith
  linarith

private lemma faces_final_coeff_bound : 0.031 + 3 * √2 / 128 ≤ (0.065 : ℝ) := by
  have hrt2 : √2 < 0.034 * 128 / 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  linarith

/-- Final four-face lower bound `\eqref{eq:facesfinal}` in terms of face deficits. -/
theorem faces_final_of_face_deficits {R D b_sq : ℝ} {τ : Fin 4 → ℝ} (hR : 0.609 ≤ R)
    (hD₀ : 0 ≤ D) (hD : D ≤ 0.06) (hb₀ : 0 ≤ b_sq) (hb : b_sq ≤ D ^ 2 / 32)
    (hR_sq : R ^ 2 = 3 / 8 * sBar D + b_sq) (hτ₀ : ∀ i, 0 ≤ τ i) (hτ_le : ∀ i, τ i ≤ 0.06)
    (hsum : ∑ i, τ i = 2 * D) (hsq : ∑ i, τ i ^ 2 ≤ 2 * D ^ 2) :
    let s : Fin 4 → ℝ := fun i ↦ 1 - τ i / 3
    4 * iReg * (1 - D / 6) ^ (3 / 2 : ℝ) - 0.065 * D ^ 2 ≤
      ∑ i, (A₀ * s i *
        baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight (kappaS R (s i)) (s i * W₀ μ₁ μ₂ μ₃)) -
          0.0154 * τ i ^ 2) := by
  have h1 := faces_first_of_face_deficits hR hτ₀ hτ_le hsum hsq
  have h2 := regular_face_comparison hR hD₀ hD hb₀ hb hR_sq
  have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
  have h3 := mul_le_mul_of_nonneg_right faces_final_coeff_bound hD2
  linarith

/-- Final four-face lower bound `\eqref{eq:facesfinal}` from the six nonnegative squared-edge
deficits of a tetrahedron with total deficit `D ≤ 0.06`. -/
theorem faces_final_of_edge_deficits {R b_sq δ₀₁ δ₀₂ δ₀₃ δ₁₂ δ₁₃ δ₂₃ : ℝ} (hR : 0.609 ≤ R)
    (h01 : 0 ≤ δ₀₁) (h02 : 0 ≤ δ₀₂) (h03 : 0 ≤ δ₀₃) (h12 : 0 ≤ δ₁₂) (h13 : 0 ≤ δ₁₃)
    (h23 : 0 ≤ δ₂₃) (hD : δ₀₁ + δ₀₂ + δ₀₃ + δ₁₂ + δ₁₃ + δ₂₃ ≤ 0.06)
    (hb₀ : 0 ≤ b_sq) (hb : b_sq ≤ (δ₀₁ + δ₀₂ + δ₀₃ + δ₁₂ + δ₁₃ + δ₂₃) ^ 2 / 32)
    (hR_sq : R ^ 2 = 3 / 8 * sBar (δ₀₁ + δ₀₂ + δ₀₃ + δ₁₂ + δ₁₃ + δ₂₃) + b_sq) :
    let D := δ₀₁ + δ₀₂ + δ₀₃ + δ₁₂ + δ₁₃ + δ₂₃
    let a0 : ℝ × ℝ × ℝ := (1 - δ₁₂, 1 - δ₁₃, 1 - δ₂₃)
    let a1 : ℝ × ℝ × ℝ := (1 - δ₀₂, 1 - δ₀₃, 1 - δ₂₃)
    let a2 : ℝ × ℝ × ℝ := (1 - δ₀₁, 1 - δ₀₃, 1 - δ₁₃)
    let a3 : ℝ × ℝ × ℝ := (1 - δ₀₁, 1 - δ₀₂, 1 - δ₁₂)
    let faceVol : ℝ × ℝ × ℝ → ℝ := fun a ↦
      let s := (a.1 + a.2.1 + a.2.2) / 3
      faceArea a.1 a.2.1 a.2.2 *
        baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight (kappaS R s) (wFace a.1 a.2.1 a.2.2 μ₁ μ₂ μ₃))
    4 * iReg * (1 - D / 6) ^ (3 / 2 : ℝ) - 0.065 * D ^ 2 ≤
      faceVol a0 + faceVol a1 + faceVol a2 + faceVol a3 := by
  dsimp only
  set D := δ₀₁ + δ₀₂ + δ₀₃ + δ₁₂ + δ₁₃ + δ₂₃
  have h1 := faces_first_of_edge_deficits hR h01 h02 h03 h12 h13 h23 hD
  dsimp only at h1
  have hD₀ : 0 ≤ D := by dsimp [D]; linarith
  have h2 := regular_face_comparison hR hD₀ hD hb₀ hb hR_sq
  have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
  have h3 := mul_le_mul_of_nonneg_right faces_final_coeff_bound hD2
  linarith

/-! ### Five-moment binomial lower bound and numerical estimate `iReg > 151889 / 2500000` -/

/-- Binomial square-root coefficient `c_j = C(2 j, j) / (4^j (2 j - 1))`. -/
noncomputable def binomSqrtCoeff (j : ℕ) : ℝ :=
  (Nat.choose (2 * j) j : ℝ) / ((4 : ℝ) ^ j * (2 * (j : ℝ) - 1))

theorem binomSqrtCoeff_def (j : ℕ) :
    binomSqrtCoeff j = (Nat.choose (2 * j) j : ℝ) / ((4 : ℝ) ^ j * (2 * (j : ℝ) - 1)) :=
  rfl

private lemma binomSqrtCoeff_1 : binomSqrtCoeff 1 = 1 / 2 := by
  norm_num [binomSqrtCoeff, Nat.choose]

private lemma binomSqrtCoeff_2 : binomSqrtCoeff 2 = 1 / 8 := by
  norm_num [binomSqrtCoeff, Nat.choose]

private lemma binomSqrtCoeff_3 : binomSqrtCoeff 3 = 1 / 16 := by
  norm_num [binomSqrtCoeff, Nat.choose]

private lemma binomSqrtCoeff_4 : binomSqrtCoeff 4 = 5 / 128 := by
  norm_num [binomSqrtCoeff, Nat.choose]

private lemma binomSqrtCoeff_5 : binomSqrtCoeff 5 = 7 / 256 := by
  norm_num [binomSqrtCoeff, Nat.choose]

/-- Binomial lower bound `√(1 - Q) ≥ 1 - ∑_{j=1}^4 c_j Q^j - (3 / 2) c_5 Q^5` on `[0, 1 / 3]`. -/
theorem sqrt_one_sub_ge_binom5 {Q : ℝ} (hQ₀ : 0 ≤ Q) (hQ₁ : Q ≤ 1 / 3) :
    1 - ∑ j ∈ Finset.Icc 1 4, binomSqrtCoeff j * Q ^ j -
        (3 / 2) * binomSqrtCoeff 5 * Q ^ 5 ≤
      √(1 - Q) := by
  have hsum :
      ∑ j ∈ Finset.Icc 1 4, binomSqrtCoeff j * Q ^ j =
        1 / 2 * Q + 1 / 8 * Q ^ 2 + 1 / 16 * Q ^ 3 + 5 / 128 * Q ^ 4 := by
    have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
      binomSqrtCoeff_1, binomSqrtCoeff_2, binomSqrtCoeff_3, binomSqrtCoeff_4]
    ring
  rw [hsum, binomSqrtCoeff_5]
  let P : ℝ := 1 - (1 / 2 * Q + 1 / 8 * Q ^ 2 + 1 / 16 * Q ^ 3 + 5 / 128 * Q ^ 4) -
    3 / 2 * (7 / 256) * Q ^ 5
  have hP_nn : 0 ≤ P := by
    have hQ2 : Q ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by gcongr
    have hQ3 : Q ^ 3 ≤ (1 / 3 : ℝ) ^ 3 := by gcongr
    have hQ4 : Q ^ 4 ≤ (1 / 3 : ℝ) ^ 4 := by gcongr
    have hQ5 : Q ^ 5 ≤ (1 / 3 : ℝ) ^ 5 := by gcongr
    dsimp [P]
    linarith
  have hdiff :
      1 - Q - P ^ 2 =
        Q ^ 5 * (7 / 256 -
          (7 / 128 * Q + 31 / 2048 * Q ^ 2 + 109 / 16384 * Q ^ 3 +
            105 / 32768 * Q ^ 4 + 441 / 262144 * Q ^ 5)) := by
    dsimp [P]; ring
  have htail :
      7 / 128 * Q + 31 / 2048 * Q ^ 2 + 109 / 16384 * Q ^ 3 +
          105 / 32768 * Q ^ 4 + 441 / 262144 * Q ^ 5 ≤
        7 / 256 := by
    have hQ2 : Q ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by gcongr
    have hQ3 : Q ^ 3 ≤ (1 / 3 : ℝ) ^ 3 := by gcongr
    have hQ4 : Q ^ 4 ≤ (1 / 3 : ℝ) ^ 4 := by gcongr
    have hQ5 : Q ^ 5 ≤ (1 / 3 : ℝ) ^ 5 := by gcongr
    linarith
  have hsq_le : P ^ 2 ≤ 1 - Q := by
    have hQ5_nn : 0 ≤ Q ^ 5 := pow_nonneg hQ₀ 5
    have hrem_nn : 0 ≤ 1 - Q - P ^ 2 := by
      rw [hdiff]
      exact mul_nonneg hQ5_nn (sub_nonneg.mpr htail)
    linarith
  exact Real.le_sqrt_of_sq_le hsq_le

/-- Exact rational lower bound `1732050807 / 10^9 < √3`. -/
theorem sqrt_three_gt_rational : (1732050807 / 10 ^ 9 : ℝ) < √3 :=
  Real.lt_sqrt_of_sq_lt (by norm_num)

/-- Exact rational upper bound `√(2 / 3) < 816496581 / 10^9`. -/
theorem sqrt_two_thirds_lt_rational : √(2 / 3) < (816496581 / 10 ^ 9 : ℝ) :=
  Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)

/-- Five-moment lower bound on `iReg`. -/
theorem I_reg_ge_five_moment :
    (√3 / 4) *
        (1 - √(2 / 3) -
          ∑ j ∈ Finset.Icc 1 4,
            binomSqrtCoeff j * baryExpect (fun μ₁ μ₂ μ₃ ↦ (1 / 3 - W₀ μ₁ μ₂ μ₃) ^ j) -
          (3 / 2) * binomSqrtCoeff 5 *
            baryExpect (fun μ₁ μ₂ μ₃ ↦ (1 / 3 - W₀ μ₁ μ₂ μ₃) ^ 5)) ≤
      iReg := by
  have hpt : ∀ p ∈ stdSimplex2,
      (1 - √(2 / 3)) -
          ∑ j ∈ Finset.Icc 1 4, binomSqrtCoeff j * (1 / 3 - W₀ p.1 p.2 (1 - p.1 - p.2)) ^ j -
          (3 / 2) * binomSqrtCoeff 5 * (1 / 3 - W₀ p.1 p.2 (1 - p.1 - p.2)) ^ 5 ≤
        √(2 / 3 + W₀ p.1 p.2 (1 - p.1 - p.2)) - √(2 / 3) := by
    intro p hp
    have hw₀ : 0 ≤ W₀ p.1 p.2 (1 - p.1 - p.2) := W₀_nonneg hp.1 hp.2.1 (by linarith [hp.2.2])
    have hw₁ : W₀ p.1 p.2 (1 - p.1 - p.2) ≤ 1 / 3 := W₀_le_one_third (by ring)
    have hQ₀ : 0 ≤ 1 / 3 - W₀ p.1 p.2 (1 - p.1 - p.2) := by linarith
    have hQ₁ : 1 / 3 - W₀ p.1 p.2 (1 - p.1 - p.2) ≤ 1 / 3 := by linarith
    have hbin := sqrt_one_sub_ge_binom5 hQ₀ hQ₁
    have heq : 1 - (1 / 3 - W₀ p.1 p.2 (1 - p.1 - p.2)) = 2 / 3 + W₀ p.1 p.2 (1 - p.1 - p.2) := by
      ring
    rw [heq] at hbin
    linarith
  have hi_c : IntegrableOn (fun _ : ℝ × ℝ ↦ 1 - √(2 / 3)) stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  have hi_j : ∀ j ∈ Finset.Icc 1 4,
      IntegrableOn
        (fun p : ℝ × ℝ ↦ binomSqrtCoeff j * (1 / 3 - W₀ p.1 p.2 (1 - p.1 - p.2)) ^ j)
        stdSimplex2 := fun j _ ↦
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  have hi_sum :
      IntegrableOn
        (fun p : ℝ × ℝ ↦
          ∑ j ∈ Finset.Icc 1 4, binomSqrtCoeff j * (1 / 3 - W₀ p.1 p.2 (1 - p.1 - p.2)) ^ j)
        stdSimplex2 :=
    integrable_finsetSum (Finset.Icc 1 4) hi_j
  have hi_5 :
      IntegrableOn
        (fun p : ℝ × ℝ ↦ (3 / 2) * binomSqrtCoeff 5 * (1 / 3 - W₀ p.1 p.2 (1 - p.1 - p.2)) ^ 5)
        stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  have hi_rhs :
      IntegrableOn (fun p : ℝ × ℝ ↦ √(2 / 3 + W₀ p.1 p.2 (1 - p.1 - p.2)) - √(2 / 3))
        stdSimplex2 :=
    integrableOn_stdSimplex2_of_continuous (by fun_prop)
  have hmono := baryExpect_mono (F := fun μ₁ μ₂ μ₃ ↦
      (1 - √(2 / 3)) -
        ∑ j ∈ Finset.Icc 1 4, binomSqrtCoeff j * (1 / 3 - W₀ μ₁ μ₂ μ₃) ^ j -
        (3 / 2) * binomSqrtCoeff 5 * (1 / 3 - W₀ μ₁ μ₂ μ₃) ^ 5)
    (G := fun μ₁ μ₂ μ₃ ↦ √(2 / 3 + W₀ μ₁ μ₂ μ₃) - √(2 / 3))
    ((hi_c.sub hi_sum).sub hi_5) hi_rhs hpt
  rw [baryExpect_sub (hi_c.sub hi_sum) hi_5, baryExpect_sub hi_c hi_sum,
    baryExpect_const, baryExpect_finset_sum (Finset.Icc 1 4) _ hi_j,
    baryExpect_const_mul] at hmono
  have hterm : ∀ j ∈ Finset.Icc 1 4,
      baryExpect (fun μ₁ μ₂ μ₃ ↦ binomSqrtCoeff j * (1 / 3 - W₀ μ₁ μ₂ μ₃) ^ j) =
        binomSqrtCoeff j * baryExpect (fun μ₁ μ₂ μ₃ ↦ (1 / 3 - W₀ μ₁ μ₂ μ₃) ^ j) := by
    intro j _
    exact baryExpect_const_mul _ _
  rw [Finset.sum_congr rfl hterm] at hmono
  rw [I_reg_def, A₀_def]
  exact mul_le_mul_of_nonneg_left hmono (by positivity)

/-- Lower bound `151889 / 2500000 < iReg`. -/
theorem I_reg_gt : (151889 / 2500000 : ℝ) < iReg := by
  have hI := I_reg_ge_five_moment
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc] at hI
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, pow_one] at hI
  have hq1 : baryExpect (fun μ₁ μ₂ μ₃ ↦ 1 / 3 - W₀ μ₁ μ₂ μ₃) = 1 / 12 := by
    simpa only [pow_one] using baryExpect_Q_pow_one
  rw [hq1, baryExpect_Q_pow_two, baryExpect_Q_pow_three, baryExpect_Q_pow_four,
    baryExpect_Q_pow_five, binomSqrtCoeff_1, binomSqrtCoeff_2, binomSqrtCoeff_3,
    binomSqrtCoeff_4, binomSqrtCoeff_5] at hI
  have hr3 := sqrt_three_gt_rational
  have hr23 := sqrt_two_thirds_lt_rational
  nlinarith

end Papers.arxiv_2610_13964

