module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Kshitij Patel, Rustem Islamov,
   Sebastian U Stich, Aurelien Lucchi, Eduard Gorbunov, Lingxiao Wang, "What's in a Smoothness
   Constant? Tighter Rates for Local SGD with Bounded Second-order Heterogeneity",
   arXiv:2607.14731 (v1), https://arxiv.org/abs/2607.14731v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14731.LowerSecondOrder

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# First-Order Heterogeneity Lower Bound (`\tau = 0`)

This module formalizes Lemmas 16–18 (active piecewise quadratic coordinate, auxiliary coordinate,
and guard coordinate) and Theorem 10 (the `\tau = 0` lower bound on `EuclideanSpace ℝ (Fin 3)`,
both for `M = 2` and lifted to arbitrary `M ≥ 2`) from `arXiv:2607.14731v1`, proved under standard
Lean axioms. (Combined Theorem 4, Table 1 bounds, and Corollary 1 live in `LowerCombined.lean`.)

## Main declarations

* `Papers.arxiv_2607_14731.huberSplit`, `Papers.arxiv_2607_14731.huberSplitDeriv`:
  piecewise quadratic potential `g(s) = \mathbf{1}_{s < 0} (L / 4) s^2 + \mathbf{1}_{s \ge 0}
  (L / 2) s^2` and its globally `L`-Lipschitz derivative.
* `Papers.arxiv_2607_14731.tauZeroActiveGrad`,
  `Papers.arxiv_2607_14731.tauZeroActive_lower_bound`,
  `Papers.arxiv_2607_14731.tauZeroActive_lower_bound_two`: active-coordinate lower bound
  (Lemma 16) via monotonic comparison with the affine system `(1 - \eta L, 1 - \eta L / 2)`,
  generalized to arbitrary `M ≥ 2`.
* `Papers.arxiv_2607_14731.tauZeroAux_lower_bound`: auxiliary-coordinate lower bound
  (Lemma 17).
* `Papers.arxiv_2607_14731.tauZeroGuard_lower_bound`: guard-coordinate lower bound
  (Lemma 18).
* `Papers.arxiv_2607_14731.tauZeroTarget`, `Papers.arxiv_2607_14731.tauZeroOpt`,
  `Papers.arxiv_2607_14731.tauZeroInstance`,
  `Papers.arxiv_2607_14731.inZetaStarTauClassAt_tauZeroInstance`,
  `Papers.arxiv_2607_14731.tauZero_detGhostIter_subopt_ge`,
  `Papers.arxiv_2607_14731.exists_tauZero_lower_bound`,
  `Papers.arxiv_2607_14731.exists_tauZero_lower_bound_two`: Theorem 10 (`\tau = 0` lower bound
  on `\mathbb{R}^3` for `M = 2` and general `M ≥ 2`).

## Source correspondence

From `neurips_2026.tex` (`arXiv:2607.14731v1`):

* Appendix F.2 (`\label{lem:tau-zero-active}`, lines 2600–3484):
  `tauZeroActive_lower_bound`, `tauZeroAux_lower_bound`, `tauZeroGuard_lower_bound`,
  `exists_tauZero_lower_bound`, `exists_tauZero_lower_bound_two`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Finset
open scoped RealInnerProductSpace BigOperators

namespace Papers.arxiv_2607_14731

/-! ### 1. Piecewise Quadratic Active Potential `g(s)` and Coordinate Helpers -/

section HuberSplit

/-- Piecewise quadratic active potential `g(s) = (L / 4) s^2` for `s < 0` and `(L / 2) s^2` for
`s ≥ 0`. -/
def huberSplit (L s : ℝ) : ℝ :=
  if s < 0 then (L / 4) * s ^ 2 else (L / 2) * s ^ 2

/-- Derivative `g'(s) = (L / 2) s` for `s < 0` and `L s` for `s ≥ 0`. -/
def huberSplitDeriv (L s : ℝ) : ℝ :=
  if s < 0 then (L / 2) * s else L * s

/-- Definitional formula for `huberSplit`. -/
theorem huberSplit_def (L s : ℝ) :
    huberSplit L s = if s < 0 then (L / 4) * s ^ 2 else (L / 2) * s ^ 2 := by rfl

/-- Definitional formula for `huberSplitDeriv`. -/
theorem huberSplitDeriv_def (L s : ℝ) :
    huberSplitDeriv L s = if s < 0 then (L / 2) * s else L * s := by rfl

/-- Value of `huberSplit` at `0`. -/
@[simp]
theorem huberSplit_zero (L : ℝ) : huberSplit L 0 = 0 := by simp [huberSplit_def]

/-- Value of `huberSplitDeriv` at `0`. -/
@[simp]
theorem huberSplitDeriv_zero (L : ℝ) : huberSplitDeriv L 0 = 0 := by simp [huberSplitDeriv_def]

/-- Evaluation of `huberSplit` on `s ≤ 0`. -/
theorem huberSplit_of_nonpos {L s : ℝ} (hs : s ≤ 0) : huberSplit L s = (L / 4) * s ^ 2 := by
  rcases hs.eq_or_lt with rfl | hlt
  · simp [huberSplit_def]
  · simp [huberSplit_def, hlt]

/-- Evaluation of `huberSplit` on `0 ≤ s`. -/
theorem huberSplit_of_nonneg {L s : ℝ} (hs : 0 ≤ s) : huberSplit L s = (L / 2) * s ^ 2 := by
  simp [huberSplit_def, not_lt.mpr hs]

/-- Evaluation of `huberSplitDeriv` on `s ≤ 0`. -/
theorem huberSplitDeriv_of_nonpos {L s : ℝ} (hs : s ≤ 0) :
    huberSplitDeriv L s = (L / 2) * s := by
  rcases hs.eq_or_lt with rfl | hlt
  · simp [huberSplitDeriv_def]
  · simp [huberSplitDeriv_def, hlt]

/-- Evaluation of `huberSplitDeriv` on `0 ≤ s`. -/
theorem huberSplitDeriv_of_nonneg {L s : ℝ} (hs : 0 ≤ s) : huberSplitDeriv L s = L * s := by
  simp [huberSplitDeriv_def, not_lt.mpr hs]

/-- Global differentiability of `huberSplit L` with derivative `huberSplitDeriv L`. -/
theorem hasDerivAt_huberSplit (L s : ℝ) : HasDerivAt (huberSplit L) (huberSplitDeriv L s) s := by
  rcases lt_trichotomy s 0 with hs_lt | rfl | hs_gt
  · have hderiv : HasDerivAt (fun x : ℝ ↦ (L / 4) * x ^ 2) ((L / 2) * s) s := by
      simpa [pow_one, show (L / 4) * (2 * s) = (L / 2) * s by ring] using
        (hasDerivAt_pow 2 s).const_mul (L / 4)
    refine (hderiv.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds hs_lt] with y hy; exact huberSplit_of_nonpos hy.le
    · rw [huberSplitDeriv_of_nonpos hs_lt.le]
  · rw [huberSplitDeriv_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, huberSplit_zero, sub_zero, smul_eq_mul, mul_zero,
      Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < c / (|L| + 1) by positivity)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hbound : |huberSplit L h| ≤ (|L| + 1) * |h| * |h| := by
      rw [huberSplit_def]; split_ifs
      · rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
        nlinarith [abs_nonneg L, sq_nonneg |h|]
      · rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
        nlinarith [abs_nonneg L, sq_nonneg |h|]
    have hch : (|L| + 1) * |h| < c := by
      have hpos : (0 : ℝ) < |L| + 1 := by positivity
      calc (|L| + 1) * |h| < (|L| + 1) * (c / (|L| + 1)) := mul_lt_mul_of_pos_left hh hpos
        _ = c := mul_div_cancel₀ c hpos.ne'
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact hbound.trans (mul_le_mul_of_nonneg_right hch.le (abs_nonneg h))
  · have hderiv : HasDerivAt (fun x : ℝ ↦ (L / 2) * x ^ 2) (L * s) s := by
      simpa [pow_one, show (L / 2) * (2 * s) = L * s by ring] using
        (hasDerivAt_pow 2 s).const_mul (L / 2)
    refine (hderiv.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hs_gt] with y hy; exact huberSplit_of_nonneg hy.le
    · rw [huberSplitDeriv_of_nonneg hs_gt.le]

private lemma monotone_huberSplitDeriv {L : ℝ} (hL : 0 ≤ L) : Monotone (huberSplitDeriv L) := by
  intro x y hxy
  rcases le_or_gt x 0 with hx0 | hx0 <;> rcases le_or_gt y 0 with hy0 | hy0
  · rw [huberSplitDeriv_of_nonpos hx0, huberSplitDeriv_of_nonpos hy0]
    exact mul_le_mul_of_nonneg_left hxy (by positivity)
  · rw [huberSplitDeriv_of_nonpos hx0, huberSplitDeriv_of_nonneg hy0.le]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ L / 2) hx0,
      mul_nonneg hL hy0.le]
  · linarith
  · rw [huberSplitDeriv_of_nonneg hx0.le, huberSplitDeriv_of_nonneg hy0.le]
    exact mul_le_mul_of_nonneg_left hxy hL

/-- `L`-Lipschitzness of `huberSplitDeriv L` for `0 ≤ L`. -/
theorem abs_huberSplitDeriv_sub_le {L : ℝ} (hL : 0 ≤ L) (x y : ℝ) :
    |huberSplitDeriv L x - huberSplitDeriv L y| ≤ L * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (huberSplitDeriv L x), abs_sub_comm x y]; exact this y x (le_of_not_ge hxy)
  have hmon : huberSplitDeriv L x ≤ huberSplitDeriv L y := monotone_huberSplitDeriv hL hxy
  rw [abs_sub_comm (huberSplitDeriv L x), abs_sub_comm x y,
    abs_of_nonneg (sub_nonneg.mpr hmon), abs_of_nonneg (sub_nonneg.mpr hxy)]
  rcases le_or_gt y 0 with hy0 | hy0
  · rw [huberSplitDeriv_of_nonpos (hxy.trans hy0), huberSplitDeriv_of_nonpos hy0]; nlinarith
  · rcases le_or_gt x 0 with hx0 | hx0
    · rw [huberSplitDeriv_of_nonpos hx0, huberSplitDeriv_of_nonneg hy0.le]; nlinarith
    · rw [huberSplitDeriv_of_nonneg hx0.le, huberSplitDeriv_of_nonneg hy0.le]; linarith

private lemma huberSplit_eq_add_max (L s : ℝ) :
    huberSplit L s = (L / 4) * s ^ 2 + (L / 4) * (max s 0) ^ 2 := by
  rw [huberSplit_def]; split_ifs with h
  · rw [max_eq_right h.le]; ring
  · rw [max_eq_left (not_lt.mp h)]; ring

/-- Convexity of `huberSplit L` for `0 ≤ L`. -/
theorem convexOn_huberSplit {L : ℝ} (hL : 0 ≤ L) : ConvexOn ℝ univ (huberSplit L) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, huberSplit_eq_add_max]
  have hb' : b = 1 - a := by linarith
  have hsq : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
    have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      rw [hb']; ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]
  have hmax_le : max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 :=
    max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left x 0) ha)
      (mul_le_mul_of_nonneg_left (le_max_left y 0) hb))
      (add_nonneg (mul_nonneg ha (le_max_right x 0)) (mul_nonneg hb (le_max_right y 0)))
  have hmax_sq : (max (a * x + b * y) 0) ^ 2 ≤ a * (max x 0) ^ 2 + b * (max y 0) ^ 2 := by
    have h1 := pow_le_pow_left₀ (le_max_right (a * x + b * y) 0) hmax_le 2
    have hid : a * (max x 0) ^ 2 + b * (max y 0) ^ 2 -
        (a * max x 0 + b * max y 0) ^ 2 = a * b * (max x 0 - max y 0) ^ 2 := by
      rw [hb']; ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (max x 0 - max y 0)]
  nlinarith [show 0 ≤ L / 4 by linarith]

/-- Convexity along coordinate `k` of `EuclideanSpace ℝ (Fin d)` for any convex scalar map. -/
theorem convexOn_coord {d : ℕ} (k : Fin d) {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) :
    ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin d) ↦ f (x k)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    hf.2 (mem_univ (x k)) (mem_univ (y k)) ha hb hab

/-- `HasLipschitzGrad L` along coordinate `k` of `EuclideanSpace ℝ (Fin d)` for any `L`-smooth
scalar potential `(f, f')`. -/
theorem hasLipschitzGrad_coord {d : ℕ} (k : Fin d) {L : ℝ} {f f' : ℝ → ℝ}
    (hL : 0 ≤ L) (hf : ∀ s : ℝ, HasDerivAt f (f' s) s)
    (hlip : ∀ s₁ s₂ : ℝ, |f' s₁ - f' s₂| ≤ L * |s₁ - s₂|) :
    TauCeti.HasLipschitzGrad L
      (fun x : EuclideanSpace ℝ (Fin d) ↦ f (x k))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (f' (x k)) • EuclideanSpace.single k (1 : ℝ)) := by
  refine ⟨hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      innerSL ℝ (EuclideanSpace.single k (1 : ℝ))
    have hproj : ∀ z : EuclideanSpace ℝ (Fin d), proj z = z k := fun z ↦ by
      simp [proj, PiLp.inner_apply, EuclideanSpace.single]
    have hfx : HasDerivAt f (f' (x k)) (proj x) := by rw [hproj]; exact hf (x k)
    have hc := hfx.comp_hasFDerivAt x proj.hasFDerivAt
    have heq : (f ∘ proj) = fun z : EuclideanSpace ℝ (Fin d) ↦ f (z k) := by
      ext z; simp [hproj]
    rw [heq] at hc
    refine hc.congr_fderiv ?_
    ext w
    have hw : ⟪EuclideanSpace.single k (1 : ℝ), w⟫ = w k := by
      simpa [proj] using hproj w
    simp [hproj, hw]
  · rw [← sub_smul, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    have hcoord : |x k - y k| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) k
    exact (hlip (x k) (y k)).trans (mul_le_mul_of_nonneg_left hcoord hL)

/-- Coordinate evaluation commutes with finite sums in `EuclideanSpace ℝ (Fin d)`. -/
theorem euclidean_sum_apply {ι : Type*} {d : ℕ} (s : Finset ι)
    (u : ι → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (∑ i ∈ s, u i) k = ∑ i ∈ s, u i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Coordinate evaluation commutes with `finAvgVec` in `EuclideanSpace ℝ (Fin d)`. -/
theorem finAvgVec_apply {α : Type*} [Fintype α] {d : ℕ}
    (u : α → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    finAvgVec u k = finAvg (fun a ↦ u a k) := by
  simp [finAvgVec_def, finAvg_def, euclidean_sum_apply]

/-- Coordinate decoupling of `detLocalSGD` when client gradients act independently along
coordinate `k : Fin d`. -/
theorem detLocalSGD_coord_eq {M d : ℕ}
    (gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin d) (g' : Fin M → ℝ → ℝ)
    (hcoord : ∀ m x, gradF m x k = g' m (x k)) (K : ℕ) (η : ℝ) :
    ∀ (t : ℕ) (m : Fin M),
      detLocalSGD gradF K η t m k =
        detLocalSGD (fun n (v : EuclideanSpace ℝ (Fin 1)) ↦
          (g' n (v 0)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) K η t m 0
  | 0, _ => by rw [detLocalSGD_zero, detLocalSGD_zero]; simp
  | t + 1, m => by
    have ih : ∀ n, detLocalSGD gradF K η t n k =
        detLocalSGD (fun j (v : EuclideanSpace ℝ (Fin 1)) ↦
          (g' j (v 0)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) K η t n 0 :=
      fun n ↦ detLocalSGD_coord_eq gradF k g' hcoord K η t n
    have htent : ∀ n,
        (detLocalSGD gradF K η t n - η • gradF n (detLocalSGD gradF K η t n)) k =
          (detLocalSGD (fun j (v : EuclideanSpace ℝ (Fin 1)) ↦
              (g' j (v 0)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) K η t n -
            η • ((g' n (detLocalSGD (fun j (v : EuclideanSpace ℝ (Fin 1)) ↦
              (g' j (v 0)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) K η t n 0)) •
                EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) 0 := fun n ↦ by
      simp [PiLp.sub_apply, PiLp.smul_apply, hcoord, ih n]
    rw [detLocalSGD_succ, detLocalSGD_succ]
    split_ifs
    · simp only [finAvgVec_apply, finAvg_def]; congr 2; exact funext htent
    · exact htent m

/-- Coordinate decoupling of `detGhostIter` when client gradients act independently along
coordinate `k : Fin d`. -/
theorem detGhostIter_coord_eq {M d : ℕ}
    (gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin d) (g' : Fin M → ℝ → ℝ)
    (hcoord : ∀ m x, gradF m x k = g' m (x k)) (K : ℕ) (η : ℝ) (t : ℕ) :
    detGhostIter gradF K η t k =
      detGhostIter (fun n (v : EuclideanSpace ℝ (Fin 1)) ↦
        (g' n (v 0)) • EuclideanSpace.single 0 (1 : ℝ)) K η t 0 := by
  simp only [detGhostIter_def, finAvgVec_apply, finAvg_def]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ detLocalSGD_coord_eq gradF k g' hcoord K η t m

end HuberSplit

/-! ### 2. Lemmas 16, 17, and 18 (`tau-zero-active`, `tau-zero-aux`, `tau-zero-guard`) -/

section TauZeroLemmas

/-- Active-coordinate linear shift coefficient calibrating client first-order heterogeneity for
arbitrary client count `M ≥ 2`. -/
def tauZeroSlope (M : ℕ) (ζStar : ℝ) : ℝ :=
  Real.sqrt ((M : ℝ) / ((2 * (M / 2) : ℕ) : ℝ)) * ζStar

/-- Definitional formula for `tauZeroSlope`. -/
theorem tauZeroSlope_def (M : ℕ) (ζStar : ℝ) :
    tauZeroSlope M ζStar = Real.sqrt ((M : ℝ) / ((2 * (M / 2) : ℕ) : ℝ)) * ζStar := by rfl

/-- Clientwise linear shift on the active coordinate in Lemma 16 (`M ≥ 2`). -/
def tauZeroActiveShift (M : ℕ) (ζStar : ℝ) (m : Fin M) : ℝ :=
  if m.1 < M / 2 then -tauZeroSlope M ζStar
  else if m.1 < 2 * (M / 2) then tauZeroSlope M ζStar
  else 0

/-- Definitional formula for `tauZeroActiveShift`. -/
theorem tauZeroActiveShift_def (M : ℕ) (ζStar : ℝ) (m : Fin M) :
    tauZeroActiveShift M ζStar m =
      if m.1 < M / 2 then -tauZeroSlope M ζStar
      else if m.1 < 2 * (M / 2) then tauZeroSlope M ζStar
      else 0 := by rfl

/-- 1D active-coordinate gradient family `(g'(s) + shift_m) e_0` on `EuclideanSpace ℝ (Fin 1)`. -/
def tauZeroActiveGrad (M : ℕ) (L ζStar : ℝ) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  (huberSplitDeriv L (x 0) + tauZeroActiveShift M ζStar m) • EuclideanSpace.single 0 (1 : ℝ)

/-- Definitional formula for `tauZeroActiveGrad`. -/
theorem tauZeroActiveGrad_def (M : ℕ) (L ζStar : ℝ) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin 1)) :
    tauZeroActiveGrad M L ζStar m x =
      (huberSplitDeriv L (x 0) + tauZeroActiveShift M ζStar m) •
        EuclideanSpace.single 0 (1 : ℝ) := by rfl

private lemma sum_three_blocks_real {M : ℕ} (v₁ v₂ v₀ : ℝ) :
    ∑ m : Fin M, (if m.1 < M / 2 then v₁ else if m.1 < 2 * (M / 2) then v₂ else v₀) =
      ((M / 2 : ℕ) : ℝ) * v₁ + ((M / 2 : ℕ) : ℝ) * v₂ +
        ((M - 2 * (M / 2) : ℕ) : ℝ) * v₀ := by
  let k := M / 2
  let h : ℕ → ℝ := fun i ↦ if i < k then v₁ else if i < 2 * k then v₂ else v₀
  have hM_eq : M = (k + k) + (M - 2 * k) := by omega
  calc
    ∑ m : Fin M, (if m.1 < M / 2 then v₁ else if m.1 < 2 * (M / 2) then v₂ else v₀)
      = ∑ i ∈ Finset.range M, h i := Fin.sum_univ_eq_sum_range h M
    _ = ∑ i ∈ Finset.range ((k + k) + (M - 2 * k)), h i := by rw [← hM_eq]
    _ = (∑ i ∈ Finset.range k, h i) + (∑ i ∈ Finset.range k, h (k + i)) +
          ∑ i ∈ Finset.range (M - 2 * k), h ((k + k) + i) := by
        rw [Finset.sum_range_add, Finset.sum_range_add]
    _ = (k : ℝ) * v₁ + (k : ℝ) * v₂ + ((M - 2 * k : ℕ) : ℝ) * v₀ := by
        have hs1 : ∑ i ∈ Finset.range k, h i = (k : ℝ) * v₁ := by
          have hc : ∀ i ∈ Finset.range k, h i = v₁ := fun i hi ↦ by
            simp [h, Finset.mem_range.mp hi]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hs2 : ∑ i ∈ Finset.range k, h (k + i) = (k : ℝ) * v₂ := by
          have hc : ∀ i ∈ Finset.range k, h (k + i) = v₂ := fun i hi ↦ by
            have hlt := Finset.mem_range.mp hi
            simp [h, show ¬ (k + i < k) by omega, show k + i < 2 * k by omega]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hs0 : ∑ i ∈ Finset.range (M - 2 * k), h ((k + k) + i) =
            ((M - 2 * k : ℕ) : ℝ) * v₀ := by
          have hc : ∀ i ∈ Finset.range (M - 2 * k), h ((k + k) + i) = v₀ := fun i _ ↦ by
            simp [h, show ¬ ((k + k) + i < k) by omega, show ¬ ((k + k) + i < 2 * k) by omega]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hs1, hs2, hs0]

private lemma tauZeroSlope_bounds {M : ℕ} (hM : 2 ≤ M) {ζStar : ℝ} (hζ : 0 ≤ ζStar) :
    ζStar ≤ tauZeroSlope M ζStar ∧
      ((2 * (M / 2) : ℕ) : ℝ) / (M : ℝ) * (tauZeroSlope M ζStar) ^ 2 = ζStar ^ 2 := by
  have hk : 1 ≤ M / 2 := Nat.div_pos hM zero_lt_two
  have h2k_pos : (0 : ℝ) < ((2 * (M / 2) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2k_le : ((2 * (M / 2) : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.mul_div_le M 2
  have hsqrt_ge : 1 ≤ Real.sqrt ((M : ℝ) / ((2 * (M / 2) : ℕ) : ℝ)) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div h2k_pos).mpr h2k_le)
  refine ⟨le_mul_of_one_le_left hζ hsqrt_ge, ?_⟩
  rw [tauZeroSlope_def, mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg M) h2k_pos.le)]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hM_ne, h2k_pos.ne']

private lemma finAvg_tauZeroActiveShift {M : ℕ} (ζStar : ℝ) :
    finAvg (tauZeroActiveShift M ζStar) = 0 := by
  rw [finAvg_def]; simp_rw [tauZeroActiveShift_def]; rw [sum_three_blocks_real]; ring

private lemma finAvg_tauZeroActiveShift_sq {M : ℕ} (hM : 2 ≤ M) {ζStar : ℝ} (hζ : 0 ≤ ζStar) :
    finAvg (fun m : Fin M ↦ (tauZeroActiveShift M ζStar m) ^ 2) = ζStar ^ 2 := by
  have hpt : (fun m : Fin M ↦ (tauZeroActiveShift M ζStar m) ^ 2) = fun m : Fin M ↦
      if m.1 < M / 2 then (tauZeroSlope M ζStar) ^ 2
      else if m.1 < 2 * (M / 2) then (tauZeroSlope M ζStar) ^ 2 else 0 := by
    ext m; rw [tauZeroActiveShift_def]; split_ifs <;> simp
  rw [finAvg_def, Fintype.card_fin, hpt, sum_three_blocks_real]
  have hid : ((M / 2 : ℕ) : ℝ) * tauZeroSlope M ζStar ^ 2 +
      ((M / 2 : ℕ) : ℝ) * tauZeroSlope M ζStar ^ 2 + ((M - 2 * (M / 2) : ℕ) : ℝ) * 0 =
      ((2 * (M / 2) : ℕ) : ℝ) * tauZeroSlope M ζStar ^ 2 := by push_cast; ring
  rw [hid, ← mul_assoc, inv_mul_eq_div]
  exact (tauZeroSlope_bounds hM hζ).2

private def activeStep (L ζ₁ η : ℝ) (M : ℕ) (m : Fin M) (s : ℝ) : ℝ :=
  s - η * (huberSplitDeriv L s +
    if m.1 < M / 2 then -ζ₁ else if m.1 < 2 * (M / 2) then ζ₁ else 0)

private def compStep (L ζ₁ η : ℝ) (M : ℕ) (m : Fin M) (s : ℝ) : ℝ :=
  if m.1 < M / 2 then (1 - η * L) * s + η * ζ₁
  else if m.1 < 2 * (M / 2) then (1 - η * L / 2) * s - η * ζ₁
  else (1 - η * L / 2) * s

private lemma activeStep_mono {L ζ₁ η : ℝ} (hηL : η * L ≤ 1)
    {M : ℕ} (m : Fin M) : Monotone (activeStep L ζ₁ η M m) := by
  intro x y hxy; dsimp only [activeStep]
  rcases le_or_gt x 0 with hx0 | hx0 <;> rcases le_or_gt y 0 with hy0 | hy0
  · rw [huberSplitDeriv_of_nonpos hx0, huberSplitDeriv_of_nonpos hy0]; nlinarith
  · rw [huberSplitDeriv_of_nonpos hx0, huberSplitDeriv_of_nonneg hy0.le]; nlinarith
  · linarith
  · rw [huberSplitDeriv_of_nonneg hx0.le, huberSplitDeriv_of_nonneg hy0.le]; nlinarith

private lemma activeStep_le_compStep {L ζ₁ η : ℝ} (hη0 : 0 ≤ η) (hL : 0 ≤ L)
    {M : ℕ} (m : Fin M) (s : ℝ) : activeStep L ζ₁ η M m s ≤ compStep L ζ₁ η M m s := by
  dsimp only [activeStep, compStep]
  split_ifs <;> rcases le_or_gt s 0 with hs | hs
  · rw [huberSplitDeriv_of_nonpos hs]; nlinarith [mul_nonneg hη0 hL]
  · rw [huberSplitDeriv_of_nonneg hs.le]; nlinarith
  · rw [huberSplitDeriv_of_nonpos hs]; nlinarith
  · rw [huberSplitDeriv_of_nonneg hs.le]; nlinarith [mul_nonneg hη0 hL]
  · rw [huberSplitDeriv_of_nonpos hs]; nlinarith
  · rw [huberSplitDeriv_of_nonneg hs.le]; nlinarith [mul_nonneg hη0 hL]

private lemma affine_iter_eq (a c s₀ : ℝ) :
    ∀ j : ℕ, (fun u ↦ a * u + c)^[j] s₀ = a ^ j * s₀ + c * ∑ i ∈ Finset.range j, a ^ i
  | 0 => by simp
  | j + 1 => by
    rw [Function.iterate_succ_apply', affine_iter_eq a c s₀ j, Finset.sum_range_succ']
    have hpow : ∑ i ∈ Finset.range j, a ^ (i + 1) = a * ∑ i ∈ Finset.range j, a ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ pow_succ' a i
    rw [hpow, pow_zero, pow_succ']; ring

private lemma iterate_le_iterate_of_mono {f g : ℝ → ℝ} (hf : Monotone f) (hfg : ∀ x, f x ≤ g x)
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) : ∀ j : ℕ, f^[j] s₁ ≤ g^[j] s₂
  | 0 => hs
  | j + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hf (iterate_le_iterate_of_mono hf hfg hs j)).trans (hfg _)

private lemma pow_sub_pow_eq (b a : ℝ) :
    ∀ K : ℕ, b ^ K - a ^ K = (b - a) * ∑ j ∈ Finset.range K, b ^ j * a ^ (K - 1 - j)
  | 0 => by simp
  | K + 1 => by
    have hid : b ^ (K + 1) - a ^ (K + 1) = (b - a) * b ^ K + a * (b ^ K - a ^ K) := by ring
    rw [hid, pow_sub_pow_eq b a K, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsum : a * ∑ j ∈ Finset.range K, b ^ j * a ^ (K - 1 - j) =
        ∑ j ∈ Finset.range K, b ^ j * a ^ (K - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < K := Finset.mem_range.mp hj
      rw [show K - j = (K - 1 - j) + 1 by omega, pow_succ]; ring
    calc
      (b - a) * b ^ K + a * ((b - a) * ∑ j ∈ Finset.range K, b ^ j * a ^ (K - 1 - j))
        = (b - a) * (b ^ K + a * ∑ j ∈ Finset.range K, b ^ j * a ^ (K - 1 - j)) := by ring
      _ = (b - a) * ((∑ x ∈ Finset.range K, b ^ x * a ^ (K - x)) + b ^ K) := by
          rw [hsum]; ring

private lemma one_sub_inv_pow_pred_ge {K : ℕ} (hK : 2 ≤ K) :
    (1 / 3 : ℝ) ≤ (1 - 1 / (K : ℝ)) ^ (K - 1) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hinv_eq : (1 - 1 / (K : ℝ)) = (1 + 1 / ((K : ℝ) - 1))⁻¹ := by
    have hK_ne : (K : ℝ) ≠ 0 := by linarith
    field_simp [hK_ne, hK1_pos.ne']; ring
  rw [hinv_eq, inv_pow, inv_eq_one_div]
  have hexp1 : 1 + 1 / ((K : ℝ) - 1) ≤ Real.exp (1 / ((K : ℝ) - 1)) := by
    simpa [add_comm] using Real.add_one_le_exp (1 / ((K : ℝ) - 1))
  have hpow_exp : (1 + 1 / ((K : ℝ) - 1)) ^ (K - 1) ≤
      (Real.exp (1 / ((K : ℝ) - 1))) ^ (K - 1) :=
    pow_le_pow_left₀ (by positivity) hexp1 (K - 1)
  have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ K)]; norm_num
  have hexp_eq : (Real.exp (1 / ((K : ℝ) - 1))) ^ (K - 1) = Real.exp 1 := by
    rw [← Real.exp_nat_mul, hcast, mul_one_div_cancel hK1_pos.ne']
  exact one_div_le_one_div_of_le (by positivity)
    (hpow_exp.trans (hexp_eq ▸ le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))))

private lemma sum_range_cast_eq :
    ∀ K : ℕ, ∑ m ∈ Finset.range K, (m : ℝ) = (K : ℝ) * ((K : ℝ) - 1) / 2
  | 0 => by simp
  | K + 1 => by rw [Finset.sum_range_succ, sum_range_cast_eq K]; push_cast; ring

private lemma phi_drift_nonneg_and_lower {K : ℕ} (hK : 2 ≤ K) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    0 ≤ 1 + (1 - x) ^ K - 2 * (1 - x / 2) ^ K ∧
      (1 / 12 : ℝ) * min (((K : ℝ) * x) ^ 2) 1 ≤ 1 + (1 - x) ^ K - 2 * (1 - x / 2) ^ K := by
  let φ : ℝ → ℝ := fun t ↦ 1 + (1 - t) ^ K - 2 * (1 - t / 2) ^ K
  have hmono : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 1 → φ t₁ ≤ φ t₂ := fun t₁ t₂ ht₁ h12 ht₂ ↦ by
    rw [← sub_nonneg]
    have hdiff : φ t₂ - φ t₁ =
        2 * ((1 - t₁ / 2) ^ K - (1 - t₂ / 2) ^ K) - ((1 - t₁) ^ K - (1 - t₂) ^ K) := by
      dsimp only [φ]; ring
    rw [hdiff, pow_sub_pow_eq (1 - t₁ / 2) (1 - t₂ / 2) K,
      pow_sub_pow_eq (1 - t₁) (1 - t₂) K, ← mul_assoc,
      show 2 * (1 - t₁ / 2 - (1 - t₂ / 2)) = t₂ - t₁ by ring,
      show 1 - t₁ - (1 - t₂) = t₂ - t₁ by ring, ← mul_sub]
    refine mul_nonneg (sub_nonneg.mpr h12) (sub_nonneg.mpr (Finset.sum_le_sum fun j _ ↦ ?_))
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) j)
      (pow_le_pow_left₀ (by linarith) (by linarith) (K - 1 - j))
      (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have hφ0 : φ 0 = 0 := by dsimp only [φ]; norm_num
  refine ⟨by rw [← hφ0]; exact hmono 0 x le_rfl hx0 hx1, ?_⟩
  have hquad_on : ∀ h : ℝ, 0 ≤ h → (K : ℝ) * h ≤ 1 →
      (1 / 12 : ℝ) * ((K : ℝ) * h) ^ 2 ≤ φ h := by
    intro h hh0 hhK
    have hK_pos : (0 : ℝ) < K := by positivity
    have hφ_eq : φ h = h * ∑ j ∈ Finset.range K,
        ((1 - h / 2) ^ (K - 1 - j) - (1 - h) ^ (K - 1 - j)) := by
      have hid : φ h = 2 * (1 ^ K - (1 - h / 2) ^ K) - (1 ^ K - (1 - h) ^ K) := by
        dsimp only [φ]; ring
      rw [hid, pow_sub_pow_eq 1 (1 - h / 2) K, pow_sub_pow_eq 1 (1 - h) K]
      simp only [one_pow, one_mul, sub_sub_cancel, Finset.sum_sub_distrib]; ring
    have hterm_ge : ∀ m ∈ Finset.range K,
        (h / 2) * (m : ℝ) * (1 - 1 / (K : ℝ)) ^ (K - 2) ≤ (1 - h / 2) ^ m - (1 - h) ^ m := by
      intro m hm
      rw [pow_sub_pow_eq (1 - h / 2) (1 - h) m, show (1 - h / 2) - (1 - h) = h / 2 by ring,
        mul_assoc]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hm_lt : m < K := Finset.mem_range.mp hm
        have h1h_ge : 1 - 1 / (K : ℝ) ≤ 1 - h := by
          have : h ≤ 1 / (K : ℝ) := (le_div_iff₀ hK_pos).mpr (by linarith); linarith
        have h1K_nn : 0 ≤ 1 - 1 / (K : ℝ) := by
          have : 1 / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr (by exact_mod_cast (by omega : 1 ≤ K))
          linarith
        have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
        have hh1 : h ≤ 1 := by nlinarith
        have hpow_ge : (1 - 1 / (K : ℝ)) ^ (K - 2) ≤ (1 - h) ^ (m - 1) :=
          (pow_le_pow_of_le_one h1K_nn (by linarith) (by omega : m - 1 ≤ K - 2)).trans
            (pow_le_pow_left₀ h1K_nn h1h_ge (m - 1))
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsum_ge : ∑ _j ∈ Finset.range m, (1 - 1 / (K : ℝ)) ^ (K - 2) ≤
            ∑ j ∈ Finset.range m, (1 - h / 2) ^ j * (1 - h) ^ (m - 1 - j) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_lt : j < m := Finset.mem_range.mp hj
          calc (1 - 1 / (K : ℝ)) ^ (K - 2) ≤ (1 - h) ^ (m - 1) := hpow_ge
            _ = (1 - h) ^ j * (1 - h) ^ (m - 1 - j) := by
                rw [← pow_add, show j + (m - 1 - j) = m - 1 by omega]
            _ ≤ (1 - h / 2) ^ j * (1 - h) ^ (m - 1 - j) :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (by linarith) (by linarith) j) (pow_nonneg (by linarith) _)
        simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hsum_ge
    have hsum_ge :
        ∑ j ∈ Finset.range K, (h / 2) * (j : ℝ) * (1 - 1 / (K : ℝ)) ^ (K - 2) ≤
          ∑ j ∈ Finset.range K, ((1 - h / 2) ^ (K - 1 - j) - (1 - h) ^ (K - 1 - j)) := by
      have hperm :
          ∑ j ∈ Finset.range K, ((1 - h / 2) ^ (K - 1 - j) - (1 - h) ^ (K - 1 - j)) =
            ∑ m ∈ Finset.range K, ((1 - h / 2) ^ m - (1 - h) ^ m) := by
        simpa using Finset.sum_range_reflect (fun m ↦ (1 - h / 2) ^ m - (1 - h) ^ m) K
      rw [hperm]; exact Finset.sum_le_sum hterm_ge
    have hlhs : ∑ j ∈ Finset.range K, (h / 2) * (j : ℝ) * (1 - 1 / (K : ℝ)) ^ (K - 2) =
        (h / 4) * ((K : ℝ) * ((K : ℝ) - 1) * (1 - 1 / (K : ℝ)) ^ (K - 2)) := by
      simp_rw [mul_comm (h / 2) _, mul_assoc, ← Finset.sum_mul, sum_range_cast_eq]; ring
    rw [hlhs] at hsum_ge
    have hidK : (K : ℝ) * ((K : ℝ) - 1) * (1 - 1 / (K : ℝ)) ^ (K - 2) =
        (K : ℝ) ^ 2 * (1 - 1 / (K : ℝ)) ^ (K - 1) := by
      have h1 : (1 - 1 / (K : ℝ)) ^ (K - 1) =
          (1 - 1 / (K : ℝ)) ^ (K - 2) * (1 - 1 / (K : ℝ)) := by
        conv_lhs => rw [show K - 1 = (K - 2) + 1 by omega, pow_succ]
      rw [h1]; field_simp [hK_pos.ne']
    have h13 := one_sub_inv_pow_pred_ge hK
    calc (1 / 12 : ℝ) * ((K : ℝ) * h) ^ 2
        ≤ (h ^ 2 / 4) * ((K : ℝ) ^ 2 * (1 - 1 / (K : ℝ)) ^ (K - 1)) := by
            nlinarith [sq_nonneg h, sq_nonneg (K : ℝ)]
      _ = h * ((h / 4) * ((K : ℝ) * ((K : ℝ) - 1) * (1 - 1 / (K : ℝ)) ^ (K - 2))) := by
            rw [hidK]; ring
      _ ≤ φ h := by rw [hφ_eq]; exact mul_le_mul_of_nonneg_left hsum_ge hh0
  by_cases hKx : (K : ℝ) * x ≤ 1
  · have hKx0 : 0 ≤ (K : ℝ) * x := mul_nonneg (Nat.cast_nonneg K) hx0
    rw [min_eq_left (by nlinarith)]; exact hquad_on x hx0 hKx
  · push Not at hKx
    have hK_pos : (0 : ℝ) < K := by positivity
    have h1K_nn : 0 ≤ 1 / (K : ℝ) := by positivity
    have h1K_le_x : 1 / (K : ℝ) ≤ x := (div_le_iff₀ hK_pos).mpr (by linarith)
    have h12 : (1 / 12 : ℝ) ≤ φ (1 / (K : ℝ)) := by
      have h := hquad_on (1 / (K : ℝ)) h1K_nn (by field_simp [hK_pos.ne']; exact le_rfl)
      have hone : ((K : ℝ) * (1 / (K : ℝ))) ^ 2 = 1 := by field_simp [hK_pos.ne']
      rwa [hone, mul_one] at h
    rw [min_eq_right (by nlinarith : 1 ≤ ((K : ℝ) * x) ^ 2), mul_one]
    exact h12.trans (hmono (1 / (K : ℝ)) x h1K_nn h1K_le_x hx1)

private lemma tauZeroActive_round_le {M K : ℕ} (hM : 2 ≤ M) (hK : 2 ≤ K)
    {L ζStar η : ℝ} (hL : 0 < L) (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) :
    let ζ₁ := tauZeroSlope M ζStar
    let a := 1 - η * L / 2
    let b := 1 - η * L
    let AK := ((M / 2 : ℕ) * b ^ K + ((M - M / 2 : ℕ) : ℝ) * a ^ K) / (M : ℝ)
    let ΔK := ((M / 2 : ℕ) : ℝ) / (M : ℝ) * (ζ₁ / L) * (1 + b ^ K - 2 * a ^ K)
    ∀ r : ℕ, detGhostIter (tauZeroActiveGrad M L ζStar) K η (K * r) 0 ≤
      -ΔK * ∑ j ∈ Finset.range r, AK ^ j := by
  intro ζ₁ a b AK ΔK r
  have hM_pos : 0 < M := by omega
  have hηL_mul : η * L ≤ 1 := (le_div_iff₀ hL).mp hηL
  let compSeq : ℕ → ℝ := Nat.rec 0 (fun _ s ↦ AK * s - ΔK)
  have hcomp_eq : ∀ q : ℕ, compSeq q = -ΔK * ∑ j ∈ Finset.range q, AK ^ j := fun q ↦ by
    have hrec : compSeq q = (fun u ↦ AK * u + (-ΔK))^[q] 0 := by
      induction q with
      | zero => rfl
      | succ q ih => rw [Function.iterate_succ_apply', ← ih]; rfl
    rw [hrec, affine_iter_eq, mul_zero, zero_add]
  rw [← hcomp_eq r]
  let grad1 := tauZeroActiveGrad M L ζStar
  have hact_eq : ∀ m s, s - η * (huberSplitDeriv L s + tauZeroActiveShift M ζStar m) =
      activeStep L ζ₁ η M m s := fun m s ↦ by
    simp [activeStep, tauZeroActiveShift_def, ζ₁]
  induction r with
  | zero => simp [compSeq]
  | succ r ih =>
    have hwithin : ∀ (j : ℕ), j < K → ∀ m : Fin M,
        detLocalSGD grad1 K η (K * r + j) m 0 =
          (activeStep L ζ₁ η M m)^[j] (detGhostIter grad1 K η (K * r) 0) := by
      intro j hj m
      induction j with
      | zero =>
        simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
          (detLocalSGD_eq_detGhostIter_of_mod_eq_zero grad1 η hM_pos (Nat.mul_mod_right K r) m)
      | succ j ihj =>
        have hmod_ne : (K * r + j + 1) % K ≠ 0 := by
          rw [show K * r + j + 1 = K * r + (j + 1) by omega, Nat.mul_add_mod,
            Nat.mod_eq_of_lt hj]
          exact Nat.succ_ne_zero j
        rw [show K * r + (j + 1) = (K * r + j) + 1 by ring, detLocalSGD_succ]
        simp only [hmod_ne, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, grad1,
          tauZeroActiveGrad_def, PiLp.single_apply, mul_one, ihj (by omega)]
        rw [hact_eq]
        exact (Function.iterate_succ_apply' _ j _).symm
    have htime : K * (r + 1) = (K * r + (K - 1)) + 1 := by
      calc K * (r + 1) = K * r + K := by ring
        _ = K * r + (K - 1 + 1) := by omega
        _ = (K * r + (K - 1)) + 1 := by ring
    have hsync_next : detGhostIter grad1 K η (K * (r + 1)) 0 =
        finAvg (fun m : Fin M ↦
          (activeStep L ζ₁ η M m)^[K] (detGhostIter grad1 K η (K * r) 0)) := by
      rw [htime, detGhostIter_succ grad1 K η (K * r + (K - 1)) hM_pos,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, detGhostIter_def, finAvgVec_apply,
        finAvgVec_apply, finAvg_def, finAvg_def, finAvg_def, Fintype.card_fin,
        mul_left_comm η (M : ℝ)⁻¹, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hw := hwithin (K - 1) (by omega) m
      dsimp only [grad1] at hw
      simp only [grad1, tauZeroActiveGrad_def, PiLp.smul_apply, PiLp.single_apply,
        ↓reduceIte, smul_eq_mul, mul_one]
      rw [hw, hact_eq, ← Function.iterate_succ_apply' (activeStep L ζ₁ η M m) (K - 1)]
      congr 2; omega
    have hcmp_m : ∀ m : Fin M,
        (activeStep L ζ₁ η M m)^[K] (detGhostIter grad1 K η (K * r) 0) ≤
          (compStep L ζ₁ η M m)^[K] (compSeq r) := fun m ↦
      iterate_le_iterate_of_mono (activeStep_mono hηL_mul m)
        (activeStep_le_compStep hη0 hL.le m) ih K
    have hgeom : ∀ x : ℝ, (1 - x) * ∑ i ∈ Finset.range K, x ^ i = 1 - x ^ K := fun x ↦ by
      have h := pow_sub_pow_eq 1 x K
      simp only [one_pow, one_mul] at h
      rw [Finset.sum_range_reflect (fun i ↦ x ^ i) K] at h
      exact h.symm
    have hv1 : (fun u ↦ (1 - η * L) * u + η * ζ₁)^[K] (compSeq r) =
        b ^ K * compSeq r + (ζ₁ / L) * (1 - b ^ K) := by
      rw [affine_iter_eq]
      have h1 : η * ζ₁ * ∑ i ∈ Finset.range K, b ^ i = (ζ₁ / L) * (1 - b ^ K) := by
        calc η * ζ₁ * ∑ i ∈ Finset.range K, b ^ i
            = (ζ₁ / L) * ((1 - b) * ∑ i ∈ Finset.range K, b ^ i) := by
                dsimp only [b]; field_simp [hL.ne']; ring
          _ = (ζ₁ / L) * (1 - b ^ K) := by rw [hgeom b]
      simpa [b] using h1
    have hv2 : (fun u ↦ (1 - η * L / 2) * u - η * ζ₁)^[K] (compSeq r) =
        a ^ K * compSeq r - (2 * ζ₁ / L) * (1 - a ^ K) := by
      have hfun : (fun u ↦ (1 - η * L / 2) * u - η * ζ₁) = fun u ↦ a * u + -(η * ζ₁) := by
        ext u; dsimp only [a]; ring
      have hiter := affine_iter_eq a (-(η * ζ₁)) (compSeq r) K
      have h1 : -(η * ζ₁) * ∑ i ∈ Finset.range K, a ^ i = -(2 * ζ₁ / L * (1 - a ^ K)) := by
        calc -(η * ζ₁) * ∑ i ∈ Finset.range K, a ^ i
            = -(2 * ζ₁ / L) * ((1 - a) * ∑ i ∈ Finset.range K, a ^ i) := by
                dsimp only [a]; field_simp [hL.ne']; ring
          _ = -(2 * ζ₁ / L * (1 - a ^ K)) := by rw [hgeom a]; ring
      rw [hfun, hiter, h1]; ring
    have hv0 : (fun u ↦ (1 - η * L / 2) * u)^[K] (compSeq r) = a ^ K * compSeq r := by
      simp [a]
    have hcomp_eval : ∀ m : Fin M, (compStep L ζ₁ η M m)^[K] (compSeq r) =
        if m.1 < M / 2 then b ^ K * compSeq r + (ζ₁ / L) * (1 - b ^ K)
        else if m.1 < 2 * (M / 2) then a ^ K * compSeq r - (2 * ζ₁ / L) * (1 - a ^ K)
        else a ^ K * compSeq r := fun m ↦ by
      by_cases h1 : m.1 < M / 2
      · have heq : compStep L ζ₁ η M m = fun u ↦ (1 - η * L) * u + η * ζ₁ := by
          ext u; simp [compStep, h1]
        rw [heq, hv1]; simp [h1]
      · by_cases h2 : m.1 < 2 * (M / 2)
        · have heq : compStep L ζ₁ η M m = fun u ↦ (1 - η * L / 2) * u - η * ζ₁ := by
            ext u; simp [compStep, h1, h2]
          rw [heq, hv2]; simp [h1, h2]
        · have heq : compStep L ζ₁ η M m = fun u ↦ (1 - η * L / 2) * u := by
            ext u; simp [compStep, h1, h2]
          rw [heq, hv0]; simp [h1, h2]
    have havg_cmp : finAvg (fun m : Fin M ↦ (compStep L ζ₁ η M m)^[K] (compSeq r)) =
        compSeq (r + 1) := by
      simp_rw [hcomp_eval]
      rw [finAvg_def, Fintype.card_fin, sum_three_blocks_real]
      change _ = AK * compSeq r - ΔK
      have hk_cast : ((M - M / 2 : ℕ) : ℝ) = ((M / 2 : ℕ) : ℝ) + ((M - 2 * (M / 2) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : M - M / 2 = M / 2 + (M - 2 * (M / 2)))
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
      dsimp only [AK, ΔK]; rw [hk_cast]; field_simp [hM_ne, hL.ne']; ring
    exact hsync_next.symm ▸ (finAvg_mono hcmp_m).trans_eq havg_cmp

private lemma tauZeroActive_sum_geom_ge {R : ℕ} (hR : 1 ≤ R) {AK θ : ℝ}
    (hAK0 : 0 ≤ AK) (h1_sub : 1 - AK ≤ θ) (hθ_pos : 0 < θ) :
    (1 / 8 : ℝ) * min (R : ℝ) (1 / θ) ≤ ∑ r ∈ Finset.range R, AK ^ r := by
  let N : ℕ := min R (Nat.floor (1 / (2 * θ)))
  by_cases hN0 : N = 0
  · have hfl0 : Nat.floor (1 / (2 * θ)) = 0 := by omega
    have hlt : 1 / (2 * θ) < 1 := by
      by_contra hge; push Not at hge
      have h1 := Nat.floor_mono hge; rw [Nat.floor_one, hfl0] at h1; omega
    have hθ_gt : 1 / 2 < θ := by rw [div_lt_one (by positivity)] at hlt; linarith
    have hmin_le : min (R : ℝ) (1 / θ) ≤ 2 :=
      (min_le_right _ _).trans ((div_le_iff₀ hθ_pos).mpr (by linarith))
    have hsum_ge1 : 1 ≤ ∑ r ∈ Finset.range R, AK ^ r := by
      calc (1 : ℝ) = AK ^ 0 := (pow_zero AK).symm
        _ ≤ ∑ r ∈ Finset.range R, AK ^ r :=
          Finset.single_le_sum (fun r _ ↦ pow_nonneg hAK0 r) (Finset.mem_range.mpr (by omega))
    linarith
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hN_le_R : N ≤ R := min_le_left _ _
    have hN_le_fl : N ≤ Nat.floor (1 / (2 * θ)) := min_le_right _ _
    have hterm : ∀ r ∈ Finset.range N, (1 / 2 : ℝ) ≤ AK ^ r := fun r hr ↦ by
      have hr_le : (r : ℝ) ≤ 1 / (2 * θ) :=
        ((Nat.cast_le (α := ℝ)).mpr ((Finset.mem_range.mp hr).le.trans hN_le_fl)).trans
          (Nat.floor_le (by positivity))
      have hrθ : (r : ℝ) * θ ≤ 1 / 2 := (le_div_iff₀ hθ_pos).mp (by
        simpa only [div_div, mul_comm 2 θ] using hr_le)
      have hlin : (1 / 2 : ℝ) ≤ 1 + (r : ℝ) * (AK - 1) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      exact hlin.trans (one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ AK) r)
    have hsum_N : (N : ℝ) / 2 ≤ ∑ r ∈ Finset.range R, AK ^ r := by
      have h1 : (N : ℝ) / 2 ≤ ∑ r ∈ Finset.range N, AK ^ r := by
        have hc : ∑ _r ∈ Finset.range N, (1 / 2 : ℝ) = (N : ℝ) / 2 := by
          simp [nsmul_eq_mul]; ring
        exact hc ▸ Finset.sum_le_sum hterm
      exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hN_le_R) fun r _ _ ↦ pow_nonneg hAK0 r)
    have hfl_ge : 1 / (4 * θ) ≤ (Nat.floor (1 / (2 * θ)) : ℝ) := by
      have hlt := Nat.lt_floor_add_one (1 / (2 * θ))
      have h1 : (1 : ℝ) ≤ (Nat.floor (1 / (2 * θ)) : ℝ) := by exact_mod_cast (hN1.trans hN_le_fl)
      have h2eq : 1 / (2 * θ) = 2 * (1 / (4 * θ)) := by ring
      linarith
    have hN_ge : (1 / 4 : ℝ) * min (R : ℝ) (1 / θ) ≤ (N : ℝ) := by
      have hmin_eq : (N : ℝ) = min (R : ℝ) (Nat.floor (1 / (2 * θ)) : ℝ) := by
        dsimp only [N]; push_cast; rfl
      rw [hmin_eq]
      refine le_min ?_ ?_
      · calc (1 / 4 : ℝ) * min (R : ℝ) (1 / θ)
            ≤ (1 / 4 : ℝ) * (R : ℝ) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
          _ ≤ (R : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) R]
      · calc (1 / 4 : ℝ) * min (R : ℝ) (1 / θ)
            ≤ (1 / 4 : ℝ) * (1 / θ) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
          _ = 1 / (4 * θ) := by ring
          _ ≤ (Nat.floor (1 / (2 * θ)) : ℝ) := hfl_ge
    linarith

/-- **Lemma 16 (Active-coordinate lower bound, general `M ≥ 2`)**:
for `2 ≤ M`, `2 ≤ K`, `1 ≤ R`, `0 < L`, `0 ≤ ζStar`, and `0 ≤ η ≤ 1 / L`, running deterministic
Local SGD on `tauZeroActiveGrad M L ζStar` yields `sbar_T ≤ 0` and
`huberSplit L sbar_T - huberSplit L 0 ≥ (1 / 331776) * min (ζStar^2 / L) (L * K^2 * η^2 *
ζStar^2 * min ((R * K * η * L)^2) 1)`. -/
theorem tauZeroActive_lower_bound {M K R : ℕ} (hM : 2 ≤ M) (hK : 2 ≤ K) (hR : 1 ≤ R)
    {L ζStar η : ℝ} (hL : 0 < L) (hζ : 0 ≤ ζStar) (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) :
    let sbar := detGhostIter (tauZeroActiveGrad M L ζStar) K η (K * R) 0
    sbar ≤ 0 ∧
      (1 / 331776 : ℝ) * min (ζStar ^ 2 / L)
          (L * (K : ℝ) ^ 2 * η ^ 2 * ζStar ^ 2 *
            min (((R : ℝ) * (K : ℝ) * η * L) ^ 2) 1) ≤
        huberSplit L sbar - huberSplit L 0 := by
  intro sbar
  have hM_pos : 0 < M := by omega
  have hK_pos : 0 < K := by omega
  have hηL_mul : η * L ≤ 1 := (le_div_iff₀ hL).mp hηL
  let ζ₁ := tauZeroSlope M ζStar
  have hζ₁_bounds := tauZeroSlope_bounds hM hζ
  let a : ℝ := 1 - η * L / 2
  let b : ℝ := 1 - η * L
  have ha0 : 0 ≤ a := by dsimp only [a]; linarith
  have ha1 : a ≤ 1 := by dsimp only [a]; nlinarith [mul_nonneg hη0 hL.le]
  have hb0 : 0 ≤ b := by dsimp only [b]; linarith
  have hb1 : b ≤ 1 := by dsimp only [b]; nlinarith [mul_nonneg hη0 hL.le]
  let AK : ℝ := ((M / 2 : ℕ) * b ^ K + ((M - M / 2 : ℕ) : ℝ) * a ^ K) / (M : ℝ)
  let ΔK : ℝ := ((M / 2 : ℕ) : ℝ) / (M : ℝ) * (ζ₁ / L) * (1 + b ^ K - 2 * a ^ K)
  have hsbar_le_comp := tauZeroActive_round_le (ζStar := ζStar) hM hK hL hη0 hηL R
  have hphi := phi_drift_nonneg_and_lower hK (mul_nonneg hη0 hL.le) hηL_mul
  have hΔ_nonneg : 0 ≤ ΔK :=
    mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg M))
      (div_nonneg (hζ.trans hζ₁_bounds.1) hL.le)) hphi.1
  have hAK_nonneg : 0 ≤ AK :=
    div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb0 K))
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha0 K))) (Nat.cast_nonneg M)
  have hsbar_nonpos : sbar ≤ 0 :=
    hsbar_le_comp.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hΔ_nonneg)
      (Finset.sum_nonneg fun j _ ↦ pow_nonneg hAK_nonneg j))
  refine ⟨hsbar_nonpos, ?_⟩
  let θ : ℝ := (K : ℝ) * η * L
  have hθ0 : 0 ≤ θ := by positivity
  by_cases hθ_zero : θ = 0
  · have hη_zero : η = 0 := by
      rcases mul_eq_zero.mp hθ_zero with hKη | hL0
      · rcases mul_eq_zero.mp hKη with hK' | hη'
        · exact absurd hK' (Nat.cast_ne_zero.mpr hK_pos.ne')
        · exact hη'
      · exact absurd hL0 hL.ne'
    subst hη_zero
    simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_le_one, inf_of_le_left, huberSplit_zero, sub_zero]
    rw [min_eq_right (div_nonneg (sq_nonneg ζStar) hL.le), mul_zero,
      huberSplit_of_nonpos hsbar_nonpos]
    positivity
  have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ_zero)
  have h1_sub_AK : 1 - AK ≤ θ := by
    have hpow_le : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 1 - x ^ K ≤ (K : ℝ) * (1 - x) := fun x hx0 hx1 ↦ by
      rw [show (1 : ℝ) - x ^ K = 1 ^ K - x ^ K by rw [one_pow], pow_sub_pow_eq 1 x K,
        mul_comm (K : ℝ) (1 - x)]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hx1)
      have hsum : ∑ j ∈ Finset.range K, (1 : ℝ) ^ j * x ^ (K - 1 - j) ≤
          ∑ _j ∈ Finset.range K, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ by simpa only [one_pow, one_mul] using pow_le_one₀ hx0 hx1
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hsum
    have hcast : ((M / 2 : ℕ) : ℝ) + ((M - M / 2 : ℕ) : ℝ) = M := by
      exact_mod_cast (by omega : M / 2 + (M - M / 2) = M)
    have hM_pos' : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    rw [show 1 - AK = (((M / 2 : ℕ) : ℝ) * (1 - b ^ K) +
        ((M - M / 2 : ℕ) : ℝ) * (1 - a ^ K)) / (M : ℝ) by
      dsimp only [AK]; field_simp [hM_pos'.ne']; rw [← hcast]; ring, div_le_iff₀ hM_pos']
    have hKb : 1 - b ^ K ≤ θ := by simpa [b, θ, mul_assoc] using hpow_le b hb0 hb1
    have hKa : 1 - a ^ K ≤ θ :=
      (hpow_le a ha0 ha1).trans (by dsimp [a, θ]; nlinarith [mul_nonneg hη0 hL.le])
    nlinarith [Nat.cast_nonneg (α := ℝ) (M / 2), Nat.cast_nonneg (α := ℝ) (M - M / 2)]
  have hk_ratio : (1 / 3 : ℝ) ≤ ((M / 2 : ℕ) : ℝ) / (M : ℝ) := by
    have hle : (M : ℝ) ≤ 3 * ((M / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ 3 * (M / 2))
    rw [le_div_iff₀ (Nat.cast_pos.mpr hM_pos)]; linarith
  have hΔ_ge : (1 / 36 : ℝ) * (ζStar / L) * min (θ ^ 2) 1 ≤ ΔK := by
    have hkζ : (1 / 3 : ℝ) * ζStar ≤ ((M / 2 : ℕ) : ℝ) / (M : ℝ) * ζ₁ :=
      mul_le_mul hk_ratio hζ₁_bounds.1 hζ (by positivity)
    have hmul1 : (1 / 3 : ℝ) * (ζStar / L) ≤ ((M / 2 : ℕ) : ℝ) / (M : ℝ) * (ζ₁ / L) := by
      calc (1 / 3 : ℝ) * (ζStar / L) = ((1 / 3 : ℝ) * ζStar) / L := by ring
        _ ≤ (((M / 2 : ℕ) : ℝ) / (M : ℝ) * ζ₁) / L := div_le_div_of_nonneg_right hkζ hL.le
        _ = ((M / 2 : ℕ) : ℝ) / (M : ℝ) * (ζ₁ / L) := by ring
    have h12_nn : 0 ≤ (1 / 12 : ℝ) * min (θ ^ 2) 1 := by positivity
    have hmz_nn : 0 ≤ ((M / 2 : ℕ) : ℝ) / (M : ℝ) * (ζ₁ / L) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg M))
        (div_nonneg (hζ.trans hζ₁_bounds.1) hL.le)
    calc (1 / 36 : ℝ) * (ζStar / L) * min (θ ^ 2) 1
        = ((1 / 3 : ℝ) * (ζStar / L)) * ((1 / 12 : ℝ) * min (θ ^ 2) 1) := by ring
      _ ≤ ΔK := mul_le_mul hmul1 (by simpa [θ, mul_assoc] using hphi.2) h12_nn hmz_nn
  have hneg_comp_ge :
      (1 / 288 : ℝ) * (ζStar / L) * min 1 (min θ ((R : ℝ) * θ ^ 2)) ≤
        ΔK * ∑ r ∈ Finset.range R, AK ^ r := by
    by_cases hθ1 : θ ≤ 1
    · have hΔ_case : (1 / 36 : ℝ) * (ζStar / L) * θ ^ 2 ≤ ΔK := by
        simpa [min_eq_left (by nlinarith : θ ^ 2 ≤ 1)] using hΔ_ge
      have hsum_case := tauZeroActive_sum_geom_ge hR hAK_nonneg h1_sub_AK hθ_pos
      have hmin_eq : min 1 (min θ ((R : ℝ) * θ ^ 2)) ≤ θ ^ 2 * min (R : ℝ) (1 / θ) := by
        have hθdiv : θ ^ 2 * (1 / θ) = θ := by field_simp [hθ_pos.ne']
        rw [mul_min_of_nonneg _ _ (sq_nonneg θ), hθdiv, mul_comm (θ ^ 2) (R : ℝ)]
        exact (min_le_right _ _).trans (by rw [min_comm])
      calc (1 / 288 : ℝ) * (ζStar / L) * min 1 (min θ ((R : ℝ) * θ ^ 2))
          ≤ (1 / 288 : ℝ) * (ζStar / L) * (θ ^ 2 * min (R : ℝ) (1 / θ)) :=
              mul_le_mul_of_nonneg_left hmin_eq (by positivity)
        _ = ((1 / 36 : ℝ) * (ζStar / L) * θ ^ 2) * ((1 / 8 : ℝ) * min (R : ℝ) (1 / θ)) := by ring
        _ ≤ ΔK * ∑ r ∈ Finset.range R, AK ^ r :=
            mul_le_mul hΔ_case hsum_case (by positivity) hΔ_nonneg
    · push Not at hθ1
      have hΔ_case : (1 / 36 : ℝ) * (ζStar / L) ≤ ΔK := by
        simpa [min_eq_right (by nlinarith : 1 ≤ θ ^ 2)] using hΔ_ge
      have hsum_case : 1 ≤ ∑ r ∈ Finset.range R, AK ^ r := by
        calc (1 : ℝ) = AK ^ 0 := (pow_zero AK).symm
          _ ≤ ∑ r ∈ Finset.range R, AK ^ r :=
            Finset.single_le_sum (fun r _ ↦ pow_nonneg hAK_nonneg r)
              (Finset.mem_range.mpr (by omega))
      calc (1 / 288 : ℝ) * (ζStar / L) * min 1 (min θ ((R : ℝ) * θ ^ 2))
          ≤ (1 / 288 : ℝ) * (ζStar / L) * 1 :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ ≤ (1 / 36 : ℝ) * (ζStar / L) * 1 := by nlinarith [div_nonneg hζ hL.le]
        _ ≤ ΔK * ∑ r ∈ Finset.range R, AK ^ r := mul_le_mul hΔ_case hsum_case zero_le_one hΔ_nonneg
  have hsbar_sq : ((1 / 288 : ℝ) * (ζStar / L) * min 1 (min θ ((R : ℝ) * θ ^ 2))) ^ 2 ≤
      sbar ^ 2 := by
    have hle : (1 / 288 : ℝ) * (ζStar / L) * min 1 (min θ ((R : ℝ) * θ ^ 2)) ≤ -sbar := by linarith
    have hnn : 0 ≤ (1 / 288 : ℝ) * (ζStar / L) * min 1 (min θ ((R : ℝ) * θ ^ 2)) :=
      mul_nonneg (by positivity) (le_min zero_le_one (le_min hθ0 (by positivity)))
    simpa only [neg_sq] using pow_le_pow_left₀ hnn hle 2
  rw [huberSplit_of_nonpos hsbar_nonpos, huberSplit_zero, sub_zero]
  have hmin_sq :
      min (ζStar ^ 2 / L) (L * (K : ℝ) ^ 2 * η ^ 2 * ζStar ^ 2 *
        min (((R : ℝ) * (K : ℝ) * η * L) ^ 2) 1) ≤
      (ζStar ^ 2 / L) * (min 1 (min θ ((R : ℝ) * θ ^ 2))) ^ 2 := by
    have hsq_min : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (min u v) ^ 2 = min (u ^ 2) (v ^ 2) :=
      fun u v hu hv ↦ by
        rcases le_total u v with h | h
        · simp [min_eq_left h, min_eq_left (pow_le_pow_left₀ hu h 2)]
        · simp [min_eq_right h, min_eq_right (pow_le_pow_left₀ hv h 2)]
    have hid1 : (ζStar ^ 2 / L) * θ ^ 2 = L * (K : ℝ) ^ 2 * η ^ 2 * ζStar ^ 2 := by
      dsimp only [θ]; field_simp [hL.ne']
    have hid2 : (ζStar ^ 2 / L) * ((R : ℝ) ^ 2 * θ ^ 4) =
        L * (K : ℝ) ^ 2 * η ^ 2 * ζStar ^ 2 * ((R : ℝ) * (K : ℝ) * η * L) ^ 2 := by
      dsimp only [θ]; field_simp [hL.ne']
    have hrhs : (ζStar ^ 2 / L) * (min 1 (min θ ((R : ℝ) * θ ^ 2))) ^ 2 =
        min (ζStar ^ 2 / L) (min (L * (K : ℝ) ^ 2 * η ^ 2 * ζStar ^ 2)
          (L * (K : ℝ) ^ 2 * η ^ 2 * ζStar ^ 2 * ((R : ℝ) * (K : ℝ) * η * L) ^ 2)) := by
      rw [hsq_min 1 (min θ ((R : ℝ) * θ ^ 2)) zero_le_one (le_min hθ0 (by positivity)),
        hsq_min θ ((R : ℝ) * θ ^ 2) hθ0 (by positivity), one_pow,
        show ((R : ℝ) * θ ^ 2) ^ 2 = (R : ℝ) ^ 2 * θ ^ 4 by ring,
        mul_min_of_nonneg _ _ (by positivity), mul_one,
        mul_min_of_nonneg _ _ (by positivity), hid1, hid2]
    rw [hrhs]
    refine min_le_min le_rfl ?_
    rw [min_comm (((R : ℝ) * (K : ℝ) * η * L) ^ 2) 1, mul_min_of_nonneg _ _ (by positivity),
      mul_one]
  have hconst_eq : (1 / 331776 : ℝ) * ((ζStar ^ 2 / L) * (min 1 (min θ ((R : ℝ) * θ ^ 2))) ^ 2) =
      (L / 4) * ((1 / 288 : ℝ) * (ζStar / L) * min 1 (min θ ((R : ℝ) * θ ^ 2))) ^ 2 := by
    field_simp [hL.ne']; ring
  calc (1 / 331776 : ℝ) * min (ζStar ^ 2 / L)
        (L * (K : ℝ) ^ 2 * η ^ 2 * ζStar ^ 2 * min (((R : ℝ) * (K : ℝ) * η * L) ^ 2) 1)
      ≤ (1 / 331776 : ℝ) * ((ζStar ^ 2 / L) * (min 1 (min θ ((R : ℝ) * θ ^ 2))) ^ 2) :=
          mul_le_mul_of_nonneg_left hmin_sq (by positivity)
    _ = (L / 4) * ((1 / 288 : ℝ) * (ζStar / L) * min 1 (min θ ((R : ℝ) * θ ^ 2))) ^ 2 := hconst_eq
    _ ≤ (L / 4) * sbar ^ 2 := mul_le_mul_of_nonneg_left hsbar_sq (by positivity)

/-- Two-client (`M = 2`) specialization of Lemma 16. -/
theorem tauZeroActive_lower_bound_two {K R : ℕ} (hK : 2 ≤ K) (hR : 1 ≤ R)
    {L ζStar η : ℝ} (hL : 0 < L) (hζ : 0 ≤ ζStar) (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) :
    let sbar := detGhostIter (tauZeroActiveGrad 2 L ζStar) K η (K * R) 0
    sbar ≤ 0 ∧
      (1 / 331776 : ℝ) * min (ζStar ^ 2 / L)
          (L * (K : ℝ) ^ 2 * η ^ 2 * ζStar ^ 2 * min (((R : ℝ) * (K : ℝ) * η * L) ^ 2) 1) ≤
        huberSplit L sbar - huberSplit L 0 :=
  tauZeroActive_lower_bound (le_refl 2) hK hR hL hζ hη0 hηL

/-- Exact scalar closed form `(1 - η μ) ^ t * c` for deterministic Local SGD on any shared
1D quadratic `(μ / 2) * (x + c) ^ 2`. -/
theorem detGhostIter_quad1D_eq {M : ℕ} (hM : 0 < M) (K : ℕ) (η μ c : ℝ) :
    ∀ t : ℕ,
      detGhostIter (fun (_ : Fin M) (v : EuclideanSpace ℝ (Fin 1)) ↦
          (μ * (v 0 + c)) • EuclideanSpace.single 0 (1 : ℝ)) K η t 0 + c =
        (1 - η * μ) ^ t * c := by
  let grad1 : Fin M → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ v ↦ (μ * (v 0 + c)) • EuclideanSpace.single 0 (1 : ℝ)
  have hagree : ∀ (t : ℕ) (m : Fin M),
      detLocalSGD grad1 K η t m 0 = detGhostIter grad1 K η t 0 := by
    intro t
    induction t with
    | zero => intro m; simp [detLocalSGD_zero, detGhostIter_zero]
    | succ t ih =>
      intro m
      rw [detLocalSGD_succ, detGhostIter_succ grad1 K η t hM]
      have hstep : ∀ n : Fin M,
          (detLocalSGD grad1 K η t n - η • grad1 n (detLocalSGD grad1 K η t n)) 0 =
            detGhostIter grad1 K η t 0 - η * (μ * (detGhostIter grad1 K η t 0 + c)) :=
        fun n ↦ by simp [grad1, ih n]
      have hgrad_avg : finAvgVec (fun n : Fin M ↦ grad1 n (detLocalSGD grad1 K η t n)) 0 =
          μ * (detGhostIter grad1 K η t 0 + c) := by
        have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
        have hconst : (fun n : Fin M ↦ grad1 n (detLocalSGD grad1 K η t n)) =
            fun _ : Fin M ↦ (μ * (detGhostIter grad1 K η t 0 + c)) •
              EuclideanSpace.single 0 (1 : ℝ) := by
          ext n i; simp [grad1, ih n]
        rw [hconst, finAvgVec_const]; simp
      split_ifs
      · simp only [finAvgVec_apply, finAvg_def, hstep, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad_avg]
        have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
        field_simp [hM_ne]
      · rw [hstep m, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad_avg]
  intro t
  induction t with
  | zero => simp [detGhostIter_zero]
  | succ t ih =>
    rw [detGhostIter_succ grad1 K η t hM]
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    have hconst : (fun n : Fin M ↦ grad1 n (detLocalSGD grad1 K η t n)) =
        fun _ : Fin M ↦ (μ * (detGhostIter grad1 K η t 0 + c)) •
          EuclideanSpace.single 0 (1 : ℝ) := by
      ext n i; simp [grad1, hagree t n]
    rw [hconst, finAvgVec_const]
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    calc detGhostIter grad1 K η t 0 - η * (μ * (detGhostIter grad1 K η t 0 + c) * 1) + c
        = (1 - η * μ) * (detGhostIter grad1 K η t 0 + c) := by ring
      _ = (1 - η * μ) * ((1 - η * μ) ^ t * c) := by rw [ih]
      _ = (1 - η * μ) ^ (t + 1) * c := by rw [pow_succ']; ring

/-- **Lemma 17 (Auxiliary-coordinate lower bound)**: for `0 < M`,
`1 ≤ K`, `1 ≤ R`, `0 ≤ μ`, and all `η ≤ 1 / (2 * μ * K * R)` (when `0 < μ`, or all `η : ℝ` when
`μ = 0`), `(μ / 2) * (u_T + B / 3)^2 ≥ (1 / 72) * μ * B ^ 2`. -/
theorem tauZeroAux_lower_bound {M K R : ℕ} (hM : 0 < M) (hK : 1 ≤ K) (hR : 1 ≤ R)
    {μ : ℝ} (hμ : 0 ≤ μ) (B η : ℝ) (hη : 0 < μ → η ≤ 1 / (2 * μ * (K : ℝ) * (R : ℝ))) :
    let ubar := detGhostIter (fun (_ : Fin M) (v : EuclideanSpace ℝ (Fin 1)) ↦
      (μ * (v 0 + B / 3)) • EuclideanSpace.single 0 (1 : ℝ)) K η (K * R) 0
    (1 / 72 : ℝ) * μ * B ^ 2 ≤ (μ / 2) * (ubar + B / 3) ^ 2 := by
  intro ubar
  rw [show ubar + B / 3 = (1 - η * μ) ^ (K * R) * (B / 3) from
    detGhostIter_quad1D_eq hM K η μ (B / 3) (K * R)]
  rcases hμ.eq_or_lt with rfl | hμ_pos
  · simp
  · have hη_le := hη hμ_pos
    have hKR_pos : (0 : ℝ) < (K : ℝ) * (R : ℝ) := by positivity
    have hpow_ge : (1 / 2 : ℝ) ≤ (1 - η * μ) ^ (K * R) := by
      by_cases hη0 : η ≤ 0
      · exact (by norm_num : (1 / 2 : ℝ) ≤ 1).trans (one_le_pow₀ (by nlinarith))
      · push Not at hη0
        have hημ : η * μ ≤ 1 / (2 * ((K : ℝ) * (R : ℝ))) := by
          rw [le_div_iff₀ (by positivity)] at hη_le ⊢; nlinarith
        have hKR1 : (1 : ℝ) ≤ (K : ℝ) * (R : ℝ) := by exact_mod_cast (Nat.mul_pos hK hR)
        have hbase0 : 0 ≤ 1 - 1 / (2 * ((K : ℝ) * (R : ℝ))) := by
          have : 1 / (2 * ((K : ℝ) * (R : ℝ))) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        have hbern := one_add_mul_sub_le_pow
          (by linarith : (-1 : ℝ) ≤ 1 - 1 / (2 * ((K : ℝ) * (R : ℝ)))) (K * R)
        have hsimp : 1 + ((K * R : ℕ) : ℝ) * ((1 - 1 / (2 * ((K : ℝ) * (R : ℝ)))) - 1) = 1 / 2 := by
          push_cast; field_simp [hKR_pos.ne']; ring
        rw [hsimp] at hbern
        exact hbern.trans (pow_le_pow_left₀ hbase0 (by linarith) (K * R))
    have hsq2 : (1 / 4 : ℝ) ≤ ((1 - η * μ) ^ (K * R)) ^ 2 := by
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hpow_ge 2
      nlinarith
    have hsq : (1 / 4 : ℝ) * (B / 3) ^ 2 ≤ ((1 - η * μ) ^ (K * R) * (B / 3)) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hsq2 (sq_nonneg _)
    nlinarith [hμ_pos.le]

/-- **Lemma 18 (Guard-coordinate lower bound)**: for `0 < M`,
`0 ≤ H`, and either `η ≤ 0` or `0 < H ∧ η > 2 / H`,
`(H / 2) * (v_T + B / 3)^2 ≥ (1 / 18) * H * B ^ 2`. -/
theorem tauZeroGuard_lower_bound {M K R : ℕ} (hM : 0 < M) {H : ℝ} (hH : 0 ≤ H) (B η : ℝ)
    (hη : η ≤ 0 ∨ (0 < H ∧ 2 / H < η)) :
    let vbar := detGhostIter (fun (_ : Fin M) (v : EuclideanSpace ℝ (Fin 1)) ↦
      (H * (v 0 + B / 3)) • EuclideanSpace.single 0 (1 : ℝ)) K η (K * R) 0
    (1 / 18 : ℝ) * H * B ^ 2 ≤ (H / 2) * (vbar + B / 3) ^ 2 := by
  intro vbar
  rw [show vbar + B / 3 = (1 - η * H) ^ (K * R) * (B / 3) from
    detGhostIter_quad1D_eq hM K η H (B / 3) (K * R)]
  have hsq1 : (1 : ℝ) ≤ (1 - η * H) ^ 2 := by
    rcases hη with hη0 | ⟨hH_pos, hηH⟩
    · nlinarith [show (1 : ℝ) ≤ 1 - η * H by nlinarith]
    · have : 2 < η * H := (div_lt_iff₀ hH_pos).mp hηH; nlinarith
  have hpow_sq : (1 : ℝ) ≤ ((1 - η * H) ^ (K * R)) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm (K * R) 2, pow_mul]; exact one_le_pow₀ hsq1
  rw [mul_pow]; nlinarith [le_mul_of_one_le_left (sq_nonneg (B / 3)) hpow_sq]

end TauZeroLemmas

/-! ### 3. Construction and Proof of Theorem 10 (`thm:tau-zero-lower`) -/

section TauZeroTheorem

/-- Target rate `\mathcal{T} = \min\{H B^2, \zeta_\star^2 / H, (H \zeta_\star^2 B^4)^{1/3} /
R^{2/3}\}` in Theorem 10. -/
def tauZeroTarget (R : ℕ) (H B ζStar : ℝ) : ℝ :=
  min (H * B ^ 2) (min (ζStar ^ 2 / H)
    ((H * ζStar ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / (R : ℝ) ^ (2 / 3 : ℝ)))

/-- Definitional formula for `tauZeroTarget`. -/
theorem tauZeroTarget_def (R : ℕ) (H B ζStar : ℝ) :
    tauZeroTarget R H B ζStar = min (H * B ^ 2) (min (ζStar ^ 2 / H)
      ((H * ζStar ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / (R : ℝ) ^ (2 / 3 : ℝ))) := by rfl

/-- Auxiliary-coordinate curvature `\mu = \mathcal{T} / (4 B^2)` (guarded at `H = 0` or `B = 0`). -/
def tauZeroAuxCurv (R : ℕ) (H B ζStar : ℝ) : ℝ :=
  if 0 < H ∧ 0 < B then tauZeroTarget R H B ζStar / (4 * B ^ 2) else 0

/-- Definitional formula for `tauZeroAuxCurv`. -/
theorem tauZeroAuxCurv_def (R : ℕ) (H B ζStar : ℝ) :
    tauZeroAuxCurv R H B ζStar =
      if 0 < H ∧ 0 < B then tauZeroTarget R H B ζStar / (4 * B ^ 2) else 0 := by rfl

/-- Shared global minimizer `x^\star = (0, -B / 3, -B / 3)` in `EuclideanSpace ℝ (Fin 3)`. -/
def tauZeroOpt (B : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (0 : ℝ) • EuclideanSpace.single 0 1 + (-B / 3) • EuclideanSpace.single 1 1 +
    (-B / 3) • EuclideanSpace.single 2 1

/-- Definitional formula for `tauZeroOpt`. -/
theorem tauZeroOpt_def (B : ℝ) :
    tauZeroOpt B = (0 : ℝ) • EuclideanSpace.single 0 1 +
      (-B / 3) • EuclideanSpace.single 1 1 + (-B / 3) • EuclideanSpace.single 2 1 := by rfl

/-- Client `m`'s objective `F_m(s, u, v) = g(s) + shift_m s + q(u) + h(v)` on
`EuclideanSpace ℝ (Fin 3)`. -/
def tauZeroClientObj (M R : ℕ) (H B ζStar : ℝ) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  huberSplit (H / 2) (x 0) + tauZeroActiveShift M ζStar m * x 0 +
    (tauZeroAuxCurv R H B ζStar / 2) * (x 1 + B / 3) ^ 2 + (H / 2) * (x 2 + B / 3) ^ 2

/-- Definitional formula for `tauZeroClientObj`. -/
theorem tauZeroClientObj_def (M R : ℕ) (H B ζStar : ℝ) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin 3)) :
    tauZeroClientObj M R H B ζStar m x =
      huberSplit (H / 2) (x 0) + tauZeroActiveShift M ζStar m * x 0 +
        (tauZeroAuxCurv R H B ζStar / 2) * (x 1 + B / 3) ^ 2 +
        (H / 2) * (x 2 + B / 3) ^ 2 := by rfl

/-- Client `m`'s gradient `\nabla F_m(s, u, v)` on `EuclideanSpace ℝ (Fin 3)`. -/
def tauZeroClientGrad (M R : ℕ) (H B ζStar : ℝ) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (huberSplitDeriv (H / 2) (x 0) + tauZeroActiveShift M ζStar m) •
      EuclideanSpace.single 0 1 +
    (tauZeroAuxCurv R H B ζStar * (x 1 + B / 3)) • EuclideanSpace.single 1 1 +
    (H * (x 2 + B / 3)) • EuclideanSpace.single 2 1

/-- Definitional formula for `tauZeroClientGrad`. -/
theorem tauZeroClientGrad_def (M R : ℕ) (H B ζStar : ℝ) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin 3)) :
    tauZeroClientGrad M R H B ζStar m x =
      (huberSplitDeriv (H / 2) (x 0) + tauZeroActiveShift M ζStar m) •
          EuclideanSpace.single 0 1 +
        (tauZeroAuxCurv R H B ζStar * (x 1 + B / 3)) • EuclideanSpace.single 1 1 +
        (H * (x 2 + B / 3)) • EuclideanSpace.single 2 1 := by rfl

/-- Deterministic `M`-client `\tau = 0` lower-bound instance on `EuclideanSpace ℝ (Fin 3)`. -/
def tauZeroInstance (M R : ℕ) (H B ζStar : ℝ) : ProblemInstance M 3 (Fin M) :=
  ProblemInstance.ofDeterministic (tauZeroClientObj M R H B ζStar)
    (tauZeroClientGrad M R H B ζStar)

/-- Definitional formula for `tauZeroInstance`. -/
theorem tauZeroInstance_def (M R : ℕ) (H B ζStar : ℝ) :
    tauZeroInstance M R H B ζStar =
      ProblemInstance.ofDeterministic (tauZeroClientObj M R H B ζStar)
        (tauZeroClientGrad M R H B ζStar) := by rfl

private lemma tauZeroTarget_nonneg {R : ℕ} {H B ζStar : ℝ} (hH : 0 ≤ H) :
    0 ≤ tauZeroTarget R H B ζStar := by
  rw [tauZeroTarget_def]
  exact le_min (mul_nonneg hH (sq_nonneg B)) (le_min (div_nonneg (sq_nonneg _) hH)
    (div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (Nat.cast_nonneg R) _)))

private lemma tauZeroAuxCurv_bounds {R : ℕ} {H B ζStar : ℝ} (hH : 0 ≤ H) :
    0 ≤ tauZeroAuxCurv R H B ζStar ∧ tauZeroAuxCurv R H B ζStar ≤ H / 4 := by
  rw [tauZeroAuxCurv_def]; split_ifs with hHB
  · have hT0 := tauZeroTarget_nonneg (R := R) (B := B) (ζStar := ζStar) hH
    have hT_le : tauZeroTarget R H B ζStar ≤ H * B ^ 2 := min_le_left _ _
    have h4B2 : (0 : ℝ) < 4 * B ^ 2 := by positivity [hHB.2]
    exact ⟨div_nonneg hT0 h4B2.le, (div_le_iff₀ h4B2).mpr (by nlinarith)⟩
  · exact ⟨le_rfl, by linarith⟩

@[simp]
private lemma tauZeroOpt_coord0 (B : ℝ) : tauZeroOpt B 0 = 0 := by simp [tauZeroOpt_def]

@[simp]
private lemma tauZeroOpt_coord1 (B : ℝ) : tauZeroOpt B 1 = -B / 3 := by simp [tauZeroOpt_def]

@[simp]
private lemma tauZeroOpt_coord2 (B : ℝ) : tauZeroOpt B 2 = -B / 3 := by simp [tauZeroOpt_def]

private lemma norm_tauZeroOpt_le {B : ℝ} (hB : 0 ≤ B) : ‖tauZeroOpt B‖ ≤ B := by
  have hsq : ‖tauZeroOpt B‖ ^ 2 ≤ B ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [tauZeroOpt_coord0, tauZeroOpt_coord1, tauZeroOpt_coord2, RCLike.inner_apply,
      conj_trivial, mul_zero, zero_add]
    nlinarith [sq_nonneg B]
  nlinarith [norm_nonneg (tauZeroOpt B)]

private lemma convexOn_half_sq_coord {d : ℕ} (k : Fin d) {lam : ℝ} (hlam : 0 ≤ lam) (c : ℝ) :
    ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * (x k + c) ^ 2) :=
  convexOn_coord (f := fun s ↦ (lam / 2) * (s + c) ^ 2) k
    ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      have hb' : b = 1 - a := by linarith
      have hid : a * ((lam / 2) * (s + c) ^ 2) + b * ((lam / 2) * (t + c) ^ 2) -
          (lam / 2) * ((a * s + b * t) + c) ^ 2 = (lam / 2) * (a * b) * (s - t) ^ 2 := by
        rw [hb']; ring
      nlinarith [mul_nonneg (div_nonneg hlam zero_le_two) (mul_nonneg ha hb), sq_nonneg (s - t)]⟩

private lemma hasLipschitzGrad_half_sq_coord {d : ℕ} (k : Fin d) {lam : ℝ} (hlam : 0 ≤ lam)
    (c : ℝ) :
    TauCeti.HasLipschitzGrad lam
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * (x k + c) ^ 2)
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (lam * (x k + c)) • EuclideanSpace.single k 1) :=
  hasLipschitzGrad_coord (f := fun s ↦ (lam / 2) * (s + c) ^ 2)
    (f' := fun s ↦ lam * (s + c)) k hlam
    (fun s ↦ by
      have h2 := (((hasDerivAt_id s).add_const c).pow 2).const_mul (lam / 2)
      refine h2.congr_deriv ?_; simp [pow_one]; ring)
    (fun s₁ s₂ ↦ by
      rw [show lam * (s₁ + c) - lam * (s₂ + c) = lam * (s₁ - s₂) by ring, abs_mul,
        abs_of_nonneg hlam])

private lemma globalObj_tauZeroInstance {M R : ℕ} (hM : 0 < M) (H B ζStar : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (tauZeroInstance M R H B ζStar).globalObj x =
      huberSplit (H / 2) (x 0) + (tauZeroAuxCurv R H B ζStar / 2) * (x 1 + B / 3) ^ 2 +
        (H / 2) * (x 2 + B / 3) ^ 2 := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [ProblemInstance.globalObj_def]
  have hpt : (fun m : Fin M ↦ (tauZeroInstance M R H B ζStar).F m x) =
      fun m : Fin M ↦ (huberSplit (H / 2) (x 0) + (tauZeroAuxCurv R H B ζStar / 2) *
          (x 1 + B / 3) ^ 2 + (H / 2) * (x 2 + B / 3) ^ 2) +
        tauZeroActiveShift M ζStar m * x 0 := by
    ext m; rw [tauZeroInstance_def, ProblemInstance.ofDeterministic_F, tauZeroClientObj_def]; ring
  rw [hpt, finAvg_add, finAvg_const, finAvg_mul_const, finAvg_tauZeroActiveShift, zero_mul,
    add_zero]

/-- Membership of `tauZeroInstance M R H B ζStar` in `\mathcal{P}^{H, B, \sigma}_{\zeta_\star, 0}`
at `tauZeroOpt B`. -/
theorem inZetaStarTauClassAt_tauZeroInstance {M R : ℕ} (hM : 2 ≤ M)
    {H B σ ζStar : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) (hσ : 0 ≤ σ) (hζ : 0 ≤ ζStar) :
    InZetaStarTauClassAt (tauZeroInstance M R H B ζStar) H B σ ζStar 0 (tauZeroOpt B) := by
  have hM_pos : 0 < M := by omega
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM_pos
  have hμ := tauZeroAuxCurv_bounds (R := R) (B := B) (ζStar := ζStar) hH
  have hμH : tauZeroAuxCurv R H B ζStar ≤ H := hμ.2.trans (by linarith)
  have hconv_lin : ∀ a : ℝ, ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 3) ↦ a * x 0) :=
    fun a ↦ convexOn_coord (f := fun s ↦ a * s) 0
      ⟨convex_univ, fun s _ t _ α β _ _ _ ↦ by simp only [smul_eq_mul]; nlinarith⟩
  have hconv : ∀ m : Fin M, ConvexOn ℝ univ (tauZeroClientObj M R H B ζStar m) := fun m ↦ by
    have heq : tauZeroClientObj M R H B ζStar m = fun x ↦
        ((huberSplit (H / 2) (x 0) + tauZeroActiveShift M ζStar m * x 0) +
          (tauZeroAuxCurv R H B ζStar / 2) * (x 1 + B / 3) ^ 2) +
          (H / 2) * (x 2 + B / 3) ^ 2 := by ext x; rw [tauZeroClientObj_def]
    rw [heq]
    exact (((convexOn_coord 0 (convexOn_huberSplit (by linarith))).add
      (hconv_lin _)).add (convexOn_half_sq_coord 1 hμ.1 (B / 3))).add
        (convexOn_half_sq_coord 2 hH (B / 3))
  have hsmooth : ∀ m : Fin M,
      TauCeti.HasLipschitzGrad H (tauZeroClientObj M R H B ζStar m)
        (tauZeroClientGrad M R H B ζStar m) := fun m ↦ by
    have h0 := hasLipschitzGrad_coord (d := 3)
      (f := fun s ↦ huberSplit (H / 2) s + tauZeroActiveShift M ζStar m * s)
      (f' := fun s ↦ huberSplitDeriv (H / 2) s + tauZeroActiveShift M ζStar m)
      0 (by linarith : 0 ≤ H / 2)
      (fun s ↦ (hasDerivAt_huberSplit (H / 2) s).add
        (by simpa using (hasDerivAt_id s).const_mul (tauZeroActiveShift M ζStar m)))
      (fun s₁ s₂ ↦ by
        simpa [add_sub_add_right_eq_sub] using
          abs_huberSplitDeriv_sub_le (L := H / 2) (by linarith) s₁ s₂)
    have h1 := hasLipschitzGrad_half_sq_coord (d := 3) 1 hμ.1 (B / 3)
    have h2 := hasLipschitzGrad_half_sq_coord (d := 3) 2 hH (B / 3)
    refine ⟨hH, fun x ↦ ?_, fun x y ↦ ?_⟩
    · refine (((h0.hasFDerivAt x).add (h1.hasFDerivAt x)).add (h2.hasFDerivAt x)).congr_fderiv ?_
      ext w; simp [tauZeroClientGrad_def]
    · have hdiff : tauZeroClientGrad M R H B ζStar m x - tauZeroClientGrad M R H B ζStar m y =
          (huberSplitDeriv (H / 2) (x 0) - huberSplitDeriv (H / 2) (y 0)) •
              EuclideanSpace.single 0 (1 : ℝ) +
            (tauZeroAuxCurv R H B ζStar * (x 1 - y 1)) • EuclideanSpace.single 1 (1 : ℝ) +
            (H * (x 2 - y 2)) • EuclideanSpace.single 2 (1 : ℝ) := by
        ext i; fin_cases i <;> simp [tauZeroClientGrad_def] <;> ring
      have hsq_le : ‖tauZeroClientGrad M R H B ζStar m x -
          tauZeroClientGrad M R H B ζStar m y‖ ^ 2 ≤ (H * ‖x - y‖) ^ 2 := by
        rw [hdiff, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Fin.isValue,
          smul_eq_mul, RCLike.inner_apply, conj_trivial]
        norm_num
        have hl0 : |huberSplitDeriv (H / 2) (x 0) - huberSplitDeriv (H / 2) (y 0)| ≤
            H * |x 0 - y 0| :=
          (abs_huberSplitDeriv_sub_le (by linarith) (x 0) (y 0)).trans
            (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
        have hl0_sq : (huberSplitDeriv (H / 2) (x 0) - huberSplitDeriv (H / 2) (y 0)) ^ 2 ≤
            H ^ 2 * (x 0 - y 0) ^ 2 := by
          simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hl0 2
        have hl1_sq : (tauZeroAuxCurv R H B ζStar * (x 1 - y 1)) ^ 2 ≤ H ^ 2 * (x 1 - y 1) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hμ.1 hμH 2) (sq_nonneg _)
        have hxy_sq : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 = ‖x - y‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
          simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]; ring
        nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
      nlinarith [norm_nonneg (tauZeroClientGrad M R H B ζStar m x -
        tauZeroClientGrad M R H B ζStar m y), mul_nonneg hH (norm_nonneg (x - y))]
  have hmin : IsMinOn (tauZeroInstance M R H B ζStar).globalObj univ (tauZeroOpt B) := fun x _ ↦ by
    change (tauZeroInstance M R H B ζStar).globalObj (tauZeroOpt B) ≤
      (tauZeroInstance M R H B ζStar).globalObj x
    rw [globalObj_tauZeroInstance hM_pos, globalObj_tauZeroInstance hM_pos]
    simp only [tauZeroOpt_coord0, tauZeroOpt_coord1, tauZeroOpt_coord2, huberSplit_zero,
      show (-B / 3 : ℝ) + B / 3 = 0 by ring, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero]
    have hg0 : 0 ≤ huberSplit (H / 2) (x 0) := by rw [huberSplit_def]; split_ifs <;> positivity
    positivity [hμ.1]
  have hP : InProblemClassAt (tauZeroInstance M R H B ζStar) H B σ (tauZeroOpt B) := by
    rw [tauZeroInstance_def]
    exact inProblemClassAt_ofDeterministic hM_pos hB hσ hconv hsmooth hmin (norm_tauZeroOpt_le hB)
  rw [inZetaStarTauClassAt_iff, hasOptHeterogeneity_iff, hasSecondOrderHeterogeneity_iff]
  refine ⟨hP, ⟨hζ, ?_⟩, ⟨le_rfl, fun x y ↦ ?_⟩⟩
  · have hnorm_grad : (fun m : Fin M ↦
        ‖(tauZeroInstance M R H B ζStar).gradF m (tauZeroOpt B)‖ ^ 2) =
        fun m : Fin M ↦ (tauZeroActiveShift M ζStar m) ^ 2 := by
      ext m; rw [tauZeroInstance_def, ProblemInstance.ofDeterministic_gradF, tauZeroClientGrad_def]
      simp only [tauZeroOpt_coord0, tauZeroOpt_coord1, tauZeroOpt_coord2, huberSplitDeriv_zero,
        zero_add, show (-B / 3 : ℝ) + B / 3 = 0 by ring, mul_zero, zero_smul, add_zero, norm_smul,
        PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs]
    rw [hnorm_grad]; exact (finAvg_tauZeroActiveShift_sq hM hζ).le
  · have hgrad_diff : ∀ m : Fin M,
        (tauZeroInstance M R H B ζStar).gradF m x -
          (tauZeroInstance M R H B ζStar).gradF m y =
        (huberSplitDeriv (H / 2) (x 0) - huberSplitDeriv (H / 2) (y 0)) •
            EuclideanSpace.single 0 (1 : ℝ) +
          (tauZeroAuxCurv R H B ζStar * (x 1 - y 1)) • EuclideanSpace.single 1 (1 : ℝ) +
          (H * (x 2 - y 2)) • EuclideanSpace.single 2 (1 : ℝ) := fun m ↦ by
      ext i; fin_cases i <;> simp [tauZeroInstance_def, tauZeroClientGrad_def] <;> ring
    have hglob_diff :
        (tauZeroInstance M R H B ζStar).globalGrad x -
          (tauZeroInstance M R H B ζStar).globalGrad y =
        (huberSplitDeriv (H / 2) (x 0) - huberSplitDeriv (H / 2) (y 0)) •
            EuclideanSpace.single 0 (1 : ℝ) +
          (tauZeroAuxCurv R H B ζStar * (x 1 - y 1)) • EuclideanSpace.single 1 (1 : ℝ) +
          (H * (x 2 - y 2)) • EuclideanSpace.single 2 (1 : ℝ) := by
      rw [ProblemInstance.globalGrad_def, ProblemInstance.globalGrad_def, ← finAvgVec_sub]
      simp_rw [hgrad_diff, finAvgVec_const]
    simp_rw [hgrad_diff, hglob_diff, sub_self, norm_zero, zero_pow two_ne_zero, finAvg_zero,
      zero_mul, le_refl]

/-- **Deterministic `\tau = 0` lower bound**: for all `2 ≤ M`,
`2 ≤ K`, `1 ≤ R`, `0 ≤ H`, `0 ≤ B`, `0 ≤ ζStar`, and **any** step-size `η : ℝ`,
`F(\bar{x}_{KR}) - F(x^\star) ≥ (1 / 165888) * min (H * B^2) (min (ζStar^2 / H)
((H * ζStar^2 * B^4)^(1/3) / R^(2/3)))`. -/
theorem tauZero_detGhostIter_subopt_ge {M K R : ℕ} (hM : 2 ≤ M) (hK : 2 ≤ K) (hR : 1 ≤ R)
    {H B ζStar : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) (hζ : 0 ≤ ζStar) (η : ℝ) :
    (1 / 165888 : ℝ) * tauZeroTarget R H B ζStar ≤
      (tauZeroInstance M R H B ζStar).globalObj
        (detGhostIter (tauZeroClientGrad M R H B ζStar) K η (K * R)) -
      (tauZeroInstance M R H B ζStar).globalObj (tauZeroOpt B) := by
  have hM_pos : 0 < M := by omega
  have hK_pos : 1 ≤ K := by omega
  have hobj_opt : (tauZeroInstance M R H B ζStar).globalObj (tauZeroOpt B) = 0 := by
    rw [globalObj_tauZeroInstance hM_pos]; simp [show (-B / 3 : ℝ) + B / 3 = 0 by ring]
  rw [hobj_opt, sub_zero, globalObj_tauZeroInstance hM_pos]
  have hc0 : detGhostIter (tauZeroClientGrad M R H B ζStar) K η (K * R) 0 =
      detGhostIter (tauZeroActiveGrad M (H / 2) ζStar) K η (K * R) 0 :=
    detGhostIter_coord_eq (tauZeroClientGrad M R H B ζStar) 0
      (fun m s ↦ huberSplitDeriv (H / 2) s + tauZeroActiveShift M ζStar m)
      (fun m x ↦ by simp [tauZeroClientGrad_def]) K η (K * R)
  have hc1 : detGhostIter (tauZeroClientGrad M R H B ζStar) K η (K * R) 1 =
      detGhostIter (fun (_ : Fin M) (v : EuclideanSpace ℝ (Fin 1)) ↦
        (tauZeroAuxCurv R H B ζStar * (v 0 + B / 3)) • EuclideanSpace.single 0 (1 : ℝ))
        K η (K * R) 0 :=
    detGhostIter_coord_eq (tauZeroClientGrad M R H B ζStar) 1
      (fun _ s ↦ tauZeroAuxCurv R H B ζStar * (s + B / 3))
      (fun m x ↦ by simp [tauZeroClientGrad_def]) K η (K * R)
  have hc2 : detGhostIter (tauZeroClientGrad M R H B ζStar) K η (K * R) 2 =
      detGhostIter (fun (_ : Fin M) (v : EuclideanSpace ℝ (Fin 1)) ↦
        (H * (v 0 + B / 3)) • EuclideanSpace.single 0 (1 : ℝ)) K η (K * R) 0 :=
    detGhostIter_coord_eq (tauZeroClientGrad M R H B ζStar) 2
      (fun _ s ↦ H * (s + B / 3)) (fun m x ↦ by simp [tauZeroClientGrad_def]) K η (K * R)
  have hg_nn : 0 ≤ huberSplit (H / 2)
      (detGhostIter (tauZeroClientGrad M R H B ζStar) K η (K * R) 0) := by
    rw [huberSplit_def]; split_ifs <;> positivity
  have hμ := tauZeroAuxCurv_bounds (R := R) (B := B) (ζStar := ζStar) hH
  have hq_nn : 0 ≤ (tauZeroAuxCurv R H B ζStar / 2) *
      (detGhostIter (tauZeroClientGrad M R H B ζStar) K η (K * R) 1 + B / 3) ^ 2 := by
    positivity [hμ.1]
  have hh_nn : 0 ≤ (H / 2) *
      (detGhostIter (tauZeroClientGrad M R H B ζStar) K η (K * R) 2 + B / 3) ^ 2 := by positivity
  rcases hH.eq_or_lt with rfl | hH_pos
  · have hT0 : tauZeroTarget R 0 B ζStar = 0 := by rw [tauZeroTarget_def]; simp
    rw [hT0, mul_zero]; linarith
  rcases hB.eq_or_lt with rfl | hB_pos
  · have hT0 : tauZeroTarget R H 0 ζStar = 0 := by
      have : 0 ≤ ζStar ^ 2 / H := by positivity
      rw [tauZeroTarget_def]; simp [this]
    rw [hT0, mul_zero]; linarith
  rcases hζ.eq_or_lt with rfl | hζ_pos
  · have hT0 : tauZeroTarget R H B 0 = 0 := by
      have : 0 ≤ H * B ^ 2 := by positivity
      rw [tauZeroTarget_def]; simp [this]
    rw [hT0, mul_zero]; linarith
  have hT_pos : 0 < tauZeroTarget R H B ζStar := by
    rw [tauZeroTarget_def]
    exact lt_min (by positivity) (lt_min (by positivity)
      (div_pos (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hR) _)))
  set μ := tauZeroAuxCurv R H B ζStar
  have hμ_eq : μ = tauZeroTarget R H B ζStar / (4 * B ^ 2) := by
    simp [μ, tauZeroAuxCurv_def, hH_pos, hB_pos]
  have hμ_pos : 0 < μ := by rw [hμ_eq]; positivity
  by_cases hsmall : η ≤ 1 / (2 * μ * (K : ℝ) * (R : ℝ))
  · have haux := tauZeroAux_lower_bound (K := K) (R := R) hM_pos hK_pos hR hμ.1 B η
      (fun _ ↦ hsmall)
    rw [← hc1] at haux
    have hval : (1 / 165888 : ℝ) * tauZeroTarget R H B ζStar ≤ (1 / 72 : ℝ) * μ * B ^ 2 := by
      rw [hμ_eq]; field_simp [pow_ne_zero 2 hB_pos.ne']; nlinarith [hT_pos.le]
    linarith
  · push Not at hsmall
    by_cases hlarge : 2 / H < η
    · have hguard := tauZeroGuard_lower_bound (K := K) (R := R) hM_pos hH B η
        (Or.inr ⟨hH_pos, hlarge⟩)
      rw [← hc2] at hguard
      have hT_le : tauZeroTarget R H B ζStar ≤ H * B ^ 2 := min_le_left _ _
      linarith
    · push Not at hlarge
      set L : ℝ := H / 2
      have hL_pos : 0 < L := by positivity
      have hη0 : 0 ≤ η := by
        have : (0 : ℝ) < 1 / (2 * μ * (K : ℝ) * (R : ℝ)) := by positivity
        linarith
      have hηL : η ≤ 1 / L := by simpa [L, one_div_div] using hlarge
      have hact := (tauZeroActive_lower_bound hM hK hR hL_pos hζ hη0 hηL).2
      rw [huberSplit_zero, sub_zero, ← hc0] at hact
      set η₀ : ℝ := 1 / (2 * μ * (K : ℝ) * (R : ℝ))
      have hη₀_pos : 0 < η₀ := by positivity
      have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
      have hRKη₀L : 1 ≤ (R : ℝ) * (K : ℝ) * η₀ * L := by
        have hid : (R : ℝ) * (K : ℝ) * η₀ * L = H / (4 * μ) := by
          dsimp only [η₀, L]; field_simp [hμ_pos.ne', hK_pos, hR_pos.ne']; ring
        rw [hid, le_div_iff₀ (by positivity)]; nlinarith [hμ.2]
      have hRKη₀L_sq : 1 ≤ ((R : ℝ) * (K : ℝ) * η₀ * L) ^ 2 := one_le_pow₀ hRKη₀L
      have hRKηL_sq : 1 ≤ ((R : ℝ) * (K : ℝ) * η * L) ^ 2 := by
        refine one_le_pow₀ (hRKη₀L.trans ?_)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsmall.le (by positivity)) hL_pos.le
      have hact_mono :
          L * (K : ℝ) ^ 2 * η₀ ^ 2 * ζStar ^ 2 * min (((R : ℝ) * (K : ℝ) * η₀ * L) ^ 2) 1 ≤
            L * (K : ℝ) ^ 2 * η ^ 2 * ζStar ^ 2 * min (((R : ℝ) * (K : ℝ) * η * L) ^ 2) 1 := by
        rw [min_eq_right hRKη₀L_sq, min_eq_right hRKηL_sq, mul_one, mul_one]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hη₀_pos.le hsmall.le 2) (by positivity)) (sq_nonneg ζStar)
      have hT_le1 : 2 * tauZeroTarget R H B ζStar ≤ ζStar ^ 2 / L := by
        have h1 : tauZeroTarget R H B ζStar ≤ ζStar ^ 2 / H :=
          (min_le_right _ _).trans (min_le_left _ _)
        dsimp only [L]
        rw [div_div_eq_mul_div, mul_comm (ζStar ^ 2) 2, mul_div_assoc]; linarith
      have hT_le2 : 2 * tauZeroTarget R H B ζStar ≤ L * (K : ℝ) ^ 2 * η₀ ^ 2 * ζStar ^ 2 *
          min (((R : ℝ) * (K : ℝ) * η₀ * L) ^ 2) 1 := by
        rw [min_eq_right hRKη₀L_sq, mul_one]
        have hid : L * (K : ℝ) ^ 2 * η₀ ^ 2 * ζStar ^ 2 =
            2 * (H * ζStar ^ 2 * B ^ 4) / ((tauZeroTarget R H B ζStar) ^ 2 * (R : ℝ) ^ 2) := by
          dsimp only [η₀, L]; rw [hμ_eq]
          field_simp [(by positivity : (K : ℝ) ≠ 0), hR_pos.ne', hT_pos.ne', hB_pos.ne']; ring
        rw [hid, le_div_iff₀ (by positivity)]
        have hpow3 := pow_le_pow_left₀ hT_pos.le
          ((min_le_right _ _).trans (min_le_right _ _)) 3
        have hnum3 : ((H * ζStar ^ 2 * B ^ 4) ^ (1 / 3 : ℝ)) ^ 3 = H * ζStar ^ 2 * B ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have hden3 : ((R : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (R : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg R)]; norm_num
        rw [div_pow, hnum3, hden3, le_div_iff₀ (by positivity)] at hpow3
        linarith
      have hT2 : 2 * tauZeroTarget R H B ζStar ≤
          min (ζStar ^ 2 / L) (L * (K : ℝ) ^ 2 * η ^ 2 * ζStar ^ 2 *
            min (((R : ℝ) * (K : ℝ) * η * L) ^ 2) 1) :=
        (le_min hT_le1 hT_le2).trans (min_le_min le_rfl hact_mono)
      have hact' : (1 / 165888 : ℝ) * tauZeroTarget R H B ζStar ≤
          huberSplit (H / 2) (detGhostIter (tauZeroClientGrad M R H B ζStar) K η (K * R) 0) :=
        calc (1 / 165888 : ℝ) * tauZeroTarget R H B ζStar
            = (1 / 331776 : ℝ) * (2 * tauZeroTarget R H B ζStar) := by ring
          _ ≤ (1 / 331776 : ℝ) * min (ζStar ^ 2 / L) (L * (K : ℝ) ^ 2 * η ^ 2 * ζStar ^ 2 *
                min (((R : ℝ) * (K : ℝ) * η * L) ^ 2) 1) :=
              mul_le_mul_of_nonneg_left hT2 (by positivity)
          _ ≤ huberSplit (H / 2)
                (detGhostIter (tauZeroClientGrad M R H B ζStar) K η (K * R) 0) := hact
      linarith

/-- **General `M ≥ 2` First-Order (`\tau = 0`) Lower Bound**:
for all `2 ≤ M`, `2 ≤ K`, `1 ≤ R`, `0 ≤ H`, `0 ≤ B`, `0 ≤ σ`, and `0 ≤ ζStar`, there exists a
deterministic instance in `\mathcal{P}^{H, B, \sigma}_{\zeta_\star, 0}` on `EuclideanSpace ℝ
(Fin 3)` incurring expected suboptimality at least `(1 / 165888) * tauZeroTarget R H B ζStar` for
every step-size `η : ℝ`. -/
theorem exists_tauZero_lower_bound {M K R : ℕ} (hM : 2 ≤ M) (hK : 2 ≤ K) (hR : 1 ≤ R)
    {H B σ ζStar : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) (hσ : 0 ≤ σ) (hζ : 0 ≤ ζStar) :
    ∃ (P : ProblemInstance M 3 (Fin M)) (xStar : EuclideanSpace ℝ (Fin 3)),
      InZetaStarTauClassAt P H B σ ζStar 0 xStar ∧
        ∀ η : ℝ,
          (1 / 165888 : ℝ) * tauZeroTarget R H B ζStar ≤
            ∫ ω, (P.globalObj (ghostIter P K η (K * R) ω) - P.globalObj xStar)
              ∂(P.histLaw (K * R)) := by
  have hinst := inZetaStarTauClassAt_tauZeroInstance (R := R) hM hH hB hσ hζ
  refine ⟨tauZeroInstance M R H B ζStar, tauZeroOpt B, hinst, fun η ↦ ?_⟩
  have hclass := (inZetaStarTauClassAt_iff.mp hinst).1
  rw [tauZeroInstance_def, integral_globalObj_ghostIter_ofDeterministic hclass K η (K * R),
    ← tauZeroInstance_def]
  exact tauZero_detGhostIter_subopt_ge hM hK hR hH hB hζ η

/-- **Two-Client `\tau = 0` Lower Bound**: exact `M = 2` formulation
on `EuclideanSpace ℝ (Fin 3)` in `\mathcal{P}^{H, B, 0}_{\zeta_\star, 0}` for all `2 ≤ K`,
`1 ≤ R`, and `0 < η`. -/
theorem exists_tauZero_lower_bound_two {K R : ℕ} (hK : 2 ≤ K) (hR : 1 ≤ R)
    {H B ζStar : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) (hζ : 0 ≤ ζStar) :
    ∃ (P : ProblemInstance 2 3 (Fin 2)) (xStar : EuclideanSpace ℝ (Fin 3)),
      InZetaStarTauClassAt P H B 0 ζStar 0 xStar ∧
        ∀ η : ℝ, 0 < η →
          (1 / 165888 : ℝ) * tauZeroTarget R H B ζStar ≤
            ∫ ω, (P.globalObj (ghostIter P K η (K * R) ω) - P.globalObj xStar)
              ∂(P.histLaw (K * R)) := by
  obtain ⟨P, xStar, hP, hlb⟩ :=
    exists_tauZero_lower_bound (le_refl 2) hK hR hH hB le_rfl hζ
  exact ⟨P, xStar, hP, fun η _ ↦ hlb η⟩

end TauZeroTheorem

end Papers.arxiv_2607_14731

end
