module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Juškevičius and Matas Šileikis,
   "Concentration inequalities for vector-valued martingales", arXiv:2610.31449,
   https://arxiv.org/abs/2610.31449. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.RademacherComparison
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Single-Step Planar Domination and Rademacher Mixture Preservation

This module formalizes Section 3's technical lemmas (`\label{lem:increasing}`,
`\label{lem:mixture_simple}`, and `\label{lem:single}`) of Juškevičius and Šileikis,
*Concentration inequalities for vector-valued martingales* (`arXiv:2610.31449`, staged source
dated `2026-10-22`, licensed under CC BY 4.0):

1. **Slope monotonicity** (`\label{lem:increasing}`):
   `VectorMartingale.monotoneOn_deriv_div_self` restates that $t \mapsto f'(t)/t$ is nondecreasing
   on $(0, \infty)$ for even $C^2$ functions $f : \mathbb{R} \to \mathbb{R}$ with convex $f''$,
   directly applying `ProbabilityTheory.monotoneOn_deriv_div_self_of_even_contDiff_two`.
2. **Rademacher mixture closure** (`\label{lem:mixture_simple}`):
   `VectorMartingale.rademacherMix f r t = (f (t + r) + f (t - r)) / 2` matches
   $\mathbb{E}[f(t + r \xi)]$ (`VectorMartingale.rademacherMix_eq_integral`) and preserves
   evenness, $C^2$-regularity, convexity, and convexity of the second derivative.
3. **Pointwise affine majorization on planar disks and single-step domination**
   (`\label{lem:single}`): defining the explicit continuous linear-functional weight
   `VectorMartingale.singleStepWeight f r v`, we prove the pointwise domination
   $f(\|v + x\|) \le \langle w(v), x \rangle + f_r(\|v\|)$ for all $\|x\| \le r$ on
   `EuclideanSpace ℝ (Fin 2)` (`VectorMartingale.planar_single_pointwise_affine_bound`), verify
   continuity and uniform boundedness on bounded disks
   (`VectorMartingale.continuous_singleStepWeight`,
   `VectorMartingale.exists_norm_singleStepWeight_le`), and deduce
   $\mathbb{E}[f(\|v + X\|)] \le \mathbb{E}[f(\|v\| + r\xi)]$ for every zero-mean planar vector $X$
   with $\|X\| \le r$ almost surely (`VectorMartingale.integral_norm_add_le_rademacherMix`).

## Main declarations

* `VectorMartingale.monotoneOn_deriv_div_self`
* `VectorMartingale.rademacherMix`, `VectorMartingale.rademacherMix_eq_integral`,
  `VectorMartingale.even_rademacherMix`, `VectorMartingale.contDiff_rademacherMix`,
  `VectorMartingale.convexOn_rademacherMix`,
  `VectorMartingale.convexOn_iteratedDeriv_two_rademacherMix`
* `VectorMartingale.singleStepSlope`, `VectorMartingale.singleStepWeight`,
  `VectorMartingale.continuous_singleStepWeight`,
  `VectorMartingale.exists_norm_singleStepWeight_le`
* `VectorMartingale.planar_single_pointwise_affine_bound`,
  `VectorMartingale.integral_norm_add_le_rademacherMix`

## Source correspondence

Read against `main__3_.tex`:
* `\label{lem:increasing}`: `VectorMartingale.monotoneOn_deriv_div_self`
* `\label{eq:def_fr}` & `\label{lem:mixture_simple}`: `VectorMartingale.rademacherMix`,
  `VectorMartingale.rademacherMix_eq_integral`, `VectorMartingale.even_rademacherMix`,
  `VectorMartingale.contDiff_rademacherMix`, `VectorMartingale.convexOn_rademacherMix`,
  `VectorMartingale.convexOn_iteratedDeriv_two_rademacherMix`
* `\label{lem:single}` & `\label{eq:single}`:
  `VectorMartingale.planar_single_pointwise_affine_bound`,
  `VectorMartingale.integral_norm_add_le_rademacherMix`

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2610_31449

namespace VectorMartingale

/-! ### Slope monotonicity (`lem:increasing`) and Rademacher mixture (`lem:mixture_simple`) -/

section MonotoneAndMixture

/-- **Slope monotonicity (`lem:increasing`)**: if `f : ℝ → ℝ` is even, `C²` on `ℝ`, and has convex
second derivative `iteratedDeriv 2 f`, then `t ↦ deriv f t / t` is nondecreasing on `(0, ∞)`. -/
theorem monotoneOn_deriv_div_self {f : ℝ → ℝ} (heven : Function.Even f) (hf : ContDiff ℝ 2 f)
    (hconv2 : ConvexOn ℝ Set.univ (iteratedDeriv 2 f)) :
    MonotoneOn (fun t : ℝ ↦ deriv f t / t) (Ioi 0) :=
  ProbabilityTheory.monotoneOn_deriv_div_self_of_even_contDiff_two heven hf hconv2

/-- The Rademacher-averaged shift `f_r(t) = (f (t + r) + f (t - r)) / 2` (`eq:def_fr`). -/
@[expose] def rademacherMix (f : ℝ → ℝ) (r t : ℝ) : ℝ :=
  (f (t + r) + f (t - r)) / 2

/-- Definitional unfolding of `VectorMartingale.rademacherMix`. -/
theorem rademacherMix_def (f : ℝ → ℝ) (r : ℝ) :
    rademacherMix f r = fun t ↦ (f (t + r) + f (t - r)) / 2 := rfl

/-- Evaluation formula for `VectorMartingale.rademacherMix`. -/
@[simp, grind =]
theorem rademacherMix_apply (f : ℝ → ℝ) (r t : ℝ) :
    rademacherMix f r t = (f (t + r) + f (t - r)) / 2 := rfl

/-- At radius `r = 0`, `rademacherMix f 0 t = f t`. -/
theorem rademacherMix_zero_radius (f : ℝ → ℝ) (t : ℝ) : rademacherMix f 0 t = f t := by
  simp only [rademacherMix_apply, add_zero, sub_zero]
  ring

/-- Expectation identity `∫ ω, f (t + r * ξ ω) ∂P = rademacherMix f r t` for any Rademacher random
variable `ξ`. -/
theorem rademacherMix_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℝ} (hξ : HasLaw ξ TauCeti.Probability.rademacherMeasure P)
    {f : ℝ → ℝ} (hf : Continuous f) (r t : ℝ) :
    ∫ ω, f (t + r * ξ ω) ∂P = rademacherMix f r t := by
  have hcomp := hξ.integral_comp (f := fun x : ℝ ↦ f (t + r * x)) (by fun_prop)
  dsimp only [Function.comp_def] at hcomp
  rw [hcomp, TauCeti.Probability.integral_rademacherMeasure]
  simp only [smul_eq_mul, mul_neg, mul_one, ← sub_eq_add_neg, rademacherMix_apply]
  ring

/-- `VectorMartingale.rademacherMix f r` preserves evenness (`lem:mixture_simple`). -/
theorem even_rademacherMix {f : ℝ → ℝ} (heven : Function.Even f) (r : ℝ) :
    Function.Even (rademacherMix f r) := fun t ↦ by
  simp only [rademacherMix_apply]
  rw [show -t + r = -(t - r) by ring, show -t - r = -(t + r) by ring,
    heven (t - r), heven (t + r), add_comm]

/-- `VectorMartingale.rademacherMix f r` preserves `C²` regularity (`lem:mixture_simple`). -/
theorem contDiff_rademacherMix {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (r : ℝ) :
    ContDiff ℝ 2 (rademacherMix f r) := by
  rw [rademacherMix_def]
  exact ((hf.comp (contDiff_id.add contDiff_const)).add
    (hf.comp (contDiff_id.sub contDiff_const))).div_const 2

private lemma convexOn_shift_add_sub {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) (r : ℝ) :
    ConvexOn ℝ univ (fun t : ℝ ↦ (g (t + r) + g (t - r)) / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 := hg.2 (mem_univ (x + r)) (mem_univ (y + r)) ha hb hab
  have h2 := hg.2 (mem_univ (x - r)) (mem_univ (y - r)) ha hb hab
  rw [show a • (x + r) + b • (y + r) = (a • x + b • y) + r by
      simp only [smul_eq_mul]; linear_combination r * hab] at h1
  rw [show a • (x - r) + b • (y - r) = (a • x + b • y) - r by
      simp only [smul_eq_mul]; linear_combination -r * hab] at h2
  simp only [smul_eq_mul] at h1 h2 ⊢
  linarith

/-- `VectorMartingale.rademacherMix f r` preserves convexity (`lem:mixture_simple`). -/
theorem convexOn_rademacherMix {f : ℝ → ℝ} (hconv : ConvexOn ℝ univ f) (r : ℝ) :
    ConvexOn ℝ univ (rademacherMix f r) := by
  rw [rademacherMix_def]
  exact convexOn_shift_add_sub hconv r

/-- Second derivative formula for `VectorMartingale.rademacherMix f r`. -/
theorem iteratedDeriv_two_rademacherMix {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (r t : ℝ) :
    iteratedDeriv 2 (rademacherMix f r) t =
      (iteratedDeriv 2 f (t + r) + iteratedDeriv 2 f (t - r)) / 2 := by
  have h1 : ContDiff ℝ 2 (fun z ↦ f (z + r)) := hf.comp (contDiff_id.add contDiff_const)
  have h2 : ContDiff ℝ 2 (fun z ↦ f (z - r)) := hf.comp (contDiff_id.sub contDiff_const)
  rw [rademacherMix_def, iteratedDeriv_div_const,
    show (fun z ↦ f (z + r) + f (z - r)) = (fun z ↦ f (z + r)) + (fun z ↦ f (z - r)) from rfl,
    iteratedDeriv_add h1.contDiffAt h2.contDiffAt,
    iteratedDeriv_comp_add_const, iteratedDeriv_comp_sub_const]

/-- `VectorMartingale.rademacherMix f r` preserves convexity of the second derivative
(`lem:mixture_simple`). -/
theorem convexOn_iteratedDeriv_two_rademacherMix {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv2 : ConvexOn ℝ univ (iteratedDeriv 2 f)) (r : ℝ) :
    ConvexOn ℝ univ (iteratedDeriv 2 (rademacherMix f r)) := by
  rw [show iteratedDeriv 2 (rademacherMix f r) =
      fun t : ℝ ↦ (iteratedDeriv 2 f (t + r) + iteratedDeriv 2 f (t - r)) / 2 from
    funext (iteratedDeriv_two_rademacherMix hf r)]
  exact convexOn_shift_add_sub hconv2 r

end MonotoneAndMixture

/-! ### Planar single-step weight, regularity, and pointwise affine domination -/

section SingleStep

/-- Radial slope coefficient `((f (s + r) - f (s - r)) / (2 * r * s))` for `r ≠ 0` and `s ≠ 0`,
and `0` otherwise. -/
@[expose] def singleStepSlope (f : ℝ → ℝ) (r s : ℝ) : ℝ :=
  if r = 0 ∨ s = 0 then 0 else (f (s + r) - f (s - r)) / (2 * r * s)

/-- Definitional unfolding of `VectorMartingale.singleStepSlope`. -/
theorem singleStepSlope_def (f : ℝ → ℝ) (r s : ℝ) :
    singleStepSlope f r s =
      if r = 0 ∨ s = 0 then 0 else (f (s + r) - f (s - r)) / (2 * r * s) := rfl

/-- Evaluation of `VectorMartingale.singleStepSlope` at nonzero radius and norm. -/
theorem singleStepSlope_of_ne_zero (f : ℝ → ℝ) {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    singleStepSlope f r s = (f (s + r) - f (s - r)) / (2 * r * s) := by
  simp [singleStepSlope_def, hr, hs]

/-- Explicit planar gradient-envelope vector `singleStepSlope f r ‖v‖ • v` for the pointwise affine
domination on closed disks of radius `r` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def singleStepWeight (f : ℝ → ℝ) (r : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  singleStepSlope f r ‖v‖ • v

/-- Definitional unfolding of `VectorMartingale.singleStepWeight`. -/
theorem singleStepWeight_def (f : ℝ → ℝ) (r : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    singleStepWeight f r v = singleStepSlope f r ‖v‖ • v := rfl

/-- At `r = 0`, `VectorMartingale.singleStepWeight` vanishes identically. -/
@[simp]
theorem singleStepWeight_zero_radius (f : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    singleStepWeight f 0 v = 0 := by
  simp [singleStepWeight_def, singleStepSlope_def]

/-- At `v = 0`, `VectorMartingale.singleStepWeight` vanishes. -/
@[simp]
theorem singleStepWeight_zero_vec (f : ℝ → ℝ) (r : ℝ) :
    singleStepWeight f r 0 = 0 := by
  simp [singleStepWeight_def, singleStepSlope_def]

private lemma exists_even_sub_add_le_const_mul {f : ℝ → ℝ} (heven : Function.Even f)
    (hf : ContDiff ℝ 2 f) {r R : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc 0 R, |f (s + r) - f (s - r)| ≤ C * (2 * s) := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hcd : ContDiff ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) f := hf
  have hcont : Continuous (fun t ↦ ‖deriv f t‖) :=
    ((contDiff_succ_iff_deriv.mp hcd).2.2.continuous).norm
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(r + max R 0)) (b := r + max R 0)).bddAbove_image
    hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun s hs ↦ ?_⟩
  have hev : f (s - r) = f (r - s) := by rw [← heven (r - s)]; ring_nf
  rw [hev, show |f (s + r) - f (r - s)| = ‖f (r + s) - f (r - s)‖ by
    rw [add_comm s r, Real.norm_eq_abs]]
  have hsR : s ≤ max R 0 := hs.2.trans (le_max_left _ _)
  have hle := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := f) (f' := deriv f) (a := r - s) (b := r + s) (C := max M 0)
    (fun t _ ↦ (hdiff t).hasDerivAt.hasDerivWithinAt)
    (fun t ht ↦ le_trans (hM ⟨t, ⟨by linarith [ht.1, hsR], by linarith [ht.2, hsR]⟩, rfl⟩)
      (le_max_left _ _))
    (r + s) ⟨by linarith [hs.1], by linarith [hs.1]⟩
  simpa [show r + s - (r - s) = 2 * s by ring] using hle

private lemma exists_linear_norm_singleStepWeight_le {f : ℝ → ℝ} (heven : Function.Even f)
    (hf : ContDiff ℝ 2 f) {r R : ℝ} (hr : 0 ≤ r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ R →
      ‖singleStepWeight f r v‖ ≤ K * ‖v‖ := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · exact ⟨0, le_rfl, fun v _ ↦ by simp⟩
  · obtain ⟨C, hC, hdiff⟩ := exists_even_sub_add_le_const_mul heven hf (R := R) hr_pos
    refine ⟨C / r, div_nonneg hC hr_pos.le, fun v hvR ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      rw [singleStepWeight_def, singleStepSlope_of_ne_zero f hr_pos.ne' hv_pos.ne',
        norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos (mul_pos (mul_pos two_pos hr_pos) hv_pos)]
      have hd := hdiff ‖v‖ ⟨hv_pos, hvR⟩
      calc |f (‖v‖ + r) - f (‖v‖ - r)| / (2 * r * ‖v‖) * ‖v‖
          = |f (‖v‖ + r) - f (‖v‖ - r)| / (2 * r) := by
            field_simp [hr_pos.ne', hv_pos.ne']
        _ ≤ C * (2 * ‖v‖) / (2 * r) := by gcongr
        _ = (C / r) * ‖v‖ := by field_simp [hr_pos.ne']

/-- On every closed ball `{v | ‖v‖ ≤ R}` in `EuclideanSpace ℝ (Fin 2)`,
`VectorMartingale.singleStepWeight f r` is uniformly norm-bounded. -/
theorem exists_norm_singleStepWeight_le {f : ℝ → ℝ} (heven : Function.Even f) (hf : ContDiff ℝ 2 f)
    {r R : ℝ} (hr : 0 ≤ r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ R → ‖singleStepWeight f r v‖ ≤ M := by
  obtain ⟨K, hK, hlin⟩ := exists_linear_norm_singleStepWeight_le heven hf (R := R) hr
  refine ⟨K * max R 0, mul_nonneg hK (le_max_right _ _), fun v hvR ↦ ?_⟩
  exact (hlin v hvR).trans (mul_le_mul_of_nonneg_left (hvR.trans (le_max_left _ _)) hK)

/-- Continuity of `VectorMartingale.singleStepWeight f r` everywhere on `EuclideanSpace ℝ (Fin 2)`
whenever `f` is even, `C²`, and `0 ≤ r` (using the Lipschitz bound near `v = 0`). -/
theorem continuous_singleStepWeight {f : ℝ → ℝ} (heven : Function.Even f) (hf : ContDiff ℝ 2 f)
    {r : ℝ} (hr : 0 ≤ r) : Continuous (singleStepWeight f r) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [show singleStepWeight f 0 = fun _ ↦ 0 from funext (singleStepWeight_zero_radius f)]
    exact continuous_const
  · rw [continuous_iff_continuousAt]
    intro v
    by_cases hv : v = 0
    · subst hv
      obtain ⟨K, hK, hlin⟩ := exists_linear_norm_singleStepWeight_le heven hf (R := 1) hr_pos.le
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min 1 (ε / (K + 1)), lt_min one_pos (div_pos hε (by linarith)), fun w hw ↦ ?_⟩
      rw [dist_zero_right] at hw
      rw [singleStepWeight_zero_vec, dist_zero_right]
      have hw1 : ‖w‖ ≤ 1 := hw.le.trans (min_le_left _ _)
      have hK_lt : ‖w‖ < ε / (K + 1) := hw.trans_le (min_le_right _ _)
      calc ‖singleStepWeight f r w‖ ≤ K * ‖w‖ := hlin w hw1
        _ ≤ (K + 1) * ‖w‖ := by nlinarith [norm_nonneg w]
        _ < (K + 1) * (ε / (K + 1)) := by gcongr
        _ = ε := mul_div_cancel₀ ε (by linarith)
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hnum : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ f (‖w‖ + r) - f (‖w‖ - r)) v :=
        ((hf.continuous.comp (continuous_norm.add continuous_const)).sub
          (hf.continuous.comp (continuous_norm.sub continuous_const))).continuousAt
      have hden : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ 2 * r * ‖w‖) v :=
        (continuous_const.mul continuous_norm).continuousAt
      have hden_ne : 2 * r * ‖v‖ ≠ 0 := by positivity
      have hcont_at : ContinuousAt
          (fun w : EuclideanSpace ℝ (Fin 2) ↦
            ((f (‖w‖ + r) - f (‖w‖ - r)) / (2 * r * ‖w‖)) • w) v :=
        (hnum.div hden hden_ne).smul continuousAt_id
      refine hcont_at.congr ?_
      filter_upwards [IsOpen.mem_nhds isOpen_ne hv] with w (hw : w ≠ 0)
      rw [singleStepWeight_def, singleStepSlope_of_ne_zero f hr_pos.ne' (norm_ne_zero_iff.mpr hw)]

private lemma monotoneOn_Ici_of_even_convexOn {f : ℝ → ℝ} (heven : Function.Even f)
    (hconv : ConvexOn ℝ univ f) : MonotoneOn f (Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (show 0 ≤ y from hy) with rfl | hy_pos
  · exact (le_antisymm hxy hx).symm ▸ le_rfl
  · have ha : 0 ≤ (y + x) / (2 * y) := div_nonneg (add_nonneg hy_pos.le hx) (by positivity)
    have hb : 0 ≤ (y - x) / (2 * y) := div_nonneg (sub_nonneg.mpr hxy) (by positivity)
    have hab : (y + x) / (2 * y) + (y - x) / (2 * y) = 1 := by field_simp [hy_pos.ne']; ring
    have hpt : ((y + x) / (2 * y)) • y + ((y - x) / (2 * y)) • (-y) = x := by
      simp only [smul_eq_mul]; field_simp [hy_pos.ne']; ring
    have hle := hconv.2 (mem_univ y) (mem_univ (-y)) ha hb hab
    rw [hpt, heven y] at hle
    simpa [smul_eq_mul, ← add_mul, hab] using hle

private lemma convexOn_comp_rad_sqrt {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hmono : MonotoneOn (fun t : ℝ ↦ deriv f t / t) (Ioi 0)) {v r : ℝ} (hv : 0 < v) :
    ConvexOn ℝ (Icc (-r) r) (fun s : ℝ ↦ f (Real.sqrt (v ^ 2 + r ^ 2 + 2 * v * s))) := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  let g : ℝ → ℝ := fun s ↦ Real.sqrt (v ^ 2 + r ^ 2 + 2 * v * s)
  have hpos : ∀ s ∈ Ioo (-r) r, 0 < v ^ 2 + r ^ 2 + 2 * v * s := fun s hs ↦ by
    have h1 : 0 < 2 * v * (s + r) := mul_pos (mul_pos two_pos hv) (by linarith [hs.1])
    nlinarith [sq_nonneg (v - r)]
  have hderiv : ∀ s ∈ Ioo (-r) r, HasDerivAt (fun t ↦ f (g t)) (v * (deriv f (g s) / g s)) s :=
    fun s hs ↦ by
      have hg_arg : HasDerivAt (fun t ↦ v ^ 2 + r ^ 2 + 2 * v * t) (2 * v) s :=
        ((((hasDerivAt_id' s).const_mul (2 * v)).const_add (v ^ 2 + r ^ 2)).congr_deriv
          (mul_one _)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by ring)
      have hg : HasDerivAt g (1 / (2 * √(v ^ 2 + r ^ 2 + 2 * v * s)) * (2 * v)) s :=
        (Real.hasDerivAt_sqrt (hpos s hs).ne').comp s hg_arg
      refine ((hdiff (g s)).hasDerivAt.comp s hg).congr_deriv ?_
      have hgs : 0 < g s := Real.sqrt_pos.mpr (hpos s hs)
      change deriv f (g s) * (1 / (2 * g s) * (2 * v)) = v * (deriv f (g s) / g s)
      field_simp [hgs.ne']
  refine MonotoneOn.convexOn_of_deriv (convex_Icc (-r) r)
    (hf.continuous.comp (Real.continuous_sqrt.comp (by fun_prop))).continuousOn ?_ ?_
  · rw [interior_Icc]
    exact fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro s₁ hs₁ s₂ hs₂ hs₁₂
    rw [(hderiv s₁ hs₁).deriv, (hderiv s₂ hs₂).deriv]
    refine mul_le_mul_of_nonneg_left (hmono (Real.sqrt_pos.mpr (hpos s₁ hs₁))
      (Real.sqrt_pos.mpr (hpos s₂ hs₂)) (Real.sqrt_le_sqrt (by nlinarith))) hv.le

/-- **Pointwise affine majorization on planar closed disks** (core geometric step of
`\label{lem:single}`): for every even convex `C²` function `f : ℝ → ℝ` with convex second
derivative `iteratedDeriv 2 f`, every radius `r ≥ 0`, and every `v, x : EuclideanSpace ℝ (Fin 2)`
with `‖x‖ ≤ r`,
`f ‖v + x‖ ≤ inner ℝ (singleStepWeight f r v) x + rademacherMix f r ‖v‖`. -/
theorem planar_single_pointwise_affine_bound {f : ℝ → ℝ} (heven : Function.Even f)
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ univ f)
    (hconv2 : ConvexOn ℝ univ (iteratedDeriv 2 f)) {r : ℝ} (hr : 0 ≤ r)
    (v x : EuclideanSpace ℝ (Fin 2)) (hx : ‖x‖ ≤ r) :
    f ‖v + x‖ ≤ inner ℝ (singleStepWeight f r v) x + rademacherMix f r ‖v‖ := by
  have hmono_f := monotoneOn_Ici_of_even_convexOn heven hconv
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hx0 : x = 0 := norm_le_zero_iff.mp hx
    subst hx0
    simp
  · by_cases hv : v = 0
    · subst hv
      rw [zero_add, singleStepWeight_zero_vec, inner_zero_left, zero_add, norm_zero,
        rademacherMix_apply, zero_add, zero_sub, heven r, add_self_div_two]
      exact hmono_f (norm_nonneg x) hr_pos.le hx
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let e : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
      have he_norm : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']
      let u : ℝ := inner ℝ x e
      have hu_abs : |u| ≤ r := by
        calc |u| ≤ ‖x‖ * ‖e‖ := abs_real_inner_le_norm x e
          _ = ‖x‖ := by rw [he_norm, mul_one]
          _ ≤ r := hx
      have hu_mem : u ∈ Icc (-r) r := abs_le.mp hu_abs
      have hsq_le : ‖v + x‖ ^ 2 ≤ ‖v‖ ^ 2 + r ^ 2 + 2 * ‖v‖ * u := by
        have h1 : ‖v + x‖ ^ 2 = ‖v‖ ^ 2 + 2 * inner ℝ v x + ‖x‖ ^ 2 := norm_add_sq_real v x
        have h2 : inner ℝ v x = ‖v‖ * u := by
          dsimp only [u, e]
          rw [real_inner_comm x v, inner_smul_right]
          field_simp [hv_pos.ne']
        have h3 : ‖x‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
        linarith
      have hrad_nn : 0 ≤ ‖v‖ ^ 2 + r ^ 2 + 2 * ‖v‖ * u := by
        calc 0 ≤ ‖v + x‖ ^ 2 := sq_nonneg _
          _ ≤ ‖v‖ ^ 2 + r ^ 2 + 2 * ‖v‖ * u := hsq_le
      have hnorm_le : ‖v + x‖ ≤ Real.sqrt (‖v‖ ^ 2 + r ^ 2 + 2 * ‖v‖ * u) :=
        Real.le_sqrt_of_sq_le hsq_le
      have hf_le : f ‖v + x‖ ≤ f (Real.sqrt (‖v‖ ^ 2 + r ^ 2 + 2 * ‖v‖ * u)) :=
        hmono_f (norm_nonneg _) (Real.sqrt_nonneg _) hnorm_le
      have hφ := convexOn_comp_rad_sqrt hf (monotoneOn_deriv_div_self heven hf hconv2) hv_pos
        (r := r)
      let p : ℝ := (r - u) / (2 * r)
      let q : ℝ := (r + u) / (2 * r)
      have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hu_mem.2) (by positivity)
      have hq : 0 ≤ q := div_nonneg (by linarith [hu_mem.1]) (by positivity)
      have hpq : p + q = 1 := by dsimp [p, q]; field_simp [hr_pos.ne']; ring
      have hcomb : p • (-r) + q • r = u := by
        change p * (-r) + q * r = u
        dsimp [p, q]; field_simp [hr_pos.ne']; ring
      have hsec := hφ.2 (left_mem_Icc.mpr (by linarith : -r ≤ r))
        (right_mem_Icc.mpr (by linarith : -r ≤ r)) hp hq hpq
      rw [hcomb] at hsec
      have hneg_r : Real.sqrt (‖v‖ ^ 2 + r ^ 2 + 2 * ‖v‖ * (-r)) = |‖v‖ - r| := by
        rw [show ‖v‖ ^ 2 + r ^ 2 + 2 * ‖v‖ * (-r) = (‖v‖ - r) ^ 2 by ring, Real.sqrt_sq_eq_abs]
      have hpos_r : Real.sqrt (‖v‖ ^ 2 + r ^ 2 + 2 * ‖v‖ * r) = ‖v‖ + r := by
        rw [show ‖v‖ ^ 2 + r ^ 2 + 2 * ‖v‖ * r = (‖v‖ + r) ^ 2 by ring,
          Real.sqrt_sq (by linarith)]
      have heven_abs : f |‖v‖ - r| = f (‖v‖ - r) := by
        rcases le_total 0 (‖v‖ - r) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, heven (‖v‖ - r)]
      dsimp only at hsec
      rw [hneg_r, hpos_r, heven_abs] at hsec
      have hrhs : p • f (‖v‖ - r) + q • f (‖v‖ + r) =
          inner ℝ (singleStepWeight f r v) x + rademacherMix f r ‖v‖ := by
        change p * f (‖v‖ - r) + q * f (‖v‖ + r) =
          inner ℝ (singleStepWeight f r v) x + rademacherMix f r ‖v‖
        have hinner : inner ℝ (singleStepWeight f r v) x =
            ((f (‖v‖ + r) - f (‖v‖ - r)) / (2 * r)) * u := by
          rw [singleStepWeight_def, singleStepSlope_of_ne_zero f hr_pos.ne' hv_pos.ne',
            inner_smul_left, real_inner_comm x v]
          dsimp only [u, e]
          rw [inner_smul_right, RCLike.conj_to_real]
          field_simp [hr_pos.ne', hv_pos.ne']
        rw [hinner, rademacherMix_apply]
        dsimp only [p, q]
        field_simp [hr_pos.ne']
        ring
      exact hf_le.trans (hsec.trans_eq hrhs)

/-- **Single-step planar domination inequality (`lem:single`, `eq:single`)**: for any `r ≥ 0`,
centered almost-surely `r`-bounded random vector `X : Ω → EuclideanSpace ℝ (Fin 2)` with
`AEStronglyMeasurable X P`, fixed vector `v : EuclideanSpace ℝ (Fin 2)`, even convex `C²` function
`f : ℝ → ℝ` with convex second derivative, and Rademacher variable `ξ`,
`∫ ω, f ‖v + X ω‖ ∂P ≤ ∫ ω', f (‖v‖ + r * ξ ω') ∂P'`. -/
theorem integral_norm_add_le_rademacherMix {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    {r : ℝ} (hr : 0 ≤ r) {X : Ω → EuclideanSpace ℝ (Fin 2)}
    (hX_meas : AEStronglyMeasurable X P) (hX_mean : ∫ ω, X ω ∂P = 0)
    (hX_bdd : ∀ᵐ ω ∂P, ‖X ω‖ ≤ r)
    {f : ℝ → ℝ} (heven : Function.Even f) (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ univ f) (hconv2 : ConvexOn ℝ univ (iteratedDeriv 2 f))
    (v : EuclideanSpace ℝ (Fin 2))
    {ξ : Ω' → ℝ} (hξ : HasLaw ξ TauCeti.Probability.rademacherMeasure P') :
    ∫ ω, f ‖v + X ω‖ ∂P ≤ ∫ ω', f (‖v‖ + r * ξ ω') ∂P' := by
  have hX_int : Integrable X P := Integrable.of_bound hX_meas r hX_bdd
  have hw_int : Integrable (fun ω ↦ inner ℝ (singleStepWeight f r v) (X ω)) P :=
    (innerSL ℝ (singleStepWeight f r v)).integrable_comp hX_int
  have hw_zero : ∫ ω, inner ℝ (singleStepWeight f r v) (X ω) ∂P = 0 := by
    change ∫ ω, (innerSL ℝ (singleStepWeight f r v)) (X ω) ∂P = 0
    rw [(innerSL ℝ (singleStepWeight f r v)).integral_comp_comm hX_int, hX_mean, map_zero]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(‖v‖ + r)) (b := ‖v‖ + r)).bddAbove_image
    hf.continuous.norm.continuousOn
  have hf_int : Integrable (fun ω ↦ f ‖v + X ω‖) P := by
    refine Integrable.of_bound
      ((hf.continuous.comp (continuous_const.add continuous_id).norm).comp_aestronglyMeasurable
        hX_meas) M ?_
    filter_upwards [hX_bdd] with ω hω
    have hnorm : ‖v + X ω‖ ≤ ‖v‖ + r := (norm_add_le v (X ω)).trans (by linarith)
    exact hM ⟨‖v + X ω‖, ⟨by linarith [norm_nonneg (v + X ω), norm_nonneg v], hnorm⟩, rfl⟩
  have hmono := integral_mono_ae hf_int (hw_int.add (integrable_const (rademacherMix f r ‖v‖))) ?_
  · dsimp only [Pi.add_apply] at hmono
    rw [integral_add hw_int (integrable_const (rademacherMix f r ‖v‖)), hw_zero, zero_add,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      ← rademacherMix_eq_integral hξ hf.continuous r ‖v‖] at hmono
    exact hmono
  · filter_upwards [hX_bdd] with ω hω
    exact planar_single_pointwise_affine_bound heven hf hconv hconv2 hr v (X ω) hω

end SingleStep

end VectorMartingale

end Papers.arxiv_2610_31449

end
