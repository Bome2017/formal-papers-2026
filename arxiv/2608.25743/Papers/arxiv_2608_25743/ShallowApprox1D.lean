module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, Vincent
   Molinero Römer, "Learning of deep neural network regression estimates using gradient descent
   with pruning", arXiv:2608.25743 (v1), https://arxiv.org/abs/2608.25743. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2608_25743.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2608_25743.ShallowKernel
import Papers.arxiv_2608_25743.SigmoidDeconv

/-!
# One-Dimensional Shallow Neural Network Approximation (`d = 1, q = 1, 1 < p ≤ 2, L = 1`)

This module proves the one-dimensional `L = 1, q = 1, 1 < p ≤ 2` boundary case of Lemma 1
(, `neurogradprun6.tex`) in `arXiv:2608.25743v1`: any `(p, C)`-smooth function
`m : EuclideanSpace ℝ (Fin 1) → ℝ` on `[-αbar, αbar)` is approximated to accuracy
`O(K^{-p})` by a sum of `K` shallow (`L = 1`) logistic-sigmoid subnetworks with controlled
input weights, input biases, and output weights.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators Real

namespace Papers.arxiv_2608_25743

/-! ### 1. Smooth Compactly-Supported 1D Cutoff -/

private def stepPoly (u : ℝ) : ℝ := 1 - 10 * u ^ 3 + 15 * u ^ 4 - 6 * u ^ 5

private def stepPolyDeriv (u : ℝ) : ℝ := -30 * u ^ 2 + 60 * u ^ 3 - 30 * u ^ 4

private noncomputable def clamp01 (u : ℝ) : ℝ := max 0 (min 1 u)

private lemma clamp01_bounds (u : ℝ) : 0 ≤ clamp01 u ∧ clamp01 u ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma abs_clamp01_sub_le (a b : ℝ) : |clamp01 a - clamp01 b| ≤ |a - b| := by
  have h1 : |max (0 : ℝ) (min 1 a) - max 0 (min 1 b)| ≤ |min 1 a - min 1 b| := by
    rcases le_total 0 (min 1 a) with ha | ha <;> rcases le_total 0 (min 1 b) with hb | hb
    · simp [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · simp [max_eq_left ha, max_eq_left hb]
  have h2 : |min (1 : ℝ) a - min 1 b| ≤ |a - b| := by
    rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
    · simp [min_eq_right ha, min_eq_right hb]
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · simp [min_eq_left ha, min_eq_left hb]
  exact h1.trans h2

private lemma hasDerivAt_stepPoly (u : ℝ) : HasDerivAt stepPoly (stepPolyDeriv u) u := by
  unfold stepPoly stepPolyDeriv
  convert (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 3 u).const_mul 10)).add
    ((hasDerivAt_pow 4 u).const_mul 15)).sub ((hasDerivAt_pow 5 u).const_mul 6) using 1
  ring

private lemma stepPoly_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ stepPoly u ∧ stepPoly u ≤ 1 := by
  have hlo : stepPoly u = (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2) := by unfold stepPoly; ring
  have hhi : 1 - stepPoly u = u ^ 3 * (6 * (u - 1) ^ 2 + (4 - 3 * u)) := by unfold stepPoly; ring
  refine ⟨by rw [hlo]; exact mul_nonneg (pow_nonneg (by linarith) 3) (by nlinarith), ?_⟩
  have : 0 ≤ 1 - stepPoly u := by
    rw [hhi]; exact mul_nonneg (pow_nonneg hu0 3) (by nlinarith [sq_nonneg (u - 1)])
  linarith

private lemma abs_stepPolyDeriv_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |stepPolyDeriv u| ≤ 30 := by
  rw [show stepPolyDeriv u = -30 * (u * (1 - u)) ^ 2 by unfold stepPolyDeriv; ring,
    abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 30), abs_of_nonneg (sq_nonneg _)]
  have : 0 ≤ u * (1 - u) ∧ u * (1 - u) ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  nlinarith

private lemma abs_stepPolyDeriv_sub_le {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |stepPolyDeriv u - stepPolyDeriv v| ≤ 360 * |u - v| := by
  have hfac : stepPolyDeriv u - stepPolyDeriv v =
      (u - v) * (-30 * (u + v) + 60 * (u ^ 2 + u * v + v ^ 2) -
        30 * (u + v) * (u ^ 2 + v ^ 2)) := by unfold stepPolyDeriv; ring
  rw [hfac, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_le]
  have h1 : 0 ≤ u + v ∧ u + v ≤ 2 := ⟨by linarith, by linarith⟩
  have h2 : 0 ≤ u ^ 2 + u * v + v ^ 2 ∧ u ^ 2 + u * v + v ^ 2 ≤ 3 := ⟨by nlinarith, by nlinarith⟩
  have h3 : 0 ≤ (u + v) * (u ^ 2 + v ^ 2) ∧ (u + v) * (u ^ 2 + v ^ 2) ≤ 4 :=
    ⟨by nlinarith [sq_nonneg u, sq_nonneg v], by nlinarith [sq_nonneg u, sq_nonneg v]⟩
  constructor <;> linarith

private noncomputable def rightCutoff (αbar s : ℝ) : ℝ := stepPoly (clamp01 (s - αbar))

private noncomputable def rightCutoffDeriv (αbar s : ℝ) : ℝ := stepPolyDeriv (clamp01 (s - αbar))

private lemma rightCutoff_of_le {αbar s : ℝ} (h : s ≤ αbar) : rightCutoff αbar s = 1 := by
  have hm : min (1 : ℝ) (s - αbar) ≤ 0 := (min_le_right _ _).trans (by linarith)
  simp [rightCutoff, clamp01, max_eq_left hm, stepPoly]

private lemma rightCutoff_of_ge {αbar s : ℝ} (h : αbar + 1 ≤ s) : rightCutoff αbar s = 0 := by
  simp [rightCutoff, clamp01, min_eq_left (by linarith : (1 : ℝ) ≤ s - αbar), stepPoly]; norm_num

private lemma rightCutoffDeriv_of_le {αbar s : ℝ} (h : s ≤ αbar) :
    rightCutoffDeriv αbar s = 0 := by
  have hm : min (1 : ℝ) (s - αbar) ≤ 0 := (min_le_right _ _).trans (by linarith)
  simp [rightCutoffDeriv, clamp01, max_eq_left hm, stepPolyDeriv]

private lemma rightCutoffDeriv_of_ge {αbar s : ℝ} (h : αbar + 1 ≤ s) :
    rightCutoffDeriv αbar s = 0 := by
  simp [rightCutoffDeriv, clamp01, min_eq_left (by linarith : (1 : ℝ) ≤ s - αbar), stepPolyDeriv]
  norm_num

private lemma rightCutoff_of_Icc {αbar s : ℝ} (h1 : αbar ≤ s) (h2 : s ≤ αbar + 1) :
    rightCutoff αbar s = stepPoly (s - αbar) := by
  simp [rightCutoff, clamp01, min_eq_right (by linarith : s - αbar ≤ 1),
    max_eq_right (by linarith : 0 ≤ s - αbar)]

private lemma hasDerivAt_rightCutoff (αbar s : ℝ) :
    HasDerivAt (rightCutoff αbar) (rightCutoffDeriv αbar s) s := by
  have hpoly : ∀ t : ℝ, HasDerivAt (fun x ↦ stepPoly (x - αbar)) (stepPolyDeriv (t - αbar)) t :=
    fun t ↦ by
      simpa [Function.comp_def] using
        (hasDerivAt_stepPoly (t - αbar)).comp t ((hasDerivAt_id t).sub_const αbar)
  rcases lt_trichotomy αbar s with h1 | rfl | h1
  · rcases lt_trichotomy (αbar + 1) s with h2 | rfl | h2
    · rw [rightCutoffDeriv_of_ge h2.le]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds h2) fun x hx ↦ rightCutoff_of_ge (le_of_lt hx))
    · rw [rightCutoffDeriv_of_ge le_rfl]
      have hL : HasDerivWithinAt (rightCutoff αbar) 0 (Iic (αbar + 1)) (αbar + 1) := by
        have hst : HasDerivWithinAt (fun x ↦ stepPoly (x - αbar)) 0
            (Iic (αbar + 1)) (αbar + 1) := by
          convert (hpoly (αbar + 1)).hasDerivWithinAt using 1; unfold stepPolyDeriv; ring
        refine hst.congr_of_eventuallyEq ?_ (rightCutoff_of_Icc (by linarith) le_rfl)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : αbar < αbar + 1)),
          self_mem_nhdsWithin] with x hx1 hx2
        exact rightCutoff_of_Icc (le_of_lt hx1) hx2
      have hR : HasDerivWithinAt (rightCutoff αbar) 0 (Ici (αbar + 1)) (αbar + 1) :=
        (hasDerivWithinAt_const (αbar + 1) (Ici (αbar + 1)) (0 : ℝ)).congr
          (fun x hx ↦ rightCutoff_of_ge hx) (rightCutoff_of_ge le_rfl)
      exact hasDerivWithinAt_univ.mp
        (by rw [← Iic_union_Ici (a := αbar + 1)]; exact hL.union hR)
    · rw [show rightCutoffDeriv αbar s = stepPolyDeriv (s - αbar) by
        simp [rightCutoffDeriv, clamp01, min_eq_right (by linarith : s - αbar ≤ 1),
          max_eq_right (by linarith : 0 ≤ s - αbar)]]
      exact (hpoly s).congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds h1 h2) fun x hx ↦
        rightCutoff_of_Icc (le_of_lt hx.1) (le_of_lt hx.2))
  · rw [rightCutoffDeriv_of_le le_rfl]
    have hL : HasDerivWithinAt (rightCutoff αbar) 0 (Iic αbar) αbar :=
      (hasDerivWithinAt_const αbar (Iic αbar) (1 : ℝ)).congr
        (fun x hx ↦ rightCutoff_of_le (mem_Iic.mp hx)) (rightCutoff_of_le le_rfl)
    have hR : HasDerivWithinAt (rightCutoff αbar) 0 (Ici αbar) αbar := by
      have hst : HasDerivWithinAt (fun x ↦ stepPoly (x - αbar)) 0 (Ici αbar) αbar := by
        convert (hpoly αbar).hasDerivWithinAt using 1; unfold stepPolyDeriv; ring
      refine hst.congr_of_eventuallyEq ?_ (rightCutoff_of_Icc le_rfl (by linarith))
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : αbar < αbar + 1)),
        self_mem_nhdsWithin] with x hx1 hx2
      exact rightCutoff_of_Icc hx2 (le_of_lt hx1)
    exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici (a := αbar)]; exact hL.union hR)
  · rw [rightCutoffDeriv_of_le h1.le]
    exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds h1) fun x hx ↦ rightCutoff_of_le (le_of_lt hx))

private noncomputable def bump1D (αbar t : ℝ) : ℝ :=
  rightCutoff αbar t * rightCutoff αbar (-t)

private noncomputable def bump1DDeriv (αbar t : ℝ) : ℝ :=
  rightCutoffDeriv αbar t - rightCutoffDeriv αbar (-t)

private lemma bump1D_eq_one {αbar t : ℝ} (ht : |t| ≤ αbar) : bump1D αbar t = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  simp [bump1D, rightCutoff_of_le h2, rightCutoff_of_le (show -t ≤ αbar by linarith)]

private lemma bump1D_eq_zero {αbar t : ℝ} (ht : αbar + 1 ≤ |t|) : bump1D αbar t = 0 := by
  unfold bump1D
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht; rw [rightCutoff_of_ge ht, zero_mul]
  · rw [abs_of_nonpos h0] at ht; rw [rightCutoff_of_ge ht, mul_zero]

private lemma bump1DDeriv_eq_zero {αbar t : ℝ} (hα : 0 ≤ αbar) (ht : αbar + 1 ≤ |t|) :
    bump1DDeriv αbar t = 0 := by
  unfold bump1DDeriv
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht
    rw [rightCutoffDeriv_of_ge ht, rightCutoffDeriv_of_le (s := -t) (by linarith), sub_self]
  · rw [abs_of_nonpos h0] at ht
    rw [rightCutoffDeriv_of_le (s := t) (by linarith), rightCutoffDeriv_of_ge ht, sub_self]

private lemma bump1D_bounds (αbar t : ℝ) : 0 ≤ bump1D αbar t ∧ bump1D αbar t ≤ 1 := by
  have h1 := stepPoly_bounds (clamp01_bounds (t - αbar)).1 (clamp01_bounds (t - αbar)).2
  have h2 := stepPoly_bounds (clamp01_bounds (-t - αbar)).1 (clamp01_bounds (-t - αbar)).2
  exact ⟨mul_nonneg h1.1 h2.1, by unfold bump1D rightCutoff; nlinarith⟩

private lemma hasDerivAt_bump1D {αbar : ℝ} (hα : 1 ≤ αbar) (t : ℝ) :
    HasDerivAt (bump1D αbar) (bump1DDeriv αbar t) t := by
  have h1 := hasDerivAt_rightCutoff αbar t
  have h2 : HasDerivAt (fun x ↦ rightCutoff αbar (-x)) (-rightCutoffDeriv αbar (-t)) t := by
    simpa [Function.comp_def] using (hasDerivAt_rightCutoff αbar (-t)).comp t (hasDerivAt_neg t)
  have hmul : HasDerivAt (bump1D αbar)
      (rightCutoffDeriv αbar t * rightCutoff αbar (-t) +
        rightCutoff αbar t * -rightCutoffDeriv αbar (-t)) t := h1.mul h2
  convert hmul using 1
  unfold bump1DDeriv
  rcases le_total 0 t with ht | ht
  · rw [rightCutoff_of_le (s := -t) (by linarith),
      rightCutoffDeriv_of_le (s := -t) (by linarith)]; ring
  · rw [rightCutoff_of_le (s := t) (by linarith),
      rightCutoffDeriv_of_le (s := t) (by linarith)]; ring

private lemma abs_bump1DDeriv_le {αbar : ℝ} (hα : 1 ≤ αbar) (t : ℝ) :
    |bump1DDeriv αbar t| ≤ 30 := by
  unfold bump1DDeriv
  rcases le_total 0 t with ht | ht
  · rw [rightCutoffDeriv_of_le (s := -t) (by linarith), sub_zero]
    exact abs_stepPolyDeriv_le (clamp01_bounds _).1 (clamp01_bounds _).2
  · rw [rightCutoffDeriv_of_le (s := t) (by linarith), zero_sub, abs_neg]
    exact abs_stepPolyDeriv_le (clamp01_bounds _).1 (clamp01_bounds _).2

private lemma abs_bump1DDeriv_sub_le (αbar u v : ℝ) :
    |bump1DDeriv αbar u - bump1DDeriv αbar v| ≤ 720 * |u - v| := by
  have hrc : ∀ a b : ℝ, |rightCutoffDeriv αbar a - rightCutoffDeriv αbar b| ≤ 360 * |a - b| :=
    fun a b ↦ (abs_stepPolyDeriv_sub_le (clamp01_bounds _).1 (clamp01_bounds _).2
      (clamp01_bounds _).1 (clamp01_bounds _).2).trans (by
      have := abs_clamp01_sub_le (a - αbar) (b - αbar)
      rw [show a - αbar - (b - αbar) = a - b by ring] at this; linarith)
  have h1 := hrc u v
  have h2 := hrc (-u) (-v)
  rw [show -u - -v = -(u - v) by ring, abs_neg] at h2
  calc |bump1DDeriv αbar u - bump1DDeriv αbar v|
      = |(rightCutoffDeriv αbar u - rightCutoffDeriv αbar v) -
          (rightCutoffDeriv αbar (-u) - rightCutoffDeriv αbar (-v))| := by
            unfold bump1DDeriv; ring_nf
    _ ≤ |rightCutoffDeriv αbar u - rightCutoffDeriv αbar v| +
          |rightCutoffDeriv αbar (-u) - rightCutoffDeriv αbar (-v)| := abs_sub _ _
    _ ≤ 720 * |u - v| := by linarith

private lemma abs_bump1D_sub_le {αbar : ℝ} (hα : 1 ≤ αbar) (u v : ℝ) :
    |bump1D αbar u - bump1D αbar v| ≤ 30 * |u - v| := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := bump1D αbar) (f' := bump1DDeriv αbar) (s := Set.univ) (C := 30)
    (fun x _ ↦ (hasDerivAt_bump1D hα x).hasDerivWithinAt)
    (fun x _ ↦ by simpa [Real.norm_eq_abs] using abs_bump1DDeriv_le hα x)
    convex_univ (mem_univ v) (mem_univ u)

/-! ### 2. Smooth Compactly-Supported Extension and Taylor Remainder -/

private noncomputable def embed1CLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private lemma embed1CLM_x0 (x : EuclideanSpace ℝ (Fin 1)) : embed1CLM (x 0) = x := by
  ext i; fin_cases i; simp [embed1CLM]

private lemma norm_embed1CLM_sub (u v : ℝ) : ‖embed1CLM u - embed1CLM v‖ = |u - v| := by
  rw [← map_sub, embed1CLM, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    norm_smul, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]

private lemma hasDerivAt_embed1CLM (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ embed1CLM s) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) t := by
  simpa [embed1CLM] using (hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private lemma taylor_rem_of_holder {f f' : ℝ → ℝ} {p C_f : ℝ} (hp1 : 1 < p) (hCf : 0 < C_f)
    (hf_deriv : ∀ t, HasDerivAt f (f' t) t)
    (hf'_holder : ∀ u v, |f' u - f' v| ≤ C_f * |u - v| ^ (p - 1)) (x u : ℝ) :
    |f (x - u) - f x + u * f' x| ≤ C_f * |u| ^ p := by
  have hstep : ∀ c : ℝ, |c - x| ≤ |u| → |u| * |f' c - f' x| ≤ C_f * |u| ^ p := fun c hc ↦
    calc |u| * |f' c - f' x|
        ≤ |u| * (C_f * |c - x| ^ (p - 1)) :=
          mul_le_mul_of_nonneg_left (hf'_holder c x) (abs_nonneg _)
      _ ≤ |u| * (C_f * |u| ^ (p - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) hc (by linarith)) hCf.le) (abs_nonneg _)
      _ = C_f * (|u| * |u| ^ (p - 1)) := by ring
      _ = C_f * |u| ^ p := by
          rw [← Real.rpow_one_add' (abs_nonneg u) (by linarith : 1 + (p - 1) ≠ 0),
            show (1 : ℝ) + (p - 1) = p by ring]
  have hmvt : ∀ a b : ℝ, a < b → ∃ c ∈ Ioo a b, f b - f a = (b - a) * f' c := fun a b hab ↦ by
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' hab
      (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hf_deriv t)
    exact ⟨c, hc, by rw [hsl, mul_div_cancel₀ _ (sub_ne_zero.mpr hab.ne')]⟩
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · obtain ⟨c, hc, hba⟩ := hmvt x (x - u) (by linarith)
    rw [show f (x - u) - f x + u * f' x = (-u) * (f' c - f' x) by linarith, abs_mul, abs_neg]
    exact hstep c (by rw [abs_of_pos (by linarith [hc.1]), abs_of_neg hu]; linarith [hc.2])
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · obtain ⟨c, hc, hba⟩ := hmvt (x - u) x (by linarith)
    rw [show f (x - u) - f x + u * f' x = (-u) * (f' c - f' x) by linarith, abs_mul, abs_neg]
    exact hstep c (by rw [abs_of_neg (by linarith [hc.2]), abs_of_pos hu]; linarith [hc.1])

private lemma exists_smooth_cutoff_extension {p C αbar : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hC : 0 < C) (hα : 1 ≤ αbar) {m : EuclideanSpace ℝ (Fin 1) → ℝ} (hm : IsPSmooth p C m) :
    ∃ (f f' : ℝ → ℝ) (C_f M_f : ℝ), 0 < C_f ∧ 0 ≤ M_f ∧
      (∀ t, HasDerivAt f (f' t) t) ∧ (∀ t, |t| ≤ αbar → f t = m (embed1CLM t)) ∧
      (∀ t, αbar + 1 ≤ |t| → f t = 0) ∧ (∀ t, |f t| ≤ M_f) ∧
      (∀ x u, |f (x - u) - f x + u * f' x| ≤ C_f * |u| ^ p) := by
  have hp_eq : ((1 : ℕ) : ℝ) + (p - 1) = p := by norm_num
  have hord : smoothOrder p = 1 := by
    simpa [hp_eq] using smoothOrder_eq_of_add (q := 1) (s := p - 1) (by linarith) (by linarith)
  have hfrac : smoothFrac p = p - 1 := by
    simpa [hp_eq] using smoothFrac_eq_of_add (q := 1) (s := p - 1) (by linarith) (by linarith)
  have hm1 : ContDiff ℝ (1 : ℕ∞) m := by simpa [hord] using hm.1
  let g : ℝ → ℝ := fun t ↦ m (embed1CLM t)
  have hg_cd : ContDiff ℝ (1 : ℕ∞) g := hm1.comp embed1CLM.contDiff
  have hg_diff : ∀ t, HasDerivAt g (fderiv ℝ m (embed1CLM t) (EuclideanSpace.single 0 1)) t :=
    fun t ↦ ((hm1.differentiable (by simp) (embed1CLM t)).hasFDerivAt).comp_hasDerivAt t
      (hasDerivAt_embed1CLM t)
  let g' : ℝ → ℝ := fun t ↦ fderiv ℝ m (embed1CLM t) (EuclideanSpace.single 0 1)
  have hg'_cont : Continuous g' := by
    rw [show g' = deriv g from funext fun t ↦ (hg_diff t).deriv.symm]
    exact hg_cd.continuous_deriv le_rfl
  have hg'_holder : ∀ u v : ℝ, |g' u - g' v| ≤ C * |u - v| ^ (p - 1) := fun u v ↦ by
    have h2 := hm.2 (fun _ ↦ (0 : Fin 1)) (embed1CLM u) (embed1CLM v)
    rw [hfrac, norm_embed1CLM_sub] at h2
    have hid : ∀ {q : ℕ}, q = 1 → ∀ x : EuclideanSpace ℝ (Fin 1),
        iteratedFDeriv ℝ q m x (fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
          fderiv ℝ m x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      rintro _ rfl x
      exact iteratedFDeriv_one_apply (𝕜 := ℝ) (f := m) (x := x)
        (m := fun _ : Fin 1 ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    simpa [g', hid hord] using h2
  let R₂ : ℝ := αbar + 2
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -R₂) (b := R₂)).exists_bound_of_continuousOn
    hg_cd.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := -R₂) (b := R₂)).exists_bound_of_continuousOn
    hg'_cont.continuousOn
  let M0 : ℝ := max M₀ 0
  let M1 : ℝ := max M₁ 0
  have hM0_nn : 0 ≤ M0 := le_max_right _ _
  have hM1_nn : 0 ≤ M1 := le_max_right _ _
  have hg_bd : ∀ t ∈ Icc (-R₂) R₂, |g t| ≤ M0 := fun t ht ↦
    le_trans (by simpa [Real.norm_eq_abs] using hM₀ t ht) (le_max_left _ _)
  have hg'_bd : ∀ t ∈ Icc (-R₂) R₂, |g' t| ≤ M1 := fun t ht ↦
    le_trans (by simpa [Real.norm_eq_abs] using hM₁ t ht) (le_max_left _ _)
  have hg_lip : ∀ u ∈ Icc (-R₂) R₂, ∀ v ∈ Icc (-R₂) R₂, |g u - g v| ≤ M1 * |u - v| :=
    fun u hu v hv ↦ by
      simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g) (f' := g') (s := Icc (-R₂) R₂) (C := M1)
        (fun x _ ↦ (hg_diff x).hasDerivWithinAt)
        (fun x hx ↦ by simpa [Real.norm_eq_abs] using hg'_bd x hx) (convex_Icc _ _) hv hu
  let f : ℝ → ℝ := fun t ↦ bump1D αbar t * g t
  let f' : ℝ → ℝ := fun t ↦ bump1DDeriv αbar t * g t + bump1D αbar t * g' t
  let C_f : ℝ := 720 * M0 + 60 * M1 + C
  have hCf_pos : 0 < C_f := by positivity
  have hf_deriv : ∀ t, HasDerivAt f (f' t) t := fun t ↦ (hasDerivAt_bump1D hα t).mul (hg_diff t)
  have hf_bd : ∀ t, |f t| ≤ M0 := fun t ↦ by
    by_cases ht : |t| ≤ αbar + 1
    · have ht2 : t ∈ Icc (-R₂) R₂ := by
        obtain ⟨h1, h2⟩ := abs_le.mp ht; exact ⟨by linarith, by linarith⟩
      have hb := bump1D_bounds αbar t
      rw [show f t = bump1D αbar t * g t from rfl, abs_mul, abs_of_nonneg hb.1]
      exact (mul_le_mul hb.2 (hg_bd t ht2) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · push Not at ht; simp only [f, bump1D_eq_zero ht.le, zero_mul, abs_zero]; exact hM0_nn
  have hf'_bd : ∀ t, |f' t| ≤ 30 * M0 + M1 := fun t ↦ by
    by_cases ht : |t| ≤ αbar + 1
    · have ht2 : t ∈ Icc (-R₂) R₂ := by
        obtain ⟨h1, h2⟩ := abs_le.mp ht; exact ⟨by linarith, by linarith⟩
      have hb := bump1D_bounds αbar t
      calc |bump1DDeriv αbar t * g t + bump1D αbar t * g' t|
          ≤ |bump1DDeriv αbar t * g t| + |bump1D αbar t * g' t| := abs_add_le _ _
        _ = |bump1DDeriv αbar t| * |g t| + bump1D αbar t * |g' t| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hb.1]
        _ ≤ 30 * M0 + 1 * M1 := add_le_add
            (mul_le_mul (abs_bump1DDeriv_le hα t) (hg_bd t ht2) (abs_nonneg _) (by norm_num))
            (mul_le_mul hb.2 (hg'_bd t ht2) (abs_nonneg _) zero_le_one)
        _ = 30 * M0 + M1 := by ring
    · push Not at ht
      simp only [f', bump1D_eq_zero ht.le, bump1DDeriv_eq_zero (by linarith) ht.le,
        zero_mul, add_zero, abs_zero]
      linarith
  have hf'_holder : ∀ u v : ℝ, |f' u - f' v| ≤ C_f * |u - v| ^ (p - 1) := fun u v ↦ by
    by_cases huv : 1 ≤ |u - v|
    · calc |f' u - f' v| ≤ |f' u| + |f' v| := abs_sub _ _
        _ ≤ C_f * 1 := by simp only [C_f]; linarith [hf'_bd u, hf'_bd v]
        _ ≤ C_f * |u - v| ^ (p - 1) :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow huv (by linarith)) hCf_pos.le
    · push Not at huv
      by_cases hboth : αbar + 1 ≤ |u| ∧ αbar + 1 ≤ |v|
      · simp only [f', bump1D_eq_zero hboth.1, bump1DDeriv_eq_zero (by linarith) hboth.1,
          bump1D_eq_zero hboth.2, bump1DDeriv_eq_zero (by linarith) hboth.2,
          zero_mul, add_zero, sub_self, abs_zero]
        exact mul_nonneg hCf_pos.le (Real.rpow_nonneg (abs_nonneg _) _)
      · have hmem : ∀ a b : ℝ, |a - b| < 1 → ¬(αbar + 1 ≤ |a| ∧ αbar + 1 ≤ |b|) →
            a ∈ Icc (-R₂) R₂ := fun a b hab hnb ↦ by
          rw [mem_Icc, ← abs_le]
          by_cases ha : |a| ≤ αbar + 1
          · linarith
          · push Not at ha
            have hb : |b| < αbar + 1 := not_le.mp fun hb' ↦ hnb ⟨ha.le, hb'⟩
            linarith [abs_sub_abs_le_abs_sub a b]
        have huR : u ∈ Icc (-R₂) R₂ := hmem u v huv hboth
        have hvR : v ∈ Icc (-R₂) R₂ := hmem v u (by rwa [abs_sub_comm]) fun h ↦ hboth ⟨h.2, h.1⟩
        have hlin : |u - v| ≤ |u - v| ^ (p - 1) := by
          by_cases heq : u - v = 0
          · rw [heq, abs_zero, Real.zero_rpow (by linarith)]
          · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr heq)
              huv.le (by linarith : p - 1 ≤ 1)
        rw [show f' u - f' v = (bump1DDeriv αbar u - bump1DDeriv αbar v) * g u +
            bump1DDeriv αbar v * (g u - g v) + (bump1D αbar u - bump1D αbar v) * g' u +
            bump1D αbar v * (g' u - g' v) by simp only [f']; ring]
        have hb := bump1D_bounds αbar v
        have t1 : |(bump1DDeriv αbar u - bump1DDeriv αbar v) * g u| ≤
            720 * M0 * |u - v| ^ (p - 1) := by
          rw [abs_mul]
          have := mul_le_mul (abs_bump1DDeriv_sub_le αbar u v) (hg_bd u huR)
            (abs_nonneg _) (by positivity)
          have : 720 * M0 * |u - v| ≤ 720 * M0 * |u - v| ^ (p - 1) := by gcongr
          linarith
        have t2 : |bump1DDeriv αbar v * (g u - g v)| ≤ 30 * M1 * |u - v| ^ (p - 1) := by
          rw [abs_mul]
          have := mul_le_mul (abs_bump1DDeriv_le hα v) (hg_lip u huR v hvR)
            (abs_nonneg _) (by norm_num)
          have : 30 * M1 * |u - v| ≤ 30 * M1 * |u - v| ^ (p - 1) := by gcongr
          linarith
        have t3 : |(bump1D αbar u - bump1D αbar v) * g' u| ≤ 30 * M1 * |u - v| ^ (p - 1) := by
          rw [abs_mul]
          have := mul_le_mul (abs_bump1D_sub_le hα u v) (hg'_bd u huR)
            (abs_nonneg _) (by positivity)
          have : 30 * M1 * |u - v| ≤ 30 * M1 * |u - v| ^ (p - 1) := by gcongr
          linarith
        have t4 : |bump1D αbar v * (g' u - g' v)| ≤ C * |u - v| ^ (p - 1) := by
          rw [abs_mul, abs_of_nonneg hb.1]
          exact (mul_le_mul hb.2 (hg'_holder u v) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have htri : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
          linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
        calc _ ≤ (720 * M0 + 60 * M1 + C) * |u - v| ^ (p - 1) := by
              linarith [htri ((bump1DDeriv αbar u - bump1DDeriv αbar v) * g u)
                (bump1DDeriv αbar v * (g u - g v)) ((bump1D αbar u - bump1D αbar v) * g' u)
                (bump1D αbar v * (g' u - g' v))]
          _ = C_f * |u - v| ^ (p - 1) := rfl
  exact ⟨f, f', C_f, M0, hCf_pos, hM0_nn, hf_deriv,
    fun t ht ↦ by simp [f, g, bump1D_eq_one ht], fun t ht ↦ by simp [f, bump1D_eq_zero ht],
    hf_bd, taylor_rem_of_holder hp1 hCf_pos hf_deriv hf'_holder⟩

/-! ### 3. Bandlimited Convolution Error and Fubini Representation -/

private lemma abs_psiHat1_le_one (u : ℝ) : |psiHat1 u| ≤ 1 := by
  rw [psiHat1_def]
  split_ifs with h
  · rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by nlinarith [abs_le.mp h]) (by nlinarith [sq_nonneg u])
  · simp

private lemma conv_error_1D {f f' : ℝ → ℝ} {p C_f M_f : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hf_cont : Continuous f) (hf_bd : ∀ t, |f t| ≤ M_f)
    (htaylor : ∀ x u, |f (x - u) - f x + u * f' x| ≤ C_f * |u| ^ p)
    {K' : ℕ} (hK' : 1 ≤ K') (x : ℝ) :
    |(∫ y : ℝ, f y * ((K' : ℝ) * psi1 ((K' : ℝ) * (x - y)))) - f x| ≤
      (C_f * ∫ v : ℝ, |v| ^ p * |psi1 v|) / (K' : ℝ) ^ p := by
  set k : ℝ := (K' : ℝ)
  have hk0 : 0 < k := by positivity
  have hcov : ∫ y : ℝ, f y * (k * psi1 (k * (x - y))) = ∫ v : ℝ, f (x - v / k) * psi1 v := by
    have h1 : ∫ y : ℝ, f y * (k * psi1 (k * (x - y))) =
        ∫ u : ℝ, f (x + u) * (k * psi1 ((-k) * u)) := by
      have := MeasureTheory.integral_add_left_eq_self (μ := volume)
        (fun y : ℝ ↦ f y * (k * psi1 (k * (x - y)))) x
      rw [← this]; congr 1; ext u; congr 2; ring_nf
    have h2 : ∫ u : ℝ, f (x + u) * (k * psi1 ((-k) * u)) =
        k * ∫ u : ℝ, f (x - ((-k) * u) / k) * psi1 ((-k) * u) := by
      rw [← integral_const_mul]; congr 1; ext u
      rw [show x - (-k) * u / k = x + u by field_simp [hk0.ne']; ring]; ring
    rw [h1, h2, Measure.integral_comp_mul_left (fun v : ℝ ↦ f (x - v / k) * psi1 v) (-k),
      smul_eq_mul, inv_neg, abs_neg, abs_inv, abs_of_pos hk0, ← mul_assoc,
      mul_inv_cancel₀ hk0.ne', one_mul]
  rw [hcov]
  have hf_int : Integrable (fun v : ℝ ↦ f (x - v / k) * psi1 v) :=
    (integrable_psi1.norm.const_mul M_f).mono'
      ((hf_cont.comp (by fun_prop)).aestronglyMeasurable.mul integrable_psi1.aestronglyMeasurable)
      (Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hf_bd _) (abs_nonneg _))
  have hc_int : Integrable (fun v : ℝ ↦ f x * psi1 v) := integrable_psi1.const_mul (f x)
  have hsub_int : Integrable (fun v : ℝ ↦ f (x - v / k) * psi1 v - f x * psi1 v) :=
    hf_int.sub hc_int
  have hl_int : Integrable (fun v : ℝ ↦ (v / k * f' x) * psi1 v) :=
    (integrable_mul_psi1.const_mul (f' x / k)).congr (Eventually.of_forall fun v ↦ by ring)
  have hfx_eq : f x = ∫ v : ℝ, f x * psi1 v := by rw [integral_const_mul, integral_psi1, mul_one]
  have hlin_zero : ∫ v : ℝ, (v / k * f' x) * psi1 v = 0 := by
    rw [show (fun v : ℝ ↦ (v / k * f' x) * psi1 v) = fun v ↦ (f' x / k) * (v * psi1 v) by
        ext v; ring, integral_const_mul, integral_mul_psi1, mul_zero]
  have hdiff : (∫ v : ℝ, f (x - v / k) * psi1 v) - f x =
      ∫ v : ℝ, (f (x - v / k) - f x + v / k * f' x) * psi1 v := by
    conv_lhs => rw [hfx_eq]
    rw [← integral_sub hf_int hc_int, ← add_zero (∫ v : ℝ, _), ← hlin_zero,
      ← integral_add hsub_int hl_int]
    congr 1; ext v; ring
  rw [hdiff]
  have hdom : Integrable (fun v : ℝ ↦ (C_f / k ^ p) * (|v| ^ p * |psi1 v|)) :=
    (integrable_rpow_abs_mul_abs_psi1 (by linarith) hp2).const_mul _
  calc |∫ v : ℝ, (f (x - v / k) - f x + v / k * f' x) * psi1 v|
      ≤ ∫ v : ℝ, |(f (x - v / k) - f x + v / k * f' x) * psi1 v| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun v : ℝ ↦ (f (x - v / k) - f x + v / k * f' x) * psi1 v)
    _ ≤ ∫ v : ℝ, (C_f / k ^ p) * (|v| ^ p * |psi1 v|) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hdom
          (Eventually.of_forall fun v ↦ ?_)
        dsimp only; rw [abs_mul]
        have hrem := htaylor x (v / k)
        rw [abs_div, abs_of_pos hk0, Real.div_rpow (abs_nonneg v) hk0.le] at hrem
        calc |f (x - v / k) - f x + v / k * f' x| * |psi1 v|
            ≤ (C_f * (|v| ^ p / k ^ p)) * |psi1 v| :=
              mul_le_mul_of_nonneg_right hrem (abs_nonneg _)
          _ = (C_f / k ^ p) * (|v| ^ p * |psi1 v|) := by ring
    _ = (C_f * ∫ v : ℝ, |v| ^ p * |psi1 v|) / k ^ p := by rw [integral_const_mul]; ring

private lemma conv_eq_fourier_bandlimited {f : ℝ → ℝ} {R₁ : ℝ} (hR₁ : 0 < R₁)
    (hf_cont : Continuous f) (hf_supp : ∀ t, R₁ ≤ |t| → f t = 0)
    {K' : ℕ} (hK' : 1 ≤ K') (x : ℝ) :
    let k : ℝ := (K' : ℝ)
    let H : ℝ → ℂ := fun ξ ↦
      (∫ y in (-R₁)..R₁, (f y : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ξ * y)) *
        (psiHat1 (ξ / k) : ℂ)
    ∫ y : ℝ, f y * (k * psi1 (k * (x - y))) =
      (∫ ξ in (-k)..k, H ξ * Complex.exp (2 * Real.pi * Complex.I * ξ * x)).re := by
  intro k H
  have hk0 : 0 < k := by positivity
  have hsupp_eq : ∫ y : ℝ, f y * (k * psi1 (k * (x - y))) =
      ∫ y in (-R₁)..R₁, f y * (k * psi1 (k * (x - y))) := by
    rw [intervalIntegral.integral_of_le (by linarith : -R₁ ≤ R₁)]; symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
    have hge : R₁ ≤ |y| := by
      rcases hy with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [hf_supp y hge]
  let Φ : ℝ → ℝ → ℂ := fun y ξ ↦
    ((f y * psiHat1 (ξ / k) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ξ * (x - y))
  have hΦ_cont : Continuous (fun p : ℝ × ℝ ↦ Φ p.1 p.2) :=
    (Complex.continuous_ofReal.comp ((hf_cont.comp continuous_fst).mul
      (psiHat1_continuous.comp (continuous_snd.div_const k)))).mul (by fun_prop)
  have hΦ_re : ∀ y ξ : ℝ, (Φ y ξ).re =
      f y * (psiHat1 (ξ / k) * Real.cos (2 * Real.pi * ξ * (x - y))) := fun y ξ ↦ by
    have hexp : (Complex.exp (2 * Real.pi * Complex.I * ξ * (x - y))).re =
        Real.cos (2 * Real.pi * ξ * (x - y)) := by
      rw [show (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * ((x : ℂ) - (y : ℂ))) =
          (((2 * Real.pi * ξ * (x - y) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
    rw [show (Φ y ξ).re = (f y * psiHat1 (ξ / k)) *
        (Complex.exp (2 * Real.pi * Complex.I * ξ * (x - y))).re from Complex.re_ofReal_mul _ _,
      hexp]; ring
  have hinner : ∀ y : ℝ, f y * (k * psi1 (k * (x - y))) = (∫ ξ in (-k)..k, Φ y ξ).re := fun y ↦ by
    have hrescale : k * psi1 (k * (x - y)) =
        ∫ ξ in (-k)..k, psiHat1 (ξ / k) * Real.cos (2 * Real.pi * ξ * (x - y)) := by
      rw [psi1_def]
      have hsub := intervalIntegral.integral_comp_div
        (f := fun u : ℝ ↦ psiHat1 u * Real.cos (2 * Real.pi * u * (k * (x - y))))
        (a := -k) (b := k) hk0.ne'
      rw [neg_div, div_self hk0.ne', smul_eq_mul] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun ξ _ ↦ by congr 2; field_simp [hk0.ne']
    rw [hrescale, ← intervalIntegral.integral_const_mul]
    have hre := Complex.reCLM.intervalIntegral_comp_comm
      ((hΦ_cont.comp ((continuous_const (y := y)).prodMk continuous_id)).intervalIntegrable
        (μ := volume) (-k) k)
    simpa only [Function.comp_def, id_eq, Complex.reCLM_apply, hΦ_re] using hre
  rw [hsupp_eq, intervalIntegral.integral_congr fun y _ ↦ hinner y]
  have hΦ_prod : Integrable (Function.uncurry Φ)
      ((volume.restrict (Ioc (-R₁) R₁)).prod (volume.restrict (Ioc (-k) k))) := by
    rw [Measure.prod_restrict]
    exact (hΦ_cont.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := -R₁) (b := R₁)).prod (isCompact_Icc (a := -k) (b := k)))).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have houter_int : IntervalIntegrable (fun y ↦ ∫ ξ in (-k)..k, Φ y ξ) volume (-R₁) R₁ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    simp_rw [intervalIntegral.integral_of_le (by linarith : -k ≤ k)]
    exact hΦ_prod.integral_prod_left
  rw [show (∫ y in (-R₁)..R₁, (∫ ξ in (-k)..k, Φ y ξ).re) =
      (∫ y in (-R₁)..R₁, ∫ ξ in (-k)..k, Φ y ξ).re from by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.intervalIntegral_comp_comm houter_int]
  congr 1
  simp_rw [intervalIntegral.integral_of_le (by linarith : -R₁ ≤ R₁),
    intervalIntegral.integral_of_le (by linarith : -k ≤ k)]
  rw [MeasureTheory.integral_integral_swap hΦ_prod]
  refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ ?_
  simp only [H, intervalIntegral.integral_of_le (by linarith : -R₁ ≤ R₁), ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
  simp only [Φ, Complex.ofReal_mul]
  rw [show Complex.exp (2 * Real.pi * Complex.I * ξ * (x - y)) =
      Complex.exp (-2 * Real.pi * Complex.I * ξ * y) *
        Complex.exp (2 * Real.pi * Complex.I * ξ * x) by rw [← Complex.exp_add]; congr 1; ring]
  ring

private lemma fourier_H_props {f : ℝ → ℝ} {R₁ M_f k : ℝ} (hR₁ : 0 < R₁) (hMf : 0 ≤ M_f)
    (hf_cont : Continuous f) (hf_bd : ∀ t, |f t| ≤ M_f) :
    let H : ℝ → ℂ := fun ξ ↦
      (∫ y in (-R₁)..R₁, (f y : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ξ * y)) *
        (psiHat1 (ξ / k) : ℂ)
    Continuous H ∧ ∀ ξ : ℝ, ‖H ξ‖ ≤ 2 * R₁ * M_f := by
  intro H
  have hpt : ∀ ξ y : ℝ, ‖(f y : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ξ * y)‖ ≤ M_f :=
    fun ξ y ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (y : ℂ)) =
          ↑(-2 * Real.pi * ξ * y) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hf_bd y
  refine ⟨?_, fun ξ ↦ ?_⟩
  · have hF : Continuous fun ξ : ℝ ↦
        ∫ y in (-R₁)..R₁, (f y : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ξ * y) := by
      simp_rw [intervalIntegral.integral_of_le (by linarith : -R₁ ≤ R₁)]
      exact continuous_of_dominated (bound := fun _ ↦ M_f)
        (fun ξ ↦ ((Complex.continuous_ofReal.comp hf_cont).mul (by fun_prop)).aestronglyMeasurable)
        (fun ξ ↦ Eventually.of_forall fun y ↦ hpt ξ y)
        (integrableOn_const (hs :=
          measure_Ioc_lt_top.ne)) (Eventually.of_forall fun _ ↦ by fun_prop)
    exact hF.mul (Complex.continuous_ofReal.comp (psiHat1_continuous.comp
      (continuous_id.div_const k)))
  · simp only [H, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R₁) (b := R₁)
      (C := M_f) (fun y _ ↦ hpt ξ y)
    rw [sub_neg_eq_add, abs_of_pos (by linarith : 0 < R₁ + R₁)] at hn
    have hI : ‖∫ y in (-R₁)..R₁, (f y : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ξ * y)‖ ≤
        2 * R₁ * M_f := by linarith
    exact (mul_le_mul hI (abs_psiHat1_le_one _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)

/-! ### 4. Packing Sigmoid Terms into `WeightVec 1 1 r` -/

private noncomputable def singleSigmoidNet {r : ℕ} (hr : 1 ≤ r) (a b c : ℝ) : WeightVec 1 1 r :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | .inputW i _ => if i = ⟨0, hr⟩ then a else 0
    | .inputB i => if i = ⟨0, hr⟩ then b else 0
    | .hiddenW _ _ _ => 0
    | .hiddenB _ _ => 0
    | .outputW k => if k = ⟨0, hr⟩ then c else 0

private lemma evalNet_singleSigmoidNet {r : ℕ} (hr : 1 ≤ r) (a b c : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    evalNet (singleSigmoidNet hr a b c) x = c * Real.sigmoid (a * x 0 + b) := by
  rw [evalNet_eq_sum le_rfl, Finset.sum_eq_single ⟨0, hr⟩]
  · simp [singleSigmoidNet, evalLayerNet_zero]
  · intro k _ hk; simp [singleSigmoidNet, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma abs_singleSigmoidNet_le {r : ℕ} (hr : 1 ≤ r) {a b c Ba Bb Bc : ℝ}
    (ha : |a| ≤ Ba) (hb : |b| ≤ Bb) (hc : |c| ≤ Bc) :
    (∀ i j, |singleSigmoidNet hr a b c (.inputW i j)| ≤ Ba) ∧
    (∀ i, |singleSigmoidNet hr a b c (.inputB i)| ≤ Bb) ∧
    (∀ k, |singleSigmoidNet hr a b c (.outputW k)| ≤ Bc) :=
  ⟨fun i _ ↦ by
      simp only [singleSigmoidNet, PiLp.toLp_apply]
      split_ifs
      · exact ha
      · rw [abs_zero]; exact (abs_nonneg _).trans ha,
   fun i ↦ by
      simp only [singleSigmoidNet, PiLp.toLp_apply]
      split_ifs
      · exact hb
      · rw [abs_zero]; exact (abs_nonneg _).trans hb,
   fun k ↦ by
      simp only [singleSigmoidNet, PiLp.toLp_apply]
      split_ifs
      · exact hc
      · rw [abs_zero]; exact (abs_nonneg _).trans hc⟩

private lemma sum_Icc_int_eq_sum_range (N : ℕ) (F : ℤ → ℝ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), F n =
      ∑ s ∈ Finset.range (2 * N + 1), F ((s : ℤ) - (N : ℤ)) := by
  symm
  refine Finset.sum_bij (fun s _ ↦ (s : ℤ) - (N : ℤ)) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro s hs; rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega
  · intro s₁ _ s₂ _ h; omega
  · intro n hn; rw [Finset.mem_Icc] at hn
    exact ⟨(n + (N : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩

private lemma pack_sigmoid_sum_eq {r K N : ℕ} (hr : 1 ≤ r) {h δ η : ℝ} (c : ℤ → ℝ)
    (h2M : 2 * (2 * N + 1) ≤ K ^ 1) (x : EuclideanSpace ℝ (Fin 1)) :
    let M : ℕ := 2 * N + 1
    let wSub : Fin (K ^ 1) → WeightVec 1 1 r := fun s ↦
      if s.1 < M then
        singleSigmoidNet hr (1 / η) ((-(((s.1 : ℤ) - (N : ℤ) : ℤ) : ℝ) * h + δ) / η)
          (c ((s.1 : ℤ) - (N : ℤ)))
      else if s.1 < 2 * M then
        singleSigmoidNet hr (1 / η) ((-((((s.1 - M : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * h - δ) / η)
          (-c (((s.1 - M : ℕ) : ℤ) - (N : ℤ)))
      else 0
    ∑ s : Fin (K ^ 1), evalNet (wSub s) x =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        c n * (Real.sigmoid ((x 0 - (n : ℝ) * h + δ) / η) -
          Real.sigmoid ((x 0 - (n : ℝ) * h - δ) / η)) := by
  intro M wSub
  let F : ℕ → ℝ := fun s ↦ if hs : s < K ^ 1 then evalNet (wSub ⟨s, hs⟩) x else 0
  have hfin : ∑ s : Fin (K ^ 1), evalNet (wSub s) x = ∑ s ∈ Finset.range (K ^ 1), F s := by
    rw [show ∑ s : Fin (K ^ 1), evalNet (wSub s) x = ∑ s : Fin (K ^ 1), F s.1 from
      Finset.sum_congr rfl fun s _ ↦ by simp only [F, s.2, ↓reduceDIte], Fin.sum_univ_eq_sum_range]
  rw [hfin, show K ^ 1 = (M + M) + (K ^ 1 - 2 * M) by omega,
    Finset.sum_range_add, Finset.sum_range_add]
  have hpart3 : ∑ s ∈ Finset.range (K ^ 1 - 2 * M), F (M + M + s) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      simp only [F, wSub]; split_ifs <;> [omega; omega; simp; rfl]
  have hpart1 : ∑ s ∈ Finset.range M, F s =
      ∑ s ∈ Finset.range M, c ((s : ℤ) - (N : ℤ)) *
        Real.sigmoid ((x 0 - (((s : ℤ) - (N : ℤ) : ℤ) : ℝ) * h + δ) / η) :=
    Finset.sum_congr rfl fun s hs ↦ by
      have hsM : s < M := Finset.mem_range.mp hs
      have hsK : s < K ^ 1 := by omega
      simp only [F, hsK, ↓reduceDIte, wSub, hsM, ↓reduceIte, evalNet_singleSigmoidNet]
      congr 2; ring
  have hpart2 : ∑ s ∈ Finset.range M, F (M + s) =
      ∑ s ∈ Finset.range M, (-c ((s : ℤ) - (N : ℤ))) *
        Real.sigmoid ((x 0 - (((s : ℤ) - (N : ℤ) : ℤ) : ℝ) * h - δ) / η) :=
    Finset.sum_congr rfl fun s hs ↦ by
      have hsM : s < M := Finset.mem_range.mp hs
      have hsK : M + s < K ^ 1 := by omega
      have hnot : ¬(M + s < M) := by omega
      have hlt2 : M + s < 2 * M := by omega
      simp only [F, hsK, ↓reduceDIte, wSub, hnot, hlt2, ↓reduceIte, Nat.add_sub_cancel_left,
        evalNet_singleSigmoidNet]
      congr 2; ring
  rw [hpart1, hpart2, hpart3, add_zero, ← Finset.sum_add_distrib, sum_Icc_int_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-! ### 5. Main Theorem (`d = 1, q = 1, 1 < p ≤ 2, L = 1`) -/

/-- One-dimensional `L = 1, q = 1, 1 < p ≤ 2` boundary case of Lemma 1:
every `(p, C)`-smooth function on `ℝ` is uniformly approximated on `[-αbar, αbar)` to error
`O(K^{-p})` by a sum of `K` shallow (`L = 1`) logistic-sigmoid networks with weights bounded by
`αbar * K * log K` (input layer) and `O(K^2)` (output layer). -/
theorem le1_shallow_dim1 {r : ℕ} {p C αbar : ℝ} (hr : 1 ≤ r) (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hC : 0 < C) (hα : 1 ≤ αbar) {m : EuclideanSpace ℝ (Fin 1) → ℝ} (hm : IsPSmooth p C m) :
    ∃ (c_out c_err : ℝ) (K₀ : ℕ), 0 < c_out ∧ 0 < c_err ∧ 2 ≤ K₀ ∧
      ∀ K : ℕ, K₀ ≤ K →
        ∃ wSub : Fin (K ^ 1) → WeightVec 1 1 r,
          (∀ s i j, |wSub s (.inputW i j)| ≤ αbar * (K : ℝ) * Real.log (K : ℝ)) ∧
          (∀ s i, |wSub s (.inputB i)| ≤ αbar * (K : ℝ) * Real.log (K : ℝ)) ∧
          (∀ s k, |wSub s (.outputW k)| ≤ c_out * (K : ℝ) ^ 2) ∧
          ∀ x ∈ halfOpenCube 1 αbar,
            |m x - ∑ s : Fin (K ^ 1), evalNet (wSub s) x| ≤ c_err / (K : ℝ) ^ p := by
  obtain ⟨f, f', C_f, M_f, hCf_pos, hMf_nn, hf_deriv, hf_eq, hf_supp, hf_bd, htaylor⟩ :=
    exists_smooth_cutoff_extension hp1 hp2 hC hα hm
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hf_deriv t).continuousAt
  obtain ⟨C_err, C_coef, K₁, hCerr_pos, hCcoef_pos, hK₁, hdeconv⟩ := deconv_sigmoid_approx_1D hα
  let R₁ : ℝ := αbar + 1
  have hR₁_pos : 0 < R₁ := by linarith
  let M_H : ℝ := 2 * R₁ * M_f
  have hMH_nn : 0 ≤ M_H := by positivity
  let C_conv : ℝ := C_f * ∫ v : ℝ, |v| ^ p * |psi1 v|
  have hCconv_nn : 0 ≤ C_conv := mul_nonneg hCf_pos.le (integral_nonneg fun _ ↦ by positivity)
  let C_pack : ℕ := Nat.ceil (80 * (αbar + 2)) + 10
  have hCpack_pos : 0 < C_pack := by omega
  let B : ℝ := (αbar + 3) * 4 * Real.pi ^ 2
  have hB_gt1 : 1 < B := by dsimp only [B]; nlinarith [Real.pi_gt_three]
  let K_min : ℕ := max K₁ (Nat.ceil (Real.exp B))
  let K₀ : ℕ := max 2 (C_pack * K_min)
  let c_out : ℝ := C_coef * M_H + 1
  let c_err : ℝ := (C_conv + C_err * M_H + 1) * (2 * (C_pack : ℝ)) ^ p
  refine ⟨c_out, c_err, K₀, by positivity, by positivity, le_max_left _ _, fun K hK ↦ ?_⟩
  let K' : ℕ := K / C_pack
  have hK'_ge_min : K_min ≤ K' :=
    (Nat.le_div_iff_mul_le hCpack_pos).mpr (by rw [mul_comm]; exact (le_max_right _ _).trans hK)
  have hK'_ge_K₁ : K₁ ≤ K' := (le_max_left _ _).trans hK'_ge_min
  have hK'_ge2 : 2 ≤ K' := hK₁.trans hK'_ge_K₁
  have hK'_ge1R : (1 : ℝ) ≤ (K' : ℝ) := by exact_mod_cast (by omega : 1 ≤ K')
  have hK'_pos : (0 : ℝ) < (K' : ℝ) := by positivity
  have hK_ge_prod : C_pack * K' ≤ K := Nat.mul_div_le K C_pack
  have hK'_le_K : (K' : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast le_trans (Nat.le_mul_of_pos_left K' hCpack_pos) hK_ge_prod
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le hK'_pos hK'_le_K
  have hK_le_double : (K : ℝ) ≤ 2 * (C_pack : ℝ) * (K' : ℝ) := by
    have hdiv : C_pack * K' + K % C_pack = K := Nat.div_add_mod K C_pack
    have hmod : K % C_pack < C_pack := Nat.mod_lt K hCpack_pos
    have hle1 : C_pack ≤ C_pack * K' := Nat.le_mul_of_pos_right C_pack (by omega)
    exact_mod_cast (by calc K = C_pack * K' + K % C_pack := hdiv.symm
      _ ≤ C_pack * K' + C_pack * K' := by omega
      _ = 2 * C_pack * K' := by ring : K ≤ 2 * C_pack * K')
  have hlogK'_ge_B : B ≤ Real.log (K' : ℝ) := by
    have hexp : Real.exp B ≤ (K' : ℝ) :=
      (Nat.le_ceil (Real.exp B)).trans (by exact_mod_cast (le_max_right _ _).trans hK'_ge_min)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos B) hexp
  have hlogK'_pos : 0 < Real.log (K' : ℝ) := by linarith
  have hlogK_ge1 : 1 ≤ Real.log (K : ℝ) :=
    le_trans hB_gt1.le (hlogK'_ge_B.trans (Real.log_le_log hK'_pos hK'_le_K))
  let h : ℝ := (20 * (K' : ℝ))⁻¹
  let δ : ℝ := (4 * (K' : ℝ))⁻¹
  let η : ℝ := Real.log (K' : ℝ) / (4 * Real.pi ^ 2 * (K' : ℝ))
  let N : ℕ := Nat.ceil (20 * (αbar + 2) * (K' : ℝ))
  let H : ℝ → ℂ := fun ξ ↦
    (∫ y in (-R₁)..R₁, (f y : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ξ * y)) *
      (psiHat1 (ξ / (K' : ℝ)) : ℂ)
  obtain ⟨hH_cont, hH_bound_all⟩ := fourier_H_props (k := (K' : ℝ)) hR₁_pos hMf_nn hf_cont hf_bd
  obtain ⟨hc_bd, herr_deconv⟩ := hdeconv K' hK'_ge_K₁ H M_H
    (hH_cont.intervalIntegrable (-(K' : ℝ)) (K' : ℝ)) hMH_nn fun ξ _ ↦ hH_bound_all ξ
  set c : ℤ → ℝ := fun n ↦ (h / (2 * δ)) * (∫ ξ in (-(K' : ℝ))..(K' : ℝ),
    (H ξ / (sigmoidKernelHat η δ ξ : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * ξ * (n * h))).re
  let M : ℕ := 2 * N + 1
  have h2M_le_K : 2 * M ≤ K ^ 1 := by
    rw [pow_one]
    have hN_lt : (N : ℝ) < 20 * (αbar + 2) * (K' : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hpack : ((2 * M : ℕ) : ℝ) ≤ ((C_pack * K' : ℕ) : ℝ) := by
      have hceil : 80 * (αbar + 2) ≤ (Nat.ceil (80 * (αbar + 2)) : ℝ) := Nat.le_ceil _
      have hM_cast : ((2 * M : ℕ) : ℝ) = 4 * (N : ℝ) + 2 := by simp only [M]; push_cast; ring
      have hC_cast : ((C_pack * K' : ℕ) : ℝ) =
          ((Nat.ceil (80 * (αbar + 2)) : ℝ) + 10) * (K' : ℝ) := by
            simp only [C_pack]; push_cast; rfl
      nlinarith
    exact (by exact_mod_cast hpack : 2 * M ≤ C_pack * K').trans hK_ge_prod
  let wSub : Fin (K ^ 1) → WeightVec 1 1 r := fun s ↦
    if s.1 < M then
      singleSigmoidNet hr (1 / η) ((-(((s.1 : ℤ) - (N : ℤ) : ℤ) : ℝ) * h + δ) / η)
        (c ((s.1 : ℤ) - (N : ℤ)))
    else if s.1 < 2 * M then
      singleSigmoidNet hr (1 / η) ((-((((s.1 - M : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * h - δ) / η)
        (-c (((s.1 - M : ℕ) : ℤ) - (N : ℤ)))
    else 0
  have hη_pos : 0 < η := by positivity
  have hinv_η_bound : (αbar + 3) / η ≤ αbar * (K : ℝ) * Real.log (K : ℝ) := by
    rw [show (αbar + 3) / η = (B / Real.log (K' : ℝ)) * (K' : ℝ) by
      simp only [η, B]; field_simp [hlogK'_pos.ne', hK'_pos.ne', Real.pi_pos.ne']]
    have hle1 : B / Real.log (K' : ℝ) ≤ 1 := (div_le_one hlogK'_pos).mpr hlogK'_ge_B
    have hK_le1 : (K : ℝ) ≤ αbar * (K : ℝ) := by nlinarith
    have hK_le2 : αbar * (K : ℝ) ≤ αbar * (K : ℝ) * Real.log (K : ℝ) := by nlinarith
    exact (mul_le_mul_of_nonneg_right hle1 hK'_pos.le).trans (by linarith)
  have h1_inv_η : |1 / η| ≤ αbar * (K : ℝ) * Real.log (K : ℝ) := by
    rw [abs_of_pos (one_div_pos.mpr hη_pos)]
    exact (div_le_div_of_nonneg_right (by linarith : (1 : ℝ) ≤ αbar + 3) hη_pos.le).trans
      hinv_η_bound
  have hshift_bound : ∀ n : ℤ, |n| ≤ (N : ℤ) → ∀ σ : ℝ, |σ| = δ →
      |(-(n : ℝ) * h + σ) / η| ≤ αbar * (K : ℝ) * Real.log (K : ℝ) := fun n hn σ hσ ↦ by
    rw [abs_div, abs_of_pos hη_pos]
    refine (div_le_div_of_nonneg_right ?_ hη_pos.le).trans hinv_η_bound
    have hnR : |(n : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hn
    have hN_lt : (N : ℝ) < 20 * (αbar + 2) * (K' : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hh_pos : 0 < h := by positivity
    have hNh : (N : ℝ) * h ≤ αbar + 2 + 1 / (20 * (K' : ℝ)) := by
      have : (20 * (αbar + 2) * (K' : ℝ) + 1) * h = αbar + 2 + 1 / (20 * (K' : ℝ)) := by
        simp only [h]; field_simp [hK'_pos.ne']
      linarith [mul_le_mul_of_nonneg_right hN_lt.le hh_pos.le]
    have hk2 : (2 : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hK'_ge2
    have h1 : 1 / (20 * (K' : ℝ)) ≤ 1 / 40 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : δ ≤ 1 / 8 := by
      simp only [δ]; rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc |-(n : ℝ) * h + σ| ≤ |-(n : ℝ) * h| + |σ| := abs_add_le _ _
      _ = |(n : ℝ)| * h + δ := by rw [abs_mul, abs_neg, abs_of_pos hh_pos, hσ]
      _ ≤ (N : ℝ) * h + δ := by gcongr
      _ ≤ αbar + 3 := by linarith
  have hc_out_bound : ∀ n : ℤ, |c n| ≤ c_out * (K : ℝ) ^ 2 := fun n ↦ by
    have hpow : (K' : ℝ) ^ ((3 : ℝ) / 2) ≤ (K : ℝ) ^ 2 :=
      ((Real.rpow_le_rpow_of_exponent_le hK'_ge1R (by norm_num)).trans_eq
        (Real.rpow_two (K' : ℝ))).trans (by gcongr)
    calc |c n| ≤ C_coef * M_H * (K' : ℝ) ^ ((3 : ℝ) / 2) := hc_bd n
      _ ≤ C_coef * M_H * (K : ℝ) ^ 2 := by gcongr
      _ ≤ c_out * (K : ℝ) ^ 2 := by dsimp only [c_out]; nlinarith [sq_nonneg (K : ℝ)]
  have hw_bds : ∀ s : Fin (K ^ 1),
      (∀ i j, |wSub s (.inputW i j)| ≤ αbar * (K : ℝ) * Real.log (K : ℝ)) ∧
      (∀ i, |wSub s (.inputB i)| ≤ αbar * (K : ℝ) * Real.log (K : ℝ)) ∧
      (∀ k, |wSub s (.outputW k)| ≤ c_out * (K : ℝ) ^ 2) := fun s ↦ by
    simp only [wSub]; split_ifs with h1 h2
    · exact abs_singleSigmoidNet_le hr h1_inv_η
        (hshift_bound _ (by rw [abs_le]; omega) δ (abs_of_pos (by positivity))) (hc_out_bound _)
    · refine abs_singleSigmoidNet_le hr h1_inv_η ?_ ?_
      · rw [sub_eq_add_neg]
        exact hshift_bound _ (by rw [abs_le]; omega) (-δ)
          (by rw [abs_neg, abs_of_pos (by positivity)])
      · rw [abs_neg]; exact hc_out_bound _
    · refine ⟨fun _ _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
      · simp only [PiLp.zero_apply, abs_zero]; exact (abs_nonneg _).trans h1_inv_η
      · simp only [PiLp.zero_apply, abs_zero]; exact (abs_nonneg _).trans h1_inv_η
      · simp only [PiLp.zero_apply, abs_zero]; positivity
  refine ⟨wSub, fun s ↦ (hw_bds s).1, fun s ↦ (hw_bds s).2.1, fun s ↦ (hw_bds s).2.2, ?_⟩
  intro x hx
  have hx0 : |x 0| ≤ αbar := (mem_closedCube_iff_abs_le.mp
    (halfOpenCube_subset_closedCube 1 αbar hx)) 0
  rw [pack_sigmoid_sum_eq hr c h2M_le_K x]
  have hfx : m x = f (x 0) := by rw [hf_eq (x 0) hx0, embed1CLM_x0]
  have hconv := conv_error_1D hp1 hp2 hf_cont hf_bd htaylor (by omega : 1 ≤ K') (x 0)
  have hfub := conv_eq_fourier_bandlimited hR₁_pos hf_cont hf_supp (by omega : 1 ≤ K') (x 0)
  have htri : |m x - ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        c n * (Real.sigmoid ((x 0 - (n : ℝ) * h + δ) / η) -
          Real.sigmoid ((x 0 - (n : ℝ) * h - δ) / η))| ≤
      C_conv / (K' : ℝ) ^ p + C_err * M_H / (K' : ℝ) ^ 4 := by
    rw [hfx]
    have h1 : |f (x 0) - (∫ y : ℝ, f y * ((K' : ℝ) * psi1 ((K' : ℝ) * (x 0 - y))))| ≤
        C_conv / (K' : ℝ) ^ p := by rw [abs_sub_comm]; exact hconv
    rw [hfub] at h1
    exact (abs_sub_le _ _ _).trans (add_le_add h1 (herr_deconv (x 0) hx0))
  have hk'p_le4 : (K' : ℝ) ^ p ≤ (K' : ℝ) ^ 4 := by
    simpa [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le hK'_ge1R (by norm_num; linarith : p ≤ ((4 : ℕ) : ℝ))
  have h4_le_p : C_err * M_H / (K' : ℝ) ^ 4 ≤ C_err * M_H / (K' : ℝ) ^ p :=
    div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hK'_pos p) hk'p_le4
  have hK_pow : (K : ℝ) ^ p ≤ (2 * (C_pack : ℝ)) ^ p * (K' : ℝ) ^ p := by
    rw [← Real.mul_rpow (by positivity) hK'_pos.le]
    exact Real.rpow_le_rpow (by positivity) hK_le_double (by linarith)
  calc |m x - ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          c n * (Real.sigmoid ((x 0 - (n : ℝ) * h + δ) / η) -
            Real.sigmoid ((x 0 - (n : ℝ) * h - δ) / η))|
      ≤ (C_conv + C_err * M_H) / (K' : ℝ) ^ p := by
        rw [add_div]; exact htri.trans (add_le_add le_rfl h4_le_p)
    _ ≤ (C_conv + C_err * M_H + 1) / (K' : ℝ) ^ p :=
        div_le_div_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hK'_pos p).le
    _ = c_err / ((2 * (C_pack : ℝ)) ^ p * (K' : ℝ) ^ p) := by
        simp only [c_err]
        field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * (C_pack : ℝ)) p).ne',
          (Real.rpow_pos_of_pos hK'_pos p).ne']
    _ ≤ c_err / (K : ℝ) ^ p :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hK_pos p) hK_pow

end Papers.arxiv_2608_25743
