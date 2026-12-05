/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Paula Cambeses-Franco,
   "Second order periodic boundary value problems with reflection and piecewise constant
   arguments", arXiv:2601.13291 (v1), https://arxiv.org/abs/2601.13291. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13291.GreensGm
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical Properties of the Green's Function $G_m$

Formalizes Proposition `\ref{propg}` items 1–6 (continuity, off-diagonal $C^2$ regularity,
lateral derivative limits and unit jump, second-order reflection ODE, and $t$-periodicity at
$\pm T$) for `greensGm` in Section 4.1 of Cabada–Cambeses-Franco (`arXiv:2601.13291v1`).
Symmetry properties (items 7–8) are formalized in `GreensGm`; `s`-variable properties
(items 9–11), Remark `\eqref{vint}`, and `(simp1)` kernel characterization are in `GreensGmProps`.
-/

public section

noncomputable section

open Set Filter Topology

namespace Papers.arxiv_2601_13291

/-! ### Section 1: Global smooth-plus-kink decomposition and continuity of `G_m` -/

private def antiKink (c u : ℝ) : ℝ :=
  if u < 0 then (Real.sin (c * u) - Real.sinh (c * u)) / (2 * c) else 0

private def antiKinkDeriv (c u : ℝ) : ℝ :=
  if u < 0 then (Real.cos (c * u) - Real.cosh (c * u)) / 2 else 0

private def antiKinkDeriv2 (c u : ℝ) : ℝ :=
  if u < 0 then c * (-Real.sin (c * u) - Real.sinh (c * u)) / 2 else 0

private def diagKink (c u : ℝ) : ℝ :=
  if u < 0 then (Real.sin (c * u) + Real.sinh (c * u)) / (2 * c) else 0

private def diagKinkDeriv (c u : ℝ) : ℝ :=
  if u < 0 then (Real.cos (c * u) + Real.cosh (c * u)) / 2 else 0

private def diagKinkDeriv2 (c u : ℝ) : ℝ :=
  if u < 0 then c * (-Real.sin (c * u) + Real.sinh (c * u)) / 2 else 0

private lemma continuous_ite_lt_zero {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0) :
    Continuous (fun u ↦ if u < 0 then f u else 0) := by
  have h : (fun u ↦ if u < 0 then f u else 0) = fun u ↦ f (min u 0) := by
    ext u
    rcases lt_or_ge u 0 with hu | hu
    · simp [hu, min_eq_left hu.le]
    · simp [not_lt.mpr hu, min_eq_right hu, hf0]
  rw [h]
  exact hf.comp (continuous_id.min continuous_const)

private lemma hasDerivAt_ite_lt_zero {f f' : ℝ → ℝ}
    (hf : ∀ u, HasDerivAt f (f' u) u) (hf0 : f 0 = 0) (hf'0 : f' 0 = 0) (u : ℝ) :
    HasDerivAt (fun x ↦ if x < 0 then f x else 0) (if u < 0 then f' u else 0) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    refine (hf u).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu] with x hx
    exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]
    have hL : HasDerivWithinAt (fun x ↦ if x < 0 then f x else 0) 0 (Iic 0) 0 := by
      have hf0' : HasDerivWithinAt f 0 (Iic 0) 0 := by
        simpa [hf'0] using (hf 0).hasDerivWithinAt
      refine hf0'.congr (fun x hx ↦ ?_) (by simp [hf0])
      rcases lt_or_eq_of_le (mem_Iic.mp hx) with hx' | rfl
      · exact ite_eq_left_iff.mpr fun h ↦ absurd hx' h
      · simp [hf0]
    have hR : HasDerivWithinAt (fun x ↦ if x < 0 then f x else 0) 0 (Ici 0) 0 := by
      refine (hasDerivWithinAt_const 0 (Ici 0) 0).congr (fun x hx ↦ ?_) (by simp)
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (mem_Ici.mp hx))
    have hU := hL.union hR
    rw [Iic_union_Ici] at hU
    exact hasDerivWithinAt_univ.mp hU
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu.le)]
    refine (hasDerivAt_const u 0).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with x hx
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (mem_Ioi.mp hx).le)

private lemma antiKink_hasDerivAt {c : ℝ} (hc : c ≠ 0) (u : ℝ) :
    HasDerivAt (antiKink c) (antiKinkDeriv c u) u := by
  have h : ∀ x, HasDerivAt (fun y ↦ (Real.sin (c * y) - Real.sinh (c * y)) / (2 * c))
      ((Real.cos (c * x) - Real.cosh (c * x)) / 2) x := by
    intro x
    have hc1 : HasDerivAt (fun y ↦ c * y) c x := by simpa using (hasDerivAt_id x).const_mul c
    have hs : HasDerivAt (fun y ↦ Real.sin (c * y)) (Real.cos (c * x) * c) x :=
      (Real.hasDerivAt_sin (c * x)).comp x hc1
    have hsh : HasDerivAt (fun y ↦ Real.sinh (c * y)) (Real.cosh (c * x) * c) x :=
      (Real.hasDerivAt_sinh (c * x)).comp x hc1
    convert (hs.sub hsh).div_const (2 * c) using 1
    field_simp [hc]
  exact hasDerivAt_ite_lt_zero h (by simp) (by simp) u

private lemma antiKinkDeriv_hasDerivAt (c u : ℝ) :
    HasDerivAt (antiKinkDeriv c) (antiKinkDeriv2 c u) u := by
  have h : ∀ x, HasDerivAt (fun y ↦ (Real.cos (c * y) - Real.cosh (c * y)) / 2)
      (c * (-Real.sin (c * x) - Real.sinh (c * x)) / 2) x := by
    intro x
    have hc1 : HasDerivAt (fun y ↦ c * y) c x := by simpa using (hasDerivAt_id x).const_mul c
    have hcs : HasDerivAt (fun y ↦ Real.cos (c * y)) (-Real.sin (c * x) * c) x :=
      (Real.hasDerivAt_cos (c * x)).comp x hc1
    have hch : HasDerivAt (fun y ↦ Real.cosh (c * y)) (Real.sinh (c * x) * c) x :=
      (Real.hasDerivAt_cosh (c * x)).comp x hc1
    convert (hcs.sub hch).div_const 2 using 1
    ring
  exact hasDerivAt_ite_lt_zero h (by simp) (by simp) u

private lemma continuous_antiKink (c : ℝ) : Continuous (antiKink c) :=
  continuous_ite_lt_zero
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).sub
      (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).div_const _)
    (by simp)

private lemma continuous_antiKinkDeriv (c : ℝ) : Continuous (antiKinkDeriv c) :=
  continuous_ite_lt_zero
    (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).div_const _)
    (by simp)

private lemma continuous_antiKinkDeriv2 (c : ℝ) : Continuous (antiKinkDeriv2 c) :=
  continuous_ite_lt_zero
    ((continuous_const.mul
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg.sub
        (Real.continuous_sinh.comp (continuous_const.mul continuous_id)))).div_const _)
    (by simp)

private lemma continuous_diagKink (c : ℝ) : Continuous (diagKink c) :=
  continuous_ite_lt_zero
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).add
      (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).div_const _)
    (by simp)

private lemma continuous_diagKinkDeriv2 (c : ℝ) : Continuous (diagKinkDeriv2 c) :=
  continuous_ite_lt_zero
    ((continuous_const.mul
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg.add
        (Real.continuous_sinh.comp (continuous_const.mul continuous_id)))).div_const _)
    (by simp)

private lemma diagKink_hasDerivAt {c u : ℝ} (hc : c ≠ 0) (hu : u ≠ 0) :
    HasDerivAt (diagKink c) (diagKinkDeriv c u) u := by
  rcases lt_or_gt_of_ne hu with hu' | hu'
  · have hd : HasDerivAt (fun y ↦ (Real.sin (c * y) + Real.sinh (c * y)) / (2 * c))
        ((Real.cos (c * u) + Real.cosh (c * u)) / 2) u := by
      have hc1 : HasDerivAt (fun y ↦ c * y) c u := by simpa using (hasDerivAt_id u).const_mul c
      have hs : HasDerivAt (fun y ↦ Real.sin (c * y)) (Real.cos (c * u) * c) u :=
        (Real.hasDerivAt_sin (c * u)).comp u hc1
      have hsh : HasDerivAt (fun y ↦ Real.sinh (c * y)) (Real.cosh (c * u) * c) u :=
        (Real.hasDerivAt_sinh (c * u)).comp u hc1
      convert (hs.add hsh).div_const (2 * c) using 1
      field_simp [hc]
    rw [diagKinkDeriv, ite_eq_left_iff.mpr fun h ↦ absurd hu' h]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu'] with x hx
    exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
  · rw [diagKinkDeriv, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu'.le)]
    refine (hasDerivAt_const u 0).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu'] with x hx
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (mem_Ioi.mp hx).le)

private lemma diagKinkDeriv_hasDerivAt {c u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (diagKinkDeriv c) (diagKinkDeriv2 c u) u := by
  rcases lt_or_gt_of_ne hu with hu' | hu'
  · have hd : HasDerivAt (fun y ↦ (Real.cos (c * y) + Real.cosh (c * y)) / 2)
        (c * (-Real.sin (c * u) + Real.sinh (c * u)) / 2) u := by
      have hc1 : HasDerivAt (fun y ↦ c * y) c u := by simpa using (hasDerivAt_id u).const_mul c
      have hcs : HasDerivAt (fun y ↦ Real.cos (c * y)) (-Real.sin (c * u) * c) u :=
        (Real.hasDerivAt_cos (c * u)).comp u hc1
      have hch : HasDerivAt (fun y ↦ Real.cosh (c * y)) (Real.sinh (c * u) * c) u :=
        (Real.hasDerivAt_cosh (c * u)).comp u hc1
      convert (hcs.add hch).div_const 2 using 1
      ring
    rw [diagKinkDeriv2, ite_eq_left_iff.mpr fun h ↦ absurd hu' h]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu'] with x hx
    exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
  · rw [diagKinkDeriv2, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu'.le)]
    refine (hasDerivAt_const u 0).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu'] with x hx
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (mem_Ioi.mp hx).le)

private def greensGmSmooth (T m t s : ℝ) : ℝ :=
  if 0 < m then greensGmTriPos T m t s - antiKink (Real.sqrt m) (t + s)
  else if m < 0 then greensGmTriNeg T m t s + antiKink (Real.sqrt (-m)) (t + s)
  else 0

/-- Smooth part of `∂_t G_m(t, s)` away from the diagonal `t = s`. -/
def greensGmSmoothDerivT (T m t s : ℝ) : ℝ :=
  if 0 < m then
    let β := Real.sqrt m
    (-Real.cos (β * s) * Real.sin (β * (t - T)) / Real.sin (β * T) +
      Real.sinh (β * s) * Real.cosh (β * (t - T)) / Real.sinh (β * T)) / 2 -
      antiKinkDeriv β (t + s)
  else if m < 0 then
    let α := Real.sqrt (-m)
    (Real.sin (α * s) * Real.cos (α * (t - T)) / Real.sin (α * T) -
      Real.cosh (α * s) * Real.sinh (α * (t - T)) / Real.sinh (α * T)) / 2 +
      antiKinkDeriv α (t + s)
  else 0

/-- Expanded formula for `greensGmSmoothDerivT`. -/
lemma greensGmSmoothDerivT_def (T m t s : ℝ) : greensGmSmoothDerivT T m t s =
    if 0 < m then
      let β := Real.sqrt m
      (-Real.cos (β * s) * Real.sin (β * (t - T)) / Real.sin (β * T) +
        Real.sinh (β * s) * Real.cosh (β * (t - T)) / Real.sinh (β * T)) / 2 -
        (if t + s < 0 then (Real.cos (β * (t + s)) - Real.cosh (β * (t + s))) / 2 else 0)
    else if m < 0 then
      let α := Real.sqrt (-m)
      (Real.sin (α * s) * Real.cos (α * (t - T)) / Real.sin (α * T) -
        Real.cosh (α * s) * Real.sinh (α * (t - T)) / Real.sinh (α * T)) / 2 +
        (if t + s < 0 then (Real.cos (α * (t + s)) - Real.cosh (α * (t + s))) / 2 else 0)
    else 0 := by
  simp only [greensGmSmoothDerivT, antiKinkDeriv]

/-- `greensGmSmoothDerivT T m` is jointly continuous on `ℝ × ℝ`. -/
theorem continuous_greensGmSmoothDerivT (T m : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ greensGmSmoothDerivT T m p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ greensGmSmoothDerivT T m p.1 p.2) = fun p ↦
      if 0 < m then
        let β := Real.sqrt m
        (-Real.cos (β * p.2) * Real.sin (β * (p.1 - T)) / Real.sin (β * T) +
          Real.sinh (β * p.2) * Real.cosh (β * (p.1 - T)) / Real.sinh (β * T)) / 2 -
          antiKinkDeriv β (p.1 + p.2)
      else if m < 0 then
        let α := Real.sqrt (-m)
        (Real.sin (α * p.2) * Real.cos (α * (p.1 - T)) / Real.sin (α * T) -
          Real.cosh (α * p.2) * Real.sinh (α * (p.1 - T)) / Real.sinh (α * T)) / 2 +
          antiKinkDeriv α (p.1 + p.2)
      else 0 := funext fun p ↦ by rw [greensGmSmoothDerivT]
  rw [h]
  split_ifs
  · exact Continuous.sub (by fun_prop)
      ((continuous_antiKinkDeriv _).comp (continuous_fst.add continuous_snd))
  · exact Continuous.add (by fun_prop)
      ((continuous_antiKinkDeriv _).comp (continuous_fst.add continuous_snd))
  · exact continuous_const

private def greensGmSmoothSecondDerivT (T m t s : ℝ) : ℝ :=
  if 0 < m then
    -m * greensGmTriPos T m t (-s) - antiKinkDeriv2 (Real.sqrt m) (t + s)
  else if m < 0 then
    -m * greensGmTriNeg T m t (-s) + antiKinkDeriv2 (Real.sqrt (-m)) (t + s)
  else 0

private lemma greensGmTriPos_sub_swap {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    (hm0 : 0 < m) (t s : ℝ) :
    greensGmTriPos T m t s - greensGmTriPos T m s t =
      (Real.sin (Real.sqrt m * (t - s)) + Real.sinh (Real.sqrt m * (t - s))) /
        (2 * Real.sqrt m) := by
  rw [greensGmTriPos_def, greensGmTriPos_def]
  set β := Real.sqrt m
  have hβ : β ≠ 0 := (Real.sqrt_pos.mpr hm0).ne'
  have hsin : Real.sin (β * T) ≠ 0 := sin_sqrt_mul_ne_zero_of_pos hT hm hm0
  have hsinh : Real.sinh (β * T) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr hm0) hT).ne'
  field_simp [hβ, hsin, hsinh]
  rw [show β * (t - T) = β * t - β * T by ring, show β * (s - T) = β * s - β * T by ring,
    show β * (t - s) = β * t - β * s by ring]
  rw [Real.cos_sub, Real.cos_sub, Real.sinh_sub, Real.sinh_sub, Real.sin_sub, Real.sinh_sub]
  ring

private lemma greensGmTriPos_sub_neg_swap {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    (hm0 : 0 < m) (t s : ℝ) :
    greensGmTriPos T m t s - greensGmTriPos T m (-s) (-t) =
      (Real.sin (Real.sqrt m * (t + s)) - Real.sinh (Real.sqrt m * (t + s))) /
        (2 * Real.sqrt m) := by
  rw [greensGmTriPos_def, greensGmTriPos_def]
  set β := Real.sqrt m
  have hβ : β ≠ 0 := (Real.sqrt_pos.mpr hm0).ne'
  have hsin : Real.sin (β * T) ≠ 0 := sin_sqrt_mul_ne_zero_of_pos hT hm hm0
  have hsinh : Real.sinh (β * T) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr hm0) hT).ne'
  rw [show β * -t = -(β * t) by ring, show β * (-s - T) = -(β * s + β * T) by ring]
  rw [Real.cos_neg, Real.cos_neg, Real.sinh_neg, Real.sinh_neg]
  field_simp [hβ, hsin, hsinh]
  rw [show β * (s + T) = β * s + β * T by ring, show β * (t - T) = β * t - β * T by ring,
    show β * (t + s) = β * t + β * s by ring]
  rw [Real.cos_sub, Real.cos_add, Real.sinh_sub, Real.sinh_add, Real.sin_add, Real.sinh_add]
  ring

private lemma greensGmTriNeg_sub_swap {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    (hm0 : m < 0) (t s : ℝ) :
    greensGmTriNeg T m t s - greensGmTriNeg T m s t =
      (Real.sin (Real.sqrt (-m) * (t - s)) + Real.sinh (Real.sqrt (-m) * (t - s))) /
        (2 * Real.sqrt (-m)) := by
  rw [greensGmTriNeg_def, greensGmTriNeg_def]
  set α := Real.sqrt (-m)
  have hα : α ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hm0)).ne'
  have hsin : Real.sin (α * T) ≠ 0 := sin_sqrt_neg_mul_ne_zero_of_neg hT hm hm0
  have hsinh : Real.sinh (α * T) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr hm0)) hT).ne'
  field_simp [hα, hsin, hsinh]
  rw [show α * (t - T) = α * t - α * T by ring, show α * (s - T) = α * s - α * T by ring,
    show α * (t - s) = α * t - α * s by ring]
  rw [Real.sin_sub, Real.sin_sub, Real.cosh_sub, Real.cosh_sub, Real.sin_sub, Real.sinh_sub]
  ring

private lemma greensGmTriNeg_sub_neg_swap {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    (hm0 : m < 0) (t s : ℝ) :
    greensGmTriNeg T m t s - greensGmTriNeg T m (-s) (-t) =
      (-Real.sin (Real.sqrt (-m) * (t + s)) + Real.sinh (Real.sqrt (-m) * (t + s))) /
        (2 * Real.sqrt (-m)) := by
  rw [greensGmTriNeg_def, greensGmTriNeg_def]
  set α := Real.sqrt (-m)
  have hα : α ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hm0)).ne'
  have hsin : Real.sin (α * T) ≠ 0 := sin_sqrt_neg_mul_ne_zero_of_neg hT hm hm0
  have hsinh : Real.sinh (α * T) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr hm0)) hT).ne'
  rw [show α * -t = -(α * t) by ring, show α * (-s - T) = -(α * s + α * T) by ring]
  rw [Real.sin_neg, Real.sin_neg, Real.cosh_neg, Real.cosh_neg]
  field_simp [hα, hsin, hsinh]
  rw [show α * (s + T) = α * s + α * T by ring, show α * (t - T) = α * t - α * T by ring,
    show α * (t + s) = α * t + α * s by ring]
  rw [Real.sin_sub, Real.sin_add, Real.cosh_sub, Real.cosh_add, Real.sin_add, Real.sinh_add]
  ring

private lemma greensGm_eq_smooth_sub_diagKink {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) (t s : ℝ) :
    greensGm T m t s = greensGmSmooth T m t s - diagKink (Real.sqrt |m|) (t - s) := by
  have hm_ne : m ≠ 0 := hm.ne_zero
  rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
  · have hns : ¬ 0 < m := not_lt.mpr hm_neg.le
    rw [greensGm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hns,
      ite_eq_left_iff.mpr fun h ↦ absurd hm_neg h,
      greensGmSmooth, ite_eq_right_iff.mpr fun h ↦ absurd h hns,
      ite_eq_left_iff.mpr fun h ↦ absurd hm_neg h, abs_of_neg hm_neg]
    rw [foldTriangle_def]
    split_ifs with h1 h2 h3
    · dsimp only
      have ha : ¬ t + s < 0 := not_lt.mpr (by linarith [h1.1])
      have hb : ¬ t - s < 0 := not_lt.mpr (by linarith [h1.2])
      rw [antiKink, diagKink, ite_eq_right_iff.mpr fun h ↦ absurd h ha,
        ite_eq_right_iff.mpr fun h ↦ absurd h hb]
      ring
    · dsimp only
      have ha : ¬ t + s < 0 := not_lt.mpr (by linarith [h2.1])
      rcases eq_or_lt_of_le h2.2 with rfl | hts
      · exact False.elim (h1 ⟨by linarith [h2.1], le_rfl⟩)
      · have hb : t - s < 0 := sub_neg.mpr hts
        rw [antiKink, diagKink, ite_eq_right_iff.mpr fun h ↦ absurd h ha,
          ite_eq_left_iff.mpr fun h ↦ absurd hb h]
        linarith [greensGmTriNeg_sub_swap hT hm hm_neg t s]
    · dsimp only
      have ha : t + s < 0 := by
        rcases eq_or_lt_of_le h3.2 with hsat | hsat
        · exact False.elim (h2 ⟨by linarith, h3.1⟩)
        · linarith
      rcases eq_or_lt_of_le h3.1 with rfl | hts
      · have hb : ¬ t - t < 0 := not_lt.mpr (by simp)
        rw [antiKink, diagKink, ite_eq_left_iff.mpr fun h ↦ absurd ha h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hb]
        have hneg := greensGmTriNeg_sub_neg_swap hT hm hm_neg t t
        have hneg' : -((Real.sin (Real.sqrt (-m) * (t + t)) -
            Real.sinh (Real.sqrt (-m) * (t + t))) / (2 * Real.sqrt (-m))) =
            (-Real.sin (Real.sqrt (-m) * (t + t)) +
            Real.sinh (Real.sqrt (-m) * (t + t))) / (2 * Real.sqrt (-m)) := by ring
        linarith
      · have hb : t - s < 0 := sub_neg.mpr hts
        rw [antiKink, diagKink, ite_eq_left_iff.mpr fun h ↦ absurd ha h,
          ite_eq_left_iff.mpr fun h ↦ absurd hb h]
        have hswap := greensGmTriNeg_sub_swap hT hm hm_neg (-s) (-t)
        rw [show -s - -t = t - s by ring] at hswap
        have hneg := greensGmTriNeg_sub_neg_swap hT hm hm_neg t s
        have hneg' : -((Real.sin (Real.sqrt (-m) * (t + s)) -
            Real.sinh (Real.sqrt (-m) * (t + s))) / (2 * Real.sqrt (-m))) =
            (-Real.sin (Real.sqrt (-m) * (t + s)) +
            Real.sinh (Real.sqrt (-m) * (t + s))) / (2 * Real.sqrt (-m)) := by ring
        linarith
    · dsimp only
      have hst : s < t := by
        rcases le_total t s with hts | hst
        · rcases le_total (-t) s with hnt | hnt
          · exact False.elim (h2 ⟨by linarith, hts⟩)
          · exact False.elim (h3 ⟨hts, hnt⟩)
        · rcases eq_or_lt_of_le hst with rfl | hlt
          · rcases le_total 0 s with hs0 | hs0
            · exact False.elim (h1 ⟨by linarith, le_rfl⟩)
            · exact False.elim (h3 ⟨le_rfl, by linarith⟩)
          · exact hlt
      have ha : t + s < 0 := by
        by_contra hge
        push Not at hge
        exact h1 ⟨by linarith, hst.le⟩
      have hb : ¬ t - s < 0 := not_lt.mpr (sub_nonneg.mpr hst.le)
      rw [antiKink, diagKink, ite_eq_left_iff.mpr fun h ↦ absurd ha h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hb]
      have hneg := greensGmTriNeg_sub_neg_swap hT hm hm_neg t s
      have hneg' : -((Real.sin (Real.sqrt (-m) * (t + s)) -
          Real.sinh (Real.sqrt (-m) * (t + s))) / (2 * Real.sqrt (-m))) =
          (-Real.sin (Real.sqrt (-m) * (t + s)) +
          Real.sinh (Real.sqrt (-m) * (t + s))) / (2 * Real.sqrt (-m)) := by ring
      linarith
  · rw [greensGm_def, ite_eq_left_iff.mpr fun h ↦ absurd hm_pos h,
      greensGmSmooth, ite_eq_left_iff.mpr fun h ↦ absurd hm_pos h, abs_of_pos hm_pos]
    rw [foldTriangle_def]
    split_ifs with h1 h2 h3
    · dsimp only
      have ha : ¬ t + s < 0 := not_lt.mpr (by linarith [h1.1])
      have hb : ¬ t - s < 0 := not_lt.mpr (by linarith [h1.2])
      rw [antiKink, diagKink, ite_eq_right_iff.mpr fun h ↦ absurd h ha,
        ite_eq_right_iff.mpr fun h ↦ absurd h hb]
      ring
    · dsimp only
      have ha : ¬ t + s < 0 := not_lt.mpr (by linarith [h2.1])
      rcases eq_or_lt_of_le h2.2 with rfl | hts
      · exact False.elim (h1 ⟨by linarith [h2.1], le_rfl⟩)
      · have hb : t - s < 0 := sub_neg.mpr hts
        rw [antiKink, diagKink, ite_eq_right_iff.mpr fun h ↦ absurd h ha,
          ite_eq_left_iff.mpr fun h ↦ absurd hb h]
        linarith [greensGmTriPos_sub_swap hT hm hm_pos t s]
    · dsimp only
      have ha : t + s < 0 := by
        rcases eq_or_lt_of_le h3.2 with hsat | hsat
        · exact False.elim (h2 ⟨by linarith, h3.1⟩)
        · linarith
      rcases eq_or_lt_of_le h3.1 with rfl | hts
      · have hb : ¬ t - t < 0 := not_lt.mpr (by simp)
        rw [antiKink, diagKink, ite_eq_left_iff.mpr fun h ↦ absurd ha h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hb]
        linarith [greensGmTriPos_sub_neg_swap hT hm hm_pos t t]
      · have hb : t - s < 0 := sub_neg.mpr hts
        rw [antiKink, diagKink, ite_eq_left_iff.mpr fun h ↦ absurd ha h,
          ite_eq_left_iff.mpr fun h ↦ absurd hb h]
        have hswap := greensGmTriPos_sub_swap hT hm hm_pos (-s) (-t)
        rw [show -s - -t = t - s by ring] at hswap
        have hneg := greensGmTriPos_sub_neg_swap hT hm hm_pos t s
        linarith
    · dsimp only
      have hst : s < t := by
        rcases le_total t s with hts | hst
        · rcases le_total (-t) s with hnt | hnt
          · exact False.elim (h2 ⟨by linarith, hts⟩)
          · exact False.elim (h3 ⟨hts, hnt⟩)
        · rcases eq_or_lt_of_le hst with rfl | hlt
          · rcases le_total 0 s with hs0 | hs0
            · exact False.elim (h1 ⟨by linarith, le_rfl⟩)
            · exact False.elim (h3 ⟨le_rfl, by linarith⟩)
          · exact hlt
      have ha : t + s < 0 := by
        by_contra hge
        push Not at hge
        exact h1 ⟨by linarith, hst.le⟩
      have hb : ¬ t - s < 0 := not_lt.mpr (sub_nonneg.mpr hst.le)
      rw [antiKink, diagKink, ite_eq_left_iff.mpr fun h ↦ absurd ha h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hb]
      linarith [greensGmTriPos_sub_neg_swap hT hm hm_pos t s]

private lemma continuous_greensGmTriPos (T m : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ greensGmTriPos T m p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ greensGmTriPos T m p.1 p.2) =
      fun p ↦ (Real.cos (Real.sqrt m * p.2) * Real.cos (Real.sqrt m * (p.1 - T)) /
          Real.sin (Real.sqrt m * T) +
        Real.sinh (Real.sqrt m * p.2) * Real.sinh (Real.sqrt m * (p.1 - T)) /
          Real.sinh (Real.sqrt m * T)) / (2 * Real.sqrt m) :=
    funext fun p ↦ greensGmTriPos_def T m p.1 p.2
  rw [h]
  fun_prop

private lemma continuous_greensGmTriNeg (T m : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ greensGmTriNeg T m p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ greensGmTriNeg T m p.1 p.2) =
      fun p ↦ (Real.sin (Real.sqrt (-m) * p.2) * Real.sin (Real.sqrt (-m) * (p.1 - T)) /
          Real.sin (Real.sqrt (-m) * T) -
        Real.cosh (Real.sqrt (-m) * p.2) * Real.cosh (Real.sqrt (-m) * (p.1 - T)) /
          Real.sinh (Real.sqrt (-m) * T)) / (2 * Real.sqrt (-m)) :=
    funext fun p ↦ greensGmTriNeg_def T m p.1 p.2
  rw [h]
  fun_prop

/-- `G_m` is jointly continuous on `ℝ × ℝ`. -/
theorem greensGm_continuous (T m : ℝ) : Continuous (Function.uncurry (greensGm T m)) := by
  have h : Function.uncurry (greensGm T m) = fun p : ℝ × ℝ ↦
      if 0 < m then greensGmTriPos T m (foldTriangle p.1 p.2).1 (foldTriangle p.1 p.2).2
      else if m < 0 then greensGmTriNeg T m (foldTriangle p.1 p.2).1 (foldTriangle p.1 p.2).2
      else 0 := by
    ext ⟨t, s⟩
    exact greensGm_def T m t s
  rw [h]
  split_ifs
  · exact (continuous_greensGmTriPos T m).comp continuous_foldTriangle
  · exact (continuous_greensGmTriNeg T m).comp continuous_foldTriangle
  · exact continuous_const

/-- `G_m` is continuous on `symInterval T ×ˢ symInterval T`. -/
theorem greensGm_continuousOn (T m : ℝ) :
    ContinuousOn (Function.uncurry (greensGm T m)) (symInterval T ×ˢ symInterval T) :=
  (greensGm_continuous T m).continuousOn

private lemma greensGmSmooth_hasDerivAt_t {T m : ℝ} (hm : m ≠ 0) (t s : ℝ) :
    HasDerivAt (fun x ↦ greensGmSmooth T m x s) (greensGmSmoothDerivT T m t s) t := by
  rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
  · have hns : ¬ 0 < m := not_lt.mpr hm_neg.le
    set α := Real.sqrt (-m)
    have hα : α ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hm_neg)).ne'
    have hlin : HasDerivAt (fun x ↦ α * (x - T)) α t := by
      simpa using ((hasDerivAt_id t).sub_const T).const_mul α
    have hs1 : HasDerivAt (fun x ↦ Real.sin (α * s) * Real.sin (α * (x - T)) / Real.sin (α * T))
        (Real.sin (α * s) * (Real.cos (α * (t - T)) * α) / Real.sin (α * T)) t :=
      (((Real.hasDerivAt_sin (α * (t - T))).comp t hlin).const_mul _).div_const _
    have hs2 : HasDerivAt
        (fun x ↦ Real.cosh (α * s) * Real.cosh (α * (x - T)) / Real.sinh (α * T))
        (Real.cosh (α * s) * (Real.sinh (α * (t - T)) * α) / Real.sinh (α * T)) t :=
      (((Real.hasDerivAt_cosh (α * (t - T))).comp t hlin).const_mul _).div_const _
    have htri : HasDerivAt (fun x ↦ greensGmTriNeg T m x s)
        ((Real.sin (α * s) * Real.cos (α * (t - T)) / Real.sin (α * T) -
          Real.cosh (α * s) * Real.sinh (α * (t - T)) / Real.sinh (α * T)) / 2) t := by
      have hfun : (fun x ↦ greensGmTriNeg T m x s) = fun x ↦
          (Real.sin (α * s) * Real.sin (α * (x - T)) / Real.sin (α * T) -
            Real.cosh (α * s) * Real.cosh (α * (x - T)) / Real.sinh (α * T)) / (2 * α) :=
        funext fun x ↦ greensGmTriNeg_def T m x s
      rw [hfun]
      convert (hs1.sub hs2).div_const (2 * α) using 1
      field_simp [hα]
    have hak : HasDerivAt (fun x ↦ antiKink α (x + s)) (antiKinkDeriv α (t + s)) t := by
      convert (antiKink_hasDerivAt hα (t + s)).comp t ((hasDerivAt_id t).add_const s) using 1
      · rfl
      · ring
    have hsm : (fun x ↦ greensGmSmooth T m x s) =
        fun x ↦ greensGmTriNeg T m x s + antiKink α (x + s) := by
      ext x
      rw [greensGmSmooth, ite_eq_right_iff.mpr fun h ↦ absurd h hns,
        ite_eq_left_iff.mpr fun h ↦ absurd hm_neg h]
    rw [hsm, greensGmSmoothDerivT, ite_eq_right_iff.mpr fun h ↦ absurd h hns,
      ite_eq_left_iff.mpr fun h ↦ absurd hm_neg h]
    exact htri.add hak
  · set β := Real.sqrt m
    have hβ : β ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hlin : HasDerivAt (fun x ↦ β * (x - T)) β t := by
      simpa using ((hasDerivAt_id t).sub_const T).const_mul β
    have hc1 : HasDerivAt (fun x ↦ Real.cos (β * s) * Real.cos (β * (x - T)) / Real.sin (β * T))
        (Real.cos (β * s) * (-Real.sin (β * (t - T)) * β) / Real.sin (β * T)) t :=
      (((Real.hasDerivAt_cos (β * (t - T))).comp t hlin).const_mul _).div_const _
    have hc2 : HasDerivAt
        (fun x ↦ Real.sinh (β * s) * Real.sinh (β * (x - T)) / Real.sinh (β * T))
        (Real.sinh (β * s) * (Real.cosh (β * (t - T)) * β) / Real.sinh (β * T)) t :=
      (((Real.hasDerivAt_sinh (β * (t - T))).comp t hlin).const_mul _).div_const _
    have htri : HasDerivAt (fun x ↦ greensGmTriPos T m x s)
        ((-Real.cos (β * s) * Real.sin (β * (t - T)) / Real.sin (β * T) +
          Real.sinh (β * s) * Real.cosh (β * (t - T)) / Real.sinh (β * T)) / 2) t := by
      have hfun : (fun x ↦ greensGmTriPos T m x s) = fun x ↦
          (Real.cos (β * s) * Real.cos (β * (x - T)) / Real.sin (β * T) +
            Real.sinh (β * s) * Real.sinh (β * (x - T)) / Real.sinh (β * T)) / (2 * β) :=
        funext fun x ↦ greensGmTriPos_def T m x s
      rw [hfun]
      convert (hc1.add hc2).div_const (2 * β) using 1
      field_simp [hβ]
    have hak : HasDerivAt (fun x ↦ antiKink β (x + s)) (antiKinkDeriv β (t + s)) t := by
      convert (antiKink_hasDerivAt hβ (t + s)).comp t ((hasDerivAt_id t).add_const s) using 1
      · rfl
      · ring
    have hsm : (fun x ↦ greensGmSmooth T m x s) =
        fun x ↦ greensGmTriPos T m x s - antiKink β (x + s) := by
      ext x; rw [greensGmSmooth, ite_eq_left_iff.mpr fun h ↦ absurd hm_pos h]
    rw [hsm, greensGmSmoothDerivT, ite_eq_left_iff.mpr fun h ↦ absurd hm_pos h]
    exact htri.sub hak

private lemma greensGmSmoothDerivT_hasDerivAt_t {T m : ℝ} (hm : m ≠ 0) (t s : ℝ) :
    HasDerivAt (fun x ↦ greensGmSmoothDerivT T m x s)
      (greensGmSmoothSecondDerivT T m t s) t := by
  rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
  · have hns : ¬ 0 < m := not_lt.mpr hm_neg.le
    set α := Real.sqrt (-m)
    have hα : α ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hm_neg)).ne'
    have hαsq : α ^ 2 = -m := Real.sq_sqrt (neg_pos.mpr hm_neg).le
    have hlin : HasDerivAt (fun x ↦ α * (x - T)) α t := by
      simpa using ((hasDerivAt_id t).sub_const T).const_mul α
    have hs1 : HasDerivAt (fun x ↦ Real.sin (α * s) * Real.cos (α * (x - T)) / Real.sin (α * T))
        (Real.sin (α * s) * (-Real.sin (α * (t - T)) * α) / Real.sin (α * T)) t :=
      (((Real.hasDerivAt_cos (α * (t - T))).comp t hlin).const_mul _).div_const _
    have hs2 : HasDerivAt
        (fun x ↦ Real.cosh (α * s) * Real.sinh (α * (x - T)) / Real.sinh (α * T))
        (Real.cosh (α * s) * (Real.cosh (α * (t - T)) * α) / Real.sinh (α * T)) t :=
      (((Real.hasDerivAt_sinh (α * (t - T))).comp t hlin).const_mul _).div_const _
    have htri : HasDerivAt
        (fun x ↦ (Real.sin (α * s) * Real.cos (α * (x - T)) / Real.sin (α * T) -
          Real.cosh (α * s) * Real.sinh (α * (x - T)) / Real.sinh (α * T)) / 2)
        (-m * greensGmTriNeg T m t (-s)) t := by
      convert (hs1.sub hs2).div_const 2 using 1
      rw [greensGmTriNeg_def, show Real.sqrt (-m) = α from rfl,
        show α * -s = -(α * s) by ring, Real.sin_neg, Real.cosh_neg,
        show -m = α ^ 2 from hαsq.symm]
      field_simp [hα]
    have hak : HasDerivAt (fun x ↦ antiKinkDeriv α (x + s)) (antiKinkDeriv2 α (t + s)) t := by
      convert (antiKinkDeriv_hasDerivAt α (t + s)).comp t ((hasDerivAt_id t).add_const s) using 1
      · rfl
      · ring
    have hfun : (fun x ↦ greensGmSmoothDerivT T m x s) = fun x ↦
        (Real.sin (α * s) * Real.cos (α * (x - T)) / Real.sin (α * T) -
          Real.cosh (α * s) * Real.sinh (α * (x - T)) / Real.sinh (α * T)) / 2 +
          antiKinkDeriv α (x + s) := by
      ext x
      rw [greensGmSmoothDerivT, ite_eq_right_iff.mpr fun h ↦ absurd h hns,
        ite_eq_left_iff.mpr fun h ↦ absurd hm_neg h]
    rw [hfun, greensGmSmoothSecondDerivT, ite_eq_right_iff.mpr fun h ↦ absurd h hns,
      ite_eq_left_iff.mpr fun h ↦ absurd hm_neg h]
    exact htri.add hak
  · set β := Real.sqrt m
    have hβ : β ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hβsq : β ^ 2 = m := Real.sq_sqrt hm_pos.le
    have hlin : HasDerivAt (fun x ↦ β * (x - T)) β t := by
      simpa using ((hasDerivAt_id t).sub_const T).const_mul β
    have hc1 : HasDerivAt (fun x ↦ -Real.cos (β * s) * Real.sin (β * (x - T)) / Real.sin (β * T))
        (-Real.cos (β * s) * (Real.cos (β * (t - T)) * β) / Real.sin (β * T)) t :=
      (((Real.hasDerivAt_sin (β * (t - T))).comp t hlin).const_mul _).div_const _
    have hc2 : HasDerivAt
        (fun x ↦ Real.sinh (β * s) * Real.cosh (β * (x - T)) / Real.sinh (β * T))
        (Real.sinh (β * s) * (Real.sinh (β * (t - T)) * β) / Real.sinh (β * T)) t :=
      (((Real.hasDerivAt_cosh (β * (t - T))).comp t hlin).const_mul _).div_const _
    have htri : HasDerivAt
        (fun x ↦ (-Real.cos (β * s) * Real.sin (β * (x - T)) / Real.sin (β * T) +
          Real.sinh (β * s) * Real.cosh (β * (x - T)) / Real.sinh (β * T)) / 2)
        (-m * greensGmTriPos T m t (-s)) t := by
      convert (hc1.add hc2).div_const 2 using 1
      rw [greensGmTriPos_def, show Real.sqrt m = β from rfl,
        show β * -s = -(β * s) by ring, Real.cos_neg, Real.sinh_neg,
        show m = β ^ 2 from hβsq.symm]
      field_simp [hβ]
      ring
    have hak : HasDerivAt (fun x ↦ antiKinkDeriv β (x + s)) (antiKinkDeriv2 β (t + s)) t := by
      convert (antiKinkDeriv_hasDerivAt β (t + s)).comp t ((hasDerivAt_id t).add_const s) using 1
      · rfl
      · ring
    have hfun : (fun x ↦ greensGmSmoothDerivT T m x s) = fun x ↦
        (-Real.cos (β * s) * Real.sin (β * (x - T)) / Real.sin (β * T) +
          Real.sinh (β * s) * Real.cosh (β * (x - T)) / Real.sinh (β * T)) / 2 -
          antiKinkDeriv β (x + s) := by
      ext x; rw [greensGmSmoothDerivT, ite_eq_left_iff.mpr fun h ↦ absurd hm_pos h]
    rw [hfun, greensGmSmoothSecondDerivT, ite_eq_left_iff.mpr fun h ↦ absurd hm_pos h]
    exact htri.sub hak

private lemma greensGm_hasDerivAt_t_formula {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) {t s : ℝ} (hts : t ≠ s) :
    HasDerivAt (fun x ↦ greensGm T m x s)
      (greensGmSmoothDerivT T m t s - diagKinkDeriv (Real.sqrt |m|) (t - s)) t := by
  have hm_ne : m ≠ 0 := hm.ne_zero
  have hc_ne : Real.sqrt |m| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hm_ne)).ne'
  have hfun : (fun x ↦ greensGm T m x s) =
      fun x ↦ greensGmSmooth T m x s - diagKink (Real.sqrt |m|) (x - s) :=
    funext fun x ↦ greensGm_eq_smooth_sub_diagKink hT hm x s
  rw [hfun]
  have h1 := greensGmSmooth_hasDerivAt_t hm_ne t s (T := T)
  have h2 := (diagKink_hasDerivAt hc_ne (sub_ne_zero.mpr hts)).comp t
    ((hasDerivAt_id t).sub_const s)
  convert h1.sub h2 using 1
  · rfl
  · ring

private lemma greensGm_deriv_t_eq_formula {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) {t s : ℝ} (hts : t ≠ s) :
    deriv (fun x ↦ greensGm T m x s) t =
      greensGmSmoothDerivT T m t s - diagKinkDeriv (Real.sqrt |m|) (t - s) :=
  (greensGm_hasDerivAt_t_formula hT hm hts).deriv

/-- For `T > 0` and non-resonant `m`, `t ↦ G_m(t, s)` is differentiable away from `t = s`. -/
theorem greensGm_hasDerivAt_t {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    {t s : ℝ} (hts : t ≠ s) :
    HasDerivAt (fun x ↦ greensGm T m x s) (deriv (fun x ↦ greensGm T m x s) t) t := by
  rw [greensGm_deriv_t_eq_formula hT hm hts]
  exact greensGm_hasDerivAt_t_formula hT hm hts

private lemma greensGm_hasDerivAt_t_deriv_formula {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) {t s : ℝ} (hts : t ≠ s) :
    HasDerivAt (fun τ ↦ deriv (fun x ↦ greensGm T m x s) τ)
      (greensGmSmoothSecondDerivT T m t s - diagKinkDeriv2 (Real.sqrt |m|) (t - s)) t := by
  have hm_ne : m ≠ 0 := hm.ne_zero
  have h1 := greensGmSmoothDerivT_hasDerivAt_t hm_ne t s (T := T)
  have h2 := (diagKinkDeriv_hasDerivAt (c := Real.sqrt |m|) (sub_ne_zero.mpr hts)).comp t
    ((hasDerivAt_id t).sub_const s)
  have hsub : HasDerivAt
      (fun τ ↦ greensGmSmoothDerivT T m τ s - diagKinkDeriv (Real.sqrt |m|) (τ - s))
      (greensGmSmoothSecondDerivT T m t s - diagKinkDeriv2 (Real.sqrt |m|) (t - s)) t := by
    convert h1.sub h2 using 1
    · rfl
    · ring
  refine hsub.congr_of_eventuallyEq ?_
  have hne : {x : ℝ | x ≠ s} ∈ 𝓝 t := isOpen_ne.mem_nhds hts
  filter_upwards [hne] with τ hτ
  exact greensGm_deriv_t_eq_formula hT hm hτ

private lemma greensGmSmoothSecondDerivT_eq_of_gt {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) {t s : ℝ} (hst : s < t) :
    greensGmSmoothSecondDerivT T m t s = -m * greensGm T m (-t) s := by
  have hm_ne : m ≠ 0 := hm.ne_zero
  rcases le_or_gt 0 (t + s) with hsum | hsum
  · have hf : foldTriangle (-t) s = (t, -s) := by
      rw [foldTriangle_def,
        ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2]),
        ite_eq_right_iff.mpr (fun h ↦ by linarith [h.1]),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by linarith, by linarith⟩ h)]
      simp
    rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
    · have hns : ¬ 0 < m := not_lt.mpr hm_neg.le
      rw [greensGmSmoothSecondDerivT, ite_eq_right_iff.mpr fun h ↦ absurd h hns,
        ite_eq_left_iff.mpr fun h ↦ absurd hm_neg h, antiKinkDeriv2,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hsum), add_zero,
        greensGm_def, hf, ite_eq_right_iff.mpr fun h ↦ absurd h hns,
        ite_eq_left_iff.mpr fun h ↦ absurd hm_neg h]
    · rw [greensGmSmoothSecondDerivT, ite_eq_left_iff.mpr fun h ↦ absurd hm_pos h,
        antiKinkDeriv2, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hsum),
        sub_zero, greensGm_def, hf, ite_eq_left_iff.mpr fun h ↦ absurd hm_pos h]
  · have hf : foldTriangle (-t) s = (-s, t) := by
      rw [foldTriangle_def,
        ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2]),
        ite_eq_right_iff.mpr (fun h ↦ by linarith [h.1]),
        ite_eq_right_iff.mpr (fun h ↦ by linarith [h.1])]
      simp
    rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
    · have hns : ¬ 0 < m := not_lt.mpr hm_neg.le
      have hswap := greensGmTriNeg_sub_swap hT hm hm_neg t (-s)
      rw [show t - -s = t + s by ring] at hswap
      rw [greensGmSmoothSecondDerivT, ite_eq_right_iff.mpr fun h ↦ absurd h hns,
        ite_eq_left_iff.mpr fun h ↦ absurd hm_neg h, antiKinkDeriv2,
        ite_eq_left_iff.mpr fun h ↦ absurd hsum h,
        greensGm_def, hf, ite_eq_right_iff.mpr fun h ↦ absurd h hns,
        ite_eq_left_iff.mpr fun h ↦ absurd hm_neg h]
      set α := Real.sqrt (-m)
      have hαsq : α ^ 2 = -m := Real.sq_sqrt (neg_pos.mpr hm_neg).le
      have hα : α ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hm_neg)).ne'
      have htri : greensGmTriNeg T m (-s) t = greensGmTriNeg T m t (-s) -
          (Real.sin (α * (t + s)) + Real.sinh (α * (t + s))) / (2 * α) := by
        rw [show α = Real.sqrt (-m) from rfl]
        linarith
      rw [htri, show -m = α ^ 2 from hαsq.symm]
      field_simp [hα]
      ring
    · have hswap := greensGmTriPos_sub_swap hT hm hm_pos t (-s)
      rw [show t - -s = t + s by ring] at hswap
      rw [greensGmSmoothSecondDerivT, ite_eq_left_iff.mpr fun h ↦ absurd hm_pos h,
        antiKinkDeriv2, ite_eq_left_iff.mpr fun h ↦ absurd hsum h,
        greensGm_def, hf, ite_eq_left_iff.mpr fun h ↦ absurd hm_pos h]
      set β := Real.sqrt m
      have hβsq : β ^ 2 = m := Real.sq_sqrt hm_pos.le
      have hβ : β ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
      have htri : greensGmTriPos T m (-s) t = greensGmTriPos T m t (-s) -
          (Real.sin (β * (t + s)) + Real.sinh (β * (t + s))) / (2 * β) := by
        change greensGmTriPos T m (-s) t = greensGmTriPos T m t (-s) -
          (Real.sin (Real.sqrt m * (t + s)) + Real.sinh (Real.sqrt m * (t + s))) /
            (2 * Real.sqrt m)
        linarith
      rw [htri, show m = β ^ 2 by exact hβsq.symm]
      change -(β ^ 2) * greensGmTriPos T (β ^ 2) t (-s) -
          β * (-Real.sin (β * (t + s)) - Real.sinh (β * (t + s))) / 2 =
        -(β ^ 2) * (greensGmTriPos T (β ^ 2) t (-s) -
          (Real.sin (β * (t + s)) + Real.sinh (β * (t + s))) / (2 * β))
      field_simp [hβ]
      ring

/-- For `T > 0` and non-resonant `m`, `∂_t² G_m(t, s) + m * G_m(-t, s) = 0` away from `t = s`. -/
theorem greensGm_secondDeriv_t_add_mul_neg {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) {t s : ℝ} (hts : t ≠ s) :
    HasDerivAt (fun τ ↦ deriv (fun x ↦ greensGm T m x s) τ) (-m * greensGm T m (-t) s) t := by
  rcases lt_or_gt_of_ne hts with hlt | hgt
  · have hst' : -s < -t := by linarith
    have hd2_gt := greensGm_hasDerivAt_t_deriv_formula hT hm (show -t ≠ -s by linarith)
    rw [diagKinkDeriv2, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (sub_nonneg.mpr hst'.le)),
      sub_zero, greensGmSmoothSecondDerivT_eq_of_gt hT hm hst'] at hd2_gt
    have hchain : HasDerivAt (fun τ ↦ -deriv (fun y ↦ greensGm T m y (-s)) (-τ))
        (-m * greensGm T m (-t) s) t := by
      convert (hd2_gt.comp t (hasDerivAt_neg t)).neg using 1
      · rfl
      · rw [neg_neg, show greensGm T m t (-s) = greensGm T m (-t) s by
            simpa using greensGm_neg_neg T m (-t) s]
        ring
    refine hchain.congr_of_eventuallyEq ?_
    have hne : {x : ℝ | x < s} ∈ 𝓝 t := isOpen_Iio.mem_nhds hlt
    filter_upwards [hne] with τ hτ
    have hdτ := (greensGm_hasDerivAt_t hT hm (show -τ ≠ -s by linarith)).comp τ (hasDerivAt_neg τ)
    have hswap_fn : (fun x ↦ greensGm T m x (-s)) ∘ Neg.neg = fun x ↦ greensGm T m x s :=
      funext fun x ↦ greensGm_neg_neg T m x s
    rw [hswap_fn] at hdτ
    simpa [mul_neg, mul_one] using hdτ.deriv
  · have h := greensGm_hasDerivAt_t_deriv_formula hT hm hts
    rw [diagKinkDeriv2, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (sub_nonneg.mpr hgt.le)),
      sub_zero, greensGmSmoothSecondDerivT_eq_of_gt hT hm hgt] at h
    exact h

/-- Off-diagonal formula for `∂_t G_m(t, s)` when `s < t`. -/
theorem greensGm_deriv_t_eq_smooth_of_gt {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) {t s : ℝ} (hst : s < t) :
    deriv (fun x ↦ greensGm T m x s) t = greensGmSmoothDerivT T m t s := by
  rw [greensGm_deriv_t_eq_formula hT hm hst.ne', diagKinkDeriv,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (sub_nonneg.mpr hst.le)), sub_zero]

/-- Off-diagonal formula for `∂_t G_m(t, s)` when `t < s`. -/
theorem greensGm_deriv_t_eq_smooth_sub_of_lt {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) {t s : ℝ} (hts : t < s) :
    deriv (fun x ↦ greensGm T m x s) t =
      greensGmSmoothDerivT T m t s -
        (Real.cos (Real.sqrt |m| * (t - s)) + Real.cosh (Real.sqrt |m| * (t - s))) / 2 := by
  rw [greensGm_deriv_t_eq_formula hT hm hts.ne, diagKinkDeriv,
    ite_eq_left_iff.mpr fun h ↦ absurd (sub_neg.mpr hts) h]

/-- For `T > 0` and non-resonant `m`, `t ↦ ∂_t G_m(t, s)` is differentiable away from `t = s`. -/
theorem greensGm_hasDerivAt_t_deriv {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    {t s : ℝ} (hts : t ≠ s) :
    HasDerivAt (fun τ ↦ deriv (fun x ↦ greensGm T m x s) τ)
      (deriv (fun τ ↦ deriv (fun x ↦ greensGm T m x s) τ) t) t := by
  have h := greensGm_secondDeriv_t_add_mul_neg hT hm hts
  rwa [h.deriv]

private lemma continuousAt_diagKinkDeriv {c u : ℝ} (hu : u ≠ 0) :
    ContinuousAt (diagKinkDeriv c) u := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · refine (by fun_prop : Continuous fun y : ℝ ↦
        (Real.cos (c * y) + Real.cosh (c * y)) / 2).continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds hlt] with y hy
    dsimp only [diagKinkDeriv]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hy h).symm
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds hgt] with y hy
    dsimp only [diagKinkDeriv]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (mem_Ioi.mp hy).le)).symm

/-- Joint continuity of `(t, s) ↦ ∂_t G_m(t, s)` away from the diagonal `t = s`. -/
theorem greensGm_deriv_t_continuousAt {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    {t s : ℝ} (hts : t ≠ s) :
    ContinuousAt (fun p : ℝ × ℝ ↦ deriv (fun x ↦ greensGm T m x p.2) p.1) (t, s) := by
  have h1 := (continuous_greensGmSmoothDerivT T m).continuousAt (x := (t, s))
  have h2 : ContinuousAt (diagKinkDeriv (Real.sqrt |m|) ∘ fun p : ℝ × ℝ ↦ p.1 - p.2) (t, s) :=
    ContinuousAt.comp (continuousAt_diagKinkDeriv (sub_ne_zero.mpr hts))
      (continuousAt_fst.sub continuousAt_snd)
  refine (h1.sub h2).congr ?_
  filter_upwards [(isOpen_ne.preimage (continuous_fst.sub continuous_snd)).mem_nhds
    (sub_ne_zero.mpr hts)] with p hp
  exact (greensGm_deriv_t_eq_formula hT hm (sub_ne_zero.mp hp)).symm

/-- For `T > 0` and non-resonant `m`, `∂_t G_m` is continuous off the diagonal on
`[-T, T] × [-T, T]`. -/
theorem greensGm_deriv_t_continuousOn_off_diag {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun x ↦ greensGm T m x p.2) p.1)
      {p ∈ symInterval T ×ˢ symInterval T | p.1 ≠ p.2} :=
  fun _p hp ↦ (greensGm_deriv_t_continuousAt hT hm hp.2).continuousWithinAt

/-- For `T > 0` and non-resonant `m`, `∂_t² G_m` is continuous off the diagonal on
`[-T, T] × [-T, T]`. -/
theorem greensGm_secondDeriv_t_continuousOn_off_diag {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ deriv (fun x ↦ greensGm T m x p.2) τ) p.1)
      {p ∈ symInterval T ×ˢ symInterval T | p.1 ≠ p.2} := by
  have hc : Continuous (fun p : ℝ × ℝ ↦ -m * greensGm T m (-p.1) p.2) :=
    continuous_const.mul
      ((greensGm_continuous T m).comp (continuous_fst.neg.prodMk continuous_snd))
  exact hc.continuousOn.congr fun p hp ↦ (greensGm_secondDeriv_t_add_mul_neg hT hm hp.2).deriv

/-! ### Section 2: Lateral derivative limits, unit jump, and `t`-periodicity -/

private lemma tendsto_smoothDerivT_fst (T m t : ℝ) (s : Set ℝ) :
    Tendsto (fun τ ↦ greensGmSmoothDerivT T m τ t) (𝓝[s] t)
      (𝓝 (greensGmSmoothDerivT T m t t)) :=
  ((continuous_greensGmSmoothDerivT T m).comp
    (continuous_id.prodMk continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_smoothDerivT_snd (T m t : ℝ) (s : Set ℝ) :
    Tendsto (fun σ ↦ greensGmSmoothDerivT T m t σ) (𝓝[s] t)
      (𝓝 (greensGmSmoothDerivT T m t t)) :=
  ((continuous_greensGmSmoothDerivT T m).comp
    (continuous_const.prodMk continuous_id)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_cos_cosh_avg {f : ℝ → ℝ} (hf : Continuous f) {c t : ℝ} (hft : f t = 0)
    (s : Set ℝ) :
    Tendsto (fun u : ℝ ↦ (Real.cos (c * f u) + Real.cosh (c * f u)) / 2) (𝓝[s] t) (𝓝 1) := by
  have hc : Continuous (fun u : ℝ ↦ (Real.cos (c * f u) + Real.cosh (c * f u)) / 2) := by
    fun_prop
  simpa [hft] using (hc.continuousAt (x := t)).tendsto.mono_left (nhdsWithin_le_nhds (s := s))

/-- Lateral left limit of `τ ↦ ∂_t G_m(τ, t)` at `t`. -/
theorem greensGm_deriv_t_tendsto_left {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    (t : ℝ) :
    Tendsto (fun τ ↦ deriv (fun x ↦ greensGm T m x t) τ) (𝓝[<] t)
      (𝓝 (greensGmSmoothDerivT T m t t - 1)) := by
  have h2 := tendsto_cos_cosh_avg (continuous_id.sub continuous_const) (sub_self t) (Iio t)
    (c := Real.sqrt |m|)
  refine ((tendsto_smoothDerivT_fst T m t (Iio t)).sub h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (greensGm_deriv_t_eq_smooth_sub_of_lt hT hm hτ).symm

/-- Lateral right limit of `τ ↦ ∂_t G_m(τ, t)` at `t`. -/
theorem greensGm_deriv_t_tendsto_right {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    (t : ℝ) :
    Tendsto (fun τ ↦ deriv (fun x ↦ greensGm T m x t) τ) (𝓝[>] t)
      (𝓝 (greensGmSmoothDerivT T m t t)) := by
  refine (tendsto_smoothDerivT_fst T m t (Ioi t)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (greensGm_deriv_t_eq_smooth_of_gt hT hm hτ).symm

/-- Lateral left limit `∂_t G_m(t, t⁻)` equals `greensGmSmoothDerivT T m t t`. -/
theorem greensGm_deriv_t_snd_tendsto_left {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    (t : ℝ) :
    Tendsto (fun σ ↦ deriv (fun x ↦ greensGm T m x σ) t) (𝓝[<] t)
      (𝓝 (greensGmSmoothDerivT T m t t)) := by
  refine (tendsto_smoothDerivT_snd T m t (Iio t)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (greensGm_deriv_t_eq_smooth_of_gt hT hm hσ).symm

/-- Lateral right limit `∂_t G_m(t, t⁺)` equals `greensGmSmoothDerivT T m t t - 1`. -/
theorem greensGm_deriv_t_snd_tendsto_right {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    (t : ℝ) :
    Tendsto (fun σ ↦ deriv (fun x ↦ greensGm T m x σ) t) (𝓝[>] t)
      (𝓝 (greensGmSmoothDerivT T m t t - 1)) := by
  have h2 := tendsto_cos_cosh_avg (continuous_const.sub continuous_id) (sub_self t) (Ioi t)
    (c := Real.sqrt |m|)
  refine ((tendsto_smoothDerivT_snd T m t (Ioi t)).sub h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (greensGm_deriv_t_eq_smooth_sub_of_lt hT hm hσ).symm

/-- Lateral limits `∂_t G_m(t, t⁻)` and `∂_t G_m(t, t⁺)` exist and satisfy
`∂_t G_m(t, t⁻) - ∂_t G_m(t, t⁺) = 1` for all `t`. -/
theorem greensGm_deriv_t_jump {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m) (t : ℝ) :
    ∃ lMinus lPlus : ℝ,
      Tendsto (fun σ ↦ deriv (fun x ↦ greensGm T m x σ) t) (𝓝[<] t) (𝓝 lMinus) ∧
      Tendsto (fun σ ↦ deriv (fun x ↦ greensGm T m x σ) t) (𝓝[>] t) (𝓝 lPlus) ∧
      lMinus - lPlus = 1 :=
  ⟨greensGmSmoothDerivT T m t t, greensGmSmoothDerivT T m t t - 1,
    greensGm_deriv_t_snd_tendsto_left hT hm t,
    greensGm_deriv_t_snd_tendsto_right hT hm t, by ring⟩

/-- Interior lateral limits of `σ ↦ ∂_t G_m(t, σ)` within `[-T, T]` exist and differ by `1`. -/
theorem greensGm_deriv_t_jump_Ioo {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    {t : ℝ} (_ht : t ∈ Ioo (-T) T) :
    ∃ lMinus lPlus : ℝ,
      Tendsto (fun σ ↦ deriv (fun x ↦ greensGm T m x σ) t)
        (𝓝[Iio t ∩ symInterval T] t) (𝓝 lMinus) ∧
      Tendsto (fun σ ↦ deriv (fun x ↦ greensGm T m x σ) t)
        (𝓝[Ioi t ∩ symInterval T] t) (𝓝 lPlus) ∧
      lMinus - lPlus = 1 :=
  ⟨greensGmSmoothDerivT T m t t, greensGmSmoothDerivT T m t t - 1,
    (greensGm_deriv_t_snd_tendsto_left hT hm t).mono_left (nhdsWithin_mono t inter_subset_left),
    (greensGm_deriv_t_snd_tendsto_right hT hm t).mono_left (nhdsWithin_mono t inter_subset_left),
    by ring⟩

/-- Unit jump `∂_t G_m(t⁺, t) - ∂_t G_m(t⁻, t) = 1` in the `t` variable. -/
theorem greensGm_deriv_t_fst_jump {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m) (t : ℝ) :
    ∃ lMinus lPlus : ℝ,
      Tendsto (fun τ ↦ deriv (fun x ↦ greensGm T m x t) τ) (𝓝[<] t) (𝓝 lMinus) ∧
      Tendsto (fun τ ↦ deriv (fun x ↦ greensGm T m x t) τ) (𝓝[>] t) (𝓝 lPlus) ∧
      lPlus - lMinus = 1 :=
  ⟨greensGmSmoothDerivT T m t t - 1, greensGmSmoothDerivT T m t t,
    greensGm_deriv_t_tendsto_left hT hm t,
    greensGm_deriv_t_tendsto_right hT hm t, by ring⟩

/-- Diagonal smooth derivative value at `(T, T)` equals `1 / 2`. -/
theorem greensGmSmoothDerivT_T_T {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m) :
    greensGmSmoothDerivT T m T T = 1 / 2 := by
  simp only [greensGmSmoothDerivT, antiKinkDeriv, show ¬ T + T < 0 by linarith, ↓reduceIte,
    sub_self, mul_zero, Real.sin_zero, Real.cos_zero, Real.sinh_zero, Real.cosh_zero]
  split_ifs with hm_pos hm_neg
  · have hsinh : Real.sinh (Real.sqrt m * T) ≠ 0 :=
      Real.sinh_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr hm_pos) hT).ne'
    field_simp [hsinh]; ring
  · have hsin : Real.sin (Real.sqrt (-m) * T) ≠ 0 :=
      sin_sqrt_neg_mul_ne_zero_of_neg hT hm hm_neg
    field_simp [hsin]; ring
  · exact False.elim (hm.ne_zero (by linarith))

/-- Diagonal smooth derivative value at `(-T, -T)` equals `1 / 2`. -/
theorem greensGmSmoothDerivT_negT_negT {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m) :
    greensGmSmoothDerivT T m (-T) (-T) = 1 / 2 := by
  simp only [greensGmSmoothDerivT, antiKinkDeriv, show -T + -T < 0 by linarith, ↓reduceIte]
  split_ifs with hm_pos hm_neg
  · have hsin : Real.sin (Real.sqrt m * T) ≠ 0 := sin_sqrt_mul_ne_zero_of_pos hT hm hm_pos
    have hsinh : Real.sinh (Real.sqrt m * T) ≠ 0 :=
      Real.sinh_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr hm_pos) hT).ne'
    rw [show Real.sqrt m * -T = -(Real.sqrt m * T) by ring,
      show Real.sqrt m * (-T - T) = -(2 * (Real.sqrt m * T)) by ring,
      show Real.sqrt m * (-T + -T) = -(2 * (Real.sqrt m * T)) by ring]
    simp only [Real.cos_neg, Real.sinh_neg, Real.sin_neg, Real.cosh_neg,
      Real.sin_two_mul, Real.cos_two_mul]
    field_simp [hsin, hsinh]; ring
  · have hsin : Real.sin (Real.sqrt (-m) * T) ≠ 0 :=
      sin_sqrt_neg_mul_ne_zero_of_neg hT hm hm_neg
    have hsinh : Real.sinh (Real.sqrt (-m) * T) ≠ 0 :=
      Real.sinh_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr hm_neg)) hT).ne'
    have hcosh : Real.cosh (2 * (Real.sqrt (-m) * T)) =
        2 * Real.cosh (Real.sqrt (-m) * T) ^ 2 - 1 := by
      rw [Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt (-m) * T)]
    rw [show Real.sqrt (-m) * -T = -(Real.sqrt (-m) * T) by ring,
      show Real.sqrt (-m) * (-T - T) = -(2 * (Real.sqrt (-m) * T)) by ring,
      show Real.sqrt (-m) * (-T + -T) = -(2 * (Real.sqrt (-m) * T)) by ring]
    simp only [Real.sin_neg, Real.cos_neg, Real.cosh_neg, Real.sinh_neg,
      Real.sinh_two_mul, hcosh]
    field_simp [hsin, hsinh]; ring
  · exact False.elim (hm.ne_zero (by linarith))

/-- Left boundary limit `∂_t G_m(T, T⁻) = 1 / 2`. -/
theorem greensGm_deriv_t_snd_tendsto_T_left {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) :
    Tendsto (fun σ ↦ deriv (fun x ↦ greensGm T m x σ) T) (𝓝[<] T) (𝓝 (1 / 2)) := by
  simpa [greensGmSmoothDerivT_T_T hT hm] using greensGm_deriv_t_snd_tendsto_left hT hm T

/-- Right boundary limit `∂_t G_m(-T, (-T)⁺) = -1 / 2`. -/
theorem greensGm_deriv_t_snd_tendsto_negT_right {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) :
    Tendsto (fun σ ↦ deriv (fun x ↦ greensGm T m x σ) (-T)) (𝓝[>] (-T)) (𝓝 (-1 / 2)) := by
  rw [show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, ← greensGmSmoothDerivT_negT_negT hT hm]
  exact greensGm_deriv_t_snd_tendsto_right hT hm (-T)

/-- Left boundary limit `∂_t G_m(T⁻, T) = -1 / 2`. -/
theorem greensGm_deriv_t_tendsto_T_left {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m) :
    Tendsto (fun τ ↦ deriv (fun x ↦ greensGm T m x T) τ) (𝓝[<] T) (𝓝 (-1 / 2)) := by
  rw [show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, ← greensGmSmoothDerivT_T_T hT hm]
  exact greensGm_deriv_t_tendsto_left hT hm T

/-- Right boundary limit `∂_t G_m((-T)⁺, -T) = 1 / 2`. -/
theorem greensGm_deriv_t_tendsto_negT_right {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) :
    Tendsto (fun τ ↦ deriv (fun x ↦ greensGm T m x (-T)) τ) (𝓝[>] (-T)) (𝓝 (1 / 2)) := by
  simpa [greensGmSmoothDerivT_negT_negT hT hm] using greensGm_deriv_t_tendsto_right hT hm (-T)

/-- Endpoint periodic-wrap jump `∂_t G_m(T, T⁻) - ∂_t G_m(-T, (-T)⁺) = 1`. -/
theorem greensGm_deriv_t_snd_endpoint_jump {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) :
    ∃ lT lNegT : ℝ,
      Tendsto (fun σ ↦ deriv (fun x ↦ greensGm T m x σ) T) (𝓝[<] T) (𝓝 lT) ∧
      Tendsto (fun σ ↦ deriv (fun x ↦ greensGm T m x σ) (-T)) (𝓝[>] (-T)) (𝓝 lNegT) ∧
      lT - lNegT = 1 :=
  ⟨1 / 2, -1 / 2, greensGm_deriv_t_snd_tendsto_T_left hT hm,
    greensGm_deriv_t_snd_tendsto_negT_right hT hm, by norm_num⟩

/-- Endpoint periodic-wrap jump `∂_t G_m((-T)⁺, -T) - ∂_t G_m(T⁻, T) = 1`. -/
theorem greensGm_deriv_t_endpoint_jump {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m) :
    ∃ lNegT lT : ℝ,
      Tendsto (fun τ ↦ deriv (fun x ↦ greensGm T m x (-T)) τ) (𝓝[>] (-T)) (𝓝 lNegT) ∧
      Tendsto (fun τ ↦ deriv (fun x ↦ greensGm T m x T) τ) (𝓝[<] T) (𝓝 lT) ∧
      lNegT - lT = 1 :=
  ⟨1 / 2, -1 / 2, greensGm_deriv_t_tendsto_negT_right hT hm,
    greensGm_deriv_t_tendsto_T_left hT hm, by norm_num⟩

/-- Endpoint `t`-periodicity: `G_m(T, s) = G_m(-T, s)` for all `s ∈ [-T, T]`. -/
theorem greensGm_periodic_t {T m : ℝ} (_hT : 0 < T) :
    ∀ s ∈ symInterval T, greensGm T m T s = greensGm T m (-T) s := by
  intro s hs
  rw [mem_symInterval_iff] at hs
  have hfT : foldTriangle T s = (T, s) := by
    rw [foldTriangle_def, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
  have hfNegT : foldTriangle (-T) s = (T, -s) := by
    rw [foldTriangle_eq_abs, abs_of_nonpos (by linarith [hs.2]),
      abs_of_nonpos (by linarith [hs.1])]
    ext <;> dsimp <;> ring
  rw [greensGm_def, greensGm_def, hfT, hfNegT]
  dsimp only; split_ifs <;> simp [greensGmTriPos_def, greensGmTriNeg_def]

private lemma greensGm_deriv_t_at_T {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    {r : ℝ} (hr : r ∈ Ioo (-T) T) :
    deriv (fun x ↦ greensGm T m x r) T =
      if 0 < m then Real.sinh (Real.sqrt m * r) / (2 * Real.sinh (Real.sqrt m * T))
      else if m < 0 then Real.sin (Real.sqrt (-m) * r) / (2 * Real.sin (Real.sqrt (-m) * T))
      else 0 := by
  rw [greensGm_deriv_t_eq_smooth_of_gt hT hm hr.2]
  simp only [greensGmSmoothDerivT, antiKinkDeriv, show ¬ T + r < 0 by linarith [hr.1], ↓reduceIte,
    sub_self, mul_zero, Real.sin_zero, Real.cos_zero, Real.sinh_zero, Real.cosh_zero]
  split_ifs <;> ring

/-- Derivative `t`-periodicity: `∂_t G_m(T, s) = ∂_t G_m(-T, s)` for all `s ∈ (-T, T)`. -/
theorem greensGm_deriv_t_periodic {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m) :
    ∀ s ∈ Ioo (-T) T,
      deriv (fun x ↦ greensGm T m x s) T = deriv (fun x ↦ greensGm T m x s) (-T) := by
  intro s hs
  have hneg : -s ∈ Ioo (-T) T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hhd := (greensGm_hasDerivAt_t hT hm (show -(-T) ≠ -s by linarith [hs.1])).comp (-T)
    (hasDerivAt_neg (-T))
  have hcomp : (fun x ↦ greensGm T m x (-s)) ∘ Neg.neg = fun x ↦ greensGm T m x s :=
    funext fun x ↦ greensGm_neg_neg T m x s
  rw [hcomp] at hhd
  have hderiv_negT : deriv (fun x ↦ greensGm T m x s) (-T) =
      -deriv (fun x ↦ greensGm T m x (-s)) T := by
    simpa [neg_neg, mul_neg, mul_one] using hhd.deriv
  rw [hderiv_negT, greensGm_deriv_t_at_T hT hm hs, greensGm_deriv_t_at_T hT hm hneg]
  split_ifs <;> simp [mul_neg, Real.sinh_neg, Real.sin_neg, neg_div]

/-- For `s ∈ (-T, T)`, the interior lateral limits of `∂_t G_m(·, s)` at `T⁻` and `(-T)⁺`
agree. -/
theorem greensGm_deriv_t_periodic_tendsto {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m) :
    ∀ s ∈ Ioo (-T) T,
      Tendsto (fun τ ↦ deriv (fun x ↦ greensGm T m x s) τ) (𝓝[<] T)
        (𝓝 (deriv (fun x ↦ greensGm T m x s) T)) ∧
      Tendsto (fun τ ↦ deriv (fun x ↦ greensGm T m x s) τ) (𝓝[>] (-T))
        (𝓝 (deriv (fun x ↦ greensGm T m x s) T)) := by
  intro s hs
  have hT_cont := (greensGm_hasDerivAt_t_deriv hT hm hs.2.ne').continuousAt
  have hnegT_cont := (greensGm_hasDerivAt_t_deriv hT hm hs.1.ne).continuousAt
  refine ⟨hT_cont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  rw [greensGm_deriv_t_periodic hT hm s hs]
  exact hnegT_cont.tendsto.mono_left nhdsWithin_le_nhds

end Papers.arxiv_2601_13291
