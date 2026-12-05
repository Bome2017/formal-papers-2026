module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Harks, "A Robust Perceptron Cycling
   Theorem and Applications", arXiv:2609.18342 (v2), https://arxiv.org/abs/2609.18342. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2609_18342.Defs
public import Papers.arxiv_2609_18342.AppendixCalculus

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Topology

/-!
# Space-Time Normalized Limit Paths and Discrete Segment Decrease

This module formalizes Section 3.3 (`\label{subsec:case-nondegenerate}`) of Tobias Harks,
*A Robust Perceptron Cycling Theorem and Applications* (`arXiv:2609.18342v2`): piecewise affine
trajectory interpolation, space-time normalized limit paths, subsequential compactness and the
differential inclusion `\dot z(t) ∈ conv ℱ(z(t))`, the finite-action envelope identity for
`H ∘ z`, and the asymptotic discrete segment decrease estimate outside neighborhoods of `N₀`.

## Main declarations

* `Papers.«arxiv-2609.18342».interpTrajectory`, `Papers.«arxiv-2609.18342».normalizedInterp`:
  piecewise affine interpolation of discrete trajectories and space-time normalized curves.
* `Papers.«arxiv-2609.18342».IsContinuousPathOn`,
  `Papers.«arxiv-2609.18342».IsNormalizedLimitPath`, `Papers.«arxiv-2609.18342».IsLimitPath`:
  continuous paths on intervals, normalized limit paths, and limit paths of approximate
  trajectories.
* `Papers.«arxiv-2609.18342».exists_subseq_normalizedInterp_tendstoUniformlyOn`,
  `Papers.«arxiv-2609.18342».ae_deriv_mem_convexHull_minimizingUpdates_of_tendstoUniformlyOn`,
  `Papers.«arxiv-2609.18342».compactness_approx_trajectories`:
  compactness of space-time normalized trajectories and differential inclusion for limit paths.
* `Papers.«arxiv-2609.18342».ae_deriv_perceptronLyapunov_comp`:
  finite-action envelope identity along Lipschitz differential-inclusion solutions.
* `Papers.«arxiv-2609.18342».nondegSphereMin`, `Papers.«arxiv-2609.18342».segmentDecreaseRate`,
  `Papers.«arxiv-2609.18342».nondegSphereMin_pos`,
  `Papers.«arxiv-2609.18342».segment_decrease_liminf`:
  strictly positive minimum on `S \ W` and asymptotic decrease rate `c * T` along discrete
  trajectory segments avoiding `W`.

## Source correspondence

Formalized from `arXiv:2609.18342v2`, Section 3.3 (`\label{subsec:case-nondegenerate}`):
* `\label{def:interpolation}` & `\label{eq:interpolation}`: `interpTrajectory`,
  `normalizedInterp`, `IsContinuousPathOn`, `IsNormalizedLimitPath`, `IsLimitPath`.
* `\label{lem:limit}` & `\label{eq:limit-inclusion}`:
  `exists_subseq_normalizedInterp_tendstoUniformlyOn`,
  `ae_deriv_mem_convexHull_minimizingUpdates_of_tendstoUniformlyOn`,
  `compactness_approx_trajectories`.
* `\label{lem:envelope}` & `\label{eq:envelope}`: `ae_deriv_perceptronLyapunov_comp`.
* `\label{eq:aprime}` & `\label{lem:block}`: `nondegSphereMin`, `segmentDecreaseRate`,
  `nondegSphereMin_pos`, `segment_decrease_liminf`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2609_18342

/-! ### Piecewise affine interpolation and space-time normalized paths -/

section Interpolation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Piecewise affine interpolation of a discrete sequence `z : ℕ → E`, clamped at `z 0` on
`(-∞, 0]` and traversing the segment from `z k` to `z (k + 1)` on `[k, k + 1]`. -/
noncomputable def interpTrajectory (z : ℕ → E) (t : ℝ) : E :=
  if t ≤ 0 then z 0 else z ⌊t⌋₊ + (t - (⌊t⌋₊ : ℝ)) • (z (⌊t⌋₊ + 1) - z ⌊t⌋₊)

theorem interpTrajectory_def (z : ℕ → E) :
    interpTrajectory z = fun t ↦
      if t ≤ 0 then z 0 else z ⌊t⌋₊ + (t - (⌊t⌋₊ : ℝ)) • (z (⌊t⌋₊ + 1) - z ⌊t⌋₊) := by
  unfold interpTrajectory; rfl

theorem interpTrajectory_apply (z : ℕ → E) (t : ℝ) :
    interpTrajectory z t =
      if t ≤ 0 then z 0 else z ⌊t⌋₊ + (t - (⌊t⌋₊ : ℝ)) • (z (⌊t⌋₊ + 1) - z ⌊t⌋₊) := by
  unfold interpTrajectory; rfl

@[simp, grind =] theorem interpTrajectory_zero (z : ℕ → E) :
    interpTrajectory z 0 = z 0 := by simp [interpTrajectory_apply]

theorem interpTrajectory_of_nonpos (z : ℕ → E) {t : ℝ} (ht : t ≤ 0) :
    interpTrajectory z t = z 0 := by
  rw [interpTrajectory_apply, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]

@[simp, grind =] theorem interpTrajectory_natCast (z : ℕ → E) (k : ℕ) :
    interpTrajectory z (k : ℝ) = z k := by
  rcases k with _ | k
  · simp
  · have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [interpTrajectory_apply, ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hpos h).elim,
      Nat.floor_natCast, sub_self, zero_smul, add_zero]

/-- On each unit interval `[k, k + 1]`, `interpTrajectory z t` equals the convex combination
`(k + 1 - t) • z k + (t - k) • z (k + 1)`. -/
theorem interpTrajectory_eq_on_Icc (z : ℕ → E) {k : ℕ} {t : ℝ}
    (ht : t ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
    interpTrajectory z t = ((k : ℝ) + 1 - t) • z k + (t - (k : ℝ)) • z (k + 1) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, interpTrajectory_natCast]
    push_cast; simp [add_sub_cancel_left]
  · by_cases ht0 : t ≤ 0
    · have hle : (k : ℝ) ≤ (0 : ℕ) := by simpa using ht.1.trans ht0
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.cast_le.mp hle)
      have ht_eq : t = 0 := le_antisymm ht0 (by simpa [hk0] using ht.1)
      subst hk0 ht_eq; simp
    · have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff (lt_of_not_ge ht0).le).mpr ⟨ht.1, hlt⟩
      rw [interpTrajectory_apply, ite_eq_right_iff.mpr fun h ↦ (ht0 h).elim, hfl, smul_sub]
      calc
        z k + ((t - (k : ℝ)) • z (k + 1) - (t - (k : ℝ)) • z k)
            = ((1 : ℝ) - (t - (k : ℝ))) • z k + (t - (k : ℝ)) • z (k + 1) := by
          conv_rhs => rw [sub_smul, one_smul]
          abel
        _ = ((k : ℝ) + 1 - t) • z k + (t - (k : ℝ)) • z (k + 1) := by congr 2; ring

/-- Along a `U`-valued trajectory `(z, u)`, `interpTrajectory z t = z k + (t - k) • u k` for all
`t ∈ [k, k + 1]`. -/
theorem IsPerceptronTrajectory.interpTrajectory_eq_on_Icc {U : Finset E} {z u : ℕ → E}
    (htraj : IsPerceptronTrajectory U z u) {k : ℕ} {t : ℝ}
    (ht : t ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
    interpTrajectory z t = z k + (t - (k : ℝ)) • u k := by
  rw [Papers.arxiv_2609_18342.interpTrajectory_eq_on_Icc z ht, htraj.step k, smul_add,
    ← add_assoc, ← add_smul, show (k : ℝ) + 1 - t + (t - (k : ℝ)) = 1 by ring, one_smul]

private theorem norm_interpTrajectory_sub_le_of_nonneg_le {U : Finset E} {z u : ℕ → E}
    (htraj : IsPerceptronTrajectory U z u) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖interpTrajectory z t - interpTrajectory z s‖ ≤ maxNormFinset U * (t - s) := by
  have ht : 0 ≤ t := hs.trans hst
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.floor_mono hst)
  induction d generalizing s with
  | zero =>
    have hfl_eq : ⌊t⌋₊ = ⌊s⌋₊ := by omega
    rw [htraj.interpTrajectory_eq_on_Icc ⟨hfl_eq ▸ Nat.floor_le ht,
        hfl_eq ▸ (Nat.lt_floor_add_one t).le⟩,
      htraj.interpTrajectory_eq_on_Icc ⟨Nat.floor_le hs, (Nat.lt_floor_add_one s).le⟩,
      add_sub_add_left_eq_sub, ← sub_smul, show t - (⌊s⌋₊ : ℝ) - (s - (⌊s⌋₊ : ℝ)) = t - s by ring,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst), mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_le_maxNormFinset (htraj.mem ⌊s⌋₊)) (sub_nonneg.mpr hst)
  | succ d ih =>
    let m : ℕ := ⌊s⌋₊ + 1
    have hs_mem : s ∈ Icc (⌊s⌋₊ : ℝ) ((⌊s⌋₊ : ℝ) + 1) :=
      ⟨Nat.floor_le hs, (Nat.lt_floor_add_one s).le⟩
    have hm_le_t : (m : ℝ) ≤ t := (Nat.cast_le.mpr (by omega : m ≤ ⌊t⌋₊)).trans (Nat.floor_le ht)
    have hms : 0 ≤ (m : ℝ) - s := by dsimp [m]; push_cast; linarith [hs_mem.2]
    have hstep1 : ‖interpTrajectory z (m : ℝ) - interpTrajectory z s‖ ≤
        maxNormFinset U * ((m : ℝ) - s) := by
      have hm_mem : (m : ℝ) ∈ Icc (⌊s⌋₊ : ℝ) ((⌊s⌋₊ : ℝ) + 1) := by
        dsimp [m]; push_cast; exact ⟨by linarith, le_rfl⟩
      rw [htraj.interpTrajectory_eq_on_Icc hm_mem, htraj.interpTrajectory_eq_on_Icc hs_mem,
        add_sub_add_left_eq_sub, ← sub_smul,
        show (m : ℝ) - (⌊s⌋₊ : ℝ) - (s - (⌊s⌋₊ : ℝ)) = (m : ℝ) - s by ring,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg hms, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_le_maxNormFinset (htraj.mem ⌊s⌋₊)) hms
    have hstep2 := ih (Nat.cast_nonneg m) hm_le_t (by rw [Nat.floor_natCast]; omega)
    have htri := norm_add_le (interpTrajectory z t - interpTrajectory z (m : ℝ))
      (interpTrajectory z (m : ℝ) - interpTrajectory z s)
    rw [sub_add_sub_cancel] at htri; linarith

private theorem norm_interpTrajectory_sub_le {U : Finset E} {z u : ℕ → E}
    (htraj : IsPerceptronTrajectory U z u) (s t : ℝ) :
    ‖interpTrajectory z s - interpTrajectory z t‖ ≤ maxNormFinset U * |s - t| := by
  have hord : ∀ a b : ℝ, a ≤ b →
      ‖interpTrajectory z b - interpTrajectory z a‖ ≤ maxNormFinset U * (b - a) := by
    intro a b hab
    by_cases hb0 : b ≤ 0
    · rw [interpTrajectory_of_nonpos z hb0, interpTrajectory_of_nonpos z (hab.trans hb0),
        sub_self, norm_zero]
      exact mul_nonneg (maxNormFinset_nonneg U) (sub_nonneg.mpr hab)
    · by_cases ha0 : a ≤ 0
      · rw [interpTrajectory_of_nonpos z ha0, ← interpTrajectory_zero z]
        exact (norm_interpTrajectory_sub_le_of_nonneg_le htraj le_rfl (lt_of_not_ge hb0).le).trans
          (mul_le_mul_of_nonneg_left (by linarith) (maxNormFinset_nonneg U))
      · exact norm_interpTrajectory_sub_le_of_nonneg_le htraj (lt_of_not_ge ha0).le hab
  rcases le_total s t with hst | hts
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]; exact hord s t hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]; exact hord t s hts

/-- The piecewise affine interpolation of a `U`-valued trajectory is globally
`maxNormFinset U`-Lipschitz. -/
theorem IsPerceptronTrajectory.lipschitzWith_interpTrajectory {U : Finset E} {z u : ℕ → E}
    (htraj : IsPerceptronTrajectory U z u) :
    LipschitzWith ⟨maxNormFinset U, maxNormFinset_nonneg U⟩ (interpTrajectory z) :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    rw [dist_eq_norm, Real.dist_eq]; exact norm_interpTrajectory_sub_le htraj s t

/-- For every sequence `z : ℕ → E`, `interpTrajectory z` is continuous on `ℝ`. -/
theorem continuous_interpTrajectory (z : ℕ → E) : Continuous (interpTrajectory z) := by
  have hcont_nat : ∀ k : ℕ, ContinuousAt (interpTrajectory z) (k : ℝ) := fun k ↦ by
    refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
    · rcases k with _ | m
      · refine (continuousWithinAt_const (b := z 0)).congr_of_eventuallyEq ?_ (by simp)
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≤ ((0 : ℕ) : ℝ))
        exact interpTrajectory_of_nonpos z (by simpa using ht)
      · have hfun : Continuous fun t : ℝ ↦
            (((m : ℝ) + 1 - t) • z m + (t - (m : ℝ)) • z (m + 1)) := by fun_prop
        refine hfun.continuousWithinAt.congr_of_eventuallyEq ?_
          (by rw [interpTrajectory_natCast]; push_cast; simp [add_sub_cancel_left])
        filter_upwards [Icc_mem_nhdsLE (by push_cast; linarith : (m : ℝ) < ((m + 1 : ℕ) : ℝ))]
          with t ht
        exact interpTrajectory_eq_on_Icc z ⟨ht.1, by push_cast at ht; exact ht.2⟩
    · have hfun : Continuous fun t : ℝ ↦
          (((k : ℝ) + 1 - t) • z k + (t - (k : ℝ)) • z (k + 1)) := by fun_prop
      refine hfun.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [interpTrajectory_natCast])
      filter_upwards [Icc_mem_nhdsGE (by linarith : (k : ℝ) < (k : ℝ) + 1)] with t ht
      exact interpTrajectory_eq_on_Icc z ht
  rw [continuous_iff_continuousAt]; intro t₀
  by_cases ht₀ : t₀ < 0
  · refine (continuousAt_const (y := z 0)).congr ?_
    filter_upwards [Iio_mem_nhds ht₀] with t ht
    exact (interpTrajectory_of_nonpos z (le_of_lt ht)).symm
  · push Not at ht₀
    by_cases hint : (⌊t₀⌋₊ : ℝ) = t₀
    · exact hint ▸ hcont_nat ⌊t₀⌋₊
    · have hfun : Continuous fun t : ℝ ↦
          (((⌊t₀⌋₊ : ℝ) + 1 - t) • z ⌊t₀⌋₊ + (t - (⌊t₀⌋₊ : ℝ)) • z (⌊t₀⌋₊ + 1)) := by fun_prop
      refine hfun.continuousAt.congr ?_
      filter_upwards [Icc_mem_nhds (lt_of_le_of_ne (Nat.floor_le ht₀) hint)
        (Nat.lt_floor_add_one t₀)] with t ht
      exact (interpTrajectory_eq_on_Icc z ht).symm

/-- Space-time normalized piecewise affine path `R⁻¹ • interpTrajectory z (q + R * t)`. -/
noncomputable def normalizedInterp (z : ℕ → E) (R : ℝ) (q : ℕ) (t : ℝ) : E :=
  R⁻¹ • interpTrajectory z ((q : ℝ) + R * t)

theorem normalizedInterp_def (z : ℕ → E) (R : ℝ) (q : ℕ) :
    normalizedInterp z R q = fun t ↦ R⁻¹ • interpTrajectory z ((q : ℝ) + R * t) := by
  unfold normalizedInterp; rfl

theorem normalizedInterp_apply (z : ℕ → E) (R : ℝ) (q : ℕ) (t : ℝ) :
    normalizedInterp z R q t = R⁻¹ • interpTrajectory z ((q : ℝ) + R * t) := by
  unfold normalizedInterp; rfl

@[simp, grind =] theorem normalizedInterp_zero (z : ℕ → E) (R : ℝ) (q : ℕ) :
    normalizedInterp z R q 0 = R⁻¹ • z q := by simp [normalizedInterp_apply]

/-- For `0 < R` and a `U`-valued trajectory `(z, u)`, `normalizedInterp z R q` is globally
`maxNormFinset U`-Lipschitz. -/
theorem IsPerceptronTrajectory.lipschitzWith_normalizedInterp {U : Finset E} {z u : ℕ → E}
    (htraj : IsPerceptronTrajectory U z u) {R : ℝ} (hR : 0 < R) (q : ℕ) :
    LipschitzWith ⟨maxNormFinset U, maxNormFinset_nonneg U⟩ (normalizedInterp z R q) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rw [dist_eq_norm, Real.dist_eq]
  change ‖normalizedInterp z R q s - normalizedInterp z R q t‖ ≤ maxNormFinset U * |s - t|
  rw [normalizedInterp_apply, normalizedInterp_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR)]
  have hlip := norm_interpTrajectory_sub_le htraj ((q : ℝ) + R * s) ((q : ℝ) + R * t)
  rw [show (q : ℝ) + R * s - ((q : ℝ) + R * t) = R * (s - t) by ring, abs_mul, abs_of_pos hR]
    at hlip
  exact (mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hR.le)).trans_eq (by
    rw [← mul_assoc, ← mul_comm (maxNormFinset U), mul_assoc, inv_mul_cancel_left₀ hR.ne'])

omit [NormedSpace ℝ E] in
/-- A continuous path in `E` on a nonempty interval `J ⊆ ℝ`. -/
def IsContinuousPathOn (J : Set ℝ) (γ : ℝ → E) : Prop :=
  J.Nonempty ∧ IsPreconnected J ∧ ContinuousOn γ J

omit [NormedSpace ℝ E] in
theorem isContinuousPathOn_def (J : Set ℝ) (γ : ℝ → E) :
    IsContinuousPathOn J γ = (J.Nonempty ∧ IsPreconnected J ∧ ContinuousOn γ J) := by
  unfold IsContinuousPathOn; rfl

omit [NormedSpace ℝ E] in
@[simp, grind =] theorem isContinuousPathOn_iff (J : Set ℝ) (γ : ℝ → E) :
    IsContinuousPathOn J γ ↔ J.Nonempty ∧ IsPreconnected J ∧ ContinuousOn γ J := by
  unfold IsContinuousPathOn; rfl

/-- A normalized limit path on a nonempty compact interval `J ⊆ [0, ∞)` is a subsequential uniform
limit on `J` of space-time normalized interpolated paths of `U`-valued trajectories. -/
def IsNormalizedLimitPath (U : Finset E) (J : Set ℝ) (R : ℕ → ℝ) (q : ℕ → ℕ)
    (z u : ℕ → ℕ → E) (γ : ℝ → E) : Prop :=
  J.Nonempty ∧ IsCompact J ∧ IsPreconnected J ∧ J ⊆ Ici 0 ∧
    (∀ j, 0 < R j) ∧ (∀ j, IsPerceptronTrajectory U (z j) (u j)) ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformlyOn (fun m ↦ normalizedInterp (z (φ m)) (R (φ m)) (q (φ m))) γ atTop J

theorem isNormalizedLimitPath_def (U : Finset E) (J : Set ℝ) (R : ℕ → ℝ) (q : ℕ → ℕ)
    (z u : ℕ → ℕ → E) (γ : ℝ → E) :
    IsNormalizedLimitPath U J R q z u γ =
      (J.Nonempty ∧ IsCompact J ∧ IsPreconnected J ∧ J ⊆ Ici 0 ∧
        (∀ j, 0 < R j) ∧ (∀ j, IsPerceptronTrajectory U (z j) (u j)) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          TendstoUniformlyOn (fun m ↦ normalizedInterp (z (φ m)) (R (φ m)) (q (φ m)))
            γ atTop J) := by
  unfold IsNormalizedLimitPath; rfl

@[simp, grind =] theorem isNormalizedLimitPath_iff (U : Finset E) (J : Set ℝ) (R : ℕ → ℝ)
    (q : ℕ → ℕ) (z u : ℕ → ℕ → E) (γ : ℝ → E) :
    IsNormalizedLimitPath U J R q z u γ ↔
      J.Nonempty ∧ IsCompact J ∧ IsPreconnected J ∧ J ⊆ Ici 0 ∧
        (∀ j, 0 < R j) ∧ (∀ j, IsPerceptronTrajectory U (z j) (u j)) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          TendstoUniformlyOn (fun m ↦ normalizedInterp (z (φ m)) (R (φ m)) (q (φ m)))
            γ atTop J := by
  unfold IsNormalizedLimitPath; rfl

private theorem interpTrajectory_sub_mem_smul_convexHull {U F : Finset E} {z u : ℕ → E}
    (htraj : IsPerceptronTrajectory U z u) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hF : ∀ k, ⌊a⌋₊ ≤ k → k ≤ ⌊b⌋₊ → u k ∈ F) :
    (b - a)⁻¹ • (interpTrajectory z b - interpTrajectory z a) ∈ convexHull ℝ (F : Set E) := by
  have hb : 0 ≤ b := ha.trans hab.le
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.floor_mono hab.le)
  induction d generalizing a with
  | zero =>
    have hfl_eq : ⌊b⌋₊ = ⌊a⌋₊ := by omega
    rw [htraj.interpTrajectory_eq_on_Icc ⟨hfl_eq ▸ Nat.floor_le hb,
        hfl_eq ▸ (Nat.lt_floor_add_one b).le⟩,
      htraj.interpTrajectory_eq_on_Icc ⟨Nat.floor_le ha, (Nat.lt_floor_add_one a).le⟩,
      add_sub_add_left_eq_sub, ← sub_smul, show b - (⌊a⌋₊ : ℝ) - (a - (⌊a⌋₊ : ℝ)) = b - a by ring,
      smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hab.ne'), one_smul]
    exact subset_convexHull ℝ (F : Set E) (hF ⌊a⌋₊ le_rfl (by omega))
  | succ d ih =>
    let m : ℕ := ⌊a⌋₊ + 1
    have ha_lt_m : a < (m : ℝ) := by dsimp [m]; push_cast; exact Nat.lt_floor_add_one a
    have hm_le_b : (m : ℝ) ≤ b := (Nat.cast_le.mpr (by omega : m ≤ ⌊b⌋₊)).trans (Nat.floor_le hb)
    have hstep1 : interpTrajectory z (m : ℝ) - interpTrajectory z a = ((m : ℝ) - a) • u ⌊a⌋₊ := by
      have hm_mem : (m : ℝ) ∈ Icc (⌊a⌋₊ : ℝ) ((⌊a⌋₊ : ℝ) + 1) := by
        dsimp [m]; push_cast; exact ⟨by linarith, le_rfl⟩
      rw [htraj.interpTrajectory_eq_on_Icc hm_mem,
        htraj.interpTrajectory_eq_on_Icc ⟨Nat.floor_le ha, (Nat.lt_floor_add_one a).le⟩,
        add_sub_add_left_eq_sub, ← sub_smul]
      congr 1; ring
    have hu_mem : u ⌊a⌋₊ ∈ convexHull ℝ (F : Set E) :=
      subset_convexHull ℝ (F : Set E) (hF ⌊a⌋₊ le_rfl (by omega))
    rcases eq_or_lt_of_le hm_le_b with rfl | hm_lt_b
    · rw [hstep1, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr ha_lt_m.ne'), one_smul]
      exact hu_mem
    · have hfl_m : ⌊(m : ℝ)⌋₊ = m := Nat.floor_natCast m
      have hstep2 := ih (Nat.cast_nonneg m) hm_lt_b
        (fun k hk1 hk2 ↦ hF k (by rw [hfl_m] at hk1; omega) hk2) (by rw [hfl_m]; omega)
      have hba_pos : 0 < b - a := sub_pos.mpr hab
      have hcomb : (b - a)⁻¹ • (interpTrajectory z b - interpTrajectory z a) =
          (((m : ℝ) - a) / (b - a)) • u ⌊a⌋₊ + (((b - (m : ℝ)) / (b - a)) •
            ((b - (m : ℝ))⁻¹ • (interpTrajectory z b - interpTrajectory z (m : ℝ)))) := by
        rw [show interpTrajectory z b - interpTrajectory z a =
            (interpTrajectory z (m : ℝ) - interpTrajectory z a) +
              (interpTrajectory z b - interpTrajectory z (m : ℝ)) by abel,
          smul_add, hstep1, smul_smul, smul_smul, div_eq_inv_mul]
        congr 2; rw [div_eq_mul_inv, mul_comm (b - (m : ℝ)), mul_assoc,
          mul_inv_cancel₀ (sub_ne_zero.mpr hm_lt_b.ne'), mul_one]
      rw [hcomb]
      exact (convex_convexHull ℝ (F : Set E)) hu_mem hstep2
        (div_nonneg (sub_nonneg.mpr ha_lt_m.le) hba_pos.le)
        (div_nonneg (sub_nonneg.mpr hm_lt_b.le) hba_pos.le)
        (by rw [← add_div, sub_add_sub_cancel', div_self hba_pos.ne'])

private theorem norm_normalizedInterp_le_two {T R : ℝ} {q : ℕ} {z : ℕ → E} (hR : 0 < R)
    (hbdd : ∀ k, q ≤ k → k ≤ q + ⌈T * R⌉₊ → ‖z k‖ ≤ 2 * R) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖normalizedInterp z R q t‖ ≤ 2 := by
  let s : ℝ := (q : ℝ) + R * t
  have hs_ge_q : (q : ℝ) ≤ s := by dsimp [s]; linarith [mul_nonneg hR.le ht.1]
  have hs_le_top : s ≤ ((q + ⌈T * R⌉₊ : ℕ) : ℝ) := by
    dsimp [s]; push_cast; nlinarith [ht.2, hR.le, Nat.le_ceil (T * R)]
  have hs_nonneg : 0 ≤ s := (Nat.cast_nonneg q).trans hs_ge_q
  rcases eq_or_lt_of_le hs_le_top with hs_eq | hs_lt
  · rw [normalizedInterp_apply, show (q : ℝ) + R * t = s from rfl, hs_eq,
      interpTrajectory_natCast, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact (inv_mul_le_iff₀ hR).mpr
      (by linarith [hbdd (q + ⌈T * R⌉₊) (Nat.le_add_right _ _) le_rfl])
  · let k : ℕ := ⌊s⌋₊
    have hs_mem : s ∈ Icc (k : ℝ) ((k : ℝ) + 1) :=
      ⟨Nat.floor_le hs_nonneg, (Nat.lt_floor_add_one s).le⟩
    have hq_le_k : q ≤ k := by simpa [k, Nat.floor_natCast] using Nat.floor_mono hs_ge_q
    have hk_lt_top : k < q + ⌈T * R⌉₊ := (Nat.floor_lt hs_nonneg).mpr hs_lt
    have ha : 0 ≤ (k : ℝ) + 1 - s := sub_nonneg.mpr hs_mem.2
    have hb : 0 ≤ s - (k : ℝ) := sub_nonneg.mpr hs_mem.1
    have hinterp : ‖interpTrajectory z s‖ ≤ 2 * R := by
      rw [interpTrajectory_eq_on_Icc z hs_mem]
      calc
        ‖((k : ℝ) + 1 - s) • z k + (s - (k : ℝ)) • z (k + 1)‖
            ≤ ((k : ℝ) + 1 - s) * ‖z k‖ + (s - (k : ℝ)) * ‖z (k + 1)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
            abs_of_nonneg hb]
        _ ≤ ((k : ℝ) + 1 - s) * (2 * R) + (s - (k : ℝ)) * (2 * R) :=
          add_le_add (mul_le_mul_of_nonneg_left (hbdd k hq_le_k (by omega)) ha)
            (mul_le_mul_of_nonneg_left (hbdd (k + 1) (by omega) hk_lt_top) hb)
        _ = 2 * R := by ring
    rw [normalizedInterp_apply, show (q : ℝ) + R * t = s from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]
    exact (inv_mul_le_iff₀ hR).mpr (by linarith)

/-- Uniform boundedness and equicontinuity yield a uniformly convergent subsequence of space-time
normalized interpolated trajectories on `[0, T]`. -/
theorem exists_subseq_normalizedInterp_tendstoUniformlyOn [FiniteDimensional ℝ E] {U : Finset E}
    {T : ℝ} {R : ℕ → ℝ} {q : ℕ → ℕ} {z u : ℕ → ℕ → E} (hR : ∀ j, 0 < R j)
    (htraj : ∀ j, IsPerceptronTrajectory U (z j) (u j))
    (hbdd : ∀ j, ∀ k, q j ≤ k → k ≤ q j + ⌈T * R j⌉₊ → ‖z j k‖ ≤ 2 * R j) :
    ∃ (φ : ℕ → ℕ) (γ : ℝ → E),
      StrictMono φ ∧
      LipschitzWith ⟨maxNormFinset U, maxNormFinset_nonneg U⟩ γ ∧
      (∀ t ∈ Icc 0 T, ‖γ t‖ ≤ 2) ∧
      TendstoUniformlyOn (fun m ↦ normalizedInterp (z (φ m)) (R (φ m)) (q (φ m))) γ atTop
        (Icc 0 T) := by
  obtain ⟨φ, γ, hφ, hγ_lip, hconv⟩ :=
    exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith
      ⟨2, fun j _ ht ↦ norm_normalizedInterp_le_two (hR j) (hbdd j) ht⟩
      (fun j ↦ ((htraj j).lipschitzWith_normalizedInterp (hR j) (q j)).lipschitzOnWith)
  exact ⟨φ, γ, hφ, hγ_lip, fun t ht ↦ le_of_tendsto (hconv.tendsto_at ht).norm
    (Eventually.of_forall fun m ↦ norm_normalizedInterp_le_two (hR (φ m)) (hbdd (φ m)) ht), hconv⟩

end Interpolation

/-! ### Limit paths, compactness, and differential inclusion -/

section LimitInclusion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A limit path on a nonempty compact interval `J ⊆ [0, ∞)` is a normalized limit path arising
from `B j`-approximate trajectories with `R j → ∞` and `B j / R j → 0`. -/
def IsLimitPath (U : Finset E) (A : E →ₗ[ℝ] E) (J : Set ℝ) (R B : ℕ → ℝ) (q : ℕ → ℕ)
    (z u : ℕ → ℕ → E) (γ : ℝ → E) : Prop :=
  IsNormalizedLimitPath U J R q z u γ ∧ (∀ j, 0 ≤ B j) ∧
    Tendsto R atTop atTop ∧ Tendsto (fun j ↦ B j / R j) atTop (𝓝 0) ∧
    ∀ j, IsApproxTrajectory U A (B j) (z j) (u j)

theorem isLimitPath_def (U : Finset E) (A : E →ₗ[ℝ] E) (J : Set ℝ) (R B : ℕ → ℝ) (q : ℕ → ℕ)
    (z u : ℕ → ℕ → E) (γ : ℝ → E) :
    IsLimitPath U A J R B q z u γ =
      (IsNormalizedLimitPath U J R q z u γ ∧ (∀ j, 0 ≤ B j) ∧
        Tendsto R atTop atTop ∧ Tendsto (fun j ↦ B j / R j) atTop (𝓝 0) ∧
        ∀ j, IsApproxTrajectory U A (B j) (z j) (u j)) := by
  unfold IsLimitPath; rfl

@[simp, grind =] theorem isLimitPath_iff (U : Finset E) (A : E →ₗ[ℝ] E) (J : Set ℝ) (R B : ℕ → ℝ)
    (q : ℕ → ℕ) (z u : ℕ → ℕ → E) (γ : ℝ → E) :
    IsLimitPath U A J R B q z u γ ↔
      IsNormalizedLimitPath U J R q z u γ ∧ (∀ j, 0 ≤ B j) ∧
        Tendsto R atTop atTop ∧ Tendsto (fun j ↦ B j / R j) atTop (𝓝 0) ∧
        ∀ j, IsApproxTrajectory U A (B j) (z j) (u j) := by
  unfold IsLimitPath; rfl

private theorem normalizedInterp_diff_quot_mem_convexHull {U F : Finset E} {z u : ℕ → E}
    (htraj : IsPerceptronTrajectory U z u) {R : ℝ} (hR : 0 < R) (q : ℕ) {t h : ℝ}
    (ht : 0 ≤ t) (hh : 0 < h)
    (hF : ∀ k, ⌊(q : ℝ) + R * t⌋₊ ≤ k → k ≤ ⌊(q : ℝ) + R * (t + h)⌋₊ → u k ∈ F) :
    h⁻¹ • (normalizedInterp z R q (t + h) - normalizedInterp z R q t) ∈
      convexHull ℝ (F : Set E) := by
  let a : ℝ := (q : ℝ) + R * t
  let b : ℝ := (q : ℝ) + R * (t + h)
  have ha : 0 ≤ a := add_nonneg (Nat.cast_nonneg q) (mul_nonneg hR.le ht)
  have hab : a < b := by dsimp [a, b]; nlinarith
  have heq : h⁻¹ • (normalizedInterp z R q (t + h) - normalizedInterp z R q t) =
      (b - a)⁻¹ • (interpTrajectory z b - interpTrajectory z a) := by
    rw [normalizedInterp_apply, normalizedInterp_apply, ← smul_sub, smul_smul]
    congr 1
    rw [show b - a = R * h by dsimp [a, b]; ring, mul_inv, mul_comm]
  rw [heq]
  exact interpTrajectory_sub_mem_smul_convexHull htraj ha hab hF

/-- Every subsequential uniform limit `γ` of space-time normalized `B j`-approximate trajectories
on `[0, T]` with `R j → ∞` and `B j / R j → 0` is `maxNormFinset U`-Lipschitz on `[0, T]` and
satisfies `deriv γ t ∈ convexHull ℝ (minimizingUpdates U A (γ t) : Set E)` a.e. on `[0, T]`. -/
theorem ae_deriv_mem_convexHull_minimizingUpdates_of_tendstoUniformlyOn [FiniteDimensional ℝ E]
    {U : Finset E} {A : E →ₗ[ℝ] E} {T : ℝ} {R B : ℕ → ℝ} {q : ℕ → ℕ} {z u : ℕ → ℕ → E}
    {φ : ℕ → ℕ} {γ : ℝ → E} (hR_pos : ∀ j, 0 < R j) (hR_top : Tendsto R atTop atTop)
    (hBR_zero : Tendsto (fun j ↦ B j / R j) atTop (𝓝 0))
    (happrox : ∀ j, IsApproxTrajectory U A (B j) (z j) (u j)) (hφ : StrictMono φ)
    (hconv : TendstoUniformlyOn (fun m ↦ normalizedInterp (z (φ m)) (R (φ m)) (q (φ m))) γ atTop
      (Icc 0 T)) :
    LipschitzOnWith ⟨maxNormFinset U, maxNormFinset_nonneg U⟩ γ (Icc 0 T) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        deriv γ t ∈ convexHull ℝ (minimizingUpdates U A (γ t) : Set E) := by
  have hγ_lip : LipschitzOnWith ⟨maxNormFinset U, maxNormFinset_nonneg U⟩ γ (Icc 0 T) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦
      le_of_tendsto ((hconv.tendsto_at hs).dist (hconv.tendsto_at ht))
        (Eventually.of_forall fun m ↦
          ((happrox (φ m)).traj.lipschitzWith_normalizedInterp (hR_pos (φ m))
            (q (φ m))).lipschitzOnWith.dist_le_mul s hs t ht)
  refine ⟨hγ_lip, ?_⟩
  by_cases hT : 0 < T
  · have hdiff_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), DifferentiableAt ℝ γ t := by
      rw [restrict_Ioo_eq_restrict_Icc]
      exact ae_differentiableAt_of_lipschitzOnWith_Icc hγ_lip
    rw [← restrict_Ioo_eq_restrict_Icc]
    rw [ae_restrict_iff' measurableSet_Ioo] at hdiff_ae ⊢
    filter_upwards [hdiff_ae] with t ht_diff ht_Ioo
    have ht_Icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht_Ioo
    let x : E := γ t
    let F : Finset E := minimizingUpdates U A x
    have hclosed_F : IsClosed (convexHull ℝ (F : Set E)) :=
      F.finite_toSet.isClosed_convexHull (𝕜 := ℝ)
    have hRφ_top : Tendsto (fun m ↦ R (φ m)) atTop atTop := hR_top.comp hφ.tendsto_atTop
    have hBRφ_zero : Tendsto (fun m ↦ B (φ m) / R (φ m)) atTop (𝓝 0) :=
      hBR_zero.comp hφ.tendsto_atTop
    have hslope_lim : Tendsto (fun h : ℝ ↦ h⁻¹ • (γ (t + h) - γ t)) (𝓝[>] 0) (𝓝 (deriv γ t)) :=
      ((ht_diff ht_Ioo).hasDerivAt.tendsto_slope_zero_right).congr fun _ ↦ by simp
    refine hclosed_F.mem_of_tendsto hslope_lim ?_
    have hev_T : ∀ᶠ h in 𝓝[>] (0 : ℝ), t + h ≤ T := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht_Ioo.2)] with h hh; linarith [hh.2]
    by_cases hfull : minimizingUpdates U A x = U
    · filter_upwards [self_mem_nhdsWithin, hev_T] with h (hh : 0 < h) hth
      have hdq_lim := ((hconv.tendsto_at ⟨by linarith [ht_Ioo.1], hth⟩).sub
        (hconv.tendsto_at ht_Icc)).const_smul h⁻¹
      refine hclosed_F.mem_of_tendsto hdq_lim (Eventually.of_forall fun m ↦ ?_)
      exact normalizedInterp_diff_quot_mem_convexHull (happrox (φ m)).traj (hR_pos (φ m))
        (q (φ m)) ht_Ioo.1.le hh fun k _ _ ↦ by
          change u (φ m) k ∈ minimizingUpdates U A x
          rw [hfull]; exact (happrox (φ m)).traj.mem k
    · let b_op : ℝ := ‖A.toContinuousLinearMap‖ * maxNormFinset U
      have hb_pos : 0 < b_op := opNorm_mul_maxNormFinset_pos_of_minimizingUpdates_ne hfull
      have hg_pos : 0 < faceScoreGap U A x := faceScoreGap_pos hfull
      let r : ℝ := faceScoreGap U A x / (4 * b_op)
      have hr_pos : 0 < r := div_pos hg_pos (by positivity)
      have hev_short : ∀ᶠ h in 𝓝[>] (0 : ℝ), maxNormFinset U * h < r / 2 :=
        nhdsWithin_le_nhds ((continuous_const.mul continuous_id).continuousAt.eventually
          (Iio_mem_nhds (by simpa using half_pos hr_pos)))
      filter_upwards [self_mem_nhdsWithin, hev_T, hev_short] with h (hh : 0 < h) hth hshort
      have hdq_lim := ((hconv.tendsto_at ⟨by linarith [ht_Ioo.1], hth⟩).sub
        (hconv.tendsto_at ht_Icc)).const_smul h⁻¹
      refine hclosed_F.mem_of_tendsto hdq_lim ?_
      have hev_unif : ∀ᶠ m in atTop, ∀ s ∈ Icc 0 T,
          ‖normalizedInterp (z (φ m)) (R (φ m)) (q (φ m)) s - γ s‖ < r / 4 := by
        rw [Metric.tendstoUniformlyOn_iff] at hconv
        filter_upwards [hconv (r / 4) (by positivity)] with m hm s hs
        have hd := hm s hs; rwa [dist_comm, dist_eq_norm] at hd
      have hev_mesh : ∀ᶠ m in atTop, maxNormFinset U < (r / 4) * R (φ m) := by
        filter_upwards [hRφ_top.eventually_gt_atTop (maxNormFinset U / (r / 4))] with m hm
        linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < r / 4)).mp hm]
      have hev_err := hBRφ_zero.eventually (Iio_mem_nhds (half_pos hg_pos))
      filter_upwards [hev_unif, hev_mesh, hev_err] with m hm_unif hm_mesh hm_err
      let Rm : ℝ := R (φ m)
      let qm : ℕ := q (φ m)
      have hRm : 0 < Rm := hR_pos (φ m)
      refine normalizedInterp_diff_quot_mem_convexHull (happrox (φ m)).traj hRm qm ht_Ioo.1.le hh
        fun k hk_lo hk_hi ↦ ?_
      let s_star : ℝ := max t (((k : ℝ) - (qm : ℝ)) / Rm)
      have hb_nonneg : 0 ≤ (qm : ℝ) + Rm * (t + h) :=
        add_nonneg (Nat.cast_nonneg qm) (mul_nonneg hRm.le (by linarith [ht_Ioo.1]))
      have hk_le_b : (k : ℝ) ≤ (qm : ℝ) + Rm * (t + h) :=
        (Nat.cast_le.mpr hk_hi).trans (Nat.floor_le hb_nonneg)
      have hs_ge_t : t ≤ s_star := le_max_left _ _
      have hs_le_th : s_star ≤ t + h :=
        max_le (by linarith) ((div_le_iff₀ hRm).mpr (by linarith))
      have hs_Icc : s_star ∈ Icc 0 T := ⟨ht_Ioo.1.le.trans hs_ge_t, hs_le_th.trans hth⟩
      have hγ_dist : ‖γ s_star - x‖ ≤ maxNormFinset U * h := by
        have hd := hγ_lip.dist_le_mul s_star hs_Icc t ht_Icc
        rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_ge_t)] at hd
        exact hd.trans (mul_le_mul_of_nonneg_left (by linarith) (maxNormFinset_nonneg U))
      have hgrid_dist : ‖Rm⁻¹ • z (φ m) k - normalizedInterp (z (φ m)) Rm qm s_star‖ ≤
          maxNormFinset U / Rm := by
        rw [normalizedInterp_apply, ← interpTrajectory_natCast (z (φ m)) k, ← smul_sub,
          norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRm)]
        have hlip_i := norm_interpTrajectory_sub_le (happrox (φ m)).traj
          (k : ℝ) ((qm : ℝ) + Rm * s_star)
        have htime_diff : |(k : ℝ) - ((qm : ℝ) + Rm * s_star)| ≤ 1 := by
          dsimp [s_star]
          by_cases hcase : t ≤ ((k : ℝ) - (qm : ℝ)) / Rm
          · rw [max_eq_right hcase, mul_div_cancel₀ _ hRm.ne', add_sub_cancel]; simp
          · push Not at hcase
            rw [max_eq_left hcase.le, abs_le]
            have hk_lt_a : (k : ℝ) < (qm : ℝ) + Rm * t := by
              linarith [(div_lt_iff₀ hRm).mp hcase]
            have ha_lt_k1 : (qm : ℝ) + Rm * t < (k : ℝ) + 1 := by
              linarith [Nat.cast_le (α := ℝ).mpr hk_lo, Nat.lt_floor_add_one ((qm : ℝ) + Rm * t)]
            exact ⟨by linarith, by linarith⟩
        exact (mul_le_mul_of_nonneg_left
          (hlip_i.trans (mul_le_mul_of_nonneg_left htime_diff (maxNormFinset_nonneg U)))
          (inv_nonneg.mpr hRm.le)).trans_eq (by ring)
      have htot_dist : ‖Rm⁻¹ • z (φ m) k - x‖ ≤ r := by
        have htri1 := norm_add_le
          ((Rm⁻¹ • z (φ m) k - normalizedInterp (z (φ m)) Rm qm s_star) +
            (normalizedInterp (z (φ m)) Rm qm s_star - γ s_star)) (γ s_star - x)
        have htri2 := norm_add_le (Rm⁻¹ • z (φ m) k - normalizedInterp (z (φ m)) Rm qm s_star)
          (normalizedInterp (z (φ m)) Rm qm s_star - γ s_star)
        rw [show (Rm⁻¹ • z (φ m) k - normalizedInterp (z (φ m)) Rm qm s_star) +
            (normalizedInterp (z (φ m)) Rm qm s_star - γ s_star) + (γ s_star - x) =
            Rm⁻¹ • z (φ m) k - x by abel] at htri1
        linarith [(div_lt_iff₀ hRm).mpr hm_mesh, hm_unif s_star hs_Icc]
      have hopt_scaled : ⟪A (Rm⁻¹ • z (φ m) k), u (φ m) k⟫_ℝ ≤
          minLinearScore U (A (Rm⁻¹ • z (φ m) k)) + B (φ m) / Rm := by
        rw [map_smul, real_inner_smul_left,
          minLinearScore_smul_of_nonneg U _ (inv_nonneg.mpr hRm.le)]
        linarith [mul_le_mul_of_nonneg_left ((happrox (φ m)).score_le k) (inv_nonneg.mpr hRm.le),
          show Rm⁻¹ * (minLinearScore U (A (z (φ m) k)) + B (φ m)) =
            Rm⁻¹ * minLinearScore U (A (z (φ m) k)) + B (φ m) / Rm by ring]
      exact mem_minimizingUpdates_of_approx_of_norm_sub_le
        ((happrox (φ m)).traj.mem k) hopt_scaled (Or.inr ⟨htot_dist, hm_err⟩)
  · have hsub : volume.restrict (Icc 0 T) = 0 := by
      rcases lt_or_eq_of_le (not_lt.mp hT) with hlt | rfl
      · simp [Icc_eq_empty (not_le.mpr hlt)]
      · rw [Icc_self, Measure.restrict_eq_zero.mpr (measure_singleton 0)]
    simp [hsub]

/-- Compactness and differential-inclusion theorem for approximate trajectories: bounded
space-time normalized approximate trajectories admit a uniformly convergent subsequence on
`[0, T]`, and every subsequential uniform limit is `maxNormFinset U`-Lipschitz and satisfies
`deriv γ t ∈ convexHull ℝ (minimizingUpdates U A (γ t) : Set E)` almost everywhere on `[0, T]`. -/
theorem compactness_approx_trajectories [FiniteDimensional ℝ E] {U : Finset E} {A : E →ₗ[ℝ] E}
    {T : ℝ} {R B : ℕ → ℝ} {q : ℕ → ℕ} {z u : ℕ → ℕ → E}
    (hR_pos : ∀ j, 0 < R j) (hR_top : Tendsto R atTop atTop)
    (hBR_zero : Tendsto (fun j ↦ B j / R j) atTop (𝓝 0))
    (happrox : ∀ j, IsApproxTrajectory U A (B j) (z j) (u j))
    (hbdd : ∀ j, ∀ k, q j ≤ k → k ≤ q j + ⌈T * R j⌉₊ → ‖z j k‖ ≤ 2 * R j) :
    (∃ (φ : ℕ → ℕ) (γ : ℝ → E),
      StrictMono φ ∧
      LipschitzWith ⟨maxNormFinset U, maxNormFinset_nonneg U⟩ γ ∧
      TendstoUniformlyOn (fun m ↦ normalizedInterp (z (φ m)) (R (φ m)) (q (φ m))) γ atTop
        (Icc 0 T)) ∧
    ∀ (φ : ℕ → ℕ) (γ : ℝ → E), StrictMono φ →
      TendstoUniformlyOn (fun m ↦ normalizedInterp (z (φ m)) (R (φ m)) (q (φ m))) γ atTop
        (Icc 0 T) →
      LipschitzOnWith ⟨maxNormFinset U, maxNormFinset_nonneg U⟩ γ (Icc 0 T) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          deriv γ t ∈ convexHull ℝ (minimizingUpdates U A (γ t) : Set E) := by
  obtain ⟨φ, γ, hφ, hlip, _, hconv⟩ :=
    exists_subseq_normalizedInterp_tendstoUniformlyOn hR_pos (fun j ↦ (happrox j).traj) hbdd
  exact ⟨⟨φ, γ, hφ, hlip, hconv⟩, fun φ' γ' hφ' hconv' ↦
    ae_deriv_mem_convexHull_minimizingUpdates_of_tendstoUniformlyOn hR_pos hR_top hBR_zero
      happrox hφ' hconv'⟩

end LimitInclusion

/-! ### Finite-action envelope identity -/

section EnvelopeIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Finite-action envelope identity along Lipschitz differential-inclusion solutions: if `γ` is
`K`-Lipschitz on `[0, T]` and `deriv γ t ∈ convexHull ℝ (minimizingUpdates U A (γ t) : Set E)`
almost everywhere on `[0, T]`, then `perceptronLyapunov U A ∘ γ` is Lipschitz on `[0, T]` and has
derivative `-⟪A (deriv γ t), deriv γ t⟫_ℝ` (bounded above by `-μ * ‖deriv γ t‖ ^ 2` under
coercivity modulus `μ`) almost everywhere on `[0, T]`. -/
theorem ae_deriv_perceptronLyapunov_comp {U : Finset E} (hU : U.Nonempty) {A : E →ₗ[ℝ] E}
    {T : ℝ} {K : ℝ≥0} {γ : ℝ → E} (hlip : LipschitzOnWith K γ (Icc 0 T))
    (hincl : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      deriv γ t ∈ convexHull ℝ (minimizingUpdates U A (γ t) : Set E)) :
    LipschitzOnWith (⟨‖A.toContinuousLinearMap‖ * maxNormFinset U,
        mul_nonneg (norm_nonneg _) (maxNormFinset_nonneg U)⟩ * K)
        (perceptronLyapunov U A ∘ γ) (Icc 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt (perceptronLyapunov U A ∘ γ) (-⟪A (deriv γ t), deriv γ t⟫_ℝ) t ∧
          deriv (perceptronLyapunov U A ∘ γ) t = -⟪A (deriv γ t), deriv γ t⟫_ℝ) ∧
      ∀ μ : ℝ, (∀ x : E, μ * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) →
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          deriv (perceptronLyapunov U A ∘ γ) t ≤ -μ * ‖deriv γ t‖ ^ 2 := by
  classical
  have hH_lip := (lipschitzWith_perceptronLyapunov U A).comp_lipschitzOnWith hlip
  have hmain : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (perceptronLyapunov U A ∘ γ) (-⟪A (deriv γ t), deriv γ t⟫_ℝ) t := by
    by_cases hT : 0 < T
    · let M : Finset E → Set ℝ := fun F ↦ {s ∈ Icc 0 T | minimizingUpdates U A (γ s) = F}
      have hcont_γ : ContinuousOn γ (Icc 0 T) := hlip.continuousOn
      have hmeas : ∀ F ∈ U.powerset, MeasurableSet (M F) := fun F hF_pow ↦ by
        have hF_sub : F ⊆ U := Finset.mem_powerset.mp hF_pow
        let g : ℝ → E := fun s ↦ γ (max 0 (min T s))
        have hg_cont : Continuous g := hcont_γ.comp_continuous (by fun_prop) fun _ ↦
          ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
        have hg_eq : ∀ s ∈ Icc 0 T, g s = γ s := fun s hs ↦ by
          dsimp [g]; rw [min_eq_right hs.2, max_eq_right hs.1]
        have hscore_cont : ∀ u : E,
            Continuous (fun s : ℝ ↦ ⟪A (g s), u⟫_ℝ + perceptronLyapunov U A (g s)) := fun u ↦ by
          have h1 : Continuous (fun x : E ↦ ⟪A x, u⟫_ℝ) :=
            continuous_inner.comp (A.toContinuousLinearMap.continuous.prodMk continuous_const)
          exact (h1.comp hg_cont).add ((continuous_perceptronLyapunov U A).comp hg_cont)
        have hM_eq : M F = Icc 0 T ∩
            (⋂ u ∈ F, {s : ℝ | ⟪A (g s), u⟫_ℝ + perceptronLyapunov U A (g s) = 0}) ∩
            (⋂ u ∈ U \ F, {s : ℝ | 0 < ⟪A (g s), u⟫_ℝ + perceptronLyapunov U A (g s)}) := by
          ext s
          simp only [M, mem_ofPred_eq, mem_inter_iff, mem_iInter]
          refine ⟨fun ⟨hs_Icc, hsF⟩ ↦ ⟨⟨hs_Icc, fun u huF ↦ ?_⟩, fun u hu_sdiff ↦ ?_⟩,
            fun ⟨⟨hs_Icc, heq⟩, hgt⟩ ↦ ⟨hs_Icc, ?_⟩⟩
          · rw [hg_eq s hs_Icc, (mem_minimizingUpdates_iff.mp (hsF ▸ huF)).2,
              perceptronLyapunov_apply]; ring
          · rw [hg_eq s hs_Icc]; rw [Finset.mem_sdiff] at hu_sdiff
            have hne : ⟪A (γ s), u⟫_ℝ ≠ minLinearScore U (A (γ s)) := fun h ↦
              (hsF ▸ hu_sdiff.2) (mem_minimizingUpdates_iff.mpr ⟨hu_sdiff.1, h⟩)
            rw [perceptronLyapunov_apply]
            linarith [lt_of_le_of_ne (minLinearScore_le_inner hu_sdiff.1 (A (γ s))) hne.symm]
          · ext u; rw [mem_minimizingUpdates_iff]
            refine ⟨fun ⟨huU, hu_eq⟩ ↦ ?_, fun huF ↦ ⟨hF_sub huF, ?_⟩⟩
            · by_contra hu_notF
              have hpos := hgt u (Finset.mem_sdiff.mpr ⟨huU, hu_notF⟩)
              rw [hg_eq s hs_Icc, hu_eq, perceptronLyapunov_apply] at hpos; linarith
            · have hz := heq u huF
              rw [hg_eq s hs_Icc, perceptronLyapunov_apply] at hz; linarith
        rw [hM_eq]
        exact (measurableSet_Icc.inter (Finset.measurableSet_biInter F fun u _ ↦
          (isClosed_eq (hscore_cont u) continuous_const).measurableSet)).inter
          (Finset.measurableSet_biInter (U \ F) fun u _ ↦
            (isOpen_lt continuous_const (hscore_cont u)).measurableSet)
      have hdisj : (U.powerset : Set (Finset E)).PairwiseDisjoint M := fun _ _ _ _ hne ↦
        Set.disjoint_left.mpr fun _ hs1 hs2 ↦ hne (hs1.2.symm.trans hs2.2)
      have hcover : (⋃ F ∈ U.powerset, M F) = Icc 0 T := by
        ext s; simp only [mem_iUnion, M, mem_ofPred_eq, Finset.mem_powerset]
        exact ⟨fun ⟨_, _, hs_Icc, _⟩ ↦ hs_Icc,
          fun hs_Icc ↦ ⟨_, minimizingUpdates_subset U A (γ s), hs_Icc, rfl⟩⟩
      have hdens_ae := ae_isLebesgueDensityPoint_of_finset_partition hmeas hdisj hcover
      have hdiff_ae := ae_differentiableAt_of_lipschitzOnWith_Icc hlip
      rw [← restrict_Ioo_eq_restrict_Icc] at hdens_ae hdiff_ae hincl ⊢
      rw [ae_restrict_iff' measurableSet_Ioo] at hdens_ae hdiff_ae hincl ⊢
      filter_upwards [hdens_ae, hdiff_ae, hincl] with t ht_dens ht_diff ht_incl ht_Ioo
      obtain ⟨F, ⟨_, ht_MF, ht_densF⟩, _⟩ := ht_dens ht_Ioo
      have hdiff_t : DifferentiableAt ℝ γ t := ht_diff ht_Ioo
      have hincl_t := ht_incl ht_Ioo
      have hF_eq : minimizingUpdates U A (γ t) = F := ht_MF.2
      have hF_ne : F.Nonempty := hF_eq ▸ minimizingUpdates_nonempty hU A (γ t)
      obtain ⟨hn, hhn_ne, hhn_lim, hhn_mem⟩ :=
        exists_seq_tendsto_zero_mem_of_isLebesgueDensityPoint ht_densF
      have hpair_eq : ∀ u ∈ F, ∀ w ∈ F, ⟪A (deriv γ t), u - w⟫_ℝ = 0 := fun u hu w hw ↦ by
        have hzero_seq : ∀ n : ℕ,
            (hn n)⁻¹ * (⟪u - w, A (γ (t + hn n))⟫_ℝ - ⟪u - w, A (γ t)⟫_ℝ) = 0 := fun n ↦ by
          have htn_F : minimizingUpdates U A (γ (t + hn n)) = F := (hhn_mem n).2
          have heq_t : ⟪u - w, A (γ t)⟫_ℝ = 0 := by
            rw [real_inner_comm, inner_sub_right,
              (mem_minimizingUpdates_iff.mp (hF_eq.symm ▸ hu)).2,
              (mem_minimizingUpdates_iff.mp (hF_eq.symm ▸ hw)).2, sub_self]
          have heq_tn : ⟪u - w, A (γ (t + hn n))⟫_ℝ = 0 := by
            rw [real_inner_comm, inner_sub_right,
              (mem_minimizingUpdates_iff.mp (htn_F.symm ▸ hu)).2,
              (mem_minimizingUpdates_iff.mp (htn_F.symm ▸ hw)).2, sub_self]
          rw [heq_tn, heq_t, sub_self, mul_zero]
        let L_uw : E →L[ℝ] ℝ := (innerSL ℝ (u - w)).comp A.toContinuousLinearMap
        have hL_deriv : HasDerivAt (fun s ↦ L_uw (γ s)) (L_uw (deriv γ t)) t :=
          HasFDerivAt.comp_hasDerivAt t L_uw.hasFDerivAt hdiff_t.hasDerivAt
        have hlim_slope := hL_deriv.tendsto_slope_zero.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hhn_lim, Eventually.of_forall hhn_ne⟩)
        have hlim_zero : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (L_uw (deriv γ t))) :=
          hlim_slope.congr fun n ↦ by
            dsimp [Function.comp_def, L_uw]; simpa [smul_eq_mul] using (hzero_seq n).symm
        have hL0 : L_uw (deriv γ t) = 0 := tendsto_nhds_unique hlim_zero tendsto_const_nhds
        have hL_eval : L_uw (deriv γ t) = ⟪A (deriv γ t), u - w⟫_ℝ := real_inner_comm _ _
        rwa [← hL_eval]
      let u₀ : E := hF_ne.choose
      let c_t : ℝ := ⟪A (deriv γ t), u₀⟫_ℝ
      have hc_eq_all : ∀ u ∈ F, ⟪A (deriv γ t), u⟫_ℝ = c_t := fun u hu ↦ by
        have h0 := hpair_eq u hu u₀ hF_ne.choose_spec
        rwa [inner_sub_right, sub_eq_zero] at h0
      have hc_quad : ⟪A (deriv γ t), deriv γ t⟫_ℝ = c_t := by
        rw [hF_eq, Finset.mem_convexHull] at hincl_t
        rcases hincl_t with ⟨w, _, hw1, hsum⟩
        rw [Finset.centerMass_eq_of_sum_1 _ id hw1] at hsum; simp only [id_eq] at hsum
        calc
          ⟪A (deriv γ t), deriv γ t⟫_ℝ
              = ⟪A (deriv γ t), ∑ u ∈ F, w u • u⟫_ℝ := by rw [hsum]
          _ = ∑ u ∈ F, ⟪A (deriv γ t), w u • u⟫_ℝ := inner_sum _ _ _
          _ = ∑ u ∈ F, w u * c_t := Finset.sum_congr rfl fun u hu ↦ by
              rw [real_inner_smul_right, hc_eq_all u hu]
          _ = c_t := by rw [← Finset.sum_mul, hw1, one_mul]
      have hev_face : ∀ᶠ s in 𝓝 t, minimizingUpdates U A (γ s) ⊆ F := by
        have hcont_at : ContinuousAt γ t := hcont_γ.continuousAt (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)
        by_cases hfull : minimizingUpdates U A (γ t) = U
        · exact Eventually.of_forall fun s ↦ by
            rw [← hF_eq, hfull]; exact minimizingUpdates_subset U A (γ s)
        · let b_op : ℝ := ‖A.toContinuousLinearMap‖ * maxNormFinset U
          have hb_pos : 0 < b_op := opNorm_mul_maxNormFinset_pos_of_minimizingUpdates_ne hfull
          have hg_pos := faceScoreGap_pos hfull
          let r : ℝ := faceScoreGap U A (γ t) / (4 * b_op)
          have hr_pos : 0 < r := div_pos hg_pos (by positivity)
          filter_upwards [hcont_at.eventually (Metric.ball_mem_nhds (γ t) hr_pos)]
            with s hs u hu_min
          rw [← hF_eq]
          have hdist : ‖γ s - γ t‖ < r := by simpa [dist_eq_norm] using hs
          exact mem_minimizingUpdates_of_approx_of_norm_sub_le
            (mem_minimizingUpdates_iff.mp hu_min).1
            (by rw [(mem_minimizingUpdates_iff.mp hu_min).2, add_zero])
            (Or.inr ⟨hdist.le, half_pos hg_pos⟩)
      have hev_sup : (perceptronLyapunov U A ∘ γ) =ᶠ[𝓝 t]
          fun s ↦ F.sup' hF_ne (fun u ↦ -⟪A (γ s), u⟫_ℝ) := by
        filter_upwards [hev_face] with s hs_sub
        dsimp [Function.comp_def]; rw [perceptronLyapunov_eq_sup' hU A (γ s)]
        refine le_antisymm ?_ (Finset.sup'_le hF_ne _ fun u huF ↦ Finset.le_sup'
          (fun v ↦ -⟪A (γ s), v⟫_ℝ) ((minimizingUpdates_subset U A (γ t)) (hF_eq.symm ▸ huF)))
        obtain ⟨u, huU, hu_eq⟩ := exists_mem_minLinearScore_eq hU (A (γ s))
        rw [← perceptronLyapunov_eq_sup' hU A (γ s), perceptronLyapunov_apply, ← hu_eq]
        exact Finset.le_sup' (fun v ↦ -⟪A (γ s), v⟫_ℝ)
          (hs_sub (mem_minimizingUpdates_iff.mpr ⟨huU, hu_eq⟩))
      have hval_u : ∀ u ∈ F, -⟪A (γ t), u⟫_ℝ = perceptronLyapunov U A (γ t) := fun u huF ↦ by
        rw [(mem_minimizingUpdates_iff.mp (hF_eq.symm ▸ huF)).2, perceptronLyapunov_apply]
      have hderiv_u : ∀ u ∈ F, HasDerivAt (fun s ↦ -⟪A (γ s), u⟫_ℝ) (-c_t) t := fun u huF ↦ by
        let L_u : E →L[ℝ] ℝ := (innerSL ℝ u).comp A.toContinuousLinearMap
        have hd := HasFDerivAt.comp_hasDerivAt t L_u.hasFDerivAt hdiff_t.hasDerivAt
        have hLu_eq : L_u (deriv γ t) = c_t := by
          simpa [L_u, real_inner_comm] using hc_eq_all u huF
        rw [hLu_eq] at hd
        exact hd.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
          simp [L_u, real_inner_comm])
      rw [hc_quad]
      exact hasDerivAt_of_eventuallyEq_finset_sup' hF_ne hval_u hderiv_u hev_sup
    · have hsub : volume.restrict (Icc 0 T) = 0 := by
        rcases lt_or_eq_of_le (not_lt.mp hT) with hlt | rfl
        · simp [Icc_eq_empty (not_le.mpr hlt)]
        · rw [Icc_self, Measure.restrict_eq_zero.mpr (measure_singleton 0)]
      simp [hsub]
  refine ⟨hH_lip, ?_, fun μ hcoer ↦ ?_⟩
  · filter_upwards [hmain] with t ht; exact ⟨ht, ht.deriv⟩
  · filter_upwards [hmain] with t ht; rw [ht.deriv]; linarith [hcoer (deriv γ t)]

end EnvelopeIdentity

/-! ### Nondegenerate sphere minimum and discrete segment decrease -/

section DiscreteSegmentDecrease

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Minimum value `a' = inf_{θ ∈ S \ W} H(θ)` of `perceptronLyapunov U A` outside a relative open
subset `W = S ∩ O` of the unit sphere. -/
noncomputable def nondegSphereMin (U : Finset E) (A : E →ₗ[ℝ] E) (W : Set E) : ℝ :=
  sInf (perceptronLyapunov U A '' (Metric.sphere (0 : E) 1 \ W))

omit [FiniteDimensional ℝ E] in
theorem nondegSphereMin_def (U : Finset E) (A : E →ₗ[ℝ] E) (W : Set E) :
    nondegSphereMin U A W = sInf (perceptronLyapunov U A '' (Metric.sphere (0 : E) 1 \ W)) := by
  unfold nondegSphereMin; rfl

omit [FiniteDimensional ℝ E] in
@[simp, grind =] theorem nondegSphereMin_apply (U : Finset E) (A : E →ₗ[ℝ] E) (W : Set E) :
    nondegSphereMin U A W = sInf (perceptronLyapunov U A '' (Metric.sphere (0 : E) 1 \ W)) := by
  unfold nondegSphereMin; rfl

/-- Continuous-time decrease rate `c = μ * (a' / ‖A‖) ^ 2` associated with coercivity modulus `μ`
and sphere minimum `a' = nondegSphereMin U A W`. -/
noncomputable def segmentDecreaseRate (U : Finset E) (A : E →ₗ[ℝ] E) (W : Set E) (μ : ℝ) : ℝ :=
  μ * (nondegSphereMin U A W / ‖A.toContinuousLinearMap‖) ^ 2

theorem segmentDecreaseRate_def (U : Finset E) (A : E →ₗ[ℝ] E) (W : Set E) (μ : ℝ) :
    segmentDecreaseRate U A W μ =
      μ * (nondegSphereMin U A W / ‖A.toContinuousLinearMap‖) ^ 2 := by
  unfold segmentDecreaseRate; rfl

@[simp, grind =] theorem segmentDecreaseRate_apply (U : Finset E) (A : E →ₗ[ℝ] E) (W : Set E)
    (μ : ℝ) :
    segmentDecreaseRate U A W μ =
      μ * (nondegSphereMin U A W / ‖A.toContinuousLinearMap‖) ^ 2 := by
  unfold segmentDecreaseRate; rfl

/-- When `O` is open in `E`, `degenerateDirections U A ⊆ S ∩ O`, and `S ∩ O ≠ S`, the complement
`S \ (S ∩ O)` is compact and nonempty, `nondegSphereMin U A (S ∩ O)` is strictly positive and
lower bounds `H` on `S \ (S ∩ O)`, and `segmentDecreaseRate U A (S ∩ O) μ > 0` for any `μ > 0`. -/
theorem nondegSphereMin_pos {U : Finset E} (hU : U.Nonempty) (hU0 : ∃ u ∈ U, u ≠ 0)
    (h0 : (0 : E) ∈ convexHull ℝ (U : Set E)) {A : E →ₗ[ℝ] E} {μ : ℝ} (hμ : 0 < μ)
    (hcoer : ∀ x : E, μ * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) {O : Set E} (hO : IsOpen O)
    (hN0 : degenerateDirections U A ⊆ Metric.sphere (0 : E) 1 ∩ O)
    (hne : Metric.sphere (0 : E) 1 ∩ O ≠ Metric.sphere (0 : E) 1) :
    let W := Metric.sphere (0 : E) 1 ∩ O
    0 < nondegSphereMin U A W ∧
      0 < segmentDecreaseRate U A W μ ∧
      ∀ θ ∈ Metric.sphere (0 : E) 1 \ W, nondegSphereMin U A W ≤ perceptronLyapunov U A θ := by
  intro W
  have hK_eq : Metric.sphere (0 : E) 1 \ W = Metric.sphere (0 : E) 1 ∩ Oᶜ := by ext x; simp [W]
  have hK_comp : IsCompact (Metric.sphere (0 : E) 1 \ W) :=
    hK_eq ▸ (isCompact_sphere (0 : E) 1).inter_right hO.isClosed_compl
  have hK_ne : (Metric.sphere (0 : E) 1 \ W).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun hemp ↦
      hne (Set.Subset.antisymm inter_subset_left (sdiff_eq_empty.mp hemp))
  obtain ⟨θ₀, hθ₀_mem, hθ₀_eq, hθ₀_min⟩ :=
    hK_comp.exists_sInf_image_eq_and_le hK_ne (continuous_perceptronLyapunov U A).continuousOn
  have ha_pos : 0 < nondegSphereMin U A W := by
    rw [nondegSphereMin_apply, hθ₀_eq]
    exact lt_of_le_of_ne (perceptronLyapunov_nonneg hU h0 A θ₀) fun hzero ↦
      hθ₀_mem.2 (hN0 (mem_degenerateDirections_iff.mpr ⟨hθ₀_mem.1, hzero.symm⟩))
  have hnt : Nontrivial E := by rcases hU0 with ⟨u, _, hu0⟩; exact ⟨⟨u, 0, hu0⟩⟩
  have hA_pos : 0 < ‖A.toContinuousLinearMap‖ :=
    ((isCoerciveLinearMap_iff A).mpr ⟨μ, hμ, hcoer⟩).opNorm_pos
  refine ⟨ha_pos, ?_, fun θ hθ ↦ by rw [nondegSphereMin_apply, hθ₀_eq]; exact hθ₀_min θ hθ⟩
  rw [segmentDecreaseRate_apply]
  exact mul_pos hμ (sq_pos_of_pos (div_pos ha_pos hA_pos))

/-- Discrete segment decrease estimate: along any sequence of `B j`-approximate trajectories with
`R j → ∞`, `B j / R j → 0`, norm bounds `ε * R j ≤ ‖z j k‖ ≤ 2 * R j`, and unit directions outside
`W = S ∩ O` on `[q j, q j + ⌈T * R j⌉₊]`, the normalized Lyapunov decrease
`(H(z j (q j)) - H(z j (q j + ⌊T * R j⌋₊))) / R j` is bounded and has `liminf ≥ c * T`. -/
theorem segment_decrease_liminf {U : Finset E} (hU : U.Nonempty) (hU0 : ∃ u ∈ U, u ≠ 0)
    (h0 : (0 : E) ∈ convexHull ℝ (U : Set E)) {A : E →ₗ[ℝ] E} {μ : ℝ} (hμ : 0 < μ)
    (hcoer : ∀ x : E, μ * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) {O : Set E} (hO : IsOpen O)
    (hN0 : degenerateDirections U A ⊆ Metric.sphere (0 : E) 1 ∩ O)
    (hne : Metric.sphere (0 : E) 1 ∩ O ≠ Metric.sphere (0 : E) 1)
    {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    {R B : ℕ → ℝ} {q : ℕ → ℕ} {z u : ℕ → ℕ → E}
    (hR_pos : ∀ j, 0 < R j) (hR_top : Tendsto R atTop atTop)
    (hBR_zero : Tendsto (fun j ↦ B j / R j) atTop (𝓝 0))
    (happrox : ∀ j, IsApproxTrajectory U A (B j) (z j) (u j))
    (hseg : ∀ j, ∀ k, q j ≤ k → k ≤ q j + ⌈T * R j⌉₊ →
      ε * R j ≤ ‖z j k‖ ∧ ‖z j k‖ ≤ 2 * R j ∧
        unitDirection (z j k) ∉ Metric.sphere (0 : E) 1 ∩ O) :
    let W := Metric.sphere (0 : E) 1 ∩ O
    let c := segmentDecreaseRate U A W μ
    let Δ := fun j ↦
      (perceptronLyapunov U A (z j (q j)) -
        perceptronLyapunov U A (z j (q j + ⌊T * R j⌋₊))) / R j
    (∀ j, |Δ j| ≤ ‖A.toContinuousLinearMap‖ * maxNormFinset U ^ 2 * T) ∧
      IsBoundedUnder (· ≥ ·) atTop Δ ∧
      IsCoboundedUnder (· ≥ ·) atTop Δ ∧
      (∀ δ < c * T, ∀ᶠ j in atTop, δ < Δ j) ∧
      c * T ≤ liminf Δ atTop := by
  intro W c Δ
  obtain ⟨ha_pos, _, ha_le⟩ := nondegSphereMin_pos hU hU0 h0 hμ hcoer hO hN0 hne
  have hnt : Nontrivial E := by rcases hU0 with ⟨u_nz, _, hu0⟩; exact ⟨⟨u_nz, 0, hu0⟩⟩
  have hA_coer : IsCoerciveLinearMap A := (isCoerciveLinearMap_iff A).mpr ⟨μ, hμ, hcoer⟩
  have hA_pos : 0 < ‖A.toContinuousLinearMap‖ := hA_coer.opNorm_pos
  let b_op : ℝ := ‖A.toContinuousLinearMap‖ * maxNormFinset U
  have hb_nonneg : 0 ≤ b_op := mul_nonneg (norm_nonneg _) (maxNormFinset_nonneg U)
  have hΔ_bdd : ∀ j, |Δ j| ≤ ‖A.toContinuousLinearMap‖ * maxNormFinset U ^ 2 * T := fun j ↦ by
    dsimp [Δ]; have hRj := hR_pos j
    rw [abs_div, abs_of_pos hRj, div_le_iff₀ hRj]
    have hH_diff := abs_perceptronLyapunov_sub_le U A (z j (q j)) (z j (q j + ⌊T * R j⌋₊))
    rw [norm_sub_rev] at hH_diff
    have hz_diff := (happrox j).traj.norm_sub_le_mul_maxNormFinset
      (Nat.le_add_right (q j) ⌊T * R j⌋₊)
    rw [show ((q j + ⌊T * R j⌋₊ : ℕ) : ℝ) - (q j : ℝ) = (⌊T * R j⌋₊ : ℝ) by push_cast; ring]
      at hz_diff
    calc
      |perceptronLyapunov U A (z j (q j)) - perceptronLyapunov U A (z j (q j + ⌊T * R j⌋₊))|
          ≤ b_op * ((⌊T * R j⌋₊ : ℝ) * maxNormFinset U) :=
        hH_diff.trans (mul_le_mul_of_nonneg_left hz_diff hb_nonneg)
      _ ≤ b_op * ((T * R j) * maxNormFinset U) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Nat.floor_le (mul_pos hT hRj).le) (maxNormFinset_nonneg U))
        hb_nonneg
      _ = ‖A.toContinuousLinearMap‖ * maxNormFinset U ^ 2 * T * R j := by dsimp [b_op]; ring
  let M_Δ : ℝ := ‖A.toContinuousLinearMap‖ * maxNormFinset U ^ 2 * T
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop Δ :=
    ⟨-M_Δ, eventually_map.mpr (Eventually.of_forall fun j ↦ (abs_le.mp (hΔ_bdd j)).1)⟩
  have hcobdd_ge : IsCoboundedUnder (· ≥ ·) atTop Δ :=
    IsCoboundedUnder.of_frequently_le (a := M_Δ)
      ((Eventually.of_forall fun j ↦ (abs_le.mp (hΔ_bdd j)).2).frequently)
  have hev_gt : ∀ δ < c * T, ∀ᶠ j in atTop, δ < Δ j := by
    intro δ hδ
    by_contra hnot_ev
    obtain ⟨ψ, hψ_mono, hψ_le⟩ := Filter.extraction_of_frequently_atTop
      ((Filter.not_eventually.mp hnot_ev).mono fun _ hj ↦ not_lt.mp hj)
    obtain ⟨⟨χ, γ, hχ_mono, _, hconv⟩, hincl_fn⟩ := compactness_approx_trajectories
      (fun m ↦ hR_pos (ψ m)) (hR_top.comp hψ_mono.tendsto_atTop)
      (hBR_zero.comp hψ_mono.tendsto_atTop) (fun m ↦ happrox (ψ m))
      (fun m k hk1 hk2 ↦ (hseg (ψ m) k hk1 hk2).2.1)
    obtain ⟨hγ_lip, hγ_incl⟩ := hincl_fn χ γ hχ_mono hconv
    let φ : ℕ → ℕ := fun n ↦ ψ (χ n)
    have hRφ_top : Tendsto (fun n ↦ R (φ n)) atTop atTop :=
      hR_top.comp (hψ_mono.comp hχ_mono).tendsto_atTop
    have hconv_φ : TendstoUniformlyOn
        (fun n ↦ normalizedInterp (z (φ n)) (R (φ n)) (q (φ n))) γ atTop (Icc 0 T) := hconv
    have hpoint_avoid :
        ∀ t ∈ Icc 0 T, ε ≤ ‖γ t‖ ∧ unitDirection (γ t) ∈ Metric.sphere (0 : E) 1 \ W := by
      intro t ht
      let kn : ℕ → ℕ := fun n ↦ ⌊(q (φ n) : ℝ) + R (φ n) * t⌋₊
      have hkn_bounds : ∀ n, q (φ n) ≤ kn n ∧ kn n ≤ q (φ n) + ⌈T * R (φ n)⌉₊ := fun n ↦ by
        have hRn := hR_pos (φ n)
        have hs_ge : (q (φ n) : ℝ) ≤ (q (φ n) : ℝ) + R (φ n) * t :=
          by linarith [mul_nonneg hRn.le ht.1]
        have hs_le : (q (φ n) : ℝ) + R (φ n) * t ≤ ((q (φ n) + ⌈T * R (φ n)⌉₊ : ℕ) : ℝ) := by
          push_cast; nlinarith [ht.2, hRn.le, Nat.le_ceil (T * R (φ n))]
        exact ⟨by have h1 := Nat.floor_mono hs_ge; rwa [Nat.floor_natCast] at h1,
          by have h2 := Nat.floor_mono hs_le; rwa [Nat.floor_natCast] at h2⟩
      let wn : ℕ → E := fun n ↦ (R (φ n))⁻¹ • z (φ n) (kn n)
      have hwn_tendsto : Tendsto wn atTop (𝓝 (γ t)) := by
        have hdiff_zero : Tendsto
            (fun n ↦ wn n - normalizedInterp (z (φ n)) (R (φ n)) (q (φ n)) t) atTop (𝓝 0) := by
          refine squeeze_zero_norm (a := fun n ↦ maxNormFinset U * (R (φ n))⁻¹) (fun n ↦ ?_)
            (by simpa using (tendsto_inv_atTop_zero.comp hRφ_top).const_mul (maxNormFinset U))
          have hRn := hR_pos (φ n)
          dsimp [wn]
          rw [normalizedInterp_apply, ← interpTrajectory_natCast (z (φ n)) (kn n), ← smul_sub,
            norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRn)]
          have hs_nonneg : 0 ≤ (q (φ n) : ℝ) + R (φ n) * t :=
            add_nonneg (Nat.cast_nonneg _) (mul_nonneg hRn.le ht.1)
          have hlip_n := norm_interpTrajectory_sub_le (happrox (φ n)).traj
            (kn n : ℝ) ((q (φ n) : ℝ) + R (φ n) * t)
          have habs_le : |(kn n : ℝ) - ((q (φ n) : ℝ) + R (φ n) * t)| ≤ 1 := by
            rw [abs_le]; dsimp [kn]
            exact ⟨by linarith [Nat.lt_floor_add_one ((q (φ n) : ℝ) + R (φ n) * t)],
              by linarith [Nat.floor_le hs_nonneg]⟩
          exact (mul_le_mul_of_nonneg_left
            (hlip_n.trans (mul_le_mul_of_nonneg_left habs_le (maxNormFinset_nonneg U)))
            (inv_nonneg.mpr hRn.le)).trans_eq (by ring)
        simpa using hdiff_zero.add (hconv_φ.tendsto_at ht)
      have hwn_norm_ge : ∀ n, ε ≤ ‖wn n‖ := fun n ↦ by
        have hRn := hR_pos (φ n)
        dsimp [wn]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRn)]
        exact (le_inv_mul_iff₀ hRn).mpr
          (by linarith [(hseg (φ n) (kn n) (hkn_bounds n).1 (hkn_bounds n).2).1])
      have hγ_norm_ge : ε ≤ ‖γ t‖ :=
        ge_of_tendsto hwn_tendsto.norm (Eventually.of_forall hwn_norm_ge)
      have hγ_ne_zero : γ t ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hε hγ_norm_ge)
      have hwn_dir_mem : ∀ n, unitDirection (wn n) ∈ Metric.sphere (0 : E) 1 \ W := fun n ↦ by
        have hRn := hR_pos (φ n)
        have hz_ne : z (φ n) (kn n) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hε hRn)
          (hseg (φ n) (kn n) (hkn_bounds n).1 (hkn_bounds n).2).1)
        have hdir_eq : unitDirection (wn n) = unitDirection (z (φ n) (kn n)) := by
          dsimp [wn]; rw [unitDirection_apply, unitDirection_apply, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hRn), mul_inv, inv_inv, smul_smul]
          congr 1; field_simp [hRn.ne', norm_ne_zero_iff.mpr hz_ne]
        rw [hdir_eq]
        exact ⟨unitDirection_mem_sphere hz_ne,
          (hseg (φ n) (kn n) (hkn_bounds n).1 (hkn_bounds n).2).2.2⟩
      have hdir_lim : Tendsto (fun n ↦ unitDirection (wn n)) atTop (𝓝 (unitDirection (γ t))) := by
        simpa [unitDirection_apply] using
          (hwn_tendsto.norm.inv₀ (norm_ne_zero_iff.mpr hγ_ne_zero)).smul hwn_tendsto
      have hK_closed : IsClosed (Metric.sphere (0 : E) 1 \ W) := by
        rw [show Metric.sphere (0 : E) 1 \ W = Metric.sphere (0 : E) 1 ∩ Oᶜ by ext x; simp [W]]
        exact Metric.isClosed_sphere.inter hO.isClosed_compl
      exact ⟨hγ_norm_ge, hK_closed.mem_of_tendsto hdir_lim (Eventually.of_forall hwn_dir_mem)⟩
    have ENV := ae_deriv_perceptronLyapunov_comp hU hγ_lip hγ_incl
    have hHγ_deriv_le := ENV.2.2 μ hcoer
    have hae_le_neg_c : ∀ᵐ t ∂volume.restrict (Icc 0 T),
        deriv (perceptronLyapunov U A ∘ γ) t ≤ -c := by
      rw [ae_restrict_iff' measurableSet_Icc] at hγ_incl hHγ_deriv_le ⊢
      filter_upwards [hγ_incl, hHγ_deriv_le] with t ht_in ht_le ht_Icc
      obtain ⟨hnorm_ge, hdir_mem⟩ := hpoint_avoid t ht_Icc
      have hd_ge : nondegSphereMin U A W / ‖A.toContinuousLinearMap‖ ≤ ‖deriv γ t‖ :=
        (div_le_div_of_nonneg_right (ha_le _ hdir_mem) hA_pos.le).trans
          (norm_mem_convexHull_minimizingUpdates_ge hU h0 hA_coer.ne_zero
            (norm_pos_iff.mp (lt_of_lt_of_le hε hnorm_ge)) (ht_in ht_Icc))
      have hmul_ge : c ≤ μ * ‖deriv γ t‖ ^ 2 := by
        dsimp [c]; rw [segmentDecreaseRate_apply]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg ha_pos.le hA_pos.le) hd_ge 2) hμ.le
      linarith [ht_le ht_Icc]
    have hftc_dec := sub_le_neg_mul_of_lipschitzOnWith_Icc_of_ae_deriv_le ENV.1 hae_le_neg_c
      ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le
    have hcont_dec : c * T ≤ perceptronLyapunov U A (γ 0) - perceptronLyapunov U A (γ T) := by
      dsimp [Function.comp_def] at hftc_dec; linarith
    have hH0_lim : Tendsto
        (fun n ↦ perceptronLyapunov U A (z (φ n) (q (φ n))) / R (φ n)) atTop
        (𝓝 (perceptronLyapunov U A (γ 0))) :=
      ((continuous_perceptronLyapunov U A).continuousAt.tendsto.comp
        (hconv_φ.tendsto_at ⟨le_rfl, hT.le⟩)).congr fun n ↦ by
          dsimp [Function.comp_def]
          rw [normalizedInterp_zero, perceptronLyapunov_smul_of_nonneg U A
            (inv_nonneg.mpr (hR_pos (φ n)).le), div_eq_inv_mul]
    have hHT_lim : Tendsto
        (fun n ↦ perceptronLyapunov U A (z (φ n) (q (φ n) + ⌊T * R (φ n)⌋₊)) / R (φ n)) atTop
        (𝓝 (perceptronLyapunov U A (γ T))) := by
      have hlimT : Tendsto
          (fun n ↦ perceptronLyapunov U A (normalizedInterp (z (φ n)) (R (φ n)) (q (φ n)) T))
          atTop (𝓝 (perceptronLyapunov U A (γ T))) :=
        (continuous_perceptronLyapunov U A).continuousAt.tendsto.comp
          (hconv_φ.tendsto_at ⟨hT.le, le_rfl⟩)
      have herr_zero : Tendsto (fun n ↦
          perceptronLyapunov U A (z (φ n) (q (φ n) + ⌊T * R (φ n)⌋₊)) / R (φ n) -
            perceptronLyapunov U A (normalizedInterp (z (φ n)) (R (φ n)) (q (φ n)) T))
          atTop (𝓝 0) := by
        have hzero_rhs : Tendsto (fun n ↦ (b_op * maxNormFinset U) * (R (φ n))⁻¹)
            atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp hRφ_top).const_mul (b_op * maxNormFinset U)
        refine squeeze_zero_norm (fun n ↦ ?_) hzero_rhs
        have hRn := hR_pos (φ n)
        let tn : ℝ := (⌊T * R (φ n)⌋₊ : ℝ) / R (φ n)
        have hendpoint_eq : perceptronLyapunov U A (z (φ n) (q (φ n) + ⌊T * R (φ n)⌋₊)) /
            R (φ n) = perceptronLyapunov U A
              (normalizedInterp (z (φ n)) (R (φ n)) (q (φ n)) tn) := by
          rw [normalizedInterp_apply, show (q (φ n) : ℝ) + R (φ n) * tn =
              ((q (φ n) + ⌊T * R (φ n)⌋₊ : ℕ) : ℝ) by
              dsimp [tn]; rw [mul_div_cancel₀ _ hRn.ne']; push_cast; ring,
            interpTrajectory_natCast,
            perceptronLyapunov_smul_of_nonneg U A (inv_nonneg.mpr hRn.le), div_eq_inv_mul]
        rw [hendpoint_eq, Real.norm_eq_abs]
        have hH_lip_n := abs_perceptronLyapunov_sub_le U A
          (normalizedInterp (z (φ n)) (R (φ n)) (q (φ n)) tn)
          (normalizedInterp (z (φ n)) (R (φ n)) (q (φ n)) T)
        have hz_lip_n := ((happrox (φ n)).traj.lipschitzWith_normalizedInterp hRn
          (q (φ n))).dist_le_mul tn T
        rw [dist_eq_norm, Real.dist_eq] at hz_lip_n
        have htn_diff : |tn - T| ≤ (R (φ n))⁻¹ := by
          have hfl1 : 0 ≤ T * R (φ n) - (⌊T * R (φ n)⌋₊ : ℝ) :=
            sub_nonneg.mpr (Nat.floor_le (mul_pos hT hRn).le)
          have hfl2 : T * R (φ n) - (⌊T * R (φ n)⌋₊ : ℝ) ≤ 1 :=
            by linarith [Nat.lt_floor_add_one (T * R (φ n))]
          rw [abs_sub_comm, show T - tn = (T * R (φ n) - (⌊T * R (φ n)⌋₊ : ℝ)) * (R (φ n))⁻¹ by
            dsimp [tn]; field_simp [hRn.ne'],
            abs_of_nonneg (mul_nonneg hfl1 (inv_nonneg.mpr hRn.le))]
          simpa using mul_le_mul_of_nonneg_right hfl2 (inv_nonneg.mpr hRn.le)
        calc
          |perceptronLyapunov U A (normalizedInterp (z (φ n)) (R (φ n)) (q (φ n)) tn) -
              perceptronLyapunov U A (normalizedInterp (z (φ n)) (R (φ n)) (q (φ n)) T)|
              ≤ b_op * (maxNormFinset U * |tn - T|) :=
            hH_lip_n.trans (mul_le_mul_of_nonneg_left hz_lip_n hb_nonneg)
          _ ≤ b_op * (maxNormFinset U * (R (φ n))⁻¹) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left htn_diff (maxNormFinset_nonneg U)) hb_nonneg
          _ = (b_op * maxNormFinset U) * (R (φ n))⁻¹ := by ring
      have hadd := herr_zero.add hlimT
      rw [zero_add] at hadd
      exact hadd.congr fun _ ↦ sub_add_cancel _ _
    have hΔ_lim : Tendsto (fun n ↦ Δ (φ n)) atTop
        (𝓝 (perceptronLyapunov U A (γ 0) - perceptronLyapunov U A (γ T))) :=
      (hH0_lim.sub hHT_lim).congr fun _ ↦ by dsimp [Δ]; ring
    linarith [le_of_tendsto hΔ_lim (Eventually.of_forall fun n ↦ hψ_le (χ n))]
  exact ⟨hΔ_bdd, hbdd_ge, hcobdd_ge, hev_gt, (le_liminf_iff hcobdd_ge hbdd_ge).mpr hev_gt⟩

end DiscreteSegmentDecrease

end Papers.arxiv_2609_18342
