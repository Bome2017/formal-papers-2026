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

public import Papers.arxiv_2601_13291.GreensHmmKernel
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Base Construction of the General-Period Green's Kernel $H_{0,M}$ for $m = 0$

Constructs the zero-mean periodic base kernel `periodicBaseGreen`, the cell-weighted tilted
periodic kernel `periodicTiltedGreen`, the cell integrals `cellZeroInt`, the coupling matrix
`greensMatrixZero`, and the explicit general-period Green's kernel `greensHmmZeroGeneral` for
Problem `(tot1)` with `m = 0`, `M ≠ 0`, and arbitrary `T > 0`, and verifies equivalence with
`greensHmmZeroSmall` when `T ∈ (0, 1]` under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval Matrix

namespace Papers.arxiv_2601_13291

/-! ### Section 1: Zero-mean periodic base kernel `periodicBaseGreen` -/

/-- Zero-mean periodic Green's kernel `K₀(t, s) = T / 12 - (|t - s| - T)² / (4 T)` for
`v'' = σ - (1 / (2 T)) ∫_{-T}^T σ` with `2T`-periodic boundary conditions. -/
def periodicBaseGreen (T t s : ℝ) : ℝ :=
  T / 12 - (|t - s| - T) ^ 2 / (4 * T)

/-- Definitional unfolding of `periodicBaseGreen`. -/
theorem periodicBaseGreen_def (T t s : ℝ) :
    periodicBaseGreen T t s = T / 12 - (|t - s| - T) ^ 2 / (4 * T) := by
  rw [periodicBaseGreen]

/-- Symmetry `K₀(t, s) = K₀(s, t)` of the periodic base kernel. -/
theorem periodicBaseGreen_symm (T t s : ℝ) :
    periodicBaseGreen T t s = periodicBaseGreen T s t := by
  rw [periodicBaseGreen_def, periodicBaseGreen_def, abs_sub_comm t s]

/-- Reflection symmetry `K₀(-t, -s) = K₀(t, s)` of the periodic base kernel. -/
theorem periodicBaseGreen_neg_neg (T t s : ℝ) :
    periodicBaseGreen T (-t) (-s) = periodicBaseGreen T t s := by
  rw [periodicBaseGreen_def, periodicBaseGreen_def, show -t - -s = -(t - s) by ring, abs_neg]

/-- Joint continuity of `periodicBaseGreen T` on `ℝ × ℝ`. -/
theorem periodicBaseGreen_continuous (T : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ periodicBaseGreen T p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ periodicBaseGreen T p.1 p.2) =
      fun p ↦ T / 12 - (|p.1 - p.2| - T) ^ 2 / (4 * T) :=
    funext fun p ↦ periodicBaseGreen_def T p.1 p.2
  rw [h]; fun_prop

private lemma continuous_periodicBaseGreen_left (T a : ℝ) :
    Continuous (fun s ↦ periodicBaseGreen T a s) :=
  (periodicBaseGreen_continuous T).comp (continuous_const.prodMk continuous_id)

/-- Endpoint `t`-periodicity `K₀(T, s) = K₀(-T, s)` for `s ∈ [-T, T]`. -/
theorem periodicBaseGreen_periodic_t {T s : ℝ} (hs : s ∈ symInterval T) :
    periodicBaseGreen T T s = periodicBaseGreen T (-T) s := by
  rw [mem_symInterval_iff] at hs
  rw [periodicBaseGreen_def, periodicBaseGreen_def,
    abs_of_nonneg (by linarith [hs.2]), abs_of_nonpos (by linarith [hs.1])]
  have h1 : (T - s - T) ^ 2 = s ^ 2 := by ring
  have h2 : (-(-T - s) - T) ^ 2 = s ^ 2 := by ring
  rw [h1, h2]

/-- Endpoint `s`-periodicity `K₀(t, T) = K₀(t, -T)` for `t ∈ [-T, T]`. -/
theorem periodicBaseGreen_periodic_s {T t : ℝ} (ht : t ∈ symInterval T) :
    periodicBaseGreen T t T = periodicBaseGreen T t (-T) := by
  rw [periodicBaseGreen_symm T t T, periodicBaseGreen_symm T t (-T)]
  exact periodicBaseGreen_periodic_t ht

/-- Zero-mean property `∫_{-T}^T K₀(t, s) ds = 0` for all `t ∈ [-T, T]`. -/
theorem integral_periodicBaseGreen_eq_zero {T : ℝ} (hT : 0 < T) {t : ℝ}
    (ht : t ∈ symInterval T) :
    (∫ s in (-T)..T, periodicBaseGreen T t s) = 0 := by
  rw [mem_symInterval_iff] at ht
  have hi1 : IntervalIntegrable (fun s ↦ periodicBaseGreen T t s) volume (-T) t :=
    (continuous_periodicBaseGreen_left T t).intervalIntegrable (-T) t
  have hi2 : IntervalIntegrable (fun s ↦ periodicBaseGreen T t s) volume t T :=
    (continuous_periodicBaseGreen_left T t).intervalIntegrable t T
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hF1 : ∀ s ∈ uIcc (-T) t,
      HasDerivAt (fun x : ℝ ↦ (T / 12) * x + (t - x - T) ^ 3 / (12 * T))
        (periodicBaseGreen T t s) s := by
    intro s hs; rw [uIcc_of_le ht.1] at hs
    rw [periodicBaseGreen_def, abs_of_nonneg (by linarith [hs.2])]
    have hlin : HasDerivAt (fun x : ℝ ↦ t - x - T) (-1) s := by
      simpa using ((hasDerivAt_id s).const_sub t).sub_const T
    have h1 : HasDerivAt (fun x : ℝ ↦ (T / 12) * x) (T / 12) s := by
      simpa using (hasDerivAt_id s).const_mul (T / 12)
    convert h1.add ((hlin.pow 3).div_const (12 * T)) using 1; field_simp [hT.ne']; ring
  have hF2 : ∀ s ∈ uIcc t T,
      HasDerivAt (fun x : ℝ ↦ (T / 12) * x - (x - t - T) ^ 3 / (12 * T))
        (periodicBaseGreen T t s) s := by
    intro s hs; rw [uIcc_of_le ht.2] at hs
    rw [periodicBaseGreen_def, abs_of_nonpos (by linarith [hs.1])]
    have hlin : HasDerivAt (fun x : ℝ ↦ x - t - T) 1 s := by
      simpa using ((hasDerivAt_id s).sub_const t).sub_const T
    have h1 : HasDerivAt (fun x : ℝ ↦ (T / 12) * x) (T / 12) s := by
      simpa using (hasDerivAt_id s).const_mul (T / 12)
    convert h1.sub ((hlin.pow 3).div_const (12 * T)) using 1; field_simp [hT.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF1 hi1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF2 hi2]
  field_simp [hT.ne']; ring

/-- Derivative `∂_t K₀(t, s)` of the periodic base kernel away from the diagonal `t = s`. -/
def baseGreenDerivT (T t s : ℝ) : ℝ :=
  if s < t then -(t - s - T) / (2 * T) else (s - t - T) / (2 * T)

/-- Definitional unfolding of `baseGreenDerivT`. -/
theorem baseGreenDerivT_def (T t s : ℝ) :
    baseGreenDerivT T t s =
      if s < t then -(t - s - T) / (2 * T) else (s - t - T) / (2 * T) := by
  rw [baseGreenDerivT]

private lemma baseGreenDerivT_eq_piecewise {T : ℝ} (hT : 0 < T) (t s : ℝ) :
    baseGreenDerivT T t s =
      (if s < t then (1 : ℝ) else 0) - 1 / 2 - t / (2 * T) + s / (2 * T) := by
  dsimp only [baseGreenDerivT]; split_ifs <;> (field_simp [hT.ne']; ring)

/-- Differentiability of `x ↦ periodicBaseGreen T x s` away from `x = s`. -/
theorem periodicBaseGreen_hasDerivAt_t {T : ℝ} (hT : 0 < T) {t s : ℝ} (hts : t ≠ s) :
    HasDerivAt (fun x ↦ periodicBaseGreen T x s) (baseGreenDerivT T t s) t := by
  rcases lt_or_gt_of_ne hts with hlt | hgt
  · have hlin : HasDerivAt (fun x : ℝ ↦ s - x - T) (-1) t := by
      simpa using ((hasDerivAt_id t).const_sub s).sub_const T
    have hd : HasDerivAt (fun x : ℝ ↦ T / 12 - (s - x - T) ^ 2 / (4 * T))
        ((s - t - T) / (2 * T)) t := by
      convert (hasDerivAt_const t (T / 12)).sub ((hlin.pow 2).div_const (4 * T)) using 1
      field_simp [hT.ne']; ring
    rw [baseGreenDerivT_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlt.le)]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with x hx
    rw [periodicBaseGreen_def, abs_of_nonpos (by linarith [mem_Iio.mp hx])]; ring_nf
  · have hlin : HasDerivAt (fun x : ℝ ↦ x - s - T) 1 t := by
      simpa using ((hasDerivAt_id t).sub_const s).sub_const T
    have hd : HasDerivAt (fun x : ℝ ↦ T / 12 - (x - s - T) ^ 2 / (4 * T))
        (-(t - s - T) / (2 * T)) t := by
      convert (hasDerivAt_const t (T / 12)).sub ((hlin.pow 2).div_const (4 * T)) using 1
      field_simp [hT.ne']; ring
    rw [baseGreenDerivT_def, ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with x hx
    rw [periodicBaseGreen_def, abs_of_nonneg (by linarith [mem_Ioi.mp hx])]

/-- Formula for `deriv (fun x ↦ periodicBaseGreen T x s) t` away from `t = s`. -/
theorem periodicBaseGreen_deriv_t_eq {T : ℝ} (hT : 0 < T) {t s : ℝ} (hts : t ≠ s) :
    deriv (fun x ↦ periodicBaseGreen T x s) t = baseGreenDerivT T t s :=
  (periodicBaseGreen_hasDerivAt_t hT hts).deriv

private lemma periodicBaseGreen_secondDeriv_t {T : ℝ} (hT : 0 < T) {t s : ℝ} (hts : t ≠ s) :
    HasDerivAt (fun τ ↦ deriv (fun x ↦ periodicBaseGreen T x s) τ) (-1 / (2 * T)) t := by
  rcases lt_or_gt_of_ne hts with hlt | hgt
  · have hd : HasDerivAt (fun τ : ℝ ↦ (s - τ - T) / (2 * T)) (-1 / (2 * T)) t :=
      (((hasDerivAt_id t).const_sub s).sub_const T).div_const (2 * T)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with τ hτ
    have hτ' : τ < s := mem_Iio.mp hτ
    rw [periodicBaseGreen_deriv_t_eq hT hτ'.ne, baseGreenDerivT_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hτ'.le)]
  · have hd : HasDerivAt (fun τ : ℝ ↦ -(τ - s - T) / (2 * T)) (-1 / (2 * T)) t :=
      ((((hasDerivAt_id t).sub_const s).sub_const T).neg).div_const (2 * T)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with τ hτ
    have hτ' : s < τ := mem_Ioi.mp hτ
    rw [periodicBaseGreen_deriv_t_eq hT hτ'.ne', baseGreenDerivT_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hτ' h]

/-- Differentiability of `y ↦ periodicBaseGreen T t y` away from `y = t`. -/
theorem periodicBaseGreen_hasDerivAt_s {T : ℝ} (hT : 0 < T) {t s : ℝ} (hst : s ≠ t) :
    HasDerivAt (fun y ↦ periodicBaseGreen T t y) (baseGreenDerivT T s t) s := by
  have hfun : (fun y ↦ periodicBaseGreen T t y) = fun y ↦ periodicBaseGreen T y t :=
    funext fun y ↦ periodicBaseGreen_symm T t y
  rw [hfun]; exact periodicBaseGreen_hasDerivAt_t hT hst

/-- Formula for `deriv (fun y ↦ periodicBaseGreen T t y) s` away from `s = t`. -/
theorem periodicBaseGreen_deriv_s_eq {T : ℝ} (hT : 0 < T) {t s : ℝ} (hst : s ≠ t) :
    deriv (fun y ↦ periodicBaseGreen T t y) s = baseGreenDerivT T s t :=
  (periodicBaseGreen_hasDerivAt_s hT hst).deriv

/-- Continuity of `t ↦ baseGreenDerivT T t s` away from `t = s`. -/
theorem baseGreenDerivT_continuousAt {T : ℝ} {t₀ s : ℝ} (hts : t₀ ≠ s) :
    ContinuousAt (fun t ↦ baseGreenDerivT T t s) t₀ := by
  rcases lt_or_gt_of_ne hts with hlt | hgt
  · refine (by fun_prop : Continuous fun t : ℝ ↦ (s - t - T) / (2 * T)).continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds hlt] with t ht
    rw [baseGreenDerivT_def]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (mem_Iio.mp ht).le)).symm
  · refine (by fun_prop : Continuous fun t : ℝ ↦ -(t - s - T) / (2 * T)).continuousAt.congr ?_
    filter_upwards [Ioi_mem_nhds hgt] with t ht
    rw [baseGreenDerivT_def]
    exact (ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp ht) h).symm

/-- Left lateral limit `∂_t K₀(t⁻, t) = -1 / 2`. -/
theorem periodicBaseGreen_deriv_t_tendsto_left {T : ℝ} (hT : 0 < T) (t : ℝ) :
    Tendsto (fun τ ↦ deriv (fun x ↦ periodicBaseGreen T x t) τ) (𝓝[<] t) (𝓝 (-1 / 2)) := by
  have hc : Continuous (fun τ : ℝ ↦ (t - τ - T) / (2 * T)) := by fun_prop
  have hval : (t - t - T) / (2 * T) = -1 / 2 := by field_simp [hT.ne']; ring
  refine (hval ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  rw [periodicBaseGreen_deriv_t_eq hT (mem_Iio.mp hτ).ne, baseGreenDerivT_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (mem_Iio.mp hτ).le)]

/-- Right lateral limit `∂_t K₀(t⁺, t) = 1 / 2`. -/
theorem periodicBaseGreen_deriv_t_tendsto_right {T : ℝ} (hT : 0 < T) (t : ℝ) :
    Tendsto (fun τ ↦ deriv (fun x ↦ periodicBaseGreen T x t) τ) (𝓝[>] t) (𝓝 (1 / 2)) := by
  have hc : Continuous (fun τ : ℝ ↦ -(τ - t - T) / (2 * T)) := by fun_prop
  have hval : -(t - t - T) / (2 * T) = 1 / 2 := by field_simp [hT.ne']; ring
  refine (hval ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  rw [periodicBaseGreen_deriv_t_eq hT (mem_Ioi.mp hτ).ne', baseGreenDerivT_def,
    ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp hτ) h]

/-- Endpoint lateral limits `∂_t K₀(T⁻, T) = -1 / 2` and `∂_t K₀((-T)⁺, T) = 1 / 2`. -/
theorem periodicBaseGreen_deriv_t_endpoint_tendsto {T : ℝ} (hT : 0 < T) :
    Tendsto (fun τ ↦ deriv (fun x ↦ periodicBaseGreen T x T) τ) (𝓝[<] T) (𝓝 (-1 / 2)) ∧
      Tendsto (fun τ ↦ deriv (fun x ↦ periodicBaseGreen T x T) τ) (𝓝[>] (-T)) (𝓝 (1 / 2)) := by
  have hc : Continuous (fun τ : ℝ ↦ -τ / (2 * T)) := by fun_prop
  have hT_val : -T / (2 * T) = -1 / 2 := by field_simp [hT.ne']
  have hnegT_val : -(-T) / (2 * T) = 1 / 2 := by field_simp [hT.ne']
  refine ⟨?_, ?_⟩
  · refine (hT_val ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [periodicBaseGreen_deriv_t_eq hT (mem_Iio.mp hτ).ne, baseGreenDerivT_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (mem_Iio.mp hτ).le)]; ring
  · refine (hnegT_val ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (-T : ℝ) < T)] with τ hτ
    rw [periodicBaseGreen_deriv_t_eq hT hτ.2.ne, baseGreenDerivT_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hτ.2.le)]; ring

/-- Derivative `t`-periodicity `∂_t K₀(T, s) = ∂_t K₀(-T, s)` for `s ∈ (-T, T)`. -/
theorem periodicBaseGreen_deriv_t_periodic {T : ℝ} (hT : 0 < T) {s : ℝ}
    (hs : s ∈ Ioo (-T) T) :
    deriv (fun x ↦ periodicBaseGreen T x s) T = deriv (fun x ↦ periodicBaseGreen T x s) (-T) := by
  rw [periodicBaseGreen_deriv_t_eq hT hs.2.ne', periodicBaseGreen_deriv_t_eq hT hs.1.ne,
    baseGreenDerivT_def, baseGreenDerivT_def,
    ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.1.le)]; ring

/-- Derivative `s`-periodicity `∂_s K₀(t, T) = ∂_s K₀(t, -T)` for `t ∈ (-T, T)`. -/
theorem periodicBaseGreen_deriv_s_periodic {T : ℝ} (hT : 0 < T) {t : ℝ}
    (ht : t ∈ Ioo (-T) T) :
    deriv (fun y ↦ periodicBaseGreen T t y) T = deriv (fun y ↦ periodicBaseGreen T t y) (-T) := by
  rw [periodicBaseGreen_deriv_s_eq hT ht.2.ne', periodicBaseGreen_deriv_s_eq hT ht.1.ne,
    baseGreenDerivT_def, baseGreenDerivT_def,
    ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht.1.le)]; ring

/-- Finite sum of interval-integrable real functions is interval-integrable. -/
theorem intervalIntegrable_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Interval integral commutes with finite sums. -/
theorem finset_sum_intervalIntegral {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h2 := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum_zero s h2), ih h2]

private lemma baseGreenDerivT_bound {T : ℝ} (hT : 0 < T) (a b c d : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc a b, ∀ s ∈ Icc c d, ‖baseGreenDerivT T r s‖ ≤ C := by
  refine ⟨(max |a| |b| + max |c| |d| + T) / (2 * T), by positivity, fun r hr s hs ↦ ?_⟩
  have hr' : |r| ≤ max |a| |b| := abs_le.mpr
    ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hr.1],
     by linarith [le_abs_self b, le_max_right |a| |b|, hr.2]⟩
  have hs' : |s| ≤ max |c| |d| := abs_le.mpr
    ⟨by linarith [neg_abs_le c, le_max_left |c| |d|, hs.1],
     by linarith [le_abs_self d, le_max_right |c| |d|, hs.2]⟩
  rw [Real.norm_eq_abs, baseGreenDerivT_def]
  split_ifs <;> rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * T)]
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc |-(r - s - T)| = |(r - s) + (-T)| := by rw [abs_neg]; ring_nf
      _ ≤ |r - s| + |-T| := abs_add_le _ _
      _ ≤ (|r| + |s|) + T := by rw [abs_neg, abs_of_pos hT]; linarith [abs_sub r s]
      _ ≤ max |a| |b| + max |c| |d| + T := by linarith
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc |s - r - T| = |(s - r) + (-T)| := by ring_nf
      _ ≤ |s - r| + |-T| := abs_add_le _ _
      _ ≤ (|s| + |r|) + T := by rw [abs_neg, abs_of_pos hT]; linarith [abs_sub s r]
      _ ≤ max |a| |b| + max |c| |d| + T := by linarith

/-- Continuity of `t ↦ ∫_{-T}^T baseGreenDerivT T t s * σ s ds` for `σ ∈ L¹([-T, T])`. -/
theorem continuous_integral_baseGreenDerivT_mul {T : ℝ} (hT : 0 < T)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T)) :
    Continuous (fun t ↦ ∫ s in (-T)..T, baseGreenDerivT T t s * σ s) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  obtain ⟨C, _, hC⟩ := baseGreenDerivT_bound hT (t₀ - 1) (t₀ + 1) (-T) T
  have hσ_int : IntervalIntegrable σ volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]; exact hσ
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun s ↦ C * ‖σ s‖) ?_ ?_ (hσ_int.norm.const_mul C) ?_
  · refine Eventually.of_forall fun t ↦ ?_
    rw [uIoc_of_le (by linarith)]
    simp_rw [baseGreenDerivT_def]
    exact (Measurable.ite measurableSet_Iio (by fun_prop)
      (by fun_prop)).aestronglyMeasurable.mul hσ_int.1.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)]
      with t ht
    refine Eventually.of_forall fun s hs ↦ ?_
    rw [uIoc_of_le (by linarith)] at hs
    have hbd := hC t ⟨ht.1.le, ht.2.le⟩ s ⟨hs.1.le, hs.2⟩
    rw [Real.norm_eq_abs] at hbd ⊢; rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
  · have hne : ∀ᵐ s ∂volume, s ≠ t₀ := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne] with s hst _
    exact (baseGreenDerivT_continuousAt hst.symm).mul continuousAt_const

private lemma intervalIntegral_baseGreenDerivT {T : ℝ} (hT : 0 < T) (a b s : ℝ) :
    (∫ r in a..b, baseGreenDerivT T r s) = periodicBaseGreen T b s - periodicBaseGreen T a s := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this b a (le_of_not_ge hab), neg_sub]
  let G : ℝ → ℝ := fun r ↦ periodicBaseGreen T r s
  have hG_cont : Continuous G :=
    (periodicBaseGreen_continuous T).comp (continuous_id.prodMk continuous_const)
  have hG_deriv : ∀ r : ℝ, r ≠ s → HasDerivAt G (baseGreenDerivT T r s) r :=
    fun r hrs ↦ periodicBaseGreen_hasDerivAt_t hT hrs
  have hint_sub : ∀ x y : ℝ, x ≤ y →
      IntervalIntegrable (fun r ↦ baseGreenDerivT T r s) volume x y := fun x y hxy ↦ by
    obtain ⟨C, _, hC⟩ := baseGreenDerivT_bound hT x y s s
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
    simp_rw [baseGreenDerivT_def]
    refine IntegrableOn.of_bound measure_Ioc_lt_top (Measurable.ite measurableSet_Ioi
      (by fun_prop) (by fun_prop)).aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hC r (Ioc_subset_Icc_self hr) s ⟨le_rfl, le_rfl⟩
  by_cases hs : s ∈ Ioo a b
  · have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le hG_cont.continuousOn
      (fun r hr ↦ hG_deriv r hr.2.ne) (hint_sub a s hs.1.le)
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2.le hG_cont.continuousOn
      (fun r hr ↦ hG_deriv r hr.1.ne') (hint_sub s b hs.2.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_sub a s hs.1.le)
      (hint_sub s b hs.2.le), h1, h2]; ring
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hG_cont.continuousOn
      (fun r hr ↦ hG_deriv r (fun h ↦ hs (h ▸ hr))) (hint_sub a b hab)

private lemma integral_periodicBaseGreen_mul_hasDerivAt {T : ℝ} (hT : 0 < T)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T)) (t : ℝ) :
    HasDerivAt (fun x ↦ ∫ s in (-T)..T, periodicBaseGreen T x s * σ s)
      (∫ s in (-T)..T, baseGreenDerivT T t s * σ s) t := by
  let v : ℝ → ℝ := fun x ↦ ∫ s in (-T)..T, periodicBaseGreen T x s * σ s
  let w : ℝ → ℝ := fun r ↦ ∫ s in (-T)..T, baseGreenDerivT T r s * σ s
  have hw_cont : Continuous w := continuous_integral_baseGreenDerivT_mul hT hσ
  have hσ_int : IntervalIntegrable σ volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]; exact hσ
  have hint_fn : ∀ x : ℝ, IntervalIntegrable (fun s ↦ periodicBaseGreen T x s * σ s)
      volume (-T) T :=
    fun x ↦ hσ_int.continuousOn_mul (continuous_periodicBaseGreen_left T x).continuousOn
  have hfun : v = fun x ↦ v 0 + ∫ r in (0 : ℝ)..x, w r := by
    ext x
    have hsub : v x - v 0 = ∫ r in (0 : ℝ)..x, w r := by
      dsimp only [v, w]
      rw [← intervalIntegral.integral_sub (hint_fn x) (hint_fn 0)]
      have hsub_s : ∀ s : ℝ, periodicBaseGreen T x s * σ s - periodicBaseGreen T 0 s * σ s =
          ∫ r in (0 : ℝ)..x, baseGreenDerivT T r s * σ s := fun s ↦ by
        rw [← sub_mul, ← intervalIntegral_baseGreenDerivT hT 0 x s,
          ← intervalIntegral.integral_mul_const]
      simp_rw [hsub_s]
      obtain ⟨C, _, hC⟩ := baseGreenDerivT_bound hT (min 0 x) (max 0 x) (-T) T
      have hprod : IntegrableOn (Function.uncurry (fun r s ↦ baseGreenDerivT T r s * σ s))
          (uIoc 0 x ×ˢ uIoc (-T) T) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        have hσ_uIoc : IntegrableOn σ (uIoc (-T) T) := by
          rw [uIoc_of_le (by linarith)]
          exact hσ.mono_set (by rw [symInterval_def]; exact Ioc_subset_Icc_self)
        have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) x)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
        have hmeas_b : Measurable (Function.uncurry (fun r s ↦ baseGreenDerivT T r s)) := by
          rw [show Function.uncurry (fun r s ↦ baseGreenDerivT T r s) =
              fun p : ℝ × ℝ ↦ if p.2 < p.1 then -(p.1 - p.2 - T) / (2 * T)
                else (p.2 - p.1 - T) / (2 * T) from
            funext fun p ↦ baseGreenDerivT_def T p.1 p.2]
          exact Measurable.ite (isOpen_lt continuous_snd continuous_fst).measurableSet
            (by fun_prop) (by fun_prop)
        refine ((hσ_uIoc.norm.const_mul C).comp_snd _).mono'
          (hmeas_b.aestronglyMeasurable.mul hσ_uIoc.aestronglyMeasurable.comp_snd) ?_
        have hmem_prod :
            ∀ᵐ p ∂((volume.restrict (uIoc (0 : ℝ) x)).prod (volume.restrict (uIoc (-T) T))),
              p ∈ uIoc (0 : ℝ) x ×ˢ uIoc (-T) T := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          exact ae_restrict_mem (measurableSet_uIoc.prod measurableSet_uIoc)
        filter_upwards [hmem_prod] with p hp
        have hp2 := hp.2; rw [uIoc_of_le (by linarith)] at hp2
        rw [Function.uncurry, norm_mul]
        exact mul_le_mul_of_nonneg_right
          (hC p.1 (Ioc_subset_Icc_self hp.1) p.2 (Ioc_subset_Icc_self hp2)) (norm_nonneg _)
      exact (intervalIntegral_intervalIntegral_swap hprod).symm
    linarith
  have hd : HasDerivAt (fun x ↦ v 0 + ∫ r in (0 : ℝ)..x, w r) (w t) t :=
    (hw_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (v 0)
  rwa [← hfun] at hd

private lemma intervalIntegral_ite_lt_mul_left {a b c : ℝ} (hab : a ≤ b) (hca : a ≤ c) (hcb : c ≤ b)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun s ↦ if s < c then g s else 0) volume a b ∧
      (∫ s in a..b, (if s < c then g s else 0)) = ∫ s in a..c, g s := by
  have h1 : IntervalIntegrable (fun s ↦ if s < c then g s else 0) volume a c := by
    refine (hg.mono_set (by
      rw [uIcc_of_le hca, uIcc_of_le hab]; exact Icc_subset_Icc_right hcb)).congr_ae ?_
    have hne : ∀ᵐ s ∂volume, s ≠ c := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with s hsc hs
    rw [uIoc_of_le hca] at hs
    exact (ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_le_of_ne hs.2 hsc) h).symm
  have h2 : IntervalIntegrable (fun s ↦ if s < c then g s else 0) volume c b := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [uIoc_of_le hcb] at hs
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.1.le)).symm
  refine ⟨h1.trans h2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have ha1 : (∫ s in a..c, if s < c then g s else 0) = ∫ s in a..c, g s := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ s ∂volume, s ≠ c := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne] with s hsc hs; rw [uIoc_of_le hca] at hs
    exact ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_le_of_ne hs.2 hsc) h
  have ha2 : (∫ s in c..b, if s < c then g s else 0) = 0 := by
    refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
    filter_upwards with s hs; rw [uIoc_of_le hcb] at hs
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.1.le)
  rw [ha1, ha2, add_zero]

/-- Explicit decomposition of `∫_{-T}^T baseGreenDerivT T r s * σ s ds` for `r ∈ [-T, T]`. -/
theorem integral_baseGreenDerivT_mul_eq {T : ℝ} (hT : 0 < T)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T)) {r : ℝ} (hr : r ∈ symInterval T) :
    (∫ s in (-T)..T, baseGreenDerivT T r s * σ s) =
      (∫ s in (-T)..r, σ s) - (1 / 2 + r / (2 * T)) * (∫ s in (-T)..T, σ s) +
        (1 / (2 * T)) * (∫ s in (-T)..T, s * σ s) := by
  have hσ_int : IntervalIntegrable σ volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]; exact hσ
  have hS1_int : IntervalIntegrable (fun s ↦ s * σ s) volume (-T) T :=
    hσ_int.continuousOn_mul continuousOn_id
  rw [mem_symInterval_iff] at hr
  obtain ⟨h_ite_int, h_ite_eq⟩ := intervalIntegral_ite_lt_mul_left (by linarith) hr.1 hr.2 hσ_int
  have hexp : (fun s ↦ baseGreenDerivT T r s * σ s) = fun s ↦
      ((if s < r then σ s else 0) - (1 / 2 + r / (2 * T)) * σ s) + (1 / (2 * T)) * (s * σ s) := by
    ext s; rw [baseGreenDerivT_eq_piecewise hT]; split_ifs <;> ring
  rw [hexp, intervalIntegral.integral_add (h_ite_int.sub (hσ_int.const_mul _))
      (hS1_int.const_mul _),
    intervalIntegral.integral_sub h_ite_int (hσ_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h_ite_eq]

private lemma isW21On_integral_periodicBaseGreen_mul {T : ℝ} (hT : 0 < T)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T)) :
    let u := fun t ↦ ∫ s in (-T)..T, periodicBaseGreen T t s * σ s
    IsW21On T u ∧ u T = u (-T) ∧ deriv u (-T) = deriv u T ∧
      ∀ᵐ t ∂volume.restrict (symInterval T),
        HasDerivAt (deriv u) (σ t - (1 / (2 * T)) * ∫ s in (-T)..T, σ s) t := by
  intro u
  have hσ_ext := hσ.integrable_indicator (by rw [symInterval_def]; exact measurableSet_Icc)
  let σE : ℝ → ℝ := (symInterval T).indicator σ
  have hσE_eq : ∀ a b : ℝ, -T ≤ a → a ≤ b → b ≤ T →
      (∫ s in a..b, σE s) = ∫ s in a..b, σ s := fun a b ha hab hb ↦
    intervalIntegral.integral_congr fun s hs ↦
      Set.indicator_of_mem (mem_symInterval_iff.mpr ⟨ha.trans (uIcc_of_le hab ▸ hs).1,
        (uIcc_of_le hab ▸ hs).2.trans hb⟩) σ
  let S0 : ℝ := ∫ s in (-T)..T, σ s
  let S1 : ℝ := ∫ s in (-T)..T, s * σ s
  let w : ℝ → ℝ := fun r ↦ ∫ s in (-T)..T, baseGreenDerivT T r s * σ s
  have hw_cont : Continuous w := continuous_integral_baseGreenDerivT_mul hT hσ
  have hu_hd : ∀ t : ℝ, HasDerivAt u (w t) t :=
    fun t ↦ integral_periodicBaseGreen_mul_hasDerivAt hT hσ t
  have hderiv_eq : deriv u = w := funext fun t ↦ (hu_hd t).deriv
  have hu_c1 : ContDiffOn ℝ 1 u (symInterval T) :=
    (contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hu_hd t).differentiableAt,
      by rw [hderiv_eq]; exact hw_cont⟩).contDiffOn
  have hw_rep : ∀ r ∈ symInterval T,
      w r = (∫ s in (-T)..r, σE s) + (-(1 / 2 + r / (2 * T)) * S0 + S1 / (2 * T)) := by
    intro r hr; have hr' := mem_symInterval_iff.mp hr; dsimp only [w]
    rw [integral_baseGreenDerivT_mul_eq hT hσ hr, hσE_eq (-T) r le_rfl hr'.1 hr'.2]
    dsimp only [S0, S1]; ring
  have hu_ac : AbsolutelyContinuousOnInterval (deriv u) (-T) T := by
    have hp0_ac := (hσ_ext.intervalIntegrable (a := -T)
      (b := T)).absolutelyContinuousOnInterval_intervalIntegral
      (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
    have hpoly_ac : AbsolutelyContinuousOnInterval
        (fun r : ℝ ↦ -(1 / 2 + r / (2 * T)) * S0 + S1 / (2 * T)) (-T) T :=
      (by fun_prop : ContDiffOn ℝ 1
        (fun r : ℝ ↦ -(1 / 2 + r / (2 * T)) * S0 + S1 / (2 * T))
        (uIcc (-T) T)).absolutelyContinuousOnInterval
    rw [hderiv_eq]
    refine (hp0_ac.add hpoly_ac).congr fun r hr ↦ ?_
    rw [uIcc_of_le (by linarith)] at hr; exact (hw_rep r (mem_symInterval_iff.mpr hr)).symm
  have hu_bc1 : u T = u (-T) := intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le (by linarith)] at hs
    rw [periodicBaseGreen_periodic_t (mem_symInterval_iff.mpr hs)]
  have hu_bc2 : deriv u (-T) = deriv u T := by
    rw [hderiv_eq, hw_rep (-T) (mem_symInterval_iff.mpr ⟨le_rfl, by linarith⟩),
      hw_rep T (mem_symInterval_iff.mpr ⟨by linarith, le_rfl⟩),
      intervalIntegral.integral_same, hσE_eq (-T) T le_rfl (by linarith) le_rfl]
    dsimp only [S0]; field_simp [hT.ne']; ring
  have hae : ∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv u) (σ t - (1 / (2 * T)) * ∫ s in (-T)..T, σ s) t := by
    have hne : ∀ᵐ t ∂volume, t ≠ -T ∧ t ≠ T :=
      (by rw [ae_iff]; simp [measure_singleton] : ∀ᵐ t ∂volume, t ≠ -T).and
        (by rw [ae_iff]; simp [measure_singleton] : ∀ᵐ t ∂volume, t ≠ T)
    have hldt := (hσ_ext.intervalIntegrable (a := -T) (b := T)).ae_hasDerivAt_integral
    have hmem : ∀ᵐ t ∂volume.restrict (symInterval T), t ∈ symInterval T :=
      ae_restrict_mem (by rw [symInterval_def]; exact measurableSet_Icc)
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_of_ae hldt, hmem] with t ⟨ht1, ht2⟩
      ht_ldt ht_mem
    have ht_Ioo : t ∈ Ioo (-T) T :=
      ⟨lt_of_le_of_ne (mem_symInterval_iff.mp ht_mem).1 ht1.symm,
       lt_of_le_of_ne (mem_symInterval_iff.mp ht_mem).2 ht2⟩
    have hP0_d : HasDerivAt (fun r ↦ ∫ s in (-T)..r, σE s) (σ t) t := by
      have h1 := ht_ldt (by rw [uIcc_of_le (by linarith)]; exact mem_symInterval_iff.mp ht_mem)
        (-T) (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
      simpa [σE, Set.indicator_of_mem ht_mem] using h1
    have hp_d : HasDerivAt (fun r : ℝ ↦ -(1 / 2 + r / (2 * T)) * S0 + S1 / (2 * T))
        (-(1 / (2 * T)) * S0) t := by
      have h1 : HasDerivAt (fun r : ℝ ↦ 1 / 2 + r / (2 * T)) (1 / (2 * T)) t := by
        simpa using ((hasDerivAt_id t).div_const (2 * T)).const_add (1 / 2)
      exact ((h1.neg.mul_const S0).add_const (S1 / (2 * T))).congr_deriv (by ring)
    rw [hderiv_eq]
    refine ((hP0_d.add hp_d).congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with r hr
    exact hw_rep r (mem_symInterval_iff.mpr ⟨hr.1.le, hr.2.le⟩)
  exact ⟨(isW21On_iff).mpr ⟨hu_c1, hu_ac⟩, hu_bc1, hu_bc2, hae⟩

/-! ### Section 2: Cell weights, `periodicTiltedGreen`, `cellZeroInt`, `greensMatrixZero`,
and `greensHmmZeroGeneral` -/

/-- Length `∫_{-T}^T 1_{J_j}(r) dr` of the `j`-th piecewise-constant cell in `[-T, T]`. -/
def cellWeight (T : ℝ) (j : ℤ) : ℝ :=
  ∫ r in (-T)..T, cellInd j r

/-- Definitional unfolding of `cellWeight`. -/
theorem cellWeight_def (T : ℝ) (j : ℤ) :
    cellWeight T j = ∫ r in (-T)..T, cellInd j r := by
  rw [cellWeight]

/-- Nonnegativity `0 ≤ cellWeight T j` for `0 ≤ T`. -/
theorem cellWeight_nonneg {T : ℝ} (hT : 0 ≤ T) (j : ℤ) : 0 ≤ cellWeight T j := by
  rw [cellWeight_def]
  refine intervalIntegral.integral_nonneg (by linarith) fun r _ ↦ ?_
  rw [cellInd_apply]; split_ifs <;> norm_num

/-- Symmetry `cellWeight T (-j) = cellWeight T j` under index negation. -/
theorem cellWeight_neg (T : ℝ) (j : ℤ) : cellWeight T (-j) = cellWeight T j := by
  rw [cellWeight_def, cellWeight_def]
  have hc := intervalIntegral.integral_comp_neg (a := -T) (b := T) (fun r ↦ cellInd (-j) r)
  rw [neg_neg] at hc; rw [← hc]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [cellInd_apply, cellInd_apply, piecewiseArgInt_neg]
  by_cases h : piecewiseArgInt r = j
  · simp [h]
  · have h' : -piecewiseArgInt r ≠ -j := by omega
    simp [h, h']

/-- Partition of unity: `∑ j ∈ jumpIndices T, cellWeight T j = 2 * T` for `0 ≤ T`. -/
theorem sum_cellWeight {T : ℝ} (hT : 0 ≤ T) :
    ∑ j ∈ jumpIndices T, cellWeight T j = 2 * T := by
  simp_rw [cellWeight_def]
  have hint : ∀ j ∈ jumpIndices T, IntervalIntegrable (cellInd j) volume (-T) T := fun j _ ↦ by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]
    exact integrableOn_cellInd T j
  rw [← finset_sum_intervalIntegral (jumpIndices T) hint]
  have hae : ∀ᵐ r ∂volume, r ∈ Ι (-T) T → (∑ j ∈ jumpIndices T, cellInd j r) = 1 := by
    have hne : ∀ᵐ r ∂volume, r ≠ T := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne] with r _ hr
    rw [uIoc_of_le (by linarith)] at hr
    have hk := piecewiseArgInt_mem_jumpIndices (mem_symInterval_iff.mpr ⟨hr.1.le, hr.2⟩)
    rw [Finset.sum_eq_single (piecewiseArgInt r)]
    · simp [cellInd_apply]
    · intro j _ hjk; rw [cellInd_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjk]
    · intro hm; exact False.elim (hm hk)
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Boundary cells at `±T` have zero length `cellWeight T j = 0`. -/
theorem cellWeight_eq_zero_of_abs_eq_T {T : ℝ} (hT : 0 < T) {j : ℤ}
    (hj : (j : ℝ) = T ∨ (j : ℝ) = -T) : cellWeight T j = 0 := by
  rw [cellWeight_def]
  have hae : ∀ᵐ r ∂volume, r ∈ Ι (-T) T → cellInd j r = 0 := by
    have hne : ∀ᵐ r ∂volume, r ≠ T := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne] with r hrT hr
    rw [uIoc_of_le (by linarith)] at hr
    have hr_lt : r < T := lt_of_le_of_ne hr.2 hrT
    have hnot : piecewiseArgInt r ≠ j := by
      intro heq; have hcast : (piecewiseArgInt r : ℝ) = (j : ℝ) := by exact_mod_cast heq
      rcases le_total 0 r with h0 | h0
      · rw [piecewiseArgInt_of_nonneg h0] at hcast
        have hfl0 : (0 : ℝ) ≤ (⌊r⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr h0
        have hflr : (⌊r⌋ : ℝ) ≤ r := Int.floor_le r
        rcases hj with h | h <;> linarith
      · rw [piecewiseArgInt_of_nonpos h0, Int.cast_neg] at hcast
        have hfl0 : (0 : ℝ) ≤ (⌊-r⌋ : ℝ) := by
          exact_mod_cast Int.floor_nonneg.mpr (neg_nonneg.mpr h0)
        have hflr : (⌊-r⌋ : ℝ) ≤ -r := Int.floor_le (-r)
        rcases hj with h | h <;> linarith [hr.1]
    rw [cellInd_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]

/-- Cell-mean-adjusted periodic Green's kernel `K₁(t, s)` whose `cellWeight`-weighted sum
over `t ∈ jumpIndices T` vanishes identically. -/
def periodicTiltedGreen (T t s : ℝ) : ℝ :=
  periodicBaseGreen T t s -
    (1 / (2 * T)) * ∑ k ∈ jumpIndices T, cellWeight T k * periodicBaseGreen T (k : ℝ) s

/-- Definitional unfolding of `periodicTiltedGreen`. -/
theorem periodicTiltedGreen_def (T t s : ℝ) :
    periodicTiltedGreen T t s =
      periodicBaseGreen T t s -
        (1 / (2 * T)) * ∑ k ∈ jumpIndices T, cellWeight T k * periodicBaseGreen T (k : ℝ) s := by
  rw [periodicTiltedGreen]

/-- Key cell-weighted mean-zero identity: `∑ l ∈ jumpIndices T, cellWeight T l * K₁(l, s) = 0`
for all `s : ℝ` whenever `0 < T`. -/
theorem sum_cellWeight_mul_periodicTiltedGreen {T : ℝ} (hT : 0 < T) (s : ℝ) :
    ∑ l ∈ jumpIndices T, cellWeight T l * periodicTiltedGreen T (l : ℝ) s = 0 := by
  let c : ℝ :=
    (1 / (2 * T)) * ∑ k ∈ jumpIndices T, cellWeight T k * periodicBaseGreen T (k : ℝ) s
  have heq : ∀ l : ℤ, cellWeight T l * periodicTiltedGreen T (l : ℝ) s =
      cellWeight T l * periodicBaseGreen T (l : ℝ) s - cellWeight T l * c := fun l ↦ by
    rw [periodicTiltedGreen_def]; dsimp only [c]; ring
  simp_rw [heq, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_cellWeight hT.le]
  dsimp only [c]; field_simp [hT.ne']; ring

/-- Finite sum of continuous real-valued functions is continuous. -/
theorem continuous_finset_sum_zero {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Finite sum of real-valued functions continuous at `x₀` is continuous at `x₀`. -/
theorem continuousAt_finset_sum_zero {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {x₀ : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_tiltedShift (T : ℝ) :
    Continuous (fun r : ℝ ↦
      (1 / (2 * T)) * ∑ k ∈ jumpIndices T, cellWeight T k * periodicBaseGreen T (k : ℝ) r) :=
  continuous_const.mul (continuous_finset_sum_zero (jumpIndices T) fun k _ ↦
    continuous_const.mul (continuous_periodicBaseGreen_left T (k : ℝ)))

/-- Joint continuity of `periodicTiltedGreen T` on `ℝ × ℝ`. -/
theorem periodicTiltedGreen_continuous (T : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ periodicTiltedGreen T p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ periodicTiltedGreen T p.1 p.2) = fun p ↦
      periodicBaseGreen T p.1 p.2 -
        (1 / (2 * T)) * ∑ k ∈ jumpIndices T, cellWeight T k * periodicBaseGreen T (k : ℝ) p.2 :=
    funext fun p ↦ periodicTiltedGreen_def T p.1 p.2
  rw [h]
  exact (periodicBaseGreen_continuous T).sub ((continuous_tiltedShift T).comp continuous_snd)

/-- Endpoint `t`-periodicity `K₁(T, s) = K₁(-T, s)` for `s ∈ [-T, T]`. -/
theorem periodicTiltedGreen_periodic_t {T s : ℝ} (hs : s ∈ symInterval T) :
    periodicTiltedGreen T T s = periodicTiltedGreen T (-T) s := by
  rw [periodicTiltedGreen_def, periodicTiltedGreen_def, periodicBaseGreen_periodic_t hs]

/-- Endpoint `s`-periodicity `K₁(t, T) = K₁(t, -T)` for `t ∈ [-T, T]`. -/
theorem periodicTiltedGreen_periodic_s {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ symInterval T) :
    periodicTiltedGreen T t T = periodicTiltedGreen T t (-T) := by
  rw [periodicTiltedGreen_def, periodicTiltedGreen_def, periodicBaseGreen_periodic_s ht]
  congr 2
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [periodicBaseGreen_periodic_s (jumpIndices_cast_mem_symInterval hT ⟨k, hk⟩)]

/-- Reflection symmetry `K₁(-t, -s) = K₁(t, s)` of the tilted periodic kernel. -/
theorem periodicTiltedGreen_neg_neg (T t s : ℝ) :
    periodicTiltedGreen T (-t) (-s) = periodicTiltedGreen T t s := by
  rw [periodicTiltedGreen_def, periodicTiltedGreen_def, periodicBaseGreen_neg_neg]
  congr 2
  refine Finset.sum_bij (fun k _ ↦ -k) ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_jumpIndices_iff] at hk ⊢; exact ⟨by omega, by omega⟩
  · intro a _ b _ hab; omega
  · intro k hk
    refine ⟨-k, ?_, by omega⟩
    rw [mem_jumpIndices_iff] at hk ⊢; exact ⟨by omega, by omega⟩
  · intro k _
    rw [cellWeight_neg, Int.cast_neg, ← periodicBaseGreen_neg_neg T (-(k : ℝ)) s, neg_neg]

/-- Differentiability of `x ↦ periodicTiltedGreen T x s` away from `x = s`. -/
theorem periodicTiltedGreen_hasDerivAt_t {T : ℝ} (hT : 0 < T) {t s : ℝ} (hts : t ≠ s) :
    HasDerivAt (fun x ↦ periodicTiltedGreen T x s) (baseGreenDerivT T t s) t := by
  have hfun : (fun x ↦ periodicTiltedGreen T x s) = fun x ↦
      periodicBaseGreen T x s -
        (1 / (2 * T)) * ∑ k ∈ jumpIndices T, cellWeight T k * periodicBaseGreen T (k : ℝ) s :=
    funext fun x ↦ periodicTiltedGreen_def T x s
  rw [hfun]; exact (periodicBaseGreen_hasDerivAt_t hT hts).sub_const _

/-- Formula for `deriv (fun x ↦ periodicTiltedGreen T x s) t` away from `t = s`. -/
theorem periodicTiltedGreen_deriv_t_eq {T : ℝ} (hT : 0 < T) {t s : ℝ} (hts : t ≠ s) :
    deriv (fun x ↦ periodicTiltedGreen T x s) t = baseGreenDerivT T t s :=
  (periodicTiltedGreen_hasDerivAt_t hT hts).deriv

/-- Second derivative in `t` of `periodicTiltedGreen T t s` away from `t = s`. -/
theorem periodicTiltedGreen_secondDeriv_t {T : ℝ} (hT : 0 < T) {t s : ℝ} (hts : t ≠ s) :
    HasDerivAt (fun τ ↦ deriv (fun x ↦ periodicTiltedGreen T x s) τ) (-1 / (2 * T)) t := by
  refine (periodicBaseGreen_secondDeriv_t hT hts).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hts] with τ hτ
  rw [periodicTiltedGreen_deriv_t_eq hT hτ, periodicBaseGreen_deriv_t_eq hT hτ]

/-- Differentiability of `y ↦ periodicTiltedGreen T t y` away from `y = t` and `jumpIndices T`. -/
theorem periodicTiltedGreen_hasDerivAt_s {T : ℝ} (hT : 0 < T) {t s : ℝ}
    (hst : s ≠ t) (hsD : ∀ k : jumpIndices T, s ≠ (k : ℝ)) :
    HasDerivAt (fun y ↦ periodicTiltedGreen T t y)
      (baseGreenDerivT T s t -
        (1 / (2 * T)) * ∑ k : jumpIndices T, cellWeight T k * baseGreenDerivT T s (k : ℝ)) s := by
  have hfun : (fun y ↦ periodicTiltedGreen T t y) = fun y ↦
      periodicBaseGreen T t y -
        (1 / (2 * T)) * ∑ k : jumpIndices T, cellWeight T k * periodicBaseGreen T (k : ℝ) y := by
    ext y; rw [periodicTiltedGreen_def]; congr 2
    exact (Finset.sum_coe_sort (jumpIndices T)
      (fun k ↦ cellWeight T k * periodicBaseGreen T (k : ℝ) y)).symm
  rw [hfun]
  have hsum := HasDerivAt.fun_sum fun (k : jumpIndices T) (_ : k ∈ Finset.univ) ↦
    (periodicBaseGreen_hasDerivAt_s hT (hsD k)).const_mul (cellWeight T (k : ℤ))
  exact (periodicBaseGreen_hasDerivAt_s hT hst).sub (hsum.const_mul (1 / (2 * T)))

/-- Formula for `deriv (fun y ↦ periodicTiltedGreen T t y) s` away from `s = t` and
`jumpIndices T`. -/
theorem periodicTiltedGreen_deriv_s_eq {T : ℝ} (hT : 0 < T) {t s : ℝ}
    (hst : s ≠ t) (hsD : ∀ k : jumpIndices T, s ≠ (k : ℝ)) :
    deriv (fun y ↦ periodicTiltedGreen T t y) s =
      baseGreenDerivT T s t -
        (1 / (2 * T)) * ∑ k : jumpIndices T, cellWeight T k * baseGreenDerivT T s (k : ℝ) :=
  (periodicTiltedGreen_hasDerivAt_s hT hst hsD).deriv

/-- Second derivative in `s` of `periodicTiltedGreen T t s` vanishes away from `s = t` and
`jumpIndices T`. -/
theorem periodicTiltedGreen_secondDeriv_s {T : ℝ} (hT : 0 < T) {t s : ℝ}
    (hst : s ≠ t) (hsD : ∀ k : jumpIndices T, s ≠ (k : ℝ)) :
    HasDerivAt (fun σ ↦ deriv (fun y ↦ periodicTiltedGreen T t y) σ) 0 s := by
  have h1 : HasDerivAt (fun σ ↦ baseGreenDerivT T σ t) (-1 / (2 * T)) s := by
    refine (periodicBaseGreen_secondDeriv_t hT hst).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hst] with σ hσ
    exact (periodicBaseGreen_deriv_t_eq hT hσ).symm
  have h2 : HasDerivAt
      (fun σ ↦ ∑ k : jumpIndices T, cellWeight T k * baseGreenDerivT T σ (k : ℝ))
      (∑ k : jumpIndices T, cellWeight T k * (-1 / (2 * T))) s := by
    refine HasDerivAt.fun_sum fun (k : jumpIndices T) _ ↦
      HasDerivAt.const_mul (cellWeight T (k : ℤ)) ?_
    refine (periodicBaseGreen_secondDeriv_t hT (hsD k)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds (hsD k)] with σ hσ
    exact (periodicBaseGreen_deriv_t_eq hT hσ).symm
  have hzero : (-1 / (2 * T)) -
      (1 / (2 * T)) * ∑ k : jumpIndices T, cellWeight T k * (-1 / (2 * T)) = 0 := by
    rw [← Finset.sum_mul, Finset.sum_coe_sort (jumpIndices T) (fun k ↦ cellWeight T k),
      sum_cellWeight hT.le]; field_simp [hT.ne']; ring
  have hsum := hzero ▸ h1.sub (h2.const_mul (1 / (2 * T)))
  refine hsum.congr_of_eventuallyEq ?_
  have hopen : {σ : ℝ | σ ≠ t ∧ ∀ k : jumpIndices T, σ ≠ (k : ℝ)} ∈ 𝓝 s := by
    rw [ofPred_and]
    refine Filter.inter_mem (isOpen_ne.mem_nhds hst) ?_
    rw [show {σ : ℝ | ∀ k : jumpIndices T, σ ≠ (k : ℝ)} =
        ⋂ k : jumpIndices T, {σ : ℝ | σ ≠ (k : ℝ)} by ext; simp]
    exact Filter.iInter_mem.mpr fun k ↦ isOpen_ne.mem_nhds (hsD k)
  filter_upwards [hopen] with σ ⟨hσt, hσD⟩
  exact periodicTiltedGreen_deriv_s_eq hT hσt hσD

/-- Regularity, periodic boundary values, and second derivative of the integral operator
`v(t) = ∫_{-T}^T periodicTiltedGreen T t s * σ s ds` for `σ ∈ L¹([-T, T])`. -/
theorem isW21On_integral_periodicTiltedGreen_mul {T : ℝ} (hT : 0 < T)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T)) :
    let v := fun t ↦ ∫ s in (-T)..T, periodicTiltedGreen T t s * σ s
    (∀ t : ℝ, HasDerivAt v (∫ s in (-T)..T, baseGreenDerivT T t s * σ s) t) ∧
      IsW21On T v ∧ v T = v (-T) ∧ deriv v (-T) = deriv v T ∧
      ∀ᵐ t ∂volume.restrict (symInterval T),
        HasDerivAt (deriv v) (σ t - (1 / (2 * T)) * ∫ s in (-T)..T, σ s) t := by
  intro v
  have hσ_int : IntervalIntegrable σ volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]; exact hσ
  let u : ℝ → ℝ := fun t ↦ ∫ s in (-T)..T, periodicBaseGreen T t s * σ s
  have hu_sol := isW21On_integral_periodicBaseGreen_mul hT hσ
  let c : ℝ := ∫ s in (-T)..T,
    ((1 / (2 * T)) * ∑ k ∈ jumpIndices T, cellWeight T k * periodicBaseGreen T (k : ℝ) s) * σ s
  have hv_eq : v = fun t ↦ u t - c := by
    ext t
    have h1 := hσ_int.continuousOn_mul (continuous_periodicBaseGreen_left T t).continuousOn
    have h2 := hσ_int.continuousOn_mul (continuous_tiltedShift T).continuousOn
    dsimp only [v, u, c]
    rw [← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [periodicTiltedGreen_def]; ring
  have hv_hd : ∀ t : ℝ, HasDerivAt v (∫ s in (-T)..T, baseGreenDerivT T t s * σ s) t := fun t ↦ by
    rw [hv_eq]; exact (integral_periodicBaseGreen_mul_hasDerivAt hT hσ t).sub_const c
  have hdv_eq : deriv v = deriv u := by
    ext t; rw [(hv_hd t).deriv, (integral_periodicBaseGreen_mul_hasDerivAt hT hσ t).deriv]
  have hv_c1 : ContDiffOn ℝ 1 v (symInterval T) :=
    (contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hv_hd t).differentiableAt, by
      rw [hdv_eq]
      exact (continuous_integral_baseGreenDerivT_mul hT hσ).congr fun t ↦
        (integral_periodicBaseGreen_mul_hasDerivAt hT hσ t).deriv.symm⟩).contDiffOn
  have hv_ac : AbsolutelyContinuousOnInterval (deriv v) (-T) T := by
    rw [hdv_eq]; exact (isW21On_iff.mp hu_sol.1).2
  have hv_bc1 : v T = v (-T) := by rw [hv_eq]; exact congrArg (· - c) hu_sol.2.1
  have hv_bc2 : deriv v (-T) = deriv v T := by rw [hdv_eq]; exact hu_sol.2.2.1
  have hae : ∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv v) (σ t - (1 / (2 * T)) * ∫ s in (-T)..T, σ s) t := by
    rw [hdv_eq]; exact hu_sol.2.2.2
  exact ⟨hv_hd, (isW21On_iff).mpr ⟨hv_c1, hv_ac⟩, hv_bc1, hv_bc2, hae⟩

/-- Integral of `periodicTiltedGreen T t r` over the `j`-th piecewise-constant cell in
`[-T, T]`. -/
def cellZeroInt (T : ℝ) (j : ℤ) (t : ℝ) : ℝ :=
  ∫ r in (-T)..T, periodicTiltedGreen T t r * cellInd j r

/-- Definitional unfolding of `cellZeroInt`. -/
theorem cellZeroInt_def (T : ℝ) (j : ℤ) (t : ℝ) :
    cellZeroInt T j t = ∫ r in (-T)..T, periodicTiltedGreen T t r * cellInd j r := by
  rw [cellZeroInt]

/-- Cell-weighted orthogonality: `∑ l ∈ jumpIndices T, cellWeight T l * cellZeroInt T j l = 0`. -/
theorem sum_cellWeight_mul_cellZeroInt {T : ℝ} (hT : 0 < T) (j : ℤ) :
    ∑ l ∈ jumpIndices T, cellWeight T l * cellZeroInt T j (l : ℝ) = 0 := by
  have hi_int : IntervalIntegrable (cellInd j) volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]
    exact integrableOn_cellInd T j
  have hint : ∀ l ∈ jumpIndices T, IntervalIntegrable
      (fun r ↦ cellWeight T l * (periodicTiltedGreen T (l : ℝ) r * cellInd j r))
      volume (-T) T := fun l _ ↦ (hi_int.continuousOn_mul ((periodicTiltedGreen_continuous T).comp
        (continuous_const.prodMk continuous_id)).continuousOn).const_mul _
  simp_rw [cellZeroInt_def, ← intervalIntegral.integral_const_mul]
  rw [← finset_sum_intervalIntegral (jumpIndices T) hint]
  have heq : (fun r ↦ ∑ l ∈ jumpIndices T,
      cellWeight T l * (periodicTiltedGreen T (l : ℝ) r * cellInd j r)) = fun _ ↦ 0 := by
    ext r
    have hmul : (∑ l ∈ jumpIndices T,
        cellWeight T l * (periodicTiltedGreen T (l : ℝ) r * cellInd j r)) =
        (∑ l ∈ jumpIndices T, cellWeight T l * periodicTiltedGreen T (l : ℝ) r) * cellInd j r := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hmul, sum_cellWeight_mul_periodicTiltedGreen hT r, zero_mul]
  rw [heq, intervalIntegral.integral_zero]

/-- Reflection symmetry `cellZeroInt T j (-t) = cellZeroInt T (-j) t`. -/
theorem cellZeroInt_neg (T : ℝ) (j : ℤ) (t : ℝ) :
    cellZeroInt T j (-t) = cellZeroInt T (-j) t := by
  rw [cellZeroInt_def, cellZeroInt_def]
  have hc := intervalIntegral.integral_comp_neg (a := -T) (b := T)
    (fun r ↦ periodicTiltedGreen T (-t) r * cellInd j r)
  rw [neg_neg] at hc; rw [← hc]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [periodicTiltedGreen_neg_neg, cellInd_apply, cellInd_apply, piecewiseArgInt_neg]
  by_cases h : piecewiseArgInt r = -j
  · simp [h]
  · have h' : -piecewiseArgInt r ≠ j := by omega
    simp [h, h']

/-- Boundary cells at `±T` satisfy `cellZeroInt T j t = 0`. -/
theorem cellZeroInt_eq_zero_of_abs_eq_T {T : ℝ} (hT : 0 < T) {j : ℤ}
    (hj : (j : ℝ) = T ∨ (j : ℝ) = -T) (t : ℝ) :
    cellZeroInt T j t = 0 := by
  rw [cellZeroInt_def]
  have hae : ∀ᵐ r ∂volume, r ∈ Ι (-T) T → periodicTiltedGreen T t r * cellInd j r = 0 := by
    have hne : ∀ᵐ r ∂volume, r ≠ T := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne] with r hrT hr
    rw [uIoc_of_le (by linarith)] at hr
    have hr_lt : r < T := lt_of_le_of_ne hr.2 hrT
    have hnot : piecewiseArgInt r ≠ j := by
      intro heq; have hcast : (piecewiseArgInt r : ℝ) = (j : ℝ) := by exact_mod_cast heq
      rcases le_total 0 r with h0 | h0
      · rw [piecewiseArgInt_of_nonneg h0] at hcast
        have hfl0 : (0 : ℝ) ≤ (⌊r⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr h0
        have hflr : (⌊r⌋ : ℝ) ≤ r := Int.floor_le r
        rcases hj with h | h <;> linarith
      · rw [piecewiseArgInt_of_nonpos h0, Int.cast_neg] at hcast
        have hfl0 : (0 : ℝ) ≤ (⌊-r⌋ : ℝ) := by
          exact_mod_cast Int.floor_nonneg.mpr (neg_nonneg.mpr h0)
        have hflr : (⌊-r⌋ : ℝ) ≤ -r := Int.floor_le (-r)
        rcases hj with h | h <;> linarith [hr.1]
    rw [cellInd_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]

/-- Differentiability of `cellZeroInt T j` everywhere on `ℝ`. -/
theorem cellZeroInt_hasDerivAt {T : ℝ} (hT : 0 < T) (j : ℤ) (t : ℝ) :
    HasDerivAt (cellZeroInt T j) (∫ r in (-T)..T, baseGreenDerivT T t r * cellInd j r) t :=
  (isW21On_integral_periodicTiltedGreen_mul hT (integrableOn_cellInd T j)).1 t

/-- Global continuity of `cellZeroInt T j` on `ℝ` for every `T : ℝ` and `j : ℤ`. -/
theorem cellZeroInt_continuous (T : ℝ) (j : ℤ) : Continuous (cellZeroInt T j) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
    (periodicTiltedGreen_continuous T).continuousOn
  have hmeas : Measurable (cellInd j) := by
    rw [show cellInd j = fun r ↦ if piecewiseArgInt r = j then 1 else 0 from
      funext (cellInd_apply j)]
    exact Measurable.ite (measurable_piecewiseArgInt (measurableSet_singleton j))
      measurable_const measurable_const
  rw [show cellZeroInt T j = fun t ↦ ∫ r in (-T)..T, periodicTiltedGreen T t r * cellInd j r from
    funext (cellZeroInt_def T j)]
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ C) ?_ ?_
    intervalIntegrable_const ?_
  · exact Eventually.of_forall fun t ↦ ((periodicTiltedGreen_continuous T).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul hmeas.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)]
      with t ht
    refine Eventually.of_forall fun r hr ↦ ?_
    have hbd := hC (t, r) ⟨⟨ht.1.le, ht.2.le⟩, uIoc_subset_uIcc hr⟩
    have hci : ‖cellInd j r‖ ≤ 1 := by
      rw [Real.norm_eq_abs, cellInd_apply]; split_ifs <;> norm_num
    calc ‖periodicTiltedGreen T t r * cellInd j r‖
        = ‖periodicTiltedGreen T t r‖ * ‖cellInd j r‖ := norm_mul _ _
      _ ≤ C * 1 := mul_le_mul hbd hci (norm_nonneg _) (le_trans (norm_nonneg _) hbd)
      _ = C := mul_one C
  · refine Eventually.of_forall fun r _ ↦ ?_
    exact ((periodicTiltedGreen_continuous T).comp
      (continuous_id.prodMk (continuous_const (y := r)))).continuousAt.mul continuousAt_const

/-- Continuity of `deriv (cellZeroInt T j)` on `ℝ`. -/
theorem cellZeroInt_continuous_deriv {T : ℝ} (hT : 0 < T) (j : ℤ) :
    Continuous (deriv (cellZeroInt T j)) := by
  have hderiv_eq : deriv (cellZeroInt T j) =
      fun t ↦ ∫ r in (-T)..T, baseGreenDerivT T t r * cellInd j r :=
    funext fun t ↦ (cellZeroInt_hasDerivAt hT j t).deriv
  rw [hderiv_eq]
  exact continuous_integral_baseGreenDerivT_mul hT (integrableOn_cellInd T j)

/-- Periodicity `cellZeroInt T j T = cellZeroInt T j (-T)`. -/
theorem cellZeroInt_periodic {T : ℝ} (hT : 0 < T) (j : ℤ) :
    cellZeroInt T j T = cellZeroInt T j (-T) :=
  (isW21On_integral_periodicTiltedGreen_mul hT (integrableOn_cellInd T j)).2.2.1

/-- Derivative periodicity `deriv (cellZeroInt T j) (-T) = deriv (cellZeroInt T j) T`. -/
theorem cellZeroInt_deriv_periodic {T : ℝ} (hT : 0 < T) (j : ℤ) :
    deriv (cellZeroInt T j) (-T) = deriv (cellZeroInt T j) T :=
  (isW21On_integral_periodicTiltedGreen_mul hT (integrableOn_cellInd T j)).2.2.2.1

private lemma cellInd_continuousAt_off_jump {T t : ℝ} (ht : t ∈ Ioo (-T) T)
    (hnot : t ∉ jumpPoints T \ {0}) (j : ℤ) :
    ContinuousAt (cellInd j) t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · refine (continuousAt_const (y := if (0 : ℤ) = j then (1 : ℝ) else 0)).congr ?_
    filter_upwards [Ioo_mem_nhds (by linarith : (-1 : ℝ) < 0) (by linarith : (0 : ℝ) < 1)] with r hr
    rw [cellInd_apply, piecewiseArgInt_abs_lt_one (abs_lt.mpr hr)]
  · have ht_not_int : t ∉ Set.range (Int.cast : ℤ → ℝ) := by
      rintro ⟨k, rfl⟩
      have hk_mem : (k : ℝ) ∈ jumpPoints T := by
        rw [jumpPoints_def]; refine ⟨k, ?_, rfl⟩; rw [Finset.mem_coe, mem_jumpIndices_iff]
        exact ⟨by have : -k ≤ ⌊T⌋ := Int.le_floor.mpr (by push_cast; linarith [ht.1]); omega,
          Int.le_floor.mpr ht.2.le⟩
      exact hnot ⟨hk_mem, ht0⟩
    have hlt : (⌊t⌋ : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) fun h ↦ ht_not_int ⟨⌊t⌋, h⟩
    have hgt : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
    refine (continuousAt_const (y := cellInd j t)).congr ?_
    filter_upwards [Ioo_mem_nhds hlt hgt] with r hr
    have hpi : piecewiseArgInt r = piecewiseArgInt t := by
      rcases lt_trichotomy t 0 with h0 | rfl | h0
      · have ht_le : (⌊t⌋ : ℝ) + 1 ≤ 0 := by
          have : ⌊t⌋ < 0 := Int.floor_lt.mpr (by simpa using h0)
          have : ⌊t⌋ + 1 ≤ 0 := by omega
          exact_mod_cast this
        rw [piecewiseArgInt_of_nonpos (hr.2.le.trans ht_le), piecewiseArgInt_of_nonpos h0.le]
        have hfl_r : ⌊-r⌋ = -(⌊t⌋ + 1) := by
          refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith [hr.1, hr.2]
        have hfl_t : ⌊-t⌋ = -(⌊t⌋ + 1) := by
          refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith [hlt, hgt]
        rw [hfl_r, hfl_t]
      · exact False.elim (ht0 rfl)
      · have ht_ge : (0 : ℝ) ≤ (⌊t⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr h0.le
        rw [piecewiseArgInt_of_nonneg (ht_ge.trans hr.1.le), piecewiseArgInt_of_nonneg h0.le,
          Int.floor_eq_iff.mpr ⟨hr.1.le, hr.2⟩]
    rw [cellInd_apply, cellInd_apply, hpi]

/-- Second derivative of `cellZeroInt T j` away from `jumpPoints T \ {0}`. -/
theorem cellZeroInt_hasDerivAt_deriv {T : ℝ} (hT : 0 < T)
    {t : ℝ} (ht : t ∈ Ioo (-T) T) (hnot : t ∉ jumpPoints T \ {0}) (j : ℤ) :
    HasDerivAt (deriv (cellZeroInt T j)) (cellInd j t - cellWeight T j / (2 * T)) t := by
  have hi_int : IntervalIntegrable (cellInd j) volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]
    exact integrableOn_cellInd T j
  let S1 : ℝ := ∫ s in (-T)..T, s * cellInd j s
  have hderiv_rep : ∀ r ∈ symInterval T,
      deriv (cellZeroInt T j) r =
        (∫ s in (-T)..r, cellInd j s) - (1 / 2 + r / (2 * T)) * cellWeight T j +
          S1 / (2 * T) := by
    intro r hr
    rw [(cellZeroInt_hasDerivAt hT j r).deriv,
      integral_baseGreenDerivT_mul_eq hT (integrableOn_cellInd T j) hr, ← cellWeight_def T j]
    dsimp only [S1]; ring
  have hmeas : Measurable (cellInd j) := by
    rw [show cellInd j = fun r ↦ if piecewiseArgInt r = j then 1 else 0 from
      funext (cellInd_apply j)]
    exact Measurable.ite (measurable_piecewiseArgInt (measurableSet_singleton j))
      measurable_const measurable_const
  have hint_d : HasDerivAt (fun x ↦ ∫ s in (-T)..x, cellInd j s) (cellInd j t) t :=
    intervalIntegral.integral_hasDerivAt_of_tendsto_ae_right
      (hi_int.mono_set (by
        rw [uIcc_of_le ht.1.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right ht.2.le))
      hmeas.aestronglyMeasurable.stronglyMeasurableAtFilter
      ((cellInd_continuousAt_off_jump ht hnot j).tendsto.mono_left inf_le_left)
  have hlin_d : HasDerivAt
      (fun x : ℝ ↦ -(1 / 2 + x / (2 * T)) * cellWeight T j + S1 / (2 * T))
      (-cellWeight T j / (2 * T)) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 / 2 + x / (2 * T)) (1 / (2 * T)) t := by
      simpa using ((hasDerivAt_id t).div_const (2 * T)).const_add (1 / 2)
    exact ((h1.neg.mul_const (cellWeight T j)).add_const (S1 / (2 * T))).congr_deriv (by ring)
  refine ((hint_d.add hlin_d).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  rw [hderiv_rep x (mem_symInterval_iff.mpr ⟨hx.1.le, hx.2.le⟩)]
  dsimp only [Pi.add_apply]; ring

/-- Coupling matrix `A₀(T, M)` indexed by `jumpIndices T` for `m = 0` and general `T > 0`:
`A₀(T, M)_{l, j} = δ_{l, j} + M · cellZeroInt T j l`. -/
def greensMatrixZero (T M : ℝ) : Matrix (jumpIndices T) (jumpIndices T) ℝ :=
  fun l j ↦ (if l = j then (1 : ℝ) else 0) + M * cellZeroInt T (j : ℤ) (l : ℝ)

/-- Definitional unfolding of `greensMatrixZero`. -/
theorem greensMatrixZero_def (T M : ℝ) (l j : jumpIndices T) :
    greensMatrixZero T M l j =
      (if l = j then (1 : ℝ) else 0) + M * cellZeroInt T (j : ℤ) (l : ℝ) := by
  rw [greensMatrixZero]

/-- Index negation involution `k ↦ -k` on `jumpIndices T`. -/
def negIdxZero (T : ℝ) (k : jumpIndices T) : jumpIndices T :=
  ⟨-(k : ℤ), mem_jumpIndices_iff.mpr
    ⟨by linarith [(mem_jumpIndices_iff.mp k.2).2],
     by linarith [(mem_jumpIndices_iff.mp k.2).1]⟩⟩

/-- Coercion formula for `negIdxZero`. -/
@[simp]
theorem negIdxZero_coe (T : ℝ) (k : jumpIndices T) :
    ((negIdxZero T k : jumpIndices T) : ℤ) = -(k : ℤ) := by
  rw [negIdxZero]

/-- Involutivity `negIdxZero T (negIdxZero T k) = k`. -/
@[simp]
theorem negIdxZero_negIdxZero (T : ℝ) (k : jumpIndices T) :
    negIdxZero T (negIdxZero T k) = k :=
  Subtype.ext (by simp)

private lemma greensMatrixZero_neg (T M : ℝ) (l j : jumpIndices T) :
    greensMatrixZero T M (negIdxZero T l) (negIdxZero T j) = greensMatrixZero T M l j := by
  have heq : negIdxZero T l = negIdxZero T j ↔ l = j :=
    ⟨fun h ↦ Subtype.ext (neg_inj.mp (congr_arg Subtype.val h)), fun h ↦ by subst h; rfl⟩
  rw [greensMatrixZero_def, greensMatrixZero_def]; simp only [heq]
  rw [negIdxZero_coe, negIdxZero_coe, Int.cast_neg, cellZeroInt_neg, neg_neg]

/-- Sign-reversal symmetry of the inverse matrix `(greensMatrixZero T M)⁻¹`. -/
theorem greensMatrixZero_inv_neg {T M : ℝ} (hdet : IsUnit (greensMatrixZero T M).det)
    (i j : jumpIndices T) :
    (greensMatrixZero T M)⁻¹ (negIdxZero T i) (negIdxZero T j) = (greensMatrixZero T M)⁻¹ i j := by
  let negE : jumpIndices T ≃ jumpIndices T :=
    { toFun := negIdxZero T, invFun := negIdxZero T,
      left_inv := negIdxZero_negIdxZero T,
      right_inv := negIdxZero_negIdxZero T }
  let A := greensMatrixZero T M
  let B : Matrix (jumpIndices T) (jumpIndices T) ℝ := fun a b ↦ A⁻¹ (negE a) (negE b)
  have hAB : A * B = 1 := by
    ext l k; rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ r : jumpIndices T, A l r * B r k =
        ∑ r : jumpIndices T, A (negE l) (negE r) * A⁻¹ (negE r) (negE k) :=
      Finset.sum_congr rfl fun r _ ↦ by
        change greensMatrixZero T M l r * A⁻¹ (negIdxZero T r) (negIdxZero T k) =
          greensMatrixZero T M (negIdxZero T l) (negIdxZero T r) *
            A⁻¹ (negIdxZero T r) (negIdxZero T k)
        rw [greensMatrixZero_neg T M l r]
    rw [hsum, Equiv.sum_comp negE (fun r ↦ A (negE l) r * A⁻¹ r (negE k)),
      ← Matrix.mul_apply, Matrix.mul_nonsing_inv A hdet, Matrix.one_apply]
    simp [negE.injective.eq_iff]
  have hB : B = A⁻¹ := by
    calc B = 1 * B := (Matrix.one_mul B).symm
      _ = (A⁻¹ * A) * B := by rw [Matrix.nonsing_inv_mul A hdet]
      _ = A⁻¹ * (A * B) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ := by rw [hAB, Matrix.mul_one]
  exact congr_fun (congr_fun hB i) j

/-- Explicit general-`T` Green's kernel `H_{0,M}(t, s)` for Problem `(tot1)` with `m = 0`,
`M ≠ 0`, and `T > 0`. -/
def greensHmmZeroGeneral (T M t s : ℝ) : ℝ :=
  1 / (2 * T * M) + periodicTiltedGreen T t s -
    M * ∑ i : jumpIndices T, ∑ j : jumpIndices T,
      cellZeroInt T (i : ℤ) t * (greensMatrixZero T M)⁻¹ i j *
        (1 / (2 * T * M) + periodicTiltedGreen T (j : ℝ) s)

/-- Definitional unfolding of `greensHmmZeroGeneral`. -/
theorem greensHmmZeroGeneral_def (T M t s : ℝ) :
    greensHmmZeroGeneral T M t s =
      1 / (2 * T * M) + periodicTiltedGreen T t s -
        M * ∑ i : jumpIndices T, ∑ j : jumpIndices T,
          cellZeroInt T (i : ℤ) t * (greensMatrixZero T M)⁻¹ i j *
            (1 / (2 * T * M) + periodicTiltedGreen T (j : ℝ) s) := by
  rw [greensHmmZeroGeneral]

private lemma periodicBaseGreen_sub_zero_eq {T : ℝ} (hT : 0 < T) (t s : ℝ) :
    periodicBaseGreen T t s - periodicBaseGreen T 0 s =
      (if s < t then t - s else 0) - (if s < 0 then -s else 0) -
        (t ^ 2 + 2 * t * T) / (4 * T) + (t * s) / (2 * T) := by
  rw [periodicBaseGreen_def, periodicBaseGreen_def, zero_sub, abs_neg]
  rcases lt_or_ge s t with hst | hts <;> rcases lt_or_ge s 0 with hs0 | hs0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hst h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hs0 h),
      abs_of_pos (sub_pos.mpr hst), abs_of_neg hs0]; field_simp [hT.ne']; ring
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hst h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hs0)),
      abs_of_pos (sub_pos.mpr hst), abs_of_nonneg hs0]; field_simp [hT.ne']; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hts)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hs0 h),
      abs_of_nonpos (sub_nonpos.mpr hts), abs_of_neg hs0]; field_simp [hT.ne']; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hts)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hs0)),
      abs_of_nonpos (sub_nonpos.mpr hts), abs_of_nonneg hs0]; field_simp [hT.ne']; ring

private lemma cellInd_ae_zero_of_le_one {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) {j : ℤ}
    (hj : j ≠ 0) :
    ∀ᵐ r ∂volume, r ∈ Ι (-T) T → cellInd j r = 0 := by
  have hne : ∀ᵐ r ∂volume, r ≠ T := by rw [ae_iff]; simp [measure_singleton]
  filter_upwards [hne] with r hrT hr
  rw [uIoc_of_le (by linarith)] at hr
  have hr_lt : r < T := lt_of_le_of_ne hr.2 hrT
  rw [cellInd_apply, piecewiseArgInt_abs_lt_one (abs_lt.mpr ⟨by linarith [hr.1], by linarith⟩),
    ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj]

private lemma periodicTiltedGreen_eq_sub_zero_of_le_one {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    (t s : ℝ) :
    periodicTiltedGreen T t s = periodicBaseGreen T t s - periodicBaseGreen T 0 s := by
  have h0_mem : (0 : ℤ) ∈ jumpIndices T := by
    rw [mem_jumpIndices_iff]
    exact ⟨neg_nonpos.mpr (Int.floor_nonneg.mpr hT0.le), Int.floor_nonneg.mpr hT0.le⟩
  have hcw_zero : ∀ k : ℤ, k ≠ 0 → cellWeight T k = 0 := fun k hk ↦ by
    rw [cellWeight_def,
      intervalIntegral.integral_congr_ae (cellInd_ae_zero_of_le_one hT0 hT1 hk),
      intervalIntegral.integral_zero]
  have hcw0 : cellWeight T 0 = 2 * T := by
    have hsum := sum_cellWeight hT0.le
    rw [Finset.sum_eq_single (0 : ℤ)] at hsum
    · exact hsum
    · intro k _ hk; exact hcw_zero k hk
    · intro hm; exact False.elim (hm h0_mem)
  rw [periodicTiltedGreen_def]
  have hsum_k : (∑ k ∈ jumpIndices T, cellWeight T k * periodicBaseGreen T (k : ℝ) s) =
      (2 * T) * periodicBaseGreen T 0 s := by
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp [hcw0]
    · intro k _ hk; rw [hcw_zero k hk, zero_mul]
    · intro hm; exact False.elim (hm h0_mem)
  rw [hsum_k]; congr 1; field_simp [hT0.ne']

private lemma cellZeroInt_eq_zero_of_le_one {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) (j : ℤ)
    {t : ℝ} (ht : t ∈ symInterval T) :
    cellZeroInt T j t = 0 := by
  by_cases hj0 : j = 0
  · subst hj0; rw [cellZeroInt_def]
    have hae : ∀ᵐ r ∂volume, r ∈ Ι (-T) T →
        periodicTiltedGreen T t r * cellInd 0 r =
          periodicBaseGreen T t r - periodicBaseGreen T 0 r := by
      have hne : ∀ᵐ r ∂volume, r ≠ T := by rw [ae_iff]; simp [measure_singleton]
      filter_upwards [hne] with r hrT hr
      rw [uIoc_of_le (by linarith)] at hr
      have hr_lt : r < T := lt_of_le_of_ne hr.2 hrT
      rw [cellInd_apply, piecewiseArgInt_abs_lt_one (abs_lt.mpr ⟨by linarith [hr.1], by linarith⟩),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one,
        periodicTiltedGreen_eq_sub_zero_of_le_one hT0 hT1]
    rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_sub
        ((continuous_periodicBaseGreen_left T t).intervalIntegrable (-T) T)
        ((continuous_periodicBaseGreen_left T 0).intervalIntegrable (-T) T),
      integral_periodicBaseGreen_eq_zero hT0 ht,
      integral_periodicBaseGreen_eq_zero hT0 (mem_symInterval_iff.mpr ⟨by linarith, hT0.le⟩),
      sub_zero]
  · rw [cellZeroInt_def]
    have hae : ∀ᵐ r ∂volume, r ∈ Ι (-T) T → periodicTiltedGreen T t r * cellInd j r = 0 := by
      filter_upwards [cellInd_ae_zero_of_le_one hT0 hT1 hj0] with r hr hmem
      rw [hr hmem, mul_zero]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]

/-- For `0 < T ≤ 1` and `t ∈ [-T, T]`, `greensHmmZeroGeneral T M t s` coincides with the
explicit small-period formula `greensHmmZeroSmall T M t s`. -/
theorem greensHmmZeroGeneral_eq_small {T M : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    {t : ℝ} (ht : t ∈ symInterval T) (s : ℝ) :
    greensHmmZeroGeneral T M t s = greensHmmZeroSmall T M t s := by
  rw [greensHmmZeroGeneral_def, greensHmmZeroSmall_def]
  have hsum_zero : (∑ i : jumpIndices T, ∑ j : jumpIndices T,
      cellZeroInt T (i : ℤ) t * (greensMatrixZero T M)⁻¹ i j *
        (1 / (2 * T * M) + periodicTiltedGreen T (j : ℝ) s)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [cellZeroInt_eq_zero_of_le_one hT0 hT1 (i : ℤ) ht, zero_mul, zero_mul]
  rw [hsum_zero, mul_zero, sub_zero, periodicTiltedGreen_eq_sub_zero_of_le_one hT0 hT1,
    periodicBaseGreen_sub_zero_eq hT0]
  ring

end Papers.arxiv_2601_13291
