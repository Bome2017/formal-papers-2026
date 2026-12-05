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

public import Papers.arxiv_2601_13291.GreensGmKernel
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Green's Function $s$-Properties and Solvability of `(simp1)`

Formalizes Proposition `\ref{propg}` items 9–11, Remark `\eqref{vint}`, and the existence,
uniqueness, Green's kernel characterization, and `m = 0` non-uniqueness for Problem `(simp1)`
in Section 4.1 of Cabada–Cambeses-Franco (`arXiv:2601.13291v1`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Papers.arxiv_2601_13291

/-! ### Section 1: Proposition `\ref{propg}` items 9–11 (`s`-variable properties) -/

/-- Endpoint `s`-periodicity: `G_m(t, T) = G_m(t, -T)` for all `t ∈ [-T, T]`. -/
theorem greensGm_periodic_s {T m : ℝ} (hT : 0 < T) :
    ∀ t ∈ symInterval T, greensGm T m t T = greensGm T m t (-T) := by
  intro t ht
  rw [← greensGm_symm T m t T, ← greensGm_symm T m t (-T)]
  exact greensGm_periodic_t hT t ht

/-- By symmetry `G_m(t, s) = G_m(s, t)`, `∂_s G_m(t, s) = ∂_t G_m(s, t)`. -/
theorem greensGm_deriv_s_eq_deriv_t (T m t s : ℝ) :
    deriv (fun y ↦ greensGm T m t y) s = deriv (fun x ↦ greensGm T m x t) s := by
  have hfun : (fun y ↦ greensGm T m t y) = fun x ↦ greensGm T m x t :=
    funext fun y ↦ (greensGm_symm T m t y).symm
  rw [hfun]

/-- For `T > 0` and non-resonant `m`, `s ↦ G_m(t, s)` is differentiable away from `s = t`. -/
theorem greensGm_hasDerivAt_s {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    {t s : ℝ} (hts : t ≠ s) :
    HasDerivAt (fun y ↦ greensGm T m t y) (deriv (fun y ↦ greensGm T m t y) s) s := by
  have hfun : (fun y ↦ greensGm T m t y) = fun x ↦ greensGm T m x t :=
    funext fun y ↦ (greensGm_symm T m t y).symm
  rw [hfun]
  exact greensGm_hasDerivAt_t hT hm hts.symm

/-- Joint continuity of `(t, s) ↦ ∂_s G_m(t, s)` away from the diagonal `t = s`. -/
theorem greensGm_deriv_s_continuousAt {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    {t s : ℝ} (hts : t ≠ s) :
    ContinuousAt (fun p : ℝ × ℝ ↦ deriv (fun y ↦ greensGm T m p.1 y) p.2) (t, s) := by
  have hfun : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ greensGm T m p.1 y) p.2) =
      (fun q : ℝ × ℝ ↦ deriv (fun x ↦ greensGm T m x q.2) q.1) ∘ Prod.swap :=
    funext fun p ↦ greensGm_deriv_s_eq_deriv_t T m p.1 p.2
  rw [hfun]
  exact ContinuousAt.comp (x := (t, s)) (greensGm_deriv_t_continuousAt hT hm hts.symm)
    continuous_swap.continuousAt

/-- For `T > 0` and non-resonant `m`, `∂_s G_m` is continuous off the diagonal on
`[-T, T] × [-T, T]`. -/
theorem greensGm_deriv_s_continuousOn_off_diag {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ greensGm T m p.1 y) p.2)
      {p ∈ symInterval T ×ˢ symInterval T | p.1 ≠ p.2} :=
  fun _p hp ↦ (greensGm_deriv_s_continuousAt hT hm hp.2).continuousWithinAt

/-- Derivative `s`-periodicity: `∂_s G_m(t, T) = ∂_s G_m(t, -T)` for all `t ∈ (-T, T)`. -/
theorem greensGm_deriv_s_periodic {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m) :
    ∀ t ∈ Ioo (-T) T,
      deriv (fun y ↦ greensGm T m t y) T = deriv (fun y ↦ greensGm T m t y) (-T) := by
  intro t ht
  rw [greensGm_deriv_s_eq_deriv_t, greensGm_deriv_s_eq_deriv_t]
  exact greensGm_deriv_t_periodic hT hm t ht

/-- For `t ∈ (-T, T)`, the interior lateral limits of `∂_s G_m(t, ·)` at `T⁻` and `(-T)⁺`
agree with `∂_s G_m(t, T)`. -/
theorem greensGm_deriv_s_periodic_tendsto {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m) :
    ∀ t ∈ Ioo (-T) T,
      Tendsto (fun σ ↦ deriv (fun y ↦ greensGm T m t y) σ) (𝓝[<] T)
        (𝓝 (deriv (fun y ↦ greensGm T m t y) T)) ∧
      Tendsto (fun σ ↦ deriv (fun y ↦ greensGm T m t y) σ) (𝓝[>] (-T))
        (𝓝 (deriv (fun y ↦ greensGm T m t y) T)) := by
  intro t ht
  simp_rw [greensGm_deriv_s_eq_deriv_t]
  exact greensGm_deriv_t_periodic_tendsto hT hm t ht

/-- Lateral left limit `∂_s G_m(t, t⁻)` equals `greensGmSmoothDerivT T m t t - 1`. -/
theorem greensGm_deriv_s_tendsto_left {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    (t : ℝ) :
    Tendsto (fun σ ↦ deriv (fun y ↦ greensGm T m t y) σ) (𝓝[<] t)
      (𝓝 (greensGmSmoothDerivT T m t t - 1)) := by
  simp_rw [greensGm_deriv_s_eq_deriv_t]
  exact greensGm_deriv_t_tendsto_left hT hm t

/-- Lateral right limit `∂_s G_m(t, t⁺)` equals `greensGmSmoothDerivT T m t t`. -/
theorem greensGm_deriv_s_tendsto_right {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    (t : ℝ) :
    Tendsto (fun σ ↦ deriv (fun y ↦ greensGm T m t y) σ) (𝓝[>] t)
      (𝓝 (greensGmSmoothDerivT T m t t)) := by
  simp_rw [greensGm_deriv_s_eq_deriv_t]
  exact greensGm_deriv_t_tendsto_right hT hm t

/-- Lateral limits `∂_s G_m(t, t⁻)` and `∂_s G_m(t, t⁺)` exist and satisfy
`∂_s G_m(t, t⁺) - ∂_s G_m(t, t⁻) = 1` (equivalently `∂_s G_m(t, t⁻) - ∂_s G_m(t, t⁺) = -1`). -/
theorem greensGm_deriv_s_jump {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m) (t : ℝ) :
    ∃ lMinus lPlus : ℝ,
      Tendsto (fun σ ↦ deriv (fun y ↦ greensGm T m t y) σ) (𝓝[<] t) (𝓝 lMinus) ∧
      Tendsto (fun σ ↦ deriv (fun y ↦ greensGm T m t y) σ) (𝓝[>] t) (𝓝 lPlus) ∧
      lPlus - lMinus = 1 :=
  ⟨greensGmSmoothDerivT T m t t - 1, greensGmSmoothDerivT T m t t,
    greensGm_deriv_s_tendsto_left hT hm t,
    greensGm_deriv_s_tendsto_right hT hm t, by ring⟩

/-- Interior lateral limits of `σ ↦ ∂_s G_m(t, σ)` within `[-T, T]` exist and satisfy
`lPlus - lMinus = 1`. -/
theorem greensGm_deriv_s_jump_Ioo {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    {t : ℝ} (_ht : t ∈ Ioo (-T) T) :
    ∃ lMinus lPlus : ℝ,
      Tendsto (fun σ ↦ deriv (fun y ↦ greensGm T m t y) σ)
        (𝓝[Iio t ∩ symInterval T] t) (𝓝 lMinus) ∧
      Tendsto (fun σ ↦ deriv (fun y ↦ greensGm T m t y) σ)
        (𝓝[Ioi t ∩ symInterval T] t) (𝓝 lPlus) ∧
      lPlus - lMinus = 1 :=
  ⟨greensGmSmoothDerivT T m t t - 1, greensGmSmoothDerivT T m t t,
    (greensGm_deriv_s_tendsto_left hT hm t).mono_left (nhdsWithin_mono t inter_subset_left),
    (greensGm_deriv_s_tendsto_right hT hm t).mono_left (nhdsWithin_mono t inter_subset_left),
    by ring⟩

/-- Left boundary limit `∂_s G_m(T, T⁻) = -1 / 2`. -/
theorem greensGm_deriv_s_tendsto_T_left {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m) :
    Tendsto (fun σ ↦ deriv (fun y ↦ greensGm T m T y) σ) (𝓝[<] T) (𝓝 (-1 / 2)) := by
  simp_rw [greensGm_deriv_s_eq_deriv_t]
  exact greensGm_deriv_t_tendsto_T_left hT hm

/-- Right boundary limit `∂_s G_m(-T, (-T)⁺) = 1 / 2`. -/
theorem greensGm_deriv_s_tendsto_negT_right {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) :
    Tendsto (fun σ ↦ deriv (fun y ↦ greensGm T m (-T) y) σ) (𝓝[>] (-T)) (𝓝 (1 / 2)) := by
  simp_rw [greensGm_deriv_s_eq_deriv_t]
  exact greensGm_deriv_t_tendsto_negT_right hT hm

/-- Endpoint periodic-wrap jump `∂_s G_m(-T, (-T)⁺) - ∂_s G_m(T, T⁻) = 1`. -/
theorem greensGm_deriv_s_endpoint_jump {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m) :
    ∃ lNegT lT : ℝ,
      Tendsto (fun σ ↦ deriv (fun y ↦ greensGm T m (-T) y) σ) (𝓝[>] (-T)) (𝓝 lNegT) ∧
      Tendsto (fun σ ↦ deriv (fun y ↦ greensGm T m T y) σ) (𝓝[<] T) (𝓝 lT) ∧
      lNegT - lT = 1 :=
  ⟨1 / 2, -1 / 2, greensGm_deriv_s_tendsto_negT_right hT hm,
    greensGm_deriv_s_tendsto_T_left hT hm, by norm_num⟩

/-- For `T > 0` and non-resonant `m`, `∂_s² G_m(t, s) + m * G_m(t, -s) = 0` away from `s = t`. -/
theorem greensGm_secondDeriv_s_add_mul_neg {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) {t s : ℝ} (hst : s ≠ t) :
    HasDerivAt (fun σ ↦ deriv (fun y ↦ greensGm T m t y) σ) (-m * greensGm T m t (-s)) s := by
  simp_rw [greensGm_deriv_s_eq_deriv_t]
  rw [← greensGm_symm T m t (-s)]
  exact greensGm_secondDeriv_t_add_mul_neg hT hm hst

/-- For `T > 0` and non-resonant `m`, `s ↦ ∂_s G_m(t, s)` is differentiable away from `s = t`. -/
theorem greensGm_hasDerivAt_s_deriv {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    {t s : ℝ} (hst : s ≠ t) :
    HasDerivAt (fun σ ↦ deriv (fun y ↦ greensGm T m t y) σ)
      (deriv (fun σ ↦ deriv (fun y ↦ greensGm T m t y) σ) s) s := by
  have h := greensGm_secondDeriv_s_add_mul_neg hT hm hst
  rwa [h.deriv]

/-- For `T > 0` and non-resonant `m`, `∂_s² G_m` is continuous off the diagonal on
`[-T, T] × [-T, T]`. -/
theorem greensGm_secondDeriv_s_continuousOn_off_diag {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun σ ↦ deriv (fun y ↦ greensGm T m p.1 y) σ) p.2)
      {p ∈ symInterval T ×ˢ symInterval T | p.1 ≠ p.2} := by
  have hc : Continuous (fun p : ℝ × ℝ ↦ -m * greensGm T m p.1 (-p.2)) :=
    continuous_const.mul
      ((greensGm_continuous T m).comp (continuous_fst.prodMk continuous_snd.neg))
  exact hc.continuousOn.congr fun p hp ↦
    (greensGm_secondDeriv_s_add_mul_neg hT hm hp.2.symm).deriv

/-! ### Section 2: Parametric continuity and integral identity `\eqref{vint}` -/

private lemma continuous_integral_greensGm_mul {T m : ℝ} (hT : 0 < T)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T)) :
    Continuous (fun t : ℝ ↦ ∫ s in (-T)..T, greensGm T m t s * σ s) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hK_bd : ∃ M : ℝ, ∀ p ∈ Icc (t₀ - 1) (t₀ + 1) ×ˢ symInterval T,
      ‖Function.uncurry (greensGm T m) p‖ ≤ M := by
    rw [symInterval_def]
    exact (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (greensGm_continuous T m).continuousOn
  obtain ⟨M, hM⟩ := hK_bd
  have hσ_int : IntervalIntegrable σ volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]
    exact hσ
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun s ↦ M * ‖σ s‖) ?_ ?_
    (hσ_int.norm.const_mul M) ?_
  · refine Eventually.of_forall fun t ↦ ?_
    have hcont : Continuous (fun s ↦ greensGm T m t s) :=
      (greensGm_continuous T m).comp (continuous_const.prodMk continuous_id)
    rw [uIoc_of_le (by linarith)]
    exact hcont.aestronglyMeasurable.mul hσ_int.1.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)]
      with t ht
    refine Eventually.of_forall fun s hs ↦ ?_
    have hs_mem : s ∈ symInterval T := by
      rw [uIoc_of_le (by linarith)] at hs
      exact mem_symInterval_iff.mpr ⟨hs.1.le, hs.2⟩
    have hbd := hM (t, s) ⟨⟨ht.1.le, ht.2.le⟩, hs_mem⟩
    rw [Real.norm_eq_abs] at hbd ⊢
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hbd (abs_nonneg (σ s))
  · refine Eventually.of_forall fun s _ ↦ ?_
    have hcont : Continuous (fun t ↦ greensGm T m t s) :=
      (greensGm_continuous T m).comp (continuous_id.prodMk continuous_const)
    exact hcont.continuousAt.mul continuousAt_const

private lemma integral_greensGm_eq_inv_Ioo {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    {t : ℝ} (ht : t ∈ Ioo (-T) T) :
    (∫ s in (-T)..T, greensGm T m t s) = 1 / m := by
  let g : ℝ → ℝ := fun σ ↦ deriv (fun y ↦ greensGm T m t y) σ
  let f : ℝ → ℝ := fun σ ↦ -m * greensGm T m t (-σ)
  have hf_cont : Continuous f :=
    continuous_const.mul ((greensGm_continuous T m).comp (continuous_const.prodMk continuous_neg))
  have hderiv : ∀ σ : ℝ, σ ≠ t → HasDerivAt g (f σ) σ :=
    fun σ hσ ↦ greensGm_secondDeriv_s_add_mul_neg hT hm hσ
  have hper_lim := greensGm_deriv_s_periodic_tendsto hT hm t ht
  have hper_eq : g T = g (-T) := greensGm_deriv_s_periodic hT hm t ht
  have hint1 : ∫ σ in (-T)..t, f σ =
      (greensGmSmoothDerivT T m t t - 1) - g (-T) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht.1
      (fun σ hσ ↦ hderiv σ hσ.2.ne) (hf_cont.intervalIntegrable (-T) t)
      (by simpa [g, hper_eq] using hper_lim.2)
      (greensGm_deriv_s_tendsto_left hT hm t)
  have hint2 : ∫ σ in t..T, f σ =
      g T - greensGmSmoothDerivT T m t t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht.2
      (fun σ hσ ↦ hderiv σ hσ.1.ne') (hf_cont.intervalIntegrable t T)
      (greensGm_deriv_s_tendsto_right hT hm t) hper_lim.1
  have hsum : ∫ σ in (-T)..T, f σ = -1 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable (-T) t)
      (hf_cont.intervalIntegrable t T), hint1, hint2, hper_eq]
    ring
  have hcomp : ∫ σ in (-T)..T, f σ = -m * ∫ s in (-T)..T, greensGm T m t s := by
    have hneg : (∫ σ in (-T)..T, greensGm T m t (-σ)) = ∫ s in (-T)..T, greensGm T m t s := by
      simp [intervalIntegral.integral_comp_neg]
    calc
      (∫ σ in (-T)..T, f σ) = -m * ∫ σ in (-T)..T, greensGm T m t (-σ) :=
        intervalIntegral.integral_const_mul (-m) (fun σ ↦ greensGm T m t (-σ))
      _ = -m * ∫ s in (-T)..T, greensGm T m t s := by rw [hneg]
  have hm_ne : m ≠ 0 := hm.ne_zero
  have hmul : -m * ∫ s in (-T)..T, greensGm T m t s = -1 := hcomp.symm.trans hsum
  field_simp [hm_ne]
  linarith

/-- Integral identity `\eqref{vint}`: `∫_{-T}^T G_m(t, s) ds = 1 / m` for all `t ∈ [-T, T]`. -/
theorem integral_greensGm_eq_inv {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m) :
    ∀ t ∈ symInterval T, (∫ s in (-T)..T, greensGm T m t s) = 1 / m := by
  let F : ℝ → ℝ := fun t ↦ ∫ s in (-T)..T, greensGm T m t s
  have hF_cont : Continuous F := by
    have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (symInterval T) := by
      rw [symInterval_def]
      exact continuousOn_const.integrableOn_Icc
    simpa [F, mul_one] using continuous_integral_greensGm_mul hT h1
  have hF_eq : Set.EqOn F (fun _ ↦ 1 / m) (Ioo (-T) T) :=
    fun t ht ↦ integral_greensGm_eq_inv_Ioo hT hm ht
  have hcl : symInterval T ⊆ closure (Ioo (-T) T) := by
    rw [closure_Ioo (by linarith : (-T : ℝ) ≠ T), symInterval_def]
  exact fun t ht ↦ hF_eq.closure hF_cont continuous_const (hcl ht)

/-! ### Section 3: Existence, uniqueness, and Green's kernel characterization for `(simp1)` -/

private def gmDerivT (T m t s : ℝ) : ℝ :=
  if t < s then
    greensGmSmoothDerivT T m t s -
      (Real.cos (Real.sqrt |m| * (t - s)) + Real.cosh (Real.sqrt |m| * (t - s))) / 2
  else greensGmSmoothDerivT T m t s

private lemma gmDerivT_eq_deriv {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    {t s : ℝ} (hts : t ≠ s) :
    gmDerivT T m t s = deriv (fun x ↦ greensGm T m x s) t := by
  rcases lt_or_gt_of_ne hts with hlt | hgt
  · rw [gmDerivT, ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
      greensGm_deriv_t_eq_smooth_sub_of_lt hT hm hlt]
  · rw [gmDerivT, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le),
      greensGm_deriv_t_eq_smooth_of_gt hT hm hgt]

private lemma gmDerivT_measurable (T m : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ gmDerivT T m p.1 p.2) := by
  have h1 : Measurable (fun p : ℝ × ℝ ↦ greensGmSmoothDerivT T m p.1 p.2) :=
    (continuous_greensGmSmoothDerivT T m).measurable
  have h2 : Measurable (fun p : ℝ × ℝ ↦
      (Real.cos (Real.sqrt |m| * (p.1 - p.2)) +
        Real.cosh (Real.sqrt |m| * (p.1 - p.2))) / 2) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦
        (Real.cos (Real.sqrt |m| * (p.1 - p.2)) +
          Real.cosh (Real.sqrt |m| * (p.1 - p.2))) / 2) := by
      fun_prop
    exact hc.measurable
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    isOpen_lt continuous_fst continuous_snd |>.measurableSet
  exact Measurable.ite hs (h1.sub h2) h1

private lemma gmDerivT_continuousAt {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    {t s : ℝ} (hts : t ≠ s) :
    ContinuousAt (fun p : ℝ × ℝ ↦ gmDerivT T m p.1 p.2) (t, s) := by
  refine (greensGm_deriv_t_continuousAt hT hm hts).congr ?_
  filter_upwards [(isOpen_ne.preimage (continuous_fst.sub continuous_snd)).mem_nhds
    (sub_ne_zero.mpr hts)] with p hp
  exact (gmDerivT_eq_deriv hT hm (sub_ne_zero.mp hp)).symm

private lemma gmDerivT_exists_bound (T m a b c d : ℝ) :
    ∃ C : ℝ, ∀ r ∈ Icc a b, ∀ s ∈ Icc c d, ‖gmDerivT T m r s‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((continuous_greensGmSmoothDerivT T m).continuousOn (s := Icc a b ×ˢ Icc c d))
  have hc2 : Continuous (fun p : ℝ × ℝ ↦
      (Real.cos (Real.sqrt |m| * (p.1 - p.2)) +
        Real.cosh (Real.sqrt |m| * (p.1 - p.2))) / 2) := by
    fun_prop
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hc2.continuousOn (s := Icc a b ×ˢ Icc c d))
  refine ⟨max C₁ 0 + max C₂ 0, fun r hr s hs ↦ ?_⟩
  have h1 : ‖greensGmSmoothDerivT T m r s‖ ≤ max C₁ 0 :=
    (hC₁ (r, s) ⟨hr, hs⟩).trans (le_max_left _ _)
  have h2 : ‖(Real.cos (Real.sqrt |m| * (r - s)) +
      Real.cosh (Real.sqrt |m| * (r - s))) / 2‖ ≤ max C₂ 0 :=
    (hC₂ (r, s) ⟨hr, hs⟩).trans (le_max_left _ _)
  dsimp only [gmDerivT]
  split_ifs
  · exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  · exact h1.trans (le_add_of_nonneg_right (le_max_right _ _))

private lemma integrableOn_prod_kernel_mul {T : ℝ} (hT : 0 < T)
    {K : ℝ → ℝ → ℝ} (hK_meas : Measurable (fun p : ℝ × ℝ ↦ K p.1 p.2))
    {a b C : ℝ} (hK_bd : ∀ r ∈ uIcc a b, ∀ s ∈ symInterval T, ‖K r s‖ ≤ C)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ K p.1 p.2 * σ p.2) (uIoc a b ×ˢ uIoc (-T) T) := by
  have hmem : ∀ᵐ p ∂((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc (-T) T))),
      p ∈ uIoc a b ×ˢ uIoc (-T) T := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ae_restrict_mem (measurableSet_uIoc.prod measurableSet_uIoc)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hσ_uIoc : IntegrableOn σ (uIoc (-T) T) := by
    refine hσ.mono_set ?_
    rw [uIoc_of_le (by linarith), symInterval_def]
    exact Ioc_subset_Icc_self
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 * σ p.2)
      ((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc (-T) T))) :=
    hK_meas.aestronglyMeasurable.mul hσ_uIoc.aestronglyMeasurable.comp_snd
  have hdom : Integrable (fun p : ℝ × ℝ ↦ max C 0 * ‖σ p.2‖)
      ((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc (-T) T))) :=
    (hσ_uIoc.norm.const_mul (max C 0)).comp_snd _
  refine hdom.mono' hmeas ?_
  filter_upwards [hmem] with p hp
  have hp1 : p.1 ∈ uIcc a b := uIoc_subset_uIcc hp.1
  have hp2_mem : p.2 ∈ Ι (-T) T := hp.2
  rw [uIoc_of_le (by linarith)] at hp2_mem
  have hp2 : p.2 ∈ symInterval T := mem_symInterval_iff.mpr ⟨hp2_mem.1.le, hp2_mem.2⟩
  have hbd : ‖K p.1 p.2‖ ≤ max C 0 := (hK_bd p.1 hp1 p.2 hp2).trans (le_max_left _ _)
  calc
    ‖K p.1 p.2 * σ p.2‖ = ‖K p.1 p.2‖ * ‖σ p.2‖ := norm_mul _ _
    _ ≤ max C 0 * ‖σ p.2‖ := mul_le_mul_of_nonneg_right hbd (norm_nonneg _)

private lemma continuous_integral_gmDerivT_mul {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) {σ : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T)) :
    Continuous (fun r : ℝ ↦ ∫ s in (-T)..T, gmDerivT T m r s * σ s) := by
  rw [continuous_iff_continuousAt]
  intro r₀
  obtain ⟨C, hC⟩ := gmDerivT_exists_bound T m (r₀ - 1) (r₀ + 1) (-T) T
  have hσ_int : IntervalIntegrable σ volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]
    exact hσ
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun s ↦ C * ‖σ s‖) ?_ ?_
    (hσ_int.norm.const_mul C) ?_
  · refine Eventually.of_forall fun r ↦ ?_
    have hmeas : Measurable (fun s ↦ gmDerivT T m r s) :=
      (gmDerivT_measurable T m).comp (measurable_const.prodMk measurable_id)
    rw [uIoc_of_le (by linarith)]
    exact hmeas.aestronglyMeasurable.mul hσ_int.1.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds (by linarith : r₀ - 1 < r₀) (by linarith : r₀ < r₀ + 1)]
      with r hr
    refine Eventually.of_forall fun s hs ↦ ?_
    have hs_mem : s ∈ Icc (-T) T := by
      rw [uIoc_of_le (by linarith)] at hs
      exact ⟨hs.1.le, hs.2⟩
    have hbd := hC r ⟨hr.1.le, hr.2.le⟩ s hs_mem
    rw [Real.norm_eq_abs] at hbd ⊢
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hbd (abs_nonneg (σ s))
  · have hne : ∀ᵐ s ∂volume, s ≠ r₀ := by
      rw [ae_iff]
      simp [measure_singleton]
    filter_upwards [hne] with s hs _
    have hc : ContinuousAt (fun r ↦ gmDerivT T m r s) r₀ :=
      ContinuousAt.comp (f := fun r ↦ (r, s)) (x := r₀)
        (gmDerivT_continuousAt hT hm hs.symm) (continuousAt_id.prodMk continuousAt_const)
    exact hc.mul continuousAt_const

private lemma intervalIntegral_gmDerivT {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    (a b s : ℝ) :
    ∫ r in a..b, gmDerivT T m r s = greensGm T m b s - greensGm T m a s := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this b a (le_of_not_ge hab), neg_sub]
  let G : ℝ → ℝ := fun r ↦ greensGm T m r s
  have hG_cont : Continuous G :=
    (greensGm_continuous T m).comp (continuous_id.prodMk continuous_const)
  have hG_deriv : ∀ r : ℝ, r ≠ s → HasDerivAt G (gmDerivT T m r s) r := by
    intro r hrs
    rw [gmDerivT_eq_deriv hT hm hrs]
    exact greensGm_hasDerivAt_t hT hm hrs
  have hint_sub : ∀ x y : ℝ, x ≤ y → IntervalIntegrable (fun r ↦ gmDerivT T m r s) volume x y := by
    intro x y hxy
    obtain ⟨C, hC⟩ := gmDerivT_exists_bound T m x y s s
    have hmeas : Measurable (fun r ↦ gmDerivT T m r s) :=
      (gmDerivT_measurable T m).comp (measurable_id.prodMk measurable_const)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
    refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hC r (Ioc_subset_Icc_self hr) s ⟨le_rfl, le_rfl⟩
  by_cases hs : s ∈ Ioo a b
  · have h1 : ∫ r in a..s, gmDerivT T m r s = G s - G a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le hG_cont.continuousOn
        (fun r hr ↦ hG_deriv r hr.2.ne) (hint_sub a s hs.1.le)
    have h2 : ∫ r in s..b, gmDerivT T m r s = G b - G s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2.le hG_cont.continuousOn
        (fun r hr ↦ hG_deriv r hr.1.ne') (hint_sub s b hs.2.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_sub a s hs.1.le)
      (hint_sub s b hs.2.le), h1, h2]
    ring
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hG_cont.continuousOn
      (fun r hr ↦ hG_deriv r (fun h ↦ hs (h ▸ hr))) (hint_sub a b hab)

private lemma intervalIntegral_secondDeriv_gmDerivT {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) {a b s : ℝ} (hab : a ≤ b) (hsa : s ≠ a) (hsb : s ≠ b) :
    ∫ r in a..b, (-m * greensGm T m (-r) s) =
      gmDerivT T m b s - gmDerivT T m a s - if s ∈ Ioo a b then 1 else 0 := by
  let g : ℝ → ℝ := fun r ↦ gmDerivT T m r s
  let f : ℝ → ℝ := fun r ↦ -m * greensGm T m (-r) s
  have hf_cont : Continuous f :=
    continuous_const.mul ((greensGm_continuous T m).comp (continuous_neg.prodMk continuous_const))
  have hderiv : ∀ r : ℝ, r ≠ s → HasDerivAt g (f r) r := by
    intro r hrs
    have hd := greensGm_secondDeriv_t_add_mul_neg hT hm hrs
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hrs] with τ hτ
    exact gmDerivT_eq_deriv hT hm hτ
  have hg_cont : ∀ x : ℝ, x ≠ s → ContinuousAt g x := fun x hxs ↦
    ContinuousAt.comp (f := fun r ↦ (r, s)) (x := x)
      (gmDerivT_continuousAt hT hm hxs) (continuousAt_id.prodMk continuousAt_const)
  have hleft : Tendsto g (𝓝[<] s) (𝓝 (greensGmSmoothDerivT T m s s - 1)) := by
    refine (greensGm_deriv_t_tendsto_left hT hm s).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (gmDerivT_eq_deriv hT hm (mem_Iio.mp hτ).ne).symm
  have hright : Tendsto g (𝓝[>] s) (𝓝 (greensGmSmoothDerivT T m s s)) := by
    refine (greensGm_deriv_t_tendsto_right hT hm s).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (gmDerivT_eq_deriv hT hm (mem_Ioi.mp hτ).ne').symm
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · by_cases hs : s ∈ Ioo a b
    · have h1 : ∫ r in a..s, f r = (greensGmSmoothDerivT T m s s - 1) - g a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hs.1
          (fun r hr ↦ hderiv r hr.2.ne) (hf_cont.intervalIntegrable a s)
          ((hg_cont a hsa.symm).tendsto.mono_left nhdsWithin_le_nhds) hleft
      have h2 : ∫ r in s..b, f r = g b - greensGmSmoothDerivT T m s s :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hs.2
          (fun r hr ↦ hderiv r hr.1.ne') (hf_cont.intervalIntegrable s b)
          hright ((hg_cont b hsb.symm).tendsto.mono_left nhdsWithin_le_nhds)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable a s) (hf_cont.intervalIntegrable s b), h1, h2]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs), sub_zero]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt
        (fun r hr ↦ hderiv r (fun h ↦ hs (h ▸ hr))) (hf_cont.intervalIntegrable a b)
        ((hg_cont a hsa.symm).tendsto.mono_left nhdsWithin_le_nhds)
        ((hg_cont b hsb.symm).tendsto.mono_left nhdsWithin_le_nhds)

private lemma integral_greensGm_mul_sub {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T)) (a b : ℝ) :
    (∫ s in (-T)..T, greensGm T m b s * σ s) - (∫ s in (-T)..T, greensGm T m a s * σ s) =
      ∫ r in a..b, ∫ s in (-T)..T, gmDerivT T m r s * σ s := by
  have hσ_int : IntervalIntegrable σ volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]
    exact hσ
  have hint_fn : ∀ x : ℝ, IntervalIntegrable (fun s ↦ greensGm T m x s * σ s) volume (-T) T := by
    intro x
    have hcont : Continuous (fun s ↦ greensGm T m x s) :=
      (greensGm_continuous T m).comp (continuous_const.prodMk continuous_id)
    exact hσ_int.continuousOn_mul hcont.continuousOn
  rw [← intervalIntegral.integral_sub (hint_fn b) (hint_fn a)]
  have hsub : ∀ s : ℝ, greensGm T m b s * σ s - greensGm T m a s * σ s =
      ∫ r in a..b, gmDerivT T m r s * σ s := by
    intro s
    rw [← sub_mul, ← intervalIntegral_gmDerivT hT hm a b s,
      ← intervalIntegral.integral_mul_const]
  simp_rw [hsub]
  obtain ⟨C, hC⟩ := gmDerivT_exists_bound T m (min a b) (max a b) (-T) T
  have hprod : IntegrableOn (Function.uncurry (fun r s ↦ gmDerivT T m r s * σ s))
      (uIoc a b ×ˢ uIoc (-T) T) := by
    refine integrableOn_prod_kernel_mul hT (gmDerivT_measurable T m) (C := C) ?_ hσ
    intro r hr s hs
    rw [uIcc, mem_Icc] at hr
    rw [mem_symInterval_iff] at hs
    exact hC r hr s hs
  exact (intervalIntegral_intervalIntegral_swap hprod).symm

private lemma integral_greensGm_mul_hasDerivAt {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) {σ : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T)) (t : ℝ) :
    HasDerivAt (fun x ↦ ∫ s in (-T)..T, greensGm T m x s * σ s)
      (∫ s in (-T)..T, gmDerivT T m t s * σ s) t := by
  let v : ℝ → ℝ := fun x ↦ ∫ s in (-T)..T, greensGm T m x s * σ s
  let w : ℝ → ℝ := fun r ↦ ∫ s in (-T)..T, gmDerivT T m r s * σ s
  have hw_cont : Continuous w := continuous_integral_gmDerivT_mul hT hm hσ
  have hfun : v = fun x ↦ v 0 + ∫ r in 0..x, w r := by
    ext x
    have hsub := integral_greensGm_mul_sub hT hm hσ 0 x
    dsimp only [v, w] at hsub ⊢
    linarith
  have hd : HasDerivAt (fun x ↦ v 0 + ∫ r in 0..x, w r) (w t) t :=
    (hw_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (v 0)
  rwa [← hfun] at hd

private lemma gmDerivT_integral_sub {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T)) {a b : ℝ}
    (hTa : -T ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    (∫ s in (-T)..T, gmDerivT T m b s * σ s) - (∫ s in (-T)..T, gmDerivT T m a s * σ s) =
      ∫ r in a..b, (-m * (∫ s in (-T)..T, greensGm T m (-r) s * σ s) + σ r) := by
  have hint_w : ∀ x : ℝ, IntervalIntegrable (fun s ↦ gmDerivT T m x s * σ s) volume (-T) T := by
    intro x
    obtain ⟨C, hC⟩ := gmDerivT_exists_bound T m x x (-T) T
    have hmeas : Measurable (fun s ↦ gmDerivT T m x s) :=
      (gmDerivT_measurable T m).comp (measurable_const.prodMk measurable_id)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hσ_Ioc : IntegrableOn σ (Ioc (-T) T) :=
      hσ.mono_set (by rw [symInterval_def]; exact Ioc_subset_Icc_self)
    refine (hσ_Ioc.norm.const_mul (max C 0)).mono'
      (hmeas.aestronglyMeasurable.mul hσ_Ioc.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hbd : ‖gmDerivT T m x s‖ ≤ max C 0 :=
      (hC x ⟨le_rfl, le_rfl⟩ s (Ioc_subset_Icc_self hs)).trans (le_max_left _ _)
    calc
      ‖gmDerivT T m x s * σ s‖ = ‖gmDerivT T m x s‖ * ‖σ s‖ := norm_mul _ _
      _ ≤ max C 0 * ‖σ s‖ := mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  let K : ℝ → ℝ → ℝ := fun r s ↦ -m * greensGm T m (-r) s
  have hK_cont : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2) :=
    continuous_const.mul
      ((greensGm_continuous T m).comp (continuous_fst.neg.prodMk continuous_snd))
  have hK_bd : ∃ C : ℝ, ∀ r ∈ uIcc a b, ∀ s ∈ symInterval T, ‖K r s‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_uIcc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hK_cont.continuousOn (s := uIcc a b ×ˢ Icc (-T) T))
    refine ⟨C, fun r hr s hs ↦ ?_⟩
    rw [symInterval_def] at hs
    exact hC (r, s) ⟨hr, hs⟩
  obtain ⟨C, hC⟩ := hK_bd
  have hprod : IntegrableOn (Function.uncurry (fun r s ↦ K r s * σ s))
      (uIoc a b ×ˢ uIoc (-T) T) :=
    integrableOn_prod_kernel_mul hT hK_cont.measurable hC hσ
  have hswap := intervalIntegral_intervalIntegral_swap hprod
  have hI_int : IntervalIntegrable (fun s ↦ ∫ r in a..b, K r s * σ s) volume (-T) T := by
    have hprod' : Integrable (fun p : ℝ × ℝ ↦ K p.1 p.2 * σ p.2)
        ((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc (-T) T))) := by
      rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod
    have hright := hprod'.integral_prod_right
    rw [uIoc_of_le (by linarith : -T ≤ T)] at hright
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    refine hright.congr ?_
    filter_upwards with s
    rw [intervalIntegral.integral_of_le hab, uIoc_of_le hab]
  have hind_int : IntervalIntegrable (Set.indicator (Ioc a b) σ) volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact (hσ.mono_set (by rw [symInterval_def]; exact Ioc_subset_Icc_self)).indicator
      measurableSet_Ioc
  have hae : ∀ᵐ s ∂volume, s ∈ Ι (-T) T →
      (gmDerivT T m b s - gmDerivT T m a s) * σ s =
        (∫ r in a..b, K r s * σ s) + Set.indicator (Ioc a b) σ s := by
    have hne : ∀ᵐ s ∂volume, s ≠ a ∧ s ≠ b := by
      have ha : ∀ᵐ s ∂volume, s ≠ a := by rw [ae_iff]; simp [measure_singleton]
      have hb : ∀ᵐ s ∂volume, s ≠ b := by rw [ae_iff]; simp [measure_singleton]
      exact ha.and hb
    filter_upwards [hne] with s ⟨hsa, hsb⟩ _
    have hid := intervalIntegral_secondDeriv_gmDerivT hT hm hab hsa hsb
    have hs_iff : s ∈ Ioo a b ↔ s ∈ Ioc a b := ⟨fun h ↦ ⟨h.1, h.2.le⟩,
      fun h ↦ ⟨h.1, lt_of_le_of_ne h.2 hsb⟩⟩
    have hind : (if s ∈ Ioo a b then (1 : ℝ) else 0) * σ s = Set.indicator (Ioc a b) σ s := by
      by_cases hs : s ∈ Ioc a b
      · have hs' : s ∈ Ioo a b := hs_iff.mpr hs
        simp [hs, hs']
      · have hs' : s ∉ Ioo a b := fun h ↦ hs (hs_iff.mp h)
        simp [hs, hs']
    have hmul : (gmDerivT T m b s - gmDerivT T m a s) * σ s =
        (∫ r in a..b, K r s) * σ s + (if s ∈ Ioo a b then (1 : ℝ) else 0) * σ s := by
      have : gmDerivT T m b s - gmDerivT T m a s =
          (∫ r in a..b, K r s) + if s ∈ Ioo a b then 1 else 0 := by
        linarith [hid]
      rw [this, add_mul]
    rw [hmul, hind, ← intervalIntegral.integral_mul_const]
  have hsum1 : (∫ s in (-T)..T, gmDerivT T m b s * σ s) -
      (∫ s in (-T)..T, gmDerivT T m a s * σ s) =
      (∫ s in (-T)..T, ∫ r in a..b, K r s * σ s) +
        (∫ s in (-T)..T, Set.indicator (Ioc a b) σ s) := by
    rw [← intervalIntegral.integral_sub (hint_w b) (hint_w a)]
    simp_rw [← sub_mul]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_add hI_int hind_int]
  have hind_eq : (∫ s in (-T)..T, Set.indicator (Ioc a b) σ s) = ∫ s in a..b, σ s := by
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc hTa hbT),
      ← intervalIntegral.integral_of_le hab]
  have h1_eq : (∫ s in (-T)..T, ∫ r in a..b, K r s * σ s) =
      ∫ r in a..b, (-m * ∫ s in (-T)..T, greensGm T m (-r) s * σ s) := by
    rw [← hswap]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp_rw [K, mul_assoc]
    exact intervalIntegral.integral_const_mul (-m) (fun s ↦ greensGm T m (-r) s * σ s)
  have h_vint : IntervalIntegrable (fun r ↦ -m * ∫ s in (-T)..T, greensGm T m (-r) s * σ s)
      volume a b := by
    have hvc : Continuous (fun r ↦ -m * ∫ s in (-T)..T, greensGm T m (-r) s * σ s) :=
      continuous_const.mul ((continuous_integral_greensGm_mul hT hσ).comp continuous_neg)
    exact hvc.intervalIntegrable a b
  have hσ_ab : IntervalIntegrable σ volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hσ.mono_set
      (by rw [symInterval_def]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc hTa hbT))
  rw [hsum1, h1_eq, hind_eq, ← intervalIntegral.integral_add h_vint hσ_ab]

/-- The Green's function integral `v(t) = ∫_{-T}^T G_m(t, s) σ(s) ds` solves the `W^{2,1}`
reflection problem `(tot1)` with `M = 0` for every `σ ∈ L¹(I)`. -/
theorem isLinearSolW21_integral_greensGm {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T)) :
    IsLinearSolW21 T m 0 σ (fun t ↦ ∫ s in (-T)..T, greensGm T m t s * σ s) := by
  let v : ℝ → ℝ := fun t ↦ ∫ s in (-T)..T, greensGm T m t s * σ s
  let w : ℝ → ℝ := fun r ↦ ∫ s in (-T)..T, gmDerivT T m r s * σ s
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (w t) t :=
    fun t ↦ integral_greensGm_mul_hasDerivAt hT hm hσ t
  have hderiv_eq : deriv v = w := funext fun t ↦ (hv_deriv t).deriv
  have hv_diff : Differentiable ℝ v := fun t ↦ (hv_deriv t).differentiableAt
  have hw_cont : Continuous w := continuous_integral_gmDerivT_mul hT hm hσ
  have hv_c1 : ContDiffOn ℝ 1 v (symInterval T) := by
    refine (contDiff_one_iff_deriv.mpr ⟨hv_diff, ?_⟩).contDiffOn
    rwa [hderiv_eq]
  let φ : ℝ → ℝ := fun r ↦ -m * v (-r) + σ r
  have hφ_int : IntervalIntegrable φ volume (-T) T := by
    have hσ_int : IntervalIntegrable σ volume (-T) T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]
      exact hσ
    have hvc : Continuous (fun r ↦ -m * v (-r)) :=
      continuous_const.mul ((continuous_integral_greensGm_mul hT hσ).comp continuous_neg)
    exact (hvc.intervalIntegrable (-T) T).add hσ_int
  have hderiv_int : ∀ t ∈ symInterval T, deriv v t = w (-T) + ∫ r in (-T)..t, φ r := by
    intro t ht
    rw [mem_symInterval_iff] at ht
    have hsub := gmDerivT_integral_sub hT hm hσ (le_refl (-T)) ht.1 ht.2
    rw [hderiv_eq]
    dsimp only [w, v, φ] at hsub ⊢
    linarith
  have hac_prim : AbsolutelyContinuousOnInterval (fun t ↦ w (-T) + ∫ r in (-T)..t, φ r) (-T) T :=
    (contDiffOn_const (c := w (-T))).absolutelyContinuousOnInterval.add
      (hφ_int.absolutelyContinuousOnInterval_intervalIntegral
        (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩))
  have hac_deriv : AbsolutelyContinuousOnInterval (deriv v) (-T) T := by
    refine hac_prim.congr fun t ht ↦ ?_
    rw [uIcc_of_le (by linarith), ← symInterval_def] at ht
    exact (hderiv_int t ht).symm
  have hae_deriv2 : ∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv v) (σ t - m * v (-t) - 0 * v (piecewiseArg t)) t := by
    have hne : ∀ᵐ t ∂volume, t ≠ -T ∧ t ≠ T := by
      have h1 : ∀ᵐ t ∂volume, t ≠ -T := by rw [ae_iff]; simp [measure_singleton]
      have h2 : ∀ᵐ t ∂volume, t ≠ T := by rw [ae_iff]; simp [measure_singleton]
      exact h1.and h2
    have hldt := hφ_int.ae_hasDerivAt_integral
    have hmem : ∀ᵐ t ∂volume.restrict (symInterval T), t ∈ symInterval T :=
      ae_restrict_mem (by rw [symInterval_def]; exact measurableSet_Icc)
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_of_ae hldt, hmem]
      with t ⟨ht1, ht2⟩ ht_ldt ht_mem
    rw [mem_symInterval_iff] at ht_mem
    have ht_Ioo : t ∈ Ioo (-T) T :=
      ⟨lt_of_le_of_ne ht_mem.1 ht1.symm, lt_of_le_of_ne ht_mem.2 ht2⟩
    have ht_uIcc : t ∈ uIcc (-T) T := by
      rw [uIcc_of_le (by linarith)]
      exact Ioo_subset_Icc_self ht_Ioo
    have hnt_uIcc : (-T : ℝ) ∈ uIcc (-T) T := by
      rw [uIcc_of_le (by linarith)]
      exact ⟨le_rfl, by linarith⟩
    have hprim := (hasDerivAt_const t (w (-T))).add (ht_ldt ht_uIcc (-T) hnt_uIcc)
    have hprim' : HasDerivAt (fun x ↦ w (-T) + ∫ r in (-T)..x, φ r) (σ t - m * v (-t) -
        0 * v (piecewiseArg t)) t := by
      convert hprim using 1
      dsimp only [φ]
      ring
    refine hprim'.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with x hx
    exact hderiv_int x (mem_symInterval_iff.mpr ⟨hx.1.le, hx.2.le⟩)
  have hbc1 : v T = v (-T) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by linarith), ← symInterval_def] at hs
    rw [greensGm_periodic_t hT s hs]
  have hbc2 : deriv v (-T) = deriv v T := by
    rw [hderiv_eq]
    have hae : ∀ᵐ s ∂volume, s ∈ Ι (-T) T →
        gmDerivT T m (-T) s * σ s = gmDerivT T m T s * σ s := by
      have hne : ∀ᵐ s ∂volume, s ≠ -T ∧ s ≠ T := by
        have h1 : ∀ᵐ s ∂volume, s ≠ -T := by rw [ae_iff]; simp [measure_singleton]
        have h2 : ∀ᵐ s ∂volume, s ≠ T := by rw [ae_iff]; simp [measure_singleton]
        exact h1.and h2
      filter_upwards [hne] with s ⟨hs1, hs2⟩ hs
      rw [uIoc_of_le (by linarith)] at hs
      have hs_Ioo : s ∈ Ioo (-T) T := ⟨hs.1, lt_of_le_of_ne hs.2 hs2⟩
      rw [gmDerivT_eq_deriv hT hm hs1.symm, gmDerivT_eq_deriv hT hm hs2.symm,
        greensGm_deriv_t_periodic hT hm s hs_Ioo]
    exact intervalIntegral.integral_congr_ae hae
  exact (isLinearSolW21_iff).mpr ⟨(isW21On_iff).mpr ⟨hv_c1, hac_deriv⟩, hae_deriv2, hbc1, hbc2⟩

/-- For non-resonant `m` and `σ ∈ L¹(I)`, `v(t) = ∫_{-T}^T G_m(t, s) σ(s) ds` is a solution
of Problem `(simp1)`. -/
theorem isSimpBVP1Sol_integral_greensGm {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T)) :
    IsSimpBVP1Sol T m σ (fun t ↦ ∫ s in (-T)..T, greensGm T m t s * σ s) :=
  (isSimpBVP1Sol_iff).mpr (isLinearSolW21_integral_greensGm hT hm hσ)

/-- When `σ ∈ Λ` and `m` is non-resonant, `v(t) = ∫_{-T}^T G_m(t, s) σ(s) ds` is a solution of
`(tot1)` with `M = 0` in `Ω²`. -/
theorem isLinearBVP1Sol_integral_greensGm {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    {σ : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T)) (hσL : σ ∈ LambdaSpace T) :
    IsLinearBVP1Sol T m 0 σ (fun t ↦ ∫ s in (-T)..T, greensGm T m t s * σ s) :=
  isLinearBVP1Sol_of_isLinearSolW21_of_lambdaSpace (isLinearSolW21_integral_greensGm hT hm hσ) hσL

private lemma isSimpBVP1Sol_eq_integral_greensGm_Ioo {T m : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) {σ v : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T))
    (hv : IsSimpBVP1Sol T m σ v) {t : ℝ} (ht : t ∈ Ioo (-T) T) :
    v t = ∫ s in (-T)..T, greensGm T m t s * σ s := by
  rw [isSimpBVP1Sol_iff, isLinearSolW21_iff, isW21On_iff] at hv
  rcases hv with ⟨⟨hv_c1, hdv_ac⟩, hae, hbc1, hbc2⟩
  let G : ℝ → ℝ := fun s ↦ greensGm T m t s
  let g : ℝ → ℝ := fun s ↦ deriv (fun y ↦ greensGm T m t y) s
  let lMinus : ℝ := greensGmSmoothDerivT T m t t - 1
  let lPlus : ℝ := greensGmSmoothDerivT T m t t
  let gL : ℝ → ℝ := Function.update g t lMinus
  let gR : ℝ → ℝ := Function.update g t lPlus
  have hf_cont : Continuous (fun r : ℝ ↦ -m * G (-r)) :=
    continuous_const.mul ((greensGm_continuous T m).comp (continuous_const.prodMk continuous_neg))
  have hg_deriv : ∀ r : ℝ, r ≠ t → HasDerivAt g (-m * G (-r)) r :=
    fun r hr ↦ greensGm_secondDeriv_s_add_mul_neg hT hm hr
  have hg_cont : ∀ x : ℝ, x ≠ t → ContinuousAt g x := fun x hx ↦
    ContinuousAt.comp (f := fun s ↦ (t, s)) (x := x)
      (greensGm_deriv_s_continuousAt hT hm hx.symm) (continuousAt_const.prodMk continuousAt_id)
  have hG_cont : Continuous G :=
    (greensGm_continuous T m).comp (continuous_const.prodMk continuous_id)
  have hgL_int : ∀ x ∈ Icc (-T) t, gL x = g (-T) + ∫ r in (-T)..x, (-m * G (-r)) := by
    intro x hx
    rcases hx.1.eq_or_lt with hTx_eq | hTx
    · rw [← hTx_eq]
      simp [gL, ht.1.ne]
    · rcases hx.2.eq_or_lt with hxt_eq | hxt
      · rw [hxt_eq]
        have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht.1
          (fun r hr ↦ hg_deriv r hr.2.ne) (hf_cont.intervalIntegrable (-T) t)
          ((hg_cont (-T) ht.1.ne).tendsto.mono_left nhdsWithin_le_nhds)
          (greensGm_deriv_s_tendsto_left hT hm t)
        simp only [gL, Function.update_self]
        linarith
      · have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hTx
          (fun r hr ↦ hg_deriv r (hr.2.trans hxt).ne) (hf_cont.intervalIntegrable (-T) x)
          ((hg_cont (-T) ht.1.ne).tendsto.mono_left nhdsWithin_le_nhds)
          ((hg_cont x hxt.ne).tendsto.mono_left nhdsWithin_le_nhds)
        simp only [gL, Function.update_of_ne hxt.ne]
        linarith
  have hgR_int : ∀ x ∈ Icc t T, gR x = lPlus + ∫ r in t..x, (-m * G (-r)) := by
    intro x hx
    rcases hx.1.eq_or_lt with htx_eq | htx
    · rw [← htx_eq]
      simp [gR]
    · rcases hx.2.eq_or_lt with hxT_eq | hxT
      · rw [hxT_eq]
        have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht.2
          (fun r hr ↦ hg_deriv r hr.1.ne') (hf_cont.intervalIntegrable t T)
          (greensGm_deriv_s_tendsto_right hT hm t)
          ((hg_cont T ht.2.ne').tendsto.mono_left nhdsWithin_le_nhds)
        simp only [gR, Function.update_of_ne ht.2.ne']
        linarith
      · have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto htx
          (fun r hr ↦ hg_deriv r hr.1.ne') (hf_cont.intervalIntegrable t x)
          (greensGm_deriv_s_tendsto_right hT hm t)
          ((hg_cont x htx.ne').tendsto.mono_left nhdsWithin_le_nhds)
        simp only [gR, Function.update_of_ne htx.ne']
        linarith
  have hgL_ac : AbsolutelyContinuousOnInterval gL (-T) t := by
    have hp : AbsolutelyContinuousOnInterval (fun x ↦ g (-T) + ∫ r in (-T)..x, (-m * G (-r)))
        (-T) t :=
      (contDiffOn_const (c := g (-T))).absolutelyContinuousOnInterval.add
        ((hf_cont.intervalIntegrable (-T) t).absolutelyContinuousOnInterval_intervalIntegral
          (by rw [uIcc_of_le ht.1.le]; exact ⟨le_rfl, ht.1.le⟩))
    refine hp.congr fun x hx ↦ ?_
    rw [uIcc_of_le ht.1.le] at hx
    exact (hgL_int x hx).symm
  have hgR_ac : AbsolutelyContinuousOnInterval gR t T := by
    have hp : AbsolutelyContinuousOnInterval (fun x ↦ lPlus + ∫ r in t..x, (-m * G (-r))) t T :=
      (contDiffOn_const (c := lPlus)).absolutelyContinuousOnInterval.add
        ((hf_cont.intervalIntegrable t T).absolutelyContinuousOnInterval_intervalIntegral
          (by rw [uIcc_of_le ht.2.le]; exact ⟨le_rfl, ht.2.le⟩))
    refine hp.congr fun x hx ↦ ?_
    rw [uIcc_of_le ht.2.le] at hx
    exact (hgR_int x hx).symm
  have hG_acL : AbsolutelyContinuousOnInterval G (-T) t := by
    have hcontL : ContinuousOn gL (Icc (-T) t) := by
      have hcp : Continuous (fun x ↦ g (-T) + ∫ r in (-T)..x, (-m * G (-r))) :=
        continuous_const.add
          (intervalIntegral.continuous_primitive (hf_cont.intervalIntegrable) (-T))
      exact hcp.continuousOn.congr fun x hx ↦ hgL_int x hx
    have hG_eq : ∀ x ∈ Icc (-T) t, G x = G (-T) + ∫ r in (-T)..x, gL r := by
      intro x hx
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hG_cont.continuousOn
        (fun r hr ↦ by
          have hrt : r ≠ t := (hr.2.trans_le hx.2).ne
          rw [show gL r = g r from Function.update_of_ne hrt lMinus g]
          exact greensGm_hasDerivAt_s hT hm hrt.symm)
        ((hcontL.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
      linarith
    have hp : AbsolutelyContinuousOnInterval (fun x ↦ G (-T) + ∫ r in (-T)..x, gL r) (-T) t :=
      (contDiffOn_const (c := G (-T))).absolutelyContinuousOnInterval.add
        ((hcontL.intervalIntegrable_of_Icc ht.1.le).absolutelyContinuousOnInterval_intervalIntegral
          (by rw [uIcc_of_le ht.1.le]; exact ⟨le_rfl, ht.1.le⟩))
    refine hp.congr fun x hx ↦ ?_
    rw [uIcc_of_le ht.1.le] at hx
    exact (hG_eq x hx).symm
  have hG_acR : AbsolutelyContinuousOnInterval G t T := by
    have hcontR : ContinuousOn gR (Icc t T) := by
      have hcp : Continuous (fun x ↦ lPlus + ∫ r in t..x, (-m * G (-r))) :=
        continuous_const.add
          (intervalIntegral.continuous_primitive (hf_cont.intervalIntegrable) t)
      exact hcp.continuousOn.congr fun x hx ↦ hgR_int x hx
    have hG_eq : ∀ x ∈ Icc t T, G x = G t + ∫ r in t..x, gR r := by
      intro x hx
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hG_cont.continuousOn
        (fun r hr ↦ by
          have hrt : r ≠ t := hr.1.ne'
          rw [show gR r = g r from Function.update_of_ne hrt lPlus g]
          exact greensGm_hasDerivAt_s hT hm hrt.symm)
        ((hcontR.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
      linarith
    have hp : AbsolutelyContinuousOnInterval (fun x ↦ G t + ∫ r in t..x, gR r) t T :=
      (contDiffOn_const (c := G t)).absolutelyContinuousOnInterval.add
        ((hcontR.intervalIntegrable_of_Icc ht.2.le).absolutelyContinuousOnInterval_intervalIntegral
          (by rw [uIcc_of_le ht.2.le]; exact ⟨le_rfl, ht.2.le⟩))
    refine hp.congr fun x hx ↦ ?_
    rw [uIcc_of_le ht.2.le] at hx
    exact (hG_eq x hx).symm
  have hv_ac : AbsolutelyContinuousOnInterval v (-T) T := by
    have hv_c1' := hv_c1
    rw [symInterval_def, ← uIcc_of_le (by linarith : -T ≤ T)] at hv_c1'
    exact hv_c1'.absolutelyContinuousOnInterval
  have hv_acL : AbsolutelyContinuousOnInterval v (-T) t :=
    hv_ac.mono (by
      rw [uIcc_of_le ht.1.le, uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right ht.2.le)
  have hv_acR : AbsolutelyContinuousOnInterval v t T :=
    hv_ac.mono (by
      rw [uIcc_of_le ht.2.le, uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_left ht.1.le)
  have hdv_acL : AbsolutelyContinuousOnInterval (deriv v) (-T) t :=
    hdv_ac.mono (by
      rw [uIcc_of_le ht.1.le, uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right ht.2.le)
  have hdv_acR : AbsolutelyContinuousOnInterval (deriv v) t T :=
    hdv_ac.mono (by
      rw [uIcc_of_le ht.2.le, uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_left ht.1.le)
  let WL : ℝ → ℝ := fun s ↦ G s * deriv v s - gL s * v s
  let WR : ℝ → ℝ := fun s ↦ G s * deriv v s - gR s * v s
  have hWL_ac : AbsolutelyContinuousOnInterval WL (-T) t :=
    (hG_acL.mul hdv_acL).sub (hgL_ac.mul hv_acL)
  have hWR_ac : AbsolutelyContinuousOnInterval WR t T :=
    (hG_acR.mul hdv_acR).sub (hgR_ac.mul hv_acR)
  have hWL_int : ∫ s in (-T)..t, deriv WL s = WL t - WL (-T) :=
    hWL_ac.integral_deriv_eq_sub
  have hWR_int : ∫ s in t..T, deriv WR s = WR T - WR t :=
    hWR_ac.integral_deriv_eq_sub
  have hbd_diff : (WL t - WL (-T)) + (WR T - WR t) = v t := by
    have h1 : gL (-T) = g (-T) := Function.update_of_ne ht.1.ne lMinus g
    have h2 : gR T = g T := Function.update_of_ne ht.2.ne' lPlus g
    have h3 : gL t = lMinus := Function.update_self t lMinus g
    have h4 : gR t = lPlus := Function.update_self t lPlus g
    have hperG : G T = G (-T) :=
      greensGm_periodic_s hT t (mem_symInterval_iff.mpr ⟨ht.1.le, ht.2.le⟩)
    have hperg : g T = g (-T) := greensGm_deriv_s_periodic hT hm t ht
    dsimp only [WL, WR]
    rw [h1, h2, h3, h4, hperG, hperg, hbc1, hbc2]
    dsimp only [lMinus, lPlus]
    ring
  let F : ℝ → ℝ := fun s ↦ G s * σ s + m * (G (-s) * v s - G s * v (-s))
  have hae' : ∀ᵐ s ∂volume, s ∈ symInterval T →
      HasDerivAt (deriv v) (σ s - m * v (-s) - 0 * v (piecewiseArg s)) s :=
    (ae_restrict_iff' (by rw [symInterval_def]; exact measurableSet_Icc)).mp hae
  have hWL_ae : ∀ᵐ s ∂volume, s ∈ Ι (-T) t → deriv WL s = F s := by
    have hnt : ∀ᵐ s ∂volume, s ≠ t := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hae', hnt] with s hdv_at hst hs
    rw [uIoc_of_le ht.1.le] at hs
    have hs_lt : s < t := lt_of_le_of_ne hs.2 hst
    have hs_Ioo : s ∈ Ioo (-T) T := ⟨hs.1, hs_lt.trans ht.2⟩
    have hs_mem : s ∈ symInterval T := mem_symInterval_iff.mpr ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩
    have hnhds : symInterval T ∈ 𝓝 s := by
      rw [symInterval_def]
      exact mem_of_superset (Ioo_mem_nhds hs_Ioo.1 hs_Ioo.2) Ioo_subset_Icc_self
    have hv_d : HasDerivAt v (deriv v s) s :=
      ((hv_c1.differentiableOn one_ne_zero).differentiableAt hnhds).hasDerivAt
    have hG_d : HasDerivAt G (g s) s := greensGm_hasDerivAt_s hT hm hs_lt.ne'
    have hgL_d : HasDerivAt gL (-m * G (-s)) s := by
      refine (hg_deriv s hs_lt.ne).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hs_lt] with τ hτ
      exact Function.update_of_ne (mem_Iio.mp hτ).ne lMinus g
    have hWL_d : HasDerivAt WL
        ((g s * deriv v s + G s * (σ s - m * v (-s) - 0 * v (piecewiseArg s))) -
          ((-m * G (-s)) * v s + gL s * deriv v s)) s :=
      (hG_d.mul (hdv_at hs_mem)).sub (hgL_d.mul hv_d)
    rw [hWL_d.deriv, show gL s = g s from Function.update_of_ne hs_lt.ne lMinus g]
    dsimp only [F]
    ring
  have hWR_ae : ∀ᵐ s ∂volume, s ∈ Ι t T → deriv WR s = F s := by
    have hnT : ∀ᵐ s ∂volume, s ≠ T := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hae', hnT] with s hdv_at hsT hs
    rw [uIoc_of_le ht.2.le] at hs
    have hs_gt : t < s := hs.1
    have hs_ltT : s < T := lt_of_le_of_ne hs.2 hsT
    have hs_Ioo : s ∈ Ioo (-T) T := ⟨ht.1.trans hs_gt, hs_ltT⟩
    have hs_mem : s ∈ symInterval T := mem_symInterval_iff.mpr ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩
    have hnhds : symInterval T ∈ 𝓝 s := by
      rw [symInterval_def]
      exact mem_of_superset (Ioo_mem_nhds hs_Ioo.1 hs_Ioo.2) Ioo_subset_Icc_self
    have hv_d : HasDerivAt v (deriv v s) s :=
      ((hv_c1.differentiableOn one_ne_zero).differentiableAt hnhds).hasDerivAt
    have hG_d : HasDerivAt G (g s) s := greensGm_hasDerivAt_s hT hm hs_gt.ne
    have hgR_d : HasDerivAt gR (-m * G (-s)) s := by
      refine (hg_deriv s hs_gt.ne').congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs_gt] with τ hτ
      exact Function.update_of_ne (mem_Ioi.mp hτ).ne' lPlus g
    have hWR_d : HasDerivAt WR
        ((g s * deriv v s + G s * (σ s - m * v (-s) - 0 * v (piecewiseArg s))) -
          ((-m * G (-s)) * v s + gR s * deriv v s)) s :=
      (hG_d.mul (hdv_at hs_mem)).sub (hgR_d.mul hv_d)
    rw [hWR_d.deriv, show gR s = g s from Function.update_of_ne hs_gt.ne' lPlus g]
    dsimp only [F]
    ring
  have hσ_int : IntervalIntegrable σ volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]
    exact hσ
  have hGσ_int : IntervalIntegrable (fun s ↦ G s * σ s) volume (-T) T :=
    hσ_int.continuousOn_mul hG_cont.continuousOn
  have hv_cont : ContinuousOn v (Icc (-T) T) := by
    rw [← symInterval_def]
    exact hv_c1.continuousOn
  have hneg_v_cont : ContinuousOn (fun s ↦ G (-s) * v s) (Icc (-T) T) :=
    (hG_cont.comp continuous_neg).continuousOn.mul hv_cont
  have hv_neg_cont : ContinuousOn (fun s ↦ G s * v (-s)) (Icc (-T) T) := by
    refine hG_cont.continuousOn.mul (hv_cont.comp continuous_neg.continuousOn ?_)
    intro s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hsym_int1 : IntervalIntegrable (fun s ↦ G (-s) * v s) volume (-T) T :=
    hneg_v_cont.intervalIntegrable_of_Icc (by linarith)
  have hsym_int2 : IntervalIntegrable (fun s ↦ G s * v (-s)) volume (-T) T :=
    hv_neg_cont.intervalIntegrable_of_Icc (by linarith)
  have hsym_diff_int :
      IntervalIntegrable (fun s ↦ m * (G (-s) * v s - G s * v (-s))) volume (-T) T :=
    (hsym_int1.sub hsym_int2).const_mul m
  have hF_int : IntervalIntegrable F volume (-T) T := hGσ_int.add hsym_diff_int
  have hF_intL : IntervalIntegrable F volume (-T) t :=
    hF_int.mono_set (by
      rw [uIcc_of_le ht.1.le, uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right ht.2.le)
  have hF_intR : IntervalIntegrable F volume t T :=
    hF_int.mono_set (by
      rw [uIcc_of_le ht.2.le, uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_left ht.1.le)
  have hint_L : ∫ s in (-T)..t, deriv WL s = ∫ s in (-T)..t, F s :=
    intervalIntegral.integral_congr_ae hWL_ae
  have hint_R : ∫ s in t..T, deriv WR s = ∫ s in t..T, F s :=
    intervalIntegral.integral_congr_ae hWR_ae
  have hsym_zero : (∫ s in (-T)..T, (G (-s) * v s - G s * v (-s))) = 0 := by
    rw [intervalIntegral.integral_sub hsym_int1 hsym_int2]
    have hcomp : (∫ s in (-T)..T, G (-s) * v s) = ∫ s in (-T)..T, G s * v (-s) := by
      have hc := intervalIntegral.integral_comp_neg (a := -T) (b := T) (fun s ↦ G s * v (-s))
      simpa [neg_neg] using hc
    linarith
  calc
    v t = (WL t - WL (-T)) + (WR T - WR t) := hbd_diff.symm
    _ = (∫ s in (-T)..t, deriv WL s) + (∫ s in t..T, deriv WR s) := by rw [hWL_int, hWR_int]
    _ = (∫ s in (-T)..t, F s) + (∫ s in t..T, F s) := by rw [hint_L, hint_R]
    _ = ∫ s in (-T)..T, F s := intervalIntegral.integral_add_adjacent_intervals hF_intL hF_intR
    _ = (∫ s in (-T)..T, G s * σ s) +
          ∫ s in (-T)..T, m * (G (-s) * v s - G s * v (-s)) :=
        intervalIntegral.integral_add hGσ_int hsym_diff_int
    _ = (∫ s in (-T)..T, G s * σ s) +
          m * ∫ s in (-T)..T, (G (-s) * v s - G s * v (-s)) := by
        rw [intervalIntegral.integral_const_mul]
    _ = ∫ s in (-T)..T, greensGm T m t s * σ s := by rw [hsym_zero, mul_zero, add_zero]

/-- For non-resonant `m` and `σ ∈ L¹(I)`, every solution `v` of `(simp1)` satisfies the Green's
representation `v(t) = ∫_{-T}^T G_m(t, s) σ(s) ds` for all `t ∈ [-T, T]`. -/
theorem isSimpBVP1Sol_eq_integral_greensGm {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    {σ v : ℝ → ℝ} (hσ : IntegrableOn σ (symInterval T)) (hv : IsSimpBVP1Sol T m σ v) :
    ∀ t ∈ symInterval T, v t = ∫ s in (-T)..T, greensGm T m t s * σ s := by
  let w : ℝ → ℝ := fun t ↦ ∫ s in (-T)..T, greensGm T m t s * σ s
  have hw_cont : Continuous w := continuous_integral_greensGm_mul hT hσ
  have hv_cont : ContinuousOn v (symInterval T) :=
    ((isW21On_iff).mp ((isLinearSolW21_iff).mp ((isSimpBVP1Sol_iff).mp hv)).1).1.continuousOn
  intro t ht
  have ht_cl : t ∈ closure (Ioo (-T) T) := by
    rw [closure_Ioo (by linarith : (-T : ℝ) ≠ T), ← symInterval_def]
    exact ht
  have : (𝓝[Ioo (-T) T] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht_cl
  have hv_lim : Tendsto v (𝓝[Ioo (-T) T] t) (𝓝 (v t)) :=
    (hv_cont t ht).mono_left
      (nhdsWithin_mono t (by rw [symInterval_def]; exact Ioo_subset_Icc_self))
  have hw_lim : Tendsto w (𝓝[Ioo (-T) T] t) (𝓝 (w t)) :=
    hw_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have heq : v =ᶠ[𝓝[Ioo (-T) T] t] w := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact isSimpBVP1Sol_eq_integral_greensGm_Ioo hT hm hσ hv hx
  exact tendsto_nhds_unique_of_eventuallyEq hv_lim hw_lim heq

/-- Uniqueness for `(simp1)`: for non-resonant `m`, the homogeneous problem `(σ = 0)` admits only
the trivial solution `v = 0` on `[-T, T]`. -/
theorem isSimpBVP1Sol_unique {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m) {v : ℝ → ℝ}
    (hv : IsSimpBVP1Sol T m 0 v) : ∀ t ∈ symInterval T, v t = 0 := by
  intro t ht
  have hrep := isSimpBVP1Sol_eq_integral_greensGm hT hm integrableOn_zero hv t ht
  simpa using hrep

/-- Green's kernel characterization: for non-resonant `m`, `greensGm T m` is the Green's kernel of
Problem `(tot1)` with `M = 0` (`IsGreensKernelTot1 T m 0 (greensGm T m)`). -/
theorem isGreensKernelTot1_greensGm {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m) :
    IsGreensKernelTot1 T m 0 (greensGm T m) :=
  (isGreensKernelTot1_iff).mpr
    ⟨hT, greensGm_continuousOn T m,
      fun _ hσ ↦ isLinearSolW21_integral_greensGm hT hm hσ,
      fun _ _ hσ hv ↦
        isSimpBVP1Sol_eq_integral_greensGm hT hm hσ ((isSimpBVP1Sol_iff).mpr hv)⟩

/-- Resonant `m = 0` non-uniqueness: every constant function solves the homogeneous `(simp1)`
problem for `m = 0`. -/
theorem simpBVP1_zero_nonunique {T : ℝ} (_hT : 0 < T) (c : ℝ) :
    IsSimpBVP1Sol T 0 0 (fun _ ↦ c) := by
  have hderiv : deriv (fun _ : ℝ ↦ c) = fun _ ↦ (0 : ℝ) := deriv_const' c
  have hac : AbsolutelyContinuousOnInterval (deriv (fun _ : ℝ ↦ c)) (-T) T := by
    rw [hderiv]
    exact (contDiffOn_const (c := (0 : ℝ))).absolutelyContinuousOnInterval
  have hae : ∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv (fun _ : ℝ ↦ c)) (0 - 0 * c - 0 * c) t := by
    refine Eventually.of_forall fun t ↦ ?_
    rw [hderiv]
    simpa using hasDerivAt_const t (0 : ℝ)
  exact (isSimpBVP1Sol_iff).mpr
    ((isLinearSolW21_iff).mpr
      ⟨(isW21On_iff).mpr ⟨contDiffOn_const, hac⟩, hae, rfl, by rw [hderiv]⟩)

end Papers.arxiv_2601_13291
