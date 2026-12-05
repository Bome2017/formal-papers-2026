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

public import Papers.arxiv_2610_35064.Basic
public import Papers.arxiv_2610_35064.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Hamilton's Rescaling Method and Space-Time Compactness

Rescaling analysis near a finite-time Type-II singularity of the generalized anisotropic Gage
area-preserving flow `∂_t X = (κ_σ^α - λ(t)) N` (`0 < α ≤ 1`), assuming a uniform positive
lower bound `inf_{0 ≤ t < T} L(t) > 0` on Euclidean length.

## Main declarations

* `Papers.«arxiv-2610.35064».HamiltonRescalingSeq`,
  `Papers.«arxiv-2610.35064».exists_hamiltonRescalingSeq`: Hamilton's Type-II blow-up rescaling
  sequence `(T_j, θ_j, t_j, H_j, q_j, Q_j)` (`Section 4.1`, `\eqref{eq:Hj}`–`\eqref{eq:qj}`).
* `Papers.«arxiv-2610.35064».rescaledTime`, `Papers.«arxiv-2610.35064».rescaledSpeed`,
  `Papers.«arxiv-2610.35064».rescaledNonlocal`,
  `Papers.«arxiv-2610.35064».rescaledSpeed_rpow_p_le`,
  `Papers.«arxiv-2610.35064».deriv_rescaledSpeed_eq`: rescaled curvature speed `v_j(θ, τ)`,
  rescaled nonlocal forcing `η_j(τ)`, Hamilton upper bound (`\eqref{eq:Ham-bound}`), and
  rescaled PDE (`\eqref{eq:rescaled-v}`).
* `Papers.«arxiv-2610.35064».rescaled_gradient_bound`: uniform `C^1`-in-angle estimate on
  `ℝ × [-R, R]` (`Lemma 4.1`, `\eqref{eq:rescaled-grad}`).
* `Papers.«arxiv-2610.35064».rescaled_time_equicont`: uniform `1/2`-Hölder equicontinuity in
  rescaled time via Steklov averages (`Lemma 4.2`, `\eqref{eq:time-holder}`).

## Source correspondence

* Source: `Type-II_Singularitiy_under_Anisotropic_Gage_flow.tex`
  (`arXiv:2610.35064`), Section 4.1–4.2 (`\label{sec:profile}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_35064

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Interval Real

/-! ### Calculus, compactness, and sequence extraction helpers -/

lemma periodic_deriv_of_periodic {f : ℝ → ℝ} {P : ℝ}
    (hf : Differentiable ℝ f) (hper : Periodic f P) : Periodic (deriv f) P := fun θ ↦ by
  have hplus : HasDerivAt (fun x ↦ x + P) 1 θ := by simpa using (hasDerivAt_id θ).add_const P
  have hcomp : deriv (f ∘ fun x ↦ x + P) θ = deriv f (θ + P) := by
    simpa using ((hf (θ + P)).hasDerivAt.scomp θ hplus).deriv
  rw [← hcomp, show (f ∘ fun x ↦ x + P) = f from funext hper]

lemma integral_mul_deriv_eq_zero_of_periodic {u v : ℝ → ℝ} {P : ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hu_per : Periodic u P) (hv_per : Periodic v P) :
    ∫ θ in (0 : ℝ)..P, u θ * deriv v θ = -∫ θ in (0 : ℝ)..P, deriv u θ * v θ := by
  have hu1 := hu.differentiable (by simp); have hv1 := hv.differentiable (by simp)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu1.continuous.continuousOn hv1.continuous.continuousOn
    (fun x _ ↦ (hu1 x).hasDerivAt) (fun x _ ↦ (hv1 x).hasDerivAt)
    ((by simpa using (hu.iterate_deriv 1).continuous : Continuous (deriv u)).intervalIntegrable 0 P)
    ((by simpa using (hv.iterate_deriv 1).continuous : Continuous (deriv v)).intervalIntegrable 0 P)
  rw [hibp, show u P = u 0 by simpa using hu_per 0, show v P = v 0 by simpa using hv_per 0,
    sub_self, zero_sub]

lemma abs_integral_le_mul_of_le {f : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hf : Continuous f) (hbound : ∀ x ∈ Icc a b, |f x| ≤ M) :
    |∫ x in a..b, f x| ≤ (b - a) * M :=
  (intervalIntegral.abs_integral_le_integral_abs hab).trans <|
    (intervalIntegral.integral_mono_on hab (hf.abs.intervalIntegrable a b)
      intervalIntegrable_const hbound).trans_eq (by simp)

private lemma abs_sub_le_mul_of_hasDerivAt_Icc {f f' : ℝ → ℝ} {a b M : ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Ioo a b, |f' x| ≤ M)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f y - f x| ≤ M * |y - x| := by
  suffices hlt : ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc a b → u < v → |f v - f u| ≤ M * |v - u| by
    rcases lt_trichotomy x y with h | rfl | h
    · exact hlt x y hx hy h
    · simp
    · rw [abs_sub_comm y x, abs_sub_comm]; exact hlt y x hy hx h
  intro u v hu hv huv
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' huv
    (hcont.mono (Icc_subset_Icc hu.1 hv.2)) fun z hz ↦ hderiv z (Ioo_subset_Ioo hu.1 hv.2 hz)
  have h1 : f v - f u = f' c * (v - u) := by rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr huv).ne']
  rw [h1, abs_mul, abs_of_pos (sub_pos.mpr huv)]
  exact mul_le_mul_of_nonneg_right (hbound c (Ioo_subset_Ioo hu.1 hv.2 hc)) (sub_nonneg.mpr huv.le)

private lemma hasDerivAt_integral_of_smooth_Ioo_aux {τ_lo τ_hi a b : ℝ} (hab : a ≤ b)
    {F F' : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (uncurry F) (Ioo τ_lo τ_hi ×ˢ Icc a b))
    (hF'_cont : ContinuousOn (uncurry F') (Ioo τ_lo τ_hi ×ˢ Icc a b))
    (hdiff : ∀ τ ∈ Ioo τ_lo τ_hi, ∀ θ ∈ Icc a b, HasDerivAt (fun s ↦ F s θ) (F' τ θ) τ)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo τ_lo τ_hi) :
    HasDerivAt (fun τ ↦ ∫ θ in a..b, F τ θ) (∫ θ in a..b, F' τ₀ θ) τ₀ := by
  set r : ℝ := min (τ₀ - τ_lo) (τ_hi - τ₀) / 2
  have hr : 0 < r := half_pos (lt_min (sub_pos.mpr hτ₀.1) (sub_pos.mpr hτ₀.2))
  set K : Set ℝ := Icc (τ₀ - r) (τ₀ + r)
  have hK_sub : K ⊆ Ioo τ_lo τ_hi := fun s hs ↦ by
    have h1 := min_le_left (τ₀ - τ_lo) (τ_hi - τ₀)
    have h2 := min_le_right (τ₀ - τ_lo) (τ_hi - τ₀)
    have hr_eq : 2 * r = min (τ₀ - τ_lo) (τ_hi - τ₀) := by dsimp only [r]; ring
    have hs1 : τ₀ - r ≤ s := hs.1
    have hs2 : s ≤ τ₀ + r := hs.2
    exact ⟨by linarith, by linarith⟩
  have hK_nhds : K ∈ 𝓝 τ₀ := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨⟨s_max, θ_max⟩, _, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ((nonempty_Icc.mpr (by linarith)).prod (nonempty_Icc.mpr hab))
    ((hF'_cont.mono (prod_mono hK_sub Subset.rfl)).norm)
  have hmeas : ∀ {G : ℝ → ℝ → ℝ}, ContinuousOn (uncurry G) (Ioo τ_lo τ_hi ×ˢ Icc a b) →
      ∀ τ ∈ Ioo τ_lo τ_hi, AEStronglyMeasurable (G τ) (volume.restrict (Ι a b)) := fun hGc τ hτ ↦ by
    rw [uIoc_of_le hab]
    exact ((hGc.comp (continuous_const.prodMk continuous_id).continuousOn
      fun θ hθ ↦ ⟨hτ, hθ⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hK_nhds
    (by filter_upwards [hK_nhds] with τ hτ; exact hmeas hF_cont τ (hK_sub hτ))
    ((hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun θ hθ ↦ ⟨hτ₀, hθ⟩).intervalIntegrable_of_Icc hab)
    (hmeas hF'_cont τ₀ hτ₀)
    (Filter.Eventually.of_forall fun θ hθ τ hτ ↦ by
      rw [uIoc_of_le hab] at hθ
      have hmem : (τ, θ) ∈ K ×ˢ Icc a b := ⟨hτ, Ioc_subset_Icc_self hθ⟩
      exact hmax hmem)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ hθ τ hτ ↦ by
      rw [uIoc_of_le hab] at hθ
      exact hdiff τ (hK_sub hτ) θ (Ioc_subset_Icc_self hθ))).2

lemma hasDerivAt_integral_of_smooth_Ioo {τ_lo τ_hi a b : ℝ} (hab : a ≤ b)
    {F F' : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (uncurry F) (Ioo τ_lo τ_hi ×ˢ Icc a b))
    (hF'_cont : ContinuousOn (uncurry F') (Ioo τ_lo τ_hi ×ˢ Icc a b))
    (hdiff : ∀ τ ∈ Ioo τ_lo τ_hi, ∀ θ ∈ Icc a b, HasDerivAt (fun s ↦ F s θ) (F' τ θ) τ)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo τ_lo τ_hi) :
    HasDerivAt (fun τ ↦ ∫ θ in a..b, F τ θ) (∫ θ in a..b, F' τ₀ θ) τ₀ :=
  hasDerivAt_integral_of_smooth_Ioo_aux hab hF_cont hF'_cont hdiff hτ₀

lemma contDiffOn_partial_theta {f : ℝ → ℝ → ℝ} {s : Set ℝ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ s)) :
    ContDiffOn ℝ ∞ (uncurry fun θ τ ↦ deriv (fun θ' ↦ f θ' τ) θ) (univ ×ˢ s) :=
  ((ContDiffOn.fderiv_left isOpen_univ (n := ∞) hf).clm_apply contDiffOn_const).congr
    fun _ _ ↦ by dsimp only [uncurry]; rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul]

lemma contDiffOn_partial_tau {f : ℝ → ℝ → ℝ} {τ_lo τ_hi : ℝ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Ioo τ_lo τ_hi)) :
    ContDiffOn ℝ ∞ (uncurry fun θ τ ↦ deriv (f θ) τ) (univ ×ˢ Ioo τ_lo τ_hi) :=
  ((ContDiffOn.fderiv_right isOpen_Ioo (n := ∞) hf).clm_apply contDiffOn_const).congr
    fun _ _ ↦ by dsimp only [uncurry]; rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul]

lemma hasDerivAt_tau_of_smoothOn {f : ℝ → ℝ → ℝ} {τ_lo τ_hi : ℝ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Ioo τ_lo τ_hi))
    (θ : ℝ) {τ : ℝ} (hτ : τ ∈ Ioo τ_lo τ_hi) :
    HasDerivAt (f θ) (deriv (f θ) τ) τ := by
  have hat := hf.contDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds (Set.mk_mem_prod (mem_univ θ) hτ))
  exact ((hat.comp τ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt

lemma deriv_time_deriv_theta_of_smooth {f : ℝ → ℝ → ℝ} {τ_lo τ_hi : ℝ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Ioo τ_lo τ_hi))
    {θ τ : ℝ} (hτ : τ ∈ Ioo τ_lo τ_hi) :
    deriv (fun s ↦ deriv (fun θ' ↦ f θ' s) θ) τ =
      deriv (fun θ' ↦ deriv (f θ') τ) θ := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioo τ_lo τ_hi) := isOpen_univ.prod isOpen_Ioo
  have hf_at := hf.contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (mem_univ θ) hτ))
  have hL_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry f) p) (θ, τ) :=
    (hf_at.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h1 : HasDerivAt (fun s ↦ deriv (fun θ' ↦ f θ' s) θ)
      (fderiv ℝ (fderiv ℝ (uncurry f)) (θ, τ) (0, 1) (1, 0)) τ := by
    have hd1 : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry f) p (1, 0))
        ((fderiv ℝ (fderiv ℝ (uncurry f)) (θ, τ)).flip (1, 0)) (θ, τ) :=
      (hL_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (1, 0) (θ, τ))).congr_fderiv (by simp)
    refine (hd1.comp_hasDerivAt τ ((hasDerivAt_const τ θ).prodMk
      (hasDerivAt_id τ))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with s hs
    have hvs := ((hf.contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (mem_univ θ) hs))).differentiableAt
      (by simp)).hasFDerivAt
    simpa [Function.comp_def, uncurry] using
      (hvs.comp_hasDerivAt θ ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ s))).deriv
  have h2 : HasDerivAt (fun θ' ↦ deriv (f θ') τ)
      (fderiv ℝ (fderiv ℝ (uncurry f)) (θ, τ) (1, 0) (0, 1)) θ := by
    have hd1 : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry f) p (0, 1))
        ((fderiv ℝ (fderiv ℝ (uncurry f)) (θ, τ)).flip (0, 1)) (θ, τ) :=
      (hL_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (0, 1) (θ, τ))).congr_fderiv (by simp)
    refine (hd1.comp_hasDerivAt θ ((hasDerivAt_id θ).prodMk
      (hasDerivAt_const θ τ))).congr_of_eventuallyEq ?_
    filter_upwards with θ'
    have hvθ := ((hf.contDiffAt
      (hopen.mem_nhds (Set.mk_mem_prod (mem_univ θ') hτ))).differentiableAt (by simp)).hasFDerivAt
    simpa [Function.comp_def, uncurry] using
      (hvθ.comp_hasDerivAt τ ((hasDerivAt_const τ θ').prodMk (hasDerivAt_id τ))).deriv
  rw [h1.deriv, h2.deriv, hf_at.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)]

lemma exists_spacetime_max {P t₀ t₁ : ℝ} (hP : 0 < P) (ht : t₀ ≤ t₁) {F : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (uncurry F) (Icc 0 P ×ˢ Icc t₀ t₁))
    (hF_per : ∀ s ∈ Icc t₀ t₁, Periodic (fun θ ↦ F θ s) P) :
    ∃ θ₀ s₀, θ₀ ∈ Icc 0 P ∧ s₀ ∈ Icc t₀ t₁ ∧ ∀ θ, ∀ s ∈ Icc t₀ t₁, F θ s ≤ F θ₀ s₀ := by
  obtain ⟨⟨θ₀, s₀⟩, hmem₀, hmax₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ((nonempty_Icc.mpr hP.le).prod (nonempty_Icc.mpr ht)) hF_cont
  refine ⟨θ₀, s₀, hmem₀.1, hmem₀.2, fun θ s hs ↦ ?_⟩
  obtain ⟨y, hy, hy_eq⟩ := (hF_per s hs).exists_mem_Ico hP θ 0
  rw [zero_add] at hy; rw [hy_eq]
  have hmem : (y, s) ∈ Icc 0 P ×ˢ Icc t₀ t₁ := ⟨Ico_subset_Icc_self hy, hs⟩
  exact hmax₀ hmem

lemma exists_spacetime_min {P t₀ t₁ : ℝ} (hP : 0 < P) (ht : t₀ ≤ t₁) {F : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (uncurry F) (Icc 0 P ×ˢ Icc t₀ t₁))
    (hF_per : ∀ s ∈ Icc t₀ t₁, Periodic (fun θ ↦ F θ s) P) :
    ∃ θ₀ s₀, θ₀ ∈ Icc 0 P ∧ s₀ ∈ Icc t₀ t₁ ∧ ∀ θ, ∀ s ∈ Icc t₀ t₁, F θ₀ s₀ ≤ F θ s := by
  obtain ⟨θ₀, s₀, hθ₀, hs₀, hmax⟩ := exists_spacetime_max hP ht (F := fun θ s ↦ -F θ s) hF_cont.neg
    fun s hs θ ↦ by have hp := hF_per s hs θ; dsimp only at hp ⊢; rw [hp]
  refine ⟨θ₀, s₀, hθ₀, hs₀, fun θ s hs ↦ ?_⟩
  have hle : -F θ s ≤ -F θ₀ s₀ := hmax θ s hs
  exact neg_le_neg_iff.mp hle

lemma deriv_eq_zero_of_isMinOn_univ {f : ℝ → ℝ} {x₀ : ℝ} (hmin : IsMinOn f univ x₀) :
    deriv f x₀ = 0 := by
  have hloc : IsLocalMin f x₀ := Filter.Eventually.of_forall fun x ↦ hmin (mem_univ x)
  exact hloc.deriv_eq_zero

lemma second_deriv_nonneg_of_isMinOn_univ {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiff ℝ ∞ f) (hmin : IsMinOn f univ x₀) :
    0 ≤ deriv (deriv f) x₀ := by
  by_contra hneg; push Not at hneg
  have hf1 := hf.differentiable (by simp)
  have hf' : ContDiff ℝ ∞ (deriv f) := by simpa using hf.iterate_deriv 1
  have hf'1 := hf'.differentiable (by simp)
  have hf'' : Continuous (deriv (deriv f)) := by simpa using (hf'.iterate_deriv 1).continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hf''.continuousAt (x := x₀))
    (-deriv (deriv f) x₀ / 2) (half_pos (neg_pos.mpr hneg))
  have hderiv_neg : ∀ x ∈ Ioo x₀ (x₀ + δ), deriv f x < 0 := fun x hx ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f)) hx.1
      hf'1.continuous.continuousOn fun y _ ↦ (hf'1 y).hasDerivAt
    have habs := hδ (x := c) (by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hc.1, hδ_pos], by linarith [hc.2, hx.2]⟩)
    rw [Real.dist_eq, abs_lt] at habs
    rw [deriv_eq_zero_of_isMinOn_univ hmin, sub_zero] at hslope
    have hneg_c : deriv (deriv f) c < 0 := by linarith [habs.2]
    exact (div_neg_iff.mp (hslope ▸ hneg_c)).resolve_left (fun h ↦ by linarith [h.2, hx.1]) |>.1
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) (by linarith : x₀ < x₀ + δ / 2)
    hf1.continuous.continuousOn fun y _ ↦ (hf1 y).hasDerivAt
  have hdiv : (f (x₀ + δ / 2) - f x₀) / (x₀ + δ / 2 - x₀) < 0 :=
    hslope ▸ hderiv_neg c ⟨hc.1, by linarith [hc.2]⟩
  have hlt := (div_neg_iff.mp hdiv).resolve_left (fun h ↦ by linarith [h.2]) |>.1
  have hmin' : f x₀ ≤ f (x₀ + δ / 2) := hmin (mem_univ (x₀ + δ / 2))
  linarith

lemma deriv_nonpos_of_isMinOn_Ioc {f : ℝ → ℝ} {a b s₀ f' : ℝ}
    (has₀ : a < s₀) (hs₀b : s₀ ≤ b) (hmin : IsMinOn f (Icc a b) s₀)
    (hderiv : HasDerivAt f f' s₀) :
    f' ≤ 0 := by
  by_contra hpos; push Not at hpos
  have hlim := Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hderiv)
    (f' / 2) (half_pos hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlim
  obtain ⟨δ, hδ_pos, hδ⟩ := hlim
  set r : ℝ := min ((s₀ - a) / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (half_pos (sub_pos.mpr has₀)) (half_pos hδ_pos)
  have hslope := hδ (y := s₀ - r)
    (by rw [Real.dist_eq, abs_lt]
        have := min_le_right ((s₀ - a) / 2) (δ / 2); constructor <;> linarith)
    (by simp only [mem_compl_iff, mem_singleton_iff]; linarith)
  rw [Real.dist_eq, abs_lt, slope_def_field] at hslope
  have hs_mem : s₀ - r ∈ Icc a b := by
    have := min_le_left ((s₀ - a) / 2) (δ / 2); constructor <;> linarith
  have hquot_np : (f (s₀ - r) - f s₀) / (s₀ - r - s₀) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin hs_mem)) (by linarith)
  linarith [hslope.1]

private lemma exists_strictMono_subseq_of_tendsto_lt {u : ℕ → ℝ} {L : ℝ}
    (hu_lt : ∀ k, u k < L) (hu_lim : Tendsto u atTop (𝓝 L)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (u ∘ φ) := by
  have hstep : ∀ n : ℕ, ∃ k : ℕ, n < k ∧ u n < u k := fun n ↦
    ((eventually_gt_atTop n).and ((tendsto_order.mp hu_lim).1 (u n) (hu_lt n))).exists
  let next : ℕ → ℕ := fun n ↦ Classical.choose (hstep n)
  have hnext : ∀ n, n < next n ∧ u n < u (next n) := fun n ↦ Classical.choose_spec (hstep n)
  let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ next prev)
  exact ⟨φ, strictMono_nat_of_lt_succ fun j ↦ (hnext (φ j)).1,
    strictMono_nat_of_lt_succ fun j ↦ (hnext (φ j)).2⟩

/-! ### Hamilton's rescaling sequence and rescaled PDE (`Section 4.1`) -/

/-- Hamilton's Type-II blow-up rescaling sequence `(T_j, θ_j, t_j, H_j, q_j, Q_j)`. -/
structure HamiltonRescalingSeq {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) where
  /-- Auxiliary upper time horizon `T_j = (T + s_j) / 2 < T`. -/
  T_j : ℕ → ℝ
  /-- Spatial point `θ_j ∈ [0, 2mπ]` attaining the weighted spacetime maximum `H_j`. -/
  θ_j : ℕ → ℝ
  /-- Selected blow-up times `t_j ↑ T`. -/
  t_j : ℕ → ℝ
  /-- Maximal weighted spacetime product `H_j = (T_j - t_j) v(θ_j, t_j)^p → ∞`. -/
  H_j : ℕ → ℝ
  /-- Blow-up speed scale `q_j = v(θ_j, t_j) → ∞`. -/
  q_j : ℕ → ℝ
  /-- Spatial dilation scale `Q_j = q_j^{1/α}`. -/
  Q_j : ℕ → ℝ
  t_nonneg : ∀ j, 0 ≤ t_j j
  t_lt_T_j : ∀ j, t_j j < T_j j
  T_j_lt_T : ∀ j, T_j j < T
  t_strictMono : StrictMono t_j
  t_tendsto : Tendsto t_j atTop (𝓝 T)
  θ_mem : ∀ j, θ_j j ∈ Icc 0 (period m)
  H_def : ∀ j, H_j j = (T_j j - t_j j) * (flow.v (θ_j j) (t_j j)) ^ flow.p
  H_tendsto : Tendsto H_j atTop atTop
  q_def : ∀ j, q_j j = flow.v (θ_j j) (t_j j)
  q_pos : ∀ j, 0 < q_j j
  q_tendsto : Tendsto q_j atTop atTop
  Q_def : ∀ j, Q_j j = (q_j j) ^ (1 / α)
  H_max : ∀ j θ t, t ∈ Icc 0 (T_j j) → (T_j j - t) * (flow.v θ t) ^ flow.p ≤ H_j j

/-- Existence of a Hamilton rescaling sequence under the Type-II blow-up condition `lim sup_{t ↑ T}
(T - t) v_{max}(t)^p = ∞`. -/
theorem exists_hamiltonRescalingSeq {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T)
    (hTypeII : ∀ M : ℝ, ∃ s ∈ Ico 0 T, ∃ θ : ℝ, M < (T - s) * (flow.v θ s) ^ flow.p) :
    Nonempty (HamiltonRescalingSeq flow) := by
  have hp_pos : 0 < flow.p := by linarith [flow.two_le_p]
  have hpick : ∀ k : ℕ, ∃ s ∈ Ico 0 T, ∃ φ : ℝ,
      2 * ((k : ℝ) + 1) < (T - s) * (flow.v φ s) ^ flow.p := fun k ↦ hTypeII (2 * ((k : ℝ) + 1))
  let s' : ℕ → ℝ := fun k ↦ Classical.choose (hpick k)
  have hs'_mem : ∀ k : ℕ, s' k ∈ Ico 0 T := fun k ↦ (Classical.choose_spec (hpick k)).1
  let φ' : ℕ → ℝ := fun k ↦ Classical.choose (Classical.choose_spec (hpick k)).2
  have hφ'_gt : ∀ k : ℕ, 2 * ((k : ℝ) + 1) < (T - s' k) * (flow.v (φ' k) (s' k)) ^ flow.p :=
    fun k ↦ Classical.choose_spec (Classical.choose_spec (hpick k)).2
  let T' : ℕ → ℝ := fun k ↦ (T + s' k) / 2
  have hT'_pos : ∀ k : ℕ, 0 < T' k := fun k ↦ by
    have := (hs'_mem k).1; have := flow.hT_pos; dsimp [T']; linarith
  have hT'_lt_T : ∀ k : ℕ, T' k < T := fun k ↦ by have := (hs'_mem k).2; dsimp [T']; linarith
  have hmax_ex : ∀ k : ℕ, ∃ θ₀ t₀, θ₀ ∈ Icc 0 (period m) ∧ t₀ ∈ Icc 0 (T' k) ∧
      ∀ θ, ∀ t ∈ Icc 0 (T' k),
        (T' k - t) * (flow.v θ t) ^ flow.p ≤ (T' k - t₀) * (flow.v θ₀ t₀) ^ flow.p := fun k ↦ by
    have hsub : Icc 0 (period m) ×ˢ Icc 0 (T' k) ⊆ univ ×ˢ Ico 0 T :=
      prod_mono (subset_univ _) (Icc_subset_Ico_right (hT'_lt_T k))
    refine exists_spacetime_max (period_pos flow.hm) (hT'_pos k).le
      ((continuous_const.sub continuous_snd).continuousOn.mul
        ((flow.v_smooth.continuousOn.mono hsub).rpow_const
          fun p hp ↦ Or.inl (flow.v_pos p.1 p.2 (hsub hp).2).ne')) fun t ht θ ↦ ?_
    have hv_per := flow.v_periodic t (Icc_subset_Ico_right (hT'_lt_T k) ht) θ
    dsimp only at hv_per ⊢; rw [hv_per]
  let θ' : ℕ → ℝ := fun k ↦ Classical.choose (hmax_ex k)
  let t' : ℕ → ℝ := fun k ↦ Classical.choose (Classical.choose_spec (hmax_ex k))
  have hθ'_mem : ∀ k : ℕ, θ' k ∈ Icc 0 (period m) :=
    fun k ↦ (Classical.choose_spec (Classical.choose_spec (hmax_ex k))).1
  have ht'_mem : ∀ k : ℕ, t' k ∈ Icc 0 (T' k) :=
    fun k ↦ (Classical.choose_spec (Classical.choose_spec (hmax_ex k))).2.1
  have hmax' : ∀ (k : ℕ) (θ t : ℝ), t ∈ Icc 0 (T' k) →
      (T' k - t) * (flow.v θ t) ^ flow.p ≤ (T' k - t' k) * (flow.v (θ' k) (t' k)) ^ flow.p :=
    fun k ↦ (Classical.choose_spec (Classical.choose_spec (hmax_ex k))).2.2
  let H' : ℕ → ℝ := fun k ↦ (T' k - t' k) * (flow.v (θ' k) (t' k)) ^ flow.p
  let q' : ℕ → ℝ := fun k ↦ flow.v (θ' k) (t' k)
  have hq'_pos : ∀ k : ℕ, 0 < q' k := fun k ↦
    flow.v_pos (θ' k) (t' k) (Icc_subset_Ico_right (hT'_lt_T k) (ht'_mem k))
  have hH'_gt : ∀ k : ℕ, (k : ℝ) + 1 < H' k := fun k ↦ by
    have hm := hmax' k (φ' k) (s' k) ⟨(hs'_mem k).1, by have := (hs'_mem k).2; dsimp [T']; linarith⟩
    have hhalf : T' k - s' k = (1 / 2 : ℝ) * (T - s' k) := by dsimp [T']; ring
    have hgt := hφ'_gt k; dsimp [H']; rw [hhalf, mul_assoc] at hm; linarith
  have hH'_tendsto : Tendsto H' atTop atTop := tendsto_atTop_mono (fun k ↦ (hH'_gt k).le)
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have ht'_lt_T' : ∀ k : ℕ, t' k < T' k := fun k ↦ by
    have hH_pos : 0 < H' k := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith [hH'_gt k]
    linarith [pos_of_mul_pos_left hH_pos (Real.rpow_pos_of_pos (hq'_pos k) _).le]
  have ht'_tendsto : Tendsto t' atTop (𝓝 T) := by
    refine tendsto_order.mpr ⟨fun T₀ hT₀ ↦ ?_, fun _ hT₁ ↦
      Filter.Eventually.of_forall fun k ↦ lt_trans (lt_trans (ht'_lt_T' k) (hT'_lt_T k)) hT₁⟩
    rcases lt_or_ge T₀ 0 with hT₀_neg | hT₀_nn
    · exact Filter.Eventually.of_forall fun k ↦ lt_of_lt_of_le hT₀_neg (ht'_mem k).1
    · have hsub : Icc 0 (period m) ×ˢ Icc 0 T₀ ⊆ univ ×ˢ Ico 0 T :=
        prod_mono (subset_univ _) (Icc_subset_Ico_right hT₀)
      obtain ⟨⟨θ_b, t_b⟩, _, hmax_b⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
        ((nonempty_Icc.mpr (period_nonneg m)).prod (nonempty_Icc.mpr hT₀_nn))
        ((flow.v_smooth.continuousOn.mono hsub).rpow_const
          fun p hp ↦ Or.inl (flow.v_pos p.1 p.2 (hsub hp).2).ne')
      set M₀ : ℝ := max 0 ((flow.v θ_b t_b) ^ flow.p)
      filter_upwards [tendsto_atTop.mp hH'_tendsto (T * M₀ + 1)] with k hk
      by_contra hle; push Not at hle
      have hmem_b : (θ' k, t' k) ∈ Icc 0 (period m) ×ˢ Icc 0 T₀ :=
        ⟨hθ'_mem k, ⟨(ht'_mem k).1, hle⟩⟩
      have hv_le_M0 : (flow.v (θ' k) (t' k)) ^ flow.p ≤ M₀ :=
        (hmax_b hmem_b).trans (le_max_right _ _)
      have hH_le : H' k ≤ T * M₀ := mul_le_mul (by linarith [(ht'_mem k).1, hT'_lt_T k])
        hv_le_M0 (Real.rpow_nonneg (hq'_pos k).le _) flow.hT_pos.le
      linarith
  have hq'_tendsto : Tendsto q' atTop atTop := by
    refine tendsto_atTop.mpr fun B ↦ ?_
    set M : ℝ := max B 1
    filter_upwards [tendsto_atTop.mp hH'_tendsto (T * M ^ flow.p + 1)] with k hk
    have hH_le : H' k ≤ T * (q' k) ^ flow.p := mul_le_mul_of_nonneg_right
      (by linarith [(ht'_mem k).1, hT'_lt_T k]) (Real.rpow_nonneg (hq'_pos k).le _)
    have hpow_lt : M ^ flow.p < (q' k) ^ flow.p := by nlinarith [flow.hT_pos]
    have hM_lt : M < q' k := by
      by_contra hle; push Not at hle
      exact not_lt_of_ge (Real.rpow_le_rpow (hq'_pos k).le hle hp_pos.le) hpow_lt
    exact le_trans (le_max_left B 1) hM_lt.le
  obtain ⟨φ, hφ_mono, ht_mono⟩ :=
    exists_strictMono_subseq_of_tendsto_lt (fun k ↦ lt_trans (ht'_lt_T' k) (hT'_lt_T k)) ht'_tendsto
  exact ⟨{
    T_j := T' ∘ φ, θ_j := θ' ∘ φ, t_j := t' ∘ φ, H_j := H' ∘ φ,
    q_j := q' ∘ φ, Q_j := fun j ↦ (q' (φ j)) ^ (1 / α),
    t_nonneg := fun j ↦ (ht'_mem (φ j)).1, t_lt_T_j := fun j ↦ ht'_lt_T' (φ j),
    T_j_lt_T := fun j ↦ hT'_lt_T (φ j), t_strictMono := ht_mono,
    t_tendsto := ht'_tendsto.comp hφ_mono.tendsto_atTop,
    θ_mem := fun j ↦ hθ'_mem (φ j), H_def := fun _ ↦ rfl,
    H_tendsto := hH'_tendsto.comp hφ_mono.tendsto_atTop, q_def := fun _ ↦ rfl,
    q_pos := fun j ↦ hq'_pos (φ j), q_tendsto := hq'_tendsto.comp hφ_mono.tendsto_atTop,
    Q_def := fun _ ↦ rfl, H_max := fun j ↦ hmax' (φ j)
  }⟩

/-- Physical time `t = t_j + τ / q_j^p` for rescaled time `τ`. -/
@[expose] def rescaledTime {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (j : ℕ) (τ : ℝ) : ℝ :=
  seq.t_j j + τ / (seq.q_j j) ^ flow.p

/-- Rescaled curvature speed `v_j(θ, τ) = v(θ, t_j + τ / q_j^p) / q_j`. -/
@[expose] def rescaledSpeed {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (j : ℕ) (θ τ : ℝ) : ℝ :=
  flow.v θ (seq.t_j j + τ / (seq.q_j j) ^ flow.p) / seq.q_j j

/-- Rescaled nonlocal forcing `η_j(τ) = λ(t_j + τ / q_j^p) / q_j`. -/
@[expose] def rescaledNonlocal {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (j : ℕ) (τ : ℝ) : ℝ :=
  flow.lam (seq.t_j j + τ / (seq.q_j j) ^ flow.p) / seq.q_j j

theorem rescaledTime_def {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow) (j : ℕ) (τ : ℝ) :
    rescaledTime flow seq j τ = seq.t_j j + τ / (seq.q_j j) ^ flow.p := rfl

theorem rescaledSpeed_def {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow) (j : ℕ) (θ τ : ℝ) :
    rescaledSpeed flow seq j θ τ =
      flow.v θ (seq.t_j j + τ / (seq.q_j j) ^ flow.p) / seq.q_j j := rfl

theorem rescaledNonlocal_def {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow) (j : ℕ) (τ : ℝ) :
    rescaledNonlocal flow seq j τ =
      flow.lam (seq.t_j j + τ / (seq.q_j j) ^ flow.p) / seq.q_j j := rfl

lemma rpow_q_pos {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow) (j : ℕ) :
    0 < (seq.q_j j) ^ flow.p := Real.rpow_pos_of_pos (seq.q_pos j) _

private lemma T_j_sub_rescaledTime {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow) (j : ℕ) (τ : ℝ) :
    seq.T_j j - rescaledTime flow seq j τ = (seq.H_j j - τ) / (seq.q_j j) ^ flow.p := by
  have hqp := (rpow_q_pos flow seq j).ne'
  unfold rescaledTime; rw [seq.H_def j, ← seq.q_def j]; field_simp [hqp]; ring

lemma rescaledTime_mem_Ioo_T_iff {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (j : ℕ) (τ : ℝ) :
    rescaledTime flow seq j τ ∈ Ioo 0 T ↔
      τ ∈ Ioo (-(seq.q_j j) ^ flow.p * seq.t_j j) ((seq.q_j j) ^ flow.p * (T - seq.t_j j)) := by
  have hqp := rpow_q_pos flow seq j; unfold rescaledTime
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · have := (lt_div_iff₀ hqp).mp (by linarith : -seq.t_j j < τ / (seq.q_j j) ^ flow.p); linarith
  · have := (div_lt_iff₀ hqp).mp (by linarith : τ / (seq.q_j j) ^ flow.p < T - seq.t_j j); linarith
  · have := (lt_div_iff₀ hqp).mpr (by nlinarith : -seq.t_j j * (seq.q_j j) ^ flow.p < τ); linarith
  · have := (div_lt_iff₀ hqp).mpr
      (by nlinarith : τ < (T - seq.t_j j) * (seq.q_j j) ^ flow.p); linarith

lemma rescaledTime_eventually_Ico {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {j : ℕ} {τ : ℝ} (ht : rescaledTime flow seq j τ ∈ Ioo 0 T) :
    ∀ᶠ s in 𝓝 τ, rescaledTime flow seq j s ∈ Ico 0 T := by
  have hτ := (rescaledTime_mem_Ioo_T_iff flow seq j τ).mp ht
  filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with s hs
  exact Ioo_subset_Ico_self ((rescaledTime_mem_Ioo_T_iff flow seq j s).mpr hs)

/-- For every `R > 0`, for sufficiently large `j`, `[-R, R]` maps into `(0, T_j) ⊆ (0, T)` under `τ
↦ t_j + τ / q_j^p`. -/
theorem eventually_rescaledTime_mem_Ioo {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {R : ℝ} (hR : 0 < R) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ τ ∈ Icc (-R) R,
      rescaledTime flow seq j τ ∈ Ioo 0 (seq.T_j j) := by
  have hp_pos : 0 < flow.p := by linarith [flow.two_le_p]
  set M_q : ℝ := max 1 ((2 * R / T) ^ (1 / flow.p))
  have hM_pos : 0 < M_q := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp seq.t_tendsto (T / 2) (half_pos flow.hT_pos))
  obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp (tendsto_atTop.mp seq.q_tendsto (M_q + 1))
  obtain ⟨J₃, hJ₃⟩ := eventually_atTop.mp (tendsto_atTop.mp seq.H_tendsto (R + 1))
  refine ⟨max J₁ (max J₂ J₃), fun j hj τ hτ ↦ ?_⟩
  have hdist := hJ₁ j (le_of_max_le_left hj); rw [Real.dist_eq, abs_lt] at hdist
  have hq_gt : M_q < seq.q_j j := by linarith [hJ₂ j (le_of_max_le_left (le_of_max_le_right hj))]
  have hH_gt : R < seq.H_j j := by linarith [hJ₃ j (le_of_max_le_right (le_of_max_le_right hj))]
  have hqp := rpow_q_pos flow seq j
  have hqp_gt : 2 * R / T < (seq.q_j j) ^ flow.p := by
    have hnn : 0 ≤ 2 * R / T := div_nonneg (by positivity) flow.hT_pos.le
    have h1 : 2 * R / T ≤ M_q ^ flow.p := by
      calc 2 * R / T = ((2 * R / T) ^ (1 / flow.p)) ^ flow.p := by
            rw [← Real.rpow_mul hnn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        _ ≤ M_q ^ flow.p := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) (le_max_right _ _) hp_pos.le
    linarith [Real.rpow_lt_rpow hM_pos.le hq_gt hp_pos]
  have h1 : (2 * R / T) * (T / 2) = R := by field_simp [flow.hT_pos.ne']
  have hlo' := (lt_div_iff₀ hqp).mpr (by nlinarith [flow.hT_pos, hτ.1, hdist.1] :
    -seq.t_j j * (seq.q_j j) ^ flow.p < τ)
  have hdiff_pos : 0 < seq.T_j j - rescaledTime flow seq j τ := by
    rw [T_j_sub_rescaledTime]; exact div_pos (by linarith [hτ.2]) hqp
  unfold rescaledTime at hdiff_pos ⊢; exact ⟨by linarith, by linarith⟩

lemma rescaledSpeed_smoothOn {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow) (j : ℕ) :
    ContDiffOn ℝ ∞ (uncurry (rescaledSpeed flow seq j))
      (univ ×ˢ Ioo (-(seq.q_j j) ^ flow.p * seq.t_j j)
        ((seq.q_j j) ^ flow.p * (T - seq.t_j j))) := by
  have hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1, seq.t_j j + p.2 / (seq.q_j j) ^ flow.p))
      (univ ×ˢ Ioo (-(seq.q_j j) ^ flow.p * seq.t_j j)
        ((seq.q_j j) ^ flow.p * (T - seq.t_j j))) :=
    (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.div_const _))).contDiffOn
  exact (ContDiffOn.comp flow.v_smooth hg fun p hp ↦ ⟨mem_univ _, Ioo_subset_Ico_self
    ((rescaledTime_mem_Ioo_T_iff flow seq j p.2).mpr hp.2)⟩).div_const (seq.q_j j)

lemma rescaledSpeed_slice_smooth {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {j : ℕ} {τ : ℝ} (ht : rescaledTime flow seq j τ ∈ Ico 0 T) :
    ContDiff ℝ ∞ (fun θ ↦ rescaledSpeed flow seq j θ τ) :=
  (flow.v_slice_smooth ht).div_const (seq.q_j j)

lemma rescaledSpeed_periodic {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {j : ℕ} {τ : ℝ} (ht : rescaledTime flow seq j τ ∈ Ico 0 T) :
    Periodic (fun θ ↦ rescaledSpeed flow seq j θ τ) (period m) := fun θ ↦ by
  unfold rescaledSpeed; exact congrArg (· / seq.q_j j) (flow.v_periodic _ ht θ)

lemma rescaledSpeed_pos {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {j : ℕ} (θ : ℝ) {τ : ℝ} (ht : rescaledTime flow seq j τ ∈ Ico 0 T) :
    0 < rescaledSpeed flow seq j θ τ :=
  div_pos (flow.v_pos θ (rescaledTime flow seq j τ) ht) (seq.q_pos j)

/-- Normalization `v_j(θ_j, 0) = 1` at the blow-up center. -/
theorem rescaledSpeed_self_zero {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow) (j : ℕ) :
    rescaledSpeed flow seq j (seq.θ_j j) 0 = 1 := by
  unfold rescaledSpeed; simp only [zero_div, add_zero, ← seq.q_def j]
  exact div_self (seq.q_pos j).ne'

/-- Positivity `0 < v_j(θ, 0)` at `τ = 0`. -/
theorem rescaledSpeed_zero_pos {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow) (j : ℕ) (θ : ℝ) :
    0 < rescaledSpeed flow seq j θ 0 :=
  rescaledSpeed_pos flow seq θ (by
    unfold rescaledTime; simp only [zero_div, add_zero]
    exact ⟨seq.t_nonneg j, lt_trans (seq.t_lt_T_j j) (seq.T_j_lt_T j)⟩)

/-- Upper bound `v_j(θ, 0) ≤ 1` at `τ = 0`. -/
theorem rescaledSpeed_zero_le_one {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow) (j : ℕ) (θ : ℝ) :
    rescaledSpeed flow seq j θ 0 ≤ 1 := by
  have hp_pos : 0 < flow.p := by linarith [flow.two_le_p]
  have hmax := seq.H_max j θ (seq.t_j j) ⟨seq.t_nonneg j, (seq.t_lt_T_j j).le⟩
  rw [seq.H_def j, ← seq.q_def j] at hmax
  have hpow_le := (mul_le_mul_iff_right₀ (sub_pos.mpr (seq.t_lt_T_j j))).mp hmax
  have hv_le : flow.v θ (seq.t_j j) ≤ seq.q_j j := by
    by_contra hgt; push Not at hgt
    exact not_lt_of_ge hpow_le (Real.rpow_lt_rpow (seq.q_pos j).le hgt hp_pos)
  unfold rescaledSpeed; simp only [zero_div, add_zero]; exact (div_le_one (seq.q_pos j)).mpr hv_le

/-- Hamilton bound `v_j(θ, τ)^p ≤ H_j / (H_j - τ)`. -/
theorem rescaledSpeed_rpow_p_le {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {j : ℕ} (θ : ℝ) {τ : ℝ}
    (ht : rescaledTime flow seq j τ ∈ Icc 0 (seq.T_j j)) (hτ : τ < seq.H_j j) :
    (rescaledSpeed flow seq j θ τ) ^ flow.p ≤ seq.H_j j / (seq.H_j j - τ) := by
  have hq_pos := seq.q_pos j; have hqp_pos := rpow_q_pos flow seq j
  set t : ℝ := rescaledTime flow seq j τ
  have hmax := seq.H_max j θ t ht
  rw [seq.H_def j, ← seq.q_def j] at hmax
  have hT_sub := T_j_sub_rescaledTime flow seq j τ
  unfold rescaledSpeed; change (flow.v θ t / seq.q_j j) ^ flow.p ≤ _
  rw [Real.div_rpow (flow.v_pos θ t ⟨ht.1, lt_of_le_of_lt ht.2 (seq.T_j_lt_T j)⟩).le hq_pos.le,
    div_le_div_iff₀ hqp_pos (sub_pos.mpr hτ)]
  have hmul := mul_le_mul_of_nonneg_right hmax hqp_pos.le
  have hlhs : (seq.T_j j - t) * (flow.v θ t) ^ flow.p * (seq.q_j j) ^ flow.p =
      (flow.v θ t) ^ flow.p * (seq.H_j j - τ) := by
    dsimp only [t]; rw [hT_sub]; field_simp [hqp_pos.ne']
  have hrhs : (seq.T_j j - seq.t_j j) * (seq.q_j j) ^ flow.p * (seq.q_j j) ^ flow.p =
      seq.H_j j * (seq.q_j j) ^ flow.p := by rw [seq.H_def j, ← seq.q_def j]
  rwa [hlhs, hrhs] at hmul

/-- Evolution equation `(v_j)_τ = (α v_j^p / φ(θ)) ((v_j)_{θθ} + v_j - η_j(τ))`. -/
theorem deriv_rescaledSpeed_eq {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {j : ℕ} {θ τ : ℝ} (ht : rescaledTime flow seq j τ ∈ Ioo 0 T) :
    deriv (rescaledSpeed flow seq j θ) τ =
      (α * (rescaledSpeed flow seq j θ τ) ^ flow.p / a.φ θ) *
        (deriv (deriv (fun θ' ↦ rescaledSpeed flow seq j θ' τ)) θ +
          rescaledSpeed flow seq j θ τ - rescaledNonlocal flow seq j τ) := by
  set t : ℝ := rescaledTime flow seq j τ
  have ht_ico : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
  have hq_pos := seq.q_pos j; have hqp_pos := rpow_q_pos flow seq j
  have hv_time : ContDiffOn ℝ ∞ (flow.v θ) (Ioo 0 T) :=
    flow.v_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ hs ↦ ⟨mem_univ θ, Ioo_subset_Ico_self hs⟩
  have hd_time : HasDerivAt (rescaledSpeed flow seq j θ)
      ((deriv (flow.v θ) t * (1 / (seq.q_j j) ^ flow.p)) / seq.q_j j) τ := by
    have ht_d : HasDerivAt (fun s ↦ seq.t_j j + s / (seq.q_j j) ^ flow.p)
        (1 / (seq.q_j j) ^ flow.p) τ := by
      simpa using ((hasDerivAt_id τ).div_const ((seq.q_j j) ^ flow.p)).const_add (seq.t_j j)
    have hvt_d := ((hv_time.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt
      (by simp)).hasDerivAt
    exact (hvt_d.comp τ ht_d).div_const (seq.q_j j)
  have hd2_theta : deriv (deriv (fun θ' ↦ rescaledSpeed flow seq j θ' τ)) θ =
      deriv (deriv (fun θ' ↦ flow.v θ' t)) θ / seq.q_j j := by
    have hv_s := flow.v_slice_smooth ht_ico
    have hv1_s : ContDiff ℝ ∞ (deriv (fun θ' ↦ flow.v θ' t)) := by simpa using hv_s.iterate_deriv 1
    have hd1 : deriv (fun θ' ↦ rescaledSpeed flow seq j θ' τ) =
        fun θ' ↦ deriv (fun θ'' ↦ flow.v θ'' t) θ' / seq.q_j j := funext fun θ' ↦
      (((hv_s.differentiable (by simp) θ').hasDerivAt).div_const (seq.q_j j)).deriv
    rw [hd1]; exact (((hv1_s.differentiable (by simp) θ).hasDerivAt).div_const (seq.q_j j)).deriv
  rw [hd_time.deriv, flow.v_evol θ t ht, hd2_theta]
  unfold rescaledSpeed rescaledNonlocal; rw [flow.lam_def]
  rw [← flow.p_def, ← show t = seq.t_j j + τ / (seq.q_j j) ^ flow.p from rfl,
    Real.div_rpow (flow.v_pos θ t ht_ico).le hq_pos.le]
  field_simp [(a.φ_pos θ).ne', hq_pos.ne', hqp_pos.ne']

/-! ### Space-time compactness (`Lemma 4.1` & `Lemma 4.2`) -/

/-- Rescaled gradient estimate: for every `R > 0`, there exist `C_R > 0` and `J : ℕ` such that
`v_j(θ, τ) ≤ C_R` and `|(v_j)_θ(θ, τ)| ≤ C_R` for all `j ≥ J`, `θ ∈ ℝ`, and `τ ∈ [-R, R]`. -/
theorem rescaled_gradient_bound {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {R : ℝ} (hR : 0 < R) :
    ∃ C_R > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ θ : ℝ, ∀ τ ∈ Icc (-R) R,
      rescaledSpeed flow seq j θ τ ≤ C_R ∧
        |deriv (fun θ' ↦ rescaledSpeed flow seq j θ' τ) θ| ≤ C_R := by
  have hp_pos : 0 < flow.p := by linarith [flow.two_le_p]
  obtain ⟨φ_min, _, hφ_pos, hφ_bounds⟩ := a.exists_φ_bounds flow.hm
  obtain ⟨M_dφ, hM_dφ_nn, hM_dφ⟩ := a.exists_deriv_φ_bound flow.hm
  have ht0_ico : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, flow.hT_pos⟩
  have hcont0 : Continuous (fun θ ↦ gradientEnergy flow θ 0) :=
    ((flow.v_slice_smooth ht0_ico).continuous.pow 2).add
      (((flow.v_slice_smooth ht0_ico).iterate_deriv 1).continuous.pow 2)
  obtain ⟨θ_init, _, hmax_init⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (period_nonneg m)) hcont0.continuousOn
  set C_I : ℝ := max 0 (gradientEnergy flow θ_init 0)
  have hCI_nn : 0 ≤ C_I := le_max_left _ _
  have hCI : ∀ θ, gradientEnergy flow θ 0 ≤ C_I := fun θ ↦ by
    have hper0 : Periodic (fun x ↦ gradientEnergy flow x 0) (period m) := fun x ↦ by
      have hvp := flow.v_periodic 0 ht0_ico x
      have hdvp := periodic_deriv_of_periodic
        ((flow.v_slice_smooth ht0_ico).differentiable (by simp)) (flow.v_periodic 0 ht0_ico) x
      simp only [gradientEnergy_def, hvp, hdvp]
    obtain ⟨y, hy, hy_eq⟩ := hper0.exists_mem_Ico (period_pos flow.hm) θ 0
    rw [zero_add] at hy; rw [hy_eq]
    exact (hmax_init (Ico_subset_Icc_self hy)).trans (le_max_right _ _)
  set C_φ : ℝ := 1 + M_dφ ^ 2 / (4 * φ_min ^ 2)
  set B_R : ℝ := max (C_φ * ((2 : ℝ) ^ (1 / flow.p)) ^ 2) C_I
  have hBR_nn : 0 ≤ B_R := le_trans hCI_nn (le_max_right _ _)
  obtain ⟨J₀, hJ₀⟩ := eventually_rescaledTime_mem_Ioo flow seq hR
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp
    ((tendsto_atTop.mp seq.H_tendsto (2 * R + 1)).and (tendsto_atTop.mp seq.q_tendsto 1))
  refine ⟨Real.sqrt B_R + 1, by positivity, max J₀ J₁, fun j hj θ τ hτ ↦ ?_⟩
  set v := rescaledSpeed flow seq j
  obtain ⟨hH_gt, hq_ge1⟩ := hJ₁ j (le_of_max_le_right hj)
  have hq_pos := seq.q_pos j; have hqp_pos := rpow_q_pos flow seq j
  set t : ℝ := rescaledTime flow seq j τ
  have ht_ioo : t ∈ Ioo 0 (seq.T_j j) := hJ₀ j (le_of_max_le_left hj) τ hτ
  have ht_ico : t ∈ Ico 0 T := ⟨ht_ioo.1.le, lt_trans ht_ioo.2 (seq.T_j_lt_T j)⟩
  set M_v : ℝ := (2 : ℝ) ^ (1 / flow.p) * seq.q_j j
  have hMv_pos : 0 < M_v := mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hq_pos
  have hv_bound : ∀ θ', ∀ s ∈ Icc 0 t, flow.v θ' s ≤ M_v := fun θ' s hs ↦ by
    have hmax := seq.H_max j θ' s ⟨hs.1, le_trans hs.2 ht_ioo.2.le⟩
    rw [seq.H_def j, ← seq.q_def j] at hmax
    have h1 : (seq.T_j j - t) * (flow.v θ' s) ^ flow.p ≤
        (seq.T_j j - seq.t_j j) * (seq.q_j j) ^ flow.p :=
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hs.2 _)
        (Real.rpow_nonneg (flow.v_pos θ' s (Icc_subset_Ico_right ht_ico.2 hs)).le _)).trans hmax
    have hq_eq : (seq.T_j j - seq.t_j j) * (seq.q_j j) ^ flow.p / (seq.T_j j - t) =
        (seq.H_j j / (seq.H_j j - τ)) * (seq.q_j j) ^ flow.p := by
      change (seq.T_j j - seq.t_j j) * (seq.q_j j) ^ flow.p /
        (seq.T_j j - rescaledTime flow seq j τ) = _
      rw [T_j_sub_rescaledTime, seq.H_def j, ← seq.q_def j]; field_simp [hqp_pos.ne']
    have hfrac : seq.H_j j / (seq.H_j j - τ) ≤ 2 := by
      rw [div_le_iff₀ (by linarith [hτ.2])]; linarith [hτ.2]
    have hpow_le : (flow.v θ' s) ^ flow.p ≤ 2 * (seq.q_j j) ^ flow.p :=
      ((le_div_iff₀' (sub_pos.mpr ht_ioo.2)).mpr h1).trans
        (hq_eq ▸ mul_le_mul_of_nonneg_right hfrac hqp_pos.le)
    by_contra hgt; push Not at hgt
    have hMv_pow : M_v ^ flow.p = 2 * (seq.q_j j) ^ flow.p := by
      dsimp [M_v]; rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) hq_pos.le,
        ← Real.rpow_mul zero_le_two, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    exact not_lt_of_ge hpow_le (hMv_pow ▸ Real.rpow_lt_rpow hMv_pos.le hgt hp_pos)
  have hgrad := flow.gradient_estimate hφ_pos (fun x ↦ (hφ_bounds x).1)
    hM_dφ_nn hM_dφ ht_ico hMv_pos.le hv_bound hCI_nn hCI θ t ⟨ht_ioo.1.le, le_rfl⟩
  have hd_eq : deriv (fun θ' ↦ v θ' τ) θ = deriv (fun θ' ↦ flow.v θ' t) θ / seq.q_j j :=
    ((((flow.v_slice_smooth ht_ico).differentiable (by simp) θ).hasDerivAt).div_const
      (seq.q_j j)).deriv
  have hsum_le : (v θ τ) ^ 2 + (deriv (fun θ' ↦ v θ' τ) θ) ^ 2 ≤ B_R := by
    have hdiv : (v θ τ) ^ 2 + (deriv (fun θ' ↦ v θ' τ) θ) ^ 2 =
        gradientEnergy flow θ t / (seq.q_j j) ^ 2 := by
      rw [hd_eq]; dsimp only [v]; unfold rescaledSpeed; rw [gradientEnergy_def]
      change (flow.v θ t / seq.q_j j) ^ 2 + (deriv (fun θ' ↦ flow.v θ' t) θ / seq.q_j j) ^ 2 = _
      ring
    rw [hdiv, div_le_iff₀ (sq_pos_of_pos hq_pos)]
    have h1 : C_φ * M_v ^ 2 ≤ B_R * (seq.q_j j) ^ 2 := by
      rw [show C_φ * M_v ^ 2 = (C_φ * ((2 : ℝ) ^ (1 / flow.p)) ^ 2) * (seq.q_j j) ^ 2 by
        dsimp [M_v]; ring]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h2 : C_I ≤ B_R * (seq.q_j j) ^ 2 := by
      have : 1 ≤ (seq.q_j j) ^ 2 := by nlinarith
      nlinarith [le_max_right (C_φ * ((2 : ℝ) ^ (1 / flow.p)) ^ 2) C_I]
    exact hgrad.trans (max_le h1 h2)
  have hv_sq : (v θ τ) ^ 2 ≤ B_R := by linarith [sq_nonneg (deriv (fun θ' ↦ v θ' τ) θ)]
  have hdv_sq : (deriv (fun θ' ↦ v θ' τ) θ) ^ 2 ≤ B_R := by linarith [sq_nonneg (v θ τ)]
  refine ⟨?_, ?_⟩
  · have hpos := rescaledSpeed_pos flow seq θ ht_ico
    nlinarith [Real.sq_sqrt hBR_nn, Real.sqrt_nonneg B_R]
  · rw [← sq_abs] at hdv_sq
    nlinarith [abs_nonneg (deriv (fun θ' ↦ v θ' τ) θ), Real.sq_sqrt hBR_nn, Real.sqrt_nonneg B_R]

private lemma rescaled_divergence_bounds {m : ℕ} {a : Anisotropy m} {α T l₀ M_0 R : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (hl₀_pos : 0 < l₀) (hl₀ : ∀ t ∈ Ico 0 T, l₀ ≤ flow.L t)
    (hM_0_pos : 0 < M_0) (J : ℕ)
    (hq_ge1 : ∀ j ≥ J, 1 ≤ seq.q_j j)
    (ht_ioo : ∀ j ≥ J, ∀ τ ∈ Icc (-R) R, rescaledTime flow seq j τ ∈ Ioo 0 T)
    (hv_bound : ∀ j ≥ J, ∀ θ' : ℝ, ∀ τ ∈ Icc (-R) R, rescaledSpeed flow seq j θ' τ ≤ M_0 ∧
      |deriv (fun θ'' ↦ rescaledSpeed flow seq j θ'' τ) θ'| ≤ M_0) :
    ∃ M_F M_G : ℝ, 0 ≤ M_F ∧ 0 ≤ M_G ∧
      ∀ j ≥ J, ∀ τ ∈ Icc (-R) R, ∀ θ,
        |((α * (rescaledSpeed flow seq j θ τ) ^ flow.p / a.φ θ) *
            deriv (fun θ' ↦ rescaledSpeed flow seq j θ' τ) θ)| ≤ M_F ∧
        |(-(deriv (fun θ' ↦ α * (rescaledSpeed flow seq j θ' τ) ^ flow.p / a.φ θ') θ) *
            deriv (fun θ' ↦ rescaledSpeed flow seq j θ' τ) θ +
          (α * (rescaledSpeed flow seq j θ τ) ^ flow.p / a.φ θ) *
            (rescaledSpeed flow seq j θ τ - rescaledNonlocal flow seq j τ))| ≤ M_G ∧
        deriv (rescaledSpeed flow seq j θ) τ =
          deriv (fun θ' ↦ (α * (rescaledSpeed flow seq j θ' τ) ^ flow.p / a.φ θ') *
            deriv (fun θ'' ↦ rescaledSpeed flow seq j θ'' τ) θ') θ +
          (-(deriv (fun θ' ↦ α * (rescaledSpeed flow seq j θ' τ) ^ flow.p / a.φ θ') θ) *
            deriv (fun θ' ↦ rescaledSpeed flow seq j θ' τ) θ +
          (α * (rescaledSpeed flow seq j θ τ) ^ flow.p / a.φ θ) *
            (rescaledSpeed flow seq j θ τ - rescaledNonlocal flow seq j τ)) := by
  obtain ⟨φ_min, _, hφ_pos, hφ_bounds⟩ := a.exists_φ_bounds flow.hm
  obtain ⟨M_dφ, hM_dφ_nn, hM_dφ⟩ := a.exists_deriv_φ_bound flow.hm
  have hα := flow.hα_pos; have hK_pos := a.totalAnisotropicCurvature_pos flow.hm
  have hp_pos : 0 < flow.p := by linarith [flow.two_le_p]
  have hp1_pos : 0 < flow.p - 1 := by linarith [flow.two_le_p]
  set M_η : ℝ := (a.totalAnisotropicCurvature / l₀) ^ α
  have hM_η_nn : 0 ≤ M_η := Real.rpow_nonneg (div_nonneg hK_pos.le hl₀_pos.le) _
  set M_F : ℝ := α * M_0 ^ flow.p * M_0 / φ_min
  set M_G : ℝ := (α * flow.p * M_0 ^ (flow.p - 1) * M_0 / φ_min +
    α * M_0 ^ flow.p * M_dφ / φ_min ^ 2) * M_0 + (α * M_0 ^ flow.p / φ_min) * (M_0 + M_η)
  refine ⟨M_F, M_G, by positivity, by positivity, fun j hj τ hτ θ ↦ ?_⟩
  set v := rescaledSpeed flow seq j; set η := rescaledNonlocal flow seq j
  have hφθ : 0 < a.φ θ := hφ_pos.trans_le (hφ_bounds θ).1
  have ht := Ioo_subset_Ico_self (ht_ioo j hj τ hτ)
  obtain ⟨hv_le, hdv_le⟩ := hv_bound j hj θ τ hτ
  have hv_pos := rescaledSpeed_pos flow seq θ ht
  have hvp_le := Real.rpow_le_rpow hv_pos.le hv_le hp_pos.le
  have hvp1_le := Real.rpow_le_rpow hv_pos.le hv_le hp1_pos.le
  have hcoeff_nn : 0 ≤ α * (v θ τ) ^ flow.p / a.φ θ :=
    div_nonneg (mul_nonneg hα.le (Real.rpow_nonneg hv_pos.le _)) hφθ.le
  have hcoeff_le : α * (v θ τ) ^ flow.p / a.φ θ ≤ α * M_0 ^ flow.p / φ_min :=
    div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hvp_le hα.le) hφ_pos (hφ_bounds θ).1
  have hη_le : |η τ| ≤ M_η := by
    have hlam_pos := flow.lam_pos ht
    change |flow.lam (rescaledTime flow seq j τ) / seq.q_j j| ≤ M_η
    rw [abs_of_pos (div_pos hlam_pos (seq.q_pos j))]
    refine (div_le_self hlam_pos.le (hq_ge1 j hj)).trans ((flow.lam_le_rpow_div ht).trans ?_)
    exact Real.rpow_le_rpow (div_nonneg hK_pos.le (flow.L_pos ht).le)
      (div_le_div_of_nonneg_left hK_pos.le hl₀_pos (hl₀ _ ht)) hα.le
  have hv_s : ContDiff ℝ ∞ (fun θ' ↦ v θ' τ) := rescaledSpeed_slice_smooth flow seq ht
  have hv1_s : ContDiff ℝ ∞ (deriv (fun θ' ↦ v θ' τ)) := by simpa using hv_s.iterate_deriv 1
  have hvd : HasDerivAt (fun θ' ↦ v θ' τ) (deriv (fun θ' ↦ v θ' τ) θ) θ :=
    (hv_s.differentiable (by simp) θ).hasDerivAt
  have hdb : deriv (fun θ' ↦ α * (v θ' τ) ^ flow.p / a.φ θ') θ =
      (α * flow.p * (v θ τ) ^ (flow.p - 1) * deriv (fun θ' ↦ v θ' τ) θ) / a.φ θ -
      (α * (v θ τ) ^ flow.p * deriv a.φ θ) / (a.φ θ) ^ 2 := by
    have hnum :=
      ((Real.hasDerivAt_rpow_const (p := flow.p) (Or.inl hv_pos.ne')).comp θ hvd).const_mul α
    have hden := (a.φ_smooth.differentiable (by simp) θ).hasDerivAt
    have hq_d : deriv (fun θ' ↦ α * (v θ' τ) ^ flow.p / a.φ θ') θ =
        (α * (flow.p * (v θ τ) ^ (flow.p - 1) * deriv (fun θ' ↦ v θ' τ) θ) * a.φ θ -
          α * (v θ τ) ^ flow.p * deriv a.φ θ) / (a.φ θ) ^ 2 := (hnum.div hden hφθ.ne').deriv
    rw [hq_d]; field_simp [hφθ.ne']
  have hdb_le : |deriv (fun θ' ↦ α * (v θ' τ) ^ flow.p / a.φ θ') θ| ≤
      α * flow.p * M_0 ^ (flow.p - 1) * M_0 / φ_min + α * M_0 ^ flow.p * M_dφ / φ_min ^ 2 := by
    rw [hdb]
    have hc1 : 0 ≤ α * flow.p * (v θ τ) ^ (flow.p - 1) :=
      mul_nonneg (mul_nonneg hα.le hp_pos.le) (Real.rpow_nonneg hv_pos.le _)
    have hc2 : 0 ≤ α * (v θ τ) ^ flow.p := mul_nonneg hα.le (Real.rpow_nonneg hv_pos.le _)
    have h1 : |(α * flow.p * (v θ τ) ^ (flow.p - 1) * deriv (fun θ' ↦ v θ' τ) θ) / a.φ θ| ≤
        α * flow.p * M_0 ^ (flow.p - 1) * M_0 / φ_min := by
      rw [abs_div, abs_of_pos hφθ, abs_mul, abs_of_nonneg hc1]
      exact div_le_div₀ (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left hvp1_le (by positivity)) hdv_le
          (abs_nonneg _) (by positivity)) hφ_pos (hφ_bounds θ).1
    have h2 : |(α * (v θ τ) ^ flow.p * deriv a.φ θ) / (a.φ θ) ^ 2| ≤
        α * M_0 ^ flow.p * M_dφ / φ_min ^ 2 := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hφθ), abs_mul, abs_of_nonneg hc2]
      exact div_le_div₀ (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left hvp_le hα.le) (hM_dφ θ)
          (abs_nonneg _) (by positivity))
        (sq_pos_of_pos hφ_pos) (pow_le_pow_left₀ hφ_pos.le (hφ_bounds θ).1 2)
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hrp_s : ContDiff ℝ ∞ (fun θ' ↦ (v θ' τ) ^ flow.p) :=
    contDiff_iff_contDiffAt.mpr fun θ' ↦ by
      simpa [Function.comp_def] using
        (Real.contDiffAt_rpow_const_of_ne (rescaledSpeed_pos flow seq θ' ht).ne').comp θ'
          (hv_s.contDiffAt (x := θ'))
  have hb_s : ContDiff ℝ ∞ (fun θ' ↦ α * (v θ' τ) ^ flow.p / a.φ θ') :=
    ((contDiff_const (c := α)).mul hrp_s).div a.φ_smooth fun θ' ↦ (a.φ_pos θ').ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg hcoeff_nn]; dsimp only [M_F]
    calc (α * (v θ τ) ^ flow.p / a.φ θ) * |deriv (fun θ' ↦ v θ' τ) θ|
        ≤ (α * M_0 ^ flow.p / φ_min) * M_0 :=
          mul_le_mul hcoeff_le hdv_le (abs_nonneg _) (by positivity)
      _ = α * M_0 ^ flow.p * M_0 / φ_min := by ring
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg]; exact mul_le_mul hdb_le hdv_le (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_of_nonneg hcoeff_nn]
      exact mul_le_mul hcoeff_le
        ((abs_sub _ _).trans (add_le_add (by rw [abs_of_pos hv_pos]; exact hv_le) hη_le))
        (abs_nonneg (v θ τ - η τ)) (by positivity)
  · have hprod_d := ((hb_s.differentiable (by simp) θ).hasDerivAt).mul
      ((hv1_s.differentiable (by simp) θ).hasDerivAt)
    have hprod_eq : deriv (fun θ' ↦ (α * (v θ' τ) ^ flow.p / a.φ θ') *
        deriv (fun θ'' ↦ v θ'' τ) θ') θ =
        deriv (fun θ' ↦ α * (v θ' τ) ^ flow.p / a.φ θ') θ * deriv (fun θ' ↦ v θ' τ) θ +
        (α * (v θ τ) ^ flow.p / a.φ θ) * deriv (deriv (fun θ' ↦ v θ' τ)) θ := hprod_d.deriv
    rw [deriv_rescaledSpeed_eq flow seq (ht_ioo j hj τ hτ), hprod_eq]; ring

/-- Time equicontinuity: for every `R > 0`, there exist `C_R > 0` and `J: ℕ` such that `|v_j(θ₀, τ₂)
- v_j(θ₀, τ₁)| ≤ C_R |τ₂ - τ₁|^{1/2}` for all `j ≥ J`, `θ₀ ∈ ℝ`, and `τ₁, τ₂ ∈ [-R, R]`. -/
theorem rescaled_time_equicont {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (hl₀ : ∃ l₀ > 0, ∀ t ∈ Ico 0 T, l₀ ≤ flow.L t)
    {R : ℝ} (hR : 0 < R) :
    ∃ C_R > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ θ₀ : ℝ, ∀ τ₁ ∈ Icc (-R) R, ∀ τ₂ ∈ Icc (-R) R,
      |rescaledSpeed flow seq j θ₀ τ₂ - rescaledSpeed flow seq j θ₀ τ₁| ≤
        C_R * |τ₂ - τ₁| ^ (1 / 2 : ℝ) := by
  obtain ⟨l₀, hl₀_pos, hl₀⟩ := hl₀
  obtain ⟨M_0, hM_0_pos, J₀, hJ₀⟩ := rescaled_gradient_bound flow seq hR
  obtain ⟨J₁, hJ₁⟩ := eventually_rescaledTime_mem_Ioo flow seq hR
  obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp (tendsto_atTop.mp seq.q_tendsto 1)
  set J : ℕ := max J₀ (max J₁ J₂)
  obtain ⟨M_F, M_G, hMF_nn, hMG_nn, hFG⟩ := rescaled_divergence_bounds flow seq hl₀_pos hl₀
    hM_0_pos J (fun j hj ↦ hJ₂ j (le_of_max_le_right (le_of_max_le_right hj)))
    (fun j hj τ hτ ↦ ⟨(hJ₁ j (le_of_max_le_left (le_of_max_le_right hj)) τ hτ).1,
      lt_trans (hJ₁ j (le_of_max_le_left (le_of_max_le_right hj)) τ hτ).2 (seq.T_j_lt_T j)⟩)
    (fun j hj θ' τ hτ ↦ hJ₀ j (le_of_max_le_left hj) θ' τ hτ)
  set C_R : ℝ := 2 * M_0 + M_F + M_G
  have hCR_pos : 0 < C_R := by positivity
  refine ⟨C_R, hCR_pos, J, fun j hj θ₀ τ₁ hτ₁ τ₂ hτ₂ ↦ ?_⟩
  set v := rescaledSpeed flow seq j; set η := rescaledNonlocal flow seq j
  have hj₀ := le_of_max_le_left hj; have hj₁ := le_of_max_le_left (le_of_max_le_right hj)
  have ht_ioo : ∀ τ ∈ Icc (-R) R, rescaledTime flow seq j τ ∈ Ioo 0 T := fun τ hτ ↦
    ⟨(hJ₁ j hj₁ τ hτ).1, lt_trans (hJ₁ j hj₁ τ hτ).2 (seq.T_j_lt_T j)⟩
  have ht_ico : ∀ τ ∈ Icc (-R) R, rescaledTime flow seq j τ ∈ Ico 0 T :=
    fun τ hτ ↦ Ioo_subset_Ico_self (ht_ioo τ hτ)
  let F_j : ℝ → ℝ → ℝ := fun θ τ ↦ (α * (v θ τ) ^ flow.p / a.φ θ) * deriv (fun θ' ↦ v θ' τ) θ
  let G_j : ℝ → ℝ → ℝ := fun θ τ ↦
    -(deriv (fun θ' ↦ α * (v θ' τ) ^ flow.p / a.φ θ') θ) * deriv (fun θ' ↦ v θ' τ) θ +
    (α * (v θ τ) ^ flow.p / a.φ θ) * (v θ τ - η τ)
  set Δ : ℝ := |τ₂ - τ₁|
  have hsteklov : ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      |v θ₀ τ₂ - v θ₀ τ₁| ≤ 2 * M_0 * h + M_F * (Δ / h) + M_G * Δ := by
    intro h hh_pos hh_le1
    let A : ℝ → ℝ := fun τ ↦ (2 * h)⁻¹ * ∫ θ in (θ₀ - h)..(θ₀ + h), v θ τ
    have hab : θ₀ - h ≤ θ₀ + h := by linarith
    have hA_near : ∀ τ ∈ Icc (-R) R, |v θ₀ τ - A τ| ≤ M_0 * h := fun τ hτ ↦ by
      have hv_s : ContDiff ℝ ∞ (fun θ' ↦ v θ' τ) :=
        rescaledSpeed_slice_smooth flow seq (ht_ico τ hτ)
      have hv_d := hv_s.differentiable (by simp)
      have hconst : (2 * h)⁻¹ * ∫ _ in (θ₀ - h)..(θ₀ + h), v θ₀ τ = v θ₀ τ := by
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show (θ₀ + h) - (θ₀ - h) = 2 * h by ring, ← mul_assoc,
          inv_mul_cancel₀ (by positivity : 2 * h ≠ 0), one_mul]
      have hsub_eq : v θ₀ τ - A τ = (2 * h)⁻¹ * ∫ θ in (θ₀ - h)..(θ₀ + h), (v θ₀ τ - v θ τ) := by
        conv_lhs => rw [← hconst]
        dsimp [A]; rw [← mul_sub, ← intervalIntegral.integral_sub intervalIntegrable_const
          (hv_s.continuous.intervalIntegrable _ _)]
      rw [hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
      have hint_le := abs_integral_le_mul_of_le hab
        ((continuous_const (y := v θ₀ τ)).sub hv_s.continuous) fun θ hθ ↦ by
          dsimp only [Pi.sub_apply]
          have hθ' : θ ∈ Icc (θ₀ - h) (θ₀ + h) := Set.uIcc_of_le hab ▸ hθ
          have hlip := abs_sub_le_mul_of_hasDerivAt_Icc
            (f := fun θ' ↦ v θ' τ) (f' := deriv (fun θ' ↦ v θ' τ))
            (x := θ) (y := θ₀) hv_d.continuous.continuousOn
            (fun x _ ↦ (hv_d x).hasDerivAt) (fun x _ ↦ (hJ₀ j hj₀ x τ hτ).2) hθ'
            ⟨by linarith, by linarith⟩
          have hθ1 : θ₀ - h ≤ θ := hθ'.1; have hθ2 : θ ≤ θ₀ + h := hθ'.2
          have habs_sub : |θ₀ - θ| ≤ h := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
          exact hlip.trans (mul_le_mul_of_nonneg_left habs_sub hM_0_pos.le)
      calc (2 * h)⁻¹ * |∫ θ in (θ₀ - h)..(θ₀ + h), (v θ₀ τ - v θ τ)|
          ≤ (2 * h)⁻¹ * ((θ₀ + h - (θ₀ - h)) * (M_0 * h)) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (by positivity))
        _ = M_0 * h := by field_simp [hh_pos.ne']; ring
    have hA_deriv : ∀ τ ∈ Icc (-R) R, HasDerivAt A ((2 * h)⁻¹ * ∫ θ in (θ₀ - h)..(θ₀ + h),
          deriv (v θ) τ) τ ∧
        |(2 * h)⁻¹ * ∫ θ in (θ₀ - h)..(θ₀ + h), deriv (v θ) τ| ≤ M_F / h + M_G := fun τ hτ ↦ by
      have hv_sm := rescaledSpeed_smoothOn flow seq j
      have hd_int := hasDerivAt_integral_of_smooth_Ioo
        (F := fun s θ ↦ v θ s) (F' := fun s θ ↦ deriv (v θ) s) hab
        (ContinuousOn.comp hv_sm.continuousOn (continuous_snd.prodMk continuous_fst).continuousOn
          fun p hp ↦ ⟨mem_univ p.2, hp.1⟩)
        (ContinuousOn.comp (contDiffOn_partial_tau hv_sm).continuousOn
          (continuous_snd.prodMk continuous_fst).continuousOn fun p hp ↦ ⟨mem_univ p.2, hp.1⟩)
        (fun s hs θ _ ↦ hasDerivAt_tau_of_smoothOn hv_sm θ hs)
        ((rescaledTime_mem_Ioo_T_iff flow seq j τ).mp (ht_ioo τ hτ))
      refine ⟨hd_int.const_mul (2 * h)⁻¹, ?_⟩
      have ht := ht_ico τ hτ
      have hv_s : ContDiff ℝ ∞ (fun θ' ↦ v θ' τ) := rescaledSpeed_slice_smooth flow seq ht
      have hv1_s : ContDiff ℝ ∞ (deriv (fun θ' ↦ v θ' τ)) := by simpa using hv_s.iterate_deriv 1
      have hrp : ContDiff ℝ ∞ (fun θ' ↦ (v θ' τ) ^ flow.p) :=
        contDiff_iff_contDiffAt.mpr fun θ' ↦ by
          simpa [Function.comp_def] using
            (Real.contDiffAt_rpow_const_of_ne (rescaledSpeed_pos flow seq θ' ht).ne').comp θ'
              (hv_s.contDiffAt (x := θ'))
      have hq_s : ContDiff ℝ ∞ (fun θ' ↦ α * (v θ' τ) ^ flow.p / a.φ θ') :=
        ((contDiff_const (c := α)).mul hrp).div a.φ_smooth fun θ' ↦ (a.φ_pos θ').ne'
      have hF_s : ContDiff ℝ ∞ (fun θ' ↦ F_j θ' τ) := hq_s.mul hv1_s
      have hF'_c : Continuous (deriv (fun θ' ↦ F_j θ' τ)) := by
        simpa using (hF_s.iterate_deriv 1).continuous
      have hG_c : Continuous (fun θ' ↦ G_j θ' τ) :=
        ((by simpa using (hq_s.iterate_deriv 1).continuous :
          Continuous (deriv (fun θ' ↦ α * (v θ' τ) ^ flow.p / a.φ θ'))).neg.mul
          hv1_s.continuous).add (hq_s.continuous.mul (hv_s.continuous.sub continuous_const))
      have hint_split : (∫ θ in (θ₀ - h)..(θ₀ + h), deriv (v θ) τ) =
          (F_j (θ₀ + h) τ - F_j (θ₀ - h) τ) + ∫ θ in (θ₀ - h)..(θ₀ + h), G_j θ τ := by
        rw [intervalIntegral.integral_congr fun θ _ ↦ (hFG j hj τ hτ θ).2.2,
          intervalIntegral.integral_add (hF'_c.intervalIntegrable (θ₀ - h) (θ₀ + h))
            (hG_c.intervalIntegrable (θ₀ - h) (θ₀ + h)),
          intervalIntegral.integral_deriv_eq_sub (fun θ _ ↦ hF_s.differentiable (by simp) θ)
            (hF'_c.intervalIntegrable (θ₀ - h) (θ₀ + h))]
      rw [hint_split, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
      have hG_int_le := abs_integral_le_mul_of_le hab hG_c fun θ _ ↦ (hFG j hj τ hτ θ).2.1
      have hF_diff := (abs_sub _ _).trans (add_le_add (hFG j hj τ hτ (θ₀ + h)).1
        (hFG j hj τ hτ (θ₀ - h)).1)
      have htot : |(F_j (θ₀ + h) τ - F_j (θ₀ - h) τ) + ∫ θ in (θ₀ - h)..(θ₀ + h), G_j θ τ| ≤
          2 * M_F + (θ₀ + h - (θ₀ - h)) * M_G :=
        (abs_add_le _ _).trans (add_le_add (by linarith) hG_int_le)
      calc (2 * h)⁻¹ * |(F_j (θ₀ + h) τ - F_j (θ₀ - h) τ) + ∫ θ in (θ₀ - h)..(θ₀ + h), G_j θ τ|
          ≤ (2 * h)⁻¹ * (2 * M_F + (θ₀ + h - (θ₀ - h)) * M_G) :=
            mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr (by positivity))
        _ = M_F / h + M_G := by field_simp [hh_pos.ne']; ring
    have hA_diff : |A τ₂ - A τ₁| ≤ M_F * (Δ / h) + M_G * Δ := by
      have hlip := abs_sub_le_mul_of_hasDerivAt_Icc
        (fun τ hτ ↦ (hA_deriv τ hτ).1.continuousAt.continuousWithinAt)
        (fun τ hτ ↦ (hA_deriv τ (Ioo_subset_Icc_self hτ)).1)
        (fun τ hτ ↦ (hA_deriv τ (Ioo_subset_Icc_self hτ)).2) hτ₁ hτ₂
      calc |A τ₂ - A τ₁| ≤ (M_F / h + M_G) * Δ := hlip
        _ = M_F * (Δ / h) + M_G * Δ := by ring
    have h1 := abs_sub_le (v θ₀ τ₂) (A τ₂) (v θ₀ τ₁)
    have h2 := abs_sub_le (A τ₂) (A τ₁) (v θ₀ τ₁)
    rw [abs_sub_comm (A τ₁) (v θ₀ τ₁)] at h2
    linarith [hA_near τ₂ hτ₂, hA_near τ₁ hτ₁]
  rcases eq_or_lt_of_le (abs_nonneg (τ₂ - τ₁)) with hΔ0 | hΔ_pos
  · rw [sub_eq_zero.mp (abs_eq_zero.mp hΔ0.symm), sub_self, abs_zero]; positivity
  · rcases le_or_gt Δ 1 with hΔ_le1 | hΔ_gt1
    · set h : ℝ := Real.sqrt Δ
      have hh_pos : 0 < h := Real.sqrt_pos.mpr hΔ_pos
      have hh_le1 : h ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hΔ_le1
      have hΔ_le_h : Δ ≤ h := by have := Real.mul_self_sqrt hΔ_pos.le; nlinarith
      have hst := hsteklov hh_pos hh_le1; rw [Real.div_sqrt] at hst
      calc |v θ₀ τ₂ - v θ₀ τ₁| ≤ 2 * M_0 * h + M_F * h + M_G * Δ := hst
        _ ≤ 2 * M_0 * h + M_F * h + M_G * h := by nlinarith
        _ = C_R * Δ ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow Δ]; dsimp [C_R]; ring
    · have hv2 := (hJ₀ j hj₀ θ₀ τ₂ hτ₂).1; have hv1 := (hJ₀ j hj₀ θ₀ τ₁ hτ₁).1
      have hv2_pos := rescaledSpeed_pos flow seq θ₀ (ht_ico τ₂ hτ₂)
      have hv1_pos := rescaledSpeed_pos flow seq θ₀ (ht_ico τ₁ hτ₁)
      have h1_le : (1 : ℝ) ≤ Δ ^ (1 / 2 : ℝ) := by
        conv_lhs => rw [← Real.one_rpow (1 / 2 : ℝ)]
        exact Real.rpow_le_rpow zero_le_one hΔ_gt1.le (by norm_num)
      have habs_le : |v θ₀ τ₂ - v θ₀ τ₁| ≤ 2 * M_0 := by rw [abs_le]; constructor <;> linarith
      have hCR_ge : 2 * M_0 ≤ C_R := by dsimp [C_R]; linarith
      calc |v θ₀ τ₂ - v θ₀ τ₁| ≤ 2 * M_0 := habs_le
        _ ≤ C_R * 1 := by linarith
        _ ≤ C_R * Δ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left h1_le hCR_pos.le

end Papers.arxiv_2610_35064

end
