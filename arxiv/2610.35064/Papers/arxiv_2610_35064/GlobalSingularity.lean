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

public import Papers.arxiv_2610_35064.GlobalConvergence
public import Papers.arxiv_2610_35064.WulffExamples

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Finite-Time Singularity Criteria and Type-II Blow-Up Corollaries

Sufficient initial-data criteria forcing finite-time singularity formation (`Theorem 1.3`,
`\label{thm:finite}`) and Type-II blow-up (`Corollary 1.5`, `\label{cor:finite-typeII}`), together
with their application to the near-Wulff and non-symmetric initial curves of `Subsection 5.2` and
`Remark 1.4` (`\label{subsec:wulff-examples}`, `\label{rem:wulff-perturbation}` of Ye–Wang,
`arXiv:2610.35064`).

## Main declarations

* `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.anisotropicLengthLimit_pos_of_area_ne_zero`:
  uniform positive lower bound on `L_σ(∞)` whenever `A(0) ≠ 0`, via the generalized isoperimetric
  inequality `L^2 ≥ 4π |A|`.
* `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.false_of_area_neg`,
  `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.false_of_anisoperimetric_lt`,
  `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.false_of_finite_singularity_cond`:
  **Theorem 1.3** (`\label{thm:finite}`): no global smooth locally convex solution can exist when
  `A(0) < 0` or `0 < L_σ(0)^2 < 4 |W_σ| A(0)` (`\eqref{eq:finite-cond}`).
* `Papers.«arxiv-2610.35064».AnisotropicGageFlow.typeII_of_finite_singularity_cond`:
  **Corollary 1.5** (`\label{cor:finite-typeII}`): any finite-time maximal solution satisfying
  `\eqref{eq:finite-cond}` develops a Type-II singularity.
* `Papers.«arxiv-2610.35064».wulffPerturb_no_global_and_typeII`,
  `Papers.«arxiv-2610.35064».nonsymmetric_wulffPerturb_no_global_and_typeII`: end-to-end
  realization of `Remark 1.4` and `Subsection 5.2`, combining `WulffExamples` with `Theorem 1.3`
  and `Corollary 1.5`.

## Source correspondence

* Source: `Type-II_Singularitiy_under_Anisotropic_Gage_flow.tex`
  (`arXiv:2610.35064`), Section 1.2 (`Theorem 1.3`, `Remark 1.4`, `Corollary 1.5`, lines 326–346)
  and Section 5 (lines 1056–1131).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_35064

open Filter Function MeasureTheory Set Topology
open scoped ContDiff

namespace GlobalAnisotropicGageFlow

variable {m : ℕ} {a : Anisotropy m} {α : ℝ} (gflow : GlobalAnisotropicGageFlow m a α)

/-- Generalized isoperimetric lower bound on `L_σ(∞)` whenever `A(0) ≠ 0`. -/
lemma anisotropicLengthLimit_pos_of_area_ne_zero (hA0 : gflow.A 0 ≠ 0) :
    0 < gflow.anisotropicLengthLimit := by
  obtain ⟨σ_min, _, hσ_min_pos, hσ_bounds⟩ := a.exists_σ_bounds gflow.hm
  have hP_pos : 0 < period m := period_pos gflow.hm
  set c_L : ℝ := 2 * σ_min * Real.sqrt (Real.pi * |gflow.A 0|)
  have hcL_pos : 0 < c_L := by
    have hA_abs : 0 < |gflow.A 0| := abs_pos.mpr hA0
    exact mul_pos (mul_pos two_pos hσ_min_pos) (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hA_abs))
  have hLs_ge : ∀ t ∈ Ici 0, c_L ≤ gflow.Ls t := fun t ht ↦ by
    have hL_ge : 2 * Real.sqrt (Real.pi * |gflow.A t|) ≤ gflow.L t := by
      rw [gflow.L_eq_curveLength ht, gflow.A_def]
      exact (curveLength_ge_two_sqrt_pi_abs_area gflow.hm
        ((gflow.X_slice_smooth ht).of_le (by simp)) (gflow.X_periodic t ht)
        (fun θ ↦ div_nonneg (a.φ_pos θ).le (Real.rpow_nonneg (gflow.v_pos θ t ht).le _))
        (fun θ ↦ gflow.X_tangent θ t ht)).1
    rw [gflow.area_preserved ht] at hL_ge
    have hLs_lb : σ_min * gflow.L t ≤ gflow.Ls t := by
      rw [gflow.L_def, gflow.Ls_def, angleLength_def, angleAnisotropicLength_def,
        ← intervalIntegral.integral_const_mul]
      have hv_c := (gflow.v_slice_smooth ht).continuous
      have hden_c : Continuous (fun θ ↦ a.φ θ / (gflow.v θ t) ^ (1 / α)) :=
        a.φ_smooth.continuous.div
          (hv_c.rpow_const fun θ ↦ Or.inl (gflow.v_pos θ t ht).ne')
          fun θ ↦ (Real.rpow_pos_of_pos (gflow.v_pos θ t ht) _).ne'
      refine intervalIntegral.integral_mono_on hP_pos.le
        ((continuous_const.mul hden_c).intervalIntegrable _ _)
        (((a.smooth.continuous.mul a.φ_smooth.continuous).div
          (hv_c.rpow_const fun θ ↦ Or.inl (gflow.v_pos θ t ht).ne')
          fun θ ↦ (Real.rpow_pos_of_pos (gflow.v_pos θ t ht) _).ne').intervalIntegrable _ _)
        fun θ _ ↦ ?_
      have hden_nn : 0 ≤ a.φ θ / (gflow.v θ t) ^ (1 / α) :=
        div_nonneg (a.φ_pos θ).le (Real.rpow_nonneg (gflow.v_pos θ t ht).le _)
      calc σ_min * (a.φ θ / (gflow.v θ t) ^ (1 / α))
          ≤ a.σ θ * (a.φ θ / (gflow.v θ t) ^ (1 / α)) :=
            mul_le_mul_of_nonneg_right (hσ_bounds θ).1 hden_nn
        _ = a.σ θ * a.φ θ / (gflow.v θ t) ^ (1 / α) := by ring
    calc c_L = σ_min * (2 * Real.sqrt (Real.pi * |gflow.A 0|)) := by dsimp only [c_L]; ring
      _ ≤ σ_min * gflow.L t := mul_le_mul_of_nonneg_left hL_ge hσ_min_pos.le
      _ ≤ gflow.Ls t := hLs_lb
  have hle : c_L ≤ gflow.anisotropicLengthLimit :=
    le_csInf ⟨gflow.Ls 0, ⟨0, le_rfl, rfl⟩⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hLs_ge t ht)
  exact hcL_pos.trans_le hle

/-- Negative initial signed area criterion: no global smooth locally convex solution can have
negative initial signed area `A(0) < 0`. -/
theorem false_of_area_neg (hA0 : gflow.A 0 < 0) : False := by
  have hLs_lim : 0 < gflow.anisotropicLengthLimit :=
    gflow.anisotropicLengthLimit_pos_of_area_ne_zero hA0.ne
  have hA0_pos : 0 < gflow.A 0 := (gflow.area_eq_wulffArea_div_sq hLs_lim).2.1
  linarith

/-- Strict anisoperimetric inequality criterion: no global smooth locally convex solution can
satisfy `0 < L_σ(0)^2 < 4 |W_σ| A(0)`. -/
theorem false_of_anisoperimetric_lt
    (hLs0_sq_pos : 0 < (gflow.Ls 0) ^ 2)
    (hineq : (gflow.Ls 0) ^ 2 < 4 * a.wulffArea * gflow.A 0) : False := by
  have hW_pos : 0 < a.wulffArea := a.wulffArea_pos gflow.hm
  have hA0_pos : 0 < gflow.A 0 := by nlinarith
  have hLs_lim : 0 < gflow.anisotropicLengthLimit :=
    gflow.anisotropicLengthLimit_pos_of_area_ne_zero hA0_pos.ne'
  have hA_eq : gflow.A 0 = a.wulffArea / gflow.limitCurvature ^ 2 :=
    (gflow.area_eq_wulffArea_div_sq hLs_lim).1
  have hLs_inf_sq : (gflow.anisotropicLengthLimit) ^ 2 = 4 * a.wulffArea * gflow.A 0 := by
    rw [hA_eq, gflow.limitCurvature_def]
    field_simp [hLs_lim.ne', hW_pos.ne']
    ring
  have hmono : gflow.anisotropicLengthLimit ≤ gflow.Ls 0 :=
    gflow.anisotropicLengthLimit_le le_rfl
  have hsq_le : (gflow.anisotropicLengthLimit) ^ 2 ≤ (gflow.Ls 0) ^ 2 :=
    pow_le_pow_left₀ hLs_lim.le hmono 2
  linarith

/-- Sufficient initial-data criterion for finite-time singularity formation: no global smooth
solution on `ℝ × [0, ∞)` (`0 < m`, `0 < α ≤ 1`) can satisfy `A(0) < 0` or
`0 < L_σ(0)^2 < 4 |W_σ| A(0)`. -/
theorem false_of_finite_singularity_cond
    (hcond : gflow.A 0 < 0 ∨
      (0 < (gflow.Ls 0) ^ 2 ∧ (gflow.Ls 0) ^ 2 < 4 * a.wulffArea * gflow.A 0)) : False := by
  rcases hcond with hneg | ⟨hpos, hlt⟩
  · exact gflow.false_of_area_neg hneg
  · exact gflow.false_of_anisoperimetric_lt hpos hlt

end GlobalAnisotropicGageFlow

namespace AnisotropicGageFlow

variable {m : ℕ} {a : Anisotropy m} {α T : ℝ} (flow : AnisotropicGageFlow m a α T)

/-- Type-II blow-up under the initial signed-area and anisoperimetric criteria: if the initial curve
of a maximal finite-time solution satisfies either condition, then `A(0) ≠ 0` and the finite-time
singularity at `T` is of Type-II. -/
theorem typeII_of_finite_singularity_cond
    (hmax : flow.IsMaximalFlow)
    (hcond : flow.A 0 < 0 ∨
      (0 < (flow.Ls 0) ^ 2 ∧ (flow.Ls 0) ^ 2 < 4 * a.wulffArea * flow.A 0)) :
    flow.IsTypeIISingularity := by
  have hA0_ne : flow.A 0 ≠ 0 := by
    rcases hcond with hneg | ⟨hpos, hlt⟩
    · exact hneg.ne
    · have hW_pos : 0 < a.wulffArea := a.wulffArea_pos flow.hm
      have hA0_pos : 0 < flow.A 0 := by nlinarith
      exact hA0_pos.ne'
  exact flow.typeII_blowup_of_area_ne_zero hmax hA0_ne

end AnisotropicGageFlow

/-- For every `m ≥ 2`, anisotropy `a : Anisotropy m`, and exponent `α : ℝ`, the explicit near-Wulff
curves `wulffPerturbCurve a ε` (`0 < |ε| < ε₀`) admit no global smooth solution (`0 < α ≤ 1`), and
every maximal finite-time solution starting from them develops a Type-II singularity. -/
theorem wulffPerturb_no_global_and_typeII {m : ℕ} (hm : 2 ≤ m) (a : Anisotropy m) (α : ℝ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ → ε ≠ 0 →
      (∀ θ, 0 < wulffPerturbSupport a ε θ + deriv (deriv (wulffPerturbSupport a ε)) θ) ∧
      (∀ gflow : GlobalAnisotropicGageFlow m a α,
        (∀ θ, gflow.X θ 0 = wulffPerturbCurve a ε θ) → False) ∧
      (∀ {T : ℝ} (flow : AnisotropicGageFlow m a α T),
        flow.IsMaximalFlow →
        (∀ θ, flow.X θ 0 = wulffPerturbCurve a ε θ) →
        flow.IsTypeIISingularity) := by
  obtain ⟨ε₀, hε₀, hprop⟩ := exists_wulffPerturbCurve_blowup hm a
  refine ⟨ε₀, hε₀, fun ε hε hnz ↦ ?_⟩
  obtain ⟨hconv, hL_pos, hL_lt⟩ := hprop ε hε hnz
  refine ⟨hconv, fun gflow hX0 ↦ ?_, fun flow hmax hX0 ↦ ?_⟩
  · have hEq : (fun θ ↦ gflow.X θ 0) = wulffPerturbCurve a ε := funext hX0
    have hLs : gflow.Ls 0 = anisotropicLength m a (wulffPerturbCurve a ε) := by
      rw [gflow.Ls_eq_anisotropicLength le_rfl, hEq]
    have hA : gflow.A 0 = signedArea m (wulffPerturbCurve a ε) := by
      rw [gflow.A_def, hEq]
    exact gflow.false_of_anisoperimetric_lt (hLs ▸ hL_pos) (hLs ▸ hA ▸ hL_lt)
  · have hEq : (fun θ ↦ flow.X θ 0) = wulffPerturbCurve a ε := funext hX0
    have hLs : flow.Ls 0 = anisotropicLength m a (wulffPerturbCurve a ε) := by
      rw [flow.Ls_eq_anisotropicLength ⟨le_rfl, flow.hT_pos⟩, hEq]
    have hA : flow.A 0 = signedArea m (wulffPerturbCurve a ε) := by
      rw [flow.A_def, hEq]
    exact flow.typeII_of_finite_singularity_cond hmax
      (Or.inr ⟨hLs ▸ hL_pos, hLs ▸ hA ▸ hL_lt⟩)

/-- For every `m ≥ 2`, anisotropy `a : Anisotropy m`, exponent `α : ℝ`, derivative order `k : ℕ`,
and tolerance `δ > 0`, there exists a smooth `2mπ`-periodic locally convex curve `supportCurve h`
lacking both `2π`-periodicity and reflection symmetry, `C^k`-within `δ` of `∂W_σ`, which admits no
global solution (`0 < α ≤ 1`) and whose maximal finite-time solution develops a Type-II singularity.
-/
theorem nonsymmetric_wulffPerturb_no_global_and_typeII {m : ℕ} (hm : 2 ≤ m) (a : Anisotropy m)
    (α : ℝ) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ Periodic h (period m) ∧
      (¬ Periodic h (2 * Real.pi)) ∧ (¬ ∀ θ, h (-θ) = h θ) ∧
      (∀ θ, 0 < h θ + deriv (deriv h) θ) ∧
      (∀ j ≤ k, ∀ θ,
        ‖iteratedDeriv j (fun θ' ↦ supportCurve h θ' - a.wulffCurve θ') θ‖ < δ) ∧
      (∀ gflow : GlobalAnisotropicGageFlow m a α,
        (∀ θ, gflow.X θ 0 = supportCurve h θ) → False) ∧
      (∀ {T : ℝ} (flow : AnisotropicGageFlow m a α T),
        flow.IsMaximalFlow →
        (∀ θ, flow.X θ 0 = supportCurve h θ) →
        flow.IsTypeIISingularity) := by
  obtain ⟨h, hh_sm, hh_per, hnot2pi, hnoteven, hconv, hclose, hL_pos, hL_lt⟩ :=
    exists_nonsymmetric_wulffPerturb_blowup hm a k hδ
  refine ⟨h, hh_sm, hh_per, hnot2pi, hnoteven, hconv, hclose, fun gflow hX0 ↦ ?_,
    fun flow hmax hX0 ↦ ?_⟩
  · have hEq : (fun θ ↦ gflow.X θ 0) = supportCurve h := funext hX0
    have hLs : gflow.Ls 0 = anisotropicLength m a (supportCurve h) := by
      rw [gflow.Ls_eq_anisotropicLength le_rfl, hEq]
    have hA : gflow.A 0 = signedArea m (supportCurve h) := by
      rw [gflow.A_def, hEq]
    exact gflow.false_of_anisoperimetric_lt (hLs ▸ hL_pos) (hLs ▸ hA ▸ hL_lt)
  · have hEq : (fun θ ↦ flow.X θ 0) = supportCurve h := funext hX0
    have hLs : flow.Ls 0 = anisotropicLength m a (supportCurve h) := by
      rw [flow.Ls_eq_anisotropicLength ⟨le_rfl, flow.hT_pos⟩, hEq]
    have hA : flow.A 0 = signedArea m (supportCurve h) := by
      rw [flow.A_def, hEq]
    exact flow.typeII_of_finite_singularity_cond hmax
      (Or.inr ⟨hLs ▸ hL_pos, hLs ▸ hA ▸ hL_lt⟩)

end Papers.arxiv_2610_35064

end
