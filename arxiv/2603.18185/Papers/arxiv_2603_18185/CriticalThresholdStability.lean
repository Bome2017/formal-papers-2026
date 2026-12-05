/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedetta Bertoli, Benjamin D. Goddard,
   Grigorios A. Pavliotis, "Critical coupling thresholds for tilted Kuramoto-Vicsek models with
   a confining potential", arXiv:2603.18185 (v1), https://arxiv.org/abs/2603.18185. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2603_18185.CriticalThreshold
public import Papers.arxiv_2603_18185.EigenvalueBranch
public import Papers.arxiv_2603_18185.LinearisedPerturbation
public import Papers.arxiv_2603_18185.StationaryExpansion
public import TauCeti.Analysis.Sobolev.Circle.Basic

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.ContinuousMap.Compact
import Papers.arxiv_2603_18185.HomogeneousBessel

/-!
# Spectral Stability and Uniform Stationary Expansion Across `γ_c(h)`

Uniform-in-`γ` `O(h²)` stationary density remainder and stability/instability equivalence across
the critical alignment threshold `γ_c(h)` for Bertoli, Goddard, and Pavliotis
(`arXiv:2603.18185v1`, Section 4.3 `subsec:gamma-c`, lines 726–763, Proposition `thm:gamma-c`, and
Remark `rem:general-kappa`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.18185».branchDensity_sub_linear_uniform_bound`,
  `branchDensity_sub_linear_uniform_isBigO`: uniform-in-`γ` `O(h²)` remainder for the stationary
  density expansion `ρ_{h, γ} = (2π)⁻¹ + h ρ₁(·; γ) + O(h²)` (`eq:rho-h-expansion`).
* `Papers.«arxiv-2603.18185».eigenvalueBranchRe_lt_zero_iff_lt_criticalCoupling`,
  `eigenvalueBranchRe_pos_iff_criticalCoupling_lt`: stability sign-flip equivalence across
  `γ_c(h)` (`thm:gamma-c`).
* `Papers.«arxiv-2603.18185».exists_unstable_eigenpair_above_critical`,
  `nonvacuity_unstable_eigenpair_above_critical`: supercritical unstable eigenpair existence for
  `γ > γ_c(h)`.
* `Papers.«arxiv-2603.18185».subcritical_eigenpair_re_neg`,
  `nonvacuity_subcritical_eigenpair_re_neg`: subcritical spectral stability (`Re μ < 0` for all
  nonzero mean-zero eigenpairs of `homogLinearisedOp` when `γ < γ_c(h)`).

## Source correspondence

* `main_draft.tex` (lines 627–629, 726–763), `arXiv:2603.18185v1`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter TauCeti
open scoped Topology ContDiff

namespace Papers.arxiv_2603_18185

local instance instFactTwoPiPosCritStab : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Part 1: Uniform-in-`γ` `O(h²)` stationary density expansion -/

/-- Uniform-in-`(h, γ)` `O(h²)` remainder bound for the stationary branch
`ρ_{h, γ} = (2π)⁻¹ + h ρ₁(·; γ) + O(h²)` in `C(AddCircle (2 * π), ℝ)` on a neighborhood of
`(0, γ₀)` (`eq:rho-h-expansion`). -/
theorem branchDensity_sub_linear_uniform_bound {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    ∃ C > 0, ∃ δ > 0, ∀ {h γ : ℝ}, |h| < δ → |γ - γ₀| < δ →
      ‖branchDensity F hF hΓ κ γ₀ h γ -
          (ContinuousMap.const (AddCircle (2 * π)) uniformDensity +
            h • branchRho1 F Γ κ γ)‖ ≤ C * h ^ 2 := by
  let E := C(AddCircle (2 * π), ℂ)
  let emb : ℝ × ℝ →L[ℝ] ℂ × ℂ :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hpt : emb (0, γ₀) = (0, (γ₀ : ℂ)) := by ext <;> simp [emb]
  let G : ℝ × ℝ → E := fun p ↦ branchDensityCℂ F hF hΓ κ γ₀ (emb p)
  have hG_cd : ContDiffAt ℝ ∞ G (0, γ₀) :=
    (((hpt ▸ analyticAt_branchDensityCℂ hF hΓ κ γ₀).restrictScalars).comp
      (emb.analyticAt (0, γ₀))).contDiffAt
  let G₁ : ℝ × ℝ → E := fun p ↦ fderiv ℝ G p (1, 0)
  let G₂ : ℝ × ℝ → E := fun p ↦ fderiv ℝ G₁ p (1, 0)
  have hG₁_cd : ContDiffAt ℝ 2 G₁ (0, γ₀) :=
    (hG_cd.fderiv_right (by simp : (2 : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffAt_const
  have hG₂_cont : ContinuousAt G₂ (0, γ₀) :=
    (hG₁_cd.fderiv_right (by simp : (0 : ℕ∞ω) + 1 ≤ 2)).continuousAt.clm_apply
      continuousAt_const
  let C : ℝ := ‖G₂ (0, γ₀)‖ + 1
  have hC_pos : 0 < C := by positivity
  have hG₂_bdd : ∀ᶠ p in 𝓝 (0, γ₀), ‖G₂ p‖ ≤ C :=
    hG₂_cont.norm.eventually (eventually_le_nhds (by dsimp only [C]; linarith))
  have hG₁_diff_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, γ₀), DifferentiableAt ℝ G₁ p := by
    obtain ⟨u, huo, hxu, hfu⟩ :=
      (hG₁_cd.of_le (by simp : (1 : ℕ∞ω) ≤ 2)).contDiffOn' le_rfl (by simp)
    simp only [Set.mem_univ, Set.insert_eq_of_mem, Set.univ_inter] at hfu
    filter_upwards [huo.mem_nhds hxu] with y hy
    exact (hfu.contDiffAt (huo.mem_nhds hy)).differentiableAt (by simp)
  have hmap_c : Tendsto (fun γ : ℝ ↦ (γ : ℂ)) (𝓝 γ₀) (𝓝 (γ₀ : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    ((hG₂_bdd.and ((contDiffAt_eventually_differentiableAt hG_cd).and hG₁_diff_ev)).and
      (branchDensityCℂ_ofReal hF hΓ κ γ₀))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp
    ((hmap_c.eventually (branchDensityCℂ_zero_h hF hΓ κ γ₀)).and
      (branchDensityCℂ_deriv_h_zero hF hΓ κ γ₀))
  refine ⟨C, hC_pos, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {h γ} hh hγ ↦ ?_⟩
  obtain ⟨hG0, hder0⟩ := hball₂ (by simpa [Real.dist_eq] using hγ.trans_le (min_le_right _ _))
  have hslice : ∀ s : ℝ, |s| < δ₁ → dist (s, γ) (0, γ₀) < δ₁ := fun s hs ↦ by
    rw [Prod.dist_eq, Real.dist_eq, sub_zero, Real.dist_eq]
    exact max_lt hs (hγ.trans_le (min_le_left _ _))
  have hprod : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ (u, γ)) (1, 0) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).hasFDerivAt.prodMk (hasDerivAt_const t γ).hasFDerivAt).hasDerivAt
  have hG₁0 : G₁ (0, γ) = branchRho1C F Γ κ γ := by
    have hd_a : HasDerivAt (fun s : ℝ ↦ G (s, γ)) (G₁ (0, γ)) 0 := by
      simpa only [Function.comp_def, G₁] using
        (hball₁ (hslice 0 (by simpa using hδ₁))).1.2.1.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (hprod 0)
    have hd_b : HasDerivAt (fun s : ℝ ↦ G (s, γ)) (branchRho1C F Γ κ γ) 0 := by
      have hder0' : HasDerivAt (fun h : ℂ ↦ branchDensityCℂ F hF hΓ κ γ₀ (h, (γ : ℂ)))
          (branchRho1C F Γ κ γ) ((0 : ℝ) : ℂ) := by
        simpa using hder0
      have hcomp_f := (hder0'.hasFDerivAt.restrictScalars ℝ).comp (0 : ℝ)
        (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ)))
      have hcomp : HasDerivAt (fun s : ℝ ↦ branchDensityCℂ F hF hΓ κ γ₀ ((s : ℂ), (γ : ℂ)))
          (branchRho1C F Γ κ γ) 0 := by
        simpa [Function.comp_def, Complex.ofRealCLM_apply] using hcomp_f.hasDerivAt
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      simp [G, emb, Complex.ofRealCLM_apply]
    exact hd_a.unique hd_b
  let ψ₁ : ℝ → E := fun s ↦ G₁ (s, γ) - branchRho1C F Γ κ γ
  have hψ₁_le : ∀ s : ℝ, |s| ≤ |h| → ‖ψ₁ s‖ ≤ C * |h| := fun s hs ↦ by
    have hmvt : ‖ψ₁ s - ψ₁ 0‖ ≤ C * ‖s - 0‖ := by
      refine Convex.norm_image_sub_le_of_norm_deriv_le (f := ψ₁)
        (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        (convex_ball (0 : ℝ) δ₁) (Metric.mem_ball_self hδ₁)
        (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]
            exact hs.trans_lt (hh.trans_le (min_le_left _ _)))
      · have hdiff := (hball₁ (hslice t (by simpa [Real.dist_eq] using ht))).1.2.2.comp t
          (hprod t).differentiableAt
        simpa only [Function.comp_def] using hdiff.sub_const (branchRho1C F Γ κ γ)
      · have ht' : |t| < δ₁ := by simpa [Real.dist_eq] using ht
        have hda : HasDerivAt ψ₁ (G₂ (t, γ)) t := by
          simpa only [Function.comp_def, G₂] using
            ((hball₁ (hslice t ht')).1.2.2.hasFDerivAt.comp_hasDerivAt t (hprod t)).sub_const _
        rw [hda.deriv]
        exact (hball₁ (hslice t ht')).1.1
    rw [show ψ₁ 0 = 0 from sub_eq_zero.mpr hG₁0, sub_zero, Real.norm_eq_abs, sub_zero] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left hs hC_pos.le)
  let ψ₀ : ℝ → E := fun s ↦
    G (s, γ) - (ContinuousMap.const (AddCircle (2 * π)) ((2 * π : ℂ)⁻¹) + s • branchRho1C F Γ κ γ)
  have hseg_sub : segment ℝ (0 : ℝ) h ⊆ Metric.ball (0 : ℝ) δ₁ :=
    (convex_ball (0 : ℝ) δ₁).segment_subset (Metric.mem_ball_self hδ₁)
      (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hh.trans_le (min_le_left _ _))
  have hdψ₀ : ∀ s ∈ segment ℝ (0 : ℝ) h,
      HasDerivAt ψ₀ (G₁ (s, γ) - branchRho1C F Γ κ γ) s := fun s hs ↦ by
    have hs' : |s| < δ₁ := by simpa [Real.dist_eq] using hseg_sub hs
    have hd1 : HasDerivAt (fun t : ℝ ↦ G (t, γ)) (G₁ (s, γ)) s := by
      simpa only [Function.comp_def, G₁] using
        (hball₁ (hslice s hs')).1.2.1.hasFDerivAt.comp_hasDerivAt s (hprod s)
    have hd2 : HasDerivAt
        (fun t : ℝ ↦ ContinuousMap.const (AddCircle (2 * π)) ((2 * π : ℂ)⁻¹) +
          t • branchRho1C F Γ κ γ) (branchRho1C F Γ κ γ) s := by
      simpa using ((hasDerivAt_id s).smul_const (branchRho1C F Γ κ γ)).const_add
        (ContinuousMap.const (AddCircle (2 * π)) ((2 * π : ℂ)⁻¹))
    exact hd1.sub hd2
  have hmvt₀ : ‖ψ₀ h - ψ₀ 0‖ ≤ (C * |h|) * ‖h - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le (f := ψ₀)
      (fun s hs ↦ (hdψ₀ s hs).differentiableAt) (fun s hs ↦ ?_)
      (convex_segment (0 : ℝ) h) (left_mem_segment ℝ 0 h) (right_mem_segment ℝ 0 h)
    rw [(hdψ₀ s hs).deriv]
    refine hψ₁_le s ?_
    rw [segment_eq_uIcc] at hs
    rcases le_total 0 h with h0h | hh0
    · rw [uIcc_of_le h0h, Set.mem_Icc] at hs
      rw [abs_of_nonneg hs.1, abs_of_nonneg h0h]; exact hs.2
    · rw [uIcc_of_ge hh0, Set.mem_Icc] at hs
      rw [abs_of_nonpos hs.2, abs_of_nonpos hh0]; linarith [hs.1]
  have hψ₀_0 : ψ₀ 0 = 0 := by
    have hG0' : G (0, γ) = ContinuousMap.const (AddCircle (2 * π)) ((2 * π : ℂ)⁻¹) := by
      simpa [G, emb] using hG0
    simp [ψ₀, hG0']
  rw [hψ₀_0, sub_zero, Real.norm_eq_abs, sub_zero,
    show C * |h| * |h| = C * h ^ 2 by rw [mul_assoc, ← sq_abs, sq]] at hmvt₀
  have hofReal := (hball₁ (hslice h (hh.trans_le (min_le_left _ _)))).2
  refine ((ContinuousMap.norm_le _ (by positivity)).mpr fun θ ↦ ?_).trans hmvt₀
  have hre : (branchDensity F hF hΓ κ γ₀ h γ -
      (ContinuousMap.const (AddCircle (2 * π)) uniformDensity +
        h • branchRho1 F Γ κ γ)) θ = (ψ₀ h θ).re := by
    change branchDensity F hF hΓ κ γ₀ h γ θ - (uniformDensity + h * branchRho1 F Γ κ γ θ) =
      (branchDensityCℂ F hF hΓ κ γ₀ ((h : ℂ), (γ : ℂ)) θ -
        ((2 * π : ℂ)⁻¹ + (h : ℂ) * branchRho1C F Γ κ γ θ)).re
    rw [hofReal θ, branchRho1C_apply]; simp [uniformDensity_def]
  rw [Real.norm_eq_abs, hre]
  exact (Complex.abs_re_le_norm _).trans (ContinuousMap.norm_coe_le_norm _ θ)

/-- Joint `O(h²)` asymptotic remainder `ρ_{h, γ} - ((2π)⁻¹ + h ρ₁(·; γ)) = O(h²)` as
`(h, γ) → (0, γ₀)` in `C(AddCircle (2 * π), ℝ)` (`eq:rho-h-expansion`). -/
theorem branchDensity_sub_linear_uniform_isBigO {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    (fun p : ℝ × ℝ ↦
      branchDensity F hF hΓ κ γ₀ p.1 p.2 -
        (ContinuousMap.const (AddCircle (2 * π)) uniformDensity +
          p.1 • branchRho1 F Γ κ p.2))
      =O[𝓝 (0, γ₀)] fun p : ℝ × ℝ ↦ p.1 ^ 2 := by
  obtain ⟨C, _, δ, hδ, hb⟩ := branchDensity_sub_linear_uniform_bound hF hΓ κ γ₀
  refine Asymptotics.IsBigO.of_bound C ?_
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun {p} hp ↦ ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, sub_zero, Real.dist_eq, max_lt_iff] at hp
  simpa [Real.norm_eq_abs, abs_sq] using hb hp.1 hp.2

/-! ### Part 2: Stability sign-flip across `γ_c(h)` and supercritical unstable eigenpairs -/

private theorem eigenvalueBranchRe_strictMono_nhds {F : ℝ} (hF : F ≠ 0)
    {Γ : ℝ} (hΓ : 0 < Γ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ s : Set ℝ,
      (∀ᶠ p : ℝ × ℝ in 𝓝 (0, 2 * Γ / κ),
        StrictMonoOn (fun γ : ℝ ↦ eigenvalueBranchRe hF hΓ.ne' κ (2 * Γ / κ) p.1 γ) s ∧
          p.2 ∈ s ∧ criticalCouplingBranchGen hF hΓ.ne' hκ.ne' p.1 ∈ s ∧
          eigenvalueBranchRe hF hΓ.ne' κ (2 * Γ / κ) p.1
            (criticalCouplingBranchGen hF hΓ.ne' hκ.ne' p.1) = 0) := by
  let γ₀ : ℝ := 2 * Γ / κ
  let f : ℝ × ℝ → ℝ := fun p ↦ eigenvalueBranchRe hF hΓ.ne' κ γ₀ p.1 p.2
  have hf_cd : ContDiffAt ℝ ∞ f (0, γ₀) := eigenvalueBranchRe_contDiffAt hF hΓ.ne' κ γ₀
  let g₂ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ f p (0, 1)
  have hg₂_cont : ContinuousAt g₂ (0, γ₀) :=
    (hf_cd.fderiv_right (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)).continuousAt.clm_apply
      continuousAt_const
  have hg₂_val : g₂ (0, γ₀) = κ / 2 := by
    simpa [g₂, f, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, smul_eq_mul] using
      congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) (fderiv_eigenvalueBranchRe_inr hF hΓ.ne' κ γ₀)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    ((contDiffAt_eventually_differentiableAt hf_cd).and
      (hg₂_cont.eventually (eventually_gt_nhds (hg₂_val ▸ half_pos hκ))))
  refine ⟨Metric.ball γ₀ r, ?_⟩
  let γc : ℝ → ℝ := criticalCouplingBranchGen hF hΓ.ne' hκ.ne'
  have hγc_cont : ContinuousAt γc 0 :=
    (criticalCouplingBranchGen_contDiffAt hF hΓ.ne' hκ.ne').continuousAt
  have hr_ev : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), |h| < r := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with h hh
    simpa [Real.dist_eq] using hh
  have hγc_tend : Tendsto γc (𝓝 (0 : ℝ)) (𝓝 γ₀) := by
    simpa [γc, γ₀, criticalCouplingBranchGen_zero hF hΓ.ne' hκ.ne'] using hγc_cont.tendsto
  have hp1_ev_base : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ),
      |h| < r ∧ γc h ∈ Metric.ball γ₀ r ∧ f (h, γc h) = 0 :=
    hr_ev.and ((hγc_tend.eventually (Metric.ball_mem_nhds γ₀ hr)).and
      (by simpa [f, γc, γ₀] using criticalCouplingBranchGen_eq_zero hF hΓ.ne' hκ.ne'))
  have hp1_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, γ₀),
      |p.1| < r ∧ γc p.1 ∈ Metric.ball γ₀ r ∧ f (p.1, γc p.1) = 0 :=
    (continuousAt_fst : ContinuousAt (Prod.fst : ℝ × ℝ → ℝ) (0, γ₀)).tendsto.eventually
      hp1_ev_base
  filter_upwards [hp1_ev, continuousAt_snd.tendsto.eventually (Metric.ball_mem_nhds γ₀ hr)]
    with p ⟨hp1, hγc_mem, hzero⟩ hp2_mem
  have hmem : ∀ γ ∈ Metric.ball γ₀ r, dist (p.1, γ) (0, γ₀) < r := fun γ hγ ↦ by
    rw [Prod.dist_eq, Real.dist_eq, sub_zero]; exact max_lt hp1 hγ
  have hprod_t : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ (p.1, u)) (0, 1) t := fun t ↦ by
    simpa using
      ((hasDerivAt_const t p.1).hasFDerivAt.prodMk (hasDerivAt_id t).hasFDerivAt).hasDerivAt
  refine ⟨strictMonoOn_of_deriv_pos (convex_ball γ₀ r)
    (fun γ hγ ↦ by
      have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ f (p.1, t)) γ := by
        simpa only [Function.comp_def] using
          (hball (hmem γ hγ)).1.comp γ (hprod_t γ).differentiableAt
      exact hdiff.continuousAt.continuousWithinAt)
    (fun γ hγ ↦ ?_), hp2_mem, hγc_mem, hzero⟩
  have hγ' : γ ∈ Metric.ball γ₀ r := interior_subset hγ
  have hd : HasDerivAt (fun t : ℝ ↦ f (p.1, t)) (g₂ (p.1, γ)) γ := by
    simpa only [Function.comp_def, g₂] using
      (hball (hmem γ hγ')).1.hasFDerivAt.comp_hasDerivAt γ (hprod_t γ)
  rw [hd.deriv]
  exact (hball (hmem γ hγ')).2

/-- Stability sign-flip below threshold: for `(h, γ)` near `(0, 2 Γ / κ)` with `F ≠ 0`, `0 < Γ`,
`0 < κ`, `Re λ(h, γ) < 0 ↔ γ < γ_c(h)` (`thm:gamma-c`). -/
theorem eigenvalueBranchRe_lt_zero_iff_lt_criticalCoupling {F : ℝ} (hF : F ≠ 0)
    {Γ : ℝ} (hΓ : 0 < Γ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 2 * Γ / κ),
      eigenvalueBranchRe hF hΓ.ne' κ (2 * Γ / κ) p.1 p.2 < 0 ↔
        p.2 < criticalCouplingBranchGen hF hΓ.ne' hκ.ne' p.1 := by
  obtain ⟨s, hs⟩ := eigenvalueBranchRe_strictMono_nhds hF hΓ hκ
  filter_upwards [hs] with p ⟨hm, hp2, hγc, hzero⟩
  exact ⟨fun hlt ↦ by by_contra! hle; linarith [hm.monotoneOn hγc hp2 hle],
    fun hlt ↦ by linarith [hm hp2 hγc hlt]⟩

/-- Instability sign-flip above threshold: for `(h, γ)` near `(0, 2 Γ / κ)` with `F ≠ 0`, `0 < Γ`,
`0 < κ`, `0 < Re λ(h, γ) ↔ γ_c(h) < γ` (`thm:gamma-c`). -/
theorem eigenvalueBranchRe_pos_iff_criticalCoupling_lt {F : ℝ} (hF : F ≠ 0)
    {Γ : ℝ} (hΓ : 0 < Γ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 2 * Γ / κ),
      0 < eigenvalueBranchRe hF hΓ.ne' κ (2 * Γ / κ) p.1 p.2 ↔
        criticalCouplingBranchGen hF hΓ.ne' hκ.ne' p.1 < p.2 := by
  obtain ⟨s, hs⟩ := eigenvalueBranchRe_strictMono_nhds hF hΓ hκ
  filter_upwards [hs] with p ⟨hm, hp2, hγc, hzero⟩
  exact ⟨fun hgt ↦ by by_contra! hle; linarith [hm.monotoneOn hp2 hγc hle],
    fun hlt ↦ by linarith [hm hγc hp2 hlt]⟩

/-- Supercritical instability (`γ > γ_c(h)`): near `(0, 2 Γ / κ)`, whenever `γ_c(h) < γ`,
`eigenvecBranchℂ` provides a nonzero mean-zero eigenfunction `φ ∈ CircleSobolev 2 ℂ` of
`homogLinearisedOp` with eigenvalue `μ = λ(h, γ)` satisfying `0 < μ.re` (`thm:gamma-c`). -/
theorem exists_unstable_eigenpair_above_critical {F : ℝ} (hF : F ≠ 0)
    {Γ : ℝ} (hΓ : 0 < Γ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 2 * Γ / κ),
      criticalCouplingBranchGen hF hΓ.ne' hκ.ne' p.1 < p.2 →
      ∃ (μ : ℂ) (φ : CircleSobolev 2 ℂ),
        φ ≠ 0 ∧ φ.coeff 0 = 0 ∧ 0 < μ.re ∧
          homogLinearisedOp F hF hΓ.ne' κ (2 * Γ / κ) ((p.1 : ℂ), (p.2 : ℂ)) φ =
            μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ := by
  let γ₀ : ℝ := 2 * Γ / κ
  have hc : ContinuousAt (fun p : ℝ × ℝ ↦ ((p.1 : ℂ), (p.2 : ℂ))) (0, γ₀) :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousAt.prodMk
      (Complex.continuous_ofReal.comp continuous_snd).continuousAt
  have hmap : Tendsto (fun p : ℝ × ℝ ↦ ((p.1 : ℂ), (p.2 : ℂ)))
      (𝓝 (0, γ₀)) (𝓝 (0, (γ₀ : ℂ))) := by simpa using hc.tendsto
  filter_upwards [hmap.eventually (homogLinearisedOp_eigenpair hF hΓ.ne' κ γ₀),
    eigenvalueBranchRe_pos_iff_criticalCoupling_lt hF hΓ hκ] with p heig hpos hcrit
  let μ : ℂ := eigenvalueBranchℂ hF hΓ.ne' κ γ₀ ((p.1 : ℂ), (p.2 : ℂ))
  let φ : CircleSobolev 2 ℂ := eigenvecBranchℂ hF hΓ.ne' κ γ₀ ((p.1 : ℂ), (p.2 : ℂ))
  have hμ_pos : 0 < μ.re := by
    rw [← eigenvalueBranchRe_def hF hΓ.ne' κ γ₀ p.1 p.2]; exact hpos.mpr hcrit
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have hc1 := congrArg (fun u : CircleSobolev 2 ℂ ↦ u.coeff 1) h0
    simp only [φ, coeff_one_eigenvecBranchℂ, CircleSobolev.coeff_zero, Pi.zero_apply,
      one_ne_zero] at hc1
  have hφ_mean : φ.coeff 0 = 0 := by
    have hc0 := congrArg (fun u : CircleSobolev 0 ℂ ↦ u.coeff 0) heig
    rw [coeff_zero_homogLinearisedOp, CircleSobolev.coeff_smul, Pi.smul_apply,
      CircleSobolev.coeff_inclusion, smul_eq_mul] at hc0
    exact (mul_eq_zero.mp hc0.symm).resolve_left fun h0 ↦ by
      dsimp only [μ] at hμ_pos
      rw [h0, Complex.zero_re] at hμ_pos
      exact lt_irrefl 0 hμ_pos
  exact ⟨μ, φ, hφ_ne, hφ_mean, hμ_pos, heig⟩

/-- Concrete non-vacuity witness for `exists_unstable_eigenpair_above_critical` at
`(F, Γ, κ) = (1, 1, 1)` (`γ₀ = 2`), exhibiting an explicit supercritical point `(0, γ)` with
`criticalCouplingBranch 0 = 2 < γ` and a concrete unstable eigenpair `(μ, φ)` with `0 < μ.re`. -/
theorem nonvacuity_unstable_eigenpair_above_critical :
    ∃ r > 0,
      (∀ {h γ : ℝ}, dist (h, γ) (0, 2) < r →
        criticalCouplingBranch (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0) h < γ →
        ∃ (μ : ℂ) (φ : CircleSobolev 2 ℂ),
          φ ≠ 0 ∧ φ.coeff 0 = 0 ∧ 0 < μ.re ∧
            homogLinearisedOp 1 (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0) 1 2
              ((h : ℂ), (γ : ℂ)) φ =
              μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ) ∧
      ∃ γ : ℝ, dist ((0 : ℝ), γ) (0, 2) < r ∧
        criticalCouplingBranch (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0) 0 < γ ∧
        ∃ (μ : ℂ) (φ : CircleSobolev 2 ℂ),
          φ ≠ 0 ∧ φ.coeff 0 = 0 ∧ 0 < μ.re ∧
            homogLinearisedOp 1 (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0) 1 2
              (0, (γ : ℂ)) φ =
              μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ := by
  have hev := exists_unstable_eigenpair_above_critical (by norm_num : (1 : ℝ) ≠ 0)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
  rw [show (2 : ℝ) * 1 / 1 = 2 by norm_num] at hev
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let γ : ℝ := 2 + r / 2
  have hdist : dist ((0 : ℝ), γ) (0, 2) < r := by
    rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_zero, Real.dist_eq,
      show γ - 2 = r / 2 by dsimp only [γ]; ring, abs_of_pos (half_pos hr)]
    exact max_lt hr (half_lt_self hr)
  have hcrit : criticalCouplingBranch (by norm_num : (1 : ℝ) ≠ 0)
      (by norm_num : (1 : ℝ) ≠ 0) 0 < γ := by
    rw [criticalCouplingBranch_zero]; dsimp only [γ]; linarith [half_pos hr]
  have hunst := hball hdist (by simpa [criticalCouplingBranch_def] using hcrit)
  refine ⟨r, hr, fun {h γ'} hp hc ↦ hball hp (by simpa [criticalCouplingBranch_def] using hc),
    γ, hdist, hcrit, ?_⟩
  simpa using hunst

/-! ### Part 3: Subcritical spectral stability of `homogLinearisedOp` for `γ < γ_c(h)` -/

private theorem fourierCoeff_const_eq_ite (c : ℂ) (k : ℤ) :
    fourierCoeff (ContinuousMap.const (AddCircle (2 * π)) c) k = if k = 0 then c else 0 := by
  have h1 : ContinuousMap.const (AddCircle (2 * π)) c =
      CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
        (CircleSobolev.single 0 c) := by
    rw [CircleSobolev.toContinuousMap_single]; ext θ; simp
  rw [h1, CircleSobolev.fourierCoeff_toContinuousMap, CircleSobolev.coeff_single,
    Pi.single_apply, eq_comm]

private theorem fourierCoeff_fourier_two_pi_eq (m k : ℤ) :
    fourierCoeff (fourier (T := 2 * π) m) k = if k = m then 1 else 0 := by
  simpa [Pi.single_apply, eq_comm] using congrFun (fourierCoeff_fourier (T := 2 * π) m) k

private theorem fourierCoeff_branchDriftCℂ_eq (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) (p : ℂ × ℂ) (k : ℤ) :
    fourierCoeff (branchDriftCℂ F hF hΓ κ γ₀ p) k =
      if k = 0 then (F : ℂ)
      else if k = 1 then fourierCoeff (branchDriftCℂ F hF hΓ κ γ₀ p) 1
      else if k = -1 then fourierCoeff (branchDriftCℂ F hF hΓ κ γ₀ p) (-1)
      else 0 := by
  rcases eq_or_ne k 1 with rfl | hk1
  · simp
  · rcases eq_or_ne k (-1) with rfl | hkn1
    · simp
    · have hcos : circleCosℂ 1 =
          (2⁻¹ : ℂ) • fourier (T := 2 * π) 1 + (2⁻¹ : ℂ) • fourier (T := 2 * π) (-1) := by
        ext θ
        induction θ using QuotientAddGroup.induction_on with | H x =>
        simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
          fourier_two_pi_eq 1, fourier_two_pi_eq (-1), circleCosℂ_apply, circleCos_coe,
          circleSin_coe, Int.cast_one, Int.cast_neg, one_mul, neg_mul, Real.cos_neg,
          Real.sin_neg, Complex.ofReal_neg]
        ring
      have hsin : circleSinℂ 1 =
          ((2 * Complex.I)⁻¹ : ℂ) • fourier (T := 2 * π) 1 -
            ((2 * Complex.I)⁻¹ : ℂ) • fourier (T := 2 * π) (-1) := by
        ext θ
        rw [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
          circleSinℂ_apply, circleSin_one_eq_fourier]
        simp only [smul_eq_mul]; ring
      let fc : C(AddCircle (2 * π), ℂ) →L[ℂ] ℂ :=
        (CircleSobolev.coeffCLM k).comp (CircleSobolev.ofContinuousMap (2 * π))
      have hfc : ∀ f, fc f = fourierCoeff f k := fun f ↦
        (CircleSobolev.coeffCLM_apply k _).trans (CircleSobolev.coeff_ofContinuousMap (2 * π) f k)
      have hval : fourierCoeff (branchDriftCℂ F hF hΓ κ γ₀ p) k =
          if k = 0 then (F : ℂ) else 0 := by
        rw [← hfc, branchDriftCℂ_def, hsin, hcos]
        simp only [map_sub, map_add, map_smul, smul_eq_mul]
        simp_rw [hfc, fourierCoeff_const_eq_ite, fourierCoeff_fourier_two_pi_eq]
        simp only [hk1, hkn1, ↓reduceIte]
        split_ifs <;> ring
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa using hval
      · simp only [hk0, hk1, hkn1, ↓reduceIte] at hval ⊢
        exact hval

private theorem coeff_homogLinearisedOp (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (κ γ₀ : ℝ)
    (p : ℂ × ℂ) (φ : CircleSobolev 2 ℂ) (n : ℤ) :
    (homogLinearisedOp F hF hΓ κ γ₀ p φ).coeff n =
      -(Complex.I * (n : ℂ)) *
          ((F : ℂ) * φ.coeff n +
            fourierCoeff (branchDriftCℂ F hF hΓ κ γ₀ p) 1 * φ.coeff (n - 1) +
            fourierCoeff (branchDriftCℂ F hF hΓ κ γ₀ p) (-1) * φ.coeff (n + 1)) +
        (p.2 * (κ : ℂ)) * (Complex.I * (n : ℂ)) *
          (fourierCoeff (branchDensityCℂ F hF hΓ κ γ₀ p) (n - 1) *
              (-Complex.I * π * φ.coeff 1) +
            fourierCoeff (branchDensityCℂ F hF hΓ κ γ₀ p) (n + 1) *
              (Complex.I * π * φ.coeff (-1))) -
        (Γ : ℂ) * (n : ℂ) ^ 2 * φ.coeff n := by
  let L₁ : CircleSobolev 2 ℂ →L[ℂ] ℂ :=
    (CircleSobolev.coeffCLM n).comp (homogLinearisedOp F hF hΓ κ γ₀ p)
  let L₂ : CircleSobolev 2 ℂ →L[ℂ] ℂ :=
    -(Complex.I * (n : ℂ)) •
        ((F : ℂ) • CircleSobolev.coeffCLM n +
          fourierCoeff (branchDriftCℂ F hF hΓ κ γ₀ p) 1 • CircleSobolev.coeffCLM (n - 1) +
          fourierCoeff (branchDriftCℂ F hF hΓ κ γ₀ p) (-1) • CircleSobolev.coeffCLM (n + 1)) +
      ((p.2 * (κ : ℂ)) * (Complex.I * (n : ℂ))) •
        ((fourierCoeff (branchDensityCℂ F hF hΓ κ γ₀ p) (n - 1) * (-Complex.I * π)) •
            CircleSobolev.coeffCLM 1 +
          (fourierCoeff (branchDensityCℂ F hF hΓ κ γ₀ p) (n + 1) * (Complex.I * π)) •
            CircleSobolev.coeffCLM (-1)) -
      ((Γ : ℂ) * (n : ℂ) ^ 2) • CircleSobolev.coeffCLM n
  have hL : L₁ = L₂ := by
    refine CircleSobolev.continuousLinearMap_ext_single fun m c ↦ ?_
    dsimp only [L₁, L₂]
    simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply,
      CircleSobolev.coeffCLM_apply, smul_eq_mul, coeff_homogLinearisedOp_single,
      CircleSobolev.coeff_single, Pi.single_apply]
    have hdrift :
        (-(Complex.I * (n : ℂ)) * fourierCoeff (branchDriftCℂ F hF hΓ κ γ₀ p) (n - m) +
          (Γ : ℂ) * (if n = m then -((n : ℂ) ^ 2) else 0)) * c =
        -(Complex.I * (n : ℂ)) *
            ((F : ℂ) * (if n = m then c else 0) +
              fourierCoeff (branchDriftCℂ F hF hΓ κ γ₀ p) 1 * (if n - 1 = m then c else 0) +
              fourierCoeff (branchDriftCℂ F hF hΓ κ γ₀ p) (-1) * (if n + 1 = m then c else 0)) -
          (Γ : ℂ) * (n : ℂ) ^ 2 * (if n = m then c else 0) := by
      rw [fourierCoeff_branchDriftCℂ_eq F hF hΓ κ γ₀ p (n - m)]
      rcases eq_or_ne m n with hmn | hmn
      · rw [hmn]
        simp [show n - 1 ≠ n by omega, show n + 1 ≠ n by omega]; ring
      · rcases eq_or_ne m (n - 1) with hmn1 | hmn1
        · rw [hmn1]
          have h1 : n - (n - 1) = 1 := by omega
          have h2 : n ≠ n - 1 := by omega
          have h3 : n + 1 ≠ n - 1 := by omega
          simp [h1, h2, h3]; ring
        · rcases eq_or_ne m (n + 1) with hmn2 | hmn2
          · rw [hmn2]
            have h1 : n - (n + 1) = -1 := by omega
            have h2 : n ≠ n + 1 := by omega
            have h3 : n - 1 ≠ n + 1 := by omega
            simp [h1, h2, h3]; ring
          · have h1 : n - m ≠ 0 := by omega
            have h2 : n - m ≠ 1 := by omega
            have h3 : n - m ≠ -1 := by omega
            have h4 : n ≠ m := Ne.symm hmn
            have h5 : n - 1 ≠ m := Ne.symm hmn1
            have h6 : n + 1 ≠ m := Ne.symm hmn2
            simp [h1, h2, h3, h4, h5, h6]
    have halign :
        (p.2 * (κ : ℂ) * (Complex.I * (n : ℂ)) *
            fourierCoeff (branchDensityCℂ F hF hΓ κ γ₀ p) (n - m) *
            (if m = 1 then -Complex.I * π else if m = -1 then Complex.I * π else 0)) * c =
        p.2 * (κ : ℂ) * (Complex.I * (n : ℂ)) *
          (fourierCoeff (branchDensityCℂ F hF hΓ κ γ₀ p) (n - 1) * (-Complex.I * π) *
              (if 1 = m then c else 0) +
            fourierCoeff (branchDensityCℂ F hF hΓ κ γ₀ p) (n + 1) * (Complex.I * π) *
              (if -1 = m then c else 0)) := by
      rcases eq_or_ne m 1 with rfl | hm1
      · simp; ring
      · rcases eq_or_ne m (-1) with rfl | hmn1
        · simp [hm1, show n - (-1 : ℤ) = n + 1 by omega]; ring
        · simp [hm1, hmn1, Ne.symm hm1, Ne.symm hmn1]
    linear_combination hdrift + halign
  have hLφ := congrArg (fun T : CircleSobolev 2 ℂ →L[ℂ] ℂ ↦ T φ) hL
  dsimp only [L₁, L₂] at hLφ
  simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply,
    CircleSobolev.coeffCLM_apply, smul_eq_mul] at hLφ
  rw [hLφ]
  ring

private theorem summable_sq_coeff_of_circleSobolev2 (φ : CircleSobolev 2 ℂ) :
    Summable (fun n : ℤ ↦ ‖φ.coeff n‖ ^ 2) ∧
      Summable (fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖φ.coeff n‖ ^ 2) := by
  have hs := (Complex.reCLM.hasSum (CircleSobolev.hasSum_inner φ φ)).summable
  have hterm : (fun n : ℤ ↦
      Complex.reCLM (((CircleSobolev.weight (2 * 2) n : ℝ) : ℂ) *
        inner ℂ (φ.coeff n) (φ.coeff n))) =
      fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ 4 * ‖φ.coeff n‖ ^ 2 := by
    ext n
    have hre : (inner ℂ (φ.coeff n) (φ.coeff n)).re = ‖φ.coeff n‖ ^ 2 := by
      simpa only [RCLike.re_eq_complex_re] using inner_self_eq_norm_sq (𝕜 := ℂ) (φ.coeff n)
    have hw : CircleSobolev.weight (2 * 2) n = (1 + |(n : ℝ)|) ^ 4 := by
      rw [CircleSobolev.weight_def, show (2 : ℝ) * 2 = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    simp only [Complex.reCLM_apply, Complex.re_ofReal_mul, hre, hw]
  rw [hterm] at hs
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦
    le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith [abs_nonneg (n : ℝ)]))) hs,
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
      have ha : (0 : ℝ) ≤ |(n : ℝ)| := abs_nonneg _
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs (n : ℝ)]) (sq_nonneg _)) hs⟩

private theorem tsum_sq_fourierCoeff_eq (g : C(AddCircle (2 * π), ℂ)) :
    Summable (fun k : ℤ ↦ ‖fourierCoeff g k‖ ^ 2) ∧
      (∑' k : ℤ, ‖fourierCoeff g k‖ ^ 2) =
        ‖CircleSobolev.ofContinuousMap (2 * π) g‖ ^ 2 := by
  let u : CircleSobolev 0 ℂ := CircleSobolev.ofContinuousMap (2 * π) g
  have hs := Complex.reCLM.hasSum (CircleSobolev.hasSum_inner u u)
  have hterm : (fun k : ℤ ↦
      Complex.reCLM (((CircleSobolev.weight (2 * 0) k : ℝ) : ℂ) *
        inner ℂ (u.coeff k) (u.coeff k))) =
      fun k : ℤ ↦ ‖fourierCoeff g k‖ ^ 2 := by
    ext k
    have hre : (inner ℂ (fourierCoeff g k) (fourierCoeff g k)).re = ‖fourierCoeff g k‖ ^ 2 := by
      simpa only [RCLike.re_eq_complex_re] using
        inner_self_eq_norm_sq (𝕜 := ℂ) (fourierCoeff g k)
    simp only [Complex.reCLM_apply, Complex.re_ofReal_mul, mul_zero,
      CircleSobolev.weight_zero_left, one_mul, u, CircleSobolev.coeff_ofContinuousMap, hre]
  have hsum_re : Complex.reCLM (inner ℂ u u) = ‖u‖ ^ 2 := by
    simpa only [Complex.reCLM_apply, RCLike.re_eq_complex_re] using
      inner_self_eq_norm_sq (𝕜 := ℂ) u
  rw [hterm, hsum_re] at hs
  exact ⟨hs.summable, hs.tsum_eq⟩

private theorem young_weighted_le {Γ : ℝ} (hΓ : 0 < Γ) (a b : ℝ) :
    a * b ≤ (Γ / 4) * a ^ 2 + (1 / Γ) * b ^ 2 := by
  have hsq : 0 ≤ (Γ * a - 2 * b) ^ 2 := sq_nonneg _
  have hG : Γ * (1 / Γ) = 1 := mul_one_div_cancel hΓ.ne'
  have hmul : Γ * (a * b) ≤ Γ * ((Γ / 4) * a ^ 2 + (1 / Γ) * b ^ 2) := by
    calc Γ * (a * b) ≤ (Γ ^ 2 / 4) * a ^ 2 + 1 * b ^ 2 := by linarith
      _ = Γ * ((Γ / 4) * a ^ 2 + (1 / Γ) * b ^ 2) := by linear_combination -hG * b ^ 2
  exact le_of_mul_le_mul_left hmul hΓ

private theorem high_mode_pointwise_nonneg {F Γ M : ℝ} (hΓ : 0 < Γ) (M' : ℂ)
    (hM : M = ‖M' * (π : ℂ)‖) (μ d₁ dNeg1 : ℂ) (hμ : 0 ≤ μ.re)
    (c_n c_m1 c_p1 c_1 c_neg1 g_m1 g_p1 : ℂ) (n : ℤ)
    (hcn_eq : μ * c_n =
      (-(Γ : ℂ) * (n : ℂ) ^ 2 * c_n) +
        (-(Complex.I * (n : ℂ)) * ((F : ℂ) * c_n)) +
        (-(Complex.I * (n : ℂ)) * (d₁ * c_m1)) +
        (-(Complex.I * (n : ℂ)) * (dNeg1 * c_p1)) +
        (M' * (Complex.I * (n : ℂ)) * (g_m1 * (-Complex.I * π * c_1))) +
        (M' * (Complex.I * (n : ℂ)) * (g_p1 * (Complex.I * π * c_neg1)))) :
    (0 : ℝ) ≤ (-Γ / 2 + (‖d₁‖ + ‖dNeg1‖) / 2) * ((n : ℝ) ^ 2 * ‖c_n‖ ^ 2) +
      (1 / 2) * ‖d₁‖ * ‖c_m1‖ ^ 2 + (1 / 2) * ‖dNeg1‖ * ‖c_p1‖ ^ 2 +
      (M ^ 2 / Γ) * (‖g_m1‖ ^ 2 * ‖c_1‖ ^ 2 + ‖g_p1‖ ^ 2 * ‖c_neg1‖ ^ 2) := by
  have hconj_mul : star c_n * c_n = ((‖c_n‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hlhs : (star c_n * (μ * c_n)).re = μ.re * ‖c_n‖ ^ 2 := by
    rw [show star c_n * (μ * c_n) = μ * (star c_n * c_n) by ring, hconj_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have ht1 : (star c_n * (-(Γ : ℂ) * (n : ℂ) ^ 2 * c_n)).re = -Γ * (n : ℝ) ^ 2 * ‖c_n‖ ^ 2 := by
    have heq : star c_n * (-(Γ : ℂ) * (n : ℂ) ^ 2 * c_n) =
        ((-Γ * (n : ℝ) ^ 2 * ‖c_n‖ ^ 2 : ℝ) : ℂ) := by
      rw [show star c_n * (-(Γ : ℂ) * (n : ℂ) ^ 2 * c_n) =
          -(Γ : ℂ) * (n : ℂ) ^ 2 * (star c_n * c_n) by ring, hconj_mul]
      push_cast; ring
    rw [heq, Complex.ofReal_re]
  have ht2 : (star c_n * (-(Complex.I * (n : ℂ)) * ((F : ℂ) * c_n))).re = 0 := by
    have heq : star c_n * (-(Complex.I * (n : ℂ)) * ((F : ℂ) * c_n)) =
        Complex.I * (((-(n : ℝ) * F * ‖c_n‖ ^ 2 : ℝ) : ℂ)) := by
      rw [show star c_n * (-(Complex.I * (n : ℂ)) * ((F : ℂ) * c_n)) =
          Complex.I * (-((n : ℂ) * (F : ℂ) * (star c_n * c_n))) by ring, hconj_mul]
      push_cast; ring
    rw [heq, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
  have ht3a : (star c_n * (-(Complex.I * (n : ℂ)) * (d₁ * c_m1))).re ≤
      ‖d₁‖ * (|(n : ℝ)| * ‖c_n‖ * ‖c_m1‖) := by
    refine (Complex.re_le_norm _).trans_eq ?_
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_intCast, norm_star]
    ring
  have ht3b : (star c_n * (-(Complex.I * (n : ℂ)) * (dNeg1 * c_p1))).re ≤
      ‖dNeg1‖ * (|(n : ℝ)| * ‖c_n‖ * ‖c_p1‖) := by
    refine (Complex.re_le_norm _).trans_eq ?_
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_intCast, norm_star]
    ring
  have ht4a : (star c_n * (M' * (Complex.I * (n : ℂ)) *
      (g_m1 * (-Complex.I * π * c_1)))).re ≤
      (|(n : ℝ)| * ‖c_n‖) * (M * ‖g_m1‖ * ‖c_1‖) := by
    refine (Complex.re_le_norm _).trans_eq ?_
    rw [hM]
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_intCast, norm_star]
    ring
  have ht4b : (star c_n * (M' * (Complex.I * (n : ℂ)) *
      (g_p1 * (Complex.I * π * c_neg1)))).re ≤
      (|(n : ℝ)| * ‖c_n‖) * (M * ‖g_p1‖ * ‖c_neg1‖) := by
    refine (Complex.re_le_norm _).trans_eq ?_
    rw [hM]
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, norm_star]
    ring
  have hy1 : |(n : ℝ)| * ‖c_n‖ * ‖c_m1‖ ≤ (1 / 2) * ((n : ℝ) ^ 2 * ‖c_n‖ ^ 2 + ‖c_m1‖ ^ 2) := by
    nlinarith [sq_nonneg (|(n : ℝ)| * ‖c_n‖ - ‖c_m1‖), sq_abs (n : ℝ)]
  have hy2 : |(n : ℝ)| * ‖c_n‖ * ‖c_p1‖ ≤ (1 / 2) * ((n : ℝ) ^ 2 * ‖c_n‖ ^ 2 + ‖c_p1‖ ^ 2) := by
    nlinarith [sq_nonneg (|(n : ℝ)| * ‖c_n‖ - ‖c_p1‖), sq_abs (n : ℝ)]
  have hy3 := young_weighted_le hΓ (|(n : ℝ)| * ‖c_n‖) (M * ‖g_m1‖ * ‖c_1‖)
  have hy4 := young_weighted_le hΓ (|(n : ℝ)| * ‖c_n‖) (M * ‖g_p1‖ * ‖c_neg1‖)
  rw [mul_pow, sq_abs (n : ℝ), show (M * ‖g_m1‖ * ‖c_1‖) ^ 2 = M ^ 2 * (‖g_m1‖ ^ 2 * ‖c_1‖ ^ 2)
    by ring, ← mul_assoc (1 / Γ), one_div_mul_eq_div] at hy3
  rw [mul_pow, sq_abs (n : ℝ), show (M * ‖g_p1‖ * ‖c_neg1‖) ^ 2 =
    M ^ 2 * (‖g_p1‖ ^ 2 * ‖c_neg1‖ ^ 2) by ring, ← mul_assoc (1 / Γ), one_div_mul_eq_div] at hy4
  have hmul_conj := congrArg (fun z : ℂ ↦ (star c_n * z).re) hcn_eq
  simp only [mul_add, Complex.add_re] at hmul_conj
  rw [hlhs, ht1, ht2] at hmul_conj
  have h0_le : 0 ≤ μ.re * ‖c_n‖ ^ 2 := by positivity
  have hb1 := mul_le_mul_of_nonneg_left hy1 (norm_nonneg d₁)
  have hb2 := mul_le_mul_of_nonneg_left hy2 (norm_nonneg dNeg1)
  have hsum_le : μ.re * ‖c_n‖ ^ 2 ≤ -Γ * (n : ℝ) ^ 2 * ‖c_n‖ ^ 2 +
      ‖d₁‖ * (|(n : ℝ)| * ‖c_n‖ * ‖c_m1‖) + ‖dNeg1‖ * (|(n : ℝ)| * ‖c_n‖ * ‖c_p1‖) +
      (|(n : ℝ)| * ‖c_n‖) * (M * ‖g_m1‖ * ‖c_1‖) +
      (|(n : ℝ)| * ‖c_n‖) * (M * ‖g_p1‖ * ‖c_neg1‖) := by
    linarith [hmul_conj, ht3a, ht3b, ht4a, ht4b]
  have hexp : (-Γ / 2 + (‖d₁‖ + ‖dNeg1‖) / 2) * ((n : ℝ) ^ 2 * ‖c_n‖ ^ 2) +
      (1 / 2) * ‖d₁‖ * ‖c_m1‖ ^ 2 + (1 / 2) * ‖dNeg1‖ * ‖c_p1‖ ^ 2 +
      (M ^ 2 / Γ) * (‖g_m1‖ ^ 2 * ‖c_1‖ ^ 2 + ‖g_p1‖ ^ 2 * ‖c_neg1‖ ^ 2) =
      -Γ * (n : ℝ) ^ 2 * ‖c_n‖ ^ 2 +
        ‖d₁‖ * ((1 / 2) * ((n : ℝ) ^ 2 * ‖c_n‖ ^ 2 + ‖c_m1‖ ^ 2)) +
        ‖dNeg1‖ * ((1 / 2) * ((n : ℝ) ^ 2 * ‖c_n‖ ^ 2 + ‖c_p1‖ ^ 2)) +
        ((Γ / 4) * ((n : ℝ) ^ 2 * ‖c_n‖ ^ 2) + (M ^ 2 / Γ) * (‖g_m1‖ ^ 2 * ‖c_1‖ ^ 2)) +
        ((Γ / 4) * ((n : ℝ) ^ 2 * ‖c_n‖ ^ 2) +
          (M ^ 2 / Γ) * (‖g_p1‖ ^ 2 * ‖c_neg1‖ ^ 2)) := by
    ring
  rw [hexp]
  linarith [h0_le, hsum_le, hb1, hb2, hy3, hy4]

private theorem high_mode_tsum_bound {Γ M g_norm_sq : ℝ} (hΓ : 0 < Γ) (c fcg : ℤ → ℂ)
    (d₁ dNeg1 : ℂ) (h0 : c 0 = 0)
    (hs_c : Summable (fun n : ℤ ↦ ‖c n‖ ^ 2))
    (hs_nc : Summable (fun n : ℤ ↦ (n : ℝ) ^ 2 * ‖c n‖ ^ 2))
    (hs_g : Summable (fun k : ℤ ↦ ‖fcg k‖ ^ 2))
    (htsum_g : (∑' k : ℤ, ‖fcg k‖ ^ 2) = g_norm_sq)
    (hd : ‖d₁‖ + ‖dNeg1‖ ≤ Γ / 4) (hρ : (M ^ 2 / Γ) * g_norm_sq ≤ Γ / 8)
    (hpt : ∀ n : ℤ,
      (0 : ℝ) ≤ (-Γ / 2 + (‖d₁‖ + ‖dNeg1‖) / 2) *
          ((if n = 0 ∨ n = 1 ∨ n = -1 then (0 : ℝ) else 1) * (n : ℝ) ^ 2 * ‖c n‖ ^ 2) +
        (1 / 2) * ‖d₁‖ * ‖c (n - 1)‖ ^ 2 + (1 / 2) * ‖dNeg1‖ * ‖c (n + 1)‖ ^ 2 +
        (M ^ 2 / Γ) * (‖fcg (n - 1)‖ ^ 2 * ‖c 1‖ ^ 2 + ‖fcg (n + 1)‖ ^ 2 * ‖c (-1)‖ ^ 2)) :
    (∑' n : ℤ, (if n = 0 ∨ n = 1 ∨ n = -1 then (0 : ℝ) else 1) *
        (n : ℝ) ^ 2 * ‖c n‖ ^ 2) ≤
      ‖c 1‖ ^ 2 + ‖c (-1)‖ ^ 2 := by
  let hi : ℤ → ℝ := fun n ↦ if n = 0 ∨ n = 1 ∨ n = -1 then 0 else 1
  have hs_hi : Summable (fun n : ℤ ↦ hi n * (n : ℝ) ^ 2 * ‖c n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
      rw [mul_assoc]
      exact mul_le_of_le_one_left (by positivity)
        (by dsimp only [hi]; split_ifs <;> norm_num)) hs_nc
  have hs_cm1 : Summable (fun n : ℤ ↦ ‖c (n - 1)‖ ^ 2) :=
    (Equiv.subRight (1 : ℤ)).summable_iff.mpr hs_c
  have hs_cp1 : Summable (fun n : ℤ ↦ ‖c (n + 1)‖ ^ 2) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hs_c
  have hs_gm1 : Summable (fun n : ℤ ↦ ‖fcg (n - 1)‖ ^ 2) :=
    (Equiv.subRight (1 : ℤ)).summable_iff.mpr hs_g
  have hs_gp1 : Summable (fun n : ℤ ↦ ‖fcg (n + 1)‖ ^ 2) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hs_g
  have hsum := Summable.tsum_le_tsum hpt summable_zero
    ((((hs_hi.mul_left _).add (hs_cm1.mul_left _)).add (hs_cp1.mul_left _)).add
      (((hs_gm1.mul_right _).add (hs_gp1.mul_right _)).mul_left _))
  have h_cm1 : (∑' x : ℤ, ‖c (x - 1)‖ ^ 2) = ∑' n : ℤ, ‖c n‖ ^ 2 :=
    (Equiv.subRight (1 : ℤ)).tsum_eq (fun n ↦ ‖c n‖ ^ 2)
  have h_cp1 : (∑' x : ℤ, ‖c (x + 1)‖ ^ 2) = ∑' n : ℤ, ‖c n‖ ^ 2 :=
    (Equiv.addRight (1 : ℤ)).tsum_eq (fun n ↦ ‖c n‖ ^ 2)
  have h_gm1 : (∑' x : ℤ, ‖fcg (x - 1)‖ ^ 2) = ∑' k : ℤ, ‖fcg k‖ ^ 2 :=
    (Equiv.subRight (1 : ℤ)).tsum_eq (fun k ↦ ‖fcg k‖ ^ 2)
  have h_gp1 : (∑' x : ℤ, ‖fcg (x + 1)‖ ^ 2) = ∑' k : ℤ, ‖fcg k‖ ^ 2 :=
    (Equiv.addRight (1 : ℤ)).tsum_eq (fun k ↦ ‖fcg k‖ ^ 2)
  have h_fcg1 : (∑' x : ℤ, ‖fcg (x - 1)‖ ^ 2 * ‖c 1‖ ^ 2) =
      (∑' x : ℤ, ‖fcg (x - 1)‖ ^ 2) * ‖c 1‖ ^ 2 := tsum_mul_right
  have h_fcg2 : (∑' x : ℤ, ‖fcg (x + 1)‖ ^ 2 * ‖c (-1)‖ ^ 2) =
      (∑' x : ℤ, ‖fcg (x + 1)‖ ^ 2) * ‖c (-1)‖ ^ 2 := tsum_mul_right
  rw [tsum_zero, Summable.tsum_add (((hs_hi.mul_left _).add (hs_cm1.mul_left _)).add
      (hs_cp1.mul_left _)) (((hs_gm1.mul_right _).add (hs_gp1.mul_right _)).mul_left _),
    Summable.tsum_add ((hs_hi.mul_left _).add (hs_cm1.mul_left _)) (hs_cp1.mul_left _),
    Summable.tsum_add (hs_hi.mul_left _) (hs_cm1.mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    Summable.tsum_add (hs_gm1.mul_right _) (hs_gp1.mul_right _),
    h_fcg1, h_fcg2, h_cm1, h_cp1, h_gm1, h_gp1, htsum_g] at hsum
  set S_hi : ℝ := ∑' n : ℤ, hi n * (n : ℝ) ^ 2 * ‖c n‖ ^ 2
  set E₁ : ℝ := ‖c 1‖ ^ 2 + ‖c (-1)‖ ^ 2
  have hc_le : ∀ n : ℤ, ‖c n‖ ^ 2 ≤
      (if n = 1 then ‖c 1‖ ^ 2 else 0) + (if n = -1 then ‖c (-1)‖ ^ 2 else 0) +
        hi n * (n : ℝ) ^ 2 * ‖c n‖ ^ 2 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [show c 0 = 0 from h0]
    · rcases eq_or_ne n 1 with rfl | hn1
      · simp [hi]
      · rcases eq_or_ne n (-1) with rfl | hnn1
        · simp [hi]
        · have hhi1 : hi n = 1 := ite_eq_right_iff.mpr (by tauto)
          simp only [hn1, ↓reduceIte, hnn1, zero_add, hhi1, one_mul]
          have ha : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
          exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [sq_abs (n : ℝ)])
  have hsum_c : (∑' n : ℤ, ‖c n‖ ^ 2) ≤ E₁ + S_hi := by
    have hs1 : Summable (fun n : ℤ ↦ if n = 1 then ‖c 1‖ ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := {(1 : ℤ)}) fun b hb ↦ ite_eq_right (by simpa using hb)
    have hsn1 : Summable (fun n : ℤ ↦ if n = -1 then ‖c (-1)‖ ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := {(-1 : ℤ)}) fun b hb ↦ ite_eq_right (by simpa using hb)
    have ht := Summable.tsum_le_tsum hc_le hs_c ((hs1.add hsn1).add hs_hi)
    rw [Summable.tsum_add (hs1.add hsn1) hs_hi, Summable.tsum_add hs1 hsn1,
      tsum_ite_eq, tsum_ite_eq] at ht
    exact ht
  have hsum_c_mul := mul_le_mul_of_nonneg_left hsum_c (by positivity : 0 ≤ (‖d₁‖ + ‖dNeg1‖) / 2)
  have hS_nn : 0 ≤ S_hi := tsum_nonneg fun _ ↦ by positivity
  have hE_nn : 0 ≤ E₁ := by positivity
  have h1 : (‖d₁‖ + ‖dNeg1‖) * S_hi ≤ (Γ / 4) * S_hi := mul_le_mul_of_nonneg_right hd hS_nn
  have h2 : ((‖d₁‖ + ‖dNeg1‖) / 2 + (M ^ 2 / Γ) * g_norm_sq) * E₁ ≤ (Γ / 4) * E₁ :=
    mul_le_mul_of_nonneg_right (by linarith [hd, hρ]) hE_nn
  have hsplit1 : (1 / 2) * ‖d₁‖ * (∑' n : ℤ, ‖c n‖ ^ 2) +
      (1 / 2) * ‖dNeg1‖ * (∑' n : ℤ, ‖c n‖ ^ 2) =
      ((‖d₁‖ + ‖dNeg1‖) / 2) * (∑' n : ℤ, ‖c n‖ ^ 2) := by ring
  have hsplit2 : (M ^ 2 / Γ) * (g_norm_sq * ‖c 1‖ ^ 2 + g_norm_sq * ‖c (-1)‖ ^ 2) =
      ((M ^ 2 / Γ) * g_norm_sq) * E₁ := by dsimp only [E₁]; ring
  rw [add_assoc _ ((1 / 2) * ‖d₁‖ * _), hsplit1, hsplit2] at hsum
  have hmul_sum : ((‖d₁‖ + ‖dNeg1‖) / 2) * (∑' n : ℤ, ‖c n‖ ^ 2) ≤
      ((‖d₁‖ + ‖dNeg1‖) / 2) * S_hi + ((‖d₁‖ + ‖dNeg1‖) / 2) * E₁ := by
    calc ((‖d₁‖ + ‖dNeg1‖) / 2) * (∑' n : ℤ, ‖c n‖ ^ 2)
        ≤ ((‖d₁‖ + ‖dNeg1‖) / 2) * (E₁ + S_hi) := hsum_c_mul
      _ = ((‖d₁‖ + ‖dNeg1‖) / 2) * S_hi + ((‖d₁‖ + ‖dNeg1‖) / 2) * E₁ := by ring
  have heq1 : (-Γ / 2 + (‖d₁‖ + ‖dNeg1‖) / 2) * S_hi + ((‖d₁‖ + ‖dNeg1‖) / 2) * S_hi =
      -(Γ / 2) * S_hi + (‖d₁‖ + ‖dNeg1‖) * S_hi := by ring
  have heq2 : ((‖d₁‖ + ‖dNeg1‖) / 2) * E₁ + ((M ^ 2 / Γ) * g_norm_sq) * E₁ =
      ((‖d₁‖ + ‖dNeg1‖) / 2 + (M ^ 2 / Γ) * g_norm_sq) * E₁ := by ring
  have hcomb : (Γ / 2) * S_hi ≤
      (‖d₁‖ + ‖dNeg1‖) * S_hi + ((‖d₁‖ + ‖dNeg1‖) / 2 + (M ^ 2 / Γ) * g_norm_sq) * E₁ := by
    linarith [hsum, hmul_sum, heq1, heq2]
  have hfin : (Γ / 4) * S_hi ≤ (Γ / 4) * E₁ := by linarith [hcomb, h1, h2]
  exact le_of_mul_le_mul_left hfin (by positivity : 0 < Γ / 4)

private theorem high_mode_sq_sum_le {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : 0 < Γ) (κ γ₀ : ℝ)
    (p : ℂ × ℂ) (μ : ℂ) (hμ : 0 ≤ μ.re) (φ : CircleSobolev 2 ℂ) (h0 : φ.coeff 0 = 0)
    (heig : homogLinearisedOp F hF hΓ.ne' κ γ₀ p φ =
      μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ)
    (hd : ‖fourierCoeff (branchDriftCℂ F hF hΓ.ne' κ γ₀ p) 1‖ +
      ‖fourierCoeff (branchDriftCℂ F hF hΓ.ne' κ γ₀ p) (-1)‖ ≤ Γ / 4)
    (hρ : (‖p.2 * (κ : ℂ) * π‖ ^ 2 / Γ) *
      ‖CircleSobolev.ofContinuousMap (2 * π)
        (branchDensityCℂ F hF hΓ.ne' κ γ₀ p -
          ContinuousMap.const (AddCircle (2 * π)) ((2 * π : ℂ)⁻¹))‖ ^ 2 ≤ Γ / 8) :
    (∑' n : ℤ, (if n = 0 ∨ n = 1 ∨ n = -1 then (0 : ℝ) else 1) *
        (n : ℝ) ^ 2 * ‖φ.coeff n‖ ^ 2) ≤
      ‖φ.coeff 1‖ ^ 2 + ‖φ.coeff (-1)‖ ^ 2 := by
  let g : C(AddCircle (2 * π), ℂ) :=
    branchDensityCℂ F hF hΓ.ne' κ γ₀ p - ContinuousMap.const (AddCircle (2 * π)) ((2 * π : ℂ)⁻¹)
  obtain ⟨hs_c, hs_nc⟩ := summable_sq_coeff_of_circleSobolev2 φ
  obtain ⟨hs_g, htsum_g⟩ := tsum_sq_fourierCoeff_eq g
  refine high_mode_tsum_bound hΓ φ.coeff (fourierCoeff g) _ _ h0 hs_c hs_nc hs_g htsum_g hd hρ
    fun n ↦ ?_
  by_cases hlow : n = 0 ∨ n = 1 ∨ n = -1
  · simp only [hlow, ↓reduceIte, zero_mul, mul_zero, zero_add]; positivity
  · have hhi1 : (if n = 0 ∨ n = 1 ∨ n = -1 then (0 : ℝ) else 1) = 1 :=
      ite_eq_right_iff.mpr (by tauto)
    rw [hhi1, one_mul]
    have hfc_g : ∀ m : ℤ, m ≠ 0 →
        fourierCoeff (branchDensityCℂ F hF hΓ.ne' κ γ₀ p) m = fourierCoeff g m := fun m hm ↦ by
      let fc : C(AddCircle (2 * π), ℂ) →L[ℂ] ℂ :=
        (CircleSobolev.coeffCLM m).comp (CircleSobolev.ofContinuousMap (2 * π))
      have hfc : ∀ f, fc f = fourierCoeff f m := fun f ↦
        (CircleSobolev.coeffCLM_apply m _).trans (CircleSobolev.coeff_ofContinuousMap (2 * π) f m)
      rw [← hfc, ← hfc]; dsimp only [g]
      rw [map_sub, hfc, hfc, fourierCoeff_const_eq_ite, ite_eq_right hm, sub_zero]
    have hcn_eq : μ * φ.coeff n =
        (-(Γ : ℂ) * (n : ℂ) ^ 2 * φ.coeff n) +
          (-(Complex.I * (n : ℂ)) * ((F : ℂ) * φ.coeff n)) +
          (-(Complex.I * (n : ℂ)) *
            (fourierCoeff (branchDriftCℂ F hF hΓ.ne' κ γ₀ p) 1 * φ.coeff (n - 1))) +
          (-(Complex.I * (n : ℂ)) *
            (fourierCoeff (branchDriftCℂ F hF hΓ.ne' κ γ₀ p) (-1) * φ.coeff (n + 1))) +
          ((p.2 * (κ : ℂ)) * (Complex.I * (n : ℂ)) *
            (fourierCoeff g (n - 1) * (-Complex.I * π * φ.coeff 1))) +
          ((p.2 * (κ : ℂ)) * (Complex.I * (n : ℂ)) *
            (fourierCoeff g (n + 1) * (Complex.I * π * φ.coeff (-1)))) := by
      have hc := congrArg (fun u : CircleSobolev 0 ℂ ↦ u.coeff n) heig
      rw [CircleSobolev.coeff_smul, Pi.smul_apply, CircleSobolev.coeff_inclusion, smul_eq_mul,
        coeff_homogLinearisedOp F hF hΓ.ne' κ γ₀ p φ n] at hc
      rw [← hc, hfc_g (n - 1) (by omega), hfc_g (n + 1) (by omega)]
      ring
    exact high_mode_pointwise_nonneg hΓ (p.2 * (κ : ℂ)) rfl μ _ _ hμ _ _ _ _ _ _ _ n hcn_eq

private theorem tendsto_fourierCoeff_zero_of_continuousAt
    {f : ℂ × ℂ → C(AddCircle (2 * π), ℂ)} {p₀ : ℂ × ℂ} (k : ℤ)
    (hf : ContinuousAt f p₀) (h0 : fourierCoeff (f p₀) k = 0) :
    Tendsto (fun p : ℂ × ℂ ↦ fourierCoeff (f p) k) (𝓝 p₀) (𝓝 0) := by
  let fc : C(AddCircle (2 * π), ℂ) →L[ℂ] ℂ :=
    (CircleSobolev.coeffCLM k).comp (CircleSobolev.ofContinuousMap (2 * π))
  have hfc : ∀ g, fc g = fourierCoeff g k := fun g ↦
    (CircleSobolev.coeffCLM_apply k _).trans (CircleSobolev.coeff_ofContinuousMap (2 * π) g k)
  have ht : Tendsto (fun p ↦ fc (f p)) (𝓝 p₀) (𝓝 (fc (f p₀))) :=
    (fc.continuous.continuousAt.comp hf).tendsto
  simpa only [hfc, h0] using ht

/-- Subcritical spectral stability (`γ < γ_c(h)`): there exists `r > 0` such that for all real
`(h, γ)` with `dist (h, γ) (0, 2 Γ / κ) < r` and `γ < γ_c(h)`, every eigenvalue `μ : ℂ` of
`homogLinearisedOp F hF hΓ κ (2 * Γ / κ) (h, γ)` admitting a nonzero mean-zero eigenfunction
`φ ∈ CircleSobolev 2 ℂ` (`φ.coeff 0 = 0`) satisfies `μ.re < 0` (`thm:gamma-c`). -/
theorem subcritical_eigenpair_re_neg {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : 0 < Γ)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ r > 0, ∀ {h γ : ℝ} {μ : ℂ} {φ : CircleSobolev 2 ℂ},
      dist (h, γ) (0, 2 * Γ / κ) < r →
      γ < criticalCouplingBranchGen hF hΓ.ne' hκ.ne' h →
      φ ≠ 0 →
      φ.coeff 0 = 0 →
      homogLinearisedOp F hF hΓ.ne' κ (2 * Γ / κ) ((h : ℂ), (γ : ℂ)) φ =
        μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ →
      μ.re < 0 := by
  let γ₀ : ℝ := 2 * Γ / κ
  let p₀ : ℂ × ℂ := (0, (γ₀ : ℂ))
  let lam₀ : ℂ := lambda0Perturb F Γ κ γ₀
  obtain ⟨δ₁, hδ₁, huniq⟩ := eigenvalueBranchℂ_unique hF hΓ.ne' κ γ₀
  have hc : ContinuousAt (fun q : ℝ × ℝ ↦ ((q.1 : ℂ), (q.2 : ℂ))) (0, γ₀) :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousAt.prodMk
      (Complex.continuous_ofReal.comp continuous_snd).continuousAt
  have hmap : Tendsto (fun q : ℝ × ℝ ↦ ((q.1 : ℂ), (q.2 : ℂ))) (𝓝 (0, γ₀)) (𝓝 p₀) := by
    simpa [p₀] using hc.tendsto
  have hd_an := (analyticAt_branchDriftCℂ hF hΓ.ne' κ γ₀).continuousAt
  have hρ_an := (analyticAt_branchDensityCℂ hF hΓ.ne' κ γ₀).continuousAt
  have hd_p₀ : branchDriftCℂ F hF hΓ.ne' κ γ₀ p₀ =
      ContinuousMap.const (AddCircle (2 * π)) (F : ℂ) := by
    dsimp only [p₀]
    rw [branchDriftCℂ_def, branchMomentsℂ_zero]
    ext θ; simp
  have hd1_tend : Tendsto
      (fun p : ℂ × ℂ ↦ fourierCoeff (branchDriftCℂ F hF hΓ.ne' κ γ₀ p) 1) (𝓝 p₀) (𝓝 0) :=
    tendsto_fourierCoeff_zero_of_continuousAt 1 hd_an
      (by rw [hd_p₀, fourierCoeff_const_eq_ite]; simp)
  have hdn1_tend : Tendsto
      (fun p : ℂ × ℂ ↦ fourierCoeff (branchDriftCℂ F hF hΓ.ne' κ γ₀ p) (-1)) (𝓝 p₀) (𝓝 0) :=
    tendsto_fourierCoeff_zero_of_continuousAt (-1) hd_an
      (by rw [hd_p₀, fourierCoeff_const_eq_ite]; simp)
  let gMap : ℂ × ℂ → C(AddCircle (2 * π), ℂ) := fun p ↦
    branchDensityCℂ F hF hΓ.ne' κ γ₀ p - ContinuousMap.const (AddCircle (2 * π)) ((2 * π : ℂ)⁻¹)
  have hgMap_tend : Tendsto gMap (𝓝 p₀) (𝓝 0) := by
    have hval : gMap p₀ = 0 := by
      dsimp only [gMap, p₀]; rw [(branchDensityCℂ_zero_h hF hΓ.ne' κ γ₀).self_of_nhds, sub_self]
    have ht : Tendsto gMap (𝓝 p₀) (𝓝 (gMap p₀)) :=
      (hρ_an.sub continuousAt_const).tendsto
    rwa [hval] at ht
  have hu_tend : Tendsto
      (fun p : ℂ × ℂ ↦ (‖p.2 * (κ : ℂ) * π‖ ^ 2 / Γ) *
        ‖CircleSobolev.ofContinuousMap (2 * π) (gMap p)‖ ^ 2) (𝓝 p₀) (𝓝 0) := by
    have h1 : ContinuousAt (fun p : ℂ × ℂ ↦ ‖p.2 * (κ : ℂ) * π‖ ^ 2 / Γ) p₀ := by fun_prop
    have h2_0 : Tendsto (fun p : ℂ × ℂ ↦ ‖CircleSobolev.ofContinuousMap (2 * π) (gMap p)‖)
        (𝓝 p₀) (𝓝 0) := by
      have ht : Tendsto (fun p : ℂ × ℂ ↦ CircleSobolev.ofContinuousMap (2 * π) (gMap p))
          (𝓝 p₀) (𝓝 0) := by
        simpa only [Function.comp_def, map_zero] using
          ((CircleSobolev.ofContinuousMap (2 * π)).continuous.continuousAt.tendsto.comp
            hgMap_tend)
      simpa only [norm_zero] using ht.norm
    have h2 : Tendsto (fun p : ℂ × ℂ ↦ ‖CircleSobolev.ofContinuousMap (2 * π) (gMap p)‖ ^ 2)
        (𝓝 p₀) (𝓝 0) := by
      simpa using h2_0.pow 2
    simpa using h1.tendsto.mul h2
  have hdiag_tend : Tendsto
      (fun p : ℂ × ℂ ↦ -(Γ : ℂ) + p.2 * (κ : ℂ) * π *
        fourierCoeff (branchDensityCℂ F hF hΓ.ne' κ γ₀ p) 0) (𝓝 p₀) (𝓝 0) := by
    let fc0 : C(AddCircle (2 * π), ℂ) →L[ℂ] ℂ :=
      (CircleSobolev.coeffCLM 0).comp (CircleSobolev.ofContinuousMap (2 * π))
    have hfc0 : ∀ f, fc0 f = fourierCoeff f 0 := fun f ↦
      (CircleSobolev.coeffCLM_apply 0 _).trans (CircleSobolev.coeff_ofContinuousMap (2 * π) f 0)
    have hval : -(Γ : ℂ) + p₀.2 * (κ : ℂ) * π *
        fourierCoeff (branchDensityCℂ F hF hΓ.ne' κ γ₀ p₀) 0 = 0 := by
      rw [(branchDensityCℂ_fourierCoeff_zero hF hΓ.ne' κ γ₀).self_of_nhds]
      dsimp only [p₀, γ₀]
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
      push_cast; field_simp [hpi, hκc]; ring
    have hfc0_tend : Tendsto
        (fun p : ℂ × ℂ ↦ fourierCoeff (branchDensityCℂ F hF hΓ.ne' κ γ₀ p) 0)
        (𝓝 p₀) (𝓝 (fourierCoeff (branchDensityCℂ F hF hΓ.ne' κ γ₀ p₀) 0)) := by
      simpa only [Function.comp_def, hfc0] using (fc0.continuous.continuousAt.comp hρ_an).tendsto
    have ht : Tendsto (fun p : ℂ × ℂ ↦ -(Γ : ℂ) + p.2 * (κ : ℂ) * π *
          fourierCoeff (branchDensityCℂ F hF hΓ.ne' κ γ₀ p) 0)
        (𝓝 p₀) (𝓝 (-(Γ : ℂ) + p₀.2 * (κ : ℂ) * π *
          fourierCoeff (branchDensityCℂ F hF hΓ.ne' κ γ₀ p₀) 0)) :=
      tendsto_const_nhds.add
        (((continuousAt_snd.tendsto.mul_const (κ : ℂ)).mul_const (π : ℂ)).mul hfc0_tend)
    rwa [hval] at ht
  have hfc2_tend : Tendsto
      (fun p : ℂ × ℂ ↦ p.2 * (κ : ℂ) * π *
        fourierCoeff (branchDensityCℂ F hF hΓ.ne' κ γ₀ p) 2) (𝓝 p₀) (𝓝 0) := by
    have h := tendsto_fourierCoeff_zero_of_continuousAt 2 hρ_an (by
      rw [(branchDensityCℂ_zero_h hF hΓ.ne' κ γ₀).self_of_nhds, fourierCoeff_const_eq_ite]; simp)
    simpa using ((continuousAt_snd.tendsto.mul_const (κ : ℂ)).mul_const (π : ℂ)).mul h
  have hfcn2_tend : Tendsto
      (fun p : ℂ × ℂ ↦ p.2 * (κ : ℂ) * π *
        fourierCoeff (branchDensityCℂ F hF hΓ.ne' κ γ₀ p) (-2)) (𝓝 p₀) (𝓝 0) := by
    have h := tendsto_fourierCoeff_zero_of_continuousAt (-2) hρ_an (by
      rw [(branchDensityCℂ_zero_h hF hΓ.ne' κ γ₀).self_of_nhds, fourierCoeff_const_eq_ite]; simp)
    simpa using ((continuousAt_snd.tendsto.mul_const (κ : ℂ)).mul_const (π : ℂ)).mul h
  have hd_small : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, γ₀),
      ‖fourierCoeff (branchDriftCℂ F hF hΓ.ne' κ γ₀ ((q.1 : ℂ), (q.2 : ℂ))) 1‖ +
        ‖fourierCoeff (branchDriftCℂ F hF hΓ.ne' κ γ₀ ((q.1 : ℂ), (q.2 : ℂ))) (-1)‖ ≤ Γ / 4 := by
    filter_upwards [hmap.eventually (hd1_tend.norm.eventually
        (eventually_le_nhds (by rw [norm_zero]; positivity : ‖(0 : ℂ)‖ < Γ / 8))),
      hmap.eventually (hdn1_tend.norm.eventually
        (eventually_le_nhds (by rw [norm_zero]; positivity : ‖(0 : ℂ)‖ < Γ / 8)))]
      with q hq1 hq2
    linarith
  have hev_all : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, γ₀),
      ∀ {μ : ℂ} {φ : CircleSobolev 2 ℂ},
        q.2 < criticalCouplingBranchGen hF hΓ.ne' hκ.ne' q.1 →
        φ ≠ 0 →
        φ.coeff 0 = 0 →
        homogLinearisedOp F hF hΓ.ne' κ γ₀ ((q.1 : ℂ), (q.2 : ℂ)) φ =
          μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ →
        μ.re < 0 := by
    filter_upwards [hmap.eventually (Metric.ball_mem_nhds p₀ hδ₁),
      homogLinearisedOp_ofReal_conjSobolev_eigenpair hF hΓ.ne' κ γ₀,
      eigenvalueBranchRe_lt_zero_iff_lt_criticalCoupling hF hΓ hκ,
      hd_small,
      hmap.eventually (hu_tend.eventually
        (eventually_le_nhds (by positivity : (0 : ℝ) < Γ / 8))),
      hmap.eventually (hdiag_tend.norm.eventually
        (eventually_le_nhds (by rw [norm_zero]; positivity : ‖(0 : ℂ)‖ < δ₁ / 6))),
      hmap.eventually (hd1_tend.norm.eventually
        (eventually_le_nhds (by rw [norm_zero]; positivity : ‖(0 : ℂ)‖ < δ₁ / 6))),
      hmap.eventually (hdn1_tend.norm.eventually
        (eventually_le_nhds (by rw [norm_zero]; positivity : ‖(0 : ℂ)‖ < δ₁ / 6))),
      hmap.eventually (hfc2_tend.norm.eventually
        (eventually_le_nhds (by rw [norm_zero]; positivity : ‖(0 : ℂ)‖ < δ₁ / 6))),
      hmap.eventually (hfcn2_tend.norm.eventually
        (eventually_le_nhds (by rw [norm_zero]; positivity : ‖(0 : ℂ)‖ < δ₁ / 6)))]
      with q hqp hconj hlt_iff hhd hhu hhdiag hhd1 hhdn1 hhfc2 hhfcn2
      μ φ hcrit hφ_ne hφ0 heig
    by_cases hcase1 : dist μ lam₀ < δ₁
    · have hμeq : μ = eigenvalueBranchℂ hF hΓ.ne' κ γ₀ ((q.1 : ℂ), (q.2 : ℂ)) :=
        (huniq hqp hcase1 hφ_ne heig).1
      rw [hμeq, ← eigenvalueBranchRe_def hF hΓ.ne' κ γ₀ q.1 q.2]
      exact hlt_iff.mpr hcrit
    · by_cases hcase2 : dist (star μ) lam₀ < δ₁
      · have hφ_conj_ne : conjSobolev 2 φ ≠ 0 := fun h0 ↦
          hφ_ne ((conjSobolev 2).injective (by simpa using h0))
        have hμeq : star μ = eigenvalueBranchℂ hF hΓ.ne' κ γ₀ ((q.1 : ℂ), (q.2 : ℂ)) :=
          (huniq hqp hcase2 hφ_conj_ne (hconj μ φ heig)).1
        have hre_eq : μ.re = (star μ).re := by simp [RCLike.star_def]
        rw [hre_eq, hμeq, ← eigenvalueBranchRe_def hF hΓ.ne' κ γ₀ q.1 q.2]
        exact hlt_iff.mpr hcrit
      · by_contra! hμ_nonneg
        have hhi_sum := high_mode_sq_sum_le hF hΓ κ γ₀ ((q.1 : ℂ), (q.2 : ℂ)) μ hμ_nonneg
          φ hφ0 heig hhd hhu
        let hi : ℤ → ℝ := fun n ↦ if n = 0 ∨ n = 1 ∨ n = -1 then 0 else 1
        obtain ⟨_, hs_nc⟩ := summable_sq_coeff_of_circleSobolev2 φ
        have hs_hi : Summable (fun n : ℤ ↦ hi n * (n : ℝ) ^ 2 * ‖φ.coeff n‖ ^ 2) :=
          Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
            rw [mul_assoc]
            exact mul_le_of_le_one_left (by positivity)
              (by dsimp only [hi]; split_ifs <;> norm_num)) hs_nc
        have hE1_pos : 0 < ‖φ.coeff 1‖ ^ 2 + ‖φ.coeff (-1)‖ ^ 2 := by
          by_contra! hle0
          have hc1 : φ.coeff 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
            (by nlinarith [sq_nonneg ‖φ.coeff 1‖, sq_nonneg ‖φ.coeff (-1)‖]))
          have hcn1 : φ.coeff (-1) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
            (by nlinarith [sq_nonneg ‖φ.coeff 1‖, sq_nonneg ‖φ.coeff (-1)‖]))
          have hsum_le0 : (∑' n : ℤ, hi n * (n : ℝ) ^ 2 * ‖φ.coeff n‖ ^ 2) ≤ 0 := by
            simpa [hi] using hhi_sum.trans hle0
          refine hφ_ne (CircleSobolev.coeff_injective (funext fun n ↦ ?_))
          rcases eq_or_ne n 0 with rfl | hn0
          · exact hφ0
          · rcases eq_or_ne n 1 with rfl | hn1
            · exact hc1
            · rcases eq_or_ne n (-1) with rfl | hnn1
              · exact hcn1
              · have hle_term := hs_hi.le_tsum n (fun j _ ↦ by positivity)
                have hhi1 : hi n = 1 := ite_eq_right_iff.mpr (by tauto)
                have hn_sq : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn0)
                have hle_z : (n : ℝ) ^ 2 * ‖φ.coeff n‖ ^ 2 ≤ 0 := by
                  simpa [hhi1] using hle_term.trans hsum_le0
                exact norm_eq_zero.mp (sq_eq_zero_iff.mp
                  (le_antisymm (le_of_mul_le_mul_left (by simpa only [mul_zero] using hle_z) hn_sq)
                    (sq_nonneg _)))
        have hnorm1_pos : 0 < ‖φ.coeff 1‖ + ‖φ.coeff (-1)‖ := by
          by_contra! hle0
          have ha : ‖φ.coeff 1‖ = 0 := by
            linarith [norm_nonneg (φ.coeff 1), norm_nonneg (φ.coeff (-1))]
          have hb : ‖φ.coeff (-1)‖ = 0 := by
            linarith [norm_nonneg (φ.coeff 1), norm_nonneg (φ.coeff (-1))]
          rw [ha, hb] at hE1_pos; norm_num at hE1_pos
        have hmode_le : ∀ m : ℤ, m = 2 ∨ m = -2 →
            ‖φ.coeff m‖ ≤ ‖φ.coeff 1‖ + ‖φ.coeff (-1)‖ := fun m hm ↦ by
          have hle_term := hs_hi.le_tsum m (fun j _ ↦ by positivity)
          have hhim : hi m = 1 := ite_eq_right_iff.mpr (by rcases hm with rfl | rfl <;> decide)
          have hm_sq : (m : ℝ) ^ 2 = 4 := by rcases hm with rfl | rfl <;> norm_num
          have h4 : 4 * ‖φ.coeff m‖ ^ 2 ≤ (‖φ.coeff 1‖ + ‖φ.coeff (-1)‖) ^ 2 := by
            have h1 : 4 * ‖φ.coeff m‖ ^ 2 ≤ ‖φ.coeff 1‖ ^ 2 + ‖φ.coeff (-1)‖ ^ 2 := by
              simpa [hhim, hm_sq] using hle_term.trans hhi_sum
            nlinarith [norm_nonneg (φ.coeff 1), norm_nonneg (φ.coeff (-1))]
          nlinarith [norm_nonneg (φ.coeff m), norm_nonneg (φ.coeff 1), norm_nonneg (φ.coeff (-1))]
        have hlam0_eq : lam₀ = -Complex.I * (F : ℂ) := by
          dsimp only [lam₀, γ₀]
          rw [lambda0Perturb_def, branchAlphaGen_def]; field_simp [hκ.ne']; simp
        have heq1 : (μ - lam₀) * φ.coeff 1 =
            (-(Γ : ℂ) + (q.2 : ℂ) * (κ : ℂ) * π *
              fourierCoeff (branchDensityCℂ F hF hΓ.ne' κ γ₀ ((q.1 : ℂ), (q.2 : ℂ))) 0) *
                φ.coeff 1 -
              Complex.I *
                fourierCoeff (branchDriftCℂ F hF hΓ.ne' κ γ₀ ((q.1 : ℂ), (q.2 : ℂ))) (-1) *
                φ.coeff 2 -
              ((q.2 : ℂ) * (κ : ℂ) * π *
                fourierCoeff (branchDensityCℂ F hF hΓ.ne' κ γ₀ ((q.1 : ℂ), (q.2 : ℂ))) 2) *
                φ.coeff (-1) := by
          have hc1 := congrArg (fun u : CircleSobolev 0 ℂ ↦ u.coeff 1) heig
          rw [CircleSobolev.coeff_smul, Pi.smul_apply, CircleSobolev.coeff_inclusion, smul_eq_mul,
            coeff_homogLinearisedOp F hF hΓ.ne' κ γ₀ ((q.1 : ℂ), (q.2 : ℂ)) φ 1] at hc1
          simp only [Int.cast_one, mul_one, sub_self, one_pow] at hc1
          rw [hφ0, mul_zero, add_zero, show (1 + 1 : ℤ) = 2 by norm_num] at hc1
          rw [hlam0_eq]
          linear_combination -hc1 +
            ((q.2 : ℂ) * (κ : ℂ) * π *
              fourierCoeff (branchDensityCℂ F hF hΓ.ne' κ γ₀ ((q.1 : ℂ), (q.2 : ℂ))) 0 *
                φ.coeff 1) * (by rw [mul_neg, Complex.I_mul_I]; ring :
                  Complex.I * (-Complex.I) - 1 = 0) +
            ((q.2 : ℂ) * (κ : ℂ) * π *
              fourierCoeff (branchDensityCℂ F hF hΓ.ne' κ γ₀ ((q.1 : ℂ), (q.2 : ℂ))) 2 *
                φ.coeff (-1)) * (by rw [Complex.I_mul_I]; ring : Complex.I * Complex.I + 1 = 0)
        have heqn1 : (μ - star lam₀) * φ.coeff (-1) =
            (-(Γ : ℂ) + (q.2 : ℂ) * (κ : ℂ) * π *
              fourierCoeff (branchDensityCℂ F hF hΓ.ne' κ γ₀ ((q.1 : ℂ), (q.2 : ℂ))) 0) *
                φ.coeff (-1) +
              Complex.I *
                fourierCoeff (branchDriftCℂ F hF hΓ.ne' κ γ₀ ((q.1 : ℂ), (q.2 : ℂ))) 1 *
                φ.coeff (-2) -
              ((q.2 : ℂ) * (κ : ℂ) * π *
                fourierCoeff (branchDensityCℂ F hF hΓ.ne' κ γ₀ ((q.1 : ℂ), (q.2 : ℂ))) (-2)) *
                φ.coeff 1 := by
          have hcn1 := congrArg (fun u : CircleSobolev 0 ℂ ↦ u.coeff (-1)) heig
          rw [CircleSobolev.coeff_smul, Pi.smul_apply, CircleSobolev.coeff_inclusion, smul_eq_mul,
            coeff_homogLinearisedOp F hF hΓ.ne' κ γ₀ ((q.1 : ℂ), (q.2 : ℂ)) φ (-1)] at hcn1
          simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_add_cancel,
            even_two.neg_pow, one_pow] at hcn1
          rw [hφ0, mul_zero, add_zero, show (-1 - 1 : ℤ) = -2 by norm_num] at hcn1
          rw [show star lam₀ = Complex.I * (F : ℂ) by rw [hlam0_eq]; simp [RCLike.star_def]]
          linear_combination -hcn1 +
            ((q.2 : ℂ) * (κ : ℂ) * π *
              fourierCoeff (branchDensityCℂ F hF hΓ.ne' κ γ₀ ((q.1 : ℂ), (q.2 : ℂ))) 0 *
                φ.coeff (-1)) * (by rw [Complex.I_mul_I]; ring :
                  -(Complex.I * Complex.I) - 1 = 0) +
            ((q.2 : ℂ) * (κ : ℂ) * π *
              fourierCoeff (branchDensityCℂ F hF hΓ.ne' κ γ₀ ((q.1 : ℂ), (q.2 : ℂ))) (-2) *
                φ.coeff 1) * (by rw [mul_neg, Complex.I_mul_I]; ring :
                  -(Complex.I * (-Complex.I)) + 1 = 0)
        have hbd1 : δ₁ * ‖φ.coeff 1‖ ≤ (δ₁ / 3) * (‖φ.coeff 1‖ + ‖φ.coeff (-1)‖) := by
          have hdist1 : δ₁ ≤ ‖μ - lam₀‖ := by simpa [Complex.dist_eq] using hcase1
          have h1 : δ₁ * ‖φ.coeff 1‖ ≤ ‖(μ - lam₀) * φ.coeff 1‖ := by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right hdist1 (norm_nonneg _)
          have h2 : ‖(μ - lam₀) * φ.coeff 1‖ ≤
              (δ₁ / 6) * ‖φ.coeff 1‖ + (δ₁ / 6) * (‖φ.coeff 1‖ + ‖φ.coeff (-1)‖) +
                (δ₁ / 6) * ‖φ.coeff (-1)‖ := by
            rw [heq1]
            refine (norm_sub_le _ _).trans (add_le_add
              ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
            · rw [norm_mul]; exact mul_le_mul_of_nonneg_right hhdiag (norm_nonneg _)
            · rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
              exact mul_le_mul hhdn1 (hmode_le 2 (Or.inl rfl)) (norm_nonneg _) (by positivity)
            · rw [norm_mul]; exact mul_le_mul_of_nonneg_right hhfc2 (norm_nonneg _)
          linarith [h1, h2]
        have hbdn1 : δ₁ * ‖φ.coeff (-1)‖ ≤ (δ₁ / 3) * (‖φ.coeff 1‖ + ‖φ.coeff (-1)‖) := by
          have hdist2 : δ₁ ≤ ‖μ - star lam₀‖ := by
            have hs : dist (star μ) lam₀ = dist μ (star lam₀) := by
              rw [← dist_star_star (star μ) lam₀, star_star]
            rw [hs, Complex.dist_eq] at hcase2; exact le_of_not_gt hcase2
          have h1 : δ₁ * ‖φ.coeff (-1)‖ ≤ ‖(μ - star lam₀) * φ.coeff (-1)‖ := by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right hdist2 (norm_nonneg _)
          have h2 : ‖(μ - star lam₀) * φ.coeff (-1)‖ ≤
              (δ₁ / 6) * ‖φ.coeff (-1)‖ + (δ₁ / 6) * (‖φ.coeff 1‖ + ‖φ.coeff (-1)‖) +
                (δ₁ / 6) * ‖φ.coeff 1‖ := by
            rw [heqn1]
            refine (norm_sub_le _ _).trans (add_le_add
              ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
            · rw [norm_mul]; exact mul_le_mul_of_nonneg_right hhdiag (norm_nonneg _)
            · rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
              exact mul_le_mul hhd1 (hmode_le (-2) (Or.inr rfl)) (norm_nonneg _) (by positivity)
            · rw [norm_mul]; exact mul_le_mul_of_nonneg_right hhfcn2 (norm_nonneg _)
          linarith [h1, h2]
        have hcontr : δ₁ * (‖φ.coeff 1‖ + ‖φ.coeff (-1)‖) ≤
            (2 * δ₁ / 3) * (‖φ.coeff 1‖ + ‖φ.coeff (-1)‖) := by linarith [hbd1, hbdn1]
        nlinarith [hδ₁, hnorm1_pos, hcontr]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev_all
  exact ⟨r, hr, fun {h γ μ φ} hdist ↦ hball hdist⟩

/-- Concrete non-vacuity witness for `subcritical_eigenpair_re_neg` at `(F, Γ, κ) = (1, 1, 1)`
(`γ₀ = 2`), exhibiting an explicit subcritical point `(0, γ)` with `γ < criticalCouplingBranch 0`
and verifying that every nonzero mean-zero eigenpair `(μ, φ)` satisfies `μ.re < 0`, together with an
explicit subcritical eigenpair `(μ₀, e₁)` with `μ₀.re = (γ - 2) / 2 < 0`. -/
theorem nonvacuity_subcritical_eigenpair_re_neg :
    ∃ r > 0,
      (∀ {h γ : ℝ} {μ : ℂ} {φ : CircleSobolev 2 ℂ},
        dist (h, γ) (0, 2) < r →
        γ < criticalCouplingBranch (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0) h →
        φ ≠ 0 →
        φ.coeff 0 = 0 →
        homogLinearisedOp 1 (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0) 1 2
          ((h : ℂ), (γ : ℂ)) φ =
          μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ →
        μ.re < 0) ∧
      ∃ γ : ℝ, dist ((0 : ℝ), γ) (0, 2) < r ∧
        γ < criticalCouplingBranch (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0) 0 ∧
        ∃ (μ : ℂ) (φ : CircleSobolev 2 ℂ),
          φ ≠ 0 ∧ φ.coeff 0 = 0 ∧ μ.re < 0 ∧
            homogLinearisedOp 1 (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0) 1 2
              (0, (γ : ℂ)) φ =
              μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ := by
  obtain ⟨r₁, hr₁, hsub⟩ := subcritical_eigenpair_re_neg (by norm_num : (1 : ℝ) ≠ 0)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
  rw [show (2 : ℝ) * 1 / 1 = 2 by norm_num] at hsub
  have hL0 := homogLinearisedOp_zero_h (by norm_num : (1 : ℝ) ≠ 0)
    (by norm_num : (1 : ℝ) ≠ 0) 1 2
  have hcont : ContinuousAt (fun γ : ℝ ↦ (γ : ℂ)) 2 := Complex.continuous_ofReal.continuousAt
  obtain ⟨r₂, hr₂, hL0_ball⟩ := Metric.eventually_nhds_iff.mp (hcont.tendsto.eventually hL0)
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let γ : ℝ := 2 - r / 2
  have hdist : dist ((0 : ℝ), γ) (0, 2) < r := by
    rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_zero, Real.dist_eq,
      show γ - 2 = -(r / 2) by dsimp only [γ]; ring, abs_neg, abs_of_pos (half_pos hr)]
    exact max_lt hr (half_lt_self hr)
  have hcrit : γ < criticalCouplingBranch (by norm_num : (1 : ℝ) ≠ 0)
      (by norm_num : (1 : ℝ) ≠ 0) 0 := by
    rw [criticalCouplingBranch_zero]; dsimp only [γ]; linarith [half_pos hr]
  have hL0_γ : homogLinearisedOp 1 (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0)
      1 2 (0, (γ : ℂ)) = homogL0 1 1 1 (γ : ℂ) := by
    refine hL0_ball ?_
    have hdist2 : dist ((0 : ℝ), γ) (0, 2) < r₂ := hdist.trans_le (min_le_right _ _)
    rw [Prod.dist_eq] at hdist2
    simpa [Complex.dist_eq, ← Complex.ofReal_sub, Real.dist_eq] using
      hdist2.trans_le' (le_max_right _ _)
  let φ : CircleSobolev 2 ℂ := CircleSobolev.single 1 1
  let μ : ℂ := homogL0Eigenvalue 1 1 1 (γ : ℂ) 1
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have hc1 := congrArg (fun u : CircleSobolev 2 ℂ ↦ u.coeff 1) h0
    simp [φ, CircleSobolev.coeff_single] at hc1
  have hφ0 : φ.coeff 0 = 0 := by simp [φ, CircleSobolev.coeff_single]
  have heig : homogLinearisedOp 1 (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0)
      1 2 (0, (γ : ℂ)) φ =
      μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ := by
    rw [hL0_γ]
    dsimp only [φ, μ]
    rw [homogL0_single, mul_one, CircleSobolev.inclusion_single]
    refine CircleSobolev.coeff_injective (funext fun n ↦ ?_)
    simp only [CircleSobolev.coeff_single, CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · simp [hn1]
  have hμ_re : μ.re < 0 := hsub (hdist.trans_le (min_le_left _ _))
    (by simpa [criticalCouplingBranch_def] using hcrit) hφ_ne hφ0 heig
  refine ⟨r, hr, fun {h γ' μ' φ'} hp hc hφ' h0' heig' ↦
    hsub (hp.trans_le (min_le_left _ _)) (by simpa [criticalCouplingBranch_def] using hc)
      hφ' h0' heig',
    γ, hdist, hcrit, μ, φ, hφ_ne, hφ0, hμ_re, heig⟩

end Papers.arxiv_2603_18185
