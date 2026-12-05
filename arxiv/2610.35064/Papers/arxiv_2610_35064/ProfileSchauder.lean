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

public import PaperLib.Analysis.NonlinearParabolicRegularity.HigherOrderSchauder
public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicComposition
public import Papers.arxiv_2610_35064.Basic

import PaperLib.Analysis.NonlinearParabolicRegularity.QuasilinearC2Beta
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2610_35064.ParabolicCalculus

/-!
# Local Parabolic Schauder Bootstrap for One-Dimensional Blow-Up Profiles

Interior parabolic `C^{2,β}` and spatial higher-order Schauder bootstrap on local 1D parabolic
cylinders for smooth positive solutions of `u_t = b(x) u^p (u_{xx} + u - η(t))` (`p ≥ 2`),
together with uniform anisotropy coefficient bounds (`Section 4.5`, `\eqref{eq:smooth-positive}`).

## Main declarations

* `Papers.«arxiv-2610.35064».local_phi_coeff_bounds`: uniform global `C^2` bounds for
  `b_∞(r) = α / φ(θ_* + ξ₀ + r)`.
* `Papers.«arxiv-2610.35064».schauder_bootstrap_1d`: uniform `HolderBoundOn β (parCyl r_in)`
  estimates for `u`, `u_x`, `u_{xx}`, `u_t`, `u_{xt}`, `u_{xxt}`, `u_{xxx}`, and `u_{xxxx}` via
  `quasilinear_interior_c2beta` followed by two spatial `linear_schauder_interior_radii` steps.

## Source correspondence

* Source: `Type-II_Singularitiy_under_Anisotropic_Gage_flow.tex`
  (`arXiv:2610.35064`), Section 4.5 (`\eqref{eq:smooth-positive}`).

-/

public section

noncomputable section

namespace Papers.arxiv_2610_35064

open Filter Function MeasureTheory Metric Set Topology TauCeti.PDE
open scoped ContDiff Interval NNReal Real

/-! ### 1. One-dimensional `EuclideanSpace ℝ (Fin 1)` calculus bridges -/

private def proj0LM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0

@[simp] private lemma proj0LM_apply (x : EuclideanSpace ℝ (Fin 1)) : proj0LM x = x 0 := rfl

private lemma norm_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

private lemma parCyl_fin1_mem_iff {r : ℝ} {z : EuclideanSpace ℝ (Fin 1) × ℝ} :
    z ∈ parCyl (n := 1) r ↔ z.1 0 ∈ Icc (-r) r ∧ z.2 ∈ Icc (-r ^ 2) 0 := by
  rw [mem_parCyl, norm_fin_one, abs_le, mem_Icc, mem_Icc]

private lemma fin_one_eq_smul_single (v : EuclideanSpace ℝ (Fin 1)) :
    v = (v 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i; fin_cases i; simp

private lemma contDiffAt_comp_proj0 {g : ℝ → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 1)} {s : ℝ}
    {k : WithTop ℕ∞} (hg : ContDiffAt ℝ k (uncurry g) (x 0, s)) :
    ContDiffAt ℝ k (uncurry fun y t ↦ g (y 0) t) (x, s) := by
  have hmap : ContDiff ℝ k (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ (proj0LM p.1, p.2)) :=
    (proj0LM.contDiff.comp contDiff_fst).prodMk contDiff_snd
  exact hg.comp (x, s) hmap.contDiffAt

private lemma fderiv_comp_proj0 {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hf : DifferentiableAt ℝ f (x 0)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0)) x = deriv f (x 0) • proj0LM := by
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0))
      (deriv f (x 0) • proj0LM) x := by
    simpa [Function.comp_def] using hf.hasDerivAt.comp_hasFDerivAt x proj0LM.hasFDerivAt
  exact hcomp.fderiv

private lemma norm_fderiv_comp_proj0 {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hf : DifferentiableAt ℝ f (x 0)) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0)) x‖ = |deriv f (x 0)| := by
  rw [fderiv_comp_proj0 hf]
  have hnorm_proj : ‖proj0LM‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul, Real.norm_eq_abs, proj0LM_apply, norm_fin_one]
    · have h1 := ContinuousLinearMap.le_opNorm proj0LM (EuclideanSpace.single (0 : Fin 1) 1)
      have hsingle : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
        rw [norm_fin_one]; simp
      simpa [proj0LM_apply, hsingle] using h1
  rw [norm_smul, Real.norm_eq_abs, hnorm_proj, mul_one]

private lemma norm_gradient_comp_proj0 {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hf : DifferentiableAt ℝ f (x 0)) :
    ‖gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0)) x‖ = |deriv f (x 0)| := by
  rw [gradient, LinearIsometryEquiv.norm_map, norm_fderiv_comp_proj0 hf]

private lemma hessianMatrix_comp_proj0 {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hf : ContDiffAt ℝ 2 f (x 0)) :
    hessianMatrix (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0)) x 0 0 =
      deriv (deriv f) (x 0) := by
  have hev : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (z 0)) y) =ᶠ[𝓝 x]
      fun y ↦ deriv f (y 0) • proj0LM := by
    have hdiff : ∀ᶠ r in 𝓝 (x 0), DifferentiableAt ℝ f r :=
      (hf.eventually (by decide)).mono fun r hr ↦ hr.differentiableAt (by decide)
    filter_upwards [proj0LM.continuous.continuousAt.eventually hdiff] with y hy
    exact fderiv_comp_proj0 hy
  have hf' : ContDiffAt ℝ 1 (deriv f) (x 0) :=
    contDiffAt_deriv_1d (k := 1) (by simpa using hf)
  have hd_diff : DifferentiableAt ℝ (deriv f) (x 0) := hf'.differentiableAt one_ne_zero
  have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ deriv f (y 0))
      (deriv (deriv f) (x 0) • proj0LM) x := by
    simpa [Function.comp_def] using hd_diff.hasDerivAt.comp_hasFDerivAt x proj0LM.hasFDerivAt
  have houter : HasFDerivAt (fun c : ℝ ↦ c • proj0LM)
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) proj0LM) (deriv f (x 0)) :=
    (hasFDerivAt_id (deriv f (x 0))).smul_const proj0LM
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ deriv f (y 0) • proj0LM)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight proj0LM ∘L
        (deriv (deriv f) (x 0) • proj0LM)) x :=
    houter.comp x hinner
  rw [hessianMatrix_apply, hev.fderiv_eq, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_apply, proj0LM_apply, smul_eq_mul]
  simp

private lemma parDeriv1_some_comp_proj0 {g : ℝ → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 1)} {s : ℝ}
    (hg : DifferentiableAt ℝ (uncurry g) (x 0, s)) :
    parDeriv1 (some (0 : Fin 1)) (fun y t ↦ g (y 0) t) x s =
      deriv (fun r ↦ g r s) (x 0) := by
  have hG : DifferentiableAt ℝ (uncurry fun y : EuclideanSpace ℝ (Fin 1) ↦ fun t ↦ g (y 0) t)
      (x, s) := by
    change DifferentiableAt ℝ
      (uncurry g ∘ fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ ((proj0LM ∘ Prod.fst) p, p.2))
      (x, s)
    exact hg.comp (x, s)
      ((proj0LM.differentiableAt.comp (x, s) differentiableAt_fst).prodMk differentiableAt_snd)
  rw [parDeriv1_some_eq_fderiv hG 0]
  have hf : DifferentiableAt ℝ (fun r ↦ g r s) (x 0) := by
    change DifferentiableAt ℝ (uncurry g ∘ fun r : ℝ ↦ (id r, s)) (x 0)
    exact hg.comp (x 0) (differentiableAt_id.prodMk (differentiableAt_const s))
  rw [fderiv_comp_proj0 hf]
  simp [proj0LM_apply]

private lemma norm_fderiv_uncurry_fin1_le {G : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} {s : ℝ}
    (hG : DifferentiableAt ℝ (uncurry G) (x, s)) :
    ‖fderiv ℝ (uncurry G) (x, s)‖ ≤
      ‖fderiv ℝ (fun y ↦ G y s) x‖ + |deriv (G x) s| := by
  have hnn : 0 ≤ ‖fderiv ℝ (fun y ↦ G y s) x‖ + |deriv (G x) s| := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hnn fun v ↦ ?_
  rw [Real.norm_eq_abs]
  have hv : v = (v.1 0) • dirVec (some (0 : Fin 1)) + v.2 • dirVec none := by
    rw [dirVec_some, dirVec_none]
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
      exact fin_one_eq_smul_single v.1
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add, mul_one]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 : fderiv ℝ (uncurry G) (x, s) (dirVec (some (0 : Fin 1))) =
      fderiv ℝ (fun y ↦ G y s) x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
    rw [← parDeriv1_def, parDeriv1_some_eq_fderiv hG 0]
  have h2 : fderiv ℝ (uncurry G) (x, s) (dirVec none) = deriv (G x) s := by
    rw [← parDeriv1_def, parDeriv1_none_eq_deriv hG]
  rw [h1, h2]
  have hsp_le : |fderiv ℝ (fun y ↦ G y s) x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))| ≤
      ‖fderiv ℝ (fun y ↦ G y s) x‖ := by
    have hsingle : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
      rw [norm_fin_one]; simp
    simpa [Real.norm_eq_abs, hsingle] using
      ContinuousLinearMap.le_opNorm (fderiv ℝ (fun y ↦ G y s) x)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hv1 : |v.1 0| ≤ ‖v‖ := by rw [← norm_fin_one]; exact norm_fst_le v
  have hv2 : |v.2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_snd_le v
  calc |v.1 0 * fderiv ℝ (fun y ↦ G y s) x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) +
          v.2 * deriv (G x) s|
      ≤ |v.1 0| * |fderiv ℝ (fun y ↦ G y s) x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))| +
          |v.2| * |deriv (G x) s| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ ‖v‖ * ‖fderiv ℝ (fun y ↦ G y s) x‖ + ‖v‖ * |deriv (G x) s| :=
        add_le_add (mul_le_mul hv1 hsp_le (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hv2 (abs_nonneg _))
    _ = (‖fderiv ℝ (fun y ↦ G y s) x‖ + |deriv (G x) s|) * ‖v‖ := by ring

private lemma holderBoundOn_of_1d_bounds {r β M : ℝ}
    (hr : 0 < r) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hM : 0 ≤ M) {g : ℝ → ℝ → ℝ}
    (hg_sp : ∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (-r ^ 2) 0, DifferentiableAt ℝ (fun z ↦ g z s) y)
    (hg_tm : ∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (-r ^ 2) 0, DifferentiableAt ℝ (g y) s)
    (hg_bd : ∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (-r ^ 2) 0, |g y s| ≤ M)
    (hdx_bd : ∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (-r ^ 2) 0, |deriv (fun z ↦ g z s) y| ≤ M)
    (hdt_bd : ∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (-r ^ 2) 0, |deriv (g y) s| ≤ M) :
    HolderBoundOn β (parCyl (n := 1) r)
      (M * (1 + (3 * r) ^ (1 - β) + (3 * r) ^ (2 - β))) (fun x s ↦ g (x 0) s) := by
  have hx_mem : ∀ z ∈ parCyl (n := 1) r, z.1 0 ∈ Icc (-r) r :=
    fun z hz ↦ (parCyl_fin1_mem_iff.mp hz).1
  refine holderBoundOn_of_grad_dt_bound hr hβ0 hβ1 hM Subset.rfl (convex_closedBall _ _)
    (fun z hz ↦ by
      have hd := (hg_sp (z.1 0) (hx_mem z hz) z.2 hz.2).hasDerivAt.comp_hasFDerivAt z.1
        proj0LM.hasFDerivAt
      simpa [Function.comp_def] using hd.differentiableAt)
    (fun z hz ↦ hg_tm (z.1 0) (hx_mem z hz) z.2 hz.2)
    (fun z hz ↦ hg_bd (z.1 0) (hx_mem z hz) z.2 hz.2)
    (fun z hz ↦ by
      rw [norm_fderiv_comp_proj0 (hg_sp (z.1 0) (hx_mem z hz) z.2 hz.2)]
      exact hdx_bd (z.1 0) (hx_mem z hz) z.2 hz.2)
    (fun z hz ↦ hdt_bd (z.1 0) (hx_mem z hz) z.2 hz.2)

private lemma holderBoundOn_const_mul {β c M : ℝ} {S : Set (EuclideanSpace ℝ (Fin 1) × ℝ)}
    {g : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ} (hg : HolderBoundOn β S M g) :
    HolderBoundOn β S (|c| * M) (fun x s ↦ c * g x s) :=
  ⟨mul_nonneg (abs_nonneg c) hg.1, fun z hz ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg.2.1 z hz) (abs_nonneg c),
    fun z₁ h1 z₂ h2 ↦ by
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hg.2.2 z₁ h1 z₂ h2) (abs_nonneg c)⟩

/-! ### 2. Coefficient bounds and parabolic Hölder powers -/

lemma local_phi_coeff_bounds {m : ℕ} (a : Anisotropy m) (hm : 0 < m) (α : ℝ)
    (hα_pos : 0 < α) (θStar ξ₀ : ℝ) :
    ∃ a_min a_max M_a M_a2 : ℝ,
      0 < a_min ∧ a_min ≤ a_max ∧ 0 ≤ M_a ∧ 0 ≤ M_a2 ∧
      ∀ r : ℝ,
        let b : ℝ → ℝ := fun r ↦ α / a.φ (θStar + ξ₀ + r)
        a_min ≤ b r ∧ b r ≤ a_max ∧ |deriv b r| ≤ M_a ∧ |deriv (deriv b) r| ≤ M_a2 := by
  obtain ⟨φ_min, φ_max, hφ_min, hφ_bd⟩ := a.exists_φ_bounds hm
  obtain ⟨M_dφ, _, hMdφ⟩ := a.exists_deriv_φ_bound hm
  have hddφ_cont : Continuous (fun θ ↦ |deriv (deriv a.φ) θ|) :=
    (by simpa using (a.φ_smooth.iterate_deriv 1).iterate_deriv 1 :
      ContDiff ℝ ∞ (deriv (deriv a.φ))).continuous.abs
  have hne : (Icc (0 : ℝ) (period m)).Nonempty := nonempty_Icc.mpr (period_nonneg m)
  obtain ⟨θ₂, _, hmax₂⟩ := isCompact_Icc.exists_isMaxOn hne hddφ_cont.continuousOn
  have hddφ_per : Periodic (fun θ ↦ |deriv (deriv a.φ) θ|) (period m) := fun θ ↦ by
    dsimp only
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using
      congrArg abs (periodic_iteratedDeriv a.φ_periodic 2 θ)
  set M_ddφ : ℝ := |deriv (deriv a.φ) θ₂|
  have hMddφ_nn : 0 ≤ M_ddφ := abs_nonneg _
  have hMddφ : ∀ θ, |deriv (deriv a.φ) θ| ≤ M_ddφ := fun θ ↦ by
    obtain ⟨y, hy, hy_eq⟩ := hddφ_per.exists_mem_Ico (period_pos hm) θ 0
    rw [zero_add] at hy; rw [hy_eq]; exact hmax₂ (Ico_subset_Icc_self hy)
  set a_min : ℝ := α / φ_max
  set a_max : ℝ := α / φ_min
  set M_a : ℝ := α * M_dφ / φ_min ^ 2
  set M_a2 : ℝ := α * (M_ddφ * φ_max ^ 2 + 2 * M_dφ ^ 2 * φ_max) / φ_min ^ 4
  have hφ_max_pos : 0 < φ_max := hφ_min.trans_le ((hφ_bd 0).1.trans (hφ_bd 0).2)
  refine ⟨a_min, a_max, M_a, M_a2, div_pos hα_pos hφ_max_pos,
    div_le_div_of_nonneg_left hα_pos.le hφ_min
      ((hφ_bd 0).1.trans (hφ_bd 0).2), by positivity, by positivity, fun r ↦ ?_⟩
  set θ : ℝ := θStar + ξ₀ + r
  have hφθ : 0 < a.φ θ := hφ_min.trans_le (hφ_bd θ).1
  have hφ_cd1 : ContDiff ℝ ∞ (deriv a.φ) := by simpa using a.φ_smooth.iterate_deriv 1
  have hshift : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ θStar + ξ₀ + z) 1 y := fun y ↦ by
    simpa using (hasDerivAt_id y).const_add (θStar + ξ₀)
  have hd_b : ∀ y : ℝ, deriv (fun z ↦ α / a.φ (θStar + ξ₀ + z)) y =
      -α * deriv a.φ (θStar + ξ₀ + y) / (a.φ (θStar + ξ₀ + y)) ^ 2 := fun y ↦ by
    have hcomp : HasDerivAt (fun z ↦ a.φ (θStar + ξ₀ + z))
        (deriv a.φ (θStar + ξ₀ + y)) y := by
      simpa only [Function.comp_def, mul_one] using
        (a.φ_smooth.differentiable (by simp) _).hasDerivAt.comp y (hshift y)
    simpa [zero_mul, zero_sub] using
      ((hasDerivAt_const y α).fun_div hcomp (a.φ_pos _).ne').deriv
  have hd_b_eq : deriv (fun z ↦ α / a.φ (θStar + ξ₀ + z)) =
      fun y ↦ -α * deriv a.φ (θStar + ξ₀ + y) / (a.φ (θStar + ξ₀ + y)) ^ 2 := funext hd_b
  have hdd_b : deriv (deriv (fun z ↦ α / a.φ (θStar + ξ₀ + z))) r =
      -α * (deriv (deriv a.φ) θ * (a.φ θ) ^ 2 -
        2 * (deriv a.φ θ) ^ 2 * a.φ θ) / (a.φ θ) ^ 4 := by
    rw [hd_b_eq]
    have h1 : HasDerivAt (fun y ↦ -α * deriv a.φ (θStar + ξ₀ + y))
        (-α * deriv (deriv a.φ) θ) r := by
      simpa only [Function.comp_def, mul_one] using
        ((hφ_cd1.differentiable (by simp) _).hasDerivAt.comp r (hshift r)).const_mul (-α)
    have h2 : HasDerivAt (fun y ↦ (a.φ (θStar + ξ₀ + y)) ^ 2)
        (2 * a.φ θ * deriv a.φ θ) r := by
      have hc : HasDerivAt (fun y ↦ a.φ (θStar + ξ₀ + y)) (deriv a.φ θ) r := by
        simpa only [Function.comp_def, mul_one] using
          (a.φ_smooth.differentiable (by simp) _).hasDerivAt.comp r (hshift r)
      simpa [mul_comm, mul_left_comm, mul_assoc] using hc.fun_pow 2
    rw [(h1.fun_div h2 (pow_ne_zero 2 hφθ.ne')).deriv]
    dsimp only [θ] at hφθ ⊢
    field_simp [hφθ.ne']
    ring
  refine ⟨div_le_div_of_nonneg_left hα_pos.le hφθ (hφ_bd θ).2,
    div_le_div_of_nonneg_left hα_pos.le hφ_min (hφ_bd θ).1, ?_, ?_⟩
  · rw [hd_b r, abs_div, abs_mul, abs_neg, abs_of_pos hα_pos, abs_pow, abs_of_pos hφθ]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hMdφ θ) hα_pos.le)
      (sq_pos_of_pos hφ_min) (pow_le_pow_left₀ hφ_min.le (hφ_bd θ).1 2)
  · rw [hdd_b, abs_div, abs_mul, abs_neg, abs_of_pos hα_pos, abs_pow, abs_of_pos hφθ]
    have hnum_le : |deriv (deriv a.φ) θ * (a.φ θ) ^ 2 - 2 * (deriv a.φ θ) ^ 2 * a.φ θ| ≤
        M_ddφ * φ_max ^ 2 + 2 * M_dφ ^ 2 * φ_max := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_pow, abs_of_pos hφθ]
        exact mul_le_mul (hMddφ θ) (pow_le_pow_left₀ hφθ.le (hφ_bd θ).2 2)
          (sq_nonneg _) hMddφ_nn
      · rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_pow, abs_of_pos hφθ]
        have hsq : |deriv a.φ θ| ^ 2 ≤ M_dφ ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hMdφ θ) 2
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsq zero_le_two) (hφ_bd θ).2 hφθ.le
          (by positivity)
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_le hα_pos.le)
      (pow_pos hφ_min 4) (pow_le_pow_left₀ hφ_min.le (hφ_bd θ).1 4)

private lemma holderBoundOn_rpow_of_bounds {r β c₀ M₁ M_t : ℝ}
    (hr : 0 < r) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hc₀ : 0 < c₀) (_hM1 : 0 ≤ M₁) (_hMt : 0 ≤ M_t)
    {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (-r ^ 2) 0, ContDiffAt ℝ ∞ (uncurry u) (y, s))
    (hu_bd : ∀ y ∈ Icc (-r) r, ∀ s ∈ Icc (-r ^ 2) 0,
      c₀ ≤ u y s ∧ u y s ≤ 2 ∧ |deriv (fun z ↦ u z s) y| ≤ M₁ ∧ |deriv (u y) s| ≤ M_t)
    (q : ℝ) :
    let M_q : ℝ := max (max (c₀ ^ q) (2 ^ q))
      (|q| * max (c₀ ^ (q - 1)) (2 ^ (q - 1)) * max M₁ M_t)
    HolderBoundOn β (parCyl (n := 1) r)
      (M_q * (1 + (3 * r) ^ (1 - β) + (3 * r) ^ (2 - β))) (fun x s ↦ (u (x 0) s) ^ q) := by
  intro M_q
  have hMq_nn : 0 ≤ M_q := by positivity
  have hrpow_bd : ∀ p_exp z : ℝ, c₀ ≤ z → z ≤ 2 →
      0 ≤ z ^ p_exp ∧ z ^ p_exp ≤ max (c₀ ^ p_exp) (2 ^ p_exp) := fun p_exp z hz1 hz2 ↦ by
    have hz_pos : 0 < z := hc₀.trans_le hz1
    refine ⟨Real.rpow_nonneg hz_pos.le _, ?_⟩
    rcases le_or_gt 0 p_exp with hp | hp
    · exact (Real.rpow_le_rpow hz_pos.le hz2 hp).trans (le_max_right _ _)
    · rw [show p_exp = -(-p_exp) by ring]
      exact (rpow_neg_le_of_bounds hc₀ hz1 (by linarith)).trans (le_max_left _ _)
  refine holderBoundOn_of_1d_bounds (g := fun y s ↦ (u y s) ^ q) hr hβ0 hβ1 hMq_nn
    (fun y hy s hs ↦ ?_) (fun y hy s hs ↦ ?_)
    (fun y hy s hs ↦ ?_) (fun y hy s hs ↦ ?_) (fun y hy s hs ↦ ?_)
  · have hpos : 0 < u y s := hc₀.trans_le (hu_bd y hy s hs).1
    have hu_sp :=
      ((contDiffAt_space (hu_cd y hy s hs)).differentiableAt (by simp)).hasDerivAt
    exact ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hpos.ne')).comp y hu_sp).differentiableAt
  · have hpos : 0 < u y s := hc₀.trans_le (hu_bd y hy s hs).1
    have hu_tm :=
      ((contDiffAt_time (hu_cd y hy s hs)).differentiableAt (by simp)).hasDerivAt
    exact ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hpos.ne')).comp s hu_tm).differentiableAt
  · obtain ⟨hlo, hhi, _, _⟩ := hu_bd y hy s hs
    obtain ⟨h0, hle⟩ := hrpow_bd q (u y s) hlo hhi
    rw [abs_of_nonneg h0]; exact hle.trans (le_max_left _ _)
  · obtain ⟨hlo, hhi, hdx, _⟩ := hu_bd y hy s hs
    have hpos : 0 < u y s := hc₀.trans_le hlo
    have hu_sp :=
      ((contDiffAt_space (hu_cd y hy s hs)).differentiableAt (by simp)).hasDerivAt
    have hd : deriv (fun z ↦ (u z s) ^ q) y =
        q * (u y s) ^ (q - 1) * deriv (fun z ↦ u z s) y := by
      simpa only [Function.comp_def] using
        ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hpos.ne')).comp y hu_sp).deriv
    rw [hd, abs_mul, abs_mul, abs_of_nonneg (hrpow_bd (q - 1) (u y s) hlo hhi).1]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hrpow_bd (q - 1) (u y s) hlo hhi).2
      (abs_nonneg q)) (hdx.trans (le_max_left M₁ M_t)) (abs_nonneg _)
      (by positivity)).trans (le_max_right _ _)
  · obtain ⟨hlo, hhi, _, hdt⟩ := hu_bd y hy s hs
    have hpos : 0 < u y s := hc₀.trans_le hlo
    have hu_tm :=
      ((contDiffAt_time (hu_cd y hy s hs)).differentiableAt (by simp)).hasDerivAt
    have hd : deriv (fun t ↦ (u y t) ^ q) s = q * (u y s) ^ (q - 1) * deriv (u y) s := by
      simpa only [Function.comp_def] using
        ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hpos.ne')).comp s hu_tm).deriv
    rw [hd, abs_mul, abs_mul, abs_of_nonneg (hrpow_bd (q - 1) (u y s) hlo hhi).1]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hrpow_bd (q - 1) (u y s) hlo hhi).2
      (abs_nonneg q)) (hdt.trans (le_max_right M₁ M_t)) (abs_nonneg _)
      (by positivity)).trans (le_max_right _ _)

/-! ### 3. Differentiated 1D PDEs and modular Schauder steps -/

private lemma deriv_u1_u2_1d_pdes {p r s : ℝ} {u_fn : ℝ → ℝ → ℝ} {b_fn η_fn : ℝ → ℝ}
    (hu_cd : ContDiffAt ℝ ∞ (uncurry u_fn) (r, s))
    (hb_cd : ContDiff ℝ ∞ b_fn)
    (hpde_sp : ∀ᶠ y in 𝓝 r,
      deriv (u_fn y) s = b_fn y * (u_fn y s) ^ p *
        (deriv (deriv (fun z ↦ u_fn z s)) y + u_fn y s - η_fn s))
    (hu_pos : 0 < u_fn r s) :
    let u1 : ℝ → ℝ → ℝ := fun y t ↦ deriv (fun z ↦ u_fn z t) y
    let u2 : ℝ → ℝ → ℝ := fun y t ↦ deriv (deriv (fun z ↦ u_fn z t)) y
    let u3 : ℝ → ℝ → ℝ := fun y t ↦ deriv (fun z ↦ u2 z t) y
    let u4 : ℝ → ℝ → ℝ := fun y t ↦ deriv (fun z ↦ u3 z t) y
    let A0 : ℝ → ℝ := fun y ↦ b_fn y * (u_fn y s) ^ p
    let A1 : ℝ → ℝ := fun y ↦ deriv b_fn y * (u_fn y s) ^ p +
      p * b_fn y * (u_fn y s) ^ (p - 1) * u1 y s
    let A2 : ℝ → ℝ := fun y ↦ deriv (deriv b_fn) y * (u_fn y s) ^ p +
      2 * p * deriv b_fn y * (u_fn y s) ^ (p - 1) * u1 y s +
      p * (p - 1) * b_fn y * (u_fn y s) ^ (p - 2) * (u1 y s) ^ 2 +
      p * b_fn y * (u_fn y s) ^ (p - 1) * u2 y s
    deriv (u1 r) s - A0 r * u3 r s =
      A1 r * (u2 r s + u_fn r s - η_fn s) + A0 r * u1 r s ∧
    deriv (u2 r) s - A0 r * u4 r s =
      2 * A1 r * u3 r s + A2 r * (u2 r s + u_fn r s - η_fn s) +
        2 * A1 r * u1 r s + A0 r * u2 r s := by
  intro u1 u2 u3 u4 A0 A1 A2
  have hu0_5 : ContDiffAt ℝ 5 (fun y ↦ u_fn y s) r := (contDiffAt_space hu_cd).of_le (by simp)
  have hu1_4 : ContDiffAt ℝ 4 (fun y ↦ u1 y s) r := contDiffAt_deriv_1d hu0_5
  have hu2_3 : ContDiffAt ℝ 3 (fun y ↦ u2 y s) r := contDiffAt_deriv_1d hu1_4
  have hu3_2 : ContDiffAt ℝ 2 (fun y ↦ u3 y s) r := contDiffAt_deriv_1d hu2_3
  have hb1 : ContDiff ℝ ∞ (deriv b_fn) := by simpa using hb_cd.iterate_deriv 1
  have hu_at2 : ContDiffAt ℝ 2 (uncurry u_fn) (r, s) := hu_cd.of_le (by simp)
  have hu1_at2 : ContDiffAt ℝ 2 (uncurry u1) (r, s) :=
    contDiffAt_deriv_space (k := 2) (hu_cd.of_le (by simp))
  have hev_all : ∀ᶠ y in 𝓝 r,
      0 < u_fn y s ∧ ContDiffAt ℝ 2 (uncurry u_fn) (y, s) ∧
        DifferentiableAt ℝ (fun z ↦ u_fn z s) y ∧
        DifferentiableAt ℝ (fun z ↦ u1 z s) y ∧
        DifferentiableAt ℝ (fun z ↦ u2 z s) y ∧
        (∀ᶠ z in 𝓝 y, deriv (u_fn z) s = A0 z * (u2 z s + u_fn z s - η_fn s)) :=
    (hu0_5.continuousAt.eventually (lt_mem_nhds hu_pos)).and
      (((continuousAt_id.prodMk continuousAt_const).eventually (hu_at2.eventually (by decide))).and
      (((hu0_5.eventually (by decide)).mono fun _ h ↦ h.differentiableAt (by decide)).and
      (((hu1_4.eventually (by decide)).mono fun _ h ↦ h.differentiableAt (by decide)).and
      (((hu2_3.eventually (by decide)).mono fun _ h ↦ h.differentiableAt (by decide)).and
        hpde_sp.eventually_nhds))))
  have hA0_deriv : ∀ {y}, 0 < u_fn y s → DifferentiableAt ℝ (fun z ↦ u_fn z s) y →
      HasDerivAt A0 (A1 y) y := fun {y} hy_pos hy_u ↦ by
    have hbd := (hb_cd.differentiable (by simp) y).hasDerivAt
    have hrp : HasDerivAt (fun z ↦ (u_fn z s) ^ p)
        (p * (u_fn y s) ^ (p - 1) * deriv (fun z ↦ u_fn z s) y) y := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (p := p) (Or.inl hy_pos.ne')).comp y hy_u.hasDerivAt
    exact (hbd.fun_mul hrp).congr_deriv (by dsimp only [A1, u1]; ring)
  have hrhs1_deriv : ∀ {y}, 0 < u_fn y s →
      DifferentiableAt ℝ (fun z ↦ u_fn z s) y →
      DifferentiableAt ℝ (fun z ↦ u2 z s) y →
      HasDerivAt (fun z ↦ A0 z * (u2 z s + u_fn z s - η_fn s))
        (A1 y * (u2 y s + u_fn y s - η_fn s) + A0 y * (u3 y s + u1 y s)) y :=
    fun {y} hy_pos hy_u hy_u2 ↦ by
      have hf := (hy_u2.hasDerivAt.fun_add hy_u.hasDerivAt).fun_sub (hasDerivAt_const y (η_fn s))
      exact ((hA0_deriv hy_pos hy_u).fun_mul hf).congr_deriv (by dsimp only [u1, u3]; ring)
  have h1_ev : ∀ᶠ y in 𝓝 r,
      deriv (u1 y) s = A1 y * (u2 y s + u_fn y s - η_fn s) + A0 y * (u3 y s + u1 y s) := by
    filter_upwards [hev_all] with y ⟨hy_pos, hy_cd, hy_u, _, hy_u2, hpde_y⟩
    rw [deriv_time_deriv_space_eq hy_cd, Filter.EventuallyEq.deriv_eq hpde_y,
      (hrhs1_deriv hy_pos hy_u hy_u2).deriv]
  have hpart1 : deriv (u1 r) s - A0 r * u3 r s =
      A1 r * (u2 r s + u_fn r s - η_fn s) + A0 r * u1 r s := by
    rw [h1_ev.self_of_nhds]; ring
  have hA1_deriv : HasDerivAt A1 (A2 r) r := by
    have hu_r := (hu0_5.differentiableAt (by decide)).hasDerivAt
    have hu1_r := (hu1_4.differentiableAt (by decide)).hasDerivAt
    have hb_r := (hb_cd.differentiable (by simp) r).hasDerivAt
    have hb1_r := (hb1.differentiable (by simp) r).hasDerivAt
    have hrp_p : HasDerivAt (fun y ↦ (u_fn y s) ^ p)
        (p * (u_fn r s) ^ (p - 1) * deriv (fun y ↦ u_fn y s) r) r := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (p := p) (Or.inl hu_pos.ne')).comp r hu_r
    have hrp_p1 : HasDerivAt (fun y ↦ (u_fn y s) ^ (p - 1))
        ((p - 1) * (u_fn r s) ^ (p - 2) * deriv (fun y ↦ u_fn y s) r) r := by
      simpa only [Function.comp_def, show p - 1 - 1 = p - 2 by ring] using
        (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hu_pos.ne')).comp r hu_r
    have hterm1 := hb1_r.fun_mul hrp_p
    have hterm2 := ((hb_r.const_mul p).fun_mul hrp_p1).fun_mul hu1_r
    refine (hterm1.fun_add hterm2).congr_deriv ?_
    dsimp only [A2, u1, u2]
    ring
  have hsch2 : deriv (u2 r) s = deriv (fun y ↦ deriv (u1 y) s) r :=
    deriv_time_deriv_space_eq hu1_at2
  have hrhs2_deriv : HasDerivAt
      (fun y ↦ A1 y * (u2 y s + u_fn y s - η_fn s) + A0 y * (u3 y s + u1 y s))
      (2 * A1 r * u3 r s + A2 r * (u2 r s + u_fn r s - η_fn s) +
        2 * A1 r * u1 r s + A0 r * u2 r s + A0 r * u4 r s) r := by
    have hu_r := (hu0_5.differentiableAt (by decide)).hasDerivAt
    have hu1_r := (hu1_4.differentiableAt (by decide)).hasDerivAt
    have hu2_r := (hu2_3.differentiableAt (by decide)).hasDerivAt
    have hu3_r := (hu3_2.differentiableAt (by decide)).hasDerivAt
    have hf1 := (hu2_r.fun_add hu_r).fun_sub (hasDerivAt_const r (η_fn s))
    have hf2 := hu3_r.fun_add hu1_r
    have hA0_r := hA0_deriv hu_pos (hu0_5.differentiableAt (by decide))
    exact ((hA1_deriv.fun_mul hf1).fun_add (hA0_r.fun_mul hf2)).congr_deriv
      (by dsimp only [u1, u2, u3, u4]; ring)
  refine ⟨hpart1, ?_⟩
  rw [hsch2, Filter.EventuallyEq.deriv_eq h1_ev, hrhs2_deriv.deriv]; ring

private lemma quasilinear_c2beta_1d {r_q_in r_out p_exp c₀ a_min a_max M_a M₁ M_t : ℝ}
    (hr_q : 0 < r_q_in) (h4r : 4 * r_q_in < r_out) (hp : 2 ≤ p_exp)
    (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 2) (ha_min : 0 < a_min) (ha_le : a_min ≤ a_max)
    (hMa : 0 ≤ M_a) (hM1 : 0 ≤ M₁) (hMt : 0 ≤ M_t)
    {b : ℝ → ℝ} (hb_cd : ContDiff ℝ ∞ b)
    (hb_bd : ∀ r : ℝ, a_min ≤ b r ∧ b r ≤ a_max ∧ |deriv b r| ≤ M_a) :
    ∃ β B₂ : ℝ, 0 < β ∧ β < 1 ∧ 0 ≤ B₂ ∧
      ∀ (u : ℝ → ℝ → ℝ) (η : ℝ → ℝ),
        (∀ y ∈ Icc (-r_out) r_out, ∀ s ∈ Icc (-r_out ^ 2) 0,
          ContDiffAt ℝ ∞ (uncurry u) (y, s)) →
        (∀ s ∈ Icc (-r_out ^ 2) 0, ContDiffAt ℝ ∞ η s) →
        (∀ s ∈ Icc (-r_out ^ 2) 0, |η s| ≤ 1 ∧ |deriv η s| ≤ 1) →
        (∀ y ∈ Icc (-r_out) r_out, ∀ s ∈ Icc (-r_out ^ 2) 0,
          c₀ ≤ u y s ∧ u y s ≤ 2 ∧
            |deriv (fun z ↦ u z s) y| ≤ M₁ ∧ |deriv (u y) s| ≤ M_t) →
        (∀ y ∈ Icc (-r_out) r_out, ∀ s ∈ Icc (-r_out ^ 2) 0,
          deriv (u y) s = b y * (u y s) ^ p_exp *
            (deriv (deriv (fun z ↦ u z s)) y + u y s - η s)) →
        let r₁ : ℝ := (r_q_in + r_out / 4) / 2
        HolderBoundOn β (parCyl (n := 1) r₁) B₂ (fun x s ↦ u (x 0) s) ∧
        HolderBoundOn β (parCyl (n := 1) r₁) B₂
          (fun x s ↦ deriv (fun z ↦ u z s) (x 0)) ∧
        HolderBoundOn β (parCyl (n := 1) r₁) B₂
          (fun x s ↦ deriv (deriv (fun z ↦ u z s)) (x 0)) ∧
        HolderBoundOn β (parCyl (n := 1) r₁) B₂ (fun x s ↦ deriv (u (x 0)) s) := by
  have hr_out_pos : 0 < r_out := by linarith
  have ha_max_pos : 0 < a_max := ha_min.trans_le ha_le
  have hp_pos : 0 < p_exp := by linarith
  let a_ql : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun x z _ ↦ (b (x 0) * (smoothClampBelow (c₀ / 2) z) ^ p_exp) •
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let b_ql : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x z _ ↦ b (x 0) * (smoothClampBelow (c₀ / 2) z) ^ p_exp * z
  have hclamp_cd : ContDiff ℝ ∞ (fun z ↦ (smoothClampBelow (c₀ / 2) z) ^ p_exp) :=
    contDiff_iff_contDiffAt.mpr fun z ↦
      contDiffAt_rpow_of_ne ((contDiff_smoothClampBelow (c₀ / 2)).contDiffAt)
        (by have := smoothClampBelow_ge (half_pos hc₀) z; linarith)
  have hb_comp_cd : ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦ b (q.1 0)) :=
    hb_cd.comp (proj0LM.contDiff.comp contDiff_fst)
  have hcl_comp_cd : ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦
        (smoothClampBelow (c₀ / 2) q.2.1) ^ p_exp) :=
    hclamp_cd.comp (contDiff_fst.comp contDiff_snd)
  have ha_sm : ∀ i j, ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦
        a_ql q.1 q.2.1 q.2.2 i j) := fun i j ↦ by
    fin_cases i; fin_cases j
    simpa [a_ql] using hb_comp_cd.mul hcl_comp_cd
  have hb_sm : ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) ↦
        b_ql q.1 q.2.1 q.2.2) :=
    (hb_comp_cd.mul hcl_comp_cd).mul (contDiff_fst.comp contDiff_snd)
  set lam : ℝ := a_min * c₀ ^ p_exp
  set Lam : ℝ := a_max * 2 ^ p_exp
  have hlam_pos : 0 < lam := mul_pos ha_min (Real.rpow_pos_of_pos hc₀ _)
  have hlam_le : lam ≤ Lam := mul_le_mul ha_le
    (Real.rpow_le_rpow hc₀.le hc₀_le hp_pos.le) (Real.rpow_nonneg hc₀.le _) ha_max_pos.le
  set M_1 : ℝ := max 2 (max M₁ M_t)
  set M_F : ℝ := a_max * 2 ^ p_exp + M_a * 2 ^ p_exp +
    a_max * p_exp * 2 ^ (p_exp - 1) * M₁ +
    a_max * p_exp * 2 ^ (p_exp - 1) * M_t + a_max * 2 ^ p_exp
  have hM1_nn : 0 ≤ M_1 := by positivity
  have hMF_nn : 0 ≤ M_F := by positivity
  obtain ⟨β, _, B₂, hβ0, hβ1, _, hB2_nn, hql⟩ :=
    quasilinear_interior_c2beta Nat.zero_lt_one ha_sm hb_sm hr_q h4r hlam_pos hlam_le
      hM1_nn hMF_nn
  refine ⟨β, B₂, hβ0, hβ1, hB2_nn, fun u η hu_cd hη_cd hη_bd hu_bd hpde ↦ ?_⟩
  set r₁ : ℝ := (r_q_in + r_out / 4) / 2
  have hr1_lt_out : r₁ < r_out := by dsimp [r₁]; linarith
  have hsub_1_out : parCyl (n := 1) r₁ ⊆ parCyl (n := 1) r_out := fun z hz ↦
    ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans hr1_lt_out.le),
      ⟨by nlinarith [hz.2.1, show 0 < r₁ by dsimp [r₁]; linarith], hz.2.2⟩⟩
  let U : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x s ↦ u (x 0) s
  let F : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
    fun x s ↦ -(b (x 0)) * (u (x 0) s) ^ p_exp * η s
  have hU_cd : ∀ z ∈ parCyl (n := 1) r_out, ContDiffAt ℝ ∞ (uncurry U) z := fun z hz ↦
    contDiffAt_comp_proj0 (hu_cd _ (parCyl_fin1_mem_iff.mp hz).1 _ hz.2)
  have hF_diff : ∀ z ∈ parCyl (n := 1) r_out, DifferentiableAt ℝ (uncurry F) z := fun z hz ↦ by
    obtain ⟨hx_m, hs_m⟩ := parCyl_fin1_mem_iff.mp hz
    have hu_pos : 0 < u (z.1 0) z.2 := hc₀.trans_le (hu_bd _ hx_m _ hs_m).1
    have h1 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ -(b (q.1 0))) z :=
      (hb_cd.comp (proj0LM.contDiff.comp contDiff_fst)).neg.contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ (U q.1 q.2) ^ p_exp) z :=
      contDiffAt_rpow_of_ne (hU_cd z hz) hu_pos.ne'
    have h3 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ η q.2) z :=
      (hη_cd _ hs_m).comp z contDiffAt_snd
    exact ((h1.mul h2).mul h3).differentiableAt (by simp)
  have hU_ellip : ∀ z ∈ parCyl (n := 1) r_out,
      IsUniformlyParabolicMatrix lam Lam
        (a_ql z.1 (U z.1 z.2) (gradient (fun y ↦ U y z.2) z.1)) := fun z hz ↦ by
    obtain ⟨hx_m, hs_m⟩ := parCyl_fin1_mem_iff.mp hz
    obtain ⟨hlo, hhi, _, _⟩ := hu_bd _ hx_m _ hs_m
    have hcl_eq : smoothClampBelow (c₀ / 2) (u (z.1 0) z.2) = u (z.1 0) z.2 :=
      smoothClampBelow_eq_of_ge (half_pos hc₀) (by linarith)
    have ha_lo : lam ≤ b (z.1 0) * (u (z.1 0) z.2) ^ p_exp :=
      mul_le_mul (hb_bd (z.1 0)).1 (Real.rpow_le_rpow hc₀.le hlo hp_pos.le)
        (Real.rpow_nonneg hc₀.le _) (ha_min.le.trans (hb_bd _).1)
    have ha_hi : b (z.1 0) * (u (z.1 0) z.2) ^ p_exp ≤ Lam :=
      mul_le_mul (hb_bd (z.1 0)).2.1 (Real.rpow_le_rpow (hc₀.le.trans hlo) hhi hp_pos.le)
        (Real.rpow_nonneg (hc₀.le.trans hlo) _) ha_max_pos.le
    dsimp only [a_ql, U]; rw [hcl_eq]
    exact isUniformlyParabolicMatrix_smul_one hlam_pos ha_lo ha_hi
  have hU_pde : ∀ z ∈ parCyl (n := 1) r_out,
      deriv (U z.1) z.2 =
        (∑ i, ∑ j, a_ql z.1 (U z.1 z.2) (gradient (fun y ↦ U y z.2) z.1) i j *
          hessianMatrix (fun y ↦ U y z.2) z.1 i j) +
        b_ql z.1 (U z.1 z.2) (gradient (fun y ↦ U y z.2) z.1) + F z.1 z.2 := fun z hz ↦ by
    obtain ⟨hx_m, hs_m⟩ := parCyl_fin1_mem_iff.mp hz
    have hcl_eq : smoothClampBelow (c₀ / 2) (u (z.1 0) z.2) = u (z.1 0) z.2 :=
      smoothClampBelow_eq_of_ge (half_pos hc₀) (by linarith [(hu_bd _ hx_m _ hs_m).1])
    have hhes : hessianMatrix (fun y ↦ U y z.2) z.1 0 0 =
        deriv (deriv (fun w ↦ u w z.2)) (z.1 0) :=
      hessianMatrix_comp_proj0 ((contDiffAt_space (hu_cd _ hx_m _ hs_m)).of_le (by simp))
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      a_ql, b_ql, F, U, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    rw [hcl_eq, hhes, hpde _ hx_m _ hs_m]; ring
  have hU_bd : ∀ z ∈ parCyl (n := 1) r_out,
      |U z.1 z.2| ≤ M_1 ∧ ‖gradient (fun y ↦ U y z.2) z.1‖ ≤ M_1 ∧
        |deriv (U z.1) z.2| ≤ M_1 := fun z hz ↦ by
    obtain ⟨hx_m, hs_m⟩ := parCyl_fin1_mem_iff.mp hz
    obtain ⟨hlo, hhi, hdx, hdt⟩ := hu_bd _ hx_m _ hs_m
    have hdiff_sp : DifferentiableAt ℝ (fun r ↦ u r z.2) (z.1 0) :=
      (contDiffAt_space (hu_cd _ hx_m _ hs_m)).differentiableAt (by simp)
    refine ⟨(by rw [abs_of_pos (hc₀.trans_le hlo)]; exact hhi.trans (le_max_left _ _)),
      ?_, hdt.trans ((le_max_right M₁ M_t).trans (le_max_right _ _))⟩
    rw [norm_gradient_comp_proj0 hdiff_sp]
    exact hdx.trans ((le_max_left M₁ M_t).trans (le_max_right _ _))
  have hF_bd : ∀ z ∈ parCyl (n := 1) r_out,
      |F z.1 z.2| ≤ M_F ∧ ‖fderiv ℝ (uncurry F) z‖ ≤ M_F := fun z hz ↦ by
    obtain ⟨hx_m, hs_m⟩ := parCyl_fin1_mem_iff.mp hz
    obtain ⟨hlo, hhi, hdx, hdt⟩ := hu_bd _ hx_m _ hs_m
    have hu_pos : 0 < u (z.1 0) z.2 := hc₀.trans_le hlo
    have hpow_p : (u (z.1 0) z.2) ^ p_exp ≤ 2 ^ p_exp :=
      Real.rpow_le_rpow hu_pos.le hhi hp_pos.le
    have hpow_p1 : (u (z.1 0) z.2) ^ (p_exp - 1) ≤ 2 ^ (p_exp - 1) :=
      Real.rpow_le_rpow hu_pos.le hhi (by linarith)
    have hb_z := hb_bd (z.1 0)
    have hη_z := hη_bd z.2 hs_m
    have hF_val : |F z.1 z.2| ≤ a_max * 2 ^ p_exp := by
      dsimp only [F]
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (ha_min.trans_le hb_z.1),
        abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
      exact (mul_le_mul (mul_le_mul hb_z.2.1 hpow_p (Real.rpow_nonneg hu_pos.le _)
        ha_max_pos.le) hη_z.1 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hu_sp_d := ((contDiffAt_space (hu_cd _ hx_m _ hs_m)).differentiableAt (by simp)).hasDerivAt
    have hu_tm_d := ((contDiffAt_time (hu_cd _ hx_m _ hs_m)).differentiableAt (by simp)).hasDerivAt
    have hF_sp_at : HasDerivAt (fun r ↦ -(b r) * (u r z.2) ^ p_exp * η z.2)
        ((-(deriv b (z.1 0)) * (u (z.1 0) z.2) ^ p_exp + -(b (z.1 0)) *
          (p_exp * (u (z.1 0) z.2) ^ (p_exp - 1) * deriv (fun w ↦ u w z.2) (z.1 0))) *
          η z.2) (z.1 0) := by
      have h1 : HasDerivAt (fun r ↦ -(b r)) (-(deriv b (z.1 0))) (z.1 0) :=
        (hb_cd.differentiable (by simp) (z.1 0)).hasDerivAt.neg
      have h2 : HasDerivAt (fun r ↦ (u r z.2) ^ p_exp)
          (p_exp * (u (z.1 0) z.2) ^ (p_exp - 1) *
            deriv (fun w ↦ u w z.2) (z.1 0)) (z.1 0) := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_rpow_const (p := p_exp) (Or.inl hu_pos.ne')).comp (z.1 0) hu_sp_d
      exact ((h1.fun_mul h2).mul_const (η z.2)).congr_deriv (by ring)
    have hF_sp_norm : ‖fderiv ℝ (fun y ↦ F y z.2) z.1‖ ≤
        M_a * 2 ^ p_exp + a_max * p_exp * 2 ^ (p_exp - 1) * M₁ := by
      change ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦
        -(b (y 0)) * (u (y 0) z.2) ^ p_exp * η z.2) z.1‖ ≤ _
      rw [norm_fderiv_comp_proj0 hF_sp_at.differentiableAt, hF_sp_at.deriv, abs_mul]
      have h_in : |-(deriv b (z.1 0)) * (u (z.1 0) z.2) ^ p_exp + -(b (z.1 0)) *
          (p_exp * (u (z.1 0) z.2) ^ (p_exp - 1) * deriv (fun w ↦ u w z.2) (z.1 0))| ≤
          M_a * 2 ^ p_exp + a_max * p_exp * 2 ^ (p_exp - 1) * M₁ := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
          exact mul_le_mul hb_z.2.2 hpow_p (Real.rpow_nonneg hu_pos.le _) hMa
        · rw [abs_mul, abs_neg, abs_of_pos (ha_min.trans_le hb_z.1), abs_mul, abs_mul,
            abs_of_pos hp_pos, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
          have hmul : b (z.1 0) * (p_exp * (u (z.1 0) z.2) ^ (p_exp - 1) *
              |deriv (fun w ↦ u w z.2) (z.1 0)|) ≤ a_max * (p_exp * 2 ^ (p_exp - 1) * M₁) :=
            mul_le_mul hb_z.2.1 (mul_le_mul (mul_le_mul_of_nonneg_left hpow_p1 hp_pos.le)
              hdx (abs_nonneg _) (by positivity)) (by positivity) ha_max_pos.le
          exact hmul.trans_eq (by ring)
      exact (mul_le_mul h_in hη_z.1 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hF_tm_at : HasDerivAt (F z.1)
        (-(b (z.1 0)) * ((p_exp * (u (z.1 0) z.2) ^ (p_exp - 1) * deriv (u (z.1 0)) z.2) *
          η z.2 + (u (z.1 0) z.2) ^ p_exp * deriv η z.2)) z.2 := by
      have h2 : HasDerivAt (fun s ↦ (u (z.1 0) s) ^ p_exp)
          (p_exp * (u (z.1 0) z.2) ^ (p_exp - 1) * deriv (u (z.1 0)) z.2) z.2 := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_rpow_const (p := p_exp) (Or.inl hu_pos.ne')).comp z.2 hu_tm_d
      have h3 := ((hη_cd z.2 hs_m).differentiableAt (by simp)).hasDerivAt
      simpa only [F, mul_assoc] using (h2.fun_mul h3).const_mul (-(b (z.1 0)))
    have hF_tm_norm : |deriv (F z.1) z.2| ≤
        a_max * p_exp * 2 ^ (p_exp - 1) * M_t + a_max * 2 ^ p_exp := by
      rw [hF_tm_at.deriv, abs_mul, abs_neg, abs_of_pos (ha_min.trans_le hb_z.1)]
      have h_in : |p_exp * (u (z.1 0) z.2) ^ (p_exp - 1) * deriv (u (z.1 0)) z.2 * η z.2 +
          (u (z.1 0) z.2) ^ p_exp * deriv η z.2| ≤
          p_exp * 2 ^ (p_exp - 1) * M_t + 2 ^ p_exp := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp_pos,
            abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
          exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpow_p1 hp_pos.le) hdt
            (abs_nonneg _) (by positivity)) hη_z.1 (abs_nonneg _) (by positivity)).trans_eq
            (mul_one _)
        · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
          exact (mul_le_mul hpow_p hη_z.2 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      exact (mul_le_mul hb_z.2.1 h_in (abs_nonneg _) ha_max_pos.le).trans_eq (by ring)
    have hF_le : a_max * 2 ^ p_exp ≤ M_F := by
      dsimp only [M_F]
      have : 0 ≤ M_a * 2 ^ p_exp + a_max * p_exp * 2 ^ (p_exp - 1) * M₁ +
          a_max * p_exp * 2 ^ (p_exp - 1) * M_t + a_max * 2 ^ p_exp := by positivity
      linarith
    refine ⟨hF_val.trans hF_le, (norm_fderiv_uncurry_fin1_le (hF_diff z hz)).trans ?_⟩
    dsimp only [M_F]
    have : 0 ≤ a_max * 2 ^ p_exp := by positivity
    linarith [hF_sp_norm, hF_tm_norm]
  have hql_res := (hql U F (fun z hz ↦ (hU_cd z hz).of_le (by simp)) hF_diff hU_ellip hU_pde
    hU_bd hF_bd).2
  refine ⟨hql_res [] (by simp only [qbPWeight_nil]; norm_num), ?_, ?_, ?_⟩
  · refine (hql_res [some 0]
        (by simp only [parWeight_cons_some, qbPWeight_nil]; norm_num)).congr fun z hz ↦ ?_
    rw [parDeriv_cons, qbPDeriv_nil]
    exact parDeriv1_some_comp_proj0
      ((hu_cd _ (parCyl_fin1_mem_iff.mp (hsub_1_out hz)).1 _
        (hsub_1_out hz).2).differentiableAt (by simp))
  · refine (hql_res [some 0, some 0]
        (by simp only [parWeight_cons_some, qbPWeight_nil]; norm_num)).congr fun z hz ↦ ?_
    obtain ⟨hx_m, hs_m⟩ := parCyl_fin1_mem_iff.mp (hsub_1_out hz)
    rw [parDeriv_some_some_eq_hessian ((hU_cd _ (hsub_1_out hz)).of_le (by simp)) 0 0]
    exact hessianMatrix_comp_proj0 ((contDiffAt_space (hu_cd _ hx_m _ hs_m)).of_le (by simp))
  · refine (hql_res [none]
        (by simp only [parWeight_cons_none, qbPWeight_nil]; norm_num)).congr fun z hz ↦ ?_
    rw [parDeriv_cons, qbPDeriv_nil,
      parDeriv1_none_eq_deriv ((hU_cd _ (hsub_1_out hz)).differentiableAt (by simp))]

private lemma schauder_step_1d_box {β r_sm r_big lam Lam M_A0 M₀ M_f C_S : ℝ}
    (hr_sm : 0 < r_sm) (hβ0 : 0 < β) (hβ1 : β < 1) (_hCS : 0 < C_S)
    (hM0 : 0 ≤ M₀) (hMf : 0 ≤ M_f)
    {A0 f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hw_cd : ∀ z ∈ parCyl (n := 1) r_big, ContDiffAt ℝ 3 (fun p ↦ w p.1 p.2) (z.1 0, z.2))
    (hA0_ellip : ∀ z ∈ parCyl (n := 1) r_big, ∀ ξ : EuclideanSpace ℝ (Fin 1),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A0 z.1 z.2 * ξ i * ξ j ∧
        ∑ i, ∑ j, A0 z.1 z.2 * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2)
    (hA0_h : HolderBoundOn β (parCyl (n := 1) r_big) M_A0 A0)
    (h0_h : HolderBoundOn β (parCyl (n := 1) r_big) M_A0 (fun _ _ ↦ 0))
    (hf_h : HolderBoundOn β (parCyl (n := 1) r_big) M_f f)
    (hw_bd : ∀ z ∈ parCyl (n := 1) r_big, |w (z.1 0) z.2| ≤ M₀)
    (hw_pde : ∀ z ∈ parCyl (n := 1) r_big,
      deriv (w (z.1 0)) z.2 - A0 z.1 z.2 * deriv (deriv (fun y ↦ w y z.2)) (z.1 0) = f z.1 z.2)
    (hsch : ∀ {a : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
        {b : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
        {c f u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ} {M₀ M_f H_f : ℝ},
        0 ≤ M₀ → 0 ≤ M_f → 0 ≤ H_f →
        (∀ z ∈ parCyl (n := 1) r_big, ContDiffAt ℝ 3 (uncurry u) z) →
        (∀ z ∈ parCyl (n := 1) r_big, ∀ ξ : EuclideanSpace ℝ (Fin 1),
          lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a i j z.1 z.2 * ξ i * ξ j ∧
            ∑ i, ∑ j, a i j z.1 z.2 * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ i j, HolderBoundOn β (parCyl (n := 1) r_big) M_A0 (a i j)) →
        (∀ i, HolderBoundOn β (parCyl (n := 1) r_big) M_A0 (b i)) →
        HolderBoundOn β (parCyl (n := 1) r_big) M_A0 c →
        (∀ z ∈ parCyl (n := 1) r_big,
          deriv (u z.1) z.2 -
            ((∑ i, ∑ j, a i j z.1 z.2 * fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
             (∑ i, b i z.1 z.2 * fderiv ℝ (fun y ↦ u y z.2) z.1 (EuclideanSpace.single i 1)) +
             c z.1 z.2 * u z.1 z.2) = f z.1 z.2) →
        (∀ z ∈ parCyl (n := 1) r_big, |u z.1 z.2| ≤ M₀) →
        (∀ z ∈ parCyl (n := 1) r_big, |f z.1 z.2| ≤ M_f) →
        (∀ z₁ ∈ parCyl (n := 1) r_big, ∀ z₂ ∈ parCyl (n := 1) r_big,
          |f z₁.1 z₁.2 - f z₂.1 z₂.2| ≤ H_f * parabolicDist z₁ z₂ ^ β) →
        let B := C_S * (M₀ + M_f + H_f)
        (∀ z ∈ parCyl (n := 1) r_sm, ‖fderiv ℝ (fun y ↦ u y z.2) z.1‖ ≤ B) ∧
        (∀ z ∈ parCyl (n := 1) r_sm, ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1‖ ≤ B) ∧
        (∀ z ∈ parCyl (n := 1) r_sm, |deriv (u z.1) z.2| ≤ B) ∧
        (∀ z₁ ∈ parCyl (n := 1) r_sm, ∀ z₂ ∈ parCyl (n := 1) r_sm,
          ‖fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 - fderiv ℝ (fun y ↦ u y z₂.2) z₂.1‖ ≤
            B * parabolicDist z₁ z₂ ^ β) ∧
        (∀ z₁ ∈ parCyl (n := 1) r_sm, ∀ z₂ ∈ parCyl (n := 1) r_sm,
          ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
            fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤
            B * parabolicDist z₁ z₂ ^ β) ∧
        (∀ z₁ ∈ parCyl (n := 1) r_sm, ∀ z₂ ∈ parCyl (n := 1) r_sm,
          |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤ B * parabolicDist z₁ z₂ ^ β))
    (hr_le : r_sm ≤ r_big) :
    let B_S := max M₀ (C_S * (M₀ + M_f + M_f))
    let K_sm := 1 + (3 * r_sm) ^ (1 - β) + (3 * r_sm) ^ (2 - β)
    HolderBoundOn β (parCyl (n := 1) r_sm) (B_S * K_sm) (fun x s ↦ w (x 0) s) ∧
    HolderBoundOn β (parCyl (n := 1) r_sm) (B_S * K_sm)
      (fun x s ↦ deriv (fun y ↦ w y s) (x 0)) ∧
    HolderBoundOn β (parCyl (n := 1) r_sm) (B_S * K_sm)
      (fun x s ↦ deriv (deriv (fun y ↦ w y s)) (x 0)) ∧
    HolderBoundOn β (parCyl (n := 1) r_sm) (B_S * K_sm) (fun x s ↦ deriv (w (x 0)) s) := by
  intro B_S K_sm
  let W : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x s ↦ w (x 0) s
  have hW_cd : ∀ z ∈ parCyl (n := 1) r_big, ContDiffAt ℝ 3 (uncurry W) z := fun z hz ↦
    contDiffAt_comp_proj0 (hw_cd z hz)
  have hW_pde : ∀ z ∈ parCyl (n := 1) r_big,
      deriv (W z.1) z.2 -
        ((∑ i, ∑ j, A0 z.1 z.2 * fderiv ℝ (fderiv ℝ (fun y ↦ W y z.2)) z.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
         (∑ i, (0 : ℝ) * fderiv ℝ (fun y ↦ W y z.2) z.1 (EuclideanSpace.single i 1)) +
         0 * W z.1 z.2) = f z.1 z.2 := fun z hz ↦ by
    have hhes : fderiv ℝ (fderiv ℝ (fun y ↦ W y z.2)) z.1
        (EuclideanSpace.single (0 : Fin 1) 1) (EuclideanSpace.single (0 : Fin 1) 1) =
        deriv (deriv (fun y ↦ w y z.2)) (z.1 0) := by
      rw [← hessianMatrix_apply]
      exact hessianMatrix_comp_proj0 ((contDiffAt_space (hw_cd z hz)).of_le (by norm_num))
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, zero_mul, add_zero,
      hhes]
    exact hw_pde z hz
  have hres := hsch (a := fun _ _ ↦ A0) (b := fun _ _ _ ↦ 0) (c := fun _ _ ↦ 0)
    hM0 hMf hMf hW_cd hA0_ellip (fun _ _ ↦ hA0_h) (fun _ ↦ h0_h) h0_h hW_pde hw_bd
    (fun z hz ↦ hf_h.2.1 z hz) (fun z₁ h1 z₂ h2 ↦ hf_h.2.2 z₁ h1 z₂ h2)
  have hsub : parCyl (n := 1) r_sm ⊆ parCyl (n := 1) r_big := fun z hz ↦
    ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans hr_le),
      ⟨by nlinarith [hz.2.1], hz.2.2⟩⟩
  have hBS_nn : 0 ≤ B_S := le_max_of_le_left hM0
  have hB1 : M₀ ≤ B_S := le_max_left _ _
  have hB2 : C_S * (M₀ + M_f + M_f) ≤ B_S := le_max_right _ _
  have h_all := holderBoundOn_weight_le_two_of_schauder hr_sm hβ0.le hβ1.le hBS_nn
    Subset.rfl (convex_closedBall _ _)
    (fun z hz ↦ (hW_cd z (hsub hz)).of_le (by norm_num))
    (fun z hz ↦ (hw_bd z (hsub hz)).trans hB1)
    (fun z hz ↦ (hres.1 z hz).trans hB2)
    (fun z hz ↦ (hres.2.1 z hz).trans hB2)
    (fun z hz ↦ (hres.2.2.1 z hz).trans hB2)
    (fun z₁ h1 z₂ h2 ↦ (hres.2.2.2.1 z₁ h1 z₂ h2).trans
      (mul_le_mul_of_nonneg_right hB2 (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
    (fun z₁ h1 z₂ h2 ↦ (hres.2.2.2.2.1 z₁ h1 z₂ h2).trans
      (mul_le_mul_of_nonneg_right hB2 (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
    (fun z₁ h1 z₂ h2 ↦ (hres.2.2.2.2.2 z₁ h1 z₂ h2).trans
      (mul_le_mul_of_nonneg_right hB2 (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
  refine ⟨h_all [] (by simp only [qbPWeight_nil]; norm_num), ?_, ?_, ?_⟩
  · refine (h_all [some 0]
        (by simp only [parWeight_cons_some, qbPWeight_nil]; norm_num)).congr fun z hz ↦ ?_
    rw [parDeriv_cons, qbPDeriv_nil]
    exact parDeriv1_some_comp_proj0 ((hw_cd z (hsub hz)).differentiableAt (by simp))
  · refine (h_all [some 0, some 0]
        (by simp only [parWeight_cons_some, qbPWeight_nil]; norm_num)).congr fun z hz ↦ ?_
    rw [parDeriv_some_some_eq_hessian ((hW_cd z (hsub hz)).of_le (by norm_num)) 0 0]
    exact hessianMatrix_comp_proj0 ((contDiffAt_space (hw_cd z (hsub hz))).of_le (by norm_num))
  · refine (h_all [none]
        (by simp only [parWeight_cons_none, qbPWeight_nil]; norm_num)).congr fun z hz ↦ ?_
    rw [parDeriv_cons, qbPDeriv_nil,
      parDeriv1_none_eq_deriv ((hW_cd z (hsub hz)).differentiableAt (by simp))]

private lemma schauder_coeffs_holder_1d
    {r₁ r_out p_exp c₀ a_min a_max M_a M_a2 M₁ M_t β B₂ : ℝ}
    (hr1_pos : 0 < r₁) (hr1_lt : r₁ < r_out) (_hp : 2 ≤ p_exp)
    (hc₀ : 0 < c₀) (ha_min : 0 < a_min) (ha_le : a_min ≤ a_max)
    (hMa : 0 ≤ M_a) (hMa2 : 0 ≤ M_a2) (hM1 : 0 ≤ M₁) (hMt : 0 ≤ M_t)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hB2_nn : 0 ≤ B₂)
    {b : ℝ → ℝ} (hb_cd : ContDiff ℝ ∞ b)
    (hb_bd : ∀ r : ℝ,
      a_min ≤ b r ∧ b r ≤ a_max ∧ |deriv b r| ≤ M_a ∧ |deriv (deriv b) r| ≤ M_a2) :
    ∃ M_η M_A0 M_A1 M_A2 : ℝ,
      0 ≤ M_η ∧ 0 ≤ M_A0 ∧ 0 ≤ M_A1 ∧ 0 ≤ M_A2 ∧
      ∀ (u : ℝ → ℝ → ℝ) (η : ℝ → ℝ),
        (∀ y ∈ Icc (-r_out) r_out, ∀ s ∈ Icc (-r_out ^ 2) 0,
          ContDiffAt ℝ ∞ (uncurry u) (y, s)) →
        (∀ s ∈ Icc (-r_out ^ 2) 0, ContDiffAt ℝ ∞ η s) →
        (∀ s ∈ Icc (-r_out ^ 2) 0, |η s| ≤ 1 ∧ |deriv η s| ≤ 1) →
        (∀ y ∈ Icc (-r_out) r_out, ∀ s ∈ Icc (-r_out ^ 2) 0,
          c₀ ≤ u y s ∧ u y s ≤ 2 ∧
            |deriv (fun z ↦ u z s) y| ≤ M₁ ∧ |deriv (u y) s| ≤ M_t) →
        HolderBoundOn β (parCyl (n := 1) r₁) B₂
          (fun x s ↦ deriv (fun z ↦ u z s) (x 0)) →
        HolderBoundOn β (parCyl (n := 1) r₁) B₂
          (fun x s ↦ deriv (deriv (fun z ↦ u z s)) (x 0)) →
        HolderBoundOn β (parCyl (n := 1) r₁) M_η (fun _ s ↦ η s) ∧
        HolderBoundOn β (parCyl (n := 1) r₁) M_A0 (fun x s ↦ b (x 0) * (u (x 0) s) ^ p_exp) ∧
        HolderBoundOn β (parCyl (n := 1) r₁) M_A1 (fun x s ↦
          deriv b (x 0) * (u (x 0) s) ^ p_exp +
            p_exp * b (x 0) * (u (x 0) s) ^ (p_exp - 1) *
              deriv (fun z ↦ u z s) (x 0)) ∧
        HolderBoundOn β (parCyl (n := 1) r₁) M_A2 (fun x s ↦
          deriv (deriv b) (x 0) * (u (x 0) s) ^ p_exp +
            2 * p_exp * deriv b (x 0) * (u (x 0) s) ^ (p_exp - 1) *
              deriv (fun z ↦ u z s) (x 0) +
            p_exp * (p_exp - 1) * b (x 0) * (u (x 0) s) ^ (p_exp - 2) *
              (deriv (fun z ↦ u z s) (x 0)) ^ 2 +
            p_exp * b (x 0) * (u (x 0) s) ^ (p_exp - 1) *
              deriv (deriv (fun z ↦ u z s)) (x 0)) := by
  have hr_out_pos : 0 < r_out := hr1_pos.trans hr1_lt
  have ha_max_pos : 0 < a_max := ha_min.trans_le ha_le
  have hb1_cd : ContDiff ℝ ∞ (deriv b) := by simpa using hb_cd.iterate_deriv 1
  have hb2_cd : ContDiff ℝ ∞ (deriv (deriv b)) := by simpa using hb1_cd.iterate_deriv 1
  have hb3_cont : Continuous (fun r ↦ |deriv (deriv (deriv b)) r|) :=
    (by simpa using hb2_cd.iterate_deriv 1 :
      ContDiff ℝ ∞ (deriv (deriv (deriv b)))).continuous.abs
  obtain ⟨r_m3, _, hmax_b3⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : -r_out ≤ r_out)) hb3_cont.continuousOn
  set M_a3 : ℝ := |deriv (deriv (deriv b)) r_m3|
  have hMa3_nn : 0 ≤ M_a3 := abs_nonneg _
  obtain ⟨K_out, hKout_eq⟩ : ∃ x : ℝ,
      x = 1 + (3 * r_out) ^ (1 - β) + (3 * r_out) ^ (2 - β) := ⟨_, rfl⟩
  have hKout_nn : 0 ≤ K_out := by
    rw [hKout_eq]
    have h1 : 0 ≤ (3 * r_out) ^ (1 - β) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ (3 * r_out) ^ (2 - β) := Real.rpow_nonneg (by positivity) _
    linarith
  obtain ⟨rpBd, hrpBd_eq⟩ : ∃ f : ℝ → ℝ, f = fun q ↦
      max (max (c₀ ^ q) (2 ^ q)) (|q| * max (c₀ ^ (q - 1)) (2 ^ (q - 1)) * max M₁ M_t) *
        K_out := ⟨_, rfl⟩
  have hrpBd_nn : ∀ q, 0 ≤ rpBd q := fun q ↦ by rw [hrpBd_eq]; positivity
  obtain ⟨M_b0, hMb0_eq⟩ : ∃ x : ℝ, x = max a_max M_a * K_out := ⟨_, rfl⟩
  obtain ⟨M_b1, hMb1_eq⟩ : ∃ x : ℝ, x = max M_a M_a2 * K_out := ⟨_, rfl⟩
  obtain ⟨M_b2, hMb2_eq⟩ : ∃ x : ℝ, x = max M_a2 M_a3 * K_out := ⟨_, rfl⟩
  have hMb0_nn : 0 ≤ M_b0 := by rw [hMb0_eq]; positivity
  have hMb1_nn : 0 ≤ M_b1 := by rw [hMb1_eq]; positivity
  have hMb2_nn : 0 ≤ M_b2 := by rw [hMb2_eq]; positivity
  let M_η : ℝ := 1 * K_out
  let M_A0 : ℝ := 2 * M_b0 * rpBd p_exp
  let M_A1 : ℝ := 2 * M_b1 * rpBd p_exp +
    2 * (2 * (|p_exp| * M_b0) * rpBd (p_exp - 1)) * B₂
  let M_A2 : ℝ := 2 * M_b2 * rpBd p_exp +
    2 * (2 * (|2 * p_exp| * M_b1) * rpBd (p_exp - 1)) * B₂ +
    2 * (2 * (|p_exp * (p_exp - 1)| * M_b0) * rpBd (p_exp - 2)) * (2 * B₂ * B₂) +
    2 * (2 * (|p_exp| * M_b0) * rpBd (p_exp - 1)) * B₂
  have hMη_nn : 0 ≤ M_η := by dsimp only [M_η]; positivity
  have hrp0 := hrpBd_nn p_exp
  have hrp1 := hrpBd_nn (p_exp - 1)
  have hrp2 := hrpBd_nn (p_exp - 2)
  have hMA0_nn : 0 ≤ M_A0 := by dsimp only [M_A0]; positivity
  have hMA1_nn : 0 ≤ M_A1 := by dsimp only [M_A1]; positivity
  have hMA2_nn : 0 ≤ M_A2 := by dsimp only [M_A2]; positivity
  refine ⟨M_η, M_A0, M_A1, M_A2, hMη_nn, hMA0_nn, hMA1_nn, hMA2_nn,
    fun u η hu_cd hη_cd hη_bd hu_bd hZ_h hY_h ↦ ?_⟩
  have hsub_1_out : parCyl (n := 1) r₁ ⊆ parCyl (n := 1) r_out := fun z hz ↦
    ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans hr1_lt.le),
      ⟨by nlinarith [hz.2.1], hz.2.2⟩⟩
  have hη_h : HolderBoundOn β (parCyl (n := 1) r₁) M_η (fun _ s ↦ η s) := by
    refine HolderBoundOn.mono ?_ hsub_1_out le_rfl
    dsimp only [M_η]
    rw [hKout_eq]
    exact holderBoundOn_of_1d_bounds (g := fun _ s ↦ η s) hr_out_pos hβ0.le hβ1.le zero_le_one
      (fun _ _ _ _ ↦ differentiableAt_const _)
      (fun _ _ s hs ↦ (hη_cd s hs).differentiableAt (by simp))
      (fun _ _ s hs ↦ (hη_bd s hs).1) (fun _ _ _ _ ↦ by simp)
      (fun _ _ s hs ↦ (hη_bd s hs).2)
  have hb0_h : HolderBoundOn β (parCyl (n := 1) r₁) M_b0 (fun x _ ↦ b (x 0)) := by
    refine HolderBoundOn.mono ?_ hsub_1_out le_rfl
    rw [hMb0_eq, hKout_eq]
    exact holderBoundOn_of_1d_bounds hr_out_pos hβ0.le hβ1.le (by positivity)
      (fun y _ _ _ ↦ hb_cd.differentiable (by simp) y)
      (fun _ _ _ _ ↦ differentiableAt_const _)
      (fun y _ _ _ ↦ by
        rw [abs_of_pos (ha_min.trans_le (hb_bd y).1)]
        exact (hb_bd y).2.1.trans (le_max_left _ _))
      (fun y _ _ _ ↦ (hb_bd y).2.2.1.trans (le_max_right _ _))
      (fun _ _ _ _ ↦ by simp only [deriv_const, abs_zero]; positivity)
  have hb1_h : HolderBoundOn β (parCyl (n := 1) r₁) M_b1 (fun x _ ↦ deriv b (x 0)) := by
    refine HolderBoundOn.mono ?_ hsub_1_out le_rfl
    rw [hMb1_eq, hKout_eq]
    exact holderBoundOn_of_1d_bounds hr_out_pos hβ0.le hβ1.le (by positivity)
      (fun y _ _ _ ↦ hb1_cd.differentiable (by simp) y)
      (fun _ _ _ _ ↦ differentiableAt_const _)
      (fun y _ _ _ ↦ (hb_bd y).2.2.1.trans (le_max_left _ _))
      (fun y _ _ _ ↦ (hb_bd y).2.2.2.trans (le_max_right _ _))
      (fun _ _ _ _ ↦ by simp only [deriv_const, abs_zero]; positivity)
  have hb2_h : HolderBoundOn β (parCyl (n := 1) r₁) M_b2
      (fun x _ ↦ deriv (deriv b) (x 0)) := by
    refine HolderBoundOn.mono ?_ hsub_1_out le_rfl
    rw [hMb2_eq, hKout_eq]
    exact holderBoundOn_of_1d_bounds hr_out_pos hβ0.le hβ1.le (by positivity)
      (fun y _ _ _ ↦ hb2_cd.differentiable (by simp) y)
      (fun _ _ _ _ ↦ differentiableAt_const _)
      (fun y _ _ _ ↦ (hb_bd y).2.2.2.trans (le_max_left _ _))
      (fun y hy _ _ ↦ (hmax_b3 hy).trans (le_max_right _ _))
      (fun _ _ _ _ ↦ by simp only [deriv_const, abs_zero]; positivity)
  have hrp_h : ∀ q : ℝ, HolderBoundOn β (parCyl (n := 1) r₁) (rpBd q)
      (fun x s ↦ (u (x 0) s) ^ q) := fun q ↦ by
    refine HolderBoundOn.mono ?_ hsub_1_out le_rfl
    rw [hrpBd_eq, hKout_eq]
    exact holderBoundOn_rpow_of_bounds hr_out_pos hβ0.le hβ1.le hc₀ hM1 hMt hu_cd hu_bd q
  have hA0_h : HolderBoundOn β (parCyl (n := 1) r₁) M_A0
      (fun x s ↦ b (x 0) * (u (x 0) s) ^ p_exp) :=
    hb0_h.mul (hrp_h p_exp)
  have hA1_h : HolderBoundOn β (parCyl (n := 1) r₁) M_A1 (fun x s ↦
      deriv b (x 0) * (u (x 0) s) ^ p_exp +
        p_exp * b (x 0) * (u (x 0) s) ^ (p_exp - 1) * deriv (fun z ↦ u z s) (x 0)) := by
    have h1 := hb1_h.mul (hrp_h p_exp)
    have h2 := ((holderBoundOn_const_mul (c := p_exp) hb0_h).mul (hrp_h (p_exp - 1))).mul hZ_h
    exact h1.add h2
  have hA2_h : HolderBoundOn β (parCyl (n := 1) r₁) M_A2 (fun x s ↦
      deriv (deriv b) (x 0) * (u (x 0) s) ^ p_exp +
        2 * p_exp * deriv b (x 0) * (u (x 0) s) ^ (p_exp - 1) *
          deriv (fun z ↦ u z s) (x 0) +
        p_exp * (p_exp - 1) * b (x 0) * (u (x 0) s) ^ (p_exp - 2) *
          (deriv (fun z ↦ u z s) (x 0)) ^ 2 +
        p_exp * b (x 0) * (u (x 0) s) ^ (p_exp - 1) *
          deriv (deriv (fun z ↦ u z s)) (x 0)) := by
    have h1 := hb2_h.mul (hrp_h p_exp)
    have h2 := ((holderBoundOn_const_mul (c := 2 * p_exp) hb1_h).mul
      (hrp_h (p_exp - 1))).mul hZ_h
    have h3 := ((holderBoundOn_const_mul (c := p_exp * (p_exp - 1)) hb0_h).mul
      (hrp_h (p_exp - 2))).mul (hZ_h.mul hZ_h)
    have h4 := ((holderBoundOn_const_mul (c := p_exp) hb0_h).mul
      (hrp_h (p_exp - 1))).mul hY_h
    exact (((h1.add h2).add h3).add h4).congr fun z _ ↦ by dsimp only; ring
  exact ⟨hη_h, hA0_h, hA1_h, hA2_h⟩

theorem schauder_bootstrap_1d {r_in p_exp c₀ a_min a_max M_a M_a2 M₁ M_t : ℝ}
    (hr_in : 0 < r_in) (hp : 2 ≤ p_exp) (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 2)
    (ha_min : 0 < a_min) (ha_le : a_min ≤ a_max)
    (hMa : 0 ≤ M_a) (hMa2 : 0 ≤ M_a2) (hM1 : 0 ≤ M₁) (hMt : 0 ≤ M_t)
    {b : ℝ → ℝ} (hb_cd : ContDiff ℝ ∞ b)
    (hb_bd : ∀ r : ℝ,
      a_min ≤ b r ∧ b r ≤ a_max ∧ |deriv b r| ≤ M_a ∧ |deriv (deriv b) r| ≤ M_a2) :
    ∃ β C_B : ℝ, 0 < β ∧ β < 1 ∧ 0 < C_B ∧
      ∀ (u : ℝ → ℝ → ℝ) (η : ℝ → ℝ),
        (∀ y ∈ Icc (-(6 * r_in)) (6 * r_in), ∀ s ∈ Icc (-(6 * r_in) ^ 2) 0,
          ContDiffAt ℝ ∞ (uncurry u) (y, s)) →
        (∀ s ∈ Icc (-(6 * r_in) ^ 2) 0, ContDiffAt ℝ ∞ η s) →
        (∀ s ∈ Icc (-(6 * r_in) ^ 2) 0, |η s| ≤ 1 ∧ |deriv η s| ≤ 1) →
        (∀ y ∈ Icc (-(6 * r_in)) (6 * r_in), ∀ s ∈ Icc (-(6 * r_in) ^ 2) 0,
          c₀ ≤ u y s ∧ u y s ≤ 2 ∧
            |deriv (fun z ↦ u z s) y| ≤ M₁ ∧ |deriv (u y) s| ≤ M_t) →
        (∀ y ∈ Icc (-(6 * r_in)) (6 * r_in), ∀ s ∈ Icc (-(6 * r_in) ^ 2) 0,
          deriv (u y) s = b y * (u y s) ^ p_exp *
            (deriv (deriv (fun z ↦ u z s)) y + u y s - η s)) →
        HolderBoundOn β (parCyl (n := 1) r_in) C_B (fun x s ↦ u (x 0) s) ∧
        HolderBoundOn β (parCyl (n := 1) r_in) C_B
          (fun x s ↦ deriv (fun z ↦ u z s) (x 0)) ∧
        HolderBoundOn β (parCyl (n := 1) r_in) C_B
          (fun x s ↦ deriv (deriv (fun z ↦ u z s)) (x 0)) ∧
        HolderBoundOn β (parCyl (n := 1) r_in) C_B
          (fun x s ↦ deriv (u (x 0)) s) ∧
        HolderBoundOn β (parCyl (n := 1) r_in) C_B
          (fun x s ↦ deriv (fun t ↦ deriv (fun z ↦ u z t) (x 0)) s) ∧
        HolderBoundOn β (parCyl (n := 1) r_in) C_B
          (fun x s ↦ deriv (fun t ↦ deriv (deriv (fun z ↦ u z t)) (x 0)) s) ∧
        HolderBoundOn β (parCyl (n := 1) r_in) C_B
          (fun x s ↦ deriv (fun y ↦ deriv (deriv (fun z ↦ u z s)) y) (x 0)) ∧
        HolderBoundOn β (parCyl (n := 1) r_in) C_B
          (fun x s ↦ deriv (deriv (fun y ↦ deriv (deriv (fun z ↦ u z s)) y)) (x 0)) := by
  set r_out : ℝ := 6 * r_in
  set r_q_in : ℝ := 5 * r_in / 4
  set r₁ : ℝ := (r_q_in + r_out / 4) / 2
  set r₂ : ℝ := (r_in + r₁) / 2
  have hr_q_in_pos : 0 < r_q_in := by dsimp [r_q_in]; linarith
  have h4rq : 4 * r_q_in < r_out := by dsimp [r_q_in, r_out]; linarith
  have hr_in_r2 : r_in < r₂ := by dsimp [r₂, r₁, r_q_in, r_out]; linarith
  have hr2_r1 : r₂ < r₁ := by dsimp [r₂, r₁, r_q_in, r_out]; linarith
  have hr1_lt_out : r₁ < r_out := by dsimp [r₁, r_q_in, r_out]; linarith
  have hr2_pos : 0 < r₂ := hr_in.trans hr_in_r2
  have hr1_pos : 0 < r₁ := hr2_pos.trans hr2_r1
  have ha_max_pos : 0 < a_max := ha_min.trans_le ha_le
  have hp_pos : 0 < p_exp := by linarith
  obtain ⟨β, B₂, hβ0, hβ1, hB2_nn, hql_step⟩ :=
    quasilinear_c2beta_1d hr_q_in_pos h4rq hp hc₀ hc₀_le ha_min ha_le hMa hM1 hMt hb_cd
      fun r ↦ ⟨(hb_bd r).1, (hb_bd r).2.1, (hb_bd r).2.2.1⟩
  obtain ⟨M_η, M_A0, M_A1, M_A2, hMη_nn, hMA0_nn, hMA1_nn, hMA2_nn, hcoeffs⟩ :=
    schauder_coeffs_holder_1d hr1_pos hr1_lt_out hp hc₀ ha_min ha_le hMa hMa2 hM1 hMt
      hβ0 hβ1 hB2_nn hb_cd hb_bd
  let β_nn : ℝ≥0 := ⟨β, hβ0.le⟩
  have hβ_pos : 0 < β_nn := by exact_mod_cast hβ0
  have hβ_lt1 : β_nn < 1 := by exact_mod_cast hβ1
  set lam : ℝ := a_min * c₀ ^ p_exp
  set Lam : ℝ := a_max * 2 ^ p_exp
  have hlam_pos : 0 < lam := mul_pos ha_min (Real.rpow_pos_of_pos hc₀ _)
  have hlam_le : lam ≤ Lam := mul_le_mul ha_le
    (Real.rpow_le_rpow hc₀.le hc₀_le hp_pos.le) (Real.rpow_nonneg hc₀.le _) ha_max_pos.le
  obtain ⟨C_S1, hCS1_pos, hsch1⟩ :=
    linear_schauder_interior_radii (n := 1) hβ_pos hβ_lt1 hr2_pos hr2_r1 hlam_pos hlam_le hMA0_nn
  obtain ⟨M_f1, hMf1_eq⟩ : ∃ x : ℝ,
      x = 2 * M_A1 * (B₂ + B₂ + M_η) + 2 * M_A0 * B₂ := ⟨_, rfl⟩
  have hMf1_nn : 0 ≤ M_f1 := by rw [hMf1_eq]; positivity
  obtain ⟨B_Z, hBZ_eq⟩ : ∃ x : ℝ,
      x = max B₂ (C_S1 * (B₂ + M_f1 + M_f1)) *
        (1 + (3 * r₂) ^ (1 - β) + (3 * r₂) ^ (2 - β)) := ⟨_, rfl⟩
  have hBZ_nn : 0 ≤ B_Z := by
    rw [hBZ_eq]
    have h1 : 0 ≤ (3 * r₂) ^ (1 - β) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ (3 * r₂) ^ (2 - β) := Real.rpow_nonneg (by positivity) _
    exact mul_nonneg (le_max_of_le_left hB2_nn) (by linarith)
  obtain ⟨C_S2, hCS2_pos, hsch2⟩ :=
    linear_schauder_interior_radii (n := 1) hβ_pos hβ_lt1 hr_in hr_in_r2 hlam_pos hlam_le hMA0_nn
  obtain ⟨M_f2, hMf2_eq⟩ : ∃ x : ℝ,
      x = 2 * (2 * M_A1) * B_Z + 2 * M_A2 * (B₂ + B₂ + M_η) +
        2 * (2 * M_A1) * B₂ + 2 * M_A0 * B₂ := ⟨_, rfl⟩
  have hMf2_nn : 0 ≤ M_f2 := by rw [hMf2_eq]; positivity
  obtain ⟨B_Y, hBY_eq⟩ : ∃ x : ℝ,
      x = max B₂ (C_S2 * (B₂ + M_f2 + M_f2)) *
        (1 + (3 * r_in) ^ (1 - β) + (3 * r_in) ^ (2 - β)) := ⟨_, rfl⟩
  obtain ⟨C_B, hCB_eq⟩ : ∃ x : ℝ, x = max 1 (max B₂ (max B_Z B_Y)) := ⟨_, rfl⟩
  have hCB_pos : 0 < C_B := by rw [hCB_eq]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨β, C_B, hβ0, hβ1, hCB_pos, fun u η hu_cd hη_cd hη_bd hu_bd hpde ↦ ?_⟩
  obtain ⟨hU_h, hZ_h, hY_h, hUt_h⟩ := hql_step u η hu_cd hη_cd hη_bd hu_bd hpde
  obtain ⟨hη_h, hA0_h, hA1_h, hA2_h⟩ := hcoeffs u η hu_cd hη_cd hη_bd hu_bd hZ_h hY_h
  have hsub_in_2 : parCyl (n := 1) r_in ⊆ parCyl (n := 1) r₂ := fun z hz ↦
    ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans hr_in_r2.le),
      ⟨by nlinarith [hz.2.1], hz.2.2⟩⟩
  have hsub_2_1 : parCyl (n := 1) r₂ ⊆ parCyl (n := 1) r₁ := fun z hz ↦
    ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans hr2_r1.le),
      ⟨by nlinarith [hz.2.1], hz.2.2⟩⟩
  have hsub_1_out : parCyl (n := 1) r₁ ⊆ parCyl (n := 1) r_out := fun z hz ↦
    ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans hr1_lt_out.le),
      ⟨by nlinarith [hz.2.1], hz.2.2⟩⟩
  let u1 : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ u z s) y
  let u2 : ℝ → ℝ → ℝ := fun y s ↦ deriv (deriv (fun z ↦ u z s)) y
  let u3 : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ u2 z s) y
  let U : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x s ↦ u (x 0) s
  let Z : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x s ↦ u1 (x 0) s
  let Y : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x s ↦ u2 (x 0) s
  let A0_2d : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x s ↦ b (x 0) * (u (x 0) s) ^ p_exp
  let A1_2d : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x s ↦
    deriv b (x 0) * (u (x 0) s) ^ p_exp +
      p_exp * b (x 0) * (u (x 0) s) ^ (p_exp - 1) * Z x s
  let A2_2d : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x s ↦
    deriv (deriv b) (x 0) * (u (x 0) s) ^ p_exp +
      2 * p_exp * deriv b (x 0) * (u (x 0) s) ^ (p_exp - 1) * Z x s +
      p_exp * (p_exp - 1) * b (x 0) * (u (x 0) s) ^ (p_exp - 2) * (Z x s) ^ 2 +
      p_exp * b (x 0) * (u (x 0) s) ^ (p_exp - 1) * Y x s
  let f₁ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
    fun x s ↦ A1_2d x s * (Y x s + U x s - η s) + A0_2d x s * Z x s
  have hf1_h : HolderBoundOn β (parCyl (n := 1) r₁) M_f1 f₁ := by
    rw [hMf1_eq]
    exact (hA1_h.mul ((hY_h.add hU_h).sub hη_h)).add (hA0_h.mul hZ_h)
  have hA0_ellip : ∀ {r_c : ℝ}, parCyl (n := 1) r_c ⊆ parCyl (n := 1) r_out →
      ∀ z ∈ parCyl (n := 1) r_c, ∀ ξ : EuclideanSpace ℝ (Fin 1),
        lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A0_2d z.1 z.2 * ξ i * ξ j ∧
          ∑ i, ∑ j, A0_2d z.1 z.2 * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2 := fun hsub z hz ξ ↦ by
    obtain ⟨hx_m, hs_m⟩ := parCyl_fin1_mem_iff.mp (hsub hz)
    obtain ⟨hlo, hhi, _, _⟩ := hu_bd _ hx_m _ hs_m
    have hA_lo : lam ≤ A0_2d z.1 z.2 := mul_le_mul (hb_bd (z.1 0)).1
      (Real.rpow_le_rpow hc₀.le hlo hp_pos.le) (Real.rpow_nonneg hc₀.le _)
      (ha_min.le.trans (hb_bd (z.1 0)).1)
    have hA_hi : A0_2d z.1 z.2 ≤ Lam := mul_le_mul (hb_bd (z.1 0)).2.1
      (Real.rpow_le_rpow (hc₀.le.trans hlo) hhi hp_pos.le)
      (Real.rpow_nonneg (hc₀.le.trans hlo) _) ha_max_pos.le
    have hnorm : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 := by rw [norm_fin_one, sq_abs]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hnorm]
    rw [show A0_2d z.1 z.2 * ξ 0 * ξ 0 = A0_2d z.1 z.2 * (ξ 0) ^ 2 by ring]
    exact ⟨mul_le_mul_of_nonneg_right hA_lo (sq_nonneg _),
      mul_le_mul_of_nonneg_right hA_hi (sq_nonneg _)⟩
  have hpde_at : ∀ z ∈ parCyl (n := 1) r₁,
      let r := z.1 0; let s := z.2
      deriv (u1 r) s - A0_2d z.1 s * deriv (deriv (fun w ↦ u1 w s)) r = f₁ z.1 s ∧
      deriv (u2 r) s - A0_2d z.1 s * deriv (deriv (fun w ↦ u2 w s)) r =
        2 * A1_2d z.1 s * u3 r s + A2_2d z.1 s * (u2 r s + u r s - η s) +
          2 * A1_2d z.1 s * u1 r s + A0_2d z.1 s * u2 r s := fun z hz ↦ by
    obtain ⟨hx_m, _⟩ := parCyl_fin1_mem_iff.mp hz
    have hs_out : z.2 ∈ Icc (-r_out ^ 2) 0 := (hsub_1_out hz).2
    have hx_ioo : z.1 0 ∈ Ioo (-r_out) r_out :=
      ⟨by linarith [hx_m.1, hr1_lt_out], by linarith [hx_m.2, hr1_lt_out]⟩
    have hpde_sp : ∀ᶠ y in 𝓝 (z.1 0), deriv (u y) z.2 =
        b y * (u y z.2) ^ p_exp * (deriv (deriv (fun w ↦ u w z.2)) y + u y z.2 - η z.2) := by
      filter_upwards [Ioo_mem_nhds hx_ioo.1 hx_ioo.2] with y hy
      exact hpde y (Ioo_subset_Icc_self hy) z.2 hs_out
    have hu_pos : 0 < u (z.1 0) z.2 :=
      hc₀.trans_le (hu_bd _ (Ioo_subset_Icc_self hx_ioo) _ hs_out).1
    simpa [A0_2d, A1_2d, A2_2d, f₁, U, Z, Y, u1, u2, u3] using
      deriv_u1_u2_1d_pdes (hu_cd _ (Ioo_subset_Icc_self hx_ioo) _ hs_out) hb_cd hpde_sp hu_pos
  have hu1_cd : ∀ z ∈ parCyl (n := 1) r₁,
      ContDiffAt ℝ 3 (fun p : ℝ × ℝ ↦ u1 p.1 p.2) (z.1 0, z.2) := fun z hz ↦
    contDiffAt_deriv_space (k := 3)
      ((hu_cd _ (parCyl_fin1_mem_iff.mp (hsub_1_out hz)).1 _ (hsub_1_out hz).2).of_le (by simp))
  have h0_1 : HolderBoundOn β (parCyl (n := 1) r₁) M_A0 (fun _ _ ↦ 0) :=
    (HolderBoundOn.zero β _).mono Subset.rfl hMA0_nn
  obtain ⟨_, _, hU3_h, hZt_h⟩ := schauder_step_1d_box hr2_pos hβ0 hβ1 hCS1_pos hB2_nn hMf1_nn
    hu1_cd (hA0_ellip hsub_1_out) hA0_h h0_1 hf1_h (fun z hz ↦ hZ_h.2.1 z hz)
    (fun z hz ↦ (hpde_at z hz).1) hsch1 hr2_r1.le
  rw [← hBZ_eq] at hU3_h hZt_h
  let f₂ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x s ↦
    2 * A1_2d x s * u3 (x 0) s + A2_2d x s * (Y x s + U x s - η s) +
      2 * A1_2d x s * Z x s + A0_2d x s * Y x s
  have hf2_h : HolderBoundOn β (parCyl (n := 1) r₂) M_f2 f₂ := by
    rw [hMf2_eq]
    have h2A1 : HolderBoundOn β (parCyl (n := 1) r₂) (2 * M_A1)
        (fun x s ↦ 2 * A1_2d x s) :=
      (holderBoundOn_const_mul (c := 2) (hA1_h.mono hsub_2_1 le_rfl)).mono
        Subset.rfl (by rw [abs_of_pos two_pos])
    have h21 := h2A1.mul hU3_h
    have h22 := (hA2_h.mono hsub_2_1 le_rfl).mul
      (((hY_h.add hU_h).sub hη_h).mono hsub_2_1 le_rfl)
    have h23 := h2A1.mul (hZ_h.mono hsub_2_1 le_rfl)
    have h24 := (hA0_h.mono hsub_2_1 le_rfl).mul (hY_h.mono hsub_2_1 le_rfl)
    exact ((h21.add h22).add h23).add h24
  have hu2_cd : ∀ z ∈ parCyl (n := 1) r₂,
      ContDiffAt ℝ 3 (fun p : ℝ × ℝ ↦ u2 p.1 p.2) (z.1 0, z.2) := fun z hz ↦
    (contDiffAt_iteratedDeriv_space 2
      (hu_cd _ (parCyl_fin1_mem_iff.mp (hsub_1_out (hsub_2_1 hz))).1 _
        (hsub_1_out (hsub_2_1 hz)).2)
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
        dsimp only [u2, uncurry]
        simp only [iteratedDeriv_succ, iteratedDeriv_zero])).of_le (by simp)
  have h0_2 : HolderBoundOn β (parCyl (n := 1) r₂) M_A0 (fun _ _ ↦ 0) :=
    (HolderBoundOn.zero β _).mono Subset.rfl hMA0_nn
  obtain ⟨_, hU3_in_h, hU4_in_h, hYt_h⟩ :=
    schauder_step_1d_box hr_in hβ0 hβ1 hCS2_pos hB2_nn hMf2_nn
    hu2_cd (hA0_ellip (hsub_2_1.trans hsub_1_out)) (hA0_h.mono hsub_2_1 le_rfl) h0_2 hf2_h
    (fun z hz ↦ hY_h.2.1 z (hsub_2_1 hz)) (fun z hz ↦ (hpde_at z (hsub_2_1 hz)).2) hsch2
    hr_in_r2.le
  rw [← hBY_eq] at hU3_in_h hU4_in_h hYt_h
  have hB2_le : B₂ ≤ C_B := by
    rw [hCB_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hBZ_le : B_Z ≤ C_B := by
    rw [hCB_eq]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hBY_le : B_Y ≤ C_B := by
    rw [hCB_eq]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  exact ⟨hU_h.mono (hsub_in_2.trans hsub_2_1) hB2_le,
    hZ_h.mono (hsub_in_2.trans hsub_2_1) hB2_le,
    hY_h.mono (hsub_in_2.trans hsub_2_1) hB2_le,
    hUt_h.mono (hsub_in_2.trans hsub_2_1) hB2_le,
    hZt_h.mono hsub_in_2 hBZ_le,
    hYt_h.mono Subset.rfl hBY_le,
    hU3_in_h.mono Subset.rfl hBY_le,
    hU4_in_h.mono Subset.rfl hBY_le⟩

end Papers.arxiv_2610_35064

end
