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

public import Papers.arxiv_2610_35064.GlobalEstimates
public import PaperLib.Analysis.NonlinearParabolicRegularity.HigherOrderSchauder

import PaperLib.Analysis.NonlinearParabolicRegularity.QuasilinearC2Beta
import Papers.arxiv_2610_35064.ParabolicCalculus
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Higher-Order Parabolic Schauder Bounds for Global Anisotropic Gage Flows

Interior one-dimensional parabolic Schauder bootstrap for global smooth locally convex solutions
of the generalized anisotropic Gage area-preserving flow on `ℝ × [0, ∞)` (`Proposition 5.1`,
`\label{prop:global}` of Ye–Wang, `arXiv:2610.35064`), establishing uniform time-independent
bounds on all spatial derivatives `∂_θ^k v(θ, t)` whenever `L_σ(∞) > 0`.

## Main declarations

* `Papers.«arxiv-2610.35064».GlobalAnisotropicGageFlow.exists_iteratedDeriv_v_bound`: uniform
  global bounds on all spatial derivatives `∂_θ^k v(θ, t)` (`Proposition 5.1`).

## Source correspondence

* Source: `Type-II_Singularitiy_under_Anisotropic_Gage_flow.tex`
  (`arXiv:2610.35064`), Section 5.1 (`Proposition 5.1`, `\label{prop:global}`, lines 920–1054).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_35064

open Filter Function MeasureTheory Metric Set Topology TauCeti.PDE
open scoped ContDiff Interval NNReal Real

namespace GlobalAnisotropicGageFlow

variable {m : ℕ} {a : Anisotropy m} {α : ℝ} (gflow : GlobalAnisotropicGageFlow m a α)

/-! ### 1. One-dimensional `parCyl` bridges and higher-order spatial derivative bounds -/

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

private lemma contDiffAt_comp_proj0 {g : ℝ → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 1)} {s : ℝ}
    {k : WithTop ℕ∞} (hg : ContDiffAt ℝ k (uncurry g) (x 0, s)) :
    ContDiffAt ℝ k (uncurry fun y t ↦ g (y 0) t) (x, s) :=
  hg.comp (x, s) ((proj0LM.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffAt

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
  have hnorm_proj : ‖proj0LM‖ = 1 := le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul, Real.norm_eq_abs, proj0LM_apply, norm_fin_one])
    (by
      have h1 := ContinuousLinearMap.le_opNorm proj0LM (EuclideanSpace.single (0 : Fin 1) 1)
      have hsingle : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
        rw [norm_fin_one]; simp
      simpa [proj0LM_apply, hsingle] using h1)
  rw [fderiv_comp_proj0 hf, norm_smul, Real.norm_eq_abs, hnorm_proj, mul_one]

private lemma hessianMatrix_comp_proj0 {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hf : ContDiffAt ℝ 2 f (x 0)) :
    hessianMatrix (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0)) x 0 0 =
      deriv (deriv f) (x 0) := by
  have hev : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (z 0)) y) =ᶠ[𝓝 x]
      fun y ↦ deriv f (y 0) • proj0LM := by
    filter_upwards [proj0LM.continuous.continuousAt.eventually
      ((hf.eventually (by decide)).mono fun r hr ↦ hr.differentiableAt (by decide))] with y hy
    exact fderiv_comp_proj0 hy
  have hd_diff : DifferentiableAt ℝ (deriv f) (x 0) :=
    (contDiffAt_deriv_1d (k := 1) (by simpa using hf)).differentiableAt one_ne_zero
  have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ deriv f (y 0))
      (deriv (deriv f) (x 0) • proj0LM) x := by
    simpa [Function.comp_def] using hd_diff.hasDerivAt.comp_hasFDerivAt x proj0LM.hasFDerivAt
  rw [hessianMatrix_apply, hev.fderiv_eq, (hinner.smul_const proj0LM).fderiv]
  simp [proj0LM_apply]

private lemma parDeriv1_some_comp_proj0 {g : ℝ → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 1)} {s : ℝ}
    (hg : DifferentiableAt ℝ (uncurry g) (x 0, s)) :
    parDeriv1 (some (0 : Fin 1)) (fun y t ↦ g (y 0) t) x s = deriv (fun r ↦ g r s) (x 0) := by
  have hG : DifferentiableAt ℝ (uncurry fun y : EuclideanSpace ℝ (Fin 1) ↦ fun t ↦ g (y 0) t)
      (x, s) := by
    change DifferentiableAt ℝ
      (uncurry g ∘ fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ ((proj0LM ∘ Prod.fst) p, p.2)) (x, s)
    exact hg.comp (x, s)
      ((proj0LM.differentiableAt.comp (x, s) differentiableAt_fst).prodMk differentiableAt_snd)
  have hf : DifferentiableAt ℝ (fun r ↦ g r s) (x 0) := by
    change DifferentiableAt ℝ (uncurry g ∘ fun r : ℝ ↦ (id r, s)) (x 0)
    exact hg.comp (x 0) (differentiableAt_id.prodMk (differentiableAt_const s))
  rw [parDeriv1_some_eq_fderiv hG 0, fderiv_comp_proj0 hf]
  simp [proj0LM_apply]

private lemma holderBoundOn_const_mul {β c M : ℝ} {S : Set (EuclideanSpace ℝ (Fin 1) × ℝ)}
    {g : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ} (hg : HolderBoundOn β S M g) :
    HolderBoundOn β S (|c| * M) (fun x s ↦ c * g x s) :=
  ⟨mul_nonneg (abs_nonneg c) hg.1, fun z hz ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg.2.1 z hz) (abs_nonneg c),
    fun z₁ h1 z₂ h2 ↦ by
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hg.2.2 z₁ h1 z₂ h2) (abs_nonneg c)⟩

private lemma parCyl_sub_of_le {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    parCyl (n := 1) r₁ ⊆ parCyl (n := 1) r₂ := fun z hz ↦
  ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans hr),
    ⟨by nlinarith [hz.2.1, norm_nonneg z.1, mem_closedBall_zero_iff.mp hz.1], hz.2.2⟩⟩

private lemma holderBoundOn_1d_of_bounds {r M₀ : ℝ} (hr : 0 < r) (hM₀ : 0 ≤ M₀)
    (g : ℝ → ℝ → ℝ)
    (hdx : ∀ z ∈ parCyl (n := 1) r, DifferentiableAt ℝ (fun y ↦ g y z.2) (z.1 0))
    (hdt : ∀ z ∈ parCyl (n := 1) r, DifferentiableAt ℝ (fun s ↦ g (z.1 0) s) z.2)
    (h0 : ∀ z ∈ parCyl (n := 1) r, |g (z.1 0) z.2| ≤ M₀)
    (h1 : ∀ z ∈ parCyl (n := 1) r, |deriv (fun y ↦ g y z.2) (z.1 0)| ≤ M₀)
    (h2 : ∀ z ∈ parCyl (n := 1) r, |deriv (g (z.1 0)) z.2| ≤ M₀) :
    HolderBoundOn (1 / 2 : ℝ) (parCyl (n := 1) r)
      (M₀ * (1 + (3 * r) ^ (1 - (1 / 2 : ℝ)) + (3 * r) ^ (2 - (1 / 2 : ℝ))))
      (fun x s ↦ g (x 0) s) :=
  holderBoundOn_of_grad_dt_bound (n := 1) hr (by norm_num) (by norm_num) hM₀ Subset.rfl
    (convex_closedBall _ _)
    (fun z hz ↦ by
      change DifferentiableAt ℝ ((fun r ↦ g r z.2) ∘ proj0LM) z.1
      exact ((hdx z hz).hasDerivAt.comp_hasFDerivAt z.1 proj0LM.hasFDerivAt).differentiableAt)
    hdt h0 (fun z hz ↦ by
      rw [norm_fderiv_comp_proj0 (hdx z hz)]; exact h1 z hz)
    h2

private lemma holderBoundOn_iteratedDeriv_inv_φ (hm : 0 < m) {r : ℝ} (hr : 0 < r) (l : ℕ) :
    ∃ M_l : ℝ, 0 ≤ M_l ∧ ∀ θ₀ : ℝ,
      HolderBoundOn (1 / 2 : ℝ) (parCyl (n := 1) r) M_l
        (fun x _ ↦ iteratedDeriv l (fun y ↦ α / a.φ y) (θ₀ + x 0)) := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_iteratedDeriv_inv_φ_bound (a := a) (α := α) hm l
  obtain ⟨M₁, _, hM₁⟩ := exists_iteratedDeriv_inv_φ_bound (a := a) (α := α) hm (l + 1)
  set M_base : ℝ := max M₀ M₁
  have hM_nn : 0 ≤ M_base := hM₀_nn.trans (le_max_left _ _)
  have h1 : 0 ≤ (3 * r) ^ (1 - (1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  have h2 : 0 ≤ (3 * r) ^ (2 - (1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hsm : ContDiff ℝ ∞ (iteratedDeriv l (fun y ↦ α / a.φ y)) := by
    have hb : ContDiff ℝ ∞ (fun y ↦ α / a.φ y) :=
      contDiff_const.div a.φ_smooth fun y ↦ (a.φ_pos y).ne'
    simp_rw [iteratedDeriv_eq_iterate]; exact hb.iterate_deriv l
  refine ⟨M_base * (1 + (3 * r) ^ (1 - (1 / 2 : ℝ)) + (3 * r) ^ (2 - (1 / 2 : ℝ))),
    mul_nonneg hM_nn (by linarith), fun θ₀ ↦ holderBoundOn_1d_of_bounds hr hM_nn
      (fun y _ ↦ iteratedDeriv l (fun w ↦ α / a.φ w) (θ₀ + y))
      (fun z _ ↦ (hsm.differentiable (by simp) _).comp (z.1 0) (differentiableAt_id.const_add θ₀))
      (fun _ _ ↦ differentiableAt_const _)
      (fun z _ ↦ (hM₀ (θ₀ + z.1 0)).trans (le_max_left _ _))
      (fun z _ ↦ by
        have hc := ((hsm.differentiable (by simp) _).hasDerivAt.comp (z.1 0)
          (by simpa using (hasDerivAt_id (z.1 0)).const_add θ₀)).deriv
        rw [show deriv (fun y ↦ iteratedDeriv l (fun w ↦ α / a.φ w) (θ₀ + y)) (z.1 0) =
            iteratedDeriv (l + 1) (fun w ↦ α / a.φ w) (θ₀ + z.1 0) by
          rw [iteratedDeriv_succ]; simpa [Function.comp_def] using hc]
        exact (hM₁ (θ₀ + z.1 0)).trans (le_max_right _ _))
      (fun _ _ ↦ by simpa only [deriv_const, abs_zero] using hM_nn)⟩

private lemma holderBoundOn_iteratedDeriv_A {r c_v C_v B : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hcv : 0 < c_v) (hB : 0 ≤ B)
    (hv_bd : ∀ θ : ℝ, ∀ t ∈ Ici 0, c_v ≤ gflow.v θ t ∧ gflow.v θ t ≤ C_v)
    (k j : ℕ) (hjk : j ≤ k) :
    ∃ M_Aj : ℝ, 0 ≤ M_Aj ∧
      ∀ θ₀ t₀ : ℝ, 2 ≤ t₀ →
        (∀ i ≤ k, HolderBoundOn (1 / 2 : ℝ) (parCyl (n := 1) r) B
          (fun x s ↦ iteratedDeriv i (fun y ↦ gflow.v y (t₀ + s)) (θ₀ + x 0))) →
        HolderBoundOn (1 / 2 : ℝ) (parCyl (n := 1) r) M_Aj
          (fun x s ↦ iteratedDeriv j
            (fun y ↦ (α / a.φ y) * (gflow.v y (t₀ + s)) ^ gflow.p) (θ₀ + x 0)) := by
  choose M_φ hMφ_nn hMφ using fun l : Fin (j + 1) ↦
    holderBoundOn_iteratedDeriv_inv_φ (a := a) (α := α) gflow.hm hr l.1
  choose M_vp hMvp_nn hMvp using fun l : Fin (j + 1) ↦
    gflow.holderBoundOn_v_rpow_of_bounds (r := r) (β := 1 / 2) (C_v := C_v) hcv hB
      gflow.p (j - l.1)
  let C_t : Fin (j + 1) → ℝ := fun l ↦ 2 * ((j.choose l.1 : ℝ) * M_φ l) * M_vp l
  refine ⟨∑ l : Fin (j + 1), C_t l, Finset.sum_nonneg fun l _ ↦ by
    dsimp only [C_t]; have := hMφ_nn l; have := hMvp_nn l; positivity, fun θ₀ t₀ ht₀ hv_h ↦ ?_⟩
  have hsum : HolderBoundOn (1 / 2 : ℝ) (parCyl (n := 1) r) (∑ l : Fin (j + 1), C_t l)
      (fun x s ↦ ∑ l : Fin (j + 1), (j.choose l.1 : ℝ) *
        iteratedDeriv l.1 (fun y ↦ α / a.φ y) (θ₀ + x 0) *
        iteratedDeriv (j - l.1) (fun y ↦ (gflow.v y (t₀ + s)) ^ gflow.p) (θ₀ + x 0)) := by
    refine HolderBoundOn.finset_sum Finset.univ C_t _ fun l _ ↦ ?_
    have h1 : HolderBoundOn (1 / 2 : ℝ) (parCyl (n := 1) r) ((j.choose l.1 : ℝ) * M_φ l)
        (fun x s ↦ (j.choose l.1 : ℝ) * iteratedDeriv l.1 (fun y ↦ α / a.φ y) (θ₀ + x 0)) := by
      simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (j.choose l.1))] using
        holderBoundOn_const_mul (c := (j.choose l.1 : ℝ)) (hMφ l θ₀)
    exact h1.mul (hMvp l θ₀ t₀ (by nlinarith) (fun i hi ↦ hv_h i (by omega))
      fun x s hz ↦ hv_bd (θ₀ + x 0) (t₀ + s) (by change 0 ≤ t₀ + s; nlinarith [hz.2.1]))
  refine hsum.congr fun z hz ↦ ?_
  have hs_nn : t₀ + z.2 ∈ Ici 0 := by change 0 ≤ t₀ + z.2; nlinarith [hz.2.1]
  let f₁ : ℝ → ℝ := fun y ↦ α / a.φ y
  let f₂ : ℝ → ℝ := fun y ↦ (gflow.v y (t₀ + z.2)) ^ gflow.p
  have hf₁ : ContDiffAt ℝ j f₁ (θ₀ + z.1 0) :=
    ((contDiff_const.div a.φ_smooth fun y ↦ (a.φ_pos y).ne').contDiffAt).of_le
      (by simp : (↑j : WithTop ℕ∞) ≤ ∞)
  have hf₂ : ContDiffAt ℝ j f₂ (θ₀ + z.1 0) :=
    (contDiffAt_rpow_of_ne (gflow.v_slice_smooth hs_nn).contDiffAt
      (gflow.v_pos _ _ hs_nn).ne').of_le (by simp : (↑j : WithTop ℕ∞) ≤ ∞)
  have hleib := iteratedDeriv_fun_mul hf₁ hf₂
  rw [← Fin.sum_univ_eq_sum_range] at hleib; exact hleib.symm

private lemma holderBoundOn_lam_cyl {r Λ M_lam' : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hΛ : 0 ≤ Λ)
    (hlam_bd : ∀ t ∈ Ici 0, |gflow.lam t| ≤ Λ)
    (hlam'_bd : ∀ t ∈ Ioi 0, |deriv gflow.lam t| ≤ M_lam') :
    ∃ M_lam : ℝ, 0 ≤ M_lam ∧ ∀ t₀ : ℝ, 2 ≤ t₀ →
      HolderBoundOn (1 / 2 : ℝ) (parCyl (n := 1) r) M_lam (fun _ s ↦ gflow.lam (t₀ + s)) := by
  set M₀ : ℝ := max Λ M_lam'
  have hM0_nn : 0 ≤ M₀ := hΛ.trans (le_max_left _ _)
  have h1 : 0 ≤ (3 * r) ^ (1 - (1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  have h2 : 0 ≤ (3 * r) ^ (2 - (1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  refine ⟨M₀ * (1 + (3 * r) ^ (1 - (1 / 2 : ℝ)) + (3 * r) ^ (2 - (1 / 2 : ℝ))),
    mul_nonneg hM0_nn (by linarith), fun t₀ ht₀ ↦ holderBoundOn_1d_of_bounds hr hM0_nn
      (fun _ s ↦ gflow.lam (t₀ + s)) (fun _ _ ↦ differentiableAt_const _)
      (fun z hz ↦ by
        have hs_pos : t₀ + z.2 ∈ Ioi 0 := by change 0 < t₀ + z.2; nlinarith [hz.2.1]
        exact ((gflow.contDiffOn_lam_Ioi.contDiffAt (Ioi_mem_nhds hs_pos)).differentiableAt
          (by simp)).comp z.2 (differentiableAt_id.const_add t₀))
      (fun z hz ↦ (hlam_bd (t₀ + z.2) (by change 0 ≤ t₀ + z.2; nlinarith [hz.2.1])).trans
        (le_max_left _ _))
      (fun _ _ ↦ by simpa only [deriv_const, abs_zero] using hM0_nn)
      (fun z hz ↦ by
        have hs_pos : t₀ + z.2 ∈ Ioi 0 := by change 0 < t₀ + z.2; nlinarith [hz.2.1]
        have hd := ((gflow.contDiffOn_lam_Ioi.contDiffAt (Ioi_mem_nhds hs_pos)).differentiableAt
          (by simp)).hasDerivAt.comp z.2 (by simpa using (hasDerivAt_id z.2).const_add t₀)
        rw [show deriv (fun s ↦ gflow.lam (t₀ + s)) z.2 = deriv gflow.lam (t₀ + z.2) by
          simpa [Function.comp_def] using hd.deriv]
        exact (hlam'_bd (t₀ + z.2) hs_pos).trans (le_max_right _ _))⟩

private lemma v_elliptic_bounds {c_v C_v r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hcv : 0 < c_v) (hCv : c_v ≤ C_v)
    (hv_bd : ∀ θ : ℝ, ∀ t ∈ Ici 0, c_v ≤ gflow.v θ t ∧ gflow.v θ t ≤ C_v) :
    ∃ lam Lam : ℝ, 0 < lam ∧ lam ≤ Lam ∧ ∀ θ₀ t₀ : ℝ, 2 ≤ t₀ →
      ∀ z ∈ parCyl (n := 1) r,
        lam ≤ (α / a.φ (θ₀ + z.1 0)) * (gflow.v (θ₀ + z.1 0) (t₀ + z.2)) ^ gflow.p ∧
          (α / a.φ (θ₀ + z.1 0)) * (gflow.v (θ₀ + z.1 0) (t₀ + z.2)) ^ gflow.p ≤ Lam := by
  obtain ⟨φ_min, φ_max, hφ_min_pos, hφ_bounds⟩ := a.exists_φ_bounds gflow.hm
  have hφ_max_pos : 0 < φ_max := hφ_min_pos.trans_le ((hφ_bounds 0).1.trans (hφ_bounds 0).2)
  have hp_pos : 0 < gflow.p := by linarith [gflow.two_le_p]
  refine ⟨(α / φ_max) * c_v ^ gflow.p, (α / φ_min) * C_v ^ gflow.p,
    mul_pos (div_pos gflow.hα_pos hφ_max_pos) (Real.rpow_pos_of_pos hcv _),
    mul_le_mul (div_le_div_of_nonneg_left gflow.hα_pos.le hφ_min_pos
        ((hφ_bounds 0).1.trans (hφ_bounds 0).2))
      (Real.rpow_le_rpow hcv.le hCv hp_pos.le) (Real.rpow_nonneg hcv.le _)
      (div_nonneg gflow.hα_pos.le hφ_min_pos.le),
    fun θ₀ t₀ ht₀ z hz ↦ ?_⟩
  have hs_nn : t₀ + z.2 ∈ Ici 0 := by change 0 ≤ t₀ + z.2; nlinarith [hz.2.1]
  have hv_rng := hv_bd (θ₀ + z.1 0) (t₀ + z.2) hs_nn
  have hφ_rng := hφ_bounds (θ₀ + z.1 0)
  exact ⟨mul_le_mul (div_le_div_of_nonneg_left gflow.hα_pos.le (a.φ_pos _) hφ_rng.2)
      (Real.rpow_le_rpow hcv.le hv_rng.1 hp_pos.le) (Real.rpow_nonneg hcv.le _)
      (div_nonneg gflow.hα_pos.le (a.φ_pos _).le),
    mul_le_mul (div_le_div_of_nonneg_left gflow.hα_pos.le hφ_min_pos hφ_rng.1)
      (Real.rpow_le_rpow (hcv.trans_le hv_rng.1).le hv_rng.2 hp_pos.le)
      (Real.rpow_nonneg (hcv.trans_le hv_rng.1).le _) (div_nonneg gflow.hα_pos.le hφ_min_pos.le)⟩

private lemma schauder_step_1d_cyl {r_in r_out lam Lam M_A0 M₀ M_f : ℝ}
    (hr_in : 0 < r_in) (hr_lt : r_in < r_out)
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hMA0 : 0 ≤ M_A0) (hM0 : 0 ≤ M₀) (hMf : 0 ≤ M_f) :
    ∃ B_out : ℝ, 0 ≤ B_out ∧
      ∀ {A0 f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ} {w : ℝ → ℝ → ℝ},
        (∀ z ∈ parCyl (n := 1) r_out,
          ContDiffAt ℝ 3 (fun p : ℝ × ℝ ↦ w p.1 p.2) (z.1 0, z.2)) →
        (∀ z ∈ parCyl (n := 1) r_out, lam ≤ A0 z.1 z.2 ∧ A0 z.1 z.2 ≤ Lam) →
        HolderBoundOn (1 / 2 : ℝ) (parCyl (n := 1) r_out) M_A0 A0 →
        HolderBoundOn (1 / 2 : ℝ) (parCyl (n := 1) r_out) M_f f →
        (∀ z ∈ parCyl (n := 1) r_out, |w (z.1 0) z.2| ≤ M₀) →
        (∀ z ∈ parCyl (n := 1) r_out,
          deriv (w (z.1 0)) z.2 -
            A0 z.1 z.2 * deriv (deriv (fun y ↦ w y z.2)) (z.1 0) = f z.1 z.2) →
        HolderBoundOn (1 / 2 : ℝ) (parCyl (n := 1) r_in) B_out (fun x s ↦ w (x 0) s) ∧
        HolderBoundOn (1 / 2 : ℝ) (parCyl (n := 1) r_in) B_out
          (fun x s ↦ deriv (fun y ↦ w y s) (x 0)) ∧
        HolderBoundOn (1 / 2 : ℝ) (parCyl (n := 1) r_in) B_out
          (fun x s ↦ deriv (deriv (fun y ↦ w y s)) (x 0)) := by
  set α_h : ℝ≥0 := 1 / 2
  have hcoe : (α_h : ℝ) = 1 / 2 := by dsimp only [α_h]; push_cast; norm_num
  obtain ⟨C_S, _, hsch⟩ := linear_schauder_interior_radii (n := 1) (α := α_h)
    (by dsimp only [α_h]; norm_num) (by dsimp only [α_h]; norm_num) hr_in hr_lt hlam hLam hMA0
  set B_S : ℝ := max M₀ (C_S * (M₀ + M_f + M_f))
  set K_in : ℝ := 1 + (3 * r_in) ^ (1 - (1 / 2 : ℝ)) + (3 * r_in) ^ (2 - (1 / 2 : ℝ))
  have hBS_nn : 0 ≤ B_S := le_max_of_le_left hM0
  have h1 : 0 ≤ (3 * r_in) ^ (1 - (1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  have h2 : 0 ≤ (3 * r_in) ^ (2 - (1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  refine ⟨B_S * K_in, mul_nonneg hBS_nn (by dsimp only [K_in]; linarith),
    fun {A0 f w} hw_cd hA0_ellip hA0_h hf_h hw_bd hw_pde ↦ ?_⟩
  let W : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x s ↦ w (x 0) s
  have hW_cd : ∀ z ∈ parCyl (n := 1) r_out, ContDiffAt ℝ 3 (uncurry W) z := fun z hz ↦
    contDiffAt_comp_proj0 (hw_cd z hz)
  have h0_h : HolderBoundOn (1 / 2 : ℝ) (parCyl (n := 1) r_out) M_A0 (fun _ _ ↦ 0) :=
    (HolderBoundOn.zero (1 / 2 : ℝ) _).mono Subset.rfl hMA0
  have hres := hsch (a := fun _ _ ↦ A0) (b := fun _ _ _ ↦ 0) (c := fun _ _ ↦ 0)
    hM0 hMf hMf hW_cd
    (fun z hz ξ ↦ by
      have hnorm : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 := by rw [norm_fin_one, sq_abs]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hnorm]
      rw [show A0 z.1 z.2 * ξ 0 * ξ 0 = A0 z.1 z.2 * (ξ 0) ^ 2 by ring]
      exact ⟨mul_le_mul_of_nonneg_right (hA0_ellip z hz).1 (sq_nonneg _),
        mul_le_mul_of_nonneg_right (hA0_ellip z hz).2 (sq_nonneg _)⟩)
    (fun _ _ ↦ by simpa [hcoe] using hA0_h) (fun _ ↦ by simpa [hcoe] using h0_h)
    (by simpa [hcoe] using h0_h)
    (fun z hz ↦ by
      have hhes : fderiv ℝ (fderiv ℝ (fun y ↦ W y z.2)) z.1
          (EuclideanSpace.single (0 : Fin 1) 1) (EuclideanSpace.single (0 : Fin 1) 1) =
          deriv (deriv (fun y ↦ w y z.2)) (z.1 0) := by
        rw [← hessianMatrix_apply]
        exact hessianMatrix_comp_proj0 ((contDiffAt_space (hw_cd z hz)).of_le (by norm_num))
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, zero_mul, add_zero,
        hhes]
      exact hw_pde z hz)
    hw_bd (fun z hz ↦ hf_h.2.1 z hz) (fun z₁ h1 z₂ h2 ↦ by simpa [hcoe] using hf_h.2.2 z₁ h1 z₂ h2)
  simp only [hcoe] at hres
  have hsub := parCyl_sub_of_le hr_lt.le
  have hB2 : C_S * (M₀ + M_f + M_f) ≤ B_S := le_max_right _ _
  have h_all := holderBoundOn_weight_le_two_of_schauder (α := 1 / 2) hr_in (by norm_num)
    (by norm_num) hBS_nn Subset.rfl (convex_closedBall _ _)
    (fun z hz ↦ (hW_cd z (hsub hz)).of_le (by norm_num))
    (fun z hz ↦ (hw_bd z (hsub hz)).trans (le_max_left _ _))
    (fun z hz ↦ (hres.1 z hz).trans hB2) (fun z hz ↦ (hres.2.1 z hz).trans hB2)
    (fun z hz ↦ (hres.2.2.1 z hz).trans hB2)
    (fun z₁ h1 z₂ h2 ↦ (hres.2.2.2.1 z₁ h1 z₂ h2).trans
      (mul_le_mul_of_nonneg_right hB2 (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
    (fun z₁ h1 z₂ h2 ↦ (hres.2.2.2.2.1 z₁ h1 z₂ h2).trans
      (mul_le_mul_of_nonneg_right hB2 (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
    (fun z₁ h1 z₂ h2 ↦ (hres.2.2.2.2.2 z₁ h1 z₂ h2).trans
      (mul_le_mul_of_nonneg_right hB2 (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
  refine ⟨h_all [] (by simp only [qbPWeight_nil]; norm_num),
    (h_all [some 0] (by simp only [parWeight_cons_some, qbPWeight_nil]; norm_num)).congr
      fun z hz ↦ ?_,
    (h_all [some 0, some 0]
      (by simp only [parWeight_cons_some, qbPWeight_nil]; norm_num)).congr fun z hz ↦ ?_⟩
  · rw [parDeriv_cons, qbPDeriv_nil]
    exact parDeriv1_some_comp_proj0 ((hw_cd z (hsub hz)).differentiableAt (by simp))
  · rw [parDeriv_some_some_eq_hessian ((hW_cd z (hsub hz)).of_le (by norm_num)) 0 0]
    exact hessianMatrix_comp_proj0 ((contDiffAt_space (hw_cd z (hsub hz))).of_le (by norm_num))

private lemma deriv_iteratedDeriv_shift {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (θ₀ y : ℝ) :
    deriv (fun z ↦ iteratedDeriv n f (θ₀ + z)) y = iteratedDeriv (n + 1) f (θ₀ + y) := by
  have hsm : ContDiff ℝ ∞ (iteratedDeriv n f) := by
    simp_rw [iteratedDeriv_eq_iterate]; exact hf.iterate_deriv n
  have hd := ((hsm.differentiable (by simp) (θ₀ + y)).hasDerivAt.comp y
    (by simpa using (hasDerivAt_id y).const_add θ₀)).deriv
  rw [iteratedDeriv_succ]; simpa [Function.comp_def] using hd

private lemma linear_schauder_step_v_deriv {r_in r_out : ℝ}
    (hr_in : 0 < r_in) (hr_lt : r_in < r_out) (hr_out1 : r_out ≤ 1)
    {c_v C_v Λ M_lam' B_in : ℝ}
    (hcv : 0 < c_v) (hCv : c_v ≤ C_v) (hΛ : 0 ≤ Λ) (hBin : 0 ≤ B_in)
    (hv_bd : ∀ θ : ℝ, ∀ t ∈ Ici 0, c_v ≤ gflow.v θ t ∧ gflow.v θ t ≤ C_v)
    (hlam_bd : ∀ t ∈ Ici 0, |gflow.lam t| ≤ Λ)
    (hlam'_bd : ∀ t ∈ Ioi 0, |deriv gflow.lam t| ≤ M_lam')
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ B_out : ℝ, 0 ≤ B_out ∧
      ∀ θ₀ t₀ : ℝ, 2 ≤ t₀ →
        (∀ i ≤ k, HolderBoundOn (1 / 2 : ℝ) (parCyl (n := 1) r_out) B_in
          (fun x s ↦ iteratedDeriv i (fun y ↦ gflow.v y (t₀ + s)) (θ₀ + x 0))) →
        HolderBoundOn (1 / 2 : ℝ) (parCyl (n := 1) r_in) B_out
          (fun x s ↦ iteratedDeriv (k + 1) (fun y ↦ gflow.v y (t₀ + s)) (θ₀ + x 0)) := by
  have hr_out : 0 < r_out := hr_in.trans hr_lt
  obtain ⟨lam, Lam, hlam_pos, hLam_le, hA_ell⟩ :=
    gflow.v_elliptic_bounds hr_out hr_out1 hcv hCv hv_bd (r := r_out)
  set m' : ℕ := k - 1
  have hm'_eq : m' + 2 = k + 1 := by omega
  obtain ⟨M_A0, hMA0_nn, hMA0⟩ := gflow.holderBoundOn_iteratedDeriv_A hr_out hr_out1 hcv hBin
    hv_bd k 0 (Nat.zero_le k)
  choose M_Aj hMAj_nn hMAj using fun j : Fin m' ↦
    gflow.holderBoundOn_iteratedDeriv_A hr_out hr_out1 hcv hBin hv_bd k (j.1 + 1) (by omega)
  obtain ⟨M_lam, hMlam_nn, hMlam⟩ :=
    gflow.holderBoundOn_lam_cyl hr_out hr_out1 hΛ hlam_bd hlam'_bd
  let C_sum : Fin m' → ℝ := fun j ↦
    2 * ((m'.choose (j.1 + 1) : ℝ) * M_Aj j) * (B_in + B_in + M_lam)
  set M_f : ℝ := 2 * M_A0 * B_in + ∑ j : Fin m', C_sum j
  have hMf_nn : 0 ≤ M_f := add_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ ↦ by dsimp only [C_sum]; have := hMAj_nn j; positivity)
  obtain ⟨B_out, hBout_nn, hstep⟩ := schauder_step_1d_cyl hr_in hr_lt hlam_pos hLam_le
    hMA0_nn hBin hMf_nn
  refine ⟨B_out, hBout_nn, fun θ₀ t₀ ht₀ hv_h ↦ ?_⟩
  let Afn : ℝ → ℝ → ℝ := fun s y ↦ (α / a.φ y) * (gflow.v y s) ^ gflow.p
  let A0 : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x s ↦ Afn (t₀ + s) (θ₀ + x 0)
  let w : ℝ → ℝ → ℝ := fun y s ↦ iteratedDeriv m' (fun z ↦ gflow.v z (t₀ + s)) (θ₀ + y)
  let G_term : ℕ → ℝ → ℝ → ℝ := fun q s y ↦
    iteratedDeriv (q + 2) (fun θ' ↦ gflow.v θ' s) y +
      iteratedDeriv q (fun θ' ↦ gflow.v θ' s) y - if q = 0 then gflow.lam s else 0
  let termFn : Fin m' → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun j x s ↦
    (m'.choose (j.1 + 1) : ℝ) * iteratedDeriv (j.1 + 1) (Afn (t₀ + s)) (θ₀ + x 0) *
      G_term (m' - (j.1 + 1)) (t₀ + s) (θ₀ + x 0)
  let f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x s ↦
    A0 x s * w (x 0) s + ∑ j : Fin m', termFn j x s
  have hA0_h : HolderBoundOn (1 / 2 : ℝ) (parCyl (n := 1) r_out) M_A0 A0 :=
    (hMA0 θ₀ t₀ ht₀ hv_h).congr fun z _ ↦ by simp [A0, Afn]
  have hf_h : HolderBoundOn (1 / 2 : ℝ) (parCyl (n := 1) r_out) M_f f := by
    refine (hA0_h.mul (hv_h m' (by omega))).add
      (HolderBoundOn.finset_sum Finset.univ C_sum termFn fun j _ ↦ ?_)
    have hcA' : HolderBoundOn (1 / 2 : ℝ) (parCyl (n := 1) r_out)
        ((m'.choose (j.1 + 1) : ℝ) * M_Aj j)
        (fun x s ↦ (m'.choose (j.1 + 1) : ℝ) *
          iteratedDeriv (j.1 + 1) (Afn (t₀ + s)) (θ₀ + x 0)) := by
      simpa [Afn, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m'.choose (j.1 + 1)))] using
        holderBoundOn_const_mul (c := (m'.choose (j.1 + 1) : ℝ)) (hMAj j θ₀ t₀ ht₀ hv_h)
    have hl_h : HolderBoundOn (1 / 2 : ℝ) (parCyl (n := 1) r_out) M_lam
        (fun _ s ↦ if m' - (j.1 + 1) = 0 then gflow.lam (t₀ + s) else 0) := by
      by_cases h0 : m' - (j.1 + 1) = 0
      · simpa [h0] using hMlam t₀ ht₀
      · simpa [h0] using (HolderBoundOn.zero (1 / 2 : ℝ) _).mono Subset.rfl hMlam_nn
    exact hcA'.mul (((hv_h (m' - (j.1 + 1) + 2) (by omega)).add
      (hv_h (m' - (j.1 + 1)) (by omega))).sub hl_h)
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hw_cd : ∀ z ∈ parCyl (n := 1) r_out,
      ContDiffAt ℝ 3 (fun p : ℝ × ℝ ↦ w p.1 p.2) (z.1 0, z.2) := fun z hz ↦ by
    have hs_pos : t₀ + z.2 ∈ Ioi 0 := by change 0 < t₀ + z.2; nlinarith [hz.2.1]
    exact (((gflow.iteratedDeriv_space_contDiffOn m').contDiffAt
      (hopen.mem_nhds (Set.mk_mem_prod (mem_univ (θ₀ + z.1 0)) hs_pos))).of_le
      (by simp : (3 : WithTop ℕ∞) ≤ ∞)).comp (z.1 0, z.2)
      (((contDiffAt_const (c := θ₀)).add contDiffAt_fst).prodMk
        ((contDiffAt_const (c := t₀)).add contDiffAt_snd))
  have hw_pde : ∀ z ∈ parCyl (n := 1) r_out,
      deriv (w (z.1 0)) z.2 - A0 z.1 z.2 * deriv (deriv (fun y ↦ w y z.2)) (z.1 0) =
        f z.1 z.2 := fun z hz ↦ by
    set y := z.1 0; set s := z.2
    have hs_pos : t₀ + s ∈ Ioi 0 := by change 0 < t₀ + s; nlinarith [hz.2.1]
    have hvs := gflow.v_slice_smooth hs_pos.le
    have hF_cd : ContDiff ℝ ∞ (Afn (t₀ + s)) :=
      (contDiff_const.div a.φ_smooth fun u ↦ (a.φ_pos u).ne').mul
        (contDiff_rpow_of_pos hvs (fun u ↦ gflow.v_pos u (t₀ + s) hs_pos.le) gflow.p)
    have hv2_cd : ContDiff ℝ ∞ (fun u ↦ deriv (deriv (fun θ' ↦ gflow.v θ' (t₀ + s))) u) := by
      simpa using (hvs.iterate_deriv 1).iterate_deriv 1
    let g_rhs : ℝ → ℝ := fun u ↦
      deriv (deriv (fun θ' ↦ gflow.v θ' (t₀ + s))) u + gflow.v u (t₀ + s) - gflow.lam (t₀ + s)
    have hG_cd : ContDiff ℝ ∞ g_rhs := (hv2_cd.add hvs).sub contDiff_const
    have hw_t : deriv (w y) s =
        iteratedDeriv m' (fun u ↦ deriv (gflow.v u) (t₀ + s)) (θ₀ + y) := by
      have htm : ContDiffAt ℝ ∞
          (fun t' ↦ iteratedDeriv m' (fun u ↦ gflow.v u t') (θ₀ + y)) (t₀ + s) :=
        ((gflow.iteratedDeriv_space_contDiffOn m').contDiffAt
          (hopen.mem_nhds (Set.mk_mem_prod (mem_univ (θ₀ + y)) hs_pos))).comp (t₀ + s)
          ((contDiffAt_const (c := θ₀ + y)).prodMk contDiffAt_id)
      have hc := ((htm.differentiableAt (by simp)).hasDerivAt.comp s
        (by simpa using (hasDerivAt_id s).const_add t₀)).deriv
      simp only [Function.comp_def, mul_one] at hc
      rw [show deriv (w y) s = _ from hc, ← gflow.iteratedDeriv_space_deriv_time m' (θ₀ + y) hs_pos]
    have hw_xx : deriv (deriv (fun r ↦ w r s)) y =
        iteratedDeriv (m' + 2) (fun u ↦ gflow.v u (t₀ + s)) (θ₀ + y) := by
      rw [show deriv (fun r ↦ w r s) =
          fun r ↦ iteratedDeriv (m' + 1) (fun u ↦ gflow.v u (t₀ + s)) (θ₀ + r) from
        funext fun r ↦ deriv_iteratedDeriv_shift hvs m' θ₀ r,
        deriv_iteratedDeriv_shift hvs (m' + 1) θ₀ y]
    have hevol_eq : (fun u ↦ deriv (gflow.v u) (t₀ + s)) = fun u ↦ Afn (t₀ + s) u * g_rhs u :=
      funext fun u ↦ by rw [gflow.v_evol u (t₀ + s) hs_pos, ← gflow.p_def, ← gflow.lam_def]
    have hG_id : ∀ q : ℕ, iteratedDeriv q g_rhs (θ₀ + y) = G_term q (t₀ + s) (θ₀ + y) := fun q ↦ by
      have h1 : iteratedDeriv q g_rhs (θ₀ + y) =
          iteratedDeriv q (fun u ↦ deriv (deriv (fun θ' ↦ gflow.v θ' (t₀ + s))) u +
            gflow.v u (t₀ + s)) (θ₀ + y) -
            iteratedDeriv q (fun _ ↦ gflow.lam (t₀ + s)) (θ₀ + y) :=
        iteratedDeriv_sub ((hv2_cd.add hvs).contDiffAt.of_le (by simp)) contDiffAt_const
      have h2 : iteratedDeriv q (fun u ↦ deriv (deriv (fun θ' ↦ gflow.v θ' (t₀ + s))) u +
            gflow.v u (t₀ + s)) (θ₀ + y) =
          iteratedDeriv (q + 2) (fun θ' ↦ gflow.v θ' (t₀ + s)) (θ₀ + y) +
            iteratedDeriv q (fun θ' ↦ gflow.v θ' (t₀ + s)) (θ₀ + y) := by
        change iteratedDeriv q ((fun u ↦ deriv (deriv (fun θ' ↦ gflow.v θ' (t₀ + s))) u) +
          (fun u ↦ gflow.v u (t₀ + s))) (θ₀ + y) = _
        rw [iteratedDeriv_add (hv2_cd.contDiffAt.of_le (by simp)) (hvs.contDiffAt.of_le (by simp))]
        congr 1; change iteratedDeriv q (deriv^[2] (fun θ' ↦ gflow.v θ' (t₀ + s))) (θ₀ + y) = _
        simp only [iteratedDeriv_eq_iterate]; rw [← Function.iterate_add_apply]
      have h3 : iteratedDeriv q (fun _ ↦ gflow.lam (t₀ + s)) (θ₀ + y) =
          if q = 0 then gflow.lam (t₀ + s) else 0 := by cases q <;> simp [iteratedDeriv_succ']
      rw [h1, h2, h3]
    rw [hw_t, hevol_eq, iteratedDeriv_fun_mul (n := m') (hF_cd.contDiffAt.of_le (by simp))
        (hG_cd.contDiffAt.of_le (by simp)) (x := θ₀ + y), Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero]
    rw [hG_id m', show G_term m' (t₀ + s) (θ₀ + y) =
        iteratedDeriv (m' + 2) (fun θ' ↦ gflow.v θ' (t₀ + s)) (θ₀ + y) + w y s by
      simp [G_term, w, show m' ≠ 0 by omega], ← hw_xx]
    have hsum_eq : (∑ r ∈ Finset.range m', (m'.choose (r + 1) : ℝ) *
        iteratedDeriv (r + 1) (Afn (t₀ + s)) (θ₀ + y) *
        iteratedDeriv (m' - (r + 1)) g_rhs (θ₀ + y)) = ∑ j : Fin m', termFn j z.1 z.2 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hG_id (m' - (j.1 + 1))]
    rw [hsum_eq]; dsimp only [A0, f, y]; ring
  obtain ⟨_, _, hw_xx_h⟩ :=
    hstep hw_cd (hA_ell θ₀ t₀ ht₀) hA0_h hf_h (fun z hz ↦ (hv_h m' (by omega)).2.1 z hz) hw_pde
  refine hw_xx_h.congr fun z hz ↦ ?_
  have hs_nn : t₀ + z.2 ∈ Ici 0 := by
    change 0 ≤ t₀ + z.2; nlinarith [(parCyl_sub_of_le hr_lt.le hz).2.1]
  have hvs := gflow.v_slice_smooth hs_nn
  rw [show deriv (fun r ↦ w r z.2) =
      fun r ↦ iteratedDeriv (m' + 1) (fun u ↦ gflow.v u (t₀ + z.2)) (θ₀ + r) from
    funext fun r ↦ deriv_iteratedDeriv_shift hvs m' θ₀ r,
    deriv_iteratedDeriv_shift hvs (m' + 1) θ₀ (z.1 0), hm'_eq]

private lemma exists_parCyl_v_bounds_far (hLs_lim : 0 < gflow.anisotropicLengthLimit) :
    ∀ n : ℕ, ∃ r B : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ 0 ≤ B ∧
      ∀ θ₀ t₀ : ℝ, 2 ≤ t₀ → ∀ i ≤ n + 2,
        HolderBoundOn (1 / 2 : ℝ) (parCyl (n := 1) r) B
          (fun x s ↦ iteratedDeriv i (fun y ↦ gflow.v y (t₀ + s)) (θ₀ + x 0)) := by
  obtain ⟨c_v, C_v, C_dv, hcv, hCv_pos, _, hv_bd⟩ := gflow.exists_v_bounds hLs_lim
  obtain ⟨_, Λ, _, hΛ_pos, hlam_bd⟩ := gflow.exists_lam_bounds hLs_lim
  obtain ⟨M_lam', hMlam'_nn, hlam'_bd⟩ := gflow.exists_deriv_lam_bound hLs_lim
  obtain ⟨M_vt, _, _, _, hvt_bd⟩ := gflow.exists_vt_and_vxx_bounds hLs_lim
  have hCv : c_v ≤ C_v := (hv_bd 0 0 le_rfl).1.trans (hv_bd 0 0 le_rfl).2.1
  have hlam_abs : ∀ t ∈ Ici 0, |gflow.lam t| ≤ Λ := fun t ht ↦ by
    rw [abs_of_pos (gflow.lam_pos ht)]; exact (hlam_bd t ht).2
  intro n
  induction n with
  | zero =>
    set M₀ : ℝ := max C_v (max C_dv M_vt)
    have hM0_nn : 0 ≤ M₀ := hCv_pos.le.trans (le_max_left _ _)
    set B₀ : ℝ := M₀ * (1 + (3 * (1 : ℝ)) ^ (1 - (1 / 2 : ℝ)) +
      (3 * (1 : ℝ)) ^ (2 - (1 / 2 : ℝ)))
    have h1 : 0 ≤ (3 * (1 : ℝ)) ^ (1 - (1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ (3 * (1 : ℝ)) ^ (2 - (1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have hB0_nn : 0 ≤ B₀ := mul_nonneg hM0_nn (by linarith)
    obtain ⟨lam, Lam, hlam_pos, hLam_le, hA_ell⟩ :=
      gflow.v_elliptic_bounds zero_lt_one le_rfl hcv hCv
        (fun θ t ht ↦ ⟨(hv_bd θ t ht).1, (hv_bd θ t ht).2.1⟩) (r := 1)
    obtain ⟨M_A0, hMA0_nn, hMA0⟩ := gflow.holderBoundOn_iteratedDeriv_A zero_lt_one le_rfl
      hcv hB0_nn (fun θ t ht ↦ ⟨(hv_bd θ t ht).1, (hv_bd θ t ht).2.1⟩) 0 0 le_rfl
    obtain ⟨M_lam, hMlam_nn, hMlam⟩ :=
      gflow.holderBoundOn_lam_cyl zero_lt_one le_rfl hΛ_pos.le hlam_abs hlam'_bd
    obtain ⟨B₂, hB2_nn, hstep⟩ := schauder_step_1d_cyl (r_in := 1 / 2) (r_out := 1)
      (by norm_num) (by norm_num) hlam_pos hLam_le hMA0_nn hB0_nn
      (by positivity : 0 ≤ 2 * M_A0 * (B₀ + M_lam))
    refine ⟨1 / 2, B₂, by norm_num, le_rfl, hB2_nn, fun θ₀ t₀ ht₀ i hi ↦ ?_⟩
    have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
    have hv_open : ContDiffOn ℝ ∞ (uncurry gflow.v) (univ ×ˢ Ioi 0) :=
      gflow.v_smooth.mono (prod_mono Subset.rfl Ioi_subset_Ici_self)
    have hv_0 : HolderBoundOn (1 / 2 : ℝ) (parCyl (n := 1) 1) B₀
        (fun x s ↦ gflow.v (θ₀ + x 0) (t₀ + s)) := by
      dsimp only [B₀]
      exact holderBoundOn_1d_of_bounds zero_lt_one hM0_nn (fun y s ↦ gflow.v (θ₀ + y) (t₀ + s))
        (fun z hz ↦ by
          have hs_nn : t₀ + z.2 ∈ Ici 0 := by
            change 0 ≤ t₀ + z.2; linarith [show -(1:ℝ)^2 ≤ z.2 from hz.2.1]
          exact ((gflow.v_slice_smooth hs_nn).differentiable (by simp) _).comp (z.1 0)
            (differentiableAt_id.const_add θ₀))
        (fun z hz ↦ by
          have hs_pos : t₀ + z.2 ∈ Ioi 0 := by
            change 0 < t₀ + z.2; linarith [show -(1:ℝ)^2 ≤ z.2 from hz.2.1]
          exact ((hv_open.contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (mem_univ _) hs_pos))).comp
            z.2 ((contDiffAt_const (c := θ₀ + z.1 0)).prodMk
              (contDiffAt_const.add contDiffAt_id))).differentiableAt (by simp))
        (fun z hz ↦ by
          have hs_nn : t₀ + z.2 ∈ Ici 0 := by
            change 0 ≤ t₀ + z.2; linarith [show -(1:ℝ)^2 ≤ z.2 from hz.2.1]
          have h := hv_bd (θ₀ + z.1 0) (t₀ + z.2) hs_nn
          rw [abs_of_pos (hcv.trans_le h.1)]; exact h.2.1.trans (le_max_left _ _))
        (fun z hz ↦ by
          have hs_nn : t₀ + z.2 ∈ Ici 0 := by
            change 0 ≤ t₀ + z.2; linarith [show -(1:ℝ)^2 ≤ z.2 from hz.2.1]
          have hs := deriv_iteratedDeriv_shift (gflow.v_slice_smooth hs_nn) 0 θ₀ (z.1 0)
          simp only [iteratedDeriv_zero, zero_add, iteratedDeriv_one] at hs
          rw [hs]
          exact (hv_bd (θ₀ + z.1 0) (t₀ + z.2) hs_nn).2.2.trans
            ((le_max_left _ _).trans (le_max_right _ _)))
        (fun z hz ↦ by
          have hs_pos : t₀ + z.2 ∈ Ioi 0 := by
            change 0 < t₀ + z.2; linarith [show -(1:ℝ)^2 ≤ z.2 from hz.2.1]
          have ht_at := ((hv_open.contDiffAt (hopen.mem_nhds
            (Set.mk_mem_prod (mem_univ (θ₀ + z.1 0)) hs_pos))).comp (t₀ + z.2)
            ((contDiffAt_const (c := θ₀ + z.1 0)).prodMk contDiffAt_id)).differentiableAt (by simp)
          have hc := (ht_at.hasDerivAt.comp z.2
            (by simpa using (hasDerivAt_id z.2).const_add t₀)).deriv
          rw [show deriv (fun s ↦ gflow.v (θ₀ + z.1 0) (t₀ + s)) z.2 =
              deriv (gflow.v (θ₀ + z.1 0)) (t₀ + z.2) by simpa [Function.comp_def] using hc]
          exact (hvt_bd (θ₀ + z.1 0) (t₀ + z.2) hs_pos.le).1.trans
            ((le_max_right _ _).trans (le_max_right _ _)))
    let A0 : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x s ↦
      (α / a.φ (θ₀ + x 0)) * (gflow.v (θ₀ + x 0) (t₀ + s)) ^ gflow.p
    let w : ℝ → ℝ → ℝ := fun y s ↦ gflow.v (θ₀ + y) (t₀ + s)
    let f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x s ↦ A0 x s * (w (x 0) s - gflow.lam (t₀ + s))
    have hA0_h : HolderBoundOn (1 / 2 : ℝ) (parCyl (n := 1) 1) M_A0 A0 :=
      (hMA0 θ₀ t₀ ht₀ (fun _ h0 ↦ by
        rw [Nat.le_zero.mp h0]; simpa [iteratedDeriv_zero] using hv_0)).congr
        fun z _ ↦ by simp [A0]
    obtain ⟨h0_res, h1_res, h2_res⟩ := hstep (A0 := A0) (f := f) (w := w)
      (fun z hz ↦ by
        have hs_pos : t₀ + z.2 ∈ Ioi 0 := by
          change 0 < t₀ + z.2; linarith [show -(1:ℝ)^2 ≤ z.2 from hz.2.1]
        exact (((hv_open.contDiffAt (hopen.mem_nhds
          (Set.mk_mem_prod (mem_univ (θ₀ + z.1 0)) hs_pos))).of_le
          (by simp : (3 : WithTop ℕ∞) ≤ ∞)).comp (z.1 0, z.2)
          (((contDiffAt_const (c := θ₀)).add contDiffAt_fst).prodMk
            ((contDiffAt_const (c := t₀)).add contDiffAt_snd))))
      (hA_ell θ₀ t₀ ht₀) hA0_h ((hA0_h.mul (hv_0.sub (hMlam t₀ ht₀))).congr fun _ _ ↦ rfl)
      (fun z hz ↦ hv_0.2.1 z hz)
      (fun z hz ↦ by
        have hs_pos : t₀ + z.2 ∈ Ioi 0 := by
          change 0 < t₀ + z.2; linarith [show -(1:ℝ)^2 ≤ z.2 from hz.2.1]
        have ht_at := ((hv_open.contDiffAt (hopen.mem_nhds
          (Set.mk_mem_prod (mem_univ (θ₀ + z.1 0)) hs_pos))).comp (t₀ + z.2)
          ((contDiffAt_const (c := θ₀ + z.1 0)).prodMk contDiffAt_id)).differentiableAt (by simp)
        have hc := (ht_at.hasDerivAt.comp z.2
          (by simpa using (hasDerivAt_id z.2).const_add t₀)).deriv
        have hvs := gflow.v_slice_smooth hs_pos.le
        have h1 : deriv (fun r ↦ w r z.2) =
            fun r ↦ deriv (fun θ' ↦ gflow.v θ' (t₀ + z.2)) (θ₀ + r) := funext fun r ↦ by
          simpa only [iteratedDeriv_zero, zero_add, iteratedDeriv_one] using
            deriv_iteratedDeriv_shift hvs 0 θ₀ r
        have h2 := deriv_iteratedDeriv_shift hvs 1 θ₀ (z.1 0)
        simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h2
        rw [show deriv (w (z.1 0)) z.2 = deriv (gflow.v (θ₀ + z.1 0)) (t₀ + z.2) by
          simpa [w, Function.comp_def] using hc, h1, h2,
          gflow.v_evol (θ₀ + z.1 0) (t₀ + z.2) hs_pos, ← gflow.p_def, ← gflow.lam_def]
        dsimp only [A0, w, f]; ring)
    rcases Nat.lt_or_eq_of_le hi with hi2 | rfl
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi2) with hi1 | rfl
      · rw [Nat.lt_one_iff.mp hi1]; simpa [iteratedDeriv_zero] using h0_res
      · refine h1_res.congr fun z hz ↦ ?_
        have hs_nn : t₀ + z.2 ∈ Ici 0 := by
          change 0 ≤ t₀ + z.2; nlinarith [(parCyl_sub_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1) hz).2.1]
        simpa [w, iteratedDeriv_zero] using
          deriv_iteratedDeriv_shift (gflow.v_slice_smooth hs_nn) 0 θ₀ (z.1 0)
    · refine h2_res.congr fun z hz ↦ ?_
      have hs_nn : t₀ + z.2 ∈ Ici 0 := by
        change 0 ≤ t₀ + z.2; nlinarith [(parCyl_sub_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1) hz).2.1]
      have hvs := gflow.v_slice_smooth hs_nn
      have h1 : deriv (fun r ↦ w r z.2) =
          fun r ↦ deriv (fun θ' ↦ gflow.v θ' (t₀ + z.2)) (θ₀ + r) := funext fun r ↦ by
        simpa only [iteratedDeriv_zero, zero_add, iteratedDeriv_one] using
          deriv_iteratedDeriv_shift hvs 0 θ₀ r
      rw [h1]; simpa [iteratedDeriv_one] using deriv_iteratedDeriv_shift hvs 1 θ₀ (z.1 0)
  | succ n ih =>
    obtain ⟨r_n, B_n, hrn_pos, hrn_half, hBn_nn, hbd_n⟩ := ih
    obtain ⟨B_step, _, hstep⟩ := gflow.linear_schauder_step_v_deriv
      (half_pos hrn_pos) (half_lt_self hrn_pos) (hrn_half.trans (by norm_num))
      hcv hCv hΛ_pos.le hBn_nn
      (fun θ t ht ↦ ⟨(hv_bd θ t ht).1, (hv_bd θ t ht).2.1⟩) hlam_abs hlam'_bd (n + 2) (by omega)
    refine ⟨r_n / 2, max B_n B_step, half_pos hrn_pos, (half_lt_self hrn_pos).le.trans hrn_half,
      le_max_of_le_left hBn_nn, fun θ₀ t₀ ht₀ i hi ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hi with hi_lt | rfl
    · exact (hbd_n θ₀ t₀ ht₀ i (Nat.lt_succ_iff.mp hi_lt)).mono
        (parCyl_sub_of_le (half_lt_self hrn_pos).le) (le_max_left _ _)
    · exact (hstep θ₀ t₀ ht₀ (hbd_n θ₀ t₀ ht₀)).mono Subset.rfl (le_max_right _ _)

/-- Uniform global bounds on all spatial derivatives `∂_θ^k v(θ, t)`. -/
lemma exists_iteratedDeriv_v_bound (hLs_lim : 0 < gflow.anisotropicLengthLimit) (k : ℕ) :
    ∃ M_k : ℝ, 0 ≤ M_k ∧
      ∀ θ : ℝ, ∀ t ∈ Ici 0, |iteratedDeriv k (fun θ' ↦ gflow.v θ' t) θ| ≤ M_k := by
  have hP_pos : 0 < period m := period_pos gflow.hm
  obtain ⟨r_k, B_k, hrk_pos, _, hBk_nn, hbd_far⟩ := gflow.exists_parCyl_v_bounds_far hLs_lim k
  obtain ⟨⟨θ_c, t_c⟩, _, hmax_init⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ((nonempty_Icc.mpr hP_pos.le).prod (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 2)))
    ((gflow.iteratedDeriv_space_contDiffOn_Ici k).continuousOn.abs.mono
      (prod_mono (subset_univ _) Icc_subset_Ici_self))
  refine ⟨max |iteratedDeriv k (fun θ' ↦ gflow.v θ' t_c) θ_c| B_k, le_max_of_le_right hBk_nn,
    fun θ t ht ↦ ?_⟩
  rcases le_or_gt 2 t with ht2 | ht2
  · have hmem : ((0 : EuclideanSpace ℝ (Fin 1)), (0 : ℝ)) ∈ parCyl (n := 1) r_k := by
      rw [parCyl_fin1_mem_iff]
      exact ⟨⟨neg_nonpos.mpr hrk_pos.le, hrk_pos.le⟩, ⟨neg_nonpos.mpr (sq_nonneg r_k), le_rfl⟩⟩
    have h0 := (hbd_far θ t ht2 k (by omega)).2.1 ((0 : EuclideanSpace ℝ (Fin 1)), (0 : ℝ)) hmem
    simp only [PiLp.zero_apply, add_zero] at h0; exact h0.trans (le_max_right _ _)
  · obtain ⟨y, hy, hy_eq⟩ :=
      (periodic_iteratedDeriv_global (gflow.v_periodic t ht) k).exists_mem_Ico hP_pos θ 0
    rw [zero_add] at hy; rw [hy_eq]
    exact (hmax_init (Set.mk_mem_prod (Ico_subset_Icc_self hy) ⟨ht, ht2.le⟩)).trans
      (le_max_left _ _)


end GlobalAnisotropicGageFlow

end Papers.arxiv_2610_35064

end
