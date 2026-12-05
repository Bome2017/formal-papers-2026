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

import Papers.arxiv_2610_35064.ParabolicCalculus
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Interior Time-Derivative Bernstein Estimate

Uniform interior time-derivative Bernstein estimate bounding `|∂_t u|` on `[x₁', x₂'] × [t₁', t₂]`
for smooth positive solutions of the 1D quasilinear parabolic equation

`∂_t u = a(x) u^p (∂_x^2 u + u - η(t))`  (`p ≥ 2`),

obtained via the auxiliary potential `U = u^{1-p} / (1 - p)` and maximum-principle barrier
`±ζ^2 u^{-p} u_t + K U_x^2`.

## Main declarations

* `Papers.«arxiv-2610.35064».interior_time_deriv_bound`: interior Bernstein estimate bounding
  `|u_t|` on `[x₁', x₂'] × [t₁', t₂]` uniformly in terms of `(x₁, x₂, t₁, t₂, x₁', x₂', t₁', p,
  u_min, M₀, M₁, a_min, a_max, M_a, M_η, M_η')`.

## Source correspondence

* Source: `Type-II_Singularitiy_under_Anisotropic_Gage_flow.tex`
  (`arXiv:2610.35064`).
* Section 4.5 (`\eqref{eq:smooth-positive}`–`\eqref{eq:limit-PDE}`) and Section 5.1
  (`Proposition 5.1`, `\label{prop:global}`).

-/

public section

noncomputable section

namespace Papers.arxiv_2610_35064

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff NNReal Real

private lemma interior_w_max_derivs
    {x₁ x₂ t₁ t₂ x₀ t₀ ε p K : ℝ}
    {ζ₀ ζx₀ ζxx₀ ζt₀ w₀ Ux₀ Uxx₀ A₀ G₀ C1₀ Q_drift B_lin : ℝ}
    {u : ℝ → ℝ → ℝ} {a η : ℝ → ℝ}
    (ht₁₂ : t₁ < t₂) (_hx₀_ioo : x₀ ∈ Ioo x₁ x₂) (ht₀_ioc : t₀ ∈ Ioc t₁ t₂)
    (hp : 2 ≤ p) (hu₀_pos : 0 < u x₀ t₀) (ha₀_pos : 0 < a x₀)
    (hu_pos_ioc : ∀ s ∈ Ioc t₁ t₂, 0 < u x₀ s)
    (hu_sm : ContDiffAt ℝ ∞ (uncurry u) (x₀, t₀))
    (hη_sm : ContDiffAt ℝ ∞ η t₀)
    (hpde_t : ∀ s ∈ Ioc t₁ t₂, deriv (u x₀) s =
      a x₀ * (u x₀ s) ^ p * (deriv (deriv (fun y ↦ u y s)) x₀ + u x₀ s - η s))
    (hΦx0 : deriv (fun y ↦
      ε * ((y - x₁) * (x₂ - y) * (t₀ - t₁)) ^ 2 * ((u y t₀) ^ (-p) * deriv (u y) t₀) +
        K * (deriv (fun z ↦ (u z t₀) ^ (1 - p) / (1 - p)) y) ^ 2) x₀ = 0)
    (hΦxx0 : deriv (deriv (fun y ↦
      ε * ((y - x₁) * (x₂ - y) * (t₀ - t₁)) ^ 2 * ((u y t₀) ^ (-p) * deriv (u y) t₀) +
        K * (deriv (fun z ↦ (u z t₀) ^ (1 - p) / (1 - p)) y) ^ 2)) x₀ ≤ 0)
    (hΦt0 : 0 ≤ deriv (fun s ↦
      ε * ((x₀ - x₁) * (x₂ - x₀) * (s - t₁)) ^ 2 * ((u x₀ s) ^ (-p) * deriv (u x₀) s) +
        K * (deriv (fun z ↦ (u z s) ^ (1 - p) / (1 - p)) x₀) ^ 2) t₀)
    (hζ₀_def : ζ₀ = (x₀ - x₁) * (x₂ - x₀) * (t₀ - t₁))
    (hζx₀_def : ζx₀ = (x₁ + x₂ - 2 * x₀) * (t₀ - t₁))
    (hζxx₀_def : ζxx₀ = -2 * (t₀ - t₁))
    (hζt₀_def : ζt₀ = (x₀ - x₁) * (x₂ - x₀))
    (hw₀_def : w₀ = (u x₀ t₀) ^ (-p) * deriv (u x₀) t₀)
    (hUx₀_def : Ux₀ = deriv (fun y ↦ (u y t₀) ^ (1 - p) / (1 - p)) x₀)
    (hUxx₀_def : Uxx₀ = deriv (deriv (fun y ↦ (u y t₀) ^ (1 - p) / (1 - p))) x₀)
    (hA₀_def : A₀ = a x₀ * (u x₀ t₀) ^ p)
    (hG₀_def : G₀ = p * a x₀ * (u x₀ t₀) ^ (-1 : ℝ) * (deriv (fun y ↦ u y t₀) x₀) ^ 2 +
      a x₀ * (u x₀ t₀ - η t₀))
    (hC1₀_def : C1₀ = a x₀ * (u x₀ t₀) ^ p - p * a x₀ * (u x₀ t₀) ^ p +
      p * a x₀ * (u x₀ t₀) ^ (p - 1) * η t₀ +
      p * (p - 1) * a x₀ * (u x₀ t₀) ^ (p - 2) * (deriv (fun y ↦ u y t₀) x₀) ^ 2)
    (hQ_def : Q_drift = 2 * p * a x₀ * (u x₀ t₀) ^ (p - 1) * deriv (fun y ↦ u y t₀) x₀ * ζ₀ -
      4 * A₀ * ζx₀)
    (hB_def : B_lin = ζ₀ ^ 2 * C1₀ + 2 * ζ₀ * ζt₀ - 2 * A₀ * ζx₀ ^ 2 -
      2 * A₀ * ζ₀ * ζxx₀ - 2 * ζx₀ * Q_drift) :
    w₀ = A₀ * Uxx₀ + G₀ ∧
      0 ≤ -2 * K * Q_drift * Ux₀ * (ζ₀ * Uxx₀) +
        ε * ζ₀ ^ 4 * p * (u x₀ t₀) ^ (p - 1) * w₀ ^ 2 +
        ε * B_lin * (ζ₀ ^ 2 * w₀) -
        ε * ζ₀ ^ 4 * a x₀ * deriv η t₀ +
        K * ζ₀ ^ 2 * (deriv (fun s ↦ (deriv (fun y ↦ (u y s) ^ (1 - p) / (1 - p)) x₀) ^ 2) t₀ -
          A₀ * deriv (deriv
            (fun y ↦ (deriv (fun z ↦ (u z t₀) ^ (1 - p) / (1 - p)) y) ^ 2)) x₀) := by
  have hp_pos : 0 < p := by linarith only [hp]
  have h1mp_ne : 1 - p ≠ 0 := by linarith only [hp]
  let U : ℝ → ℝ → ℝ := fun y s ↦ (u y s) ^ (1 - p) / (1 - p)
  let w : ℝ → ℝ → ℝ := fun y s ↦ (u y s) ^ (-p) * deriv (u y) s
  let ζ : ℝ → ℝ → ℝ := fun y s ↦ (y - x₁) * (x₂ - y) * (s - t₁)
  let Φ : ℝ → ℝ → ℝ := fun y s ↦ ε * (ζ y s) ^ 2 * w y s + K * (deriv (fun z ↦ U z s) y) ^ 2
  obtain ⟨wx₀, hwx₀_def⟩ : ∃ v : ℝ, v = deriv (fun y ↦ w y t₀) x₀ := ⟨_, rfl⟩
  have hζ₀ : ζ x₀ t₀ = ζ₀ := hζ₀_def.symm
  have hw₀ : w x₀ t₀ = w₀ := hw₀_def.symm
  have hUx₀ : deriv (fun z ↦ U z t₀) x₀ = Ux₀ := hUx₀_def.symm
  have hUxx₀ : deriv (deriv (fun z ↦ U z t₀)) x₀ = Uxx₀ := hUxx₀_def.symm
  have hA₀_pos : 0 < A₀ := hA₀_def ▸ mul_pos ha₀_pos (Real.rpow_pos_of_pos hu₀_pos _)
  have hU_sm : ContDiffAt ℝ ∞ (uncurry U) (x₀, t₀) :=
    (contDiffAt_rpow_of_ne hu_sm hu₀_pos.ne').div_const _
  have hw_sm : ContDiffAt ℝ ∞ (uncurry w) (x₀, t₀) :=
    (contDiffAt_rpow_of_ne hu_sm hu₀_pos.ne').mul
      (contDiffAt_infty.mpr fun n ↦ contDiffAt_deriv_time (k := n) (hu_sm.of_le (by simp)))
  have hUx_sm : ContDiffAt ℝ 5 (uncurry fun y s ↦ deriv (fun z ↦ U z s) y) (x₀, t₀) :=
    contDiffAt_deriv_space (k := 5) (hU_sm.of_le (by simp))
  have hw_sp_sm : ContDiffAt ℝ ∞ (fun y ↦ w y t₀) x₀ := contDiffAt_space hw_sm
  have hUx_sp_sm : ContDiffAt ℝ 5 (fun y ↦ deriv (fun z ↦ U z t₀) y) x₀ :=
    hUx_sm.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)
  have hζ_x_at : ∀ y, HasDerivAt (fun z ↦ ζ z t₀) ((x₁ + x₂ - 2 * y) * (t₀ - t₁)) y := fun y ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ z - x₁) 1 y := (hasDerivAt_id y).sub_const x₁
    have h2 : HasDerivAt (fun z : ℝ ↦ x₂ - z) (-1) y := by
      exact (((hasDerivAt_const y x₂).sub (hasDerivAt_id y)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    exact (((h1.mul h2).mul_const (t₀ - t₁)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hζ_x_d : HasDerivAt (fun y ↦ ζ y t₀) ζx₀ x₀ := hζx₀_def ▸ hζ_x_at x₀
  have hζ_xx_d : HasDerivAt (deriv (fun y ↦ ζ y t₀)) ζxx₀ x₀ := by
    have heq : deriv (fun y ↦ ζ y t₀) = fun y ↦ (x₁ + x₂ - 2 * y) * (t₀ - t₁) :=
      funext fun y ↦ (hζ_x_at y).deriv
    rw [heq, hζxx₀_def]
    have ha : HasDerivAt (fun y : ℝ ↦ x₁ + x₂ - 2 * y) (0 - 2) x₀ :=
      (hasDerivAt_const x₀ (x₁ + x₂)).sub (by simpa using (hasDerivAt_id x₀).const_mul 2)
    exact ((ha.mul_const (t₀ - t₁)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hζ_t_d : HasDerivAt (ζ x₀) ζt₀ t₀ := by
    rw [hζt₀_def]
    exact (((hasDerivAt_id t₀).sub_const t₁).const_mul
      ((x₀ - x₁) * (x₂ - x₀))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (mul_one _)
  have hstat : ε * ζ₀ ^ 2 * wx₀ = -2 * ε * ζ₀ * ζx₀ * w₀ - 2 * K * Ux₀ * Uxx₀ := by
    have h1 := ((hζ_x_d.pow 2).const_mul ε).mul ((hw_sp_sm.differentiableAt (by simp)).hasDerivAt)
    have h2 := (((hUx_sp_sm.differentiableAt (by decide)).hasDerivAt).pow 2).const_mul K
    have hsum : HasDerivAt (fun y ↦ Φ y t₀)
        (2 * ε * ζ₀ * ζx₀ * w₀ + ε * ζ₀ ^ 2 * wx₀ + 2 * K * Ux₀ * Uxx₀) x₀ := by
      refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
      · simp only [Φ, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
      · simp only [Pi.pow_apply, Nat.add_one_sub_one, pow_one]
        push_cast; rw [hζ₀, hw₀, ← hwx₀_def, hUx₀, hUxx₀]; ring
    have hΦx0' : deriv (fun y ↦ Φ y t₀) x₀ = 0 := hΦx0
    linarith only [hΦx0', hsum.deriv]
  have hΦt_eval : deriv (Φ x₀) t₀ = 2 * ε * ζ₀ * ζt₀ * w₀ + ε * ζ₀ ^ 2 * deriv (w x₀) t₀ +
      K * deriv (fun s ↦ (deriv (fun y ↦ U y s) x₀) ^ 2) t₀ := by
    have h1 := ((hζ_t_d.pow 2).const_mul ε).mul
      (((contDiffAt_time hw_sm).differentiableAt (by simp)).hasDerivAt)
    have hUx_t : ContDiffAt ℝ 5 (fun s ↦ deriv (fun y ↦ U y s) x₀) t₀ :=
      hUx_sm.comp t₀ (contDiffAt_const.prodMk contDiffAt_id)
    have h2 := ((hUx_t.pow 2).differentiableAt (by decide)).hasDerivAt.const_mul K
    have hsum : HasDerivAt (Φ x₀)
        (2 * ε * ζ₀ * ζt₀ * w₀ + ε * ζ₀ ^ 2 * deriv (w x₀) t₀ +
          K * deriv (fun s ↦ (deriv (fun y ↦ U y s) x₀) ^ 2) t₀) t₀ := by
      refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp only [Φ, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
      · simp only [Pi.pow_apply, Nat.add_one_sub_one, pow_one]
        push_cast; rw [hζ₀, hw₀]; ring
    exact hsum.deriv
  have hΦxx_eval : deriv (deriv (fun y ↦ Φ y t₀)) x₀ =
      ε * (2 * ζx₀ ^ 2 + 2 * ζ₀ * ζxx₀) * w₀ + 4 * ε * ζ₀ * ζx₀ * wx₀ +
        ε * ζ₀ ^ 2 * deriv (deriv (fun y ↦ w y t₀)) x₀ +
        K * deriv (deriv (fun y ↦ (deriv (fun z ↦ U z t₀) y) ^ 2)) x₀ := by
    have hζ_sp_sm : ContDiffAt ℝ 4 (fun y ↦ ζ y t₀) x₀ :=
      ((contDiffAt_id.sub contDiffAt_const).mul (contDiffAt_const.sub contDiffAt_id)).mul
        contDiffAt_const
    have hw_sp4 : ContDiffAt ℝ 4 (fun y ↦ w y t₀) x₀ := hw_sp_sm.of_le (by simp)
    have hUx_sp4 : ContDiffAt ℝ 4 (fun y ↦ deriv (fun z ↦ U z t₀) y) x₀ :=
      hUx_sp_sm.of_le (by decide)
    have hev_d1 : deriv (fun y ↦ Φ y t₀) =ᶠ[𝓝 x₀]
        fun y ↦ 2 * ε * ζ y t₀ * deriv (fun z ↦ ζ z t₀) y * w y t₀ +
          ε * (ζ y t₀) ^ 2 * deriv (fun z ↦ w z t₀) y +
          K * deriv (fun z ↦ (deriv (fun z' ↦ U z' t₀) z) ^ 2) y := by
      filter_upwards [hζ_sp_sm.eventually (by decide), hw_sp4.eventually (by decide),
        hUx_sp4.eventually (by decide)] with y hyζ hyw hyUx
      have h1 := (((hyζ.differentiableAt (by decide)).hasDerivAt.pow 2).const_mul ε).mul
        ((hyw.differentiableAt (by decide)).hasDerivAt)
      have h2 := ((hyUx.pow 2).differentiableAt (by decide)).hasDerivAt.const_mul K
      have hsum : HasDerivAt (fun z ↦ Φ z t₀)
          (2 * ε * ζ y t₀ * deriv (fun z ↦ ζ z t₀) y * w y t₀ +
            ε * (ζ y t₀) ^ 2 * deriv (fun z ↦ w z t₀) y +
            K * deriv (fun z ↦ (deriv (fun z' ↦ U z' t₀) z) ^ 2) y) y := by
        refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_deriv ?_
        · simp only [Φ, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
        · simp only [Pi.pow_apply, Nat.add_one_sub_one, pow_one]; push_cast; ring
      exact hsum.deriv
    rw [Filter.EventuallyEq.deriv_eq hev_d1]
    have hw1_sp_sm : ContDiffAt ℝ 3 (deriv (fun y ↦ w y t₀)) x₀ :=
      contDiffAt_deriv_1d (hw_sp_sm.of_le (by simp))
    have hUxSq_sp_sm : ContDiffAt ℝ 3 (fun y ↦ (deriv (fun z ↦ U z t₀) y) ^ 2) x₀ :=
      (hUx_sp4.of_le (by decide)).pow 2
    have hUxSq1_sp_sm : ContDiffAt ℝ 2 (deriv (fun y ↦ (deriv (fun z ↦ U z t₀) y) ^ 2)) x₀ :=
      contDiffAt_deriv_1d (hUxSq_sp_sm.of_le (by norm_cast))
    have ht1 := ((((hζ_sp_sm.differentiableAt (by decide)).hasDerivAt.const_mul (2 * ε)).mul
      hζ_xx_d).mul ((hw_sp4.differentiableAt (by decide)).hasDerivAt))
    have ht2 := ((((hζ_sp_sm.differentiableAt (by decide)).hasDerivAt.pow 2).const_mul ε).mul
      ((hw1_sp_sm.differentiableAt (by decide)).hasDerivAt))
    have ht3 := ((hUxSq1_sp_sm.differentiableAt (by decide)).hasDerivAt).const_mul K
    have hsum : HasDerivAt
        (fun y ↦ 2 * ε * ζ y t₀ * deriv (fun z ↦ ζ z t₀) y * w y t₀ +
          ε * (ζ y t₀) ^ 2 * deriv (fun z ↦ w z t₀) y +
          K * deriv (fun z ↦ (deriv (fun z' ↦ U z' t₀) z) ^ 2) y)
        (((2 * ε * deriv (fun y ↦ ζ y t₀) x₀ * deriv (fun y ↦ ζ y t₀) x₀ +
            2 * ε * ζ x₀ t₀ * ζxx₀) * w x₀ t₀ +
          (2 * ε * ζ x₀ t₀ * deriv (fun y ↦ ζ y t₀) x₀) * deriv (fun y ↦ w y t₀) x₀) +
         (ε * (2 * ζ x₀ t₀ ^ (2 - 1) * deriv (fun y ↦ ζ y t₀) x₀) * deriv (fun y ↦ w y t₀) x₀ +
          ε * (ζ x₀ t₀) ^ 2 * deriv (deriv (fun y ↦ w y t₀)) x₀) +
         K * deriv (deriv (fun y ↦ (deriv (fun z ↦ U z t₀) y) ^ 2)) x₀) x₀ := by
      refine (((ht1.add ht2).add ht3).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
      · simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
      · simp only [Pi.mul_apply, Pi.pow_apply, Nat.add_one_sub_one, pow_one]; push_cast; ring
    rw [hsum.deriv, hζ_x_d.deriv, hζ₀, hw₀, ← hwx₀_def]; ring
  have hw₀_eq_G₀ : w₀ = A₀ * Uxx₀ + G₀ := by
    rw [hw₀_def, hA₀_def, hUxx₀_def, hG₀_def, hpde_t t₀ ht₀_ioc]
    have hUxx_form : deriv (deriv (fun y ↦ (u y t₀) ^ (1 - p) / (1 - p))) x₀ =
        (u x₀ t₀) ^ (-p) * deriv (deriv (fun y ↦ u y t₀)) x₀ -
          p * (u x₀ t₀) ^ (-p - 1) * (deriv (fun y ↦ u y t₀) x₀) ^ 2 := by
      have hux_sm := contDiffAt_space hu_sm
      have hux4 : ContDiffAt ℝ 4 (fun y ↦ u y t₀) x₀ := hux_sm.of_le (by simp)
      have hux1_sm : ContDiffAt ℝ 4 (deriv (fun y ↦ u y t₀)) x₀ :=
        contDiffAt_deriv_1d (hux_sm.of_le (by simp))
      have hev : deriv (fun y ↦ (u y t₀) ^ (1 - p) / (1 - p)) =ᶠ[𝓝 x₀]
          fun y ↦ (u y t₀) ^ (-p) * deriv (fun z ↦ u z t₀) y := by
        filter_upwards [hux_sm.continuousAt.eventually (lt_mem_nhds hu₀_pos),
          hux4.eventually (by decide)] with y hy hyu
        have hd : HasDerivAt (fun z ↦ (u z t₀) ^ (1 - p) / (1 - p))
            ((1 - p) * (u y t₀) ^ (1 - p - 1) * deriv (fun z ↦ u z t₀) y / (1 - p)) y :=
          (((Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hy.ne')).comp y
            ((hyu.differentiableAt (by decide)).hasDerivAt)).div_const (1 - p))
        rw [hd.deriv, show 1 - p - 1 = -p by ring]; field_simp [h1mp_ne]
      rw [Filter.EventuallyEq.deriv_eq hev]
      have hd1 := ((hux_sm.differentiableAt (by simp)).hasDerivAt).rpow_const
        (p := -p) (Or.inl hu₀_pos.ne')
      have hd2 := (hux1_sm.differentiableAt (by decide)).hasDerivAt
      convert (hd1.mul hd2).deriv using 1; ring
    rw [hUxx_form]
    have h1 : (u x₀ t₀) ^ (-p) * (u x₀ t₀) ^ p = 1 := by
      rw [← Real.rpow_add hu₀_pos, neg_add_cancel, Real.rpow_zero]
    have h2 : (u x₀ t₀) ^ p * (u x₀ t₀) ^ (-p) = 1 := by
      rw [← Real.rpow_add hu₀_pos, add_neg_cancel, Real.rpow_zero]
    have h3 : (u x₀ t₀) ^ p * (u x₀ t₀) ^ (-p - 1) = (u x₀ t₀) ^ (-1 : ℝ) := by
      have hexp : p + (-p - 1) = -1 := by ring
      rw [← Real.rpow_add hu₀_pos, hexp]
    calc (u x₀ t₀) ^ (-p) * (a x₀ * (u x₀ t₀) ^ p *
          (deriv (deriv (fun y ↦ u y t₀)) x₀ + u x₀ t₀ - η t₀))
        = a x₀ * ((u x₀ t₀) ^ (-p) * (u x₀ t₀) ^ p) *
            (deriv (deriv (fun y ↦ u y t₀)) x₀ + u x₀ t₀ - η t₀) := by ring
      _ = a x₀ * (deriv (deriv (fun y ↦ u y t₀)) x₀ + u x₀ t₀ - η t₀) := by rw [h1, mul_one]
      _ = a x₀ * ((u x₀ t₀) ^ p * (u x₀ t₀) ^ (-p)) * deriv (deriv (fun y ↦ u y t₀)) x₀ -
            p * a x₀ * ((u x₀ t₀) ^ p * (u x₀ t₀) ^ (-p - 1)) * (deriv (fun y ↦ u y t₀) x₀) ^ 2 +
            p * a x₀ * (u x₀ t₀) ^ (-1 : ℝ) * (deriv (fun y ↦ u y t₀) x₀) ^ 2 +
            a x₀ * (u x₀ t₀ - η t₀) := by rw [h2, h3]; ring
      _ = _ := by ring
  refine ⟨hw₀_eq_G₀, ?_⟩
  have hΦt0' : 0 ≤ deriv (Φ x₀) t₀ := hΦt0
  have hΦxx0' : deriv (deriv (fun y ↦ Φ y t₀)) x₀ ≤ 0 := hΦxx0
  have hA_mul_xx : A₀ * deriv (deriv (fun y ↦ Φ y t₀)) x₀ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hA₀_pos.le hΦxx0'
  have hLΦ : 0 ≤ deriv (Φ x₀) t₀ - A₀ * deriv (deriv (fun y ↦ Φ y t₀)) x₀ :=
    sub_nonneg.mpr (hA_mul_xx.trans hΦt0')
  have hw_pde := interior_w_pde ht₁₂ ht₀_ioc hu_pos_ioc hu_sm hη_sm hpde_t
  have hw_pde' : deriv (w x₀) t₀ = A₀ * deriv (deriv (fun y ↦ w y t₀)) x₀ +
      2 * p * a x₀ * (u x₀ t₀) ^ (p - 1) * deriv (fun y ↦ u y t₀) x₀ * wx₀ +
      p * (u x₀ t₀) ^ (p - 1) * w₀ ^ 2 + C1₀ * w₀ - a x₀ * deriv η t₀ := by
    have h := eq_add_of_sub_eq hw_pde
    rw [hA₀_def, hC1₀_def, hwx₀_def, ← hw₀]
    linarith only [h]
  have hL_id : ζ₀ ^ 2 * (deriv (Φ x₀) t₀ - A₀ * deriv (deriv (fun y ↦ Φ y t₀)) x₀) =
      -2 * K * Q_drift * Ux₀ * (ζ₀ * Uxx₀) +
      ε * ζ₀ ^ 4 * p * (u x₀ t₀) ^ (p - 1) * w₀ ^ 2 +
      ε * B_lin * (ζ₀ ^ 2 * w₀) -
      ε * ζ₀ ^ 4 * a x₀ * deriv η t₀ +
      K * ζ₀ ^ 2 * (deriv (fun s ↦ (deriv (fun y ↦ U y s) x₀) ^ 2) t₀ -
        A₀ * deriv (deriv (fun y ↦ (deriv (fun z ↦ U z t₀) y) ^ 2)) x₀) := by
    rw [hΦt_eval, hΦxx_eval, hw_pde']
    have hsplit : ζ₀ ^ 2 * (2 * ε * ζ₀ * ζt₀ * w₀ +
          ε * ζ₀ ^ 2 * (A₀ * deriv (deriv (fun y ↦ w y t₀)) x₀ +
            2 * p * a x₀ * (u x₀ t₀) ^ (p - 1) * deriv (fun y ↦ u y t₀) x₀ * wx₀ +
            p * (u x₀ t₀) ^ (p - 1) * w₀ ^ 2 + C1₀ * w₀ - a x₀ * deriv η t₀) +
          K * deriv (fun s ↦ (deriv (fun y ↦ U y s) x₀) ^ 2) t₀ -
          A₀ * (ε * (2 * ζx₀ ^ 2 + 2 * ζ₀ * ζxx₀) * w₀ + 4 * ε * ζ₀ * ζx₀ * wx₀ +
            ε * ζ₀ ^ 2 * deriv (deriv (fun y ↦ w y t₀)) x₀ +
            K * deriv (deriv (fun y ↦ (deriv (fun z ↦ U z t₀) y) ^ 2)) x₀)) =
        Q_drift * ζ₀ * (ε * ζ₀ ^ 2 * wx₀) +
          ε * ζ₀ ^ 4 * p * (u x₀ t₀) ^ (p - 1) * w₀ ^ 2 +
          ε * (ζ₀ ^ 2 * C1₀ + 2 * ζ₀ * ζt₀ - 2 * A₀ * ζx₀ ^ 2 - 2 * A₀ * ζ₀ * ζxx₀) *
            (ζ₀ ^ 2 * w₀) -
          ε * ζ₀ ^ 4 * a x₀ * deriv η t₀ +
          K * ζ₀ ^ 2 * (deriv (fun s ↦ (deriv (fun y ↦ U y s) x₀) ^ 2) t₀ -
            A₀ * deriv (deriv (fun y ↦ (deriv (fun z ↦ U z t₀) y) ^ 2)) x₀) := by
      rw [hQ_def]; ring
    rw [hsplit, hstat, hB_def]; ring
  have hnonneg : 0 ≤ ζ₀ ^ 2 * (deriv (Φ x₀) t₀ - A₀ * deriv (deriv (fun y ↦ Φ y t₀)) x₀) :=
    mul_nonneg (sq_nonneg _) hLΦ
  rw [hL_id] at hnonneg
  exact hnonneg

private lemma interior_w_max_algebra
    {ε p u₀ ux₀ a₀ η₀ η'₀ ζ₀ ζx₀ ζxx₀ ζt₀ w₀ Ux₀ Uxx₀ A₀ G₀ C1₀ Q_drift B_lin U_term : ℝ}
    {u_min M₀ M₁ a_min a_max M_η M_η' A_min A_max M_Ux M_G C_U0 : ℝ}
    {M_ζ M_ζx M_ζxx M_ζt M_C1 C_2 C_3 C_4 C_5 C_6 C_7 K C_8 C_9 : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hp : 2 ≤ p)
    (hu_min : 0 < u_min) (ha_min : 0 < a_min)
    (hM₁ : 0 ≤ M₁) (ha_max : a_min ≤ a_max) (_hMη : 0 ≤ M_η) (_hMη' : 0 ≤ M_η')
    (hAmin_def : A_min = a_min * u_min ^ p) (hAmax_def : A_max = a_max * M₀ ^ p)
    (hMUx_def : M_Ux = u_min ^ (-p) * M₁)
    (hMG_def : M_G = p * a_max * u_min ^ (-1 : ℝ) * M₁ ^ 2 + a_max * (M₀ + M_η))
    (hMζ_nn : 0 ≤ M_ζ) (hMζx_nn : 0 ≤ M_ζx) (_hMζxx_nn : 0 ≤ M_ζxx) (_hMζt_nn : 0 ≤ M_ζt)
    (hMC1_def : M_C1 = a_max * M₀ ^ p + p * a_max * M₀ ^ p +
      p * a_max * M₀ ^ (p - 1) * M_η + p * (p - 1) * a_max * M₀ ^ (p - 2) * M₁ ^ 2)
    (hC2_def : C_2 = (2 * p * a_max * M₀ ^ (p - 1) * M₁ * M_ζ + 4 * A_max * M_ζx) * M_Ux)
    (hC3_def : C_3 = 4 * C_2 ^ 2 / A_min)
    (hC4_def : C_4 = M_ζ ^ 2 * p * M₀ ^ (p - 1))
    (hC5_def : C_5 = M_ζ ^ 2 * M_C1 + 2 * M_ζ * M_ζt + 2 * A_max * M_ζx ^ 2 +
      2 * A_max * M_ζ * M_ζxx +
      2 * M_ζx * (2 * p * a_max * M₀ ^ (p - 1) * M₁ * M_ζ + 4 * A_max * M_ζx))
    (hC6_def : C_6 = C_5 ^ 2 * M_ζ ^ 2 / 2)
    (hC7_def : C_7 = M_ζ ^ 4 * a_max * M_η')
    (hK_ge1 : 1 ≤ K) (hK_bound : (8 * A_max / 3) * (C_4 + 3 / 2) ≤ K)
    (hC8_def : C_8 = K * (C_3 + C_U0 * M_ζ ^ 2) + C_6 + C_7 +
      (3 * K / (4 * A_max)) * M_G ^ 2 * M_ζ ^ 2)
    (hC9_def : C_9 = M_ζ * Real.sqrt (max 0 C_8) + K * M_Ux ^ 2)
    (hCU0_nn : 0 ≤ C_U0)
    (hu_bd : u_min ≤ u₀ ∧ u₀ ≤ M₀ ∧ |ux₀| ≤ M₁)
    (ha_bd : a_min ≤ a₀ ∧ a₀ ≤ a_max)
    (hη_bd : |η₀| ≤ M_η ∧ |η'₀| ≤ M_η')
    (hA₀_def : A₀ = a₀ * u₀ ^ p)
    (hG₀_def : G₀ = p * a₀ * u₀ ^ (-1 : ℝ) * ux₀ ^ 2 + a₀ * (u₀ - η₀))
    (hC1₀_def : C1₀ = a₀ * u₀ ^ p - p * a₀ * u₀ ^ p +
      p * a₀ * u₀ ^ (p - 1) * η₀ + p * (p - 1) * a₀ * u₀ ^ (p - 2) * ux₀ ^ 2)
    (hQ_def : Q_drift = 2 * p * a₀ * u₀ ^ (p - 1) * ux₀ * ζ₀ - 4 * A₀ * ζx₀)
    (hB_def : B_lin = ζ₀ ^ 2 * C1₀ + 2 * ζ₀ * ζt₀ - 2 * A₀ * ζx₀ ^ 2 -
      2 * A₀ * ζ₀ * ζxx₀ - 2 * ζx₀ * Q_drift)
    (hUx₀_abs : |Ux₀| ≤ M_Ux)
    (hU_term : U_term ≤ -A₀ * Uxx₀ ^ 2 + C_U0)
    (hζ₀_pos : 0 < ζ₀) (hζ_le : ζ₀ ≤ M_ζ)
    (hζx_abs : |ζx₀| ≤ M_ζx) (hζxx_abs : |ζxx₀| ≤ M_ζxx) (hζt_abs : |ζt₀| ≤ M_ζt)
    (hw₀_eq_G₀ : w₀ = A₀ * Uxx₀ + G₀)
    (hmax_ineq : 0 ≤ -2 * K * Q_drift * Ux₀ * (ζ₀ * Uxx₀) +
      ε * ζ₀ ^ 4 * p * u₀ ^ (p - 1) * w₀ ^ 2 +
      ε * B_lin * (ζ₀ ^ 2 * w₀) - ε * ζ₀ ^ 4 * a₀ * η'₀ + K * ζ₀ ^ 2 * U_term) :
    ε * ζ₀ ^ 2 * w₀ + K * Ux₀ ^ 2 ≤ C_9 := by
  have hp_pos : 0 < p := by linarith only [hp]
  have hp1_nn : 0 ≤ p - 1 := by linarith only [hp]
  have hp2_nn : 0 ≤ p - 2 := by linarith only [hp]
  have hu₀_pos : 0 < u₀ := hu_min.trans_le hu_bd.1
  have ha₀_pos : 0 < a₀ := ha_min.trans_le ha_bd.1
  have ha_max_nn : 0 ≤ a_max := ha_min.le.trans ha_max
  have hM0_nn : 0 ≤ M₀ := hu₀_pos.le.trans hu_bd.2.1
  have hM0p : 0 ≤ M₀ ^ p := Real.rpow_nonneg hM0_nn _
  have hM0p1 : 0 ≤ M₀ ^ (p - 1) := Real.rpow_nonneg hM0_nn _
  have hM0p2 : 0 ≤ M₀ ^ (p - 2) := Real.rpow_nonneg hM0_nn _
  have hAmin_pos : 0 < A_min := hAmin_def ▸ mul_pos ha_min (Real.rpow_pos_of_pos hu_min _)
  have hAmax_pos : 0 < A_max :=
    hAmax_def ▸ mul_pos (ha_min.trans_le ha_max)
      (Real.rpow_pos_of_pos (hu₀_pos.trans_le hu_bd.2.1) _)
  have hK_nn : 0 ≤ K := zero_le_one.trans hK_ge1
  have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hζ₂_le : ζ₀ ^ 2 ≤ M_ζ ^ 2 := pow_le_pow_left₀ hζ₀_pos.le hζ_le 2
  have hA₀_pos : 0 < A₀ := hA₀_def ▸ mul_pos ha₀_pos (Real.rpow_pos_of_pos hu₀_pos _)
  have hA₀_le : A₀ ≤ A_max := hA₀_def ▸ hAmax_def ▸ mul_le_mul ha_bd.2
    (Real.rpow_le_rpow hu₀_pos.le hu_bd.2.1 hp_pos.le) (Real.rpow_nonneg hu₀_pos.le _) ha_max_nn
  have hA₀_ge : A_min ≤ A₀ := hA₀_def ▸ hAmin_def ▸ mul_le_mul ha_bd.1
    (Real.rpow_le_rpow hu_min.le hu_bd.1 hp_pos.le) (Real.rpow_nonneg hu_min.le _) ha₀_pos.le
  have ha_abs₀ : |a₀| ≤ a_max := (abs_of_pos ha₀_pos).symm ▸ ha_bd.2
  have hu_abs₀ : |u₀| ≤ M₀ := (abs_of_pos hu₀_pos).symm ▸ hu_bd.2.1
  have hG₀_abs : |G₀| ≤ M_G := by
    rw [hG₀_def, hMG_def]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp_pos,
        abs_of_nonneg (Real.rpow_nonneg hu₀_pos.le _), abs_pow]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha_abs₀ hp_pos.le)
        (rpow_neg_le_of_bounds hu_min hu_bd.1 zero_le_one)
        (Real.rpow_nonneg hu₀_pos.le _) (by positivity))
        (pow_le_pow_left₀ (abs_nonneg _) hu_bd.2.2 2) (sq_nonneg _) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul ha_abs₀ ((abs_sub _ _).trans (add_le_add hu_abs₀ hη_bd.1))
        (abs_nonneg _) ha_max_nn
  have hC1₀_abs : |C1₀| ≤ M_C1 := by
    rw [hC1₀_def, hMC1_def]
    refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_sub _ _) le_rfl)) le_rfl)).trans ?_
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
    · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hu₀_pos.le _)]
      exact mul_le_mul ha_abs₀ (Real.rpow_le_rpow hu₀_pos.le hu_bd.2.1 hp_pos.le)
        (Real.rpow_nonneg hu₀_pos.le _) ha_max_nn
    · rw [abs_mul, abs_mul, abs_of_pos hp_pos, abs_of_nonneg (Real.rpow_nonneg hu₀_pos.le _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ha_abs₀ hp_pos.le)
        (Real.rpow_le_rpow hu₀_pos.le hu_bd.2.1 hp_pos.le)
        (Real.rpow_nonneg hu₀_pos.le _) (by positivity)
    · rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp_pos,
        abs_of_nonneg (Real.rpow_nonneg hu₀_pos.le _)]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha_abs₀ hp_pos.le)
        (Real.rpow_le_rpow hu₀_pos.le hu_bd.2.1 hp1_nn)
        (Real.rpow_nonneg hu₀_pos.le _) (by positivity)) hη_bd.1 (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hp_pos, abs_of_nonneg hp1_nn,
        abs_of_nonneg (Real.rpow_nonneg hu₀_pos.le _), abs_pow]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha_abs₀ (by positivity))
        (Real.rpow_le_rpow hu₀_pos.le hu_bd.2.1 hp2_nn)
        (Real.rpow_nonneg hu₀_pos.le _) (by positivity))
        (pow_le_pow_left₀ (abs_nonneg _) hu_bd.2.2 2) (sq_nonneg _) (by positivity)
  have hQ_only : |Q_drift| ≤ 2 * p * a_max * M₀ ^ (p - 1) * M₁ * M_ζ + 4 * A_max * M_ζx := by
    rw [hQ_def]; refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * p),
        abs_of_nonneg (Real.rpow_nonneg hu₀_pos.le _), abs_of_pos hζ₀_pos]
      exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha_abs₀ (by positivity))
        (Real.rpow_le_rpow hu₀_pos.le hu_bd.2.1 hp1_nn)
        (Real.rpow_nonneg hu₀_pos.le _) (by positivity))
        hu_bd.2.2 (abs_nonneg _) (by positivity)) hζ_le hζ₀_pos.le (by positivity)
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hA₀_pos]
      have h4 := mul_le_mul_of_nonneg_left (mul_le_mul hA₀_le hζx_abs (abs_nonneg _) hAmax_pos.le)
        (by norm_num : (0 : ℝ) ≤ 4)
      linarith only [h4]
  have hMUx_nn : 0 ≤ M_Ux := hMUx_def ▸ mul_nonneg (Real.rpow_nonneg hu_min.le _) hM₁
  have hQ_abs : |Q_drift * Ux₀| ≤ C_2 := by
    rw [hC2_def, abs_mul]
    exact mul_le_mul hQ_only hUx₀_abs (abs_nonneg _) (by positivity)
  have hBlin_abs : |B_lin| ≤ C_5 := by
    rw [hB_def, hC5_def]
    refine ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)) ?_))
    · rw [abs_mul, abs_pow, abs_of_pos hζ₀_pos]
      exact mul_le_mul hζ₂_le hC1₀_abs (abs_nonneg _) (sq_nonneg _)
    · rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hζ₀_pos]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hζ_le two_pos.le) hζt_abs (abs_nonneg _)
        (mul_nonneg two_pos.le hMζ_nn)
    · rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hA₀_pos, abs_pow]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hA₀_le two_pos.le)
        (pow_le_pow_left₀ (abs_nonneg _) hζx_abs 2) (sq_nonneg _)
        (mul_nonneg two_pos.le hAmax_pos.le)
    · rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hA₀_pos, abs_of_pos hζ₀_pos]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hA₀_le two_pos.le)
        hζ_le hζ₀_pos.le (mul_nonneg two_pos.le hAmax_pos.le)) hζxx_abs (abs_nonneg _)
        (mul_nonneg (mul_nonneg two_pos.le hAmax_pos.le) hMζ_nn)
    · rw [abs_mul, abs_mul, abs_of_pos two_pos]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hζx_abs two_pos.le) hQ_only (abs_nonneg _)
        (mul_nonneg two_pos.le hMζx_nn)
  have hC5_nn : 0 ≤ C_5 := (abs_nonneg B_lin).trans hBlin_abs
  have hpiece1 : -2 * K * Q_drift * Ux₀ * (ζ₀ * Uxx₀) ≤
      (1 / 4) * K * A₀ * (ζ₀ * Uxx₀) ^ 2 + K * C_3 := by
    have hsq : 0 ≤ (1 / 4) * K * A₀ * (ζ₀ * Uxx₀ + 4 * Q_drift * Ux₀ / A₀) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK_nn) hA₀_pos.le) (sq_nonneg _)
    have hident : (1 / 4) * K * A₀ * (ζ₀ * Uxx₀ + 4 * Q_drift * Ux₀ / A₀) ^ 2 =
        (1 / 4) * K * A₀ * (ζ₀ * Uxx₀) ^ 2 + 2 * K * Q_drift * Ux₀ * (ζ₀ * Uxx₀) +
          K * (4 * (Q_drift * Ux₀) ^ 2 / A₀) := by field_simp [hA₀_pos.ne']; ring
    have hqsq : (Q_drift * Ux₀) ^ 2 ≤ C_2 ^ 2 := by
      rw [← sq_abs (Q_drift * Ux₀)]; exact pow_le_pow_left₀ (abs_nonneg _) hQ_abs 2
    have hdiv_le : 4 * (Q_drift * Ux₀) ^ 2 / A₀ ≤ C_3 := by
      rw [hC3_def]
      exact div_le_div₀ (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hqsq (by norm_num)) hAmin_pos hA₀_ge
    have hKdiv := mul_le_mul_of_nonneg_left hdiv_le hK_nn
    linarith only [hsq, hident, hKdiv]
  have hpiece2 : ε * ζ₀ ^ 4 * p * u₀ ^ (p - 1) * w₀ ^ 2 ≤ C_4 * (ζ₀ ^ 2 * w₀ ^ 2) := by
    have h1 : ε * ζ₀ ^ 4 * p * u₀ ^ (p - 1) * w₀ ^ 2 ≤
        |ε * ζ₀ ^ 4 * p * u₀ ^ (p - 1) * w₀ ^ 2| := le_abs_self _
    rw [abs_mul, abs_mul, abs_mul, abs_mul, hε_abs, one_mul,
      abs_pow, abs_of_pos hζ₀_pos, abs_of_pos hp_pos,
      abs_of_nonneg (Real.rpow_nonneg hu₀_pos.le _), abs_of_nonneg (sq_nonneg w₀)] at h1
    rw [hC4_def]
    refine h1.trans ?_
    calc ζ₀ ^ 4 * p * u₀ ^ (p - 1) * w₀ ^ 2
        = (ζ₀ ^ 2 * p * u₀ ^ (p - 1)) * (ζ₀ ^ 2 * w₀ ^ 2) := by ring
      _ ≤ (M_ζ ^ 2 * p * M₀ ^ (p - 1)) * (ζ₀ ^ 2 * w₀ ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_right hζ₂_le hp_pos.le)
              (Real.rpow_le_rpow hu₀_pos.le hu_bd.2.1 hp1_nn)
              (Real.rpow_nonneg hu₀_pos.le _) (mul_nonneg (sq_nonneg _) hp_pos.le))
            (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hpiece3 : ε * B_lin * (ζ₀ ^ 2 * w₀) ≤ (1 / 2) * (ζ₀ ^ 2 * w₀ ^ 2) + C_6 := by
    have h1 : ε * B_lin * (ζ₀ ^ 2 * w₀) ≤ |ε * B_lin * (ζ₀ ^ 2 * w₀)| := le_abs_self _
    rw [abs_mul, abs_mul, hε_abs, one_mul, abs_mul, abs_pow, abs_of_pos hζ₀_pos] at h1
    have hb_mul : |B_lin| * (ζ₀ ^ 2 * |w₀|) ≤ C_5 * (ζ₀ ^ 2 * |w₀|) :=
      mul_le_mul_of_nonneg_right hBlin_abs (mul_nonneg (sq_nonneg _) (abs_nonneg _))
    have hsq : 0 ≤ (1 / 2) * (ζ₀ * (|w₀| - C_5)) ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    have hid : (1 / 2) * (ζ₀ * (|w₀| - C_5)) ^ 2 =
        (1 / 2) * (ζ₀ ^ 2 * |w₀| ^ 2) + C_5 ^ 2 * ζ₀ ^ 2 / 2 - C_5 * (ζ₀ ^ 2 * |w₀|) := by ring
    have h_amgm : C_5 * (ζ₀ ^ 2 * |w₀|) ≤ (1 / 2) * (ζ₀ ^ 2 * w₀ ^ 2) + C_5 ^ 2 * ζ₀ ^ 2 / 2 := by
      rw [← sq_abs w₀]; linarith only [hsq, hid]
    have h_c6 : C_5 ^ 2 * ζ₀ ^ 2 / 2 ≤ C_6 := by
      rw [hC6_def]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hζ₂_le (sq_nonneg _)) (by norm_num)
    linarith only [h1, hb_mul, h_amgm, h_c6]
  have hpiece4 : -ε * ζ₀ ^ 4 * a₀ * η'₀ ≤ C_7 := by
    have h1 : -ε * ζ₀ ^ 4 * a₀ * η'₀ ≤ |-ε * ζ₀ ^ 4 * a₀ * η'₀| := le_abs_self _
    rw [abs_mul, abs_mul, abs_mul, abs_neg, hε_abs, one_mul, abs_pow, abs_of_pos hζ₀_pos] at h1
    rw [hC7_def]
    have hζ4 : ζ₀ ^ 4 ≤ M_ζ ^ 4 := pow_le_pow_left₀ hζ₀_pos.le hζ_le 4
    have hMζ4 : 0 ≤ M_ζ ^ 4 := pow_nonneg hMζ_nn 4
    exact h1.trans (mul_le_mul (mul_le_mul hζ4 ha_abs₀ (abs_nonneg _) hMζ4)
      hη_bd.2 (abs_nonneg _) (mul_nonneg hMζ4 ha_max_nn))
  have hpiece5 : K * ζ₀ ^ 2 * U_term ≤ -K * A₀ * (ζ₀ * Uxx₀) ^ 2 + K * C_U0 * M_ζ ^ 2 := by
    have h1 : K * ζ₀ ^ 2 * U_term ≤ K * ζ₀ ^ 2 * (-A₀ * Uxx₀ ^ 2 + C_U0) :=
      mul_le_mul_of_nonneg_left hU_term (mul_nonneg hK_nn (sq_nonneg ζ₀))
    have h2 : K * ζ₀ ^ 2 * C_U0 ≤ K * C_U0 * M_ζ ^ 2 := by
      have : K * ζ₀ ^ 2 * C_U0 = (K * C_U0) * ζ₀ ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hζ₂_le (mul_nonneg hK_nn hCU0_nn)
    have h3 : K * ζ₀ ^ 2 * (-A₀ * Uxx₀ ^ 2 + C_U0) =
        -K * A₀ * (ζ₀ * Uxx₀) ^ 2 + K * ζ₀ ^ 2 * C_U0 := by ring
    linarith only [h1, h2, h3]
  have hcomb : 0 ≤ -(3 / 4) * K * A₀ * (ζ₀ * Uxx₀) ^ 2 +
      (C_4 + 1 / 2) * (ζ₀ ^ 2 * w₀ ^ 2) + K * (C_3 + C_U0 * M_ζ ^ 2) + C_6 + C_7 := by
    linarith only [hmax_ineq, hpiece1, hpiece2, hpiece3, hpiece4, hpiece5]
  have hMG_nn : 0 ≤ M_G := (abs_nonneg G₀).trans hG₀_abs
  have hw_to_Uxx : w₀ ^ 2 ≤ 2 * A_max * (A₀ * Uxx₀ ^ 2) + 2 * M_G ^ 2 := by
    have hsq1 : w₀ ^ 2 ≤ 2 * (A₀ * Uxx₀) ^ 2 + 2 * G₀ ^ 2 := by
      have hnn : 0 ≤ (A₀ * Uxx₀ - G₀) ^ 2 := sq_nonneg _
      have hid : (A₀ * Uxx₀ + G₀) ^ 2 =
          2 * (A₀ * Uxx₀) ^ 2 + 2 * G₀ ^ 2 - (A₀ * Uxx₀ - G₀) ^ 2 := by
        ring
      rw [hw₀_eq_G₀]; linarith only [hnn, hid]
    have hG2 : G₀ ^ 2 ≤ M_G ^ 2 := by
      rw [← sq_abs G₀]; exact pow_le_pow_left₀ (abs_nonneg _) hG₀_abs 2
    have hA2 : (A₀ * Uxx₀) ^ 2 ≤ A_max * (A₀ * Uxx₀ ^ 2) := by
      have : (A₀ * Uxx₀) ^ 2 = A₀ * (A₀ * Uxx₀ ^ 2) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hA₀_le (mul_nonneg hA₀_pos.le (sq_nonneg _))
    linarith only [hsq1, hG2, hA2]
  have hK_absorb : C_4 + 3 / 2 ≤ 3 * K / (8 * A_max) := by
    have hmul := mul_le_mul_of_nonneg_left hK_bound
      (by positivity : (0 : ℝ) ≤ 3 / (8 * A_max))
    have hcancel : 3 / (8 * A_max) * (8 * A_max / 3 * (C_4 + 3 / 2)) = C_4 + 3 / 2 := by
      field_simp [hAmax_pos.ne']
    have hdiv : 3 / (8 * A_max) * K = 3 * K / (8 * A_max) := by ring
    linarith only [hmul, hcancel, hdiv]
  have hUxx_to_w : -(3 / 4) * K * A₀ * (ζ₀ * Uxx₀) ^ 2 ≤
      -(3 * K / (8 * A_max)) * (ζ₀ ^ 2 * w₀ ^ 2) +
        (3 * K / (4 * A_max)) * M_G ^ 2 * M_ζ ^ 2 := by
    have hcoeff_nn : 0 ≤ (3 * K / (8 * A_max)) * ζ₀ ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hK_nn)
        (mul_nonneg (by norm_num) hAmax_pos.le)) (sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left hw_to_Uxx hcoeff_nn
    have hident : (3 * K / (8 * A_max)) * ζ₀ ^ 2 * (2 * A_max * (A₀ * Uxx₀ ^ 2)) =
        (3 / 4) * K * A₀ * (ζ₀ * Uxx₀) ^ 2 := by field_simp [hAmax_pos.ne']; ring
    have hident2 : (3 * K / (8 * A_max)) * ζ₀ ^ 2 * (2 * M_G ^ 2) =
        ((3 * K / (4 * A_max)) * M_G ^ 2) * ζ₀ ^ 2 := by ring
    rw [mul_add, hident, hident2] at h1
    have hmul_ζ : ((3 * K / (4 * A_max)) * M_G ^ 2) * ζ₀ ^ 2 ≤
        (3 * K / (4 * A_max)) * M_G ^ 2 * M_ζ ^ 2 :=
      mul_le_mul_of_nonneg_left hζ₂_le (mul_nonneg
        (div_nonneg (mul_nonneg (by norm_num) hK_nn) (mul_nonneg (by norm_num) hAmax_pos.le))
        (sq_nonneg _))
    linarith only [h1, hmul_ζ]
  have hζw_sq_le : ζ₀ ^ 2 * w₀ ^ 2 ≤ C_8 := by
    have h1 : (3 * K / (8 * A_max) - (C_4 + 1 / 2)) * (ζ₀ ^ 2 * w₀ ^ 2) ≤ C_8 := by
      rw [hC8_def]; linarith only [hcomb, hUxx_to_w]
    have h2 : 1 * (ζ₀ ^ 2 * w₀ ^ 2) ≤
        (3 * K / (8 * A_max) - (C_4 + 1 / 2)) * (ζ₀ ^ 2 * w₀ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hK_absorb])
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith only [h1, h2]
  have hζw_abs : |ζ₀ * w₀| ≤ Real.sqrt (max 0 C_8) := by
    rw [← Real.sqrt_sq (abs_nonneg (ζ₀ * w₀)), sq_abs]
    exact Real.sqrt_le_sqrt (by linarith only [hζw_sq_le, le_max_right (0 : ℝ) C_8])
  rw [hC9_def]
  have h1 : ε * ζ₀ ^ 2 * w₀ ≤ M_ζ * Real.sqrt (max 0 C_8) := by
    calc ε * ζ₀ ^ 2 * w₀ ≤ |ε * ζ₀ ^ 2 * w₀| := le_abs_self _
      _ = ζ₀ * |ζ₀ * w₀| := by
          rw [abs_mul, abs_mul, hε_abs, one_mul, abs_pow, sq, mul_assoc, ← abs_mul,
            abs_of_pos hζ₀_pos]
      _ ≤ M_ζ * Real.sqrt (max 0 C_8) :=
          mul_le_mul hζ_le hζw_abs (abs_nonneg _) hMζ_nn
  have h2 : K * Ux₀ ^ 2 ≤ K * M_Ux ^ 2 := mul_le_mul_of_nonneg_left
    (by rw [← sq_abs Ux₀]; exact pow_le_pow_left₀ (abs_nonneg _) hUx₀_abs 2) hK_nn
  linarith only [h1, h2]

/-- **1D Interior Time-Derivative Bernstein Estimate**: bounds `|∂_t u|` on `[x₁', x₂'] × [t₁', t₂]`
uniformly in terms of `(x₁, x₂, t₁, t₂, x₁', x₂', t₁', p, u_min, M₀, M₁, a_min, a_max, M_a, M_η,
M_η')` (independent of `u, a, η`) for any smooth positive solution of
`u_t = a(x) u^p (u_{xx} + u - η(t))` (`p ≥ 2`). -/
theorem interior_time_deriv_bound
    {x₁ x₂ t₁ t₂ x₁' x₂' t₁' p u_min M₀ M₁ a_min a_max M_a M_η M_η' : ℝ}
    (hx₁₂ : x₁ < x₂) (ht₁₂ : t₁ < t₂)
    (hx₁' : x₁' ∈ Ioo x₁ x₂) (hx₂' : x₂' ∈ Ioo x₁' x₂) (ht₁' : t₁' ∈ Ioo t₁ t₂)
    (hp : 2 ≤ p)
    (hu_min : 0 < u_min) (ha_min : 0 < a_min)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (ha_max : a_min ≤ a_max)
    (hMa : 0 ≤ M_a) (hMη : 0 ≤ M_η) (hMη' : 0 ≤ M_η') :
    ∃ M_t ≥ 0,
      ∀ (u : ℝ → ℝ → ℝ) (a η : ℝ → ℝ),
        (∀ z ∈ Icc x₁ x₂ ×ˢ Icc t₁ t₂, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ Icc x₁ x₂, ContDiffAt ℝ ∞ a x) →
        (∀ t ∈ Icc t₁ t₂, ContDiffAt ℝ ∞ η t) →
        (∀ x ∈ Icc x₁ x₂, ∀ t ∈ Icc t₁ t₂,
          u_min ≤ u x t ∧ u x t ≤ M₀ ∧ |deriv (fun y ↦ u y t) x| ≤ M₁) →
        (∀ x ∈ Icc x₁ x₂, a_min ≤ a x ∧ a x ≤ a_max ∧ |deriv a x| ≤ M_a) →
        (∀ t ∈ Icc t₁ t₂, |η t| ≤ M_η ∧ |deriv η t| ≤ M_η') →
        (∀ x ∈ Ioo x₁ x₂, ∀ t ∈ Ioc t₁ t₂,
          deriv (u x) t = a x * (u x t) ^ p *
            (deriv (deriv (fun y ↦ u y t)) x + u x t - η t)) →
        ∀ x ∈ Icc x₁' x₂', ∀ t ∈ Icc t₁' t₂, |deriv (u x) t| ≤ M_t := by
  have hp_pos : 0 < p := by linarith only [hp]
  by_cases hu_min_le_M₀ : u_min ≤ M₀
  · have hM0p : 0 ≤ M₀ ^ p := Real.rpow_nonneg hM₀ _
    have hM0p1 : 0 ≤ M₀ ^ (p - 1) := Real.rpow_nonneg hM₀ _
    have hM0p2 : 0 ≤ M₀ ^ (p - 2) := Real.rpow_nonneg hM₀ _
    obtain ⟨A_min, hAmin_def⟩ : ∃ v : ℝ, v = a_min * u_min ^ p := ⟨_, rfl⟩
    obtain ⟨A_max, hAmax_def⟩ : ∃ v : ℝ, v = a_max * M₀ ^ p := ⟨_, rfl⟩
    obtain ⟨M_Ux, hMUx_def⟩ : ∃ v : ℝ, v = u_min ^ (-p) * M₁ := ⟨_, rfl⟩
    obtain ⟨M_Ax, hMAx_def⟩ : ∃ v : ℝ, v = M_a * M₀ ^ p + p * a_max * M₀ ^ (p - 1) * M₁ :=
      ⟨_, rfl⟩
    obtain ⟨M_G, hMG_def⟩ :
        ∃ v : ℝ, v = p * a_max * u_min ^ (-1 : ℝ) * M₁ ^ 2 + a_max * (M₀ + M_η) :=
      ⟨_, rfl⟩
    obtain ⟨M_Gx1, hMGx1_def⟩ : ∃ v : ℝ, v = 2 * p * a_max * M₀ ^ (p - 1) * M₁ := ⟨_, rfl⟩
    obtain ⟨M_Gx0, hMGx0_def⟩ : ∃ v : ℝ, v = M_a * p * u_min ^ (-1 : ℝ) * M₁ ^ 2 +
        p * a_max * u_min ^ (-2 : ℝ) * M₁ ^ 3 +
        2 * p ^ 2 * a_max * u_min ^ (-2 : ℝ) * M₁ ^ 3 + M_a * (M₀ + M_η) + a_max * M₁ :=
      ⟨_, rfl⟩
    obtain ⟨C_U0, hCU0_def⟩ : ∃ v : ℝ,
        v = ((M_Ax + M_Gx1) * M_Ux) ^ 2 / A_min + 2 * M_Gx0 * M_Ux :=
      ⟨_, rfl⟩
    obtain ⟨M_ζ, hMζ_def⟩ : ∃ v : ℝ, v = (x₂ - x₁) ^ 2 * (t₂ - t₁) := ⟨_, rfl⟩
    obtain ⟨M_ζx, hMζx_def⟩ : ∃ v : ℝ, v = (x₂ - x₁) * (t₂ - t₁) := ⟨_, rfl⟩
    obtain ⟨M_ζxx, hMζxx_def⟩ : ∃ v : ℝ, v = 2 * (t₂ - t₁) := ⟨_, rfl⟩
    obtain ⟨M_ζt, hMζt_def⟩ : ∃ v : ℝ, v = (x₂ - x₁) ^ 2 := ⟨_, rfl⟩
    obtain ⟨M_C1, hMC1_def⟩ : ∃ v : ℝ, v = a_max * M₀ ^ p + p * a_max * M₀ ^ p +
        p * a_max * M₀ ^ (p - 1) * M_η + p * (p - 1) * a_max * M₀ ^ (p - 2) * M₁ ^ 2 :=
      ⟨_, rfl⟩
    obtain ⟨C_2, hC2_def⟩ : ∃ v : ℝ,
        v = (2 * p * a_max * M₀ ^ (p - 1) * M₁ * M_ζ + 4 * A_max * M_ζx) * M_Ux :=
      ⟨_, rfl⟩
    obtain ⟨C_3, hC3_def⟩ : ∃ v : ℝ, v = 4 * C_2 ^ 2 / A_min := ⟨_, rfl⟩
    obtain ⟨C_4, hC4_def⟩ : ∃ v : ℝ, v = M_ζ ^ 2 * p * M₀ ^ (p - 1) := ⟨_, rfl⟩
    obtain ⟨C_5, hC5_def⟩ : ∃ v : ℝ, v = M_ζ ^ 2 * M_C1 + 2 * M_ζ * M_ζt + 2 * A_max * M_ζx ^ 2 +
        2 * A_max * M_ζ * M_ζxx +
        2 * M_ζx * (2 * p * a_max * M₀ ^ (p - 1) * M₁ * M_ζ + 4 * A_max * M_ζx) :=
      ⟨_, rfl⟩
    obtain ⟨C_6, hC6_def⟩ : ∃ v : ℝ, v = C_5 ^ 2 * M_ζ ^ 2 / 2 := ⟨_, rfl⟩
    obtain ⟨C_7, hC7_def⟩ : ∃ v : ℝ, v = M_ζ ^ 4 * a_max * M_η' := ⟨_, rfl⟩
    obtain ⟨K, hK_def⟩ : ∃ v : ℝ, v = max 1 ((8 * A_max / 3) * (C_4 + 3 / 2)) := ⟨_, rfl⟩
    obtain ⟨C_8, hC8_def⟩ : ∃ v : ℝ, v = K * (C_3 + C_U0 * M_ζ ^ 2) + C_6 + C_7 +
        (3 * K / (4 * A_max)) * M_G ^ 2 * M_ζ ^ 2 :=
      ⟨_, rfl⟩
    obtain ⟨C_9, hC9_def⟩ : ∃ v : ℝ, v = M_ζ * Real.sqrt (max 0 C_8) + K * M_Ux ^ 2 := ⟨_, rfl⟩
    obtain ⟨δ_ζ, hδζ_def⟩ : ∃ v : ℝ, v = (x₁' - x₁) * (x₂ - x₂') * (t₁' - t₁) := ⟨_, rfl⟩
    have hδζ_pos : 0 < δ_ζ := by
      rw [hδζ_def]
      exact mul_pos (mul_pos (sub_pos.mpr hx₁'.1) (sub_pos.mpr hx₂'.2)) (sub_pos.mpr ht₁'.1)
    have ha_max_nn : 0 ≤ a_max := ha_min.le.trans ha_max
    have hMζ_nn : 0 ≤ M_ζ := by rw [hMζ_def]; exact mul_nonneg (sq_nonneg _) (sub_pos.mpr ht₁₂).le
    have hMζx_nn : 0 ≤ M_ζx := by
      rw [hMζx_def]; exact mul_nonneg (sub_pos.mpr hx₁₂).le (sub_pos.mpr ht₁₂).le
    have hMζxx_nn : 0 ≤ M_ζxx := by rw [hMζxx_def]; linarith only [ht₁₂]
    have hMζt_nn : 0 ≤ M_ζt := by rw [hMζt_def]; exact sq_nonneg _
    have hAmin_pos : 0 < A_min := by
      rw [hAmin_def]; exact mul_pos ha_min (Real.rpow_pos_of_pos hu_min _)
    have hMUx_nn : 0 ≤ M_Ux := by rw [hMUx_def]; positivity
    have hMAx_nn : 0 ≤ M_Ax := by rw [hMAx_def]; positivity
    have hMGx1_nn : 0 ≤ M_Gx1 := by rw [hMGx1_def]; positivity
    have hMGx0_nn : 0 ≤ M_Gx0 := by rw [hMGx0_def]; positivity
    have hCU0_nn : 0 ≤ C_U0 := by rw [hCU0_def]; positivity
    have hK_ge1 : 1 ≤ K := by rw [hK_def]; exact le_max_left _ _
    have hK_bound : (8 * A_max / 3) * (C_4 + 3 / 2) ≤ K := by rw [hK_def]; exact le_max_right _ _
    have hK_nn : 0 ≤ K := zero_le_one.trans hK_ge1
    let M_t : ℝ := M₀ ^ p * (max 0 C_9 / δ_ζ ^ 2)
    have hMt_nn : 0 ≤ M_t := mul_nonneg hM0p (div_nonneg (le_max_left _ _) (sq_nonneg _))
    refine ⟨M_t, hMt_nn, fun u a η hu_sm ha_sm hη_sm hu_bd ha_bd hη_bd hpde x hx t ht ↦ ?_⟩
    let R : Set (ℝ × ℝ) := Icc x₁ x₂ ×ˢ Icc t₁ t₂
    let U : ℝ → ℝ → ℝ := fun y s ↦ (u y s) ^ (1 - p) / (1 - p)
    let w : ℝ → ℝ → ℝ := fun y s ↦ (u y s) ^ (-p) * deriv (u y) s
    let ζ : ℝ → ℝ → ℝ := fun y s ↦ (y - x₁) * (x₂ - y) * (s - t₁)
    have h1mp_ne : 1 - p ≠ 0 := by linarith only [hp]
    have hU_sm : ∀ z ∈ R, ContDiffAt ℝ ∞ (uncurry U) z := fun z hz ↦ by
      have huz_pos : 0 < u z.1 z.2 := hu_min.trans_le (hu_bd z.1 hz.1 z.2 hz.2).1
      exact (contDiffAt_rpow_of_ne (hu_sm z hz) huz_pos.ne').div_const _
    have hw_sm : ∀ z ∈ R, ContDiffAt ℝ 5 (uncurry w) z := fun z hz ↦ by
      have huz_pos : 0 < u z.1 z.2 := hu_min.trans_le (hu_bd z.1 hz.1 z.2 hz.2).1
      exact ((contDiffAt_rpow_of_ne (hu_sm z hz) huz_pos.ne').of_le (by decide)).mul
        (contDiffAt_deriv_time (k := 5) ((hu_sm z hz).of_le (by decide)))
    have hUx_eq : ∀ z ∈ R,
        deriv (fun y ↦ U y z.2) z.1 = (u z.1 z.2) ^ (-p) * deriv (fun y ↦ u y z.2) z.1 := by
      intro z hz
      have huz_pos : 0 < u z.1 z.2 := hu_min.trans_le (hu_bd z.1 hz.1 z.2 hz.2).1
      have hd1 : HasDerivAt (fun y ↦ u y z.2 ^ (1 - p))
          ((1 - p) * u z.1 z.2 ^ (1 - p - 1) * deriv (fun y ↦ u y z.2) z.1) z.1 :=
        HasDerivAt.comp z.1 (Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl huz_pos.ne'))
          ((contDiffAt_space (hu_sm z hz)).differentiableAt (by decide)).hasDerivAt
      dsimp only [U]
      rw [(hd1.div_const (1 - p)).deriv, show 1 - p - 1 = -p by ring]
      field_simp [h1mp_ne]
    have hUx_bd : ∀ z ∈ R, |deriv (fun y ↦ U y z.2) z.1| ≤ M_Ux := fun z hz ↦ by
      rw [hUx_eq z hz, abs_mul, abs_of_pos (Real.rpow_pos_of_pos
        (hu_min.trans_le (hu_bd z.1 hz.1 z.2 hz.2).1) _), hMUx_def]
      exact mul_le_mul (rpow_neg_le_of_bounds hu_min (hu_bd z.1 hz.1 z.2 hz.2).1 hp_pos.le)
        (hu_bd z.1 hz.1 z.2 hz.2).2.2 (abs_nonneg _) (Real.rpow_nonneg hu_min.le _)
    have hζ_bd : ∀ z ∈ R, 0 ≤ ζ z.1 z.2 ∧ ζ z.1 z.2 ≤ M_ζ := fun z hz ↦ by
      have h1 : 0 ≤ z.1 - x₁ := sub_nonneg.mpr hz.1.1
      have h2 : 0 ≤ x₂ - z.1 := sub_nonneg.mpr hz.1.2
      have h3 : 0 ≤ z.2 - t₁ := sub_nonneg.mpr hz.2.1
      refine ⟨mul_nonneg (mul_nonneg h1 h2) h3, ?_⟩
      rw [hMζ_def]
      have h1' : z.1 - x₁ ≤ x₂ - x₁ := sub_le_sub_right hz.1.2 x₁
      have h2' : x₂ - z.1 ≤ x₂ - x₁ := sub_le_sub_left hz.1.1 x₂
      have h3' : z.2 - t₁ ≤ t₂ - t₁ := sub_le_sub_right hz.2.2 t₁
      have hprod12 : (z.1 - x₁) * (x₂ - z.1) ≤ (x₂ - x₁) ^ 2 := by
        rw [sq]; exact mul_le_mul h1' h2' h2 (sub_nonneg.mpr hx₁₂.le)
      exact mul_le_mul hprod12 h3' h3 (sq_nonneg _)
    have hbarrier : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∀ z ∈ R,
        ε * (ζ z.1 z.2) ^ 2 * w z.1 z.2 + K * (deriv (fun y ↦ U y z.2) z.1) ^ 2 ≤ max 0 C_9 := by
      intro ε hε
      let Φ : ℝ → ℝ → ℝ := fun y s ↦
        ε * (ζ y s) ^ 2 * w y s + K * (deriv (fun z' ↦ U z' s) y) ^ 2
      have hΦ_sm : ∀ z ∈ R, ContDiffAt ℝ 5 (uncurry Φ) z := fun z hz ↦ by
        have hζ_sm : ContDiffAt ℝ 5 (uncurry ζ) z :=
          ((contDiffAt_fst.sub contDiffAt_const).mul (contDiffAt_const.sub contDiffAt_fst)).mul
            (contDiffAt_snd.sub contDiffAt_const)
        have hUx_sm : ContDiffAt ℝ 5 (uncurry fun y s ↦ deriv (fun z' ↦ U z' s) y) z :=
          contDiffAt_deriv_space (k := 5) ((hU_sm z hz).of_le (by decide))
        exact ((contDiffAt_const.mul (hζ_sm.pow 2)).mul (hw_sm z hz)).add
          (contDiffAt_const.mul (hUx_sm.pow 2))
      have hR_ne : R.Nonempty := (nonempty_Icc.mpr hx₁₂.le).prod (nonempty_Icc.mpr ht₁₂.le)
      obtain ⟨⟨x₀, t₀⟩, hmem₀, hmax₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hR_ne
        fun z hz ↦ (hΦ_sm z hz).continuousAt.continuousWithinAt
      suffices hmax_le : Φ x₀ t₀ ≤ max 0 C_9 from fun z hz ↦ (hmax₀ hz).trans hmax_le
      by_cases hbdy : x₀ = x₁ ∨ x₀ = x₂ ∨ t₀ = t₁
      · have hζ0 : ζ x₀ t₀ = 0 := by rcases hbdy with rfl | rfl | rfl <;> simp [ζ]
        have hUx0 := hUx_bd (x₀, t₀) hmem₀
        have hsq : (deriv (fun z' ↦ U z' t₀) x₀) ^ 2 ≤ M_Ux ^ 2 := by
          rw [← sq_abs (deriv (fun z' ↦ U z' t₀) x₀)]
          exact pow_le_pow_left₀ (abs_nonneg _) hUx0 2
        have hC9_le : K * M_Ux ^ 2 ≤ C_9 := by
          rw [hC9_def]
          have hnn : 0 ≤ M_ζ * Real.sqrt (max 0 C_8) := mul_nonneg hMζ_nn (Real.sqrt_nonneg _)
          linarith only [hnn]
        have hmul : K * (deriv (fun z' ↦ U z' t₀) x₀) ^ 2 ≤ K * M_Ux ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hK_nn
        have hΦ0 : Φ x₀ t₀ = K * (deriv (fun z' ↦ U z' t₀) x₀) ^ 2 := by
          dsimp only [Φ]; rw [hζ0]; ring
        linarith only [hΦ0, hmul, hC9_le, le_max_right (0 : ℝ) C_9]
      · push Not at hbdy
        have hx₀_ioo : x₀ ∈ Ioo x₁ x₂ :=
          ⟨lt_of_le_of_ne hmem₀.1.1 (Ne.symm hbdy.1), lt_of_le_of_ne hmem₀.1.2 hbdy.2.1⟩
        have ht₀_ioc : t₀ ∈ Ioc t₁ t₂ :=
          ⟨lt_of_le_of_ne hmem₀.2.1 (Ne.symm hbdy.2.2), hmem₀.2.2⟩
        have hmax_x : IsMaxOn (fun y ↦ Φ y t₀) (Icc x₁ x₂) x₀ :=
          fun y hy ↦ hmax₀ (show (y, t₀) ∈ R from ⟨hy, hmem₀.2⟩)
        have hmax_t : IsMaxOn (Φ x₀) (Icc t₁ t₂) t₀ :=
          fun s hs ↦ hmax₀ (show (x₀, s) ∈ R from ⟨hmem₀.1, hs⟩)
        have hζx_abs : |(x₁ + x₂ - 2 * x₀) * (t₀ - t₁)| ≤ M_ζx := by
          rw [hMζx_def, abs_mul, abs_of_nonneg (sub_nonneg.mpr hmem₀.2.1)]
          exact mul_le_mul
            (abs_le.mpr ⟨by linarith only [hmem₀.1.2], by linarith only [hmem₀.1.1]⟩)
            (sub_le_sub_right hmem₀.2.2 t₁) (sub_nonneg.mpr hmem₀.2.1) (by linarith only [hx₁₂])
        have hζxx_abs : |-2 * (t₀ - t₁)| ≤ M_ζxx := by
          rw [hMζxx_def, abs_mul, abs_neg, abs_of_pos two_pos,
            abs_of_nonneg (sub_nonneg.mpr hmem₀.2.1)]
          linarith only [hmem₀.2.2]
        have hζt_abs : |(x₀ - x₁) * (x₂ - x₀)| ≤ M_ζt := by
          rw [hMζt_def]
          have h1 : 0 ≤ x₀ - x₁ := sub_nonneg.mpr hmem₀.1.1
          have h2 : 0 ≤ x₂ - x₀ := sub_nonneg.mpr hmem₀.1.2
          rw [abs_of_nonneg (mul_nonneg h1 h2), sq]
          exact mul_le_mul (sub_le_sub_right hmem₀.1.2 x₁)
            (sub_le_sub_left hmem₀.1.1 x₂) h2 (sub_nonneg.mpr hx₁₂.le)
        have hUxSq_pde := interior_UxSq_pde hp hu_min ha_min hM₁ ha_max hMa hMη
          (hu_sm (x₀, t₀) hmem₀) (ha_sm x₀ hmem₀.1)
          (hu_bd x₀ hmem₀.1 t₀ hmem₀.2) (ha_bd x₀ hmem₀.1) (hη_bd t₀ hmem₀.2).1
          (by
            filter_upwards [Ioo_mem_nhds hx₀_ioo.1 hx₀_ioo.2] with y hy
            exact hpde y hy t₀ ht₀_ioc)
        have hUxSq_pde' :
            deriv (fun s ↦ (deriv (fun y ↦ (u y s) ^ (1 - p) / (1 - p)) x₀) ^ 2) t₀ -
              (a x₀ * (u x₀ t₀) ^ p) *
                deriv (deriv (fun y ↦ (deriv (fun z ↦ (u z t₀) ^ (1 - p) / (1 - p)) y) ^ 2))
                  x₀ ≤
            -(a x₀ * (u x₀ t₀) ^ p) *
              (deriv (deriv (fun y ↦ (u y t₀) ^ (1 - p) / (1 - p))) x₀) ^ 2 + C_U0 := by
          refine hUxSq_pde.trans_eq ?_
          dsimp only
          rw [hCU0_def, hMAx_def, hMGx1_def, hMUx_def, hAmin_def, hMGx0_def]; ring
        obtain ⟨hw₀_eq, hmax_ineq⟩ := interior_w_max_derivs ht₁₂ hx₀_ioo ht₀_ioc hp
          (hu_min.trans_le (hu_bd x₀ hmem₀.1 t₀ hmem₀.2).1)
          (ha_min.trans_le (ha_bd x₀ hmem₀.1).1)
          (fun s hs ↦ hu_min.trans_le (hu_bd x₀ hmem₀.1 s (Ioc_subset_Icc_self hs)).1)
          (hu_sm (x₀, t₀) hmem₀) (hη_sm t₀ hmem₀.2)
          (fun s hs ↦ hpde x₀ hx₀_ioo s hs)
          (deriv_eq_zero_of_isMaxOn_Ioo hmax_x hx₀_ioo)
          (second_deriv_nonpos_of_isMaxOn_Ioo
            ((contDiffAt_space (hΦ_sm (x₀, t₀) hmem₀)).of_le (by decide)) hmax_x hx₀_ioo)
          (deriv_nonneg_of_isMaxOn_Ioc ht₀_ioc.1 ht₀_ioc.2 hmax_t
            (((contDiffAt_time (hΦ_sm (x₀, t₀) hmem₀)).differentiableAt (by decide)).hasDerivAt))
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        have hstep := interior_w_max_algebra hε hp hu_min ha_min hM₁ ha_max hMη hMη'
          hAmin_def hAmax_def hMUx_def hMG_def hMζ_nn hMζx_nn hMζxx_nn hMζt_nn
          hMC1_def hC2_def hC3_def hC4_def hC5_def hC6_def hC7_def hK_ge1 hK_bound
          hC8_def hC9_def hCU0_nn
          (hu_bd x₀ hmem₀.1 t₀ hmem₀.2)
          ⟨(ha_bd x₀ hmem₀.1).1, (ha_bd x₀ hmem₀.1).2.1⟩
          (hη_bd t₀ hmem₀.2) rfl rfl rfl rfl rfl
          (hUx_bd (x₀, t₀) hmem₀) hUxSq_pde'
          (mul_pos (mul_pos (sub_pos.mpr hx₀_ioo.1) (sub_pos.mpr hx₀_ioo.2))
            (sub_pos.mpr ht₀_ioc.1))
          (hζ_bd (x₀, t₀) hmem₀).2 hζx_abs hζxx_abs hζt_abs hw₀_eq hmax_ineq
        exact hstep.trans (le_max_right 0 C_9)
    have hmem_xt : (x, t) ∈ R :=
      ⟨⟨hx₁'.1.le.trans hx.1, hx.2.trans hx₂'.2.le⟩, ⟨ht₁'.1.le.trans ht.1, ht.2⟩⟩
    have hb1 := hbarrier 1 (Or.inl rfl) (x, t) hmem_xt
    have hb2 := hbarrier (-1) (Or.inr rfl) (x, t) hmem_xt
    have hKU_nn : 0 ≤ K * (deriv (fun y ↦ U y t) x) ^ 2 := mul_nonneg hK_nn (sq_nonneg _)
    have hζ_abs_w : (ζ x t) ^ 2 * |w x t| ≤ max 0 C_9 := by
      rcases le_total 0 (w x t) with hw_nn | hw_np
      · rw [abs_of_nonneg hw_nn]; linarith only [hb1, hKU_nn]
      · rw [abs_of_nonpos hw_np]; linarith only [hb2, hKU_nn]
    have hδζ_le : δ_ζ ≤ ζ x t := by
      rw [hδζ_def]; dsimp only [ζ]
      have h1 : 0 ≤ x - x₁ := sub_nonneg.mpr (hx₁'.1.le.trans hx.1)
      have h2 : 0 ≤ x₂ - x := sub_nonneg.mpr (hx.2.trans hx₂'.2.le)
      have h3 : 0 ≤ t₁' - t₁ := sub_nonneg.mpr ht₁'.1.le
      exact mul_le_mul (mul_le_mul (sub_le_sub_right hx.1 x₁) (sub_le_sub_left hx.2 x₂)
        (sub_nonneg.mpr hx₂'.2.le) h1)
        (sub_le_sub_right ht.1 t₁) h3 (mul_nonneg h1 h2)
    have hδζ_sq_le : δ_ζ ^ 2 ≤ (ζ x t) ^ 2 := pow_le_pow_left₀ hδζ_pos.le hδζ_le 2
    have hw_abs : |w x t| ≤ max 0 C_9 / δ_ζ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hδζ_pos)]
      have hmul := mul_le_mul_of_nonneg_left hδζ_sq_le (abs_nonneg (w x t))
      linarith only [hmul, hζ_abs_w]
    have hu_pos : 0 < u x t := hu_min.trans_le (hu_bd x hmem_xt.1 t hmem_xt.2).1
    have hut_eq : deriv (u x) t = (u x t) ^ p * w x t := by
      dsimp only [w]; rw [Real.rpow_neg hu_pos.le]
      have hne : (u x t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hu_pos _).ne'
      field_simp [hne]
    rw [hut_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
    exact mul_le_mul
      (Real.rpow_le_rpow hu_pos.le (hu_bd x hmem_xt.1 t hmem_xt.2).2.1 hp_pos.le)
      hw_abs (abs_nonneg _) hM0p
  · push Not at hu_min_le_M₀
    refine ⟨0, le_rfl, fun u _ _ _ _ _ hu_bd _ _ _ _ _ _ _ ↦ ?_⟩
    have h1 := hu_bd x₁ ⟨le_rfl, hx₁₂.le⟩ t₁ ⟨le_rfl, ht₁₂.le⟩
    linarith only [hu_min_le_M₀, h1.1, h1.2.1]

end Papers.arxiv_2610_35064
