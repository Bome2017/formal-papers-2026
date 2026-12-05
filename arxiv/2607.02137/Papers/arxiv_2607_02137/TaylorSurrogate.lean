/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilie Huang, Wenpin Tang, Xun Yu Zhou,
   "Adaptive Reparametrized Time for Score-Based Diffusion Sampling", arXiv:2607.02137 (v1),
   https://arxiv.org/abs/2607.02137. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02137.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor

/-!
# Time Reparameterization Chain Rule and Second-Order Euler Taylor Surrogate

Proves the forward/inverse time-reparameterization correspondence between the backward PF-ODE and
ART dynamics, differentiates `probFlowField` along an ART trajectory to yield `eulerErrorCoeff`,
and derives the `C * h^3 / 6` remainder bound and `O(h^3)` / `o(h^2)` expansions for
`artEulerResidual` under constant control `θ₀`.

Main declarations: `isArtTrajectory_comp_backwardPFODE`, `hasDerivAt_backwardPFODE_comp_inv`,
`isBackwardPFODESolution_comp_inv`, `hasDerivWithinAt_probFlowField_along_art`,
`hasDerivAt_probFlowField_along_art`, `hasDerivAt_twice_art_constant_control`,
`derivWithin_art_constant_control`, `iteratedDerivWithin_two_art_constant_control`,
`artEulerResidual_taylor_remainder_bound`, `artEulerResidual_isBigO`,
`artEulerResidual_isLittleO_of_contDiffOn_two`, `artEulerResidual_isLittleO`.

Source correspondence: Sections 3.1–3.2 of `main_v1.tex`
(`arXiv:2607.02137v1`), `\eqref{eq_original_dynamics}`, `\eqref{eq:ltesummary}`, and
`\eqref{eq:Qexplicit}`. Uses only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2607_02137

/-! ### 1. Time Reparameterization Equivalence for Backward PF-ODE and ART -/

section Reparameterization
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Reparameterizing a backward probability-flow ODE solution `xtilde` on `[0, T]` by `ψ` with
rate `θ` yields an ART trajectory `(xtilde ∘ ψ, ψ)` on `[s, T]`. -/
theorem isArtTrajectory_comp_backwardPFODE {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} {s : ℝ}
    {θ : ℝ → ℝ} {xtilde : ℝ → H} {ψ : ℝ → ℝ}
    (hxtilde : IsBackwardPFODESolution T f g Shat xtilde)
    (hψ_cont : ContinuousOn ψ (Icc s T)) (hψ_Icc : MapsTo ψ (Icc s T) (Icc 0 T))
    (hψ_Ioo : MapsTo ψ (Ioo s T) (Ioo 0 T))
    (hψ_deriv : ∀ t ∈ Ioo s T, HasDerivAt ψ (θ t) t)
    (hθ_int : IntervalIntegrable θ volume s T)
    (hF_int : IntervalIntegrable
      (fun t ↦ θ t • probFlowField T f g Shat (xtilde (ψ t)) (ψ t)) volume s T) :
    IsArtTrajectory T f g Shat s θ (fun t ↦ xtilde (ψ t)) ψ := by
  rw [isBackwardPFODESolution_iff] at hxtilde; rw [isArtTrajectory_iff]
  refine ⟨hxtilde.1.comp hψ_cont hψ_Icc, hψ_cont, hF_int, hθ_int, fun t ht ↦ ?_⟩
  exact ⟨(hxtilde.2 (ψ t) (hψ_Ioo ht)).scomp t (hψ_deriv t ht), hψ_deriv t ht⟩

/-- Converse local reparameterization: if `(x, ψ)` is an ART trajectory on `[0, T]` and `ψ_inv`
is a right inverse of `ψ` on `(0, T)` mapping `(0, T)` into `(0, T)` with derivative
`(θ (ψ_inv τ))⁻¹`, then `τ ↦ x (ψ_inv τ)` solves the backward PF-ODE on `(0, T)`. -/
theorem hasDerivAt_backwardPFODE_comp_inv {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {θ : ℝ → ℝ} {x : ℝ → H} {ψ ψ_inv : ℝ → ℝ}
    (hart : IsArtTrajectory T f g Shat 0 θ x ψ)
    (hψ_inv_Ioo : MapsTo ψ_inv (Ioo 0 T) (Ioo 0 T))
    (hψ_comp : ∀ τ ∈ Ioo 0 T, ψ (ψ_inv τ) = τ)
    (hψ_inv_deriv : ∀ τ ∈ Ioo 0 T, HasDerivAt ψ_inv (θ (ψ_inv τ))⁻¹ τ) :
    ∀ τ ∈ Ioo 0 T,
      HasDerivAt (fun τ ↦ x (ψ_inv τ)) (probFlowField T f g Shat (x (ψ_inv τ)) τ) τ := by
  rw [isArtTrajectory_iff] at hart
  intro τ hτ
  have hode := hart.2.2.2.2 (ψ_inv τ) (hψ_inv_Ioo hτ)
  have hderiv_id : HasDerivAt (fun y ↦ ψ (ψ_inv y)) 1 τ :=
    (hasDerivAt_id τ).congr_of_eventuallyEq
      (Eventually.mono (Ioo_mem_nhds hτ.1 hτ.2) fun y hy ↦ hψ_comp y hy)
  have hmul_one : θ (ψ_inv τ) * (θ (ψ_inv τ))⁻¹ = 1 :=
    (hode.2.comp τ (hψ_inv_deriv τ hτ)).unique hderiv_id
  have hθ_ne : θ (ψ_inv τ) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hmul_one; exact zero_ne_one hmul_one
  have hx_comp := hode.1.scomp τ (hψ_inv_deriv τ hτ)
  change HasDerivAt (fun y ↦ x (ψ_inv y))
    ((θ (ψ_inv τ))⁻¹ • (θ (ψ_inv τ) • probFlowField T f g Shat (x (ψ_inv τ)) (ψ (ψ_inv τ))))
    τ at hx_comp
  rwa [hψ_comp τ hτ, inv_smul_smul₀ hθ_ne] at hx_comp

/-- Global converse reparameterization yielding `IsBackwardPFODESolution` when `ψ_inv` is
continuous on `[0, T]` and maps `[0, T]` into `[0, T]`. -/
theorem isBackwardPFODESolution_comp_inv {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {θ : ℝ → ℝ} {x : ℝ → H} {ψ ψ_inv : ℝ → ℝ}
    (hart : IsArtTrajectory T f g Shat 0 θ x ψ)
    (hψ_inv_cont : ContinuousOn ψ_inv (Icc 0 T)) (hψ_inv_Icc : MapsTo ψ_inv (Icc 0 T) (Icc 0 T))
    (hψ_inv_Ioo : MapsTo ψ_inv (Ioo 0 T) (Ioo 0 T))
    (hψ_comp : ∀ τ ∈ Ioo 0 T, ψ (ψ_inv τ) = τ)
    (hψ_inv_deriv : ∀ τ ∈ Ioo 0 T, HasDerivAt ψ_inv (θ (ψ_inv τ))⁻¹ τ) :
    IsBackwardPFODESolution T f g Shat (fun τ ↦ x (ψ_inv τ)) := by
  rw [isBackwardPFODESolution_iff]
  exact ⟨(isArtTrajectory_iff.mp hart).1.comp hψ_inv_cont hψ_inv_Icc,
    hasDerivAt_backwardPFODE_comp_inv hart hψ_inv_Ioo hψ_comp hψ_inv_deriv⟩

end Reparameterization

/-! ### 2. Derivative of the Probability-Flow Field and Second Derivative of `x` -/

section FieldDerivative
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Chain-rule formula for `t ↦ probFlowField T f g Shat (x t) (ψ t)` within `s` at `t₀`,
yielding `θ₀ • eulerErrorCoeff T f g Shat (x t₀) (ψ t₀)`. -/
theorem hasDerivWithinAt_probFlowField_along_art {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {x : ℝ → H} {ψ : ℝ → ℝ} {s : Set ℝ} {θ₀ t₀ : ℝ}
    (hx : HasDerivWithinAt x (θ₀ • probFlowField T f g Shat (x t₀) (ψ t₀)) s t₀)
    (hψ : HasDerivWithinAt ψ θ₀ s t₀)
    (hf : DifferentiableAt ℝ f (T - ψ t₀)) (hg : DifferentiableAt ℝ g (T - ψ t₀))
    (hS : DifferentiableAt ℝ (Function.uncurry Shat) (T - ψ t₀, x t₀)) :
    HasDerivWithinAt (fun t ↦ probFlowField T f g Shat (x t) (ψ t))
      (θ₀ • eulerErrorCoeff T f g Shat (x t₀) (ψ t₀)) s t₀ := by
  have hτ : HasDerivWithinAt (fun t ↦ T - ψ t) (-θ₀) s t₀ := by
    simpa only [zero_sub] using (hasDerivWithinAt_const t₀ s T).fun_sub hψ
  have hterm1 := (hf.hasDerivAt.comp_hasDerivWithinAt t₀ hτ).fun_smul hx
  have hg_sq := ((hg.hasDerivAt.comp_hasDerivWithinAt t₀ hτ).fun_pow 2).const_mul (1 / 2 : ℝ)
  set L : ℝ × H →L[ℝ] H := fderiv ℝ (Function.uncurry Shat) (T - ψ t₀, x t₀)
  have hS_τ_d : HasDerivAt (Function.uncurry Shat ∘ fun τ ↦ (τ, x t₀))
      (L ((1 : ℝ), (0 : H))) (T - ψ t₀) :=
    hS.hasFDerivAt.comp_hasDerivAt (T - ψ t₀)
      ((hasDerivAt_id (T - ψ t₀)).prodMk (hasDerivAt_const (T - ψ t₀) (x t₀)))
  have hS_x : fderiv ℝ (Shat (T - ψ t₀)) (x t₀) = L.comp (ContinuousLinearMap.inr ℝ ℝ H) :=
    (hS.hasFDerivAt.comp (x t₀)
      ((hasFDerivAt_const (T - ψ t₀) (x t₀)).prodMk (hasFDerivAt_id (x t₀)))).fderiv
  have hS_comp : HasDerivWithinAt (Function.uncurry Shat ∘ fun t ↦ (T - ψ t, x t))
      (L (-θ₀, θ₀ • probFlowField T f g Shat (x t₀) (ψ t₀))) s t₀ :=
    hS.hasFDerivAt.comp_hasDerivWithinAt t₀ (hτ.prodMk hx)
  change HasDerivWithinAt (fun t ↦ Shat (T - ψ t) (x t))
    (L (-θ₀, θ₀ • probFlowField T f g Shat (x t₀) (ψ t₀))) s t₀ at hS_comp
  have hL_split : L (-θ₀, θ₀ • probFlowField T f g Shat (x t₀) (ψ t₀)) =
      θ₀ • (fderiv ℝ (Shat (T - ψ t₀)) (x t₀) (probFlowField T f g Shat (x t₀) (ψ t₀)) -
        deriv (fun τ ↦ Shat τ (x t₀)) (T - ψ t₀)) := by
    have hvec : (-θ₀, θ₀ • probFlowField T f g Shat (x t₀) (ψ t₀)) =
        (-θ₀) • ((1 : ℝ), (0 : H)) +
          θ₀ • ((0 : ℝ), probFlowField T f g Shat (x t₀) (ψ t₀)) := by ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, ← hS_τ_d.deriv, hS_x,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    simp [Function.comp_def, add_comm, sub_eq_add_neg]
  rw [hL_split] at hS_comp
  have hsum := hterm1.fun_add (hg_sq.fun_smul hS_comp)
  simp_rw [Function.comp_def, ← probFlowField_apply] at hsum
  refine hsum.congr_deriv ?_; rw [eulerErrorCoeff_apply]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, Nat.cast_ofNat, smul_add,
    smul_sub, smul_smul]
  match_scalars <;> ring

/-- Unconditional (`HasDerivAt`) chain-rule derivative of `probFlowField` along an ART trajectory
at `t₀`: `d/dt F(x(t), ψ(t)) |_{t=t₀} = θ₀ • Q(x(t₀), ψ(t₀))`. -/
theorem hasDerivAt_probFlowField_along_art {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {x : ℝ → H} {ψ : ℝ → ℝ} {θ₀ t₀ : ℝ}
    (hx : HasDerivAt x (θ₀ • probFlowField T f g Shat (x t₀) (ψ t₀)) t₀)
    (hψ : HasDerivAt ψ θ₀ t₀) (hf : DifferentiableAt ℝ f (T - ψ t₀))
    (hg : DifferentiableAt ℝ g (T - ψ t₀))
    (hS : DifferentiableAt ℝ (Function.uncurry Shat) (T - ψ t₀, x t₀)) :
    HasDerivAt (fun t ↦ probFlowField T f g Shat (x t) (ψ t))
      (θ₀ • eulerErrorCoeff T f g Shat (x t₀) (ψ t₀)) t₀ :=
  hasDerivWithinAt_univ.mp <| hasDerivWithinAt_probFlowField_along_art
    hx.hasDerivWithinAt hψ.hasDerivWithinAt hf hg hS

/-- Under constant control `θ₀` on a neighborhood `s ∈ 𝓝 t₀` of `t₀`, `deriv x` has
derivative `θ₀ ^ 2 • eulerErrorCoeff T f g Shat (x t₀) (ψ t₀)` at `t₀`. -/
theorem hasDerivAt_twice_art_constant_control {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {x : ℝ → H} {ψ : ℝ → ℝ} {s : Set ℝ} {θ₀ t₀ : ℝ} (hs : s ∈ 𝓝 t₀)
    (hx : ∀ t ∈ s, HasDerivAt x (θ₀ • probFlowField T f g Shat (x t) (ψ t)) t)
    (hψ : HasDerivAt ψ θ₀ t₀) (hf : DifferentiableAt ℝ f (T - ψ t₀))
    (hg : DifferentiableAt ℝ g (T - ψ t₀))
    (hS : DifferentiableAt ℝ (Function.uncurry Shat) (T - ψ t₀, x t₀)) :
    HasDerivAt (deriv x) (θ₀ ^ 2 • eulerErrorCoeff T f g Shat (x t₀) (ψ t₀)) t₀ := by
  have hF : HasDerivAt (fun t ↦ θ₀ • probFlowField T f g Shat (x t) (ψ t))
      (θ₀ ^ 2 • eulerErrorCoeff T f g Shat (x t₀) (ψ t₀)) t₀ := by
    simpa only [smul_smul, sq] using (hasDerivAt_probFlowField_along_art
      (hx t₀ (mem_of_mem_nhds hs)) hψ hf hg hS).fun_const_smul θ₀
  exact hF.congr_of_eventuallyEq (Eventually.mono hs fun t ht ↦ (hx t ht).deriv)

private lemma eq_affine_of_hasDerivAt_const {ψ : ℝ → ℝ} {a b θ₀ : ℝ}
    (hψ_cont : ContinuousOn ψ (Icc a b)) (hψ_deriv : ∀ t ∈ Ioo a b, HasDerivAt ψ θ₀ t) :
    ∀ t ∈ Icc a b, ψ t = ψ a + θ₀ * (t - a) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp
  obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope ψ (fun _ ↦ θ₀) hat
    (hψ_cont.mono (Icc_subset_Icc_right ht.2)) (fun y hy ↦ hψ_deriv y ⟨hy.1, hy.2.trans_le ht.2⟩)
  rw [eq_div_iff (sub_ne_zero.2 hat.ne')] at hc; linarith

/-- Under constant control `θ₀` on `(t₀, t₀ + h₀)` (`0 < h₀`) and `ContDiffOn ℝ 2 x`,
`derivWithin x (Icc t₀ (t₀ + h₀)) t₀ = θ₀ • probFlowField T f g Shat (x t₀) (ψ t₀)`. -/
theorem derivWithin_art_constant_control {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {x : ℝ → H} {ψ : ℝ → ℝ} {t₀ h₀ θ₀ : ℝ} (hh₀ : 0 < h₀)
    (hx_c2 : ContDiffOn ℝ 2 x (Icc t₀ (t₀ + h₀))) (hψ_cont : ContinuousOn ψ (Icc t₀ (t₀ + h₀)))
    (hx_ode : ∀ t ∈ Ioo t₀ (t₀ + h₀),
      HasDerivAt x (θ₀ • probFlowField T f g Shat (x t) (ψ t)) t)
    (hf : DifferentiableAt ℝ f (T - ψ t₀)) (hg : DifferentiableAt ℝ g (T - ψ t₀))
    (hS : DifferentiableAt ℝ (Function.uncurry Shat) (T - ψ t₀, x t₀)) :
    derivWithin x (Icc t₀ (t₀ + h₀)) t₀ = θ₀ • probFlowField T f g Shat (x t₀) (ψ t₀) := by
  have hlt : t₀ < t₀ + h₀ := lt_add_of_pos_right t₀ hh₀
  have hcont_d : ContinuousWithinAt (derivWithin x (Icc t₀ (t₀ + h₀))) (Icc t₀ (t₀ + h₀)) t₀ := by
    have hc := hx_c2.continuousOn_iteratedDerivWithin (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
      (uniqueDiffOn_Icc hlt)
    simp_rw [iteratedDerivWithin_one] at hc; exact hc t₀ (left_mem_Icc.2 hlt.le)
  have hcont_F : ContinuousWithinAt (fun t ↦ θ₀ • probFlowField T f g Shat (x t) (ψ t))
      (Icc t₀ (t₀ + h₀)) t₀ := by
    have hx_cw := hx_c2.continuousOn t₀ (left_mem_Icc.2 hlt.le)
    have hτ_cw : ContinuousWithinAt (fun t ↦ T - ψ t) (Icc t₀ (t₀ + h₀)) t₀ :=
      continuousWithinAt_const.fun_sub (hψ_cont t₀ (left_mem_Icc.2 hlt.le))
    have hF_cw := ((hf.continuousAt.comp_continuousWithinAt (f := fun t ↦ T - ψ t)
      hτ_cw).fun_smul hx_cw).fun_add
      (((continuousWithinAt_const (b := (1 / 2 : ℝ))).fun_mul
        ((hg.continuousAt.comp_continuousWithinAt (f := fun t ↦ T - ψ t)
          hτ_cw).fun_pow 2)).fun_smul
        (hS.continuousAt.comp_continuousWithinAt (f := fun t ↦ (T - ψ t, x t))
          (hτ_cw.prodMk hx_cw)))
    simp only [Function.comp_def, Function.uncurry_apply_pair, ← probFlowField_apply] at hF_cw
    exact continuousWithinAt_const.fun_smul hF_cw
  have : NeBot (𝓝[Ioo t₀ (t₀ + h₀)] t₀) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlt.ne]; exact left_mem_Icc.2 hlt.le
  have heq_Ioo : derivWithin x (Icc t₀ (t₀ + h₀)) =ᶠ[𝓝[Ioo t₀ (t₀ + h₀)] t₀]
      (fun t ↦ θ₀ • probFlowField T f g Shat (x t) (ψ t)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), (hx_ode t ht).deriv]
  exact tendsto_nhds_unique_of_eventuallyEq
    (hcont_d.mono Ioo_subset_Icc_self) (hcont_F.mono Ioo_subset_Icc_self) heq_Ioo

/-- Under constant control `θ₀` on `(t₀, t₀ + h₀)` (`0 < h₀`) and `ContDiffOn ℝ 2 x`, the second
iterated derivative of `x` within `[t₀, t₀ + h₀]` at `t₀` equals
`θ₀ ^ 2 • eulerErrorCoeff T f g Shat (x t₀) (ψ t₀)`. -/
theorem iteratedDerivWithin_two_art_constant_control {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {x : ℝ → H} {ψ : ℝ → ℝ} {t₀ h₀ θ₀ : ℝ} (hh₀ : 0 < h₀)
    (hx_c2 : ContDiffOn ℝ 2 x (Icc t₀ (t₀ + h₀))) (hψ_cont : ContinuousOn ψ (Icc t₀ (t₀ + h₀)))
    (hode : ∀ t ∈ Ioo t₀ (t₀ + h₀),
      HasDerivAt x (θ₀ • probFlowField T f g Shat (x t) (ψ t)) t ∧ HasDerivAt ψ θ₀ t)
    (hf : DifferentiableAt ℝ f (T - ψ t₀)) (hg : DifferentiableAt ℝ g (T - ψ t₀))
    (hS : DifferentiableAt ℝ (Function.uncurry Shat) (T - ψ t₀, x t₀)) :
    iteratedDerivWithin 2 x (Icc t₀ (t₀ + h₀)) t₀ =
      θ₀ ^ 2 • eulerErrorCoeff T f g Shat (x t₀) (ψ t₀) := by
  have hlt : t₀ < t₀ + h₀ := lt_add_of_pos_right t₀ hh₀
  have hd0 := derivWithin_art_constant_control hh₀ hx_c2 hψ_cont
    (fun t ht ↦ (hode t ht).1) hf hg hS
  have hx_deriv0 : HasDerivWithinAt x (θ₀ • probFlowField T f g Shat (x t₀) (ψ t₀))
      (Icc t₀ (t₀ + h₀)) t₀ := by
    rw [← hd0]
    exact (hx_c2.differentiableOn (by norm_num) t₀ (left_mem_Icc.2 hlt.le)).hasDerivWithinAt
  have hψ_aff := eq_affine_of_hasDerivAt_const hψ_cont (fun t ht ↦ (hode t ht).2)
  have hψ_deriv0 : HasDerivWithinAt ψ θ₀ (Icc t₀ (t₀ + h₀)) t₀ := by
    refine hasDerivWithinAt_iff_tendsto_slope.2 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ⟨ht_mem, ht_ne⟩
    rw [slope_def_field, hψ_aff t ht_mem, add_sub_cancel_left,
      mul_div_cancel_right₀ _ (sub_ne_zero.2 ht_ne)]
  have hF_deriv : HasDerivWithinAt (fun t ↦ θ₀ • probFlowField T f g Shat (x t) (ψ t))
      (θ₀ ^ 2 • eulerErrorCoeff T f g Shat (x t₀) (ψ t₀)) (Icc t₀ (t₀ + h₀)) t₀ := by
    simpa only [smul_smul, sq] using
      (hasDerivWithinAt_probFlowField_along_art hx_deriv0 hψ_deriv0 hf hg hS).fun_const_smul θ₀
  have hmem : Ico t₀ (t₀ + h₀) ∈ 𝓝[Icc t₀ (t₀ + h₀)] t₀ := by
    have hIco : Ico t₀ (t₀ + h₀) = Icc t₀ (t₀ + h₀) ∩ Iio (t₀ + h₀) :=
      Set.ext fun y ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hIco]; exact inter_mem_nhdsWithin _ (Iio_mem_nhds hlt)
  have heq : derivWithin x (Icc t₀ (t₀ + h₀)) =ᶠ[𝓝[Icc t₀ (t₀ + h₀)] t₀]
      (fun t ↦ θ₀ • probFlowField T f g Shat (x t) (ψ t)) := by
    filter_upwards [hmem] with t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · exact hd0
    · rw [derivWithin_of_mem_nhds (Icc_mem_nhds hgt ht.2), (hode t ⟨hgt, ht.2⟩).1.deriv]
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  exact (hF_deriv.congr_of_eventuallyEq heq hd0).derivWithin
    (uniqueDiffOn_Icc hlt t₀ (left_mem_Icc.2 hlt.le))

end FieldDerivative

/-! ### 3. Second-Order Euler Local Truncation Error Bound and Asymptotics -/

section TaylorRemainder
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem norm_sub_taylorWithinEval_le {f : ℝ → H} {a b C x : ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ (n + 1) f (Icc a b)) (hx : x ∈ Icc a b)
    (hC : ∀ y ∈ Icc a b, ‖iteratedDerivWithin (n + 1) f (Icc a b) y‖ ≤ C) :
    ‖f x - taylorWithinEval f n (Icc a b) a x‖ ≤
      C * (x - a) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp
  have hab_lt : a < b := hax.trans_le hx.2
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab_lt
  have hf' := hf.differentiableOn_iteratedDerivWithin (mod_cast n.lt_succ_self) hu
  let G : ℝ → H := fun t ↦ taylorWithinEval f n (Icc a b) t x - taylorWithinEval f n (Icc a b) a x
  let B : ℝ → ℝ :=
    fun t ↦ C * ((x - a) ^ (n + 1) - (x - t) ^ (n + 1)) / (Nat.factorial (n + 1) : ℝ)
  have hG_cont : ContinuousOn G (Icc a x) := ((continuousOn_taylorWithinEval hu hf.of_succ).mono
    (Icc_subset_Icc_right hx.2)).sub continuousOn_const
  have hG_deriv : ∀ t ∈ Ico a x, HasDerivWithinAt G
      (((Nat.factorial n : ℝ)⁻¹ * (x - t) ^ n) • iteratedDerivWithin (n + 1) f (Icc a b) t)
      (Ici t) t := fun t ht ↦ by
    have ht_d := hasDerivWithinAt_taylorWithinEval_at_Icc x hab_lt
      ⟨ht.1, ht.2.le.trans hx.2⟩ hf.of_succ hf'
    exact ((ht_d.fun_sub (hasDerivWithinAt_const t (Icc a b) _)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2.trans_le hx.2⟩)).congr_deriv (sub_zero _)
  have hB_deriv : ∀ t, HasDerivAt B (C * ((x - t) ^ n / (Nat.factorial n : ℝ))) t := fun t ↦ by
    have hpow := (hasDerivAt_const t ((x - a) ^ (n + 1))).fun_sub (monomial_has_deriv_aux t x n)
    refine ((hpow.const_mul C).div_const (Nat.factorial (n + 1) : ℝ)).congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hnf : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, hnf]; ring
  have hbound : ∀ t ∈ Ico a x, ‖((Nat.factorial n : ℝ)⁻¹ * (x - t) ^ n) •
      iteratedDerivWithin (n + 1) f (Icc a b) t‖ ≤
      C * ((x - t) ^ n / (Nat.factorial n : ℝ)) := fun t ht ↦ by
    have hnonneg : 0 ≤ (Nat.factorial n : ℝ)⁻¹ * (x - t) ^ n :=
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (pow_nonneg (sub_nonneg.2 ht.2.le) _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    calc ((Nat.factorial n : ℝ)⁻¹ * (x - t) ^ n) * ‖iteratedDerivWithin (n + 1) f (Icc a b) t‖
        ≤ ((Nat.factorial n : ℝ)⁻¹ * (x - t) ^ n) * C :=
          mul_le_mul_of_nonneg_left (hC t ⟨ht.1, ht.2.le.trans hx.2⟩) hnonneg
      _ = C * ((x - t) ^ n / (Nat.factorial n : ℝ)) := by ring
  simpa [G, B] using image_norm_le_of_norm_deriv_right_le_deriv_boundary hG_cont hG_deriv
    (by simp [G, B]) hB_deriv hbound (right_mem_Icc.2 hax.le)

private lemma artEulerResidual_sub_eq_taylor_remainder {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {x : ℝ → H} {ψ : ℝ → ℝ} {t₀ h₀ h θ₀ : ℝ} (hh₀ : 0 < h₀)
    (hx_c2 : ContDiffOn ℝ 2 x (Icc t₀ (t₀ + h₀))) (hψ_cont : ContinuousOn ψ (Icc t₀ (t₀ + h₀)))
    (hode : ∀ t ∈ Ioo t₀ (t₀ + h₀),
      HasDerivAt x (θ₀ • probFlowField T f g Shat (x t) (ψ t)) t ∧ HasDerivAt ψ θ₀ t)
    (hf : DifferentiableAt ℝ f (T - ψ t₀)) (hg : DifferentiableAt ℝ g (T - ψ t₀))
    (hS : DifferentiableAt ℝ (Function.uncurry Shat) (T - ψ t₀, x t₀)) :
    artEulerResidual T f g Shat x ψ t₀ h θ₀ -
        ((h ^ 2 / 2) * θ₀ ^ 2) • eulerErrorCoeff T f g Shat (x t₀) (ψ t₀) =
      x (t₀ + h) - taylorWithinEval x 2 (Icc t₀ (t₀ + h₀)) t₀ (t₀ + h) := by
  have hd1 := derivWithin_art_constant_control hh₀ hx_c2 hψ_cont
    (fun t ht ↦ (hode t ht).1) hf hg hS
  have hd2 := iteratedDerivWithin_two_art_constant_control hh₀ hx_c2 hψ_cont hode hf hg hS
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, inv_one, pow_zero, pow_one, mul_one, one_mul, add_sub_cancel_left,
    iteratedDerivWithin_zero, iteratedDerivWithin_one]
  rw [hd1, hd2, artEulerResidual_apply]
  simp only [smul_smul, div_eq_inv_mul]; module

/-- **Second-order Euler local truncation error bound**: for `x` of class `C^3` on
`[t₀, t₀ + h₀]` (`0 < h₀`) under constant control `θ₀`,
`‖E - ((h^2/2) * θ₀^2) • Q(x(t₀), ψ(t₀))‖ ≤ C * h^3 / 6` for `h ∈ [0, h₀]`. -/
theorem artEulerResidual_taylor_remainder_bound {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {x : ℝ → H} {ψ : ℝ → ℝ} {t₀ h₀ θ₀ C : ℝ} (hh₀ : 0 < h₀)
    (hx_c3 : ContDiffOn ℝ 3 x (Icc t₀ (t₀ + h₀))) (hψ_cont : ContinuousOn ψ (Icc t₀ (t₀ + h₀)))
    (hode : ∀ t ∈ Ioo t₀ (t₀ + h₀),
      HasDerivAt x (θ₀ • probFlowField T f g Shat (x t) (ψ t)) t ∧ HasDerivAt ψ θ₀ t)
    (hf : DifferentiableAt ℝ f (T - ψ t₀)) (hg : DifferentiableAt ℝ g (T - ψ t₀))
    (hS : DifferentiableAt ℝ (Function.uncurry Shat) (T - ψ t₀, x t₀))
    (hC : ∀ y ∈ Icc t₀ (t₀ + h₀), ‖iteratedDerivWithin 3 x (Icc t₀ (t₀ + h₀)) y‖ ≤ C)
    {h : ℝ} (hh : h ∈ Icc 0 h₀) :
    ‖artEulerResidual T f g Shat x ψ t₀ h θ₀ -
        ((h ^ 2 / 2) * θ₀ ^ 2) • eulerErrorCoeff T f g Shat (x t₀) (ψ t₀)‖ ≤ C * h ^ 3 / 6 := by
  rw [artEulerResidual_sub_eq_taylor_remainder hh₀ (hx_c3.of_le (by norm_num))
    hψ_cont hode hf hg hS]
  have hmem : t₀ + h ∈ Icc t₀ (t₀ + h₀) := ⟨by linarith [hh.1], by linarith [hh.2]⟩
  simpa only [add_sub_cancel_left, show (Nat.factorial 3 : ℝ) = 6 by norm_num] using
    norm_sub_taylorWithinEval_le (n := 2) hx_c3 hmem hC

/-- **Big-O local truncation error**: for `x` of class `C^3` on `[t₀, t₀ + h₀]` (`0 < h₀`)
under constant control `θ₀`, the residual remainder is `O(h^3)`. -/
theorem artEulerResidual_isBigO {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {x : ℝ → H} {ψ : ℝ → ℝ} {t₀ h₀ θ₀ : ℝ} (hh₀ : 0 < h₀)
    (hx_c3 : ContDiffOn ℝ 3 x (Icc t₀ (t₀ + h₀))) (hψ_cont : ContinuousOn ψ (Icc t₀ (t₀ + h₀)))
    (hode : ∀ t ∈ Ioo t₀ (t₀ + h₀),
      HasDerivAt x (θ₀ • probFlowField T f g Shat (x t) (ψ t)) t ∧ HasDerivAt ψ θ₀ t)
    (hf : DifferentiableAt ℝ f (T - ψ t₀)) (hg : DifferentiableAt ℝ g (T - ψ t₀))
    (hS : DifferentiableAt ℝ (Function.uncurry Shat) (T - ψ t₀, x t₀)) :
    (fun h ↦ artEulerResidual T f g Shat x ψ t₀ h θ₀ -
        ((h ^ 2 / 2) * θ₀ ^ 2) • eulerErrorCoeff T f g Shat (x t₀) (ψ t₀)) =O[𝓝[≥] (0 : ℝ)]
      fun h ↦ h ^ 3 := by
  have hlt : t₀ < t₀ + h₀ := lt_add_of_pos_right t₀ hh₀
  have hcont3 :=
    (hx_c3.continuousOn_iteratedDerivWithin (m := 3) le_rfl (uniqueDiffOn_Icc hlt)).norm
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, left_mem_Icc.2 hlt.le⟩ hcont3
  refine Asymptotics.isBigO_iff.2 ⟨‖iteratedDerivWithin 3 x (Icc t₀ (t₀ + h₀)) y₀‖ / 6, ?_⟩
  filter_upwards [Icc_mem_nhdsGE hh₀] with h hh
  have hbound := artEulerResidual_taylor_remainder_bound hh₀ hx_c3 hψ_cont hode hf hg hS
    (fun _ hy ↦ hy₀ hy) hh
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh.1 3)]; linarith

/-- **Little-o local truncation error** (in `t` as `t → t₀⁺`) under `ContDiffOn ℝ 2` on
`[t₀, t₀ + h₀]` (`0 < h₀`). -/
theorem artEulerResidual_isLittleO_of_contDiffOn_two {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {x : ℝ → H} {ψ : ℝ → ℝ} {t₀ h₀ θ₀ : ℝ} (hh₀ : 0 < h₀)
    (hx_c2 : ContDiffOn ℝ 2 x (Icc t₀ (t₀ + h₀))) (hψ_cont : ContinuousOn ψ (Icc t₀ (t₀ + h₀)))
    (hode : ∀ t ∈ Ioo t₀ (t₀ + h₀),
      HasDerivAt x (θ₀ • probFlowField T f g Shat (x t) (ψ t)) t ∧ HasDerivAt ψ θ₀ t)
    (hf : DifferentiableAt ℝ f (T - ψ t₀)) (hg : DifferentiableAt ℝ g (T - ψ t₀))
    (hS : DifferentiableAt ℝ (Function.uncurry Shat) (T - ψ t₀, x t₀)) :
    (fun t ↦ artEulerResidual T f g Shat x ψ t₀ (t - t₀) θ₀ -
        (((t - t₀) ^ 2 / 2) * θ₀ ^ 2) • eulerErrorCoeff T f g Shat (x t₀) (ψ t₀)) =o[𝓝[≥] t₀]
      fun t ↦ (t - t₀) ^ 2 := by
  have hlt : t₀ < t₀ + h₀ := lt_add_of_pos_right t₀ hh₀
  have htaylor := taylor_isLittleO (n := 2) (convex_Icc t₀ (t₀ + h₀))
    (left_mem_Icc.2 hlt.le) hx_c2
  rw [nhdsWithin_Icc_eq_nhdsGE hlt] at htaylor; refine htaylor.congr_left fun t ↦ ?_
  simpa only [add_sub_cancel] using
    (artEulerResidual_sub_eq_taylor_remainder hh₀ hx_c2 hψ_cont hode hf hg hS (h := t - t₀)).symm

/-- **Little-o local truncation error** in step size `h` as `h → 0⁺` under `ContDiffOn ℝ 2`. -/
theorem artEulerResidual_isLittleO {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {x : ℝ → H} {ψ : ℝ → ℝ} {t₀ h₀ θ₀ : ℝ} (hh₀ : 0 < h₀)
    (hx_c2 : ContDiffOn ℝ 2 x (Icc t₀ (t₀ + h₀))) (hψ_cont : ContinuousOn ψ (Icc t₀ (t₀ + h₀)))
    (hode : ∀ t ∈ Ioo t₀ (t₀ + h₀),
      HasDerivAt x (θ₀ • probFlowField T f g Shat (x t) (ψ t)) t ∧ HasDerivAt ψ θ₀ t)
    (hf : DifferentiableAt ℝ f (T - ψ t₀)) (hg : DifferentiableAt ℝ g (T - ψ t₀))
    (hS : DifferentiableAt ℝ (Function.uncurry Shat) (T - ψ t₀, x t₀)) :
    (fun h ↦ artEulerResidual T f g Shat x ψ t₀ h θ₀ -
        ((h ^ 2 / 2) * θ₀ ^ 2) • eulerErrorCoeff T f g Shat (x t₀) (ψ t₀)) =o[𝓝[≥] (0 : ℝ)]
      fun h ↦ h ^ 2 := by
  have htend : Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝[≥] 0) (𝓝[≥] t₀) := tendsto_nhdsWithin_iff.2
    ⟨by simpa only [add_zero] using ((continuous_const_add t₀).continuousAt
      (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
      Eventually.mono self_mem_nhdsWithin fun _ hh ↦ le_add_of_nonneg_right hh⟩
  simpa only [Function.comp_def, add_sub_cancel_left] using
    (artEulerResidual_isLittleO_of_contDiffOn_two hh₀ hx_c2 hψ_cont hode hf hg hS).comp_tendsto
      htend

end TaylorRemainder

end Papers.arxiv_2607_02137

end
