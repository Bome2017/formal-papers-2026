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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2607_02137.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Policy Evaluation and Policy Improvement for ART-RL

Formalization of Theorem 2 (`thm_policy_improvement`) from Section 5.1 of `arXiv:2607.02137v1`
(`main_v1.tex`, `\eqref{eq_thm2_j}`–`\eqref{eq_thm2_policy}`).
-/

public section

namespace Papers.arxiv_2607_02137

open Filter MeasureTheory Set

section PolicyEvalImprovement

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### 1. Classical Space-Time Regularity, PDEs, and Improved Policy Mean -/

/-- Classical `C^1` regularity on `[s₀, T] × H × ℝ`: continuity of `Φ`, `∂ₜ Φ`, `∇ₓ Φ`, and
`∂_ψ Φ` together with joint Fréchet differentiability on `[s₀, T] × H × ℝ`. -/
@[expose] def IsStateTimeC1 (s₀ T : ℝ) (Φ : ℝ → H → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × H × ℝ ↦ Φ p.1 p.2.1 p.2.2) (Icc s₀ T ×ˢ Set.univ ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × H × ℝ ↦ deriv (fun τ ↦ Φ τ p.2.1 p.2.2) p.1)
      (Icc s₀ T ×ˢ Set.univ ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × H × ℝ ↦ gradient (fun y ↦ Φ p.1 y p.2.2) p.2.1)
      (Icc s₀ T ×ˢ Set.univ ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × H × ℝ ↦ deriv (fun ψ' ↦ Φ p.1 p.2.1 ψ') p.2.2)
      (Icc s₀ T ×ˢ Set.univ ×ˢ Set.univ) ∧
    (∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ),
      DifferentiableAt ℝ (fun p : ℝ × H × ℝ ↦ Φ p.1 p.2.1 p.2.2) (t, x, ψ))

lemma isStateTimeC1_iff {s₀ T : ℝ} {Φ : ℝ → H → ℝ → ℝ} :
    IsStateTimeC1 s₀ T Φ ↔
      ContinuousOn (fun p : ℝ × H × ℝ ↦ Φ p.1 p.2.1 p.2.2) (Icc s₀ T ×ˢ Set.univ ×ˢ Set.univ) ∧
        ContinuousOn (fun p : ℝ × H × ℝ ↦ deriv (fun τ ↦ Φ τ p.2.1 p.2.2) p.1)
          (Icc s₀ T ×ˢ Set.univ ×ˢ Set.univ) ∧
        ContinuousOn (fun p : ℝ × H × ℝ ↦ gradient (fun y ↦ Φ p.1 y p.2.2) p.2.1)
          (Icc s₀ T ×ˢ Set.univ ×ˢ Set.univ) ∧
        ContinuousOn (fun p : ℝ × H × ℝ ↦ deriv (fun ψ' ↦ Φ p.1 p.2.1 ψ') p.2.2)
          (Icc s₀ T ×ˢ Set.univ ×ˢ Set.univ) ∧
        (∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ),
          DifferentiableAt ℝ (fun p : ℝ × H × ℝ ↦ Φ p.1 p.2.1 p.2.2) (t, x, ψ)) := Iff.rfl

/-- Classical solution `vbar` on `[s₀, T] × H × ℝ` to the linear policy-evaluation PDE
`∂ₜ vbar + (⟨∇ₓ vbar, F(x, ψ)⟩ + ∂_ψ vbar - γ) μ - ‖Q(x, ψ)‖ μ^2 = 0` with
`vbar(T, x, ψ) = γ T`. -/
@[expose] def IsPolicyEvalPDESolution (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ)
    (μ : ℝ → H → ℝ → ℝ) (s₀ : ℝ) (vbar : ℝ → H → ℝ → ℝ) : Prop :=
  IsStateTimeC1 s₀ T vbar ∧
    (∀ t ∈ Ioo s₀ T, ∀ (x : H) (ψ : ℝ),
      deriv (fun τ ↦ vbar τ x ψ) t +
        (inner ℝ (gradient (fun y ↦ vbar t y ψ) x) (probFlowField T f g Shat x ψ) +
          deriv (fun ψ' ↦ vbar t x ψ') ψ - γ) * μ t x ψ -
        ‖eulerErrorCoeff T f g Shat x ψ‖ * μ t x ψ ^ 2 = 0) ∧
    (∀ (x : H) (ψ : ℝ), vbar T x ψ = γ * T)

lemma isPolicyEvalPDESolution_iff {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} {γ : ℝ}
    {μ : ℝ → H → ℝ → ℝ} {s₀ : ℝ} {vbar : ℝ → H → ℝ → ℝ} :
    IsPolicyEvalPDESolution T f g Shat γ μ s₀ vbar ↔
      IsStateTimeC1 s₀ T vbar ∧
        (∀ t ∈ Ioo s₀ T, ∀ (x : H) (ψ : ℝ),
          deriv (fun τ ↦ vbar τ x ψ) t +
            (inner ℝ (gradient (fun y ↦ vbar t y ψ) x) (probFlowField T f g Shat x ψ) +
              deriv (fun ψ' ↦ vbar t x ψ') ψ - γ) * μ t x ψ -
            ‖eulerErrorCoeff T f g Shat x ψ‖ * μ t x ψ ^ 2 = 0) ∧
        (∀ (x : H) (ψ : ℝ), vbar T x ψ = γ * T) := Iff.rfl

/-- Classical solution `J` on `[s₀, T] × H × ℝ` to the Feynman-Kac PDE
`∂ₜ J + (⟨∇ₓ J, F(x, ψ)⟩ + ∂_ψ J - γ) μ - ‖Q(x, ψ)‖ μ^2 - lam = 0` with
`J(T, x, ψ) = (γ + lam) T`. -/
@[expose] def IsFeynmanKacValuePDESolution (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ lam : ℝ) (μ : ℝ → H → ℝ → ℝ) (s₀ : ℝ) (J : ℝ → H → ℝ → ℝ) : Prop :=
  IsStateTimeC1 s₀ T J ∧
    (∀ t ∈ Ioo s₀ T, ∀ (x : H) (ψ : ℝ),
      deriv (fun τ ↦ J τ x ψ) t +
        (inner ℝ (gradient (fun y ↦ J t y ψ) x) (probFlowField T f g Shat x ψ) +
          deriv (fun ψ' ↦ J t x ψ') ψ - γ) * μ t x ψ -
        ‖eulerErrorCoeff T f g Shat x ψ‖ * μ t x ψ ^ 2 - lam = 0) ∧
    (∀ (x : H) (ψ : ℝ), J T x ψ = (γ + lam) * T)

lemma isFeynmanKacValuePDESolution_iff {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {γ lam : ℝ} {μ : ℝ → H → ℝ → ℝ} {s₀ : ℝ} {J : ℝ → H → ℝ → ℝ} :
    IsFeynmanKacValuePDESolution T f g Shat γ lam μ s₀ J ↔
      IsStateTimeC1 s₀ T J ∧
        (∀ t ∈ Ioo s₀ T, ∀ (x : H) (ψ : ℝ),
          deriv (fun τ ↦ J τ x ψ) t +
            (inner ℝ (gradient (fun y ↦ J t y ψ) x) (probFlowField T f g Shat x ψ) +
              deriv (fun ψ' ↦ J t x ψ') ψ - γ) * μ t x ψ -
            ‖eulerErrorCoeff T f g Shat x ψ‖ * μ t x ψ ^ 2 - lam = 0) ∧
        (∀ (x : H) (ψ : ℝ), J T x ψ = (γ + lam) * T) := Iff.rfl

/-- The **improved Gaussian policy mean**
`μtilde(t, x, ψ) = (⟨∇ₓ vbar(t, x, ψ), F(x, ψ)⟩ + ∂_ψ vbar(t, x, ψ) - γ) / (2 ‖Q(x, ψ)‖)`. -/
@[expose] noncomputable def improvedPolicyMean (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) (vbar : ℝ → H → ℝ → ℝ) (t : ℝ) (x : H) (ψ : ℝ) : ℝ :=
  (inner ℝ (gradient (fun y ↦ vbar t y ψ) x) (probFlowField T f g Shat x ψ) +
    deriv (fun ψ' ↦ vbar t x ψ') ψ - γ) / (2 * ‖eulerErrorCoeff T f g Shat x ψ‖)

lemma improvedPolicyMean_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) (vbar : ℝ → H → ℝ → ℝ) :
    improvedPolicyMean T f g Shat γ vbar = fun t x ψ ↦
      (inner ℝ (gradient (fun y ↦ vbar t y ψ) x) (probFlowField T f g Shat x ψ) +
        deriv (fun ψ' ↦ vbar t x ψ') ψ - γ) / (2 * ‖eulerErrorCoeff T f g Shat x ψ‖) := rfl

lemma improvedPolicyMean_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) (vbar : ℝ → H → ℝ → ℝ) (t : ℝ) (x : H) (ψ : ℝ) :
    improvedPolicyMean T f g Shat γ vbar t x ψ =
      (inner ℝ (gradient (fun y ↦ vbar t y ψ) x) (probFlowField T f g Shat x ψ) +
        deriv (fun ψ' ↦ vbar t x ψ') ψ - γ) / (2 * ‖eulerErrorCoeff T f g Shat x ψ‖) := rfl

/-! ### 2. Space-Time Chain Rule and Exploratory Trajectory Integration Helpers -/

/-- **Space-time chain rule** on `ℝ × H × ℝ`: if `Φ` is jointly Fréchet differentiable at
`(t, x t, ψ t)` and `x`, `ψ` are differentiable at `t`, then `τ ↦ Φ τ (x τ) (ψ τ)` has
derivative `∂ₜ Φ + ⟨∇ₓ Φ, x'⟩ + ∂_ψ Φ * ψ'` at `t`. -/
theorem hasDerivAt_comp_stateTime {Φ : ℝ → H → ℝ → ℝ} {x : ℝ → H} {ψ : ℝ → ℝ}
    {v_x : H} {v_ψ t : ℝ}
    (hΦ : DifferentiableAt ℝ (fun p : ℝ × H × ℝ ↦ Φ p.1 p.2.1 p.2.2) (t, x t, ψ t))
    (hx : HasDerivAt x v_x t) (hψ : HasDerivAt ψ v_ψ t) :
    HasDerivAt (fun τ ↦ Φ τ (x τ) (ψ τ))
      (deriv (fun τ ↦ Φ τ (x t) (ψ t)) t +
        inner ℝ (gradient (fun y ↦ Φ t y (ψ t)) (x t)) v_x +
        deriv (fun ψ' ↦ Φ t (x t) ψ') (ψ t) * v_ψ) t := by
  let L := fderiv ℝ (fun p : ℝ × H × ℝ ↦ Φ p.1 p.2.1 p.2.2) (t, x t, ψ t)
  have hF : HasFDerivAt (fun p : ℝ × H × ℝ ↦ Φ p.1 p.2.1 p.2.2) L (t, x t, ψ t) :=
    hΦ.hasFDerivAt
  have hcomp : HasDerivAt (fun τ ↦ Φ τ (x τ) (ψ τ)) (L (1, v_x, v_ψ)) t := by
    simpa only [Function.comp_def, id_eq] using
      hF.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hx.prodMk hψ))
  have ht : deriv (fun τ ↦ Φ τ (x t) (ψ t)) t = L (1, 0, 0) := by
    simpa only [Function.comp_def, id_eq] using (hF.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk ((hasDerivAt_const t (x t)).prodMk
        (hasDerivAt_const t (ψ t))))).deriv
  have hxgrad : inner ℝ (gradient (fun y ↦ Φ t y (ψ t)) (x t)) v_x = L (0, v_x, 0) := by
    let ι : H →L[ℝ] (ℝ × H × ℝ) :=
      (0 : H →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ H).prod (0 : H →L[ℝ] ℝ))
    have hι : HasFDerivAt (fun y : H ↦ (t, y, ψ t)) ι (x t) :=
      (hasFDerivAt_const t (x t)).prodMk
        ((hasFDerivAt_id (x t)).prodMk (hasFDerivAt_const (ψ t) (x t)))
    have hfx : HasFDerivAt (fun y ↦ Φ t y (ψ t)) (L.comp ι) (x t) := by
      simpa only [Function.comp_def] using hF.comp (x t) hι
    rw [inner_gradient_left, hfx.fderiv]; rfl
  have hψderiv : deriv (fun ψ' ↦ Φ t (x t) ψ') (ψ t) = L (0, 0, 1) := by
    simpa only [Function.comp_def, id_eq] using (hF.comp_hasDerivAt (ψ t)
      ((hasDerivAt_const (ψ t) t).prodMk
        ((hasDerivAt_const (ψ t) (x t)).prodMk (hasDerivAt_id (ψ t))))).deriv
  have hsum : (1, v_x, v_ψ) = ((1 : ℝ), (0 : H), (0 : ℝ)) + (0, v_x, 0) +
      v_ψ • ((0 : ℝ), (0 : H), (1 : ℝ)) := by ext <;> simp
  rw [hsum, L.map_add, L.map_add, L.map_smul, smul_eq_mul, mul_comm, ← ht, ← hxgrad, ← hψderiv]
    at hcomp
  exact hcomp

omit [CompleteSpace H] in
private lemma intervalIntegrable_inner_continuousOn_left {g h : ℝ → H} {a b : ℝ}
    (hg : ContinuousOn g (uIcc a b)) (hh : IntervalIntegrable h volume a b) :
    IntervalIntegrable (fun t ↦ inner ℝ (g t) (h t)) volume a b := by
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hg
  have hg_ae : AEStronglyMeasurable g (volume.restrict (uIoc a b)) :=
    (hg.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hinner_ae : AEStronglyMeasurable (fun t ↦ inner ℝ (g t) (h t))
      (volume.restrict (uIoc a b)) :=
    continuous_inner.comp_aestronglyMeasurable
      (hg_ae.prodMk hh.aestronglyMeasurable_restrict_uIoc)
  refine (hh.norm.const_mul C).mono_fun' hinner_ae ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_
  exact (norm_inner_le_norm (g t) (h t)).trans
    (mul_le_mul_of_nonneg_right (hC t (uIoc_subset_uIcc ht)) (norm_nonneg _))

private lemma integral_stateTime_deriv_vbar_eq {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {γ : ℝ} {μ μ' : ℝ → H → ℝ → ℝ} {s₀ s : ℝ} {vbar : ℝ → H → ℝ → ℝ}
    {x' : ℝ → H} {ψ' : ℝ → ℝ}
    (hv : IsPolicyEvalPDESolution T f g Shat γ μ s₀ vbar)
    (hs : s ∈ Icc s₀ T) (htraj : IsExploratoryTrajectory T f g Shat μ' s x' ψ') :
    IntervalIntegrable (fun t ↦
      deriv (fun τ ↦ vbar τ (x' t) (ψ' t)) t +
        (inner ℝ (gradient (fun y ↦ vbar t y (ψ' t)) (x' t))
            (probFlowField T f g Shat (x' t) (ψ' t)) +
          deriv (fun φ ↦ vbar t (x' t) φ) (ψ' t)) * μ' t (x' t) (ψ' t)) volume s T ∧
      ∫ t in s..T,
        (deriv (fun τ ↦ vbar τ (x' t) (ψ' t)) t +
          (inner ℝ (gradient (fun y ↦ vbar t y (ψ' t)) (x' t))
              (probFlowField T f g Shat (x' t) (ψ' t)) +
            deriv (fun φ ↦ vbar t (x' t) φ) (ψ' t)) * μ' t (x' t) (ψ' t)) =
        γ * T - vbar s (x' s) (ψ' s) := by
  let g' : ℝ → ℝ := fun t ↦ deriv (fun τ ↦ vbar τ (x' t) (ψ' t)) t +
    (inner ℝ (gradient (fun y ↦ vbar t y (ψ' t)) (x' t))
        (probFlowField T f g Shat (x' t) (ψ' t)) +
      deriv (fun φ ↦ vbar t (x' t) φ) (ψ' t)) * μ' t (x' t) (ψ' t)
  change IntervalIntegrable g' volume s T ∧ ∫ t in s..T, g' t = γ * T - vbar s (x' s) (ψ' s)
  rw [isPolicyEvalPDESolution_iff, isStateTimeC1_iff] at hv
  obtain ⟨⟨hv_cont, hv_dt, hv_grad, hv_dψ, hv_diff⟩, _, hv_term⟩ := hv
  rw [isExploratoryTrajectory_iff, isArtTrajectory_iff] at htraj
  obtain ⟨hx_cont, hψ_cont, hF_int, hμ'_int, hderiv⟩ := htraj
  have hsub : Icc s T ⊆ Icc s₀ T := Icc_subset_Icc_left hs.1
  have hpath_cont : ContinuousOn (fun t ↦ (t, x' t, ψ' t)) (Icc s T) :=
    continuousOn_id.prodMk (hx_cont.prodMk hψ_cont)
  have hmap : MapsTo (fun t ↦ (t, x' t, ψ' t)) (Icc s T) (Icc s₀ T ×ˢ Set.univ ×ˢ Set.univ) :=
    fun t ht ↦ ⟨hsub ht, trivial, trivial⟩
  have h1_int := ((uIcc_of_le hs.2).symm ▸ hv_dt.comp hpath_cont hmap).intervalIntegrable
    (μ := volume)
  have h2_int := intervalIntegrable_inner_continuousOn_left
    ((uIcc_of_le hs.2).symm ▸ hv_grad.comp hpath_cont hmap) hF_int
  have h3_int := hμ'_int.continuousOn_mul ((uIcc_of_le hs.2).symm ▸ hv_dψ.comp hpath_cont hmap)
  have heq : ∀ t,
      deriv (fun τ ↦ vbar τ (x' t) (ψ' t)) t +
        inner ℝ (gradient (fun y ↦ vbar t y (ψ' t)) (x' t))
          (μ' t (x' t) (ψ' t) • probFlowField T f g Shat (x' t) (ψ' t)) +
        deriv (fun φ ↦ vbar t (x' t) φ) (ψ' t) * μ' t (x' t) (ψ' t) = g' t := fun t ↦ by
    dsimp only [g']; rw [inner_smul_right]; ring
  have hint : IntervalIntegrable g' volume s T := by
    simpa only [Function.comp_def, heq] using (h1_int.add h2_int).add h3_int
  refine ⟨hint, ?_⟩
  have hφ_deriv : ∀ t ∈ Ioo s T, HasDerivAt (fun τ ↦ vbar τ (x' τ) (ψ' τ)) (g' t) t :=
    fun t ht ↦ by
      rw [← heq t]
      exact hasDerivAt_comp_stateTime (hv_diff t (hsub (Ioo_subset_Icc_self ht)) (x' t) (ψ' t))
        (hderiv t ht).1 (hderiv t ht).2
  simpa only [Function.comp_def, hv_term] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2
      (hv_cont.comp hpath_cont hmap) hφ_deriv hint

/-! ### 3. Theorem 2(i): Policy Evaluation and Uniqueness Along Trajectories -/

/-- **Policy evaluation identity**: if `vbar` solves the linear policy-evaluation PDE for `μ` on
`[s₀, T]`, `0 ≤ lam`, `s ∈ [s₀, T]`, and `(x, ψ)` is an exploratory trajectory for `μ` on `[s, T]`
with `Q ≠ 0`, then `artRlObjective T f g Shat γ lam μ x ψ s = vbar s (x s) (ψ s) + lam * s`. -/
theorem policy_evaluation_value_eq {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} {γ lam : ℝ}
    {μ : ℝ → H → ℝ → ℝ} {s₀ s : ℝ} {vbar : ℝ → H → ℝ → ℝ} {x : ℝ → H} {ψ : ℝ → ℝ}
    (hv : IsPolicyEvalPDESolution T f g Shat γ μ s₀ vbar) (hlam : 0 ≤ lam) (hs : s ∈ Icc s₀ T)
    (htraj : IsExploratoryTrajectory T f g Shat μ s x ψ)
    (hQ : ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (x t) (ψ t) ≠ 0) :
    artRlObjective T f g Shat γ lam μ x ψ s = vbar s (x s) (ψ s) + lam * s := by
  let g' : ℝ → ℝ := fun t ↦ deriv (fun τ ↦ vbar τ (x t) (ψ t)) t +
    (inner ℝ (gradient (fun y ↦ vbar t y (ψ t)) (x t)) (probFlowField T f g Shat (x t) (ψ t)) +
      deriv (fun φ ↦ vbar t (x t) φ) (ψ t)) * μ t (x t) (ψ t)
  obtain ⟨hint_vbar, hint_eq⟩ := integral_stateTime_deriv_vbar_eq hv hs htraj
  change IntervalIntegrable g' volume s T at hint_vbar
  change ∫ t in s..T, g' t = γ * T - vbar s (x s) (ψ s) at hint_eq
  rw [isPolicyEvalPDESolution_iff] at hv
  have hcongr : (Ioo s T).EqOn
      (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * μ t (x t) (ψ t) ^ 2 -
        γ * μ t (x t) (ψ t) - lam) (fun t ↦ -g' t - lam) := fun t ht ↦ by
    dsimp only [g']; linarith [hv.2.1 t ⟨lt_of_le_of_lt hs.1 ht.1, ht.2⟩ (x t) (ψ t)]
  have hint_neg : IntervalIntegrable (fun t ↦ -g' t) volume s T := hint_vbar.neg
  rw [artRlObjective_eq_mean_form T f g Shat γ hlam μ x ψ hs.2 hQ,
    intervalIntegral.integral_congr_Ioo_of_le hs.2 hcongr,
    intervalIntegral.integral_sub hint_neg intervalIntegrable_const,
    intervalIntegral.integral_neg, hint_eq, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma isStateTimeC1_add_mul_fst {s₀ T c : ℝ} {Φ : ℝ → H → ℝ → ℝ}
    (hΦ : IsStateTimeC1 s₀ T Φ) :
    IsStateTimeC1 s₀ T (fun t x ψ ↦ Φ t x ψ + c * t) ∧
      (∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ),
        deriv (fun τ ↦ Φ τ x ψ + c * τ) t = deriv (fun τ ↦ Φ τ x ψ) t + c) := by
  rw [isStateTimeC1_iff] at hΦ ⊢
  obtain ⟨h_cont, h_dt, h_grad, h_dψ, h_diff⟩ := hΦ
  have hdt_eq : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ),
      deriv (fun τ ↦ Φ τ x ψ + c * τ) t = deriv (fun τ ↦ Φ τ x ψ) t + c := by
    intro t ht x ψ
    have hΦt : DifferentiableAt ℝ (fun τ ↦ Φ τ x ψ) t := by
      simpa only [Function.comp_def, id_eq] using ((h_diff t ht x ψ).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk ((hasDerivAt_const t x).prodMk
          (hasDerivAt_const t ψ)))).differentiableAt
    have hct : HasDerivAt (fun τ ↦ c * τ) c t := by simpa using (hasDerivAt_id t).const_mul c
    exact (hΦt.hasDerivAt.add hct).deriv
  refine ⟨⟨h_cont.add (continuousOn_fst.const_smul c),
    (h_dt.add (continuousOn_const (c := c))).congr fun p hp ↦ hdt_eq p.1 hp.1 p.2.1 p.2.2,
    h_grad.congr fun p _ ↦ by simp only [gradient, fderiv_add_const],
    h_dψ.congr fun p _ ↦ by simp only [deriv_add_const],
    fun t ht x ψ ↦ (h_diff t ht x ψ).add (differentiableAt_fst.const_mul c)⟩, hdt_eq⟩

/-- Shifting a classical solution `J` of the Feynman-Kac PDE by `-lam * t` yields a classical
solution `vbar(t, x, ψ) = J(t, x, ψ) - lam * t` of the policy-evaluation PDE. -/
theorem isPolicyEvalPDESolution_sub_lam_mul {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {γ lam : ℝ} {μ : ℝ → H → ℝ → ℝ} {s₀ : ℝ} {J : ℝ → H → ℝ → ℝ}
    (hJ : IsFeynmanKacValuePDESolution T f g Shat γ lam μ s₀ J) :
    IsPolicyEvalPDESolution T f g Shat γ μ s₀ (fun t x ψ ↦ J t x ψ - lam * t) := by
  rw [isFeynmanKacValuePDESolution_iff] at hJ
  obtain ⟨hc, hJ_pde, hJ_term⟩ := hJ
  obtain ⟨hc', hdt_eq⟩ := isStateTimeC1_add_mul_fst (c := -lam) hc
  have hfn : (fun t (x : H) ψ ↦ J t x ψ - lam * t) = (fun t x ψ ↦ J t x ψ + (-lam) * t) := by
    funext t x ψ; ring
  rw [hfn, isPolicyEvalPDESolution_iff]
  refine ⟨hc', fun t ht x ψ ↦ ?_, fun x ψ ↦ by rw [hJ_term x ψ]; ring⟩
  have hgrad : gradient (fun y ↦ J t y ψ + (-lam) * t) x = gradient (fun y ↦ J t y ψ) x := by
    simp only [gradient, fderiv_add_const]
  rw [hdt_eq t (Ioo_subset_Icc_self ht) x ψ, hgrad]; simp only [deriv_add_const]
  linarith [hJ_pde t ht x ψ]

/-- Shifting a classical solution `vbar` of the policy-evaluation PDE by `+lam * t` yields a
classical solution `J(t, x, ψ) = vbar(t, x, ψ) + lam * t` of the Feynman-Kac PDE. -/
theorem isFeynmanKacValuePDESolution_add_lam_mul {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {γ lam : ℝ} {μ : ℝ → H → ℝ → ℝ} {s₀ : ℝ} {vbar : ℝ → H → ℝ → ℝ}
    (hv : IsPolicyEvalPDESolution T f g Shat γ μ s₀ vbar) :
    IsFeynmanKacValuePDESolution T f g Shat γ lam μ s₀ (fun t x ψ ↦ vbar t x ψ + lam * t) := by
  rw [isPolicyEvalPDESolution_iff] at hv
  obtain ⟨hc, hv_pde, hv_term⟩ := hv
  obtain ⟨hc', hdt_eq⟩ := isStateTimeC1_add_mul_fst (c := lam) hc
  rw [isFeynmanKacValuePDESolution_iff]
  refine ⟨hc', fun t ht x ψ ↦ ?_, fun x ψ ↦ by rw [hv_term x ψ]; ring⟩
  have hgrad : gradient (fun y ↦ vbar t y ψ + lam * t) x = gradient (fun y ↦ vbar t y ψ) x := by
    simp only [gradient, fderiv_add_const]
  rw [hdt_eq t (Ioo_subset_Icc_self ht) x ψ, hgrad]; simp only [deriv_add_const]
  linarith [hv_pde t ht x ψ]

/-- **Uniqueness along exploratory trajectories**: any two classical solutions `vbar₁`, `vbar₂` of
the linear policy-evaluation PDE for `μ` agree at `(s, x s, ψ s)` along any exploratory
trajectory `(x, ψ)` of `μ` on `[s, T]`. -/
theorem policy_eval_pde_unique_along_trajectory {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {γ : ℝ} {μ : ℝ → H → ℝ → ℝ} {s₀ s : ℝ} {vbar₁ vbar₂ : ℝ → H → ℝ → ℝ}
    {x : ℝ → H} {ψ : ℝ → ℝ}
    (hv₁ : IsPolicyEvalPDESolution T f g Shat γ μ s₀ vbar₁)
    (hv₂ : IsPolicyEvalPDESolution T f g Shat γ μ s₀ vbar₂)
    (hs : s ∈ Icc s₀ T) (htraj : IsExploratoryTrajectory T f g Shat μ s x ψ) :
    vbar₁ s (x s) (ψ s) = vbar₂ s (x s) (ψ s) := by
  let rhs (v : ℝ → H → ℝ → ℝ) (t : ℝ) : ℝ := deriv (fun τ ↦ v τ (x t) (ψ t)) t +
    (inner ℝ (gradient (fun y ↦ v t y (ψ t)) (x t)) (probFlowField T f g Shat (x t) (ψ t)) +
      deriv (fun φ ↦ v t (x t) φ) (ψ t)) * μ t (x t) (ψ t)
  obtain ⟨_, heq₁⟩ := integral_stateTime_deriv_vbar_eq hv₁ hs htraj
  obtain ⟨_, heq₂⟩ := integral_stateTime_deriv_vbar_eq hv₂ hs htraj
  change ∫ t in s..T, rhs vbar₁ t = γ * T - vbar₁ s (x s) (ψ s) at heq₁
  change ∫ t in s..T, rhs vbar₂ t = γ * T - vbar₂ s (x s) (ψ s) at heq₂
  rw [isPolicyEvalPDESolution_iff] at hv₁ hv₂
  have hcongr : (Ioo s T).EqOn (rhs vbar₁) (rhs vbar₂) := fun t ht ↦ by
    have ht₀ : t ∈ Ioo s₀ T := ⟨lt_of_le_of_lt hs.1 ht.1, ht.2⟩
    dsimp only [rhs]
    linarith [hv₁.2.1 t ht₀ (x t) (ψ t), hv₂.2.1 t ht₀ (x t) (ψ t)]
  have hint_eq : γ * T - vbar₁ s (x s) (ψ s) = γ * T - vbar₂ s (x s) (ψ s) := by
    rw [← heq₁, ← heq₂]
    exact intervalIntegral.integral_congr_Ioo_of_le hs.2 hcongr
  linarith

/-! ### 4. Theorem 2(ii): Exact Quadratic Gap and Policy Improvement -/

/-- **Exact quadratic policy-improvement gap identity**: under the policy-evaluation PDE
hypotheses on `[s₀, T]`, the gain in ART-RL objective from updating `μ` to
`μtilde = improvedPolicyMean T f g Shat γ vbar` along `(xtilde, ψtilde)` starting at `(x s, ψ s)`
equals `∫ t in s..T, ‖Q(xtilde t, ψtilde t)‖ * (μ t (xtilde t) (ψtilde t) - μtilde ...) ^ 2`. -/
theorem artRlObjective_improved_sub_eq {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} {γ lam : ℝ}
    {μ : ℝ → H → ℝ → ℝ} {s₀ s : ℝ} {vbar : ℝ → H → ℝ → ℝ}
    {x xtilde : ℝ → H} {ψ ψtilde : ℝ → ℝ}
    (hv : IsPolicyEvalPDESolution T f g Shat γ μ s₀ vbar) (hlam : 0 ≤ lam) (hs : s ∈ Icc s₀ T)
    (htraj : IsExploratoryTrajectory T f g Shat μ s x ψ)
    (htraj_tilde : IsExploratoryTrajectory T f g Shat
      (improvedPolicyMean T f g Shat γ vbar) s xtilde ψtilde)
    (hx0 : xtilde s = x s) (hψ0 : ψtilde s = ψ s)
    (hQ : ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (x t) (ψ t) ≠ 0)
    (hQ_tilde : ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (xtilde t) (ψtilde t) ≠ 0)
    (hint : IntervalIntegrable (fun t ↦
      ‖eulerErrorCoeff T f g Shat (xtilde t) (ψtilde t)‖ *
        (μ t (xtilde t) (ψtilde t) -
          improvedPolicyMean T f g Shat γ vbar t (xtilde t) (ψtilde t)) ^ 2) volume s T) :
    artRlObjective T f g Shat γ lam (improvedPolicyMean T f g Shat γ vbar) xtilde ψtilde s -
        artRlObjective T f g Shat γ lam μ x ψ s =
      ∫ t in s..T, ‖eulerErrorCoeff T f g Shat (xtilde t) (ψtilde t)‖ *
        (μ t (xtilde t) (ψtilde t) -
          improvedPolicyMean T f g Shat γ vbar t (xtilde t) (ψtilde t)) ^ 2 := by
  let g' : ℝ → ℝ := fun t ↦ deriv (fun τ ↦ vbar τ (xtilde t) (ψtilde t)) t +
    (inner ℝ (gradient (fun y ↦ vbar t y (ψtilde t)) (xtilde t))
        (probFlowField T f g Shat (xtilde t) (ψtilde t)) +
      deriv (fun φ ↦ vbar t (xtilde t) φ) (ψtilde t)) *
      improvedPolicyMean T f g Shat γ vbar t (xtilde t) (ψtilde t)
  have heval :
      artRlObjective T f g Shat γ lam μ x ψ s = vbar s (xtilde s) (ψtilde s) + lam * s := by
    rw [hx0, hψ0]; exact policy_evaluation_value_eq hv hlam hs htraj hQ
  obtain ⟨hint_vbar, heq_vbar⟩ := integral_stateTime_deriv_vbar_eq hv hs htraj_tilde
  change IntervalIntegrable g' volume s T at hint_vbar
  change ∫ t in s..T, g' t = γ * T - vbar s (xtilde s) (ψtilde s) at heq_vbar
  rw [isPolicyEvalPDESolution_iff] at hv
  have hcongr : (Ioo s T).EqOn
      (fun t ↦ -‖eulerErrorCoeff T f g Shat (xtilde t) (ψtilde t)‖ *
          improvedPolicyMean T f g Shat γ vbar t (xtilde t) (ψtilde t) ^ 2 -
        γ * improvedPolicyMean T f g Shat γ vbar t (xtilde t) (ψtilde t) - lam)
      (fun t ↦ ‖eulerErrorCoeff T f g Shat (xtilde t) (ψtilde t)‖ *
          (μ t (xtilde t) (ψtilde t) -
            improvedPolicyMean T f g Shat γ vbar t (xtilde t) (ψtilde t)) ^ 2 -
        g' t - lam) := by
    intro t ht
    dsimp only [g']
    let q := ‖eulerErrorCoeff T f g Shat (xtilde t) (ψtilde t)‖
    let μt := improvedPolicyMean T f g Shat γ vbar t (xtilde t) (ψtilde t)
    let dₓ := inner ℝ (gradient (fun y ↦ vbar t y (ψtilde t)) (xtilde t))
      (probFlowField T f g Shat (xtilde t) (ψtilde t))
    let dψ := deriv (fun φ ↦ vbar t (xtilde t) φ) (ψtilde t)
    let dt := deriv (fun τ ↦ vbar τ (xtilde t) (ψtilde t)) t
    have hq_nz : ‖eulerErrorCoeff T f g Shat (xtilde t) (ψtilde t)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (hQ_tilde t (Ioo_subset_Icc_self ht))
    have hgrad_eq : dₓ + dψ - γ = 2 * q * μt := by
      dsimp only [q, μt, dₓ, dψ]; rw [improvedPolicyMean_apply]; field_simp [hq_nz]
    have hpde := hv.2.1 t ⟨lt_of_le_of_lt hs.1 ht.1, ht.2⟩ (xtilde t) (ψtilde t)
    change dt + (dₓ + dψ - γ) * μ t (xtilde t) (ψtilde t) - q * μ t (xtilde t) (ψtilde t) ^ 2 = 0
      at hpde
    rw [hgrad_eq] at hpde
    have hdt_eq : dt = q * μ t (xtilde t) (ψtilde t) ^ 2 -
        (2 * q * μt) * μ t (xtilde t) (ψtilde t) := by linarith
    have hsum_eq : dₓ + dψ = 2 * q * μt + γ := by linarith [hgrad_eq]
    change -q * μt ^ 2 - γ * μt - lam =
      q * (μ t (xtilde t) (ψtilde t) - μt) ^ 2 - (dt + (dₓ + dψ) * μt) - lam
    rw [hdt_eq, hsum_eq]; ring
  rw [artRlObjective_eq_mean_form T f g Shat γ hlam
      (improvedPolicyMean T f g Shat γ vbar) xtilde ψtilde hs.2 hQ_tilde,
    heval, intervalIntegral.integral_congr_Ioo_of_le hs.2 hcongr,
    intervalIntegral.integral_sub (hint.sub hint_vbar) intervalIntegrable_const,
    intervalIntegral.integral_sub hint hint_vbar, heq_vbar,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Non-strict policy improvement**: the improved Gaussian policy with mean
`improvedPolicyMean T f g Shat γ vbar` achieves at least the ART-RL objective value of `μ` at
`(s, x s, ψ s)`. -/
theorem thm_policy_improvement {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} {γ lam : ℝ}
    {μ : ℝ → H → ℝ → ℝ} {s₀ s : ℝ} {vbar : ℝ → H → ℝ → ℝ}
    {x xtilde : ℝ → H} {ψ ψtilde : ℝ → ℝ}
    (hv : IsPolicyEvalPDESolution T f g Shat γ μ s₀ vbar) (hlam : 0 ≤ lam) (hs : s ∈ Icc s₀ T)
    (htraj : IsExploratoryTrajectory T f g Shat μ s x ψ)
    (htraj_tilde : IsExploratoryTrajectory T f g Shat
      (improvedPolicyMean T f g Shat γ vbar) s xtilde ψtilde)
    (hx0 : xtilde s = x s) (hψ0 : ψtilde s = ψ s)
    (hQ : ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (x t) (ψ t) ≠ 0)
    (hQ_tilde : ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (xtilde t) (ψtilde t) ≠ 0)
    (hint : IntervalIntegrable (fun t ↦
      ‖eulerErrorCoeff T f g Shat (xtilde t) (ψtilde t)‖ *
        (μ t (xtilde t) (ψtilde t) -
          improvedPolicyMean T f g Shat γ vbar t (xtilde t) (ψtilde t)) ^ 2) volume s T) :
    artRlObjective T f g Shat γ lam μ x ψ s ≤
      artRlObjective T f g Shat γ lam (improvedPolicyMean T f g Shat γ vbar) xtilde ψtilde s := by
  rw [← sub_nonneg,
    artRlObjective_improved_sub_eq hv hlam hs htraj htraj_tilde hx0 hψ0 hQ hQ_tilde hint]
  exact intervalIntegral.integral_nonneg hs.2 fun t _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)

/-- **Strict policy improvement**: if the squared policy-mean gap is nonzero at some `t₀ ∈ (s, T)`
and the quadratic-gap integrand is continuous on `[s, T]`, then the improved policy strictly
increases the ART-RL objective. -/
theorem thm_policy_improvement_strict {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} {γ lam : ℝ}
    {μ : ℝ → H → ℝ → ℝ} {s₀ s : ℝ} {vbar : ℝ → H → ℝ → ℝ}
    {x xtilde : ℝ → H} {ψ ψtilde : ℝ → ℝ}
    (hv : IsPolicyEvalPDESolution T f g Shat γ μ s₀ vbar) (hlam : 0 ≤ lam) (hs : s ∈ Icc s₀ T)
    (htraj : IsExploratoryTrajectory T f g Shat μ s x ψ)
    (htraj_tilde : IsExploratoryTrajectory T f g Shat
      (improvedPolicyMean T f g Shat γ vbar) s xtilde ψtilde)
    (hx0 : xtilde s = x s) (hψ0 : ψtilde s = ψ s)
    (hQ : ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (x t) (ψ t) ≠ 0)
    (hQ_tilde : ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (xtilde t) (ψtilde t) ≠ 0)
    (hcont : ContinuousOn (fun t ↦
      ‖eulerErrorCoeff T f g Shat (xtilde t) (ψtilde t)‖ *
        (μ t (xtilde t) (ψtilde t) -
          improvedPolicyMean T f g Shat γ vbar t (xtilde t) (ψtilde t)) ^ 2) (Icc s T))
    (hgap : ∃ t₀ ∈ Ioo s T,
      (μ t₀ (xtilde t₀) (ψtilde t₀) -
        improvedPolicyMean T f g Shat γ vbar t₀ (xtilde t₀) (ψtilde t₀)) ^ 2 ≠ 0) :
    artRlObjective T f g Shat γ lam μ x ψ s <
      artRlObjective T f g Shat γ lam (improvedPolicyMean T f g Shat γ vbar) xtilde ψtilde s := by
  obtain ⟨t₀, ht₀, hsq_ne⟩ := hgap
  have hpos_at : 0 < ‖eulerErrorCoeff T f g Shat (xtilde t₀) (ψtilde t₀)‖ *
      (μ t₀ (xtilde t₀) (ψtilde t₀) -
        improvedPolicyMean T f g Shat γ vbar t₀ (xtilde t₀) (ψtilde t₀)) ^ 2 :=
    mul_pos (norm_pos_iff.mpr (hQ_tilde t₀ (Ioo_subset_Icc_self ht₀)))
      (lt_of_le_of_ne (sq_nonneg _) hsq_ne.symm)
  rw [← sub_pos, artRlObjective_improved_sub_eq hv hlam hs htraj htraj_tilde hx0 hψ0 hQ hQ_tilde
    (hcont.intervalIntegrable_of_Icc hs.2)]
  exact intervalIntegral.integral_pos (lt_trans ht₀.1 ht₀.2) hcont
    (fun t _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)) ⟨t₀, Ioo_subset_Icc_self ht₀, hpos_at⟩

end PolicyEvalImprovement

end Papers.arxiv_2607_02137

end
