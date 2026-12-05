/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24485.BarycenterOSL

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Near-Terminal Asymptotic Regime

Formalization of Section 3.1 (`Proposition \ref{terminal_limit}`) and the near-terminal asymptotic
expansions of `Remark \ref{terminal_semiconcavity_rem}` (`\eqref{terminal_hessian_phi}`,
`\eqref{terminal_directional_osl}`, `\eqref{Ceta_terminal_expansion}`, and the componentwise
covariance expansion) from Qin Li, Sixu Li, Eitan Tadmor, and Emmanuel Trélat, *Optimal drift
optimizer for non-convex optimization* (`arXiv:2605.24485`).

## Main declarations

Inside `namespace Papers.arxiv_2605_24485`:

* `contDiff_gibbsDensity`, `integrable_fderiv_gibbsDensity`,
  `integrable_fderiv_fderiv_gibbsDensity`: `C^2` regularity and `L^1` integrability of the
  terminal Gibbs density `π_λ` and its first two Fréchet derivatives.
* `tendsto_hLambda_locally_uniform`, `tendsto_hLambdaClosed_locally_uniform`,
  `tendsto_fderiv_hLambda_locally_uniform`, `tendsto_fderiv_fderiv_hLambda_locally_uniform`:
  locally uniform `C^2` convergence `h_λ(t, ·) = G_{T-t} * π_λ → π_λ` as `t ↑ T`.
* `tendsto_valueFun_locally_uniform`, `tendsto_valueFunClosed_locally_uniform`,
  `tendsto_optimalDrift_locally_uniform`, `tendsto_barycenter_locally_uniform`:
  locally uniform convergence of `V_λ`, `u_λ^*`, and `a_λ` as `t ↑ T`
  (`Prop \ref{terminal_limit}`).
* `tendsto_hessianMatrix_phiLambda_locally_uniform`, `inner_barycenter_sub_near_terminal`,
  `traceCovSegment_near_terminal`, `condTermCov_near_terminal`: near-terminal Hessian,
  directional one-sided Lipschitz, segment trace covariance, and componentwise covariance
  expansions (`Remark \ref{terminal_semiconcavity_rem}`).

## Source correspondence

Read against `LLTT_optimal_optimizer.tex` (`arXiv:2605.24485`):
* Remark `\ref{terminal_semiconcavity_rem}` (`lines 619–655`):
  `tendsto_hessianMatrix_phiLambda_locally_uniform` (`\eqref{terminal_hessian_phi}`),
  `inner_barycenter_sub_near_terminal` (`\eqref{terminal_directional_osl}`),
  `traceCovSegment_near_terminal` (`\eqref{Ceta_terminal_expansion}`),
  `condTermCov_near_terminal` (`line 652`).
* Proposition `\ref{terminal_limit}` (`lines 772–801`):
  `tendsto_valueFun_locally_uniform`, `tendsto_valueFunClosed_locally_uniform`,
  `tendsto_optimalDrift_locally_uniform`, `tendsto_barycenter_locally_uniform`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_24485

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped Convolution ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory
open scoped RealInnerProductSpace

/-! ### 1. Private Approximate Identity, Integration by Parts, and Gradient Moment Helpers -/

section Helpers

variable {d : ℕ}

/-- Reindexing a `TendstoUniformlyOn` along a convergent filter map. -/
theorem tendstoUniformlyOn_comp_filter {ι ι' α F : Type*} [PseudoMetricSpace F]
    {g : ι → α → F} {g₀ : α → F} {l : Filter ι} {l' : Filter ι'} {φ : ι' → ι}
    {K : Set α} (hg : TendstoUniformlyOn g g₀ l K) (hφ : Tendsto φ l' l) :
    TendstoUniformlyOn (fun t x ↦ g (φ t) x) g₀ l' K := by
  rw [Metric.tendstoUniformlyOn_iff] at hg ⊢
  intro ε hε
  exact (hφ.eventually (hg ε hε)).mono fun t ht x hx ↦ ht x hx

/-- For `β > 0`, `t ↦ β * (T - t)` tends to `0` from the right as `t ↑ T`. -/
theorem tendsto_mul_sub_nhdsGT_zero {T β : ℝ} (hβ : 0 < β) :
    Tendsto (fun t : ℝ ↦ β * (T - t)) (𝓝[<] T) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hcont : Continuous fun t : ℝ ↦ β * (T - t) :=
      continuous_const.mul (continuous_const.sub continuous_id)
    simpa using (hcont.tendsto T).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t < T)
    exact mul_pos hβ (sub_pos.2 ht)

/-- Pointwise upper bound on the heat kernel `K_τ(z) ≤ (4πτ)^(-d/2)`. -/
theorem heatKernel_le_const {τ : ℝ} (hτ : 0 < τ) (z : EuclideanSpace ℝ (Fin d)) :
    TauCeti.heatKernel τ z ≤ (4 * π * τ) ^ (-(d : ℝ) / 2) := by
  simpa only [finrank_euclideanSpace_fin] using TauCeti.heatKernel_le hτ z

/-- Uniform operator norm bound on the first Fréchet derivative of the heat kernel `K_τ`. -/
theorem exists_norm_fderiv_heatKernel_le {τ : ℝ} (hτ : 0 < τ) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ z : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (TauCeti.heatKernel τ) z‖ ≤ M₁ := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_heatKernel_le (E := EuclideanSpace ℝ (Fin d)) hτ 1
  refine ⟨C₁ * (4 * π * (2 * τ)) ^ (-(d : ℝ) / 2), by positivity, fun z ↦ ?_⟩
  have h1 := hC₁ z
  rw [norm_iteratedFDeriv_one] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (heatKernel_le_const (by positivity : 0 < 2 * τ) z) hC₁_pos.le)

/-- Operator norm bound `‖D²h(z)‖ ≤ ‖iteratedFDeriv ℝ 2 h z‖` for scalar functions on `ℝ^d`. -/
theorem norm_fderiv_fderiv_le_iteratedFDeriv_two
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (z : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fderiv ℝ h) z‖ ≤ ‖iteratedFDeriv ℝ 2 h z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h2 := iteratedFDeriv_two_apply (𝕜 := ℝ) h z ![u, v]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  rw [← h2]
  refine ((iteratedFDeriv ℝ 2 h z).le_opNorm ![u, v]).trans ?_
  have hprod : ∏ i : Fin 2, ‖![u, v] i‖ = ‖u‖ * ‖v‖ := by simp [Fin.prod_univ_two]
  rw [hprod]
  ring_nf
  rfl

/-- Integration by parts on `ℝ^d`: if `F : ℝ^d → ℝ` is `C^1` and both `F` and `‖DF‖` are Lebesgue
integrable, then `∫ y, fderiv ℝ F y v = 0` for every direction `v`. -/
theorem integral_fderiv_eq_zero {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cd : ContDiff ℝ 1 F) (hF_int : Integrable F)
    (hDF_int : Integrable fun y ↦ ‖fderiv ℝ F y‖) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ y, fderiv ℝ F y v = 0 := by
  have hDF_cont : Continuous (fderiv ℝ F) :=
    (hF_cd.fderiv_right (m := 0) le_rfl).continuous
  have h_ftc : ∀ y : EuclideanSpace ℝ (Fin d),
      ∫ s in (0 : ℝ)..1, fderiv ℝ F (y + s • v) v = F (y + v) - F y := fun y ↦ by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ F (y + r • v)) (fderiv ℝ F (y + s • v) v) s := fun s _ ↦ by
      have hline : HasDerivAt (fun r : ℝ ↦ y + r • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add y
      exact (hF_cd.differentiable one_ne_zero (y + s • v)).hasFDerivAt.comp_hasDerivAt s hline
    have hint : IntervalIntegrable (fun s : ℝ ↦ fderiv ℝ F (y + s • v) v) volume 0 1 :=
      ((hDF_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
        continuous_const).intervalIntegrable 0 1
    simpa [one_smul, zero_smul, add_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have h_prod_int : Integrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ F (p.2 + p.1 • v) v)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
    have hcont : Continuous
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ F (p.2 + p.1 • v) v) :=
      (hDF_cont.comp (continuous_snd.add (continuous_fst.smul continuous_const))).clm_apply
        continuous_const
    rw [integrable_prod_iff hcont.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun s ↦ ?_, ?_⟩
    · refine ((hDF_int.norm.mul_const ‖v‖).comp_add_right (s • v)).mono'
        (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      simp only [Real.norm_eq_abs, abs_norm]
      exact (fderiv ℝ F (y + s • v)).le_opNorm v
    · have hconst : (fun s : ℝ ↦ ∫ y, ‖fderiv ℝ F (y + s • v) v‖) =
          fun _ ↦ ∫ y, ‖fderiv ℝ F y v‖ := funext fun s ↦
        integral_add_right_eq_self (fun y ↦ ‖fderiv ℝ F y v‖) (s • v)
      rw [hconst]
      exact integrableOn_const measure_Ioc_lt_top.ne
  have h_fub : ∫ y, ∫ s in (0 : ℝ)..1, fderiv ℝ F (y + s • v) v =
      ∫ s in (0 : ℝ)..1, ∫ y, fderiv ℝ F (y + s • v) v := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact (integral_integral_swap h_prod_int).symm
  have h_lhs : ∫ y, ∫ s in (0 : ℝ)..1, fderiv ℝ F (y + s • v) v = 0 := by
    simp_rw [h_ftc]
    rw [integral_sub (hF_int.comp_add_right v) hF_int, integral_add_right_eq_self F v, sub_self]
  have h_rhs : ∫ s in (0 : ℝ)..1, ∫ y, fderiv ℝ F (y + s • v) v = ∫ y, fderiv ℝ F y v := by
    have hshift : ∀ s : ℝ, ∫ y, fderiv ℝ F (y + s • v) v = ∫ y, fderiv ℝ F y v := fun s ↦
      integral_add_right_eq_self (fun y ↦ fderiv ℝ F y v) (s • v)
    simp_rw [hshift, intervalIntegral.integral_const, sub_zero, one_smul]
  linarith

/-- Integrability of `z ↦ K_τ(z) • g(x - z)` for continuous integrable `g`. -/
private lemma integrable_heatKernel_smul_sub
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin d) → F} (hg_cont : Continuous g) (hg_int : Integrable g)
    {τ : ℝ} (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable fun z : EuclideanSpace ℝ (Fin d) ↦ TauCeti.heatKernel τ z • g (x - z) := by
  have hcont : Continuous fun z ↦ TauCeti.heatKernel τ z • g (x - z) :=
    (TauCeti.contDiff_heatKernel (k := 0) τ).continuous.smul
      (hg_cont.comp (continuous_const.sub continuous_id))
  refine ((hg_int.norm.comp_sub_left x).const_mul ((4 * π * τ) ^ (-(d : ℝ) / 2))).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hτ z).le]
  exact mul_le_mul_of_nonneg_right (heatKernel_le_const hτ z) (norm_nonneg _)

/-- Locally uniform heat-kernel approximate identity for continuous `L^1` functions taking values
in a complete normed space. -/
theorem tendstoUniformlyOn_heatKernel_convolution_of_integrable
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : EuclideanSpace ℝ (Fin d) → F} (hg_cont : Continuous g) (hg_int : Integrable g)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) :
    TendstoUniformlyOn (fun τ : ℝ ↦ TauCeti.heatKernel τ ⋆ g) g (𝓝[>] 0) K := by
  by_cases hKne : K.Nonempty
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨x_max, _, hx_max⟩ := hK.exists_isMaxOn hKne hg_cont.norm.continuousOn
    set M_K : ℝ := ‖g x_max‖
    have hMK_nonneg : 0 ≤ M_K := norm_nonneg _
    have hMK_bound : ∀ x ∈ K, ‖g x‖ ≤ M_K := fun x hx ↦ hx_max hx
    set K₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (R + 1)
    have hK₁_uc : UniformContinuousOn g K₁ :=
      (isCompact_closedBall 0 (R + 1)).uniformContinuousOn_of_continuous hg_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hK₁_uc
    obtain ⟨δ₀, hδ₀, hδ₀_bound⟩ := hK₁_uc (ε / 3) (by positivity)
    set δ : ℝ := min δ₀ 1
    have hδ : 0 < δ := lt_min hδ₀ zero_lt_one
    have hball_diff : ∀ x ∈ K, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        ‖g (x - z) - g x‖ ≤ ε / 3 := by
      intro x hx z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hx
      have hx_mem : x ∈ K₁ := by rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hxz_mem : x - z ∈ K₁ := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_sub_le x z).trans (by linarith [min_le_right δ₀ (1 : ℝ)])
      have hdist : dist (x - z) x < δ₀ := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact hz.trans_le (min_le_left δ₀ 1)
      rw [← dist_eq_norm]
      exact (hδ₀_bound (x - z) hxz_mem x hx_mem hdist).le
    have htail_mass : Tendsto (fun τ : ℝ ↦
        M_K * ∫ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ,
          TauCeti.heatKernel τ z) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using
        (TauCeti.tendsto_setIntegral_compl_ball_heatKernel (E := EuclideanSpace ℝ (Fin d)) hδ
          ).const_mul M_K
    have htail_kern : Tendsto (fun τ : ℝ ↦
        ((4 * π * τ) ^ (-(d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * τ))) * ∫ y, ‖g y‖)
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦
          ((4 * π) ^ (-(d : ℝ) / 2) * (∫ y, ‖g y‖)) *
            (u ^ ((d : ℝ) / 2) * Real.exp (-(δ ^ 2 / 4) * u)))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d : ℝ) / 2) (δ ^ 2 / 4) (by positivity)
            ).const_mul ((4 * π) ^ (-(d : ℝ) / 2) * ∫ y, ‖g y‖)
      refine (h1.comp tendsto_inv_nhdsGT_zero).congr'
        (eventually_mem_nhdsWithin.mono fun τ (hτ : 0 < τ) ↦ ?_)
      simp only [Function.comp_apply]
      have hpow : (4 * π * τ) ^ (-(d : ℝ) / 2) =
          (4 * π) ^ (-(d : ℝ) / 2) * (τ⁻¹) ^ ((d : ℝ) / 2) := by
        rw [Real.mul_rpow (by positivity) hτ.le, neg_div, Real.rpow_neg hτ.le,
          Real.inv_rpow hτ.le]
      have hexp : -δ ^ 2 / (4 * τ) = -(δ ^ 2 / 4) * τ⁻¹ := by field_simp [hτ.ne']
      rw [hpow, hexp]; ring
    filter_upwards [self_mem_nhdsWithin,
      htail_mass.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3)),
      htail_kern.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with τ hτ htm htk x hx
    have hτ' : 0 < τ := hτ
    have hK_int := TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) hτ'
    have hK_pos : ∀ z : EuclideanSpace ℝ (Fin d), 0 ≤ TauCeti.heatKernel τ z := fun z ↦
      (TauCeti.heatKernel_pos hτ' z).le
    have hint1 := integrable_heatKernel_smul_sub hg_cont hg_int hτ' x
    have hdiff : g x - (TauCeti.heatKernel τ ⋆ g) x =
        -∫ z, TauCeti.heatKernel τ z • (g (x - z) - g x) := by
      simp_rw [smul_sub]
      rw [integral_sub hint1 (hK_int.smul_const (g x)), integral_smul_const,
        TauCeti.integral_heatKernel hτ', one_smul, convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply]
      abel
    set B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 δ
    have hmaj1 : Integrable (B.indicator fun z ↦ (ε / 3) * TauCeti.heatKernel τ z) :=
      Integrable.indicator (hK_int.const_mul (ε / 3)) measurableSet_ball
    have hmaj2 : Integrable (Bᶜ.indicator fun z ↦
        ((4 * π * τ) ^ (-(d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * τ))) * ‖g (x - z)‖ +
          M_K * TauCeti.heatKernel τ z) :=
      Integrable.indicator (((hg_int.norm.comp_sub_left x).const_mul _).add
        (hK_int.const_mul M_K)) measurableSet_ball.compl
    have hnorm_le : ‖∫ z, TauCeti.heatKernel τ z • (g (x - z) - g x)‖ ≤
        ∫ z, (B.indicator (fun z ↦ (ε / 3) * TauCeti.heatKernel τ z) z +
          Bᶜ.indicator (fun z ↦
            ((4 * π * τ) ^ (-(d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * τ))) * ‖g (x - z)‖ +
              M_K * TauCeti.heatKernel τ z) z) := by
      refine norm_integral_le_of_norm_le (hmaj1.add hmaj2) (ae_of_all _ fun z ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (hK_pos z)]
      by_cases hz : z ∈ B
      · rw [indicator_of_mem hz, indicator_of_notMem (notMem_compl_iff.2 hz), add_zero, mul_comm]
        exact mul_le_mul_of_nonneg_right (hball_diff x hx z hz) (hK_pos z)
      · rw [indicator_of_notMem hz, indicator_of_mem (mem_compl hz), zero_add]
        have hz_ge : δ ≤ ‖z‖ := by
          simpa only [B, Metric.mem_ball, dist_zero_right, not_lt] using hz
        have hK_tail_z : TauCeti.heatKernel τ z ≤
            (4 * π * τ) ^ (-(d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * τ)) := by
          rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          exact div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hδ.le hz_ge 2))
            (by positivity)
        have hsub_norm : ‖g (x - z) - g x‖ ≤ ‖g (x - z)‖ + M_K :=
          (norm_sub_le _ _).trans (add_le_add_right (hMK_bound x hx) (‖g (x - z)‖))
        calc TauCeti.heatKernel τ z * ‖g (x - z) - g x‖
            ≤ TauCeti.heatKernel τ z * (‖g (x - z)‖ + M_K) :=
              mul_le_mul_of_nonneg_left hsub_norm (hK_pos z)
          _ = TauCeti.heatKernel τ z * ‖g (x - z)‖ + M_K * TauCeti.heatKernel τ z := by ring
          _ ≤ ((4 * π * τ) ^ (-(d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * τ))) * ‖g (x - z)‖ +
                M_K * TauCeti.heatKernel τ z :=
              add_le_add_left (mul_le_mul_of_nonneg_right hK_tail_z (norm_nonneg _)) _
    have hint_maj : ∫ z, (B.indicator (fun z ↦ (ε / 3) * TauCeti.heatKernel τ z) z +
        Bᶜ.indicator (fun z ↦
          ((4 * π * τ) ^ (-(d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * τ))) * ‖g (x - z)‖ +
            M_K * TauCeti.heatKernel τ z) z) ≤
        ε / 3 + (((4 * π * τ) ^ (-(d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * τ))) * ∫ y, ‖g y‖) +
          (M_K * ∫ z in Bᶜ, TauCeti.heatKernel τ z) := by
      have hBc : ∫ z in Bᶜ,
          (((4 * π * τ) ^ (-(d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * τ))) * ‖g (x - z)‖ +
            M_K * TauCeti.heatKernel τ z) =
          ((4 * π * τ) ^ (-(d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * τ))) *
            (∫ z in Bᶜ, ‖g (x - z)‖) +
            M_K * ∫ z in Bᶜ, TauCeti.heatKernel τ z := by
        rw [integral_add ((hg_int.norm.comp_sub_left x).integrableOn.const_mul _)
          (hK_int.integrableOn.const_mul M_K), integral_const_mul, integral_const_mul]
      rw [integral_add hmaj1 hmaj2, integral_indicator measurableSet_ball,
        integral_indicator measurableSet_ball.compl, integral_const_mul, hBc]
      have hball_le : ∫ z in B, TauCeti.heatKernel τ z ≤ 1 :=
        (setIntegral_le_integral hK_int (ae_of_all _ hK_pos)).trans
          (TauCeti.integral_heatKernel hτ').le
      have hcompl_le : ∫ z in Bᶜ, ‖g (x - z)‖ ≤ ∫ y, ‖g y‖ :=
        (setIntegral_le_integral (hg_int.norm.comp_sub_left x)
          (ae_of_all _ fun _ ↦ norm_nonneg _)).trans
          (integral_sub_left_eq_self (fun y ↦ ‖g y‖) volume x).le
      have h1 : (ε / 3) * ∫ z in B, TauCeti.heatKernel τ z ≤ ε / 3 := by nlinarith
      have h2 : ((4 * π * τ) ^ (-(d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * τ))) *
          ∫ z in Bᶜ, ‖g (x - z)‖ ≤
          ((4 * π * τ) ^ (-(d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * τ))) * ∫ y, ‖g y‖ :=
        mul_le_mul_of_nonneg_left hcompl_le (by positivity)
      linarith
    rw [dist_eq_norm, hdiff, norm_neg]
    exact (hnorm_le.trans hint_maj).trans_lt (by linarith)
  · rw [not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact tendstoUniformlyOn_empty

/-- Integration by parts against the heat kernel:
`∫ y, D K_τ(x - y) u * φ(y) dy = ∫ y, K_τ(x - y) * Dφ(y) u dy` whenever `φ` is `C^1` and both `φ`
and `Dφ` are integrable on `ℝ^d`. -/
private lemma integral_fderiv_heatKernel_mul_eq {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_int : Integrable φ) (hDφ_int : Integrable (fderiv ℝ φ))
    {τ : ℝ} (hτ : 0 < τ) (x u : EuclideanSpace ℝ (Fin d)) :
    ∫ y, fderiv ℝ (TauCeti.heatKernel τ) (x - y) u * φ y =
      ∫ y, TauCeti.heatKernel τ (x - y) * fderiv ℝ φ y u := by
  obtain ⟨M₁, hM₁, hC₁_bound⟩ := exists_norm_fderiv_heatKernel_le (d := d) hτ
  set C₀ : ℝ := (4 * π * τ) ^ (-(d : ℝ) / 2)
  have hK_pos : ∀ z : EuclideanSpace ℝ (Fin d), 0 ≤ TauCeti.heatKernel τ z := fun z ↦
    (TauCeti.heatKernel_pos hτ z).le
  have hDφ_cont : Continuous (fderiv ℝ φ) := (hφ_cd.fderiv_right (m := 0) le_rfl).continuous
  set F : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ TauCeti.heatKernel τ (x - y) * φ y
  have hK_cd : ContDiff ℝ 1 (fun y ↦ TauCeti.heatKernel τ (x - y)) :=
    (TauCeti.contDiff_heatKernel (k := 1) τ).comp (contDiff_const.sub contDiff_id)
  have hF_cd : ContDiff ℝ 1 F := hK_cd.mul hφ_cd
  have hF_int : Integrable F := by
    refine (hφ_int.norm.const_mul C₀).mono' hF_cd.continuous.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hK_pos _)]
    exact mul_le_mul_of_nonneg_right (heatKernel_le_const hτ _) (norm_nonneg _)
  have hK_fd : ∀ y, fderiv ℝ (fun z ↦ TauCeti.heatKernel τ (x - z)) y =
      -(fderiv ℝ (TauCeti.heatKernel τ) (x - y)) := fun y ↦ by
    have hc := ((TauCeti.contDiff_heatKernel (k := 1) τ).differentiable one_ne_zero
      (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
    change fderiv ℝ (TauCeti.heatKernel τ ∘ HSub.hSub x) y = _
    rw [hc.fderiv]; ext w; simp
  have hF_fd : ∀ y, fderiv ℝ F y =
      φ y • fderiv ℝ (fun z ↦ TauCeti.heatKernel τ (x - z)) y +
        TauCeti.heatKernel τ (x - y) • fderiv ℝ φ y := fun y ↦ by
    rw [show F = (fun z ↦ TauCeti.heatKernel τ (x - z)) * φ from rfl,
      ((hK_cd.differentiable one_ne_zero y).hasFDerivAt.mul
        (hφ_cd.differentiable one_ne_zero y).hasFDerivAt).fderiv, add_comm]
  have hDF_int : Integrable fun y ↦ ‖fderiv ℝ F y‖ := by
    refine ((hφ_int.norm.const_mul M₁).add (hDφ_int.norm.const_mul C₀)).mono'
      (hF_cd.fderiv_right (m := 0) le_rfl).continuous.norm.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [norm_norm, hF_fd y]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, hK_fd y, norm_neg, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC₁_bound _) (norm_nonneg _)
    · rw [norm_smul, Real.norm_of_nonneg (hK_pos _)]
      exact mul_le_mul_of_nonneg_right (heatKernel_le_const hτ _) (norm_nonneg _)
  have hibp := integral_fderiv_eq_zero hF_cd hF_int hDF_int u
  have hint1 : Integrable fun y ↦ fderiv ℝ (TauCeti.heatKernel τ) (x - y) u * φ y := by
    have hcont : Continuous fun y ↦ fderiv ℝ (TauCeti.heatKernel τ) (x - y) u * φ y :=
      ((((TauCeti.contDiff_heatKernel (k := 1) τ).fderiv_right (m := 0) le_rfl).continuous.comp
        (continuous_const.sub continuous_id)).clm_apply continuous_const).mul hφ_cd.continuous
    refine (hφ_int.norm.const_mul (M₁ * ‖u‖)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul]
    calc ‖fderiv ℝ (TauCeti.heatKernel τ) (x - y) u‖ * ‖φ y‖
        ≤ (‖fderiv ℝ (TauCeti.heatKernel τ) (x - y)‖ * ‖u‖) * ‖φ y‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ _ (x - y)).le_opNorm u) (norm_nonneg _)
      _ ≤ (M₁ * ‖u‖) * ‖φ y‖ := by gcongr; exact hC₁_bound _
  have hint2 : Integrable fun y ↦ TauCeti.heatKernel τ (x - y) * fderiv ℝ φ y u := by
    have hcont : Continuous fun y ↦ TauCeti.heatKernel τ (x - y) * fderiv ℝ φ y u :=
      ((TauCeti.contDiff_heatKernel (k := 0) τ).continuous.comp
        (continuous_const.sub continuous_id)).mul (hDφ_cont.clm_apply continuous_const)
    refine (hDφ_int.norm.const_mul (C₀ * ‖u‖)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hK_pos _)]
    calc TauCeti.heatKernel τ (x - y) * ‖fderiv ℝ φ y u‖
        ≤ C₀ * (‖fderiv ℝ φ y‖ * ‖u‖) :=
          mul_le_mul (heatKernel_le_const hτ _) ((fderiv ℝ φ y).le_opNorm u) (norm_nonneg _)
            (by positivity)
      _ = (C₀ * ‖u‖) * ‖fderiv ℝ φ y‖ := by ring
  have hsplit : ∫ y, fderiv ℝ F y u =
      -(∫ y, fderiv ℝ (TauCeti.heatKernel τ) (x - y) u * φ y) +
        ∫ y, TauCeti.heatKernel τ (x - y) * fderiv ℝ φ y u := by
    have hpw : ∀ y, fderiv ℝ F y u =
        (-fun y ↦ fderiv ℝ (TauCeti.heatKernel τ) (x - y) u * φ y) y +
          TauCeti.heatKernel τ (x - y) * fderiv ℝ φ y u := fun y ↦ by
      rw [hF_fd y]
      simp only [add_apply, smul_apply, hK_fd y, neg_apply, Pi.neg_apply, smul_eq_mul]
      ring
    simp_rw [hpw]
    rw [integral_add hint1.neg hint2]
    simp_rw [Pi.neg_apply]
    rw [integral_neg]
  linarith

/-- First Fréchet derivative of `TauCeti.heatKernel τ ⋆ g` commutes with convolution when `g` is
`C^1`, globally bounded, and has integrable `fderiv`. -/
theorem fderiv_heatKernel_convolution_eq {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cd : ContDiff ℝ 1 g) {B : ℝ} (hg_le : ∀ y, ‖g y‖ ≤ B)
    (hg_int : Integrable g) (hDg_int : Integrable (fderiv ℝ g)) {τ : ℝ} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (TauCeti.heatKernel τ ⋆ g) x = (TauCeti.heatKernel τ ⋆ fderiv ℝ g) x := by
  have hg_meas : AEStronglyMeasurable g volume := hg_cd.continuous.aestronglyMeasurable
  have hDg_cont : Continuous (fderiv ℝ g) := (hg_cd.fderiv_right (m := 0) le_rfl).continuous
  have h1 := TauCeti.iteratedFDeriv_heatKernel_convolution hτ hg_meas (ae_of_all _ hg_le) 1 x
  have h1_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      (iteratedFDeriv ℝ 1 (TauCeti.heatKernel τ) z).smulRight (g (x - z))) := by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
        (iteratedFDeriv ℝ 1 (TauCeti.heatKernel τ) z).smulRight (g (x - z))) :=
      (ContinuousMultilinearMap.smulRightL ℝ
        (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin d)) ℝ).continuous₂.comp₂
        (((TauCeti.contDiff_heatKernel (E := EuclideanSpace ℝ (Fin d)) (k := 1) τ
          ).iteratedFDeriv_right (m := 0) le_rfl).continuous)
        (hg_cd.continuous.comp (continuous_const.sub continuous_id))
    have hdom : Integrable fun z : EuclideanSpace ℝ (Fin d) ↦
        B * ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel τ : EuclideanSpace ℝ (Fin d) → ℝ) z‖ := by
      have hi : Integrable fun z : EuclideanSpace ℝ (Fin d) ↦
          ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel τ : EuclideanSpace ℝ (Fin d) → ℝ) z‖ := by
        simpa using TauCeti.integrable_norm_iteratedFDeriv_heatKernel_mul_rpow hτ 1 (le_refl 0)
      exact hi.const_mul B
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [ContinuousMultilinearMap.norm_smulRight, mul_comm]
    exact mul_le_mul_of_nonneg_right (hg_le (x - z)) (norm_nonneg _)
  have hint_rhs := integrable_heatKernel_smul_sub hDg_cont hDg_int hτ x
  ext v
  have h1_v : fderiv ℝ (TauCeti.heatKernel τ ⋆ g) x v =
      ∫ y, fderiv ℝ (TauCeti.heatKernel τ) (x - y) v * g y := by
    have h0 : fderiv ℝ (TauCeti.heatKernel τ ⋆ g) x v =
        ∫ z, fderiv ℝ (TauCeti.heatKernel τ) z v * g (x - z) := by
      rw [show fderiv ℝ (TauCeti.heatKernel τ ⋆ g) x v =
        iteratedFDeriv ℝ 1 (TauCeti.heatKernel τ ⋆ g) x ![v] by simp [iteratedFDeriv_one_apply],
        h1, ContinuousMultilinearMap.integral_apply h1_int]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [ContinuousMultilinearMap.smulRight_apply, iteratedFDeriv_one_apply,
        Matrix.cons_val_zero, smul_eq_mul]
    rw [h0, ← integral_sub_left_eq_self
      (fun y ↦ fderiv ℝ (TauCeti.heatKernel τ) y v * g (x - y)) volume x]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [sub_sub_cancel]
  have h2_v : ((TauCeti.heatKernel τ ⋆ fderiv ℝ g) x) v =
      ∫ y, TauCeti.heatKernel τ (x - y) * fderiv ℝ g y v := by
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply]
    rw [ContinuousLinearMap.integral_apply hint_rhs v]
    simp_rw [smul_apply, smul_eq_mul]
    rw [← integral_sub_left_eq_self
      (fun y ↦ TauCeti.heatKernel τ y * fderiv ℝ g (x - y) v) volume x]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [sub_sub_cancel]
  rw [h1_v, h2_v]
  exact integral_fderiv_heatKernel_mul_eq hg_cd hg_int hDg_int hτ x v

/-- Second Fréchet derivative of `TauCeti.heatKernel τ ⋆ g` commutes with convolution when `g` is
`C^2`, globally bounded, and has integrable first and second `fderiv`. -/
theorem fderiv_fderiv_heatKernel_convolution_eq {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cd : ContDiff ℝ 2 g) {B : ℝ} (hB : 0 ≤ B) (hg_le : ∀ y, ‖g y‖ ≤ B)
    (hDg_int : Integrable (fderiv ℝ g)) (hD2g_int : Integrable (fderiv ℝ (fderiv ℝ g)))
    {τ : ℝ} (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (TauCeti.heatKernel τ ⋆ g)) x =
      (TauCeti.heatKernel τ ⋆ fderiv ℝ (fderiv ℝ g)) x := by
  have hg_meas : AEStronglyMeasurable g volume := hg_cd.continuous.aestronglyMeasurable
  have hg_cd1 : ContDiff ℝ 1 g := hg_cd.of_le (by norm_num)
  have hDg_cd1 : ContDiff ℝ 1 (fderiv ℝ g) := hg_cd.fderiv_right (m := 1) le_rfl
  have hDg_cont : Continuous (fderiv ℝ g) := hDg_cd1.continuous
  have hD2g_cont : Continuous (fderiv ℝ (fderiv ℝ g)) :=
    (hDg_cd1.fderiv_right (m := 0) le_rfl).continuous
  have h2 := TauCeti.iteratedFDeriv_heatKernel_convolution hτ hg_meas (ae_of_all _ hg_le) 2 x
  have h2_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      (iteratedFDeriv ℝ 2 (TauCeti.heatKernel τ) z).smulRight (g (x - z))) := by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
        (iteratedFDeriv ℝ 2 (TauCeti.heatKernel τ) z).smulRight (g (x - z))) :=
      (ContinuousMultilinearMap.smulRightL ℝ
        (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d)) ℝ).continuous₂.comp₂
        (((TauCeti.contDiff_heatKernel (E := EuclideanSpace ℝ (Fin d)) (k := 2) τ
          ).iteratedFDeriv_right (m := 0) le_rfl).continuous)
        (hg_cd.continuous.comp (continuous_const.sub continuous_id))
    have hi : Integrable fun z : EuclideanSpace ℝ (Fin d) ↦
        ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel τ : EuclideanSpace ℝ (Fin d) → ℝ) z‖ := by
      simpa using TauCeti.integrable_norm_iteratedFDeriv_heatKernel_mul_rpow hτ 2 (le_refl 0)
    refine (hi.const_mul B).mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [ContinuousMultilinearMap.norm_smulRight, mul_comm]
    exact mul_le_mul_of_nonneg_right (hg_le (x - z)) (norm_nonneg _)
  obtain ⟨M₁, hM₁, hC₁_bound⟩ := exists_norm_fderiv_heatKernel_le (d := d) hτ
  have hint_rhs := integrable_heatKernel_smul_sub hD2g_cont hD2g_int hτ x
  ext u v
  have h_lhs : fderiv ℝ (fderiv ℝ (TauCeti.heatKernel τ ⋆ g)) x u v =
      ∫ y, fderiv ℝ (fderiv ℝ (TauCeti.heatKernel τ)) (x - y) u v * g y := by
    have h2_uv : fderiv ℝ (fderiv ℝ (TauCeti.heatKernel τ ⋆ g)) x u v =
        ∫ z, fderiv ℝ (fderiv ℝ (TauCeti.heatKernel τ)) z u v * g (x - z) := by
      rw [show fderiv ℝ (fderiv ℝ (TauCeti.heatKernel τ ⋆ g)) x u v =
        iteratedFDeriv ℝ 2 (TauCeti.heatKernel τ ⋆ g) x ![u, v] by
          simp [iteratedFDeriv_two_apply],
        h2, ContinuousMultilinearMap.integral_apply h2_int]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [ContinuousMultilinearMap.smulRight_apply, iteratedFDeriv_two_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    rw [h2_uv, ← integral_sub_left_eq_self
      (fun y ↦ fderiv ℝ (fderiv ℝ (TauCeti.heatKernel τ)) y u v * g (x - y)) volume x]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [sub_sub_cancel])
  have h_rhs : ((TauCeti.heatKernel τ ⋆ fderiv ℝ (fderiv ℝ g)) x) u v =
      ∫ y, TauCeti.heatKernel τ (x - y) * fderiv ℝ (fderiv ℝ g) y u v := by
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply]
    have hint_u : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        (TauCeti.heatKernel τ z • fderiv ℝ (fderiv ℝ g) (x - z)) u) :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) u).integrable_comp hint_rhs
    rw [ContinuousLinearMap.integral_apply hint_rhs u,
      ContinuousLinearMap.integral_apply hint_u v]
    simp_rw [smul_apply, smul_eq_mul]
    rw [← integral_sub_left_eq_self
      (fun y ↦ TauCeti.heatKernel τ y * fderiv ℝ (fderiv ℝ g) (x - y) u v) volume x]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [sub_sub_cancel])
  rw [h_lhs, h_rhs]
  have stepA : ∫ y, fderiv ℝ (fderiv ℝ (TauCeti.heatKernel τ)) (x - y) u v * g y =
      ∫ y, fderiv ℝ (TauCeti.heatKernel τ) (x - y) u * fderiv ℝ g y v := by
    set F₁ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ fderiv ℝ (TauCeti.heatKernel τ) (x - y) u * g y
    have h1_cd : ContDiff ℝ 1 (fderiv ℝ (TauCeti.heatKernel τ)) :=
      (TauCeti.contDiff_heatKernel (E := EuclideanSpace ℝ (Fin d)) (k := 2) τ).fderiv_right
        (m := 1) le_rfl
    have hDK_cd : ContDiff ℝ 1 (fun y ↦ fderiv ℝ (TauCeti.heatKernel τ) (x - y) u) :=
      (h1_cd.clm_apply contDiff_const).comp (contDiff_const.sub contDiff_id)
    have hF₁_cd : ContDiff ℝ 1 F₁ := hDK_cd.mul hg_cd1
    have hDK_fd : ∀ y w, fderiv ℝ (fun z ↦ fderiv ℝ (TauCeti.heatKernel τ) (x - z) u) y w =
        -(fderiv ℝ (fderiv ℝ (TauCeti.heatKernel τ)) (x - y) u w) := fun y w ↦ by
      have hc := ((h1_cd.clm_apply (contDiff_const (c := u))).differentiable one_ne_zero
        (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
      have hfd1 : fderiv ℝ (fun z ↦ fderiv ℝ (TauCeti.heatKernel τ) z u) (x - y) w =
          fderiv ℝ (fderiv ℝ (TauCeti.heatKernel τ)) (x - y) w u := by
        rw [fderiv_clm_apply (h1_cd.differentiable one_ne_zero (x - y)) (differentiableAt_const u)]
        simp
      have hsym : fderiv ℝ (fderiv ℝ (TauCeti.heatKernel τ)) (x - y) w u =
          fderiv ℝ (fderiv ℝ (TauCeti.heatKernel τ)) (x - y) u w :=
        ((TauCeti.contDiff_heatKernel (E := EuclideanSpace ℝ (Fin d)) (k := 2) τ
          ).of_le le_rfl).contDiffAt.isSymmSndFDerivAt (by norm_num) w u
      change fderiv ℝ ((fun z ↦ fderiv ℝ (TauCeti.heatKernel τ) z u) ∘ HSub.hSub x) y w = _
      rw [hc.fderiv]
      simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply]
      rw [map_neg, hfd1, hsym]
    have hF₁_int : Integrable F₁ := by
      have h0 : Integrable fun z : EuclideanSpace ℝ (Fin d) ↦
          ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel τ : EuclideanSpace ℝ (Fin d) → ℝ) z‖ := by
        simpa using TauCeti.integrable_norm_iteratedFDeriv_heatKernel_mul_rpow hτ 1 (le_refl 0)
      have hi : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
          (B * ‖u‖) * ‖fderiv ℝ (TauCeti.heatKernel τ) (x - y)‖ := by
        simpa only [norm_iteratedFDeriv_one] using (h0.comp_sub_left x).const_mul (B * ‖u‖)
      refine hi.mono' hF₁_cd.continuous.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [norm_mul]
      calc ‖fderiv ℝ (TauCeti.heatKernel τ) (x - y) u‖ * ‖g y‖
          ≤ (‖fderiv ℝ (TauCeti.heatKernel τ) (x - y)‖ * ‖u‖) * B :=
            mul_le_mul ((fderiv ℝ _ (x - y)).le_opNorm u) (hg_le y) (norm_nonneg _) (by positivity)
        _ = (B * ‖u‖) * ‖fderiv ℝ (TauCeti.heatKernel τ) (x - y)‖ := by ring
    have hF₁_fd : ∀ y, fderiv ℝ F₁ y =
        g y • fderiv ℝ (fun z ↦ fderiv ℝ (TauCeti.heatKernel τ) (x - z) u) y +
          fderiv ℝ (TauCeti.heatKernel τ) (x - y) u • fderiv ℝ g y := fun y ↦ by
      rw [show F₁ = (fun z ↦ fderiv ℝ (TauCeti.heatKernel τ) (x - z) u) * g from rfl,
        ((hDK_cd.differentiable one_ne_zero y).hasFDerivAt.mul
          (hg_cd1.differentiable one_ne_zero y).hasFDerivAt).fderiv, add_comm]
    have h2_norm_int : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
        ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel τ : EuclideanSpace ℝ (Fin d) → ℝ) (x - y)‖ := by
      have h0 : Integrable fun z : EuclideanSpace ℝ (Fin d) ↦
          ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel τ : EuclideanSpace ℝ (Fin d) → ℝ) z‖ := by
        simpa using TauCeti.integrable_norm_iteratedFDeriv_heatKernel_mul_rpow hτ 2 (le_refl 0)
      exact h0.comp_sub_left x
    have hDF₁_int : Integrable fun y ↦ ‖fderiv ℝ F₁ y‖ := by
      refine ((h2_norm_int.const_mul (B * ‖u‖)).add
        (hDg_int.norm.const_mul (M₁ * ‖u‖))).mono'
        (hF₁_cd.fderiv_right (m := 0) le_rfl).continuous.norm.aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [norm_norm, hF₁_fd y]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        have hop : ‖fderiv ℝ (fun z ↦ fderiv ℝ (TauCeti.heatKernel τ) (x - z) u) y‖ ≤
            ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel τ : EuclideanSpace ℝ (Fin d) → ℝ) (x - y)‖ *
              ‖u‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
          rw [hDK_fd y w, norm_neg]
          refine ((fderiv ℝ (fderiv ℝ (TauCeti.heatKernel τ)) (x - y)).le_opNorm₂ u w).trans ?_
          have h2le := norm_fderiv_fderiv_le_iteratedFDeriv_two
            (h := TauCeti.heatKernel τ) (x - y)
          gcongr
        calc ‖g y‖ * ‖fderiv ℝ (fun z ↦ fderiv ℝ (TauCeti.heatKernel τ) (x - z) u) y‖
            ≤ B * (‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel τ :
                EuclideanSpace ℝ (Fin d) → ℝ) (x - y)‖ * ‖u‖) :=
              mul_le_mul (hg_le y) hop (norm_nonneg _) hB
          _ = (B * ‖u‖) * ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel τ :
                EuclideanSpace ℝ (Fin d) → ℝ) (x - y)‖ := by ring
      · rw [norm_smul]
        have hu : ‖fderiv ℝ (TauCeti.heatKernel τ) (x - y) u‖ ≤ M₁ * ‖u‖ :=
          ((fderiv ℝ _ (x - y)).le_opNorm u).trans
            (mul_le_mul_of_nonneg_right (hC₁_bound _) (norm_nonneg u))
        exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    have hibp := integral_fderiv_eq_zero hF₁_cd hF₁_int hDF₁_int v
    have hint1 : Integrable fun y ↦
        fderiv ℝ (fderiv ℝ (TauCeti.heatKernel τ)) (x - y) u v * g y := by
      have hcont : Continuous fun y ↦
          fderiv ℝ (fderiv ℝ (TauCeti.heatKernel τ)) (x - y) u v * g y :=
        (((((h1_cd.fderiv_right (m := 0) le_rfl).continuous.comp
          (continuous_const.sub continuous_id)).clm_apply continuous_const).clm_apply
          continuous_const).mul hg_cd1.continuous)
      refine (h2_norm_int.const_mul (B * ‖u‖ * ‖v‖)).mono' hcont.aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [norm_mul]
      have h2le := norm_fderiv_fderiv_le_iteratedFDeriv_two (h := TauCeti.heatKernel τ) (x - y)
      calc ‖fderiv ℝ (fderiv ℝ (TauCeti.heatKernel τ)) (x - y) u v‖ * ‖g y‖
          ≤ (‖fderiv ℝ (fderiv ℝ (TauCeti.heatKernel τ)) (x - y)‖ * ‖u‖ * ‖v‖) * B :=
            mul_le_mul
              ((fderiv ℝ (fderiv ℝ (TauCeti.heatKernel τ)) (x - y)).le_opNorm₂ u v)
              (hg_le y) (norm_nonneg _) (by positivity)
        _ ≤ (‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel τ :
              EuclideanSpace ℝ (Fin d) → ℝ) (x - y)‖ * ‖u‖ * ‖v‖) * B := by gcongr
        _ = (B * ‖u‖ * ‖v‖) * ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel τ :
              EuclideanSpace ℝ (Fin d) → ℝ) (x - y)‖ := by ring
    have hint2 : Integrable fun y ↦
        fderiv ℝ (TauCeti.heatKernel τ) (x - y) u * fderiv ℝ g y v := by
      have hcont : Continuous fun y ↦
          fderiv ℝ (TauCeti.heatKernel τ) (x - y) u * fderiv ℝ g y v :=
        (((h1_cd.continuous.comp (continuous_const.sub continuous_id)).clm_apply
          continuous_const).mul (hDg_cont.clm_apply continuous_const))
      refine (hDg_int.norm.const_mul (M₁ * ‖u‖ * ‖v‖)).mono' hcont.aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [norm_mul]
      have hu : ‖fderiv ℝ (TauCeti.heatKernel τ) (x - y) u‖ ≤ M₁ * ‖u‖ :=
        ((fderiv ℝ _ (x - y)).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right (hC₁_bound _) (norm_nonneg u))
      calc ‖fderiv ℝ (TauCeti.heatKernel τ) (x - y) u‖ * ‖fderiv ℝ g y v‖
          ≤ (M₁ * ‖u‖) * (‖fderiv ℝ g y‖ * ‖v‖) :=
            mul_le_mul hu ((fderiv ℝ g y).le_opNorm v) (norm_nonneg _) (by positivity)
        _ = (M₁ * ‖u‖ * ‖v‖) * ‖fderiv ℝ g y‖ := by ring
    have hsplit : ∫ y, fderiv ℝ F₁ y v =
        -(∫ y, fderiv ℝ (fderiv ℝ (TauCeti.heatKernel τ)) (x - y) u v * g y) +
          ∫ y, fderiv ℝ (TauCeti.heatKernel τ) (x - y) u * fderiv ℝ g y v := by
      have hpw : ∀ y, fderiv ℝ F₁ y v =
          (-fun y ↦ fderiv ℝ (fderiv ℝ (TauCeti.heatKernel τ)) (x - y) u v * g y) y +
            fderiv ℝ (TauCeti.heatKernel τ) (x - y) u * fderiv ℝ g y v := fun y ↦ by
        rw [hF₁_fd y]
        simp only [add_apply, smul_apply, hDK_fd y v, smul_eq_mul, Pi.neg_apply]
        ring
      simp_rw [hpw]
      rw [integral_add hint1.neg hint2]
      simp_rw [Pi.neg_apply]
      rw [integral_neg]
    linarith
  have stepB : ∫ y, fderiv ℝ (TauCeti.heatKernel τ) (x - y) u * fderiv ℝ g y v =
      ∫ y, TauCeti.heatKernel τ (x - y) * fderiv ℝ (fderiv ℝ g) y u v := by
    have hDgv_cd : ContDiff ℝ 1 (fun y ↦ fderiv ℝ g y v) := hDg_cd1.clm_apply contDiff_const
    have hDgv_fd : ∀ y, fderiv ℝ (fun z ↦ fderiv ℝ g z v) y =
        (ContinuousLinearMap.apply ℝ ℝ v) ∘L fderiv ℝ (fderiv ℝ g) y := fun y ↦ by
      rw [fderiv_clm_apply (hDg_cd1.differentiable one_ne_zero y) (differentiableAt_const v)]
      ext w
      simp
    have hDgv_int : Integrable fun y ↦ fderiv ℝ g y v :=
      (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hDg_int
    have hDDgv_int : Integrable (fderiv ℝ fun y ↦ fderiv ℝ g y v) := by
      have heq : fderiv ℝ (fun y ↦ fderiv ℝ g y v) =
          fun y ↦ (ContinuousLinearMap.apply ℝ ℝ v) ∘L fderiv ℝ (fderiv ℝ g) y :=
        funext hDgv_fd
      rw [heq]
      exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ℝ)
        (ContinuousLinearMap.apply ℝ ℝ v)).integrable_comp hD2g_int
    have hibp := integral_fderiv_heatKernel_mul_eq hDgv_cd hDgv_int hDDgv_int hτ x u
    refine hibp.trans (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
    simp [hDgv_fd y]
  exact stepA.trans stepB

/-- Monotonicity of interval integrals of continuous nonnegative functions over subintervals. -/
private lemma integral_mono_subinterval {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ r, 0 ≤ g r) {a b c d : ℝ} (hac : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    ∫ r in a..b, g r ≤ ∫ r in c..d, g r := by
  rw [intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le (hac.trans (hab.trans hbd))]
  exact setIntegral_mono_set hg_cont.integrableOn_Ioc (ae_of_all _ fun r ↦ hg_nonneg r)
    (Eventually.of_forall (Ioc_subset_Ioc hac hbd))

/-- Product-measure Fubini helper on `(a..b) ×ˢ Metric.closedBall 0 R` for continuous integrands
shifted along a fixed vector `v`. -/
private lemma integrable_prod_Ioc_closedBall_shift {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_cont : Continuous h) (v : EuclideanSpace ℝ (Fin d)) (a b R : ℝ) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ h (p.2 + p.1 • v))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Metric.closedBall 0 R))) := by
  have hint_cc := (hh_cont.comp
    (continuous_snd.add
      (continuous_fst.smul (continuous_const (y := v))))).continuousOn.integrableOn_compact
    (μ := volume) ((isCompact_Icc (a := a) (b := b)).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R))
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_cc
  exact hint_cc.mono_measure
    (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl)

/-- Bound `∫ r in (-2)..2, ∫ y in closedBall 0 R, h (y + r • v) ≤ 4 * ∫ y, h y` for nonneg
continuous integrable `h`. -/
private lemma integral_Ioc_closedBall_shift_le {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_cont : Continuous h) (hh_int : Integrable h) (hh_nonneg : ∀ y, 0 ≤ h y)
    (v : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    ∫ r in (-2 : ℝ)..2, ∫ y in Metric.closedBall 0 R, h (y + r • v) ≤ 4 * ∫ y, h y := by
  have hprod := integrable_prod_Ioc_closedBall_shift hh_cont v (-2) 2 R
  rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
  have hconst : ∫ _ in Ioc (-2 : ℝ) 2, ∫ y, h y = 4 * ∫ y, h y := by
    rw [MeasureTheory.integral_const, Measure.real_def, Measure.restrict_apply_univ,
      Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    norm_num
  rw [← hconst]
  refine setIntegral_mono_on hprod.integral_prod_left (integrableOn_const (by simp))
    measurableSet_Ioc fun r _ ↦ ?_
  exact (setIntegral_le_integral (hh_int.comp_add_right (r • v))
    (ae_of_all _ fun _ ↦ hh_nonneg _)).trans (integral_add_right_eq_self h (r • v)).le

/-- Under `BasicAssumptions f`, `‖Df‖² * exp (-c * f)` is Lebesgue integrable for every `c > 0`. -/
theorem integrable_sq_fderiv_mul_exp {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y ↦ ‖fderiv ℝ f y‖ ^ 2 * Real.exp (-c * f y)) := by
  classical
  have hf_cd1 : ContDiff ℝ 1 f := hf.contDiff.of_le (by norm_num)
  have h1_cd : ContDiff ℝ 1 (fderiv ℝ f) := hf.contDiff.fderiv_right (m := 1) le_rfl
  have hcoord : ∀ i : Fin d,
      Integrable (fun y ↦
        (fderiv ℝ f y (EuclideanSpace.single i 1)) ^ 2 * Real.exp (-c * f y)) := by
    intro i
    set ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    have hei_norm : ‖ei‖ = 1 := by simp [ei]
    set g₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ fderiv ℝ f y ei
    set g₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ fderiv ℝ (fderiv ℝ f) y ei ei
    set φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ g₁ y * Real.exp (-c * f y)
    have hg₁_cd : ContDiff ℝ 1 g₁ := h1_cd.clm_apply contDiff_const
    have hg₂_cont : Continuous g₂ :=
      ((h1_cd.fderiv_right (m := 0) le_rfl).continuous.clm_apply continuous_const).clm_apply
        continuous_const
    have hφ_cd : ContDiff ℝ 1 φ :=
      hg₁_cd.mul ((Real.contDiff_exp.of_le le_top).comp (contDiff_const.mul hf_cd1))
    have hφ_int : Integrable φ := by
      refine (hf.integrable_fderiv_mul_exp hc).mono' hφ_cd.continuous.aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hle : |g₁ y| ≤ ‖fderiv ℝ f y‖ := by
        simpa only [g₁, hei_norm, mul_one, Real.norm_eq_abs] using (fderiv ℝ f y).le_opNorm ei
      exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    have hg₂_int : Integrable fun y ↦ |g₂ y| * Real.exp (-c * f y) := by
      have hcont : Continuous fun y ↦ |g₂ y| * Real.exp (-c * f y) :=
        hg₂_cont.abs.mul (Real.continuous_exp.comp (continuous_const.mul hf.contDiff.continuous))
      refine (hf.integrable_hess_mul_exp c hc).mono' hcont.aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le]
      have hle : |g₂ y| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ := by
        simpa only [g₂, hei_norm, mul_one, Real.norm_eq_abs] using
          (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ ei ei
      exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    have hline_deriv : ∀ (y : EuclideanSpace ℝ (Fin d)) (r : ℝ),
        HasDerivAt (fun s : ℝ ↦ φ (y + s • ei))
          ((g₂ (y + r • ei) - c * g₁ (y + r • ei) ^ 2) * Real.exp (-c * f (y + r • ei))) r := by
      intro y r
      have hline : HasDerivAt (fun s : ℝ ↦ y + s • ei) ei r := by
        simpa using ((hasDerivAt_id r).smul_const ei).const_add y
      have hg₁_d : HasDerivAt (fun s : ℝ ↦ g₁ (y + s • ei)) (g₂ (y + r • ei)) r := by
        have hd := (hg₁_cd.differentiable one_ne_zero (y + r • ei)).hasFDerivAt.comp_hasDerivAt
          r hline
        have hfd : fderiv ℝ g₁ (y + r • ei) ei = g₂ (y + r • ei) := by
          rw [fderiv_clm_apply (h1_cd.differentiable one_ne_zero _) (differentiableAt_const ei)]
          simp [g₂]
        rwa [hfd] at hd
      have hf_d : HasDerivAt (fun s : ℝ ↦ f (y + s • ei)) (g₁ (y + r • ei)) r :=
        (hf.contDiff.differentiable (by norm_num) (y + r • ei)).hasFDerivAt.comp_hasDerivAt r hline
      have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-c * f (y + s • ei)))
          (Real.exp (-c * f (y + r • ei)) * (-c * g₁ (y + r • ei))) r :=
        (Real.hasDerivAt_exp _).comp r (hf_d.const_mul (-c))
      refine (hg₁_d.mul hexp_d).congr_deriv ?_
      ring
    have hline_bound : ∀ y : EuclideanSpace ℝ (Fin d),
        ∫ r in (-1 : ℝ)..1, c * g₁ (y + r • ei) ^ 2 * Real.exp (-c * f (y + r • ei)) ≤
          (∫ r in (-2 : ℝ)..2, |g₂ (y + r • ei)| * Real.exp (-c * f (y + r • ei))) +
            2 * ∫ r in (-2 : ℝ)..2, |φ (y + r • ei)| := by
      intro y
      have hshift_cont : Continuous fun r : ℝ ↦ y + r • ei :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hexp_r_cont : Continuous fun r : ℝ ↦ Real.exp (-c * f (y + r • ei)) :=
        Real.continuous_exp.comp (continuous_const.mul (hf.contDiff.continuous.comp hshift_cont))
      have hcont_g₂_raw : Continuous fun r : ℝ ↦
          g₂ (y + r • ei) * Real.exp (-c * f (y + r • ei)) :=
        (hg₂_cont.comp hshift_cont).mul hexp_r_cont
      have hcont_g₂ : Continuous fun r : ℝ ↦
          |g₂ (y + r • ei)| * Real.exp (-c * f (y + r • ei)) :=
        (hg₂_cont.comp hshift_cont).abs.mul hexp_r_cont
      have hcont_φ : Continuous fun r : ℝ ↦ |φ (y + r • ei)| :=
        (hφ_cd.continuous.comp hshift_cont).abs
      have hcont_lhs : Continuous fun r : ℝ ↦
          c * g₁ (y + r • ei) ^ 2 * Real.exp (-c * f (y + r • ei)) :=
        (continuous_const.mul ((hg₁_cd.continuous.comp hshift_cont).pow 2)).mul hexp_r_cont
      have hcont_diff : Continuous fun r : ℝ ↦
          (g₂ (y + r • ei) - c * g₁ (y + r • ei) ^ 2) * Real.exp (-c * f (y + r • ei)) :=
        ((hg₂_cont.comp hshift_cont).sub
          (continuous_const.mul ((hg₁_cd.continuous.comp hshift_cont).pow 2))).mul hexp_r_cont
      have hR_bound : ∀ R ∈ Icc (1 : ℝ) 2,
          ∫ r in (-1 : ℝ)..1, c * g₁ (y + r • ei) ^ 2 * Real.exp (-c * f (y + r • ei)) ≤
            (∫ r in (-2 : ℝ)..2, |g₂ (y + r • ei)| * Real.exp (-c * f (y + r • ei))) +
              |φ (y + R • ei)| + |φ (y + (-R) • ei)| := by
        intro R hR
        have hR1 : 1 ≤ R := hR.1
        have hR2 : R ≤ 2 := hR.2
        have h1 : ∫ r in (-1 : ℝ)..1,
            c * g₁ (y + r • ei) ^ 2 * Real.exp (-c * f (y + r • ei)) ≤
            ∫ r in (-R : ℝ)..R,
              c * g₁ (y + r • ei) ^ 2 * Real.exp (-c * f (y + r • ei)) :=
          integral_mono_subinterval hcont_lhs (fun _ ↦ by positivity)
            (by linarith) (by norm_num) hR1
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r _ ↦ hline_deriv y r) (hcont_diff.intervalIntegrable (-R) R)
        have hrew : (fun r : ℝ ↦
            (g₂ (y + r • ei) - c * g₁ (y + r • ei) ^ 2) * Real.exp (-c * f (y + r • ei))) =
            fun r : ℝ ↦ g₂ (y + r • ei) * Real.exp (-c * f (y + r • ei)) -
              c * g₁ (y + r • ei) ^ 2 * Real.exp (-c * f (y + r • ei)) := funext fun r ↦ by ring
        rw [hrew, intervalIntegral.integral_sub (hcont_g₂_raw.intervalIntegrable (-R) R)
          (hcont_lhs.intervalIntegrable (-R) R)] at hftc
        have hg2_le : ∫ r in (-R : ℝ)..R,
            g₂ (y + r • ei) * Real.exp (-c * f (y + r • ei)) ≤
            ∫ r in (-2 : ℝ)..2, |g₂ (y + r • ei)| * Real.exp (-c * f (y + r • ei)) :=
          (intervalIntegral.integral_mono_on (by linarith)
            (hcont_g₂_raw.intervalIntegrable (-R) R) (hcont_g₂.intervalIntegrable (-R) R)
            fun r _ ↦ mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
            (integral_mono_subinterval hcont_g₂ (fun _ ↦ by positivity)
              (by linarith) (by linarith) hR2)
        have hbd1 : -(φ (y + R • ei) - φ (y + (-R) • ei)) ≤
            |φ (y + R • ei)| + |φ (y + (-R) • ei)| := by
          linarith [neg_le_abs (φ (y + R • ei)), le_abs_self (φ (y + (-R) • ei))]
        linarith
      have h_avg := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2)
        (intervalIntegrable_const (μ := volume))
        (((intervalIntegrable_const (μ := volume)).add (hcont_φ.intervalIntegrable 1 2)).add
          ((hcont_φ.comp continuous_neg).intervalIntegrable 1 2))
        hR_bound
      rw [intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_add
          ((intervalIntegrable_const (μ := volume)).add (hcont_φ.intervalIntegrable 1 2))
          ((hcont_φ.comp continuous_neg).intervalIntegrable 1 2),
        intervalIntegral.integral_add
          (intervalIntegrable_const (μ := volume)) (hcont_φ.intervalIntegrable 1 2),
        intervalIntegral.integral_const, smul_eq_mul] at h_avg
      have h_pos : ∫ R in (1 : ℝ)..2, |φ (y + R • ei)| ≤ ∫ r in (-2 : ℝ)..2, |φ (y + r • ei)| :=
        integral_mono_subinterval hcont_φ (fun _ ↦ abs_nonneg _)
          (by norm_num) (by norm_num) le_rfl
      have h_neg : ∫ R in (1 : ℝ)..2, |φ (y + (-R) • ei)| ≤
          ∫ r in (-2 : ℝ)..2, |φ (y + r • ei)| := by
        have heq : ∫ R in (1 : ℝ)..2, |φ (y + (-R) • ei)| =
            ∫ r in (-2 : ℝ)..(-1), |φ (y + r • ei)| := by
          simpa using intervalIntegral.integral_comp_neg
            (fun r ↦ |φ (y + r • ei)|) (a := 1) (b := 2)
        rw [heq]
        exact integral_mono_subinterval hcont_φ (fun _ ↦ abs_nonneg _)
          le_rfl (by norm_num) (by norm_num)
      norm_num at h_avg
      simp only [← neg_mul, ← neg_smul] at h_avg
      linarith
    set M_ub : ℝ := 4 * (∫ y, |g₂ y| * Real.exp (-c * f y)) + 8 * (∫ y, |φ y|)
    have hpsi_cont : Continuous fun y ↦ c * g₁ y ^ 2 * Real.exp (-c * f y) :=
      (continuous_const.mul (hg₁_cd.continuous.pow 2)).mul
        (Real.continuous_exp.comp (continuous_const.mul hf.contDiff.continuous))
    have hpsi_nonneg : ∀ y, 0 ≤ c * g₁ y ^ 2 * Real.exp (-c * f y) := fun y ↦ by positivity
    have hball_bound : ∀ K : ℕ,
        2 * ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K,
          c * g₁ x ^ 2 * Real.exp (-c * f x) ≤ M_ub := by
      intro K
      set B_K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 K
      set B_K1 : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 ((K : ℝ) + 1)
      have hshift_ball : ∀ r ∈ Ioc (-1 : ℝ) 1,
          ∫ x in B_K, c * g₁ x ^ 2 * Real.exp (-c * f x) ≤
            ∫ y in B_K1, c * g₁ (y + r • ei) ^ 2 * Real.exp (-c * f (y + r • ei)) := by
        intro r hr
        have hr_abs : |r| ≤ 1 := abs_le.2 ⟨hr.1.le, hr.2⟩
        have hsub : (fun y ↦ y + r • ei) ⁻¹' B_K ⊆ B_K1 := by
          intro y hy
          rw [mem_preimage, Metric.mem_closedBall, dist_zero_right] at hy
          rw [Metric.mem_closedBall, dist_zero_right]
          have h1 : ‖y‖ ≤ ‖y + r • ei‖ + ‖r • ei‖ := by
            simpa [add_sub_cancel_right] using norm_sub_le (y + r • ei) (r • ei)
          rw [norm_smul, Real.norm_eq_abs, hei_norm, mul_one] at h1
          linarith
        have hmp := measurePreserving_add_right volume (r • ei)
        rw [← hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight (r • ei)).measurableEmbedding
          (fun x ↦ c * g₁ x ^ 2 * Real.exp (-c * f x)) B_K]
        exact setIntegral_mono_set
          ((hpsi_cont.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact
            (isCompact_closedBall 0 ((K : ℝ) + 1)))
          (ae_of_all _ fun y ↦ hpsi_nonneg _) (Eventually.of_forall hsub)
      have hprod1 := integrable_prod_Ioc_closedBall_shift hpsi_cont ei (-1) 1 ((K : ℝ) + 1)
      have hprod2_g₂ := integrable_prod_Ioc_closedBall_shift
        (h := fun y ↦ |g₂ y| * Real.exp (-c * f y))
        (hg₂_cont.abs.mul
          (Real.continuous_exp.comp ((continuous_const (y := -c)).mul hf.contDiff.continuous)))
        ei (-2) 2 ((K : ℝ) + 1)
      have hprod2_φ := integrable_prod_Ioc_closedBall_shift hφ_cd.continuous.abs ei (-2) 2
        ((K : ℝ) + 1)
      have h_int_r : 2 * ∫ x in B_K, c * g₁ x ^ 2 * Real.exp (-c * f x) ≤
          ∫ r in (-1 : ℝ)..1,
            ∫ y in B_K1, c * g₁ (y + r • ei) ^ 2 * Real.exp (-c * f (y + r • ei)) := by
        rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        have hconst : ∫ _ in Ioc (-1 : ℝ) 1,
            ∫ x in B_K, c * g₁ x ^ 2 * Real.exp (-c * f x) =
            2 * ∫ x in B_K, c * g₁ x ^ 2 * Real.exp (-c * f x) := by
          rw [MeasureTheory.integral_const, Measure.real_def, Measure.restrict_apply_univ,
            Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
          norm_num
        rw [← hconst]
        exact setIntegral_mono_on (integrableOn_const (by simp)) hprod1.integral_prod_left
          measurableSet_Ioc hshift_ball
      have hswap1 : ∫ r in (-1 : ℝ)..1,
          ∫ y in B_K1, c * g₁ (y + r • ei) ^ 2 * Real.exp (-c * f (y + r • ei)) =
          ∫ y in B_K1, ∫ r in (-1 : ℝ)..1,
            c * g₁ (y + r • ei) ^ 2 * Real.exp (-c * f (y + r • ei)) := by
        simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact integral_integral_swap hprod1
      have hstep3 : ∫ y in B_K1, ∫ r in (-1 : ℝ)..1,
          c * g₁ (y + r • ei) ^ 2 * Real.exp (-c * f (y + r • ei)) ≤
          (∫ r in (-2 : ℝ)..2,
            ∫ y in B_K1, |g₂ (y + r • ei)| * Real.exp (-c * f (y + r • ei))) +
            2 * ∫ r in (-2 : ℝ)..2, ∫ y in B_K1, |φ (y + r • ei)| := by
        simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
        have hswap2_g₂ : ∫ r in Ioc (-2 : ℝ) 2, ∫ y in B_K1,
            |g₂ (y + r • ei)| * Real.exp (-c * f (y + r • ei)) =
            ∫ y in B_K1, ∫ r in Ioc (-2 : ℝ) 2,
              |g₂ (y + r • ei)| * Real.exp (-c * f (y + r • ei)) :=
          integral_integral_swap hprod2_g₂
        have hswap2_φ : ∫ r in Ioc (-2 : ℝ) 2, ∫ y in B_K1, |φ (y + r • ei)| =
            ∫ y in B_K1, ∫ r in Ioc (-2 : ℝ) 2, |φ (y + r • ei)| :=
          integral_integral_swap hprod2_φ
        rw [hswap2_g₂, hswap2_φ,
          ← integral_const_mul,
          ← integral_add hprod2_g₂.integral_prod_right (hprod2_φ.integral_prod_right.const_mul 2)]
        refine integral_mono_ae hprod1.integral_prod_right
          (hprod2_g₂.integral_prod_right.add (hprod2_φ.integral_prod_right.const_mul 2))
          (ae_of_all _ fun y ↦ ?_)
        have hb := hline_bound y
        simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hb
        exact hb
      have hglob_g₂ := integral_Ioc_closedBall_shift_le
        (hg₂_cont.abs.mul
          (Real.continuous_exp.comp ((continuous_const (y := -c)).mul hf.contDiff.continuous)))
        hg₂_int (fun _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) ei ((K : ℝ) + 1)
      have hglob_φ := integral_Ioc_closedBall_shift_le
        hφ_cd.continuous.abs hφ_int.norm (fun _ ↦ abs_nonneg _) ei ((K : ℝ) + 1)
      change (∫ r in (-2 : ℝ)..2, ∫ y in B_K1, |g₂ (y + r • ei)| * Real.exp (-c * f (y + r • ei))) ≤
        4 * ∫ y, |g₂ y| * Real.exp (-c * f y) at hglob_g₂
      change (∫ r in (-2 : ℝ)..2, ∫ y in B_K1, |φ (y + r • ei)|) ≤ 4 * ∫ y, |φ y| at hglob_φ
      linarith [h_int_r, hswap1]
    have hpsi_int : Integrable fun y ↦ c * g₁ y ^ 2 * Real.exp (-c * f y) := by
      refine ⟨hpsi_cont.aestronglyMeasurable, ?_⟩
      set s : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun K ↦ Metric.closedBall 0 K
      set φ_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
        fun K y ↦ (s K).indicator (fun z ↦ ENNReal.ofReal (c * g₁ z ^ 2 * Real.exp (-c * f z))) y
      have hmono : Monotone φ_seq := fun m n hmn y ↦
        Set.indicator_le_indicator_of_subset
          (Metric.closedBall_subset_closedBall (Nat.cast_le.2 hmn)) (fun _ ↦ zero_le) y
      have hsup : (⨆ K : ℕ, φ_seq K) =
          fun y ↦ ENNReal.ofReal (c * g₁ y ^ 2 * Real.exp (-c * f y)) := by
        ext y
        rw [iSup_apply]
        have hmem : y ∈ s (Nat.ceil ‖y‖) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact Nat.le_ceil ‖y‖
        refine le_antisymm
          (iSup_le fun K ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le)) ?_
        calc ENNReal.ofReal (c * g₁ y ^ 2 * Real.exp (-c * f y))
            = φ_seq (Nat.ceil ‖y‖) y := by simp [φ_seq, Set.indicator_of_mem hmem]
          _ ≤ ⨆ K : ℕ, φ_seq K y := le_iSup (fun K ↦ φ_seq K y) _
      have hlint : ∫⁻ y, ENNReal.ofReal (c * g₁ y ^ 2 * Real.exp (-c * f y)) =
          ⨆ K : ℕ, ∫⁻ y, φ_seq K y := by
        have hsup_pt : ∀ y, ENNReal.ofReal (c * g₁ y ^ 2 * Real.exp (-c * f y)) =
            ⨆ K : ℕ, φ_seq K y := fun y ↦ by
          have h := congr_fun hsup.symm y
          rwa [iSup_apply] at h
        simp_rw [hsup_pt]
        dsimp only [φ_seq, s]
        exact lintegral_iSup (fun K ↦ (hpsi_cont.measurable.ennreal_ofReal).indicator
          measurableSet_closedBall) hmono
      have hbound_sup : (⨆ K : ℕ, ∫⁻ y, φ_seq K y) ≤ ENNReal.ofReal (M_ub / 2) := by
        refine iSup_le fun K ↦ ?_
        dsimp only [φ_seq]
        rw [lintegral_indicator measurableSet_closedBall,
          ← ofReal_integral_eq_lintegral_ofReal
            (hpsi_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 K))
            (ae_of_all _ fun y ↦ hpsi_nonneg y)]
        exact ENNReal.ofReal_le_ofReal (by linarith [hball_bound K])
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hpsi_nonneg), hlint]
      exact hbound_sup.trans_lt ENNReal.ofReal_lt_top
    refine (hpsi_int.div_const c).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [g₁, ei]
    field_simp [hc.ne']
  have hsum : Integrable fun y ↦
      ∑ i : Fin d, (fderiv ℝ f y (EuclideanSpace.single i 1)) ^ 2 * Real.exp (-c * f y) := by
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hcoord a).add ih
  refine hsum.congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [← Finset.sum_mul]
  congr 1
  rw [← TauCeti.norm_gradient_eq_norm_fderiv, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  have hgi : (gradient f y).ofLp i = fderiv ℝ f y (EuclideanSpace.single i 1) := by
    rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
    simp
  rw [hgi]

/-- Helper for uniform convergence of products of bounded uniformly convergent families on a
compact set. -/
theorem tendstoUniformlyOn_mul_of_bdd {ι : Type*} {l : Filter ι}
    {K : Set (EuclideanSpace ℝ (Fin d))} {u v : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : TendstoUniformlyOn u u₀ l K) (hv : TendstoUniformlyOn v v₀ l K)
    {Mu Mv : ℝ} (hMu : 0 ≤ Mu) (hMv : 0 ≤ Mv)
    (hu₀_bdd : ∀ x ∈ K, |u₀ x| ≤ Mu) (hv₀_bdd : ∀ x ∈ K, |v₀ x| ≤ Mv) :
    TendstoUniformlyOn (fun t x ↦ u t x * v t x) (fun x ↦ u₀ x * v₀ x) l K := by
  rw [Metric.tendstoUniformlyOn_iff] at hu hv ⊢
  intro ε hε
  set δ : ℝ := min 1 (ε / (2 * (Mu + Mv + 2)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  filter_upwards [hu δ hδ, hv δ hδ] with t htu htv x hx
  simp only [Real.dist_eq] at htu htv ⊢
  have h1 : |u t x - u₀ x| < δ := by rw [abs_sub_comm]; exact htu x hx
  have h2 : |v t x - v₀ x| < δ := by rw [abs_sub_comm]; exact htv x hx
  have hv_bdd : |v t x| ≤ Mv + 1 := by
    have htri : |v t x| ≤ |v t x - v₀ x| + |v₀ x| := by
      simpa [sub_add_cancel] using abs_add_le (v t x - v₀ x) (v₀ x)
    linarith [h2.le.trans (min_le_left 1 _), hv₀_bdd x hx]
  have hsplit : u₀ x * v₀ x - u t x * v t x =
      (u₀ x - u t x) * v t x + u₀ x * (v₀ x - v t x) := by ring
  rw [hsplit]
  have hterm1 : |(u₀ x - u t x) * v t x| < ε / 2 := by
    rw [abs_mul]
    have hδ_le : δ ≤ ε / (2 * (Mu + Mv + 2)) := min_le_right 1 _
    calc |u₀ x - u t x| * |v t x|
        ≤ δ * (Mv + 1) := mul_le_mul (htu x hx).le hv_bdd (abs_nonneg _) hδ.le
      _ ≤ (ε / (2 * (Mu + Mv + 2))) * (Mv + 1) :=
          mul_le_mul_of_nonneg_right hδ_le (by positivity)
      _ < ε / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          nlinarith [mul_pos hε zero_lt_one]
  have hterm2 : |u₀ x * (v₀ x - v t x)| < ε / 2 := by
    rw [abs_mul]
    have hδ_le : δ ≤ ε / (2 * (Mu + Mv + 2)) := min_le_right 1 _
    calc |u₀ x| * |v₀ x - v t x|
        ≤ Mu * δ := mul_le_mul (hu₀_bdd x hx) (htv x hx).le (abs_nonneg _) hMu
      _ ≤ Mu * (ε / (2 * (Mu + Mv + 2))) := mul_le_mul_of_nonneg_left hδ_le hMu
      _ < ε / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          nlinarith [mul_pos hε zero_lt_one]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Extracting entrywise uniform convergence on `Fin d × Fin d` from matrix-valued
`TendstoUniformlyOn` (which uses the `Pi` uniform space on `Matrix (Fin d) (Fin d) ℝ`). -/
theorem tendstoUniformlyOn_matrix_entry {ι α : Type*} {l : Filter ι}
    {A : ι → α → Matrix (Fin d) (Fin d) ℝ} {A₀ : α → Matrix (Fin d) (Fin d) ℝ}
    {K : Set α} (hA : TendstoUniformlyOn A A₀ l K) (i j : Fin d) :
    TendstoUniformlyOn (fun t x ↦ A t x i j) (fun x ↦ A₀ x i j) l K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hu : {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
      dist (p.1 i j) (p.2 i j) < ε} ∈ uniformity (Matrix (Fin d) (Fin d) ℝ) := by
    change _ ∈ uniformity (Fin d → Fin d → ℝ)
    rw [Pi.uniformity]
    refine Filter.mem_iInf_of_mem i (Filter.mem_comap.2 ⟨{q : (Fin d → ℝ) × (Fin d → ℝ) |
      dist (q.1 j) (q.2 j) < ε}, ?_, fun p hp ↦ hp⟩)
    rw [Pi.uniformity]
    exact Filter.mem_iInf_of_mem j
      (Filter.mem_comap.2 ⟨{r : ℝ × ℝ | dist r.1 r.2 < ε}, Metric.dist_mem_uniformity hε,
        fun q hq ↦ hq⟩)
  exact hA _ hu

/-- Assembling matrix-valued `TendstoUniformlyOn` from entrywise uniform convergence. -/
theorem tendstoUniformlyOn_of_matrix_entry {ι α : Type*} {l : Filter ι}
    {A : ι → α → Matrix (Fin d) (Fin d) ℝ} {A₀ : α → Matrix (Fin d) (Fin d) ℝ}
    {K : Set α}
    (hA : ∀ i j : Fin d, TendstoUniformlyOn (fun t x ↦ A t x i j) (fun x ↦ A₀ x i j) l K) :
    TendstoUniformlyOn A A₀ l K := by
  intro u hu
  let u' : Set ((Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)) := u
  have hu' : u' ∈ uniformity (Fin d → Fin d → ℝ) := hu
  rw [Pi.uniformity, Filter.mem_iInf_of_finite] at hu'
  choose V hV hV_sub using hu'
  have hV' : ∀ i : Fin d, ∃ W : Fin d → Set (ℝ × ℝ),
      (∀ j : Fin d, W j ∈ uniformity ℝ) ∧
        (⋂ j : Fin d, (fun q : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) ↦
          (q.1 i j, q.2 i j)) ⁻¹' W j) ⊆ V i := by
    intro i
    rcases Filter.mem_comap.1 (hV i) with ⟨U, hU, hU_sub⟩
    rw [Pi.uniformity (fun _ : Fin d ↦ ℝ), Filter.mem_iInf_of_finite] at hU
    choose W₀ hW₀ hW₀_sub using hU
    have hW₁ : ∀ j : Fin d, ∃ Wj ∈ uniformity ℝ,
        (fun b : (Fin d → ℝ) × (Fin d → ℝ) ↦ (b.1 j, b.2 j)) ⁻¹' Wj ⊆ W₀ j :=
      fun j ↦ Filter.mem_comap.1 (hW₀ j)
    choose W hW hW_sub using hW₁
    refine ⟨W, hW, fun q hq ↦ hU_sub ?_⟩
    rw [hW₀_sub]
    exact Set.mem_iInter.2 fun j ↦ hW_sub j (Set.mem_iInter.1 hq j)
  choose W hW hW_sub using hV'
  have hall : ∀ p : Fin d × Fin d, ∀ᶠ t in l, ∀ x ∈ K, (A₀ x p.1 p.2, A t x p.1 p.2) ∈ W p.1 p.2 :=
    fun p ↦ hA p.1 p.2 (W p.1 p.2) (hW p.1 p.2)
  filter_upwards [eventually_all.2 hall] with t ht x hx
  change (A₀ x, A t x) ∈ u'
  rw [hV_sub]
  exact Set.mem_iInter.2 fun i ↦ hW_sub i (Set.mem_iInter.2 fun j ↦ ht (i, j) x hx)

end Helpers


end Papers.arxiv_2605_24485

end
