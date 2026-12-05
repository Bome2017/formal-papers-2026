module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Pierre-Cyril
   Aubin-Frankowski, Youssef Mroueh, "Difference of Convex Programming in the Wasserstein Space
   with Applications to MMD Optimization", arXiv:2606.27767 (v1),
   https://arxiv.org/abs/2606.27767. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27767.RadialKernelExamples
public import Papers.arxiv_2606_27767.WCCCP

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness

/-!
# Lipschitz Continuity of $\nabla_{W_2}\mathcal{F}^+$, Stationarity, and Compact Local Convergence

This module formalizes Section 5.4 and Appendices C.4–C.5 (through Proposition 11) of Clément
Bonet, Pierre-Cyril Aubin-Frankowski, and Youssef Mroueh, *Difference of Convex Programming in the
Wasserstein Space with Applications to MMD Optimization* (`arXiv:2606.27767v1`).

## Main declarations

- **Integral variance identity** (Lemma 8 `\label{lem:interlem}`, `appendix.tex` line 1179):
  `lem_interlem` proving
  $\iint \|H(x) - H(y)\|_2^2\,d\mu(x)\,d\mu(y) = 2\int \|H(x)\|_2^2\,d\mu(x) -
  2\|\int H(x)\,d\mu(x)\|_2^2$.
- **Lipschitz continuity of $\nabla_{W_2}\mathcal{F}^+$** (Proposition 9
  `\label{pro:LipschitzProjection}`, `appendix.tex` line 344 & Proof C.4, lines 1135–1228):
  `pro_LipschitzProjection` with constant $L = \sqrt{2}\Lambda_+ + \Lambda_-$.
- **Stationarity of WCCCP for MMD** (Theorem 1 `\label{th:cv_stationary}`, `appendix.tex`
  line 359 & Proof C.5, line 1230; Proposition 10 `\label{prop:cv_mmd_radial_kernels}`,
  `neurips_2026.tex` line 475): `th_cv_stationary`, `prop_cv_mmd_radial_kernels`.
- **Square-summability, compactness of $\mathcal{P}_2(\Omega)$, and compact local convergence**
  (Assumption 1 `\label{Assump:localIninit}`, Proposition 11 `\label{prop:convcompact}`,
  `appendix.tex` lines 380–404): `wcccp_summable_step_and_grad_on`, `isCompact_P2Supported`,
  `LocalInitAssumption`, `prop_convcompact`, `IsWDifferentiableAt.continuousAt`,
  `IsWDifferentiable.continuous`.
-/

public section

open MeasureTheory Filter Function
open scoped BigOperators ENNReal NNReal Pointwise Topology Gradient BoundedContinuousFunction
  InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2606_27767

section VarianceAndProjection

private lemma norm_gradient_le_of_lip {d : ℕ} {V : Euc d → ℝ} {L : ℝ}
    (hV_lip : ∀ x y : Euc d, ‖∇ V x - ∇ V y‖ ≤ L * ‖x - y‖) (x : Euc d) :
    ‖∇ V x‖ ≤ ‖∇ V 0‖ + L * ‖x‖ := by
  have h := hV_lip x 0
  rw [sub_zero] at h
  linarith [norm_sub_norm_le (∇ V x) (∇ V 0)]

private lemma sq_integral_le_integral_sq_prob {d : ℕ} (μ : P2 d) {f : Euc d → ℝ}
    (hf : MemLp f 2 (μ : Measure (Euc d))) :
    (∫ y, f y ∂(μ : Measure (Euc d))) ^ 2 ≤ ∫ y, f y ^ 2 ∂(μ : Measure (Euc d)) := by
  let oneLp : Lp ℝ 2 (μ : Measure (Euc d)) :=
    (memLp_const (1 : ℝ)).toLp (fun _ : Euc d ↦ (1 : ℝ))
  let fLp : Lp ℝ 2 (μ : Measure (Euc d)) := hf.toLp f
  have h1_ae : (oneLp : Euc d → ℝ) =ᵐ[(μ : Measure (Euc d))] fun _ ↦ (1 : ℝ) :=
    (memLp_const (1 : ℝ)).coeFn_toLp
  have hf_ae : (fLp : Euc d → ℝ) =ᵐ[(μ : Measure (Euc d))] f := hf.coeFn_toLp
  have hinner : inner ℝ oneLp fLp = ∫ y, f y ∂(μ : Measure (Euc d)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1_ae, hf_ae] with y h1 hy
    simp [h1, hy]
  have hnorm1 : ‖oneLp‖ = 1 := by
    have hsq : ‖oneLp‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have h1 : (fun y : Euc d ↦ ⟪(oneLp : Euc d → ℝ) y, (oneLp : Euc d → ℝ) y⟫) =ᵐ[
          (μ : Measure (Euc d))] fun _ ↦ (1 : ℝ) := by
        filter_upwards [h1_ae] with y hy
        simp [hy]
      rw [integral_congr_ae h1, MeasureTheory.integral_const, probReal_univ]
      norm_num
    nlinarith [norm_nonneg oneLp]
  have hnormf_sq : ‖fLp‖ ^ 2 = ∫ y, f y ^ 2 ∂(μ : Measure (Euc d)) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf_ae] with y hy
    simp [hy]
  have hcs : |inner ℝ oneLp fLp| ≤ ‖oneLp‖ * ‖fLp‖ := abs_real_inner_le_norm oneLp fLp
  rw [hinner, hnorm1, one_mul] at hcs
  calc (∫ y, f y ∂(μ : Measure (Euc d))) ^ 2
      = |∫ y, f y ∂(μ : Measure (Euc d))| ^ 2 := (sq_abs _).symm
    _ ≤ ‖fLp‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ = ∫ y, f y ^ 2 ∂(μ : Measure (Euc d)) := hnormf_sq

/-- **Lemma 8 (`\label{lem:interlem}` — Integral Variance Identity)**: for any
$\mu \in \mathcal{P}_2(\mathbb{R}^d)$ and $H \in L^2(\mu; \mathbb{R}^d)$,
$$\iint \|H(x) - H(y)\|_2^2\,d\mu(x)\,d\mu(y) =
  2\int \|H(x)\|_2^2\,d\mu(x) - 2\left\|\int H(x)\,d\mu(x)\right\|_2^2$$
(`appendix.tex`, line 1179). -/
theorem lem_interlem {d : ℕ} (μ : P2 d) {H : Euc d → Euc d}
    (hH : MemLp H 2 (μ : Measure (Euc d))) :
    (∫ x, ∫ y, ‖H x - H y‖ ^ 2 ∂(μ : Measure (Euc d)) ∂(μ : Measure (Euc d))) =
      2 * (∫ x, ‖H x‖ ^ 2 ∂(μ : Measure (Euc d))) -
        2 * ‖∫ x, H x ∂(μ : Measure (Euc d))‖ ^ 2 := by
  have hH_int : Integrable H (μ : Measure (Euc d)) := hH.integrable one_le_two
  have hH_sq : Integrable (fun x : Euc d ↦ ‖H x‖ ^ 2) (μ : Measure (Euc d)) :=
    (memLp_two_iff_integrable_sq_norm hH.aestronglyMeasurable).mp hH
  have hinner_y : ∀ x : Euc d,
      Integrable (fun y : Euc d ↦ 2 * ⟪H x, H y⟫) (μ : Measure (Euc d)) := fun x ↦ by
    have h1 : Integrable (fun y : Euc d ↦ (innerSL ℝ (H x)) (H y)) (μ : Measure (Euc d)) :=
      (innerSL ℝ (H x)).integrable_comp hH_int
    simpa [innerSL_apply_apply] using h1.const_mul 2
  have hinner_eval : ∀ x : Euc d,
      (∫ y, ‖H x - H y‖ ^ 2 ∂(μ : Measure (Euc d))) =
        ‖H x‖ ^ 2 + (∫ y, ‖H y‖ ^ 2 ∂(μ : Measure (Euc d))) -
          2 * ⟪H x, ∫ y, H y ∂(μ : Measure (Euc d))⟫ := fun x ↦ by
    have h1 : (fun y : Euc d ↦ ‖H x - H y‖ ^ 2) =
        fun y ↦ (‖H x‖ ^ 2 - 2 * ⟪H x, H y⟫) + ‖H y‖ ^ 2 :=
      funext fun y ↦ norm_sub_sq_real (H x) (H y)
    have hint1 : Integrable (fun y : Euc d ↦ ‖H x‖ ^ 2 - 2 * ⟪H x, H y⟫) (μ : Measure (Euc d)) :=
      (integrable_const _).sub (hinner_y x)
    rw [h1, MeasureTheory.integral_add hint1 hH_sq,
      MeasureTheory.integral_sub (integrable_const _) (hinner_y x),
      MeasureTheory.integral_const, probReal_univ, one_smul, integral_const_mul]
    have hcomm := (innerSL ℝ (H x)).integral_comp_comm hH_int
    simp only [innerSL_apply_apply] at hcomm
    rw [hcomm]
    ring
  let m : Euc d := ∫ y, H y ∂(μ : Measure (Euc d))
  have hm_int : Integrable (fun x : Euc d ↦ 2 * ⟪H x, m⟫) (μ : Measure (Euc d)) := by
    have h1 : Integrable (fun x : Euc d ↦ 2 * (innerSL ℝ m) (H x)) (μ : Measure (Euc d)) :=
      ((innerSL ℝ m).integrable_comp hH_int).const_mul 2
    have h2 : (fun x : Euc d ↦ 2 * ⟪H x, m⟫) = fun x ↦ 2 * (innerSL ℝ m) (H x) :=
      funext fun x ↦ by simp [innerSL_apply_apply, real_inner_comm]
    rwa [h2]
  have houter_fn : (fun x : Euc d ↦ ∫ y, ‖H x - H y‖ ^ 2 ∂(μ : Measure (Euc d))) =
      fun x ↦ (‖H x‖ ^ 2 - 2 * ⟪H x, m⟫) + ∫ y, ‖H y‖ ^ 2 ∂(μ : Measure (Euc d)) :=
    funext fun x ↦ by rw [hinner_eval x]; ring
  have hint_lhs : Integrable (fun x : Euc d ↦ ‖H x‖ ^ 2 - 2 * ⟪H x, m⟫) (μ : Measure (Euc d)) :=
    hH_sq.sub hm_int
  rw [houter_fn,
    MeasureTheory.integral_add hint_lhs (integrable_const _),
    MeasureTheory.integral_sub hH_sq hm_int,
    MeasureTheory.integral_const, probReal_univ, one_smul, integral_const_mul]
  have hcomm2 : ∫ x, ⟪H x, m⟫ ∂(μ : Measure (Euc d)) = ‖m‖ ^ 2 := by
    have h2 : (fun x : Euc d ↦ ⟪H x, m⟫) = fun x ↦ (innerSL ℝ m) (H x) :=
      funext fun x ↦ by simp [innerSL_apply_apply, real_inner_comm]
    rw [h2, (innerSL ℝ m).integral_comp_comm hH_int]
    dsimp only [m]
    simp [innerSL_apply_apply]
  rw [hcomm2]
  dsimp only [m]
  ring

/-- **Proposition 9 (`\label{pro:LipschitzProjection}` — Lipschitz Continuity of
$\nabla_{W_2}\mathcal{F}^+$)**: for $\nu, \mu \in \mathcal{P}_2(\mathbb{R}^d)$,
$C^{1,1}$ even kernels $\psi_\pm$ with $\nabla\psi_\pm$ being $\Lambda_\pm$-Lipschitz
($\Lambda_\pm \ge 0$), and $T \in L^2(\mu)$,
$$\|\nabla_{W_2}\mathcal{F}^+(T_\# \mu) \circ T - \nabla_{W_2}\mathcal{F}^+(\mu)\|_{L^2(\mu)}
  \le (\sqrt{2}\Lambda_+ + \Lambda_-)\|T - \mathrm{id}\|_{L^2(\mu)}$$
(`appendix.tex`, line 344 & Proof C.4, lines 1135–1228). -/
theorem pro_LipschitzProjection {d : ℕ} (ν μ : P2 d)
    {ψp ψm : Euc d → ℝ} {LipP LipM : ℝ}
    (hp_cd : ContDiff ℝ 1 ψp) (hm_cd : ContDiff ℝ 1 ψm)
    (hp_even : ∀ z : Euc d, ψp (-z) = ψp z)
    (hLp : 0 ≤ LipP) (hLm : 0 ≤ LipM)
    (hp_lip : ∀ x y : Euc d, ‖∇ ψp x - ∇ ψp y‖ ≤ LipP * ‖x - y‖)
    (hm_lip : ∀ x y : Euc d, ‖∇ ψm x - ∇ ψm y‖ ≤ LipM * ‖x - y‖)
    (T : Lp (Euc d) 2 (μ : Measure (Euc d))) :
    ‖compLp T (wassersteinGrad (tiMmdFp ψp ψm ν) (pushforwardP2 μ T)) -
        wassersteinGrad (tiMmdFp ψp ψm ν) μ‖ ≤
      (Real.sqrt 2 * LipP + LipM) * ‖T - idLp μ‖ := by
  let Vp : Euc d → ℝ := fun x ↦ ∫ y, ψm (x - y) ∂(ν : Measure (Euc d))
  have hVp_cd : ContDiff ℝ 1 Vp := contDiff_convolution_P2 hm_cd hLm hm_lip ν
  have hVp_lip : ∀ x y : Euc d, ‖∇ Vp x - ∇ Vp y‖ ≤ LipM * ‖x - y‖ := fun x y ↦ by
    rw [(hasGradientAt_convolution_P2 hm_cd hLm hm_lip ν x).gradient,
      (hasGradientAt_convolution_P2 hm_cd hLm hm_lip ν y).gradient]
    exact interactionGradVec_lip hm_cd hLm hm_lip ν x y
  have hWp_diff := isWDifferentiable_interactionEnergyP2 hp_cd hp_even hLp hp_lip
  have hVp_diff := isWDifferentiable_potentialEnergyP2 hVp_cd hLm hVp_lip
  have hFp_eq : tiMmdFp ψp ψm ν = fun η : P2 d ↦
      (interactionEnergyP2 ψp η + potentialEnergyP2 Vp η) +
        mmdConst (fun x y ↦ ψp (x - y) - ψm (x - y)) ν :=
    funext fun η ↦ tiMmdFp_def ψp ψm ν η
  have hsum_wdiff : ∀ η : P2 d,
      IsWDifferentiableAt (fun ξ : P2 d ↦ interactionEnergyP2 ψp ξ + potentialEnergyP2 Vp ξ) η :=
    fun η ↦ isWDifferentiableAt_iff.2
      ⟨_, (wassersteinGrad_spec (isWDifferentiable_iff.1 hWp_diff η)).add
        (wassersteinGrad_spec (isWDifferentiable_iff.1 hVp_diff η))⟩
  have hFp_grad : ∀ η : P2 d,
      wassersteinGrad (tiMmdFp ψp ψm ν) η =
        wassersteinGrad (interactionEnergyP2 ψp) η +
          wassersteinGrad (potentialEnergyP2 Vp) η := fun η ↦ by
    rw [hFp_eq, wassersteinGrad_const_add _ (hsum_wdiff η),
      wassersteinGrad_add (isWDifferentiable_iff.1 hWp_diff η)
        (isWDifferentiable_iff.1 hVp_diff η)]
  let σ : P2 d := pushforwardP2 μ T
  have hsplit :
      compLp T (wassersteinGrad (tiMmdFp ψp ψm ν) σ) - wassersteinGrad (tiMmdFp ψp ψm ν) μ =
        (compLp T (wassersteinGrad (interactionEnergyP2 ψp) σ) -
          wassersteinGrad (interactionEnergyP2 ψp) μ) +
        (compLp T (wassersteinGrad (potentialEnergyP2 Vp) σ) -
          wassersteinGrad (potentialEnergyP2 Vp) μ) := by
    rw [hFp_grad σ, hFp_grad μ, compLp_add]
    abel
  let aLp : Lp (Euc d) 2 (μ : Measure (Euc d)) :=
    compLp T (wassersteinGrad (interactionEnergyP2 ψp) σ) -
      wassersteinGrad (interactionEnergyP2 ψp) μ
  let bLp : Lp (Euc d) 2 (μ : Measure (Euc d)) :=
    compLp T (wassersteinGrad (potentialEnergyP2 Vp) σ) -
      wassersteinGrad (potentialEnergyP2 Vp) μ
  let H : Euc d → Euc d := fun x ↦ T x - x
  have hH_ae : ((T - idLp μ : Lp (Euc d) 2 (μ : Measure (Euc d))) : Euc d → Euc d) =ᵐ[
      (μ : Measure (Euc d))] H := by
    filter_upwards [Lp.coeFn_sub T (idLp μ), idLp_ae_eq μ] with x hsub hid
    rw [hsub, Pi.sub_apply, hid, id_eq]
  have hH_memLp : MemLp H 2 (μ : Measure (Euc d)) := (Lp.memLp (T - idLp μ)).ae_eq hH_ae
  have hH_norm_sq : ∫ x, ‖H x‖ ^ 2 ∂(μ : Measure (Euc d)) = ‖T - idLp μ‖ ^ 2 := by
    rw [norm_Lp_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hH_ae] with x hx
    rw [hx]
  -- Bound ‖bLp‖ ≤ LipM * ‖T - idLp μ‖
  have hb_ae : (bLp : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))] fun x ↦ ∇ Vp (T x) - ∇ Vp x := by
    have hσ_ae : (wassersteinGrad (potentialEnergyP2 Vp) σ : Euc d → Euc d) =ᵐ[
        (μ : Measure (Euc d)).map T] ∇ Vp := by
      rw [← coe_pushforwardP2]
      exact wassersteinGrad_potentialEnergyP2_ae_eq hVp_cd hLm hVp_lip σ
    filter_upwards [Lp.coeFn_sub (compLp T (wassersteinGrad (potentialEnergyP2 Vp) σ))
        (wassersteinGrad (potentialEnergyP2 Vp) μ),
      compLp_ae_eq T (wassersteinGrad (potentialEnergyP2 Vp) σ),
      ae_of_ae_map (Lp.aestronglyMeasurable T).aemeasurable hσ_ae,
      wassersteinGrad_potentialEnergyP2_ae_eq hVp_cd hLm hVp_lip μ] with x hsub hc h1 h2
    rw [hsub, Pi.sub_apply, hc, Function.comp_apply, h1, h2]
  have hb_bound : ‖bLp‖ ≤ LipM * ‖T - idLp μ‖ := by
    have hb_sq : ‖bLp‖ ^ 2 ≤ (LipM * ‖T - idLp μ‖) ^ 2 := by
      rw [norm_Lp_sq_eq_integral]
      have hint_lhs : Integrable (fun x : Euc d ↦ ‖(bLp : Euc d → Euc d) x‖ ^ 2)
          (μ : Measure (Euc d)) :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable bLp)).mp (Lp.memLp bLp)
      have hint_rhs : Integrable (fun x : Euc d ↦ LipM ^ 2 * ‖H x‖ ^ 2)
          (μ : Measure (Euc d)) :=
        ((memLp_two_iff_integrable_sq_norm hH_memLp.aestronglyMeasurable).mp hH_memLp).const_mul _
      calc ∫ x, ‖(bLp : Euc d → Euc d) x‖ ^ 2 ∂(μ : Measure (Euc d))
          ≤ ∫ x, LipM ^ 2 * ‖H x‖ ^ 2 ∂(μ : Measure (Euc d)) := by
            refine integral_mono_ae hint_lhs hint_rhs ?_
            filter_upwards [hb_ae] with x hx
            rw [hx]
            have h1 : ‖∇ Vp (T x) - ∇ Vp x‖ ≤ LipM * ‖H x‖ := hVp_lip (T x) x
            calc ‖∇ Vp (T x) - ∇ Vp x‖ ^ 2
                ≤ (LipM * ‖H x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
              _ = LipM ^ 2 * ‖H x‖ ^ 2 := by ring
        _ = LipM ^ 2 * ∫ x, ‖H x‖ ^ 2 ∂(μ : Measure (Euc d)) := integral_const_mul _ _
        _ = (LipM * ‖T - idLp μ‖) ^ 2 := by rw [hH_norm_sq]; ring
    have hnn : 0 ≤ LipM * ‖T - idLp μ‖ := mul_nonneg hLm (norm_nonneg _)
    nlinarith [norm_nonneg bLp]
  -- Bound ‖aLp‖ ≤ Real.sqrt 2 * LipP * ‖T - idLp μ‖
  have hgrad_int_pt : ∀ x : Euc d,
      interactionGradVec ψp σ (T x) = ∫ y, ∇ ψp (T x - T y) ∂(μ : Measure (Euc d)) := fun x ↦ by
    rw [interactionGradVec_def, coe_pushforwardP2]
    have hcont : Continuous (fun z : Euc d ↦ ∇ ψp (T x - z)) :=
      (hp_cd.continuous_gradient one_ne_zero).comp (continuous_const.sub continuous_id)
    exact integral_map (Lp.aestronglyMeasurable T).aemeasurable hcont.aestronglyMeasurable
  have ha_ae : (aLp : Euc d → Euc d) =ᵐ[(μ : Measure (Euc d))]
      fun x ↦ ∫ y, (∇ ψp (T x - T y) - ∇ ψp (x - y)) ∂(μ : Measure (Euc d)) := by
    have hσ_ae : (wassersteinGrad (interactionEnergyP2 ψp) σ : Euc d → Euc d) =ᵐ[
        (μ : Measure (Euc d)).map T] interactionGradVec ψp σ := by
      rw [← coe_pushforwardP2]
      exact wassersteinGrad_interactionEnergyP2_ae_eq hp_cd hp_even hLp hp_lip σ
    filter_upwards [Lp.coeFn_sub (compLp T (wassersteinGrad (interactionEnergyP2 ψp) σ))
        (wassersteinGrad (interactionEnergyP2 ψp) μ),
      compLp_ae_eq T (wassersteinGrad (interactionEnergyP2 ψp) σ),
      ae_of_ae_map (Lp.aestronglyMeasurable T).aemeasurable hσ_ae,
      wassersteinGrad_interactionEnergyP2_ae_eq hp_cd hp_even hLp hp_lip μ] with x hsub hc h1 h2
    rw [hsub, Pi.sub_apply, hc, Function.comp_apply, h1, h2, hgrad_int_pt x, interactionGradVec_def]
    have hint1 : Integrable (fun y : Euc d ↦ ∇ ψp (T x - T y)) (μ : Measure (Euc d)) := by
      have hdom : Integrable (fun y : Euc d ↦ (‖∇ ψp 0‖ + LipP * ‖T x‖) + LipP * ‖T y‖)
          (μ : Measure (Euc d)) :=
        (integrable_const _).add
          (((Lp.memLp T).integrable one_le_two).norm.const_mul LipP)
      have hcont : Continuous (fun z : Euc d ↦ ∇ ψp (T x - z)) :=
        (hp_cd.continuous_gradient one_ne_zero).comp (continuous_const.sub continuous_id)
      refine hdom.mono' (hcont.measurable.comp_aemeasurable
        (Lp.aestronglyMeasurable T).aemeasurable).aestronglyMeasurable (.of_forall fun y ↦ ?_)
      have h1' := norm_gradient_le_of_lip hp_lip (T x - T y)
      have h2' := norm_sub_le (T x) (T y)
      nlinarith
    have hint2 : Integrable (fun y : Euc d ↦ ∇ ψp (x - y)) (μ : Measure (Euc d)) := by
      have hdom : Integrable (fun y : Euc d ↦ (‖∇ ψp 0‖ + LipP * ‖x‖) + LipP * ‖y‖)
          (μ : Measure (Euc d)) :=
        (integrable_const _).add
          (((μ.hasFiniteMoment.memLp_id).integrable one_le_two).norm.const_mul LipP)
      have hcont : Continuous (fun y : Euc d ↦ ∇ ψp (x - y)) :=
        (hp_cd.continuous_gradient one_ne_zero).comp (continuous_const.sub continuous_id)
      refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun y ↦ ?_)
      have h1' := norm_gradient_le_of_lip hp_lip (x - y)
      have h2' := norm_sub_le x y
      nlinarith
    exact (integral_sub hint1 hint2).symm
  have hH_diff_memLp : ∀ x : Euc d,
      MemLp (fun y : Euc d ↦ ‖H x - H y‖) 2 (μ : Measure (Euc d)) := fun x ↦
    ((memLp_const (H x)).sub hH_memLp).norm
  have ha_pt_sq : ∀ x : Euc d,
      ‖∫ y, (∇ ψp (T x - T y) - ∇ ψp (x - y)) ∂(μ : Measure (Euc d))‖ ^ 2 ≤
        LipP ^ 2 * ∫ y, ‖H x - H y‖ ^ 2 ∂(μ : Measure (Euc d)) := fun x ↦ by
    have hint_norm : Integrable (fun y : Euc d ↦ LipP * ‖H x - H y‖) (μ : Measure (Euc d)) :=
      ((hH_diff_memLp x).integrable one_le_two).const_mul LipP
    have hnorm_le :
        ‖∫ y, (∇ ψp (T x - T y) - ∇ ψp (x - y)) ∂(μ : Measure (Euc d))‖ ≤
          LipP * ∫ y, ‖H x - H y‖ ∂(μ : Measure (Euc d)) := by
      calc ‖∫ y, (∇ ψp (T x - T y) - ∇ ψp (x - y)) ∂(μ : Measure (Euc d))‖
          ≤ ∫ y, ‖∇ ψp (T x - T y) - ∇ ψp (x - y)‖ ∂(μ : Measure (Euc d)) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y, LipP * ‖H x - H y‖ ∂(μ : Measure (Euc d)) :=
            integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hint_norm
              (.of_forall fun y ↦ by
                have hlip := hp_lip (T x - T y) (x - y)
                have hdiff : (T x - T y) - (x - y) = H x - H y := by dsimp only [H]; abel
                rwa [hdiff] at hlip)
        _ = LipP * ∫ y, ‖H x - H y‖ ∂(μ : Measure (Euc d)) := integral_const_mul _ _
    have hcs := sq_integral_le_integral_sq_prob μ (hH_diff_memLp x)
    calc ‖∫ y, (∇ ψp (T x - T y) - ∇ ψp (x - y)) ∂(μ : Measure (Euc d))‖ ^ 2
        ≤ (LipP * ∫ y, ‖H x - H y‖ ∂(μ : Measure (Euc d))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = LipP ^ 2 * (∫ y, ‖H x - H y‖ ∂(μ : Measure (Euc d))) ^ 2 := by ring
      _ ≤ LipP ^ 2 * ∫ y, ‖H x - H y‖ ^ 2 ∂(μ : Measure (Euc d)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg LipP)
  have houter_int : Integrable (fun x : Euc d ↦ ∫ y, ‖H x - H y‖ ^ 2 ∂(μ : Measure (Euc d)))
      (μ : Measure (Euc d)) := by
    have hH_int : Integrable H (μ : Measure (Euc d)) := hH_memLp.integrable one_le_two
    have hH_sq : Integrable (fun x : Euc d ↦ ‖H x‖ ^ 2) (μ : Measure (Euc d)) :=
      (memLp_two_iff_integrable_sq_norm hH_memLp.aestronglyMeasurable).mp hH_memLp
    let m : Euc d := ∫ y, H y ∂(μ : Measure (Euc d))
    have hfn : (fun x : Euc d ↦ ∫ y, ‖H x - H y‖ ^ 2 ∂(μ : Measure (Euc d))) =
        fun x ↦ (‖H x‖ ^ 2 - 2 * ⟪H x, m⟫) + ∫ y, ‖H y‖ ^ 2 ∂(μ : Measure (Euc d)) := by
      ext x
      have h1 : (fun y : Euc d ↦ ‖H x - H y‖ ^ 2) =
          fun y ↦ (‖H x‖ ^ 2 - 2 * ⟪H x, H y⟫) + ‖H y‖ ^ 2 :=
        funext fun y ↦ norm_sub_sq_real (H x) (H y)
      have hinner_y : Integrable (fun y : Euc d ↦ 2 * ⟪H x, H y⟫) (μ : Measure (Euc d)) := by
        simpa [innerSL_apply_apply] using ((innerSL ℝ (H x)).integrable_comp hH_int).const_mul 2
      have hint1 : Integrable (fun y : Euc d ↦ ‖H x‖ ^ 2 - 2 * ⟪H x, H y⟫) (μ : Measure (Euc d)) :=
        (integrable_const _).sub hinner_y
      rw [h1, MeasureTheory.integral_add hint1 hH_sq,
        MeasureTheory.integral_sub (integrable_const _) hinner_y,
        MeasureTheory.integral_const, probReal_univ, one_smul, integral_const_mul]
      have hcomm := (innerSL ℝ (H x)).integral_comp_comm hH_int
      simp only [innerSL_apply_apply] at hcomm
      rw [hcomm]
    rw [hfn]
    have hm_int : Integrable (fun x : Euc d ↦ 2 * ⟪H x, m⟫) (μ : Measure (Euc d)) := by
      have h2 : (fun x : Euc d ↦ 2 * ⟪H x, m⟫) = fun x ↦ 2 * (innerSL ℝ m) (H x) :=
        funext fun x ↦ by simp [innerSL_apply_apply, real_inner_comm]
      rw [h2]
      exact ((innerSL ℝ m).integrable_comp hH_int).const_mul 2
    exact (hH_sq.sub hm_int).add (integrable_const _)
  have ha_bound : ‖aLp‖ ≤ Real.sqrt 2 * LipP * ‖T - idLp μ‖ := by
    have ha_sq : ‖aLp‖ ^ 2 ≤ (Real.sqrt 2 * LipP * ‖T - idLp μ‖) ^ 2 := by
      rw [norm_Lp_sq_eq_integral]
      have hint_lhs : Integrable (fun x : Euc d ↦ ‖(aLp : Euc d → Euc d) x‖ ^ 2)
          (μ : Measure (Euc d)) :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable aLp)).mp (Lp.memLp aLp)
      calc ∫ x, ‖(aLp : Euc d → Euc d) x‖ ^ 2 ∂(μ : Measure (Euc d))
          ≤ ∫ x, LipP ^ 2 * ∫ y, ‖H x - H y‖ ^ 2 ∂(μ : Measure (Euc d))
              ∂(μ : Measure (Euc d)) := by
            refine integral_mono_ae hint_lhs (houter_int.const_mul (LipP ^ 2)) ?_
            filter_upwards [ha_ae] with x hx
            rw [hx]
            exact ha_pt_sq x
        _ = LipP ^ 2 * ∫ x, ∫ y, ‖H x - H y‖ ^ 2 ∂(μ : Measure (Euc d))
              ∂(μ : Measure (Euc d)) := integral_const_mul _ _
        _ = LipP ^ 2 * (2 * (∫ x, ‖H x‖ ^ 2 ∂(μ : Measure (Euc d))) -
              2 * ‖∫ x, H x ∂(μ : Measure (Euc d))‖ ^ 2) := by
            rw [lem_interlem μ hH_memLp]
        _ ≤ LipP ^ 2 * (2 * ∫ x, ‖H x‖ ^ 2 ∂(μ : Measure (Euc d))) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg LipP)
            linarith [sq_nonneg ‖∫ x, H x ∂(μ : Measure (Euc d))‖]
        _ = (Real.sqrt 2 * LipP * ‖T - idLp μ‖) ^ 2 := by
            rw [hH_norm_sq, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
            ring
    have hnn : 0 ≤ Real.sqrt 2 * LipP * ‖T - idLp μ‖ := by positivity
    nlinarith [norm_nonneg aLp]
  rw [hsplit]
  calc ‖aLp + bLp‖ ≤ ‖aLp‖ + ‖bLp‖ := norm_add_le aLp bLp
    _ ≤ Real.sqrt 2 * LipP * ‖T - idLp μ‖ + LipM * ‖T - idLp μ‖ := add_le_add ha_bound hb_bound
    _ = (Real.sqrt 2 * LipP + LipM) * ‖T - idLp μ‖ := by ring

end VarianceAndProjection

section Stationarity

/-- **Theorem 1 (`\label{th:cv_stationary}` — WCCCP with MMD Leads to a Stationary Measure)**:
let $\Omega \subseteq \mathbb{R}^d$ be nonempty, compact, and convex, and
$\nu \in \mathcal{P}_2(\Omega)$.
For a translation-invariant kernel $k(x, y) = \psi(x - y) = \psi_+(x - y) - \psi_-(x - y)$
with $C^{1,1}$ even components $\psi_\pm$ that are $\lambda_\pm$-strongly convex on
$\Omega - \Omega$ ($\lambda_\pm \ge 0$, $\lambda_+ + \lambda_- > 0$) and have
$\Lambda_\pm$-Lipschitz gradients ($0 \le \Lambda_\pm$), any WCCCP sequence $(\mu_k)_{k \ge 0}$
remaining in $\mathcal{P}_2(\Omega)$ satisfies, for all $K \ge 1$,
$$\min_{0 \le k \le K-1} \|\nabla_{W_2}\mathcal{F}(\mu_k)\|_{L^2(\mu_k)}^2
  \le \frac{2(\sqrt{2}\Lambda_+ + \Lambda_-)^2}{\lambda_+ + \lambda_-}
      \frac{\mathcal{F}(\mu_0) - \mathcal{F}(\mu_K)}{K}$$
(`appendix.tex`, line 359 & Proof C.5, line 1230). -/
theorem th_cv_stationary {d : ℕ} {Ω : Set (Euc d)}
    (hΩ_conv : Convex ℝ Ω) {ν : P2 d} (hν : ν ∈ P2Supported Ω)
    {ψ ψp ψm : Euc d → ℝ} {lamp lamm LipP LipM : ℝ}
    (hlamp : 0 ≤ lamp) (hlamm : 0 ≤ lamm) (hsum : 0 < lamp + lamm)
    (hdecomp : ∀ z : Euc d, ψ z = ψp z - ψm z)
    (hp_cd : ContDiff ℝ 1 ψp) (hm_cd : ContDiff ℝ 1 ψm)
    (hp_even : ∀ z : Euc d, ψp (-z) = ψp z) (hm_even : ∀ z : Euc d, ψm (-z) = ψm z)
    (hLp : 0 ≤ LipP) (hLm : 0 ≤ LipM)
    (hp_lip : ∀ x y : Euc d, ‖∇ ψp x - ∇ ψp y‖ ≤ LipP * ‖x - y‖)
    (hm_lip : ∀ x y : Euc d, ‖∇ ψm x - ∇ ψm y‖ ≤ LipM * ‖x - y‖)
    (hp_sc : StrongConvexOn (Ω - Ω) lamp ψp) (hm_sc : StrongConvexOn (Ω - Ω) lamm ψm)
    {μSeq : ℕ → P2 d} {TSeq : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))}
    (hseq : IsWCCCPSeq (tiMmdFp ψp ψm ν) (tiMmdFm ψp ψm ν) μSeq TSeq)
    (hmem : ∀ k, μSeq k ∈ P2Supported Ω)
    {K : ℕ} (hK : 1 ≤ K) :
    let F : P2 d → ℝ := mmdHalfSq (fun x y ↦ ψ (x - y)) ν
    finMin hK (fun k ↦ ‖wassersteinGrad F (μSeq k)‖ ^ 2) ≤
      (2 * (Real.sqrt 2 * LipP + LipM) ^ 2 / (lamp + lamm)) *
        ((F (μSeq 0) - F (μSeq K)) / K) := by
  dsimp only
  let F : P2 d → ℝ := mmdHalfSq (fun x y ↦ ψ (x - y)) ν
  let Fp : P2 d → ℝ := tiMmdFp ψp ψm ν
  let Fm : P2 d → ℝ := tiMmdFm ψp ψm ν
  obtain ⟨hF_eq, hFp_tc, hFm_tc⟩ :=
    prop_DC_radial_MMD_on hΩ_conv hν hlamp hlamm hdecomp hp_cd hm_cd hp_even hm_even
      hLp hLm hp_lip hm_lip hp_sc hm_sc
  let Vp : Euc d → ℝ := fun x ↦ ∫ y, ψm (x - y) ∂(ν : Measure (Euc d))
  let Vm : Euc d → ℝ := fun x ↦ ∫ y, ψp (x - y) ∂(ν : Measure (Euc d))
  have hVp_cd : ContDiff ℝ 1 Vp := contDiff_convolution_P2 hm_cd hLm hm_lip ν
  have hVm_cd : ContDiff ℝ 1 Vm := contDiff_convolution_P2 hp_cd hLp hp_lip ν
  have hVp_lip : ∀ x y : Euc d, ‖∇ Vp x - ∇ Vp y‖ ≤ LipM * ‖x - y‖ := fun x y ↦ by
    rw [(hasGradientAt_convolution_P2 hm_cd hLm hm_lip ν x).gradient,
      (hasGradientAt_convolution_P2 hm_cd hLm hm_lip ν y).gradient]
    exact interactionGradVec_lip hm_cd hLm hm_lip ν x y
  have hVm_lip : ∀ x y : Euc d, ‖∇ Vm x - ∇ Vm y‖ ≤ LipP * ‖x - y‖ := fun x y ↦ by
    rw [(hasGradientAt_convolution_P2 hp_cd hLp hp_lip ν x).gradient,
      (hasGradientAt_convolution_P2 hp_cd hLp hp_lip ν y).gradient]
    exact interactionGradVec_lip hp_cd hLp hp_lip ν x y
  have hFp_eq : Fp = fun η : P2 d ↦
      (interactionEnergyP2 ψp η + potentialEnergyP2 Vp η) +
        mmdConst (fun x y ↦ ψp (x - y) - ψm (x - y)) ν :=
    funext fun η ↦ tiMmdFp_def ψp ψm ν η
  have hFm_eq : Fm = fun η : P2 d ↦
      interactionEnergyP2 ψm η + potentialEnergyP2 Vm η :=
    funext fun η ↦ tiMmdFm_def ψp ψm ν η
  have hFp_lifted : ∀ k : ℕ, HasLiftedGradAt Fp (μSeq k) (TSeq k) := fun k ↦ by
    rw [hFp_eq]
    exact ((hasLiftedGradAt_interactionEnergyP2 hp_cd hp_even hLp hp_lip (μSeq k) (TSeq k)).add
      (hasLiftedGradAt_potentialEnergyP2 hVp_cd hLm hVp_lip (μSeq k) (TSeq k))).const_add _
  have hFp_wdiff : ∀ k : ℕ, IsWDifferentiableAt Fp (μSeq k) := fun k ↦ by
    rw [hFp_eq]
    exact isWDifferentiableAt_iff.2 ⟨_, ((wassersteinGrad_spec
        (isWDifferentiable_iff.1 (isWDifferentiable_interactionEnergyP2 hp_cd hp_even hLp hp_lip)
          (μSeq k))).add
      (wassersteinGrad_spec
        (isWDifferentiable_iff.1 (isWDifferentiable_potentialEnergyP2 hVp_cd hLm hVp_lip)
          (μSeq k)))).const_add _⟩
  have hFm_wdiff : ∀ k : ℕ, IsWDifferentiableAt Fm (μSeq k) := fun k ↦ by
    rw [hFm_eq]
    exact isWDifferentiableAt_iff.2 ⟨_, (wassersteinGrad_spec
        (isWDifferentiable_iff.1 (isWDifferentiable_interactionEnergyP2 hm_cd hm_even hLm hm_lip)
          (μSeq k))).add
      (wassersteinGrad_spec
        (isWDifferentiable_iff.1 (isWDifferentiable_potentialEnergyP2 hVm_cd hLp hVm_lip)
          (μSeq k)))⟩
  have hsum' : 0 < lamm + lamp := by linarith
  have hconv := (prop_cv_convexity_on (F := F) (Fp := Fp) (Fm := Fm) hsum'
    (fun η ↦ (hF_eq η).symm) hseq hmem hFp_lifted hFp_tc hFm_tc hK).2
    (Real.sqrt 2 * LipP + LipM)
    (fun k ↦ pro_LipschitzProjection ν (μSeq k) hp_cd hm_cd hp_even hLp hLm hp_lip hm_lip (TSeq k))
    hFp_wdiff hFm_wdiff
  have hconst_eq : 2 * (Real.sqrt 2 * LipP + LipM) ^ 2 / (lamm + lamp) =
      2 * (Real.sqrt 2 * LipP + LipM) ^ 2 / (lamp + lamm) := by ring
  rwa [hconst_eq] at hconv

/-- **Proposition 10 (`\label{prop:cv_mmd_radial_kernels}` — Stationarity of WCCCP for Radial
MMD Kernels)**: given a radial kernel $k(x, y) = q(\|x - y\|_2^2)$ with $q = q_+ - q_-$ where
$q_\pm \in C^2$ satisfy $\lambda_\pm = \underline{\lambda}_I[q_\pm] \ge 0$,
$\lambda_+ + \lambda_- > 0$, and $0 \le \Lambda_\pm < \infty$,
1. on $\Omega = \mathbb{R}^d$ ($I = [0, \infty)$), WCCCP yields an almost stationary sequence with
   $\min_{0 \le k \le K-1} \|\nabla_{W_2}\mathcal{F}(\mu_k)\|_{L^2(\mu_k)}^2 \le
   \frac{2(\sqrt{2}\Lambda_+ + \Lambda_-)^2}{\lambda_+ + \lambda_-}\frac{\mathcal{F}(\mu_0) -
   \mathcal{F}(\mu_K)}{K}$;
2. on a compact convex subset $\Omega \subseteq \mathbb{R}^d$ ($I = [0, S_*^2]$), the same
   sublinear stationarity bound holds whenever the iterates $(\mu_k)_{k \ge 0}$ stay in
   $\mathcal{P}_2(\Omega)$ (`neurips_2026.tex`, line 475). -/
theorem prop_cv_mmd_radial_kernels {d : ℕ} {Ω : Set (Euc d)} (hΩ_conv : Convex ℝ Ω)
    {ν : P2 d} (hν : ν ∈ P2Supported Ω)
    {q qp q'p q''p qm q'm q''m : ℝ → ℝ} {I : Set ℝ}
    (hq : ∀ s : ℝ, q s = qp s - qm s)
    (hqp : ∀ s : ℝ, HasDerivAt qp (q'p s) s)
    (hq'p : ∀ s : ℝ, HasDerivAt q'p (q''p s) s)
    (hqm : ∀ s : ℝ, HasDerivAt qm (q'm s) s)
    (hq'm : ∀ s : ℝ, HasDerivAt q'm (q''m s) s)
    (hΩ_sub : ∀ z ∈ Ω - Ω, ‖z‖ ^ 2 ∈ I)
    (hlamp_nn : 0 ≤ radialLowerEigOn q'p q''p I)
    (hlamm_nn : 0 ≤ radialLowerEigOn q'm q''m I)
    (hlam_sum : 0 < radialLowerEigOn q'p q''p I + radialLowerEigOn q'm q''m I)
    (hbdd_lop : BddBelow (Set.image (fun s : ℝ ↦ min (2 * q'p s) (2 * q'p s + 4 * s * q''p s)) I))
    (hbdd_lom : BddBelow (Set.image (fun s : ℝ ↦ min (2 * q'm s) (2 * q'm s + 4 * s * q''m s)) I))
    {LipP LipM : ℝ} (hLp : 0 ≤ LipP) (hLm : 0 ≤ LipM)
    (hop_p : ∀ z : Euc d,
      ‖radialHessianOp (q'p (‖z‖ ^ 2)) (q''p (‖z‖ ^ 2)) z‖ ≤ LipP)
    (hop_m : ∀ z : Euc d,
      ‖radialHessianOp (q'm (‖z‖ ^ 2)) (q''m (‖z‖ ^ 2)) z‖ ≤ LipM)
    {μSeq : ℕ → P2 d} {TSeq : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))}
    (hseq : IsWCCCPSeq (tiMmdFp (fun z ↦ qp (‖z‖ ^ 2)) (fun z ↦ qm (‖z‖ ^ 2)) ν)
      (tiMmdFm (fun z ↦ qp (‖z‖ ^ 2)) (fun z ↦ qm (‖z‖ ^ 2)) ν) μSeq TSeq)
    (hmem : ∀ k, μSeq k ∈ P2Supported Ω)
    {K : ℕ} (hK : 1 ≤ K) :
    let F : P2 d → ℝ := mmdHalfSq (fun x y ↦ q (‖x - y‖ ^ 2)) ν
    let lamp : ℝ := radialLowerEigOn q'p q''p I
    let lamm : ℝ := radialLowerEigOn q'm q''m I
    finMin hK (fun k ↦ ‖wassersteinGrad F (μSeq k)‖ ^ 2) ≤
      (2 * (Real.sqrt 2 * LipP + LipM) ^ 2 / (lamp + lamm)) *
        ((F (μSeq 0) - F (μSeq K)) / K) := by
  dsimp only
  let ψ : Euc d → ℝ := fun z ↦ q (‖z‖ ^ 2)
  let ψp : Euc d → ℝ := fun z ↦ qp (‖z‖ ^ 2)
  let ψm : Euc d → ℝ := fun z ↦ qm (‖z‖ ^ 2)
  have hp_grad : ∀ z : Euc d, HasGradientAt ψp ((2 * q'p (‖z‖ ^ 2)) • z) z :=
    fun z ↦ hasGradientAt_radial (hqp (‖z‖ ^ 2))
  have hm_grad : ∀ z : Euc d, HasGradientAt ψm ((2 * q'm (‖z‖ ^ 2)) • z) z :=
    fun z ↦ hasGradientAt_radial (hqm (‖z‖ ^ 2))
  have hp_cd : ContDiff ℝ 1 ψp := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun z ↦ (hp_grad z).differentiableAt, ?_⟩
    have hg_cont : Continuous (fun z : Euc d ↦ (2 * q'p (‖z‖ ^ 2)) • z) :=
      Differentiable.continuous fun z ↦ (hasFDerivAt_radialGrad (hq'p (‖z‖ ^ 2))).differentiableAt
    refine ((InnerProductSpace.toDual ℝ (Euc d)).continuous.comp hg_cont).congr fun z ↦ ?_
    exact ((hp_grad z).hasFDerivAt.fderiv).symm
  have hm_cd : ContDiff ℝ 1 ψm := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun z ↦ (hm_grad z).differentiableAt, ?_⟩
    have hg_cont : Continuous (fun z : Euc d ↦ (2 * q'm (‖z‖ ^ 2)) • z) :=
      Differentiable.continuous fun z ↦ (hasFDerivAt_radialGrad (hq'm (‖z‖ ^ 2))).differentiableAt
    refine ((InnerProductSpace.toDual ℝ (Euc d)).continuous.comp hg_cont).congr fun z ↦ ?_
    exact ((hm_grad z).hasFDerivAt.fderiv).symm
  have hp_lip : ∀ x y : Euc d, ‖∇ ψp x - ∇ ψp y‖ ≤ LipP * ‖x - y‖ := fun x y ↦ by
    rw [(hp_grad x).gradient, (hp_grad y).gradient]
    exact lipschitz_radialGrad_of_opNorm_le hq'p hop_p x y
  have hm_lip : ∀ x y : Euc d, ‖∇ ψm x - ∇ ψm y‖ ≤ LipM * ‖x - y‖ := fun x y ↦ by
    rw [(hm_grad x).gradient, (hm_grad y).gradient]
    exact lipschitz_radialGrad_of_opNorm_le hq'm hop_m x y
  have hp_sc : StrongConvexOn (Ω - Ω) (radialLowerEigOn q'p q''p I) ψp :=
    strongConvexOn_radial_of_eig_ge (hΩ_conv.sub hΩ_conv) hqp hq'p fun z hz ↦
      radialLowerEigOn_le_of_mem hbdd_lop (hΩ_sub z hz)
  have hm_sc : StrongConvexOn (Ω - Ω) (radialLowerEigOn q'm q''m I) ψm :=
    strongConvexOn_radial_of_eig_ge (hΩ_conv.sub hΩ_conv) hqm hq'm fun z hz ↦
      radialLowerEigOn_le_of_mem hbdd_lom (hΩ_sub z hz)
  exact th_cv_stationary hΩ_conv hν hlamp_nn hlamm_nn hlam_sum (fun z ↦ hq (‖z‖ ^ 2))
    hp_cd hm_cd (fun z ↦ by simp) (fun z ↦ by simp) hLp hLm hp_lip hm_lip
    hp_sc hm_sc hseq hmem hK

end Stationarity

section LocalConvergence

/-- **Closedness of $\mathcal{P}_2(\Omega)$** (`appendix.tex`, line 399): for any compact subset
$\Omega \subseteq \mathbb{R}^d$, $\mathcal{P}_2(\Omega)$ is closed in
$(\mathcal{P}_2(\mathbb{R}^d), W_2)$. -/
theorem isClosed_P2Supported {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsCompact Ω) :
    IsClosed (P2Supported Ω) := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · have hemp : P2Supported (∅ : Set (Euc d)) = ∅ := by
      ext μ
      simp only [mem_P2Supported_iff, Set.compl_empty, measure_univ, one_ne_zero,
        Set.mem_empty_iff_false]
    rw [hemp]
    exact isClosed_empty
  · rw [← isSeqClosed_iff_isClosed]
    intro μSeq μ hmem hlim
    have hweak : Tendsto (fun n : ℕ ↦ (μSeq n : ProbabilityMeasure (Euc d))) atTop
        (𝓝 (μ : ProbabilityMeasure (Euc d))) :=
      (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto μ).comp hlim
    let f : Euc d →ᵇ ℝ :=
      { toFun := fun x ↦ min (Metric.infDist x Ω) 1
        continuous_toFun := (Metric.continuous_infDist_pt Ω).min continuous_const
        map_bounded' := ⟨1, fun x y ↦ by
          rw [Real.dist_eq]
          have hx0 : 0 ≤ min (Metric.infDist x Ω) 1 := le_min Metric.infDist_nonneg zero_le_one
          have hx1 : min (Metric.infDist x Ω) 1 ≤ 1 := min_le_right _ _
          have hy0 : 0 ≤ min (Metric.infDist y Ω) 1 := le_min Metric.infDist_nonneg zero_le_one
          have hy1 : min (Metric.infDist y Ω) 1 ≤ 1 := min_le_right _ _
          rw [abs_le]
          constructor <;> linarith⟩ }
    have hint_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak) f
    have hint_zero : ∀ n : ℕ, ∫ x, f x ∂(μSeq n : Measure (Euc d)) = 0 := fun n ↦ by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [compl_mem_ae_iff.2 (mem_P2Supported_iff.1 (hmem n))] with x hx
      rw [compl_compl] at hx
      change min (Metric.infDist x Ω) 1 = 0
      rw [Metric.infDist_zero_of_mem hx, min_eq_left zero_le_one]
    simp only [hint_zero] at hint_lim
    have hμ_int_zero : ∫ x, f x ∂(μ : Measure (Euc d)) = 0 :=
      tendsto_nhds_unique hint_lim tendsto_const_nhds
    have hf_ae_zero : (f : Euc d → ℝ) =ᵐ[(μ : Measure (Euc d))] 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun x ↦ le_min Metric.infDist_nonneg zero_le_one)
        (Integrable.of_bound f.continuous.aestronglyMeasurable 1
          (.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (le_min Metric.infDist_nonneg zero_le_one)]
            exact min_le_right _ _))).1 hμ_int_zero
    rw [mem_P2Supported_iff, ← compl_mem_ae_iff]
    filter_upwards [hf_ae_zero] with x hx
    rw [compl_compl]
    by_contra hxΩ
    have hpos : 0 < Metric.infDist x Ω :=
      (hΩ.isClosed.notMem_iff_infDist_pos hΩ_ne).1 hxΩ
    have hf_pos : 0 < f x := lt_min hpos zero_lt_one
    rw [Pi.zero_apply] at hx
    linarith

/-- **Compactness of $\mathcal{P}_2(\Omega)$** (`appendix.tex`, line 399): for any compact
subset $\Omega \subseteq \mathbb{R}^d$, the set $\mathcal{P}_2(\Omega)$ of probability measures
with finite second moment supported on $\Omega$ is compact in
$(\mathcal{P}_2(\mathbb{R}^d), W_2)$. -/
theorem isCompact_P2Supported {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsCompact Ω) :
    IsCompact (P2Supported Ω) := by
  open TauCeti.WassersteinSpace in
  rw [isCompact_iff_isClosed_isTightMeasureSet_and_exists_setLIntegral_edist_rpow_le
    (by norm_num) (0 : Euc d)]
  have h_tail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ μ ∈ P2Supported Ω,
      ∫⁻ y in {y : Euc d | R ≤ nndist 0 y},
        edist 0 y ^ (2 : ℝ≥0∞).toReal
          ∂((μ : ProbabilityMeasure (Euc d)) : Measure (Euc d)) ≤ ε := by
    intro ε _
    obtain ⟨R₀, hR₀⟩ := hΩ.isBounded.subset_closedBall (0 : Euc d)
    let R : ℝ≥0 := ⟨max R₀ 0 + 1, by positivity⟩
    refine ⟨R, fun μ hμ ↦ ?_⟩
    have hsub : {y : Euc d | R ≤ nndist 0 y} ⊆ Ωᶜ := fun y hy hyΩ ↦ by
      have h1 := hR₀ hyΩ
      rw [Metric.mem_closedBall, dist_comm] at h1
      have h2 : (R : ℝ) ≤ dist 0 y := by exact_mod_cast hy
      change max R₀ 0 + 1 ≤ dist 0 y at h2
      linarith [le_max_left R₀ 0]
    have hnull : (μ : Measure (Euc d)) {y : Euc d | R ≤ nndist 0 y} = 0 :=
      measure_mono_null hsub (mem_P2Supported_iff.1 hμ)
    rw [setLIntegral_measure_zero _ _ hnull]
    exact bot_le
  exact ⟨isClosed_P2Supported hΩ,
    TauCeti.WassersteinSpace.isTightMeasureSet_of_exists_setLIntegral_edist_rpow_le
      (0 : Euc d) h_tail,
    h_tail⟩


private lemma norm_Lp_sq_eq_integral_any {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ z, ‖(f : α → E) z‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun z ↦ real_inner_self_eq_norm_sq _)

private lemma norm_toLp_sq_eq_integral_any {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : α → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂μ := by
  rw [norm_Lp_sq_eq_integral_any]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun z hz ↦ by dsimp only; rw [hz])

private lemma tendsto_zero_of_summable_sq {g : ℕ → ℝ} (hg : ∀ k : ℕ, 0 ≤ g k)
    (hs : Summable (fun k : ℕ ↦ g k ^ 2)) : Tendsto g atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun k : ℕ ↦ Real.sqrt (g k ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hs.tendsto_atTop_zero
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (hg k)

private lemma summable_of_sum_range_le_nonneg {f : ℕ → ℝ} {c : ℝ}
    (hf : ∀ k : ℕ, 0 ≤ f k) (h : ∀ K : ℕ, ∑ k ∈ Finset.range K, f k ≤ c) :
    Summable f := by
  refine summable_of_sum_le (c := c) hf fun u ↦ ?_
  have hsub : u ⊆ Finset.range (u.sup id + 1) := fun k hk ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hf i).trans (h _)

/-- **Square-summability and vanishing of WCCCP transport steps and Wasserstein gradients**:
when $\mathcal{F} = \mathcal{F}^+ - \mathcal{F}^-$ is bounded below along $(\mu_k)_{k \ge 0}$ in
$S \subseteq \mathcal{P}_2(\mathbb{R}^d)$, $\mathcal{F}^+$ and $\mathcal{F}^-$ are
$\alpha_+$ and $\alpha_-$-totally convex on $S$ with $\alpha_+ + \alpha_- > 0$, and
$\mathcal{F}^+$ has lifted $L^2$-gradients along the iterates, the squared transport displacements
$\|T_{k+1} - \mathrm{id}\|_{L^2(\mu_k)}^2$ are summable, $W_2(\mu_k, \mu_{k+1}) \to 0$, and under
$L$-Lipschitz lifted gradients of $\mathcal{F}^+$ we obtain
$\sum_{k=0}^\infty \|\nabla_{W_2}\mathcal{F}(\mu_k)\|_{L^2(\mu_k)}^2 < \infty$ and
$\|\nabla_{W_2}\mathcal{F}(\mu_k)\|_{L^2(\mu_k)} \to 0$ (`appendix.tex`, line 400). -/
theorem wcccp_summable_step_and_grad_on {d : ℕ} {S : Set (P2 d)} {F Fp Fm : P2 d → ℝ}
    {αp αm B : ℝ}
    {μSeq : ℕ → P2 d} {TSeq : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))}
    (hsum : 0 < αp + αm)
    (hF : ∀ μ : P2 d, F μ = Fp μ - Fm μ)
    (hseq : IsWCCCPSeq Fp Fm μSeq TSeq)
    (hmem : ∀ k : ℕ, μSeq k ∈ S)
    (hF_lb : ∀ k : ℕ, B ≤ F (μSeq k))
    (hFp : ∀ k : ℕ, HasLiftedGradAt Fp (μSeq k) (TSeq k))
    (hFp_conv : IsTotallyConvexOn S αp Fp)
    (hFm_conv : IsTotallyConvexOn S αm Fm) :
    (∀ k : ℕ, ((αp + αm) / 2) * ‖TSeq k - idLp (μSeq k)‖ ^ 2 ≤
        F (μSeq k) - F (μSeq (k + 1))) ∧
      Summable (fun k : ℕ ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2) ∧
      Tendsto (fun k : ℕ ↦ dist (μSeq k) (μSeq (k + 1))) atTop (𝓝 0) ∧
      (∀ (L : ℝ),
        (∀ k : ℕ, ‖compLp (TSeq k) (wassersteinGrad Fp (pushforwardP2 (μSeq k) (TSeq k))) -
          wassersteinGrad Fp (μSeq k)‖ ≤ L * ‖TSeq k - idLp (μSeq k)‖) →
        (∀ k : ℕ, IsWDifferentiableAt Fp (μSeq k)) →
        (∀ k : ℕ, IsWDifferentiableAt Fm (μSeq k)) →
        Summable (fun k : ℕ ↦ ‖wassersteinGrad F (μSeq k)‖ ^ 2) ∧
          Tendsto (fun k : ℕ ↦ ‖wassersteinGrad F (μSeq k)‖) atTop (𝓝 0)) := by
  have hcomb : ∀ k : ℕ, ((αp + αm) / 2) * ‖TSeq k - idLp (μSeq k)‖ ^ 2 ≤
      F (μSeq k) - F (μSeq (k + 1)) := fun k ↦ by
    have hstep := isWCCCPSeq_apply hseq k
    have hdesc := (prop_descent_lemma hF hstep).2.2 (hFp k)
    have hpush_eq : pushforwardP2 (μSeq k) (TSeq k) = μSeq (k + 1) :=
      (isWCCCPStep_iff.mp hstep).2.symm
    have hp := (isTotallyConvexOn_iff.mp hFp_conv) (μSeq k) (idLp (μSeq k)) (TSeq k) (hmem k)
      (by simpa only [pushforwardP2_idLp] using hmem k) (hpush_eq ▸ hmem (k + 1))
    have hm := (isTotallyConvexOn_iff.mp hFm_conv) (μSeq k) (TSeq k) (idLp (μSeq k)) (hmem k)
      (hpush_eq ▸ hmem (k + 1)) (by simpa only [pushforwardP2_idLp] using hmem k)
    rw [norm_sub_rev] at hp
    linarith [hdesc.2]
  have hstep_le : ∀ k : ℕ, ‖TSeq k - idLp (μSeq k)‖ ^ 2 ≤
      (2 / (αp + αm)) * (F (μSeq k) - F (μSeq (k + 1))) := fun k ↦ by
    calc ‖TSeq k - idLp (μSeq k)‖ ^ 2
        = (2 / (αp + αm)) * (((αp + αm) / 2) * ‖TSeq k - idLp (μSeq k)‖ ^ 2) := by
          field_simp
      _ ≤ (2 / (αp + αm)) * (F (μSeq k) - F (μSeq (k + 1))) :=
          mul_le_mul_of_nonneg_left (hcomb k) (by positivity)
  have hsum_T : Summable (fun k : ℕ ↦ ‖TSeq k - idLp (μSeq k)‖ ^ 2) := by
    refine summable_of_sum_range_le_nonneg (fun _ ↦ sq_nonneg _) (c := (2 / (αp + αm)) *
      (F (μSeq 0) - B)) fun K ↦ ?_
    calc ∑ k ∈ Finset.range K, ‖TSeq k - idLp (μSeq k)‖ ^ 2
        ≤ ∑ k ∈ Finset.range K, (2 / (αp + αm)) * (F (μSeq k) - F (μSeq (k + 1))) :=
          Finset.sum_le_sum fun k _ ↦ hstep_le k
      _ = (2 / (αp + αm)) * (F (μSeq 0) - F (μSeq K)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ F (μSeq k)) K]
      _ ≤ (2 / (αp + αm)) * (F (μSeq 0) - B) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left (hF_lb K) _) (by positivity)
  have hsum_dist : Summable (fun k : ℕ ↦ dist (μSeq k) (μSeq (k + 1)) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hsum_T
    rw [(isWCCCPStep_iff.mp (isWCCCPSeq_apply hseq k)).2, dist_comm]
    exact pow_le_pow_left₀ dist_nonneg (dist_pushforwardP2_idLp (μSeq k) (TSeq k)) 2
  refine ⟨hcomb, hsum_T, tendsto_zero_of_summable_sq (fun _ ↦ dist_nonneg) hsum_dist,
    fun L hLip hFp_diff hFm_diff ↦ ?_⟩
  have hF_eq : F = fun η : P2 d ↦ Fp η - Fm η := funext hF
  have hgrad_bound : ∀ k : ℕ, ‖wassersteinGrad F (μSeq k)‖ ^ 2 ≤
      L ^ 2 * ‖TSeq k - idLp (μSeq k)‖ ^ 2 := fun k ↦ by
    have hgrad_eq : wassersteinGrad F (μSeq k) =
        wassersteinGrad Fp (μSeq k) - wassersteinGrad Fm (μSeq k) := by
      rw [hF_eq]; exact wassersteinGrad_sub (hFp_diff k) (hFm_diff k)
    have hfoc := wcccpStep_foc (isWCCCPSeq_apply hseq k) (hFp k)
    have hnorm : ‖wassersteinGrad F (μSeq k)‖ ≤ L * ‖TSeq k - idLp (μSeq k)‖ := by
      rw [hgrad_eq, ← hfoc, norm_sub_rev]
      exact hLip k
    calc ‖wassersteinGrad F (μSeq k)‖ ^ 2
        ≤ (L * ‖TSeq k - idLp (μSeq k)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = L ^ 2 * ‖TSeq k - idLp (μSeq k)‖ ^ 2 := by ring
  have hsum_grad : Summable (fun k : ℕ ↦ ‖wassersteinGrad F (μSeq k)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hgrad_bound (hsum_T.mul_left (L ^ 2))
  exact ⟨hsum_grad, tendsto_zero_of_summable_sq (fun _ ↦ norm_nonneg _) hsum_grad⟩

/-- **Assumption 1 (`\label{Assump:localIninit}` — Local Initialization and Critical-Value Gap)**:
$\Omega \subseteq \mathbb{R}^d$ is compact and convex, $\nu, \mu_0 \in \mathcal{P}_2(\Omega)$,
$\mathcal{F} = \mathcal{F}^+ - \mathcal{F}^-$ satisfies $\mathcal{F}(\mu) \ge 0$ on
$\mathcal{P}_2(\Omega)$ with $\mathcal{F}(\nu) = 0$, $\mathcal{F}^+, \mathcal{F}^-$ are
$\lambda_-, \lambda_+$-totally convex on $\mathcal{P}_2(\Omega)$ ($\lambda_+ + \lambda_- > 0$),
$\nabla_{W_2}\mathcal{F}^+$ is $L$-Lipschitz along pushforwards in $\mathcal{P}_2(\Omega)$,
$\mathcal{F}$ and $\mu \mapsto \|\nabla_{W_2}\mathcal{F}(\mu)\|_{L^2(\mu)}$ are lower
semicontinuous on $\mathcal{P}_2(\Omega)$, and $\mathcal{F}(\mu_0) < c_*$ where $c_*$ is the
infimum of $\mathcal{F}(\mu)$ over critical points $\mu \in \mathcal{P}_2(\Omega) \setminus \{\nu\}$
(`appendix.tex`, line 381). -/
structure LocalInitAssumption {d : ℕ} (Ω : Set (Euc d)) (ν : P2 d)
    (F Fp Fm : P2 d → ℝ) (lamp lamm L : ℝ) (μ₀ : P2 d) : Prop where
  hΩ_comp : IsCompact Ω
  hΩ_conv : Convex ℝ Ω
  hν : ν ∈ P2Supported Ω
  hμ₀ : μ₀ ∈ P2Supported Ω
  hF : ∀ μ : P2 d, F μ = Fp μ - Fm μ
  hF_nonneg : ∀ μ ∈ P2Supported Ω, 0 ≤ F μ
  hF_nu : F ν = 0
  hlamp : 0 ≤ lamp
  hlamm : 0 ≤ lamm
  hsum : 0 < lamp + lamm
  hFp_tc : IsTotallyConvexOn (P2Supported Ω) lamm Fp
  hFm_tc : IsTotallyConvexOn (P2Supported Ω) lamp Fm
  hL : 0 ≤ L
  hFp_lip : ∀ μ ∈ P2Supported Ω, ∀ T : Lp (Euc d) 2 (μ : Measure (Euc d)),
    pushforwardP2 μ T ∈ P2Supported Ω →
    ‖compLp T (wassersteinGrad Fp (pushforwardP2 μ T)) - wassersteinGrad Fp μ‖ ≤
      L * ‖T - idLp μ‖
  hF_lsc : LowerSemicontinuousOn F (P2Supported Ω)
  hgrad_lsc : LowerSemicontinuousOn (fun μ : P2 d ↦ ‖wassersteinGrad F μ‖) (P2Supported Ω)
  hcrit_gap : ∀ μ ∈ P2Supported Ω, μ ≠ ν → ‖wassersteinGrad F μ‖ = 0 → F μ₀ < F μ

/-- **Proposition 11 (`\label{prop:convcompact}` — Local Convergence of WCCCP under Critical Value
Gap Assumption)**: under Assumption 1 (`LocalInitAssumption`), if the WCCCP steps
$(\mu_{k+1})_{k \ge 0}$ stay in $\mathcal{P}_2(\Omega)$ and $\mathcal{F}^+, \mathcal{F}^-$ are
Wasserstein-differentiable along the iterates with lifted gradients for $\mathcal{F}^+$, then
$\sum_{k=0}^\infty \|\nabla_{W_2}\mathcal{F}(\mu_k)\|_{L^2(\mu_k)}^2 < \infty$,
$\|\nabla_{W_2}\mathcal{F}(\mu_k)\|_{L^2(\mu_k)} \to 0$, and $\mu_k \to \nu$ in
$(\mathcal{P}_2(\mathbb{R}^d), W_2)$ (`appendix.tex`, lines 392–404). -/
theorem prop_convcompact {d : ℕ} {Ω : Set (Euc d)} {ν : P2 d}
    {F Fp Fm : P2 d → ℝ} {lamp lamm L : ℝ}
    {μSeq : ℕ → P2 d} {TSeq : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))}
    (hassump : LocalInitAssumption Ω ν F Fp Fm lamp lamm L (μSeq 0))
    (hseq : IsWCCCPSeq Fp Fm μSeq TSeq)
    (hstep_mem : ∀ k : ℕ, μSeq (k + 1) ∈ P2Supported Ω)
    (hFp_lifted : ∀ k : ℕ, HasLiftedGradAt Fp (μSeq k) (TSeq k))
    (hFp_wdiff : ∀ k : ℕ, IsWDifferentiableAt Fp (μSeq k))
    (hFm_wdiff : ∀ k : ℕ, IsWDifferentiableAt Fm (μSeq k)) :
    Summable (fun k : ℕ ↦ ‖wassersteinGrad F (μSeq k)‖ ^ 2) ∧
      Tendsto (fun k : ℕ ↦ ‖wassersteinGrad F (μSeq k)‖) atTop (𝓝 0) ∧
      Tendsto μSeq atTop (𝓝 ν) := by
  have hmem : ∀ k : ℕ, μSeq k ∈ P2Supported Ω
    | 0 => hassump.hμ₀
    | k + 1 => hstep_mem k
  have hsum' : 0 < lamm + lamp := by linarith [hassump.hsum]
  obtain ⟨hcomb, _, _, hgrad_fn⟩ := wcccp_summable_step_and_grad_on (B := 0) hsum' hassump.hF
    hseq hmem (fun k ↦ hassump.hF_nonneg (μSeq k) (hmem k)) hFp_lifted hassump.hFp_tc hassump.hFm_tc
  have hLip_seq : ∀ k : ℕ,
      ‖compLp (TSeq k) (wassersteinGrad Fp (pushforwardP2 (μSeq k) (TSeq k))) -
        wassersteinGrad Fp (μSeq k)‖ ≤ L * ‖TSeq k - idLp (μSeq k)‖ := fun k ↦ by
    have hpush_mem : pushforwardP2 (μSeq k) (TSeq k) ∈ P2Supported Ω := by
      rw [← (isWCCCPStep_iff.mp (isWCCCPSeq_apply hseq k)).2]
      exact hmem (k + 1)
    exact hassump.hFp_lip (μSeq k) (hmem k) (TSeq k) hpush_mem
  obtain ⟨hgrad_sum, hgrad_zero⟩ := hgrad_fn L hLip_seq hFp_wdiff hFm_wdiff
  refine ⟨hgrad_sum, hgrad_zero, ?_⟩
  have hcomp : IsCompact (P2Supported Ω) := isCompact_P2Supported hassump.hΩ_comp
  have hmono : Antitone (fun k : ℕ ↦ F (μSeq k)) :=
    antitone_nat_of_succ_le fun k ↦ by
      have hnn : 0 ≤ ((lamm + lamp) / 2) * ‖TSeq k - idLp (μSeq k)‖ ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      linarith [hcomb k]
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  simp only [Filter.eventually_atTop] at hnot
  push Not at hnot
  obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hfreq 0))
    fun _ prev ↦ Classical.choose (hfreq (prev + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hfreq (φ n + 1))).1
  have hφ_far : ∀ n : ℕ, ε₀ ≤ dist (μSeq (φ n)) ν := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec (hfreq 0)).2
    | succ m => exact (Classical.choose_spec (hfreq (φ m + 1))).2
  obtain ⟨μStar, hμStar_mem, ψ, hψ, hlim⟩ := hcomp.tendsto_subseq fun n ↦ hmem (φ n)
  have hlim_within : Tendsto (fun n ↦ μSeq (φ (ψ n))) atTop (𝓝[P2Supported Ω] μStar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Eventually.of_forall fun n ↦ hmem (φ (ψ n)))
  have hF_star_le : F μStar ≤ F (μSeq 0) := by
    refine le_of_forall_lt fun y hy ↦ ?_
    have hevF : ∀ᶠ μ' in 𝓝[P2Supported Ω] μStar, y < F μ' :=
      hassump.hF_lsc μStar hμStar_mem y hy
    obtain ⟨n, hn⟩ := (hlim_within.eventually hevF).exists
    exact hn.trans_le (hmono (Nat.zero_le _))
  have hgrad_star : ‖wassersteinGrad F μStar‖ = 0 := by
    have hsub_grad : Tendsto (fun n ↦ ‖wassersteinGrad F (μSeq (φ (ψ n)))‖) atTop (𝓝 0) :=
      hgrad_zero.comp (hφ_strict.comp hψ).tendsto_atTop
    have hle0 : ‖wassersteinGrad F μStar‖ ≤ 0 := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hev1 : ∀ᶠ n in atTop, ‖wassersteinGrad F (μSeq (φ (ψ n)))‖ < ε / 2 :=
        (tendsto_order.1 hsub_grad).2 (ε / 2) (half_pos hε)
      have hevG : ∀ᶠ μ' in 𝓝[P2Supported Ω] μStar,
          ‖wassersteinGrad F μStar‖ - ε / 2 < ‖wassersteinGrad F μ'‖ :=
        hassump.hgrad_lsc μStar hμStar_mem (‖wassersteinGrad F μStar‖ - ε / 2)
          (sub_lt_self _ (half_pos hε))
      have hev2 : ∀ᶠ n in atTop, ‖wassersteinGrad F μStar‖ - ε / 2 <
          ‖wassersteinGrad F (μSeq (φ (ψ n)))‖ :=
        hlim_within.eventually hevG
      obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
      have htr : ‖wassersteinGrad F μStar‖ - ε / 2 < ε / 2 := hn2.trans hn1
      linarith
    exact le_antisymm hle0 (norm_nonneg _)
  have hstar_eq_nu : μStar = ν := by
    by_contra hne
    exact not_lt_of_ge hF_star_le (hassump.hcrit_gap μStar hμStar_mem hne hgrad_star)
  rw [hstar_eq_nu, Metric.tendsto_nhds] at hlim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim ε₀ hε₀)
  exact not_lt_of_ge (hφ_far (ψ N)) (hN N le_rfl)

/-- Every Wasserstein-differentiable functional at $\mu \in \mathcal{P}_2(\mathbb{R}^d)$ is
continuous at $\mu$ with respect to $W_2$. -/
theorem IsWDifferentiableAt.continuousAt {d : ℕ} {F : P2 d → ℝ} {μ : P2 d}
    (h : IsWDifferentiableAt F μ) : ContinuousAt F μ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let g := wassersteinGrad F μ
  obtain ⟨δ, hδ, htaylor⟩ := (isWassersteinGradAt_iff.mp (wassersteinGrad_spec h)).2 1 zero_lt_one
  refine ⟨min δ (ε / (‖g‖ + 2)), lt_min hδ (div_pos hε (by positivity)), fun {η} hη ↦ ?_⟩
  rcases eq_or_ne η μ with rfl | hne
  · simp [hε]
  have hd_pos : 0 < dist μ η := dist_pos.2 hne.symm
  have hd_lt_δ : dist μ η < δ := by
    rw [dist_comm]
    exact hη.trans_le (min_le_left _ _)
  have hd_lt_ε : dist μ η < ε / (‖g‖ + 2) := by
    rw [dist_comm]
    exact hη.trans_le (min_le_right _ _)
  obtain ⟨γ, hγ⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow
    (μ : Measure (Euc d)) (η : Measure (Euc d)) (2 : ℝ)
  have hf₁ : MemLp (fun z : Euc d × Euc d ↦ (g : Euc d → Euc d) z.1) 2 γ :=
    (Lp.memLp g).comp_measurePreserving hγ.toIsCoupling.measurePreserving_fst
  have hf₂ : MemLp (fun z : Euc d × Euc d ↦ z.2 - z.1) 2 γ :=
    (η.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.toIsCoupling.measurePreserving_snd).sub
      (μ.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.toIsCoupling.measurePreserving_fst)
  let u₁ := hf₁.toLp (fun z : Euc d × Euc d ↦ (g : Euc d → Euc d) z.1)
  let u₂ := hf₂.toLp (fun z : Euc d × Euc d ↦ z.2 - z.1)
  have hinner : inner ℝ u₁ u₂ = ∫ z, ⟪(g : Euc d → Euc d) z.1, z.2 - z.1⟫ ∂γ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf₁.coeFn_toLp, hf₂.coeFn_toLp] with z hz₁ hz₂
    rw [hz₁, hz₂]
  have hu₁_norm : ‖u₁‖ = ‖g‖ := by
    have hsq : ‖u₁‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [norm_toLp_sq_eq_integral_any hf₁, norm_Lp_sq_eq_integral]
      exact hγ.toIsCoupling.integral_comp_fst
        ((Lp.aestronglyMeasurable g).norm.pow 2)
    nlinarith [norm_nonneg u₁, norm_nonneg g]
  have hu₂_norm : ‖u₂‖ = dist μ η := by
    have hsq : ‖u₂‖ ^ 2 = dist μ η ^ 2 := by
      rw [norm_toLp_sq_eq_integral_any hf₂, TauCeti.WassersteinSpace.dist_sq_eq_integral hγ]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      rw [norm_sub_rev]
    nlinarith [norm_nonneg u₂, dist_nonneg (x := μ) (y := η)]
  have hcs : |∫ z, ⟪(g : Euc d → Euc d) z.1, z.2 - z.1⟫ ∂γ| ≤ ‖g‖ * dist μ η := by
    rw [← hinner, ← hu₁_norm, ← hu₂_norm]
    exact abs_real_inner_le_norm u₁ u₂
  have hrem := htaylor η hd_lt_δ γ hγ
  rw [Real.dist_eq]
  have htri : |F η - F μ| ≤ |F η - F μ - ∫ z, ⟪(g : Euc d → Euc d) z.1, z.2 - z.1⟫ ∂γ| +
      |∫ z, ⟪(g : Euc d → Euc d) z.1, z.2 - z.1⟫ ∂γ| := by
    convert abs_add_le (F η - F μ - ∫ z, ⟪(g : Euc d → Euc d) z.1, z.2 - z.1⟫ ∂γ)
      (∫ z, ⟪(g : Euc d → Euc d) z.1, z.2 - z.1⟫ ∂γ) using 2
    ring
  have hle : |F η - F μ| ≤ (‖g‖ + 1) * dist μ η := by linarith
  have hlt1 : (‖g‖ + 1) * dist μ η < (‖g‖ + 2) * dist μ η :=
    mul_lt_mul_of_pos_right (by linarith) hd_pos
  have hlt2 : (‖g‖ + 2) * dist μ η < (‖g‖ + 2) * (ε / (‖g‖ + 2)) :=
    mul_lt_mul_of_pos_left hd_lt_ε (by positivity)
  have heq : (‖g‖ + 2) * (ε / (‖g‖ + 2)) = ε := by field_simp
  linarith

/-- Every globally Wasserstein-differentiable functional on $\mathcal{P}_2(\mathbb{R}^d)$ is
continuous in the $W_2$ metric. -/
theorem IsWDifferentiable.continuous {d : ℕ} {F : P2 d → ℝ} (h : IsWDifferentiable F) :
    Continuous F :=
  continuous_iff_continuousAt.2 fun μ ↦ (isWDifferentiable_iff.1 h μ).continuousAt

end LocalConvergence

end Papers.arxiv_2606_27767
