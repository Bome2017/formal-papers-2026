module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Pierre-Cyril
   Aubin-Frankowski, Youssef Mroueh, "Difference of Convex Programming in the Wasserstein Space
   with Applications to MMD Optimization", arXiv:2606.27767 (v2),
   https://arxiv.org/abs/2606.27767. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27767.MMDConvergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Radial MMD Local Convergence, Non-Compact Quadratic-Growth Convergence, and Witnesses

This module completes the local convergence analysis of Appendix C.5 (radial-MMD instantiation of
Assumption 1 / Proposition 11, and Proposition 12 `\label{prop:convnoncompact}` without ambient
compactness) of Clément Bonet, Pierre-Cyril Aubin-Frankowski, and Youssef Mroueh, *Difference of
Convex Programming in the Wasserstein Space with Applications to MMD Optimization*
(`arXiv:2606.27767v2`), together with concrete intended-domain non-vacuity witnesses. Source
formalization notes are documented in `Papers/arxiv_2606_27767/README.md` (`## Formalization
Notes`), with counterexamples in `Papers/arxiv_2606_27767/MMDErrata.lean`.

## Main declarations

- **Radial-MMD instantiation of Assumption 1 and Proposition 11**:
  `localInitAssumption_radial_mmd`, `prop_convcompact_radial_mmd`.
- **Non-compact local linear convergence under local quadratic growth and PL** (Proposition 12
  `\label{prop:convnoncompact}`, `appendix.tex` lines 400–422, 1409–1438):
  `ball_invariance_of_local_quad_growth`, `prop_convnoncompact`.
- **Concrete intended-domain non-vacuity witnesses**: `nonvacuous_gaussian_jordan_domain`,
  `nonvacuous_stationary_wcccp_dirac`, `nonvacuous_local_convergence_moving_wcccp`.
-/

public section

open MeasureTheory Filter Function
open scoped BigOperators ENNReal NNReal Pointwise Topology Gradient InnerProductSpace
  RealInnerProductSpace

namespace Papers.arxiv_2606_27767

section RadialCompactConvergence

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

private lemma norm_gradient_le_of_lip {d : ℕ} {V : Euc d → ℝ} {L : ℝ}
    (hV_lip : ∀ x y : Euc d, ‖∇ V x - ∇ V y‖ ≤ L * ‖x - y‖) (x : Euc d) :
    ‖∇ V x‖ ≤ ‖∇ V 0‖ + L * ‖x‖ := by
  have h := hV_lip x 0
  rw [sub_zero] at h
  linarith [norm_sub_norm_le (∇ V x) (∇ V 0)]

private lemma radial_ti_c11_lip {d : ℕ} {qp q'p q''p : ℝ → ℝ} {LipP : ℝ}
    (hqp : ∀ s : ℝ, HasDerivAt qp (q'p s) s)
    (hq'p : ∀ s : ℝ, HasDerivAt q'p (q''p s) s)
    (hop_p : ∀ z : Euc d, ‖radialHessianOp (q'p (‖z‖ ^ 2)) (q''p (‖z‖ ^ 2)) z‖ ≤ LipP) :
    ContDiff ℝ 1 (fun z : Euc d ↦ qp (‖z‖ ^ 2)) ∧
      (∀ x y : Euc d,
        ‖∇ (fun z : Euc d ↦ qp (‖z‖ ^ 2)) x - ∇ (fun z : Euc d ↦ qp (‖z‖ ^ 2)) y‖ ≤
          LipP * ‖x - y‖) := by
  let ψp : Euc d → ℝ := fun z ↦ qp (‖z‖ ^ 2)
  have hp_grad : ∀ z : Euc d, HasGradientAt ψp ((2 * q'p (‖z‖ ^ 2)) • z) z :=
    fun z ↦ hasGradientAt_radial (hqp (‖z‖ ^ 2))
  refine ⟨?_, fun x y ↦ ?_⟩
  · rw [contDiff_one_iff_fderiv]
    refine ⟨fun z ↦ (hp_grad z).differentiableAt, ?_⟩
    have hg_cont : Continuous (fun z : Euc d ↦ (2 * q'p (‖z‖ ^ 2)) • z) :=
      Differentiable.continuous fun z ↦ (hasFDerivAt_radialGrad (hq'p (‖z‖ ^ 2))).differentiableAt
    refine ((InnerProductSpace.toDual ℝ (Euc d)).continuous.comp hg_cont).congr fun z ↦ ?_
    exact ((hp_grad z).hasFDerivAt.fderiv).symm
  · change ‖∇ ψp x - ∇ ψp y‖ ≤ LipP * ‖x - y‖
    rw [(hp_grad x).gradient, (hp_grad y).gradient]
    exact lipschitz_radialGrad_of_opNorm_le hq'p hop_p x y

private lemma tiMmd_diff_setup {d : ℕ} (ν : P2 d) {ψp ψm : Euc d → ℝ} {LipP LipM : ℝ}
    (hp_cd : ContDiff ℝ 1 ψp) (hm_cd : ContDiff ℝ 1 ψm)
    (hp_even : ∀ z : Euc d, ψp (-z) = ψp z) (hm_even : ∀ z : Euc d, ψm (-z) = ψm z)
    (hLp : 0 ≤ LipP) (hLm : 0 ≤ LipM)
    (hp_lip : ∀ x y : Euc d, ‖∇ ψp x - ∇ ψp y‖ ≤ LipP * ‖x - y‖)
    (hm_lip : ∀ x y : Euc d, ‖∇ ψm x - ∇ ψm y‖ ≤ LipM * ‖x - y‖) :
    (∀ (μ : P2 d) (T : Lp (Euc d) 2 (μ : Measure (Euc d))),
        HasLiftedGradAt (tiMmdFp ψp ψm ν) μ T) ∧
      IsWDifferentiable (tiMmdFp ψp ψm ν) ∧
      IsWDifferentiable (tiMmdFm ψp ψm ν) := by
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
  have hFp_eq : tiMmdFp ψp ψm ν = fun η : P2 d ↦
      (interactionEnergyP2 ψp η + potentialEnergyP2 Vp η) +
        mmdConst (fun x y ↦ ψp (x - y) - ψm (x - y)) ν :=
    funext fun η ↦ tiMmdFp_def ψp ψm ν η
  have hFm_eq : tiMmdFm ψp ψm ν = fun η : P2 d ↦
      interactionEnergyP2 ψm η + potentialEnergyP2 Vm η :=
    funext fun η ↦ tiMmdFm_def ψp ψm ν η
  have hWp := isWDifferentiable_interactionEnergyP2 hp_cd hp_even hLp hp_lip
  have hWm := isWDifferentiable_interactionEnergyP2 hm_cd hm_even hLm hm_lip
  have hVp := isWDifferentiable_potentialEnergyP2 hVp_cd hLm hVp_lip
  have hVm := isWDifferentiable_potentialEnergyP2 hVm_cd hLp hVm_lip
  refine ⟨fun μ T ↦ ?_, isWDifferentiable_iff.2 fun η ↦ ?_, isWDifferentiable_iff.2 fun η ↦ ?_⟩
  · rw [hFp_eq]
    exact ((hasLiftedGradAt_interactionEnergyP2 hp_cd hp_even hLp hp_lip μ T).add
      (hasLiftedGradAt_potentialEnergyP2 hVp_cd hLm hVp_lip μ T)).const_add _
  · rw [hFp_eq]
    exact isWDifferentiableAt_iff.2 ⟨_, ((wassersteinGrad_spec (isWDifferentiable_iff.1 hWp η)).add
      (wassersteinGrad_spec (isWDifferentiable_iff.1 hVp η))).const_add _⟩
  · rw [hFm_eq]
    exact isWDifferentiableAt_iff.2 ⟨_, (wassersteinGrad_spec (isWDifferentiable_iff.1 hWm η)).add
      (wassersteinGrad_spec (isWDifferentiable_iff.1 hVm η))⟩

private lemma lipschitz_norm_wassersteinGrad_tiMmd {d : ℕ} (ν : P2 d)
    {ψ ψp ψm : Euc d → ℝ} {LipP LipM : ℝ}
    (hp_cd : ContDiff ℝ 1 ψp) (hm_cd : ContDiff ℝ 1 ψm)
    (hp_even : ∀ z : Euc d, ψp (-z) = ψp z) (hm_even : ∀ z : Euc d, ψm (-z) = ψm z)
    (hLp : 0 ≤ LipP) (hLm : 0 ≤ LipM)
    (hp_lip : ∀ x y : Euc d, ‖∇ ψp x - ∇ ψp y‖ ≤ LipP * ‖x - y‖)
    (hm_lip : ∀ x y : Euc d, ‖∇ ψm x - ∇ ψm y‖ ≤ LipM * ‖x - y‖)
    (hF_eq : ∀ η : P2 d, tiMmdFp ψp ψm ν η - tiMmdFm ψp ψm ν η =
      mmdHalfSq (fun x y ↦ ψ (x - y)) ν η)
    (μ₁ μ₂ : P2 d) :
    let F : P2 d → ℝ := mmdHalfSq (fun x y ↦ ψ (x - y)) ν
    |‖wassersteinGrad F μ₁‖ - ‖wassersteinGrad F μ₂‖| ≤
      Real.sqrt 10 * (LipP + LipM) * dist μ₁ μ₂ := by
  dsimp only
  let F : P2 d → ℝ := mmdHalfSq (fun x y ↦ ψ (x - y)) ν
  let Fp : P2 d → ℝ := tiMmdFp ψp ψm ν
  let Fm : P2 d → ℝ := tiMmdFm ψp ψm ν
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
  have hWp_diff := isWDifferentiable_interactionEnergyP2 hp_cd hp_even hLp hp_lip
  have hWm_diff := isWDifferentiable_interactionEnergyP2 hm_cd hm_even hLm hm_lip
  have hVp_diff := isWDifferentiable_potentialEnergyP2 hVp_cd hLm hVp_lip
  have hVm_diff := isWDifferentiable_potentialEnergyP2 hVm_cd hLp hVm_lip
  have hFp_eq : Fp = fun η : P2 d ↦
      (interactionEnergyP2 ψp η + potentialEnergyP2 Vp η) +
        mmdConst (fun x y ↦ ψp (x - y) - ψm (x - y)) ν :=
    funext fun η ↦ tiMmdFp_def ψp ψm ν η
  have hFm_eq : Fm = fun η : P2 d ↦
      interactionEnergyP2 ψm η + potentialEnergyP2 Vm η :=
    funext fun η ↦ tiMmdFm_def ψp ψm ν η
  have hF_fun : F = fun η : P2 d ↦ Fp η - Fm η := funext fun η ↦ (hF_eq η).symm
  let gVec : P2 d → Euc d → Euc d := fun η x ↦
    (interactionGradVec ψp η x + ∇ Vp x) - (interactionGradVec ψm η x + ∇ Vm x)
  have hgVec_ae : ∀ η : P2 d,
      (wassersteinGrad F η : Euc d → Euc d) =ᵐ[(η : Measure (Euc d))] gVec η := fun η ↦ by
    have hsum_p : IsWDifferentiableAt
        (fun ξ : P2 d ↦ interactionEnergyP2 ψp ξ + potentialEnergyP2 Vp ξ) η :=
      isWDifferentiableAt_iff.2 ⟨_, (wassersteinGrad_spec (isWDifferentiable_iff.1 hWp_diff η)).add
        (wassersteinGrad_spec (isWDifferentiable_iff.1 hVp_diff η))⟩
    have hFp_d : IsWDifferentiableAt Fp η := by
      rw [hFp_eq]; exact isWDifferentiableAt_iff.2 ⟨_, (wassersteinGrad_spec hsum_p).const_add _⟩
    have hFm_d : IsWDifferentiableAt Fm η := by
      rw [hFm_eq]
      exact isWDifferentiableAt_iff.2 ⟨_,
        (wassersteinGrad_spec (isWDifferentiable_iff.1 hWm_diff η)).add
          (wassersteinGrad_spec (isWDifferentiable_iff.1 hVm_diff η))⟩
    have hFp_g : wassersteinGrad Fp η =
        wassersteinGrad (interactionEnergyP2 ψp) η + wassersteinGrad (potentialEnergyP2 Vp) η := by
      rw [hFp_eq, wassersteinGrad_const_add _ hsum_p,
        wassersteinGrad_add (isWDifferentiable_iff.1 hWp_diff η)
          (isWDifferentiable_iff.1 hVp_diff η)]
    have hFm_g : wassersteinGrad Fm η =
        wassersteinGrad (interactionEnergyP2 ψm) η + wassersteinGrad (potentialEnergyP2 Vm) η := by
      rw [hFm_eq, wassersteinGrad_add (isWDifferentiable_iff.1 hWm_diff η)
        (isWDifferentiable_iff.1 hVm_diff η)]
    have hF_g : wassersteinGrad F η = wassersteinGrad Fp η - wassersteinGrad Fm η := by
      rw [hF_fun]; exact wassersteinGrad_sub hFp_d hFm_d
    rw [hF_g, hFp_g, hFm_g]
    filter_upwards [Lp.coeFn_sub
        (wassersteinGrad (interactionEnergyP2 ψp) η + wassersteinGrad (potentialEnergyP2 Vp) η)
        (wassersteinGrad (interactionEnergyP2 ψm) η + wassersteinGrad (potentialEnergyP2 Vm) η),
      Lp.coeFn_add (wassersteinGrad (interactionEnergyP2 ψp) η)
        (wassersteinGrad (potentialEnergyP2 Vp) η),
      Lp.coeFn_add (wassersteinGrad (interactionEnergyP2 ψm) η)
        (wassersteinGrad (potentialEnergyP2 Vm) η),
      wassersteinGrad_interactionEnergyP2_ae_eq hp_cd hp_even hLp hp_lip η,
      wassersteinGrad_potentialEnergyP2_ae_eq hVp_cd hLm hVp_lip η,
      wassersteinGrad_interactionEnergyP2_ae_eq hm_cd hm_even hLm hm_lip η,
      wassersteinGrad_potentialEnergyP2_ae_eq hVm_cd hLp hVm_lip η]
      with x hsub hp_add hm_add hwp hvp hwm hvm
    rw [hsub, Pi.sub_apply, hp_add, hm_add, Pi.add_apply, Pi.add_apply, hwp, hvp, hwm, hvm]
  have hgVec_mem : ∀ η : P2 d, MemLp (gVec η) 2 (η : Measure (Euc d)) := fun η ↦
    (Lp.memLp (wassersteinGrad F η)).ae_eq (hgVec_ae η)
  obtain ⟨γ, hγ⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow
    (μ₁ : Measure (Euc d)) (μ₂ : Measure (Euc d)) (2 : ℝ)
  have : IsProbabilityMeasure γ := ⟨by
    have hm := hγ.toIsCoupling.measurePreserving_fst.measure_preimage
      MeasurableSet.univ.nullMeasurableSet
    simpa using hm⟩
  have hf₁ : MemLp (fun z : Euc d × Euc d ↦ gVec μ₁ z.1) 2 γ :=
    (hgVec_mem μ₁).comp_measurePreserving hγ.toIsCoupling.measurePreserving_fst
  have hf₂ : MemLp (fun z : Euc d × Euc d ↦ gVec μ₂ z.2) 2 γ :=
    (hgVec_mem μ₂).comp_measurePreserving hγ.toIsCoupling.measurePreserving_snd
  let u₁ := hf₁.toLp (fun z : Euc d × Euc d ↦ gVec μ₁ z.1)
  let u₂ := hf₂.toLp (fun z : Euc d × Euc d ↦ gVec μ₂ z.2)
  have hu₁_norm : ‖u₁‖ = ‖wassersteinGrad F μ₁‖ := by
    have hmeas₁ : AEStronglyMeasurable (fun x : Euc d ↦ ‖gVec μ₁ x‖ ^ 2)
        (μ₁ : Measure (Euc d)) := (hgVec_mem μ₁).aestronglyMeasurable.norm.pow 2
    have hsq : ‖u₁‖ ^ 2 = ‖wassersteinGrad F μ₁‖ ^ 2 := by
      rw [norm_toLp_sq_eq_integral_any hf₁, norm_Lp_sq_eq_integral,
        hγ.toIsCoupling.integral_comp_fst hmeas₁]
      refine integral_congr_ae ?_
      filter_upwards [hgVec_ae μ₁] with x hx
      rw [hx]
    nlinarith [norm_nonneg u₁, norm_nonneg (wassersteinGrad F μ₁)]
  have hu₂_norm : ‖u₂‖ = ‖wassersteinGrad F μ₂‖ := by
    have hmeas₂ : AEStronglyMeasurable (fun x : Euc d ↦ ‖gVec μ₂ x‖ ^ 2)
        (μ₂ : Measure (Euc d)) := (hgVec_mem μ₂).aestronglyMeasurable.norm.pow 2
    have hsq : ‖u₂‖ ^ 2 = ‖wassersteinGrad F μ₂‖ ^ 2 := by
      rw [norm_toLp_sq_eq_integral_any hf₂, norm_Lp_sq_eq_integral,
        hγ.toIsCoupling.integral_comp_snd hmeas₂]
      refine integral_congr_ae ?_
      filter_upwards [hgVec_ae μ₂] with x hx
      rw [hx]
    nlinarith [norm_nonneg u₂, norm_nonneg (wassersteinGrad F μ₂)]
  have hsub_memLp : MemLp (fun w : Euc d × Euc d ↦ w.1 - w.2) 2 γ :=
    (μ₁.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.toIsCoupling.measurePreserving_fst).sub
      (μ₂.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.toIsCoupling.measurePreserving_snd)
  have hint_norm_le : ∫ w : Euc d × Euc d, ‖w.1 - w.2‖ ∂γ ≤ dist μ₁ μ₂ := by
    have h1 : MemLp (fun _ : Euc d × Euc d ↦ (1 : ℝ)) 2 γ := memLp_const (1 : ℝ)
    have h2 : MemLp (fun w : Euc d × Euc d ↦ ‖w.1 - w.2‖) 2 γ := hsub_memLp.norm
    let oLp := h1.toLp (fun _ : Euc d × Euc d ↦ (1 : ℝ))
    let dLp := h2.toLp (fun w : Euc d × Euc d ↦ ‖w.1 - w.2‖)
    have hinner : inner ℝ oLp dLp = ∫ w, ‖w.1 - w.2‖ ∂γ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with w hw1 hw2
      dsimp only [oLp, dLp]
      rw [hw1, hw2]
      simp
    have ho : ‖oLp‖ = 1 := by
      have hsq : ‖oLp‖ ^ 2 = 1 := by
        rw [norm_toLp_sq_eq_integral_any h1]
        simp [MeasureTheory.integral_const, probReal_univ]
      nlinarith [norm_nonneg oLp]
    have hd_norm : ‖dLp‖ = dist μ₁ μ₂ := by
      have hsq : ‖dLp‖ ^ 2 = dist μ₁ μ₂ ^ 2 := by
        rw [norm_toLp_sq_eq_integral_any h2, TauCeti.WassersteinSpace.dist_sq_eq_integral hγ]
        simp
      nlinarith [norm_nonneg dLp, dist_nonneg (x := μ₁) (y := μ₂)]
    have hcs := abs_real_inner_le_norm oLp dLp
    rw [hinner, ho, hd_norm, one_mul] at hcs
    exact (le_abs_self _).trans hcs
  have hint_diff : ∀ (W : Euc d → ℝ) (LW : ℝ), ContDiff ℝ 1 W → 0 ≤ LW →
      (∀ x y : Euc d, ‖∇ W x - ∇ W y‖ ≤ LW * ‖x - y‖) →
      ∀ x₁ x₂ : Euc d,
        ‖interactionGradVec W μ₁ x₁ - interactionGradVec W μ₂ x₂‖ ≤
          LW * (‖x₁ - x₂‖ + dist μ₁ μ₂) := by
    intro W LW hW_cd hLW hW_lip x₁ x₂
    have hint_η : ∀ (η : P2 d) (x : Euc d),
        Integrable (fun y : Euc d ↦ ∇ W (x - y)) (η : Measure (Euc d)) := fun η x ↦ by
      have hdom : Integrable (fun y : Euc d ↦ (‖∇ W 0‖ + LW * ‖x‖) + LW * ‖y‖)
          (η : Measure (Euc d)) :=
        (integrable_const _).add
          (((η.hasFiniteMoment.memLp_id).integrable one_le_two).norm.const_mul LW)
      have hcont : Continuous (fun y : Euc d ↦ ∇ W (x - y)) :=
        (hW_cd.continuous_gradient one_ne_zero).comp (continuous_const.sub continuous_id)
      refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun y ↦ ?_)
      have h1 := norm_gradient_le_of_lip hW_lip (x - y)
      have h2 := norm_sub_le x y
      nlinarith
    have hi₁ : Integrable (fun w : Euc d × Euc d ↦ ∇ W (x₁ - w.1)) γ :=
      hγ.toIsCoupling.integrable_comp_fst (hint_η μ₁ x₁)
    have hi₂ : Integrable (fun w : Euc d × Euc d ↦ ∇ W (x₂ - w.2)) γ :=
      hγ.toIsCoupling.integrable_comp_snd (hint_η μ₂ x₂)
    have heq : interactionGradVec W μ₁ x₁ - interactionGradVec W μ₂ x₂ =
        ∫ w : Euc d × Euc d, (∇ W (x₁ - w.1) - ∇ W (x₂ - w.2)) ∂γ := by
      rw [interactionGradVec_def, interactionGradVec_def,
        ← hγ.toIsCoupling.integral_comp_fst (hint_η μ₁ x₁).aestronglyMeasurable,
        ← hγ.toIsCoupling.integral_comp_snd (hint_η μ₂ x₂).aestronglyMeasurable,
        ← integral_sub hi₁ hi₂]
    have hdom_w : Integrable (fun w : Euc d × Euc d ↦ LW * (‖x₁ - x₂‖ + ‖w.1 - w.2‖)) γ :=
      ((integrable_const ‖x₁ - x₂‖).add (hsub_memLp.norm.integrable one_le_two)).const_mul LW
    rw [heq]
    calc ‖∫ w : Euc d × Euc d, (∇ W (x₁ - w.1) - ∇ W (x₂ - w.2)) ∂γ‖
        ≤ ∫ w : Euc d × Euc d, ‖∇ W (x₁ - w.1) - ∇ W (x₂ - w.2)‖ ∂γ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w : Euc d × Euc d, LW * (‖x₁ - x₂‖ + ‖w.1 - w.2‖) ∂γ :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hdom_w (.of_forall fun w ↦ by
            refine (hW_lip (x₁ - w.1) (x₂ - w.2)).trans (mul_le_mul_of_nonneg_left ?_ hLW)
            have hrew : (x₁ - w.1) - (x₂ - w.2) = (x₁ - x₂) - (w.1 - w.2) := by abel
            rw [hrew]
            exact norm_sub_le _ _)
      _ = LW * (‖x₁ - x₂‖ + ∫ w : Euc d × Euc d, ‖w.1 - w.2‖ ∂γ) := by
          rw [integral_const_mul, integral_add (integrable_const _)
            (hsub_memLp.norm.integrable one_le_two),
            MeasureTheory.integral_const, probReal_univ, one_smul]
      _ ≤ LW * (‖x₁ - x₂‖ + dist μ₁ μ₂) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hint_norm_le _) hLW
  have hpt_g : ∀ z : Euc d × Euc d,
      ‖gVec μ₁ z.1 - gVec μ₂ z.2‖ ≤ (LipP + LipM) * (2 * ‖z.1 - z.2‖ + dist μ₁ μ₂) := fun z ↦ by
    have hrew : gVec μ₁ z.1 - gVec μ₂ z.2 =
        ((interactionGradVec ψp μ₁ z.1 - interactionGradVec ψp μ₂ z.2) +
          (∇ Vp z.1 - ∇ Vp z.2)) -
        ((interactionGradVec ψm μ₁ z.1 - interactionGradVec ψm μ₂ z.2) +
          (∇ Vm z.1 - ∇ Vm z.2)) := by
      dsimp only [gVec]; abel
    rw [hrew]
    have h1 := hint_diff ψp LipP hp_cd hLp hp_lip z.1 z.2
    have h2 := hVp_lip z.1 z.2
    have h3 := hint_diff ψm LipM hm_cd hLm hm_lip z.1 z.2
    have h4 := hVm_lip z.1 z.2
    have ht1 := norm_sub_le
      ((interactionGradVec ψp μ₁ z.1 - interactionGradVec ψp μ₂ z.2) + (∇ Vp z.1 - ∇ Vp z.2))
      ((interactionGradVec ψm μ₁ z.1 - interactionGradVec ψm μ₂ z.2) + (∇ Vm z.1 - ∇ Vm z.2))
    have ht2 := norm_add_le
      (interactionGradVec ψp μ₁ z.1 - interactionGradVec ψp μ₂ z.2) (∇ Vp z.1 - ∇ Vp z.2)
    have ht3 := norm_add_le
      (interactionGradVec ψm μ₁ z.1 - interactionGradVec ψm μ₂ z.2) (∇ Vm z.1 - ∇ Vm z.2)
    linarith
  have hsq_u : ‖u₁ - u₂‖ ^ 2 ≤ (Real.sqrt 10 * (LipP + LipM) * dist μ₁ μ₂) ^ 2 := by
    rw [norm_Lp_sq_eq_integral_any]
    have hint_lhs : Integrable (fun z : Euc d × Euc d ↦ ‖(u₁ - u₂ : Lp (Euc d) 2 γ) z‖ ^ 2) γ :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (u₁ - u₂))).mp
        (Lp.memLp (u₁ - u₂))
    have hsq_sub : Integrable (fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ 2) γ :=
      (memLp_two_iff_integrable_sq_norm hsub_memLp.aestronglyMeasurable).mp hsub_memLp
    have hint_rhs : Integrable (fun z : Euc d × Euc d ↦
        (LipP + LipM) ^ 2 * (8 * ‖z.1 - z.2‖ ^ 2 + 2 * dist μ₁ μ₂ ^ 2)) γ :=
      ((hsq_sub.const_mul 8).add (integrable_const _)).const_mul _
    calc ∫ z, ‖(u₁ - u₂ : Lp (Euc d) 2 γ) z‖ ^ 2 ∂γ
        ≤ ∫ z, (LipP + LipM) ^ 2 * (8 * ‖z.1 - z.2‖ ^ 2 + 2 * dist μ₁ μ₂ ^ 2) ∂γ := by
          refine integral_mono_ae hint_lhs hint_rhs ?_
          filter_upwards [Lp.coeFn_sub u₁ u₂, hf₁.coeFn_toLp, hf₂.coeFn_toLp]
            with z hsub hz₁ hz₂
          rw [hsub, Pi.sub_apply, hz₁, hz₂]
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (hpt_g z) 2
          have h2 : (2 * ‖z.1 - z.2‖ + dist μ₁ μ₂) ^ 2 ≤
              8 * ‖z.1 - z.2‖ ^ 2 + 2 * dist μ₁ μ₂ ^ 2 := by
            nlinarith [sq_nonneg (2 * ‖z.1 - z.2‖ - dist μ₁ μ₂)]
          calc ‖gVec μ₁ z.1 - gVec μ₂ z.2‖ ^ 2
              ≤ ((LipP + LipM) * (2 * ‖z.1 - z.2‖ + dist μ₁ μ₂)) ^ 2 := h1
            _ = (LipP + LipM) ^ 2 * (2 * ‖z.1 - z.2‖ + dist μ₁ μ₂) ^ 2 := by ring
            _ ≤ (LipP + LipM) ^ 2 * (8 * ‖z.1 - z.2‖ ^ 2 + 2 * dist μ₁ μ₂ ^ 2) :=
                mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = (LipP + LipM) ^ 2 * (8 * (∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) + 2 * dist μ₁ μ₂ ^ 2) := by
          rw [integral_const_mul, integral_add (hsq_sub.const_mul 8) (integrable_const _),
            integral_const_mul, MeasureTheory.integral_const, probReal_univ, one_smul]
      _ = (Real.sqrt 10 * (LipP + LipM) * dist μ₁ μ₂) ^ 2 := by
          rw [← TauCeti.WassersteinSpace.dist_sq_eq_integral hγ, mul_pow, mul_pow,
            Real.sq_sqrt (by norm_num)]
          ring
  have hnn : 0 ≤ Real.sqrt 10 * (LipP + LipM) * dist μ₁ μ₂ := by positivity
  have hu_le : ‖u₁ - u₂‖ ≤ Real.sqrt 10 * (LipP + LipM) * dist μ₁ μ₂ := by
    nlinarith [norm_nonneg (u₁ - u₂)]
  rw [← hu₁_norm, ← hu₂_norm]
  exact (abs_norm_sub_norm_le u₁ u₂).trans hu_le

/-- Instantiation of Assumption 1 (`LocalInitAssumption`) for a positive-semidefinite radial MMD
kernel $k(x, y) = q(\|x - y\|_2^2)$ with $C^2$ radial DC decomposition $q = q_+ - q_-$ on a
compact convex domain $\Omega \subseteq \mathbb{R}^d$. -/
theorem localInitAssumption_radial_mmd {d : ℕ} {Ω : Set (Euc d)}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    {ν μ₀ : P2 d} (hν : ν ∈ P2Supported Ω) (hμ₀ : μ₀ ∈ P2Supported Ω)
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
    (hk_psd : Matrix.PosSemidef (fun x y : Euc d ↦ q (‖x - y‖ ^ 2)))
    (hcrit_gap : ∀ μ ∈ P2Supported Ω, μ ≠ ν →
      ‖wassersteinGrad (mmdHalfSq (fun x y ↦ q (‖x - y‖ ^ 2)) ν) μ‖ = 0 →
      mmdHalfSq (fun x y ↦ q (‖x - y‖ ^ 2)) ν μ₀ <
        mmdHalfSq (fun x y ↦ q (‖x - y‖ ^ 2)) ν μ) :
    LocalInitAssumption Ω ν (mmdHalfSq (fun x y ↦ q (‖x - y‖ ^ 2)) ν)
      (tiMmdFp (fun z ↦ qp (‖z‖ ^ 2)) (fun z ↦ qm (‖z‖ ^ 2)) ν)
      (tiMmdFm (fun z ↦ qp (‖z‖ ^ 2)) (fun z ↦ qm (‖z‖ ^ 2)) ν)
      (radialLowerEigOn q'p q''p I) (radialLowerEigOn q'm q''m I)
      (Real.sqrt 2 * LipP + LipM) μ₀ := by
  let ψ : Euc d → ℝ := fun z ↦ q (‖z‖ ^ 2)
  let ψp : Euc d → ℝ := fun z ↦ qp (‖z‖ ^ 2)
  let ψm : Euc d → ℝ := fun z ↦ qm (‖z‖ ^ 2)
  obtain ⟨hp_cd, hp_lip⟩ := radial_ti_c11_lip hqp hq'p hop_p
  obtain ⟨hm_cd, hm_lip⟩ := radial_ti_c11_lip hqm hq'm hop_m
  obtain ⟨hdecomp_mmd, hFp_tc, hFm_tc⟩ := pro_StrongConvexMMD hΩ_conv hν
    hq hqp hq'p hqm hq'm hΩ_sub hlamp_nn hlamm_nn hbdd_lop hbdd_lom hLp hLm hop_p hop_m
  obtain ⟨_, hFp_wdiff, hFm_wdiff⟩ := tiMmd_diff_setup ν hp_cd hm_cd
    (fun _ ↦ by simp) (fun _ ↦ by simp) hLp hLm hp_lip hm_lip
  have hF_wdiff : IsWDifferentiable (mmdHalfSq (fun x y ↦ q (‖x - y‖ ^ 2)) ν) := by
    have hfun : mmdHalfSq (fun x y ↦ q (‖x - y‖ ^ 2)) ν =
        fun η : P2 d ↦ tiMmdFp ψp ψm ν η - tiMmdFm ψp ψm ν η :=
      funext fun η ↦ (hdecomp_mmd η).symm
    rw [hfun, isWDifferentiable_iff]
    intro η
    exact isWDifferentiableAt_iff.2
      ⟨_, (wassersteinGrad_spec (isWDifferentiable_iff.1 hFp_wdiff η)).sub
        (wassersteinGrad_spec (isWDifferentiable_iff.1 hFm_wdiff η))⟩
  have hψ_cont : Continuous ψ := by
    have heq : ψ = fun z : Euc d ↦ ψp z - ψm z := funext fun z ↦ hq (‖z‖ ^ 2)
    rw [heq]; exact hp_cd.continuous.sub hm_cd.continuous
  have hk_cont : Continuous (uncurry fun x y : Euc d ↦ q (‖x - y‖ ^ 2)) :=
    hψ_cont.comp (continuous_fst.sub continuous_snd)
  have hfeat_int : ∀ η : P2 d, Integrable hk_psd.kolmogorovFeature (η : Measure (Euc d)) :=
    fun η ↦ by
      refine Integrable.of_bound (hk_psd.continuous_kolmogorovFeature hk_cont).aestronglyMeasurable
        (Real.sqrt (max (q 0) 0)) (.of_forall fun x ↦ ?_)
      have hsq : ‖hk_psd.kolmogorovFeature x‖ ^ 2 = q 0 := by
        rw [← real_inner_self_eq_norm_sq, Matrix.PosSemidef.inner_kolmogorovFeature]
        simp
      have hle : ‖hk_psd.kolmogorovFeature x‖ ^ 2 ≤ (Real.sqrt (max (q 0) 0)) ^ 2 := by
        rw [hsq, Real.sq_sqrt (le_max_right _ _)]
        exact le_max_left _ _
      nlinarith [norm_nonneg (hk_psd.kolmogorovFeature x), Real.sqrt_nonneg (max (q 0) 0)]
  have hψ_quad : ∃ C : ℝ, ∀ z : Euc d, |ψ z| ≤ C * (1 + ‖z‖ ^ 2) := by
    have hp_diff := hp_cd.differentiable one_ne_zero
    have hm_diff := hm_cd.differentiable one_ne_zero
    have hψ_diff : Differentiable ℝ ψ := by
      have heq : ψ = fun z : Euc d ↦ ψp z - ψm z := funext fun z ↦ hq (‖z‖ ^ 2)
      rw [heq]; exact hp_diff.sub hm_diff
    have hψ_lip : ∀ x y : Euc d, ‖∇ ψ x - ∇ ψ y‖ ≤ (LipP + LipM) * ‖x - y‖ := fun x y ↦ by
      have hg : ∀ z : Euc d, ∇ ψ z = ∇ ψp z - ∇ ψm z := fun z ↦ by
        refine HasGradientAt.gradient ?_
        have heq : ψ = fun w : Euc d ↦ ψp w - ψm w := funext fun w ↦ hq (‖w‖ ^ 2)
        rw [heq, hasGradientAt_iff_hasFDerivAt, map_sub]
        exact (hp_diff z).hasGradientAt.hasFDerivAt.sub (hm_diff z).hasGradientAt.hasFDerivAt
      rw [hg x, hg y, show (∇ ψp x - ∇ ψm x) - (∇ ψp y - ∇ ψm y) =
        (∇ ψp x - ∇ ψp y) - (∇ ψm x - ∇ ψm y) by abel]
      have h1 := norm_sub_le (∇ ψp x - ∇ ψp y) (∇ ψm x - ∇ ψm y)
      linarith [hp_lip x y, hm_lip x y]
    let C₀ := |ψ 0| + ‖∇ ψ 0‖ + (LipP + LipM) / 2
    refine ⟨C₀, fun z ↦ ?_⟩
    have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s • z) z t := fun t ↦ by
      simpa using (hasDerivAt_id t).smul_const z
    have hψ_t : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ψ (s • z)) ⟪∇ ψ (t • z), z⟫ t := fun t ↦ by
      have hc := (hψ_diff (t • z)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hline t)
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_comm] using hc
    let r : ℝ → ℝ := fun s ↦ ψ (s • z) - ψ 0 - s * ⟪∇ ψ 0, z⟫
    have hr_d : ∀ t : ℝ, HasDerivAt r ⟪∇ ψ (t • z) - ∇ ψ 0, z⟫ t := fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪∇ ψ 0, z⟫) ⟪∇ ψ 0, z⟫ t := by
        simpa using (hasDerivAt_id t).mul_const ⟪∇ ψ 0, z⟫
      convert ((hψ_t t).sub_const (ψ 0)).sub hlin using 1
      rw [inner_sub_left]
    have hquad_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ((LipP + LipM) / 2) * ‖z‖ ^ 2 * s ^ 2)
        ((LipP + LipM) * ‖z‖ ^ 2 * t) t := fun t ↦ by
      convert (hasDerivAt_pow 2 t).const_mul (((LipP + LipM) / 2) * ‖z‖ ^ 2) using 1
      ring
    have hbd : ∀ t : ℝ, 0 ≤ t →
        |⟪∇ ψ (t • z) - ∇ ψ 0, z⟫| ≤ (LipP + LipM) * ‖z‖ ^ 2 * t := fun t ht ↦ by
      have hcs := abs_real_inner_le_norm (∇ ψ (t • z) - ∇ ψ 0) z
      have hl := hψ_lip (t • z) 0
      rw [sub_zero, norm_smul, Real.norm_of_nonneg ht] at hl
      calc |⟪∇ ψ (t • z) - ∇ ψ 0, z⟫| ≤ ‖∇ ψ (t • z) - ∇ ψ 0‖ * ‖z‖ := hcs
        _ ≤ ((LipP + LipM) * (t * ‖z‖)) * ‖z‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg z)
        _ = (LipP + LipM) * ‖z‖ ^ 2 * t := by ring
    have hr_cont : ContinuousOn r (Set.Icc 0 1) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hr_d t).continuousAt).continuousOn
    have hq_cont : ContinuousOn (fun s : ℝ ↦ ((LipP + LipM) / 2) * ‖z‖ ^ 2 * s ^ 2)
        (Set.Icc 0 1) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hquad_d t).continuousAt).continuousOn
    have hup := image_le_of_deriv_right_le_deriv_boundary hr_cont
      (fun t _ ↦ (hr_d t).hasDerivWithinAt) (by simp [r]) hq_cont
      (fun t _ ↦ (hquad_d t).hasDerivWithinAt) (fun t ht ↦ (abs_le.mp (hbd t ht.1)).2)
      (Set.right_mem_Icc.2 zero_le_one)
    have hlo := image_le_of_deriv_right_le_deriv_boundary hr_cont.neg
      (fun t _ ↦ (hr_d t).neg.hasDerivWithinAt) (by simp [r]) hq_cont
      (fun t _ ↦ (hquad_d t).hasDerivWithinAt) (fun t ht ↦ by linarith [(abs_le.mp (hbd t ht.1)).1])
      (Set.right_mem_Icc.2 zero_le_one)
    dsimp only [r] at hup hlo
    simp only [Pi.neg_apply, one_smul, one_mul, one_pow, mul_one] at hup hlo
    have hcs0 := abs_real_inner_le_norm (∇ ψ 0) z
    have hz1 : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z]
    have htri1 : |ψ z| ≤ |ψ 0| + |⟪∇ ψ 0, z⟫| + |ψ z - ψ 0 - ⟪∇ ψ 0, z⟫| := by
      have h1 := abs_add_le (ψ 0 + ⟪∇ ψ 0, z⟫) (ψ z - ψ 0 - ⟪∇ ψ 0, z⟫)
      have h2 := abs_add_le (ψ 0) (⟪∇ ψ 0, z⟫)
      have hrew : (ψ 0 + ⟪∇ ψ 0, z⟫) + (ψ z - ψ 0 - ⟪∇ ψ 0, z⟫) = ψ z := by ring
      rw [hrew] at h1
      linarith
    have hr_abs : |ψ z - ψ 0 - ⟪∇ ψ 0, z⟫| ≤ ((LipP + LipM) / 2) * ‖z‖ ^ 2 :=
      abs_le.2 ⟨by linarith, hup⟩
    have hm1 : ‖∇ ψ 0‖ * ‖z‖ ≤ ‖∇ ψ 0‖ * (1 + ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hz1 (norm_nonneg _)
    have hm2 : ((LipP + LipM) / 2) * ‖z‖ ^ 2 ≤ ((LipP + LipM) / 2) * (1 + ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖z‖]) (by positivity)
    have hm3 : |ψ 0| ≤ |ψ 0| * (1 + ‖z‖ ^ 2) :=
      le_mul_of_one_le_right (abs_nonneg _) (by linarith [sq_nonneg ‖z‖])
    dsimp only [C₀]
    nlinarith
  obtain ⟨C₀, hC₀⟩ := hψ_quad
  have hF_nonneg : ∀ μ ∈ P2Supported Ω,
      0 ≤ mmdHalfSq (fun x y ↦ q (‖x - y‖ ^ 2)) ν μ := fun μ _ ↦
    mmdHalfSq_nonneg hk_psd ν μ (hfeat_int μ) (hfeat_int ν)
      (integrable_prod_of_quad_growth_P2 μ ν hψ_cont.measurable hC₀)
  have hF_nu : mmdHalfSq (fun x y ↦ q (‖x - y‖ ^ 2)) ν ν = 0 := by
    rw [mmdHalfSq_eq_double_integral_sub (fun x y ↦ congrArg q (by rw [norm_sub_rev])) ν ν
      (integrable_prod_of_quad_growth_P2 ν ν hψ_cont.measurable hC₀)]
    ring
  have hgrad_cont : Continuous (fun μ : P2 d ↦
      ‖wassersteinGrad (mmdHalfSq (fun x y ↦ q (‖x - y‖ ^ 2)) ν) μ‖) := by
    rw [continuous_iff_continuousAt]
    intro μ
    rw [Metric.continuousAt_iff]
    intro ε hε
    let K := Real.sqrt 10 * (LipP + LipM) + 1
    have hK_pos : 0 < K := by dsimp only [K]; positivity
    refine ⟨ε / K, div_pos hε hK_pos, fun {η} hη ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hlip := lipschitz_norm_wassersteinGrad_tiMmd (ψ := ψ) ν hp_cd hm_cd
      (fun _ ↦ by simp) (fun _ ↦ by simp) hLp hLm hp_lip hm_lip hdecomp_mmd μ η
    rw [dist_comm] at hlip
    calc |‖wassersteinGrad (mmdHalfSq (fun x y ↦ q (‖x - y‖ ^ 2)) ν) μ‖ -
            ‖wassersteinGrad (mmdHalfSq (fun x y ↦ q (‖x - y‖ ^ 2)) ν) η‖|
        ≤ Real.sqrt 10 * (LipP + LipM) * dist η μ := hlip
      _ ≤ K * dist η μ := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) dist_nonneg
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hη hK_pos
      _ = ε := by field_simp
  exact
    { hΩ_comp := hΩ_comp
      hΩ_conv := hΩ_conv
      hν := hν
      hμ₀ := hμ₀
      hF := fun μ ↦ (hdecomp_mmd μ).symm
      hF_nonneg := hF_nonneg
      hF_nu := hF_nu
      hlamp := hlamp_nn
      hlamm := hlamm_nn
      hsum := hlam_sum
      hFp_tc := hFp_tc
      hFm_tc := hFm_tc
      hL := by positivity
      hFp_lip := fun μ _ T _ ↦ pro_LipschitzProjection ν μ hp_cd hm_cd (fun _ ↦ by simp)
        hLp hLm hp_lip hm_lip T
      hF_lsc := hF_wdiff.continuous.lowerSemicontinuous.lowerSemicontinuousOn _
      hgrad_lsc := hgrad_cont.lowerSemicontinuous.lowerSemicontinuousOn _
      hcrit_gap := hcrit_gap }

/-- **Corollary to Proposition 11 (`\label{prop:convcompact}` — Local Convergence of WCCCP for
Radial MMD Kernels)**: on a compact convex subset $\Omega \subseteq \mathbb{R}^d$, for any
positive-semidefinite radial kernel $k(x, y) = q(\|x - y\|_2^2)$ satisfying the $C^2$ DC
conditions of Proposition 10 (`prop_cv_mmd_radial_kernels`) and the critical-value gap condition
$\mathcal{F}(\mu_0) < \mathcal{F}(\mu)$ for all critical points
$\mu \in \mathcal{P}_2(\Omega) \setminus \{\nu\}$, any WCCCP iterate sequence remaining in
$\mathcal{P}_2(\Omega)$ converges to $\nu$ in $(\mathcal{P}_2(\mathbb{R}^d), W_2)$. -/
theorem prop_convcompact_radial_mmd {d : ℕ} {Ω : Set (Euc d)}
    (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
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
    (hk_psd : Matrix.PosSemidef (fun x y : Euc d ↦ q (‖x - y‖ ^ 2)))
    {μSeq : ℕ → P2 d} {TSeq : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))}
    (hseq : IsWCCCPSeq (tiMmdFp (fun z ↦ qp (‖z‖ ^ 2)) (fun z ↦ qm (‖z‖ ^ 2)) ν)
      (tiMmdFm (fun z ↦ qp (‖z‖ ^ 2)) (fun z ↦ qm (‖z‖ ^ 2)) ν) μSeq TSeq)
    (hmem : ∀ k : ℕ, μSeq k ∈ P2Supported Ω)
    (hcrit_gap : ∀ μ ∈ P2Supported Ω, μ ≠ ν →
      ‖wassersteinGrad (mmdHalfSq (fun x y ↦ q (‖x - y‖ ^ 2)) ν) μ‖ = 0 →
      mmdHalfSq (fun x y ↦ q (‖x - y‖ ^ 2)) ν (μSeq 0) <
        mmdHalfSq (fun x y ↦ q (‖x - y‖ ^ 2)) ν μ) :
    Tendsto μSeq atTop (𝓝 ν) := by
  obtain ⟨hp_cd, hp_lip⟩ := radial_ti_c11_lip hqp hq'p hop_p
  obtain ⟨hm_cd, hm_lip⟩ := radial_ti_c11_lip hqm hq'm hop_m
  obtain ⟨hFp_lift, hFp_wd, hFm_wd⟩ := tiMmd_diff_setup ν hp_cd hm_cd
    (fun _ ↦ by simp) (fun _ ↦ by simp) hLp hLm hp_lip hm_lip
  have hassump := localInitAssumption_radial_mmd hΩ_comp hΩ_conv hν (hmem 0) hq hqp hq'p hqm hq'm
    hΩ_sub hlamp_nn hlamm_nn hlam_sum hbdd_lop hbdd_lom hLp hLm hop_p hop_m hk_psd hcrit_gap
  exact (prop_convcompact hassump hseq (fun k ↦ hmem (k + 1)) (fun k ↦ hFp_lift (μSeq k) (TSeq k))
    (fun k ↦ isWDifferentiable_iff.1 hFp_wd (μSeq k))
    (fun k ↦ isWDifferentiable_iff.1 hFm_wd (μSeq k))).2.2

end RadialCompactConvergence

section NoncompactLocalConvergence

/-- **Strict interior ball invariance under local quadratic growth** (`appendix.tex`, lines
1411–1426): if $\mathcal{F}(\mu) \ge c W_2^2(\mu, \nu)$ on $B_r(\nu) = \{\mu : W_2(\mu, \nu) \le
r\}$
with $c > 0$, $\mathcal{F}(\mu_0) < c r^2$, and $\mathcal{F}(\mu_k) \le \mathcal{F}(\mu_0)$, then
any iterate $\mu_k \in B_r(\nu)$ satisfies the strict inequality $W_2^2(\mu_k, \nu) < r^2$
(hence $W_2(\mu_k, \nu) < r$). -/
theorem ball_invariance_of_local_quad_growth {d : ℕ} {ν : P2 d} {F : P2 d → ℝ}
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hquad : ∀ μ : P2 d, dist μ ν ≤ r → c * dist μ ν ^ 2 ≤ F μ)
    {μ₀ μk : P2 d} (hinit : F μ₀ < c * r ^ 2) (hdesc : F μk ≤ F μ₀)
    (hball : dist μk ν ≤ r) :
    dist μk ν ^ 2 < r ^ 2 ∧ dist μk ν < r := by
  have h1 : c * dist μk ν ^ 2 < c * r ^ 2 :=
    (hquad μk hball).trans_lt (hdesc.trans_lt hinit)
  have hsq : dist μk ν ^ 2 < r ^ 2 := (mul_lt_mul_iff_right₀ hc).1 h1
  have hlt : dist μk ν < r := by nlinarith [hr, dist_nonneg (x := μk) (y := ν)]
  exact ⟨hsq, hlt⟩

/-- **Proposition 12 (`\label{prop:convnoncompact}` — Local Linear Convergence of WCCCP under
Quadratic Growth and a PL Inequality)**: suppose $\mathcal{F} = \mathcal{F}^+ - \mathcal{F}^-$
where $\mathcal{F}^+, \mathcal{F}^-$ are W-differentiable and respectively $\lambda_+$- and
$\lambda_-$-totally convex on $\mathcal{P}_2(\mathbb{R}^d)$ with $\lambda_\pm \ge 0$ and
$\lambda := \lambda_+ + \lambda_- > 0$, and $\nabla_{W_2}\mathcal{F}^+$ satisfies the
$L$-Lipschitz projection condition ($L > 0$) along the WCCCP iterates $(\mu_k)_{k \ge 0}$.
If there exist $r, c, m > 0$ such that on $B_r(\nu) = \{\mu \in \mathcal{P}_2(\mathbb{R}^d) :
W_2(\mu, \nu) \le r\}$:
1. $\mathcal{F}(\mu) \ge c W_2^2(\mu, \nu)$ for all $\mu \in B_r(\nu)$;
2. $\mu_0 \in B_r(\nu)$ and $E_0 := \mathcal{F}(\mu_0) < c r^2$;
3. $\|\nabla_{W_2}\mathcal{F}(\mu)\|_{L^2(\mu)}^2 \ge 2m \mathcal{F}(\mu)$ for all
   $\mu \in B_r(\nu)$ with $\mathcal{F}(\mu) \le E_0$,
then setting $q := 1 - \lambda m / L^2 < 1$ (with $m \le L^2 / \lambda$ and $q \ge 0$ whenever
$E_0 > 0$), all iterates stay strictly inside $B_r(\nu)$ ($W_2(\mu_k, \nu) < r$),
$\mathcal{F}(\mu_k) \le q^k E_0$, $W_2^2(\mu_k, \nu) \le (E_0 / c) q^k$, and
$\mu_k \to \nu$ in $(\mathcal{P}_2(\mathbb{R}^d), W_2)$ without any ambient compactness
assumption (`appendix.tex`, lines 400–422 & Proof at lines 1409–1438). -/
theorem prop_convnoncompact {d : ℕ} {ν : P2 d} {F Fp Fm : P2 d → ℝ}
    {r c lamp lamm L m : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hlamp : 0 ≤ lamp) (hlamm : 0 ≤ lamm) (hsum : 0 < lamp + lamm)
    (hL : 0 < L) (hm : 0 < m)
    (hF : ∀ μ : P2 d, F μ = Fp μ - Fm μ)
    (hFp_tc : IsTotallyConvex lamp Fp)
    (hFm_tc : IsTotallyConvex lamm Fm)
    (hquad : ∀ μ : P2 d, dist μ ν ≤ r → c * dist μ ν ^ 2 ≤ F μ)
    {μSeq : ℕ → P2 d} {TSeq : (k : ℕ) → Lp (Euc d) 2 (μSeq k : Measure (Euc d))}
    (hseq : IsWCCCPSeq Fp Fm μSeq TSeq)
    (hFp_lifted : ∀ k : ℕ, HasLiftedGradAt Fp (μSeq k) (TSeq k))
    (hFp_wdiff : ∀ k : ℕ, IsWDifferentiableAt Fp (μSeq k))
    (hFm_wdiff : ∀ k : ℕ, IsWDifferentiableAt Fm (μSeq k))
    (hFp_lip : ∀ k : ℕ,
      ‖compLp (TSeq k) (wassersteinGrad Fp (pushforwardP2 (μSeq k) (TSeq k))) -
        wassersteinGrad Fp (μSeq k)‖ ≤ L * ‖TSeq k - idLp (μSeq k)‖)
    (hinit_dist : dist (μSeq 0) ν ≤ r)
    (hinit_val : F (μSeq 0) < c * r ^ 2)
    (hPL : ∀ μ : P2 d, dist μ ν ≤ r → F μ ≤ F (μSeq 0) →
      2 * m * F μ ≤ ‖wassersteinGrad F μ‖ ^ 2) :
    let lam : ℝ := lamp + lamm
    let q : ℝ := 1 - lam * m / L ^ 2
    (0 < F (μSeq 0) → m ≤ L ^ 2 / lam ∧ 0 ≤ q) ∧
      q < 1 ∧
      (∀ k : ℕ, dist (μSeq k) ν < r) ∧
      (∀ k : ℕ, F (μSeq k) ≤ q ^ k * F (μSeq 0)) ∧
      (∀ k : ℕ, dist (μSeq k) ν ^ 2 ≤ (F (μSeq 0) / c) * q ^ k) ∧
      Tendsto μSeq atTop (𝓝 ν) := by
  dsimp only
  let lam : ℝ := lamp + lamm
  let q : ℝ := 1 - lam * m / L ^ 2
  have hlam_pos : 0 < lam := hsum
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL
  have hq_lt1 : q < 1 := by
    have hpos : 0 < lam * m / L ^ 2 := div_pos (mul_pos hlam_pos hm) hL2_pos
    dsimp only [q]
    linarith
  have hF_nonneg_ball : ∀ μ : P2 d, dist μ ν ≤ r → 0 ≤ F μ := fun μ hμ ↦
    (mul_nonneg hc.le (sq_nonneg _)).trans (hquad μ hμ)
  have hFp_seg : ∀ (μ : P2 d) (T S : Lp (Euc d) 2 (μ : Measure (Euc d))) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) 1 →
      Fp (pushforwardP2 μ ((1 - t) • T + t • S)) ≤
        (1 - t) * Fp (pushforwardP2 μ T) + t * Fp (pushforwardP2 μ S) := fun μ T S t ht ↦ by
    let U : Lp (Euc d) 2 (μ : Measure (Euc d)) := (1 - t) • T + t • S
    have h1 := (isTotallyConvex_iff.mp hFp_tc) μ T U
    have h2 := (isTotallyConvex_iff.mp hFp_tc) μ S U
    have hTU : T - U = t • (T - S) := by simp only [U]; module
    have hSU : S - U = -(1 - t) • (T - S) := by simp only [U]; module
    simp only [wassersteinBregmanDiv_def] at h1 h2
    rw [hTU, inner_smul_right] at h1
    rw [hSU, inner_smul_right] at h2
    have hA : 0 ≤ Fp (pushforwardP2 μ T) - Fp (pushforwardP2 μ U) -
        t * inner ℝ (compLp U (wassersteinGrad Fp (pushforwardP2 μ U))) (T - S) := by
      have hnn : 0 ≤ (lamp / 2) * ‖t • (T - S)‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      linarith
    have hB : 0 ≤ Fp (pushforwardP2 μ S) - Fp (pushforwardP2 μ U) +
        (1 - t) * inner ℝ (compLp U (wassersteinGrad Fp (pushforwardP2 μ U))) (T - S) := by
      have hnn : 0 ≤ (lamp / 2) * ‖-(1 - t) • (T - S)‖ ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      linarith
    nlinarith [mul_nonneg (sub_nonneg.2 ht.2) hA, mul_nonneg ht.1 hB]
  have hk_step : ∀ k : ℕ, dist (μSeq k) ν < r → F (μSeq k) ≤ F (μSeq 0) →
      dist (μSeq (k + 1)) ν < r ∧ F (μSeq (k + 1)) ≤ F (μSeq 0) := fun k hk_ball hk_val ↦ by
    let Tpath : ℝ → Lp (Euc d) 2 (μSeq k : Measure (Euc d)) :=
      fun t ↦ (1 - t) • idLp (μSeq k) + t • TSeq k
    let μpath : ℝ → P2 d := fun t ↦ pushforwardP2 (μSeq k) (Tpath t)
    have hμ0 : μpath 0 = μSeq k := by
      simp only [μpath, Tpath, sub_zero, one_smul, zero_smul, add_zero, pushforwardP2_idLp]
    have hμ1 : μpath 1 = μSeq (k + 1) := by
      simp only [μpath, Tpath, sub_self, zero_smul, zero_add, one_smul]
      exact (isWCCCPStep_iff.mp (isWCCCPSeq_apply hseq k)).2.symm
    have hpath_val : ∀ t ∈ Set.Icc (0 : ℝ) 1, F (μpath t) ≤ F (μSeq k) := fun t ht ↦ by
      have hFm_nn : 0 ≤ wassersteinBregmanDiv Fm (μSeq k) (Tpath t) (idLp (μSeq k)) := by
        have hnn : 0 ≤ (lamm / 2) * ‖Tpath t - idLp (μSeq k)‖ ^ 2 :=
          mul_nonneg (by positivity) (sq_nonneg _)
        exact hnn.trans ((isTotallyConvex_iff.mp hFm_tc) (μSeq k) (Tpath t) (idLp (μSeq k)))
      have hup := wcccp_upper_bound hF (hFm_wdiff k) (Tpath t) hFm_nn
      have hdiff : Tpath t - idLp (μSeq k) = t • (TSeq k - idLp (μSeq k)) := by
        simp only [Tpath]; module
      have hQ_t : wcccpSubObj Fp Fm (μSeq k) (Tpath t) ≤
          (1 - t) * Fp (μSeq k) +
            t * (Fp (pushforwardP2 (μSeq k) (TSeq k)) -
              inner ℝ (wassersteinGrad Fm (μSeq k)) (TSeq k - idLp (μSeq k))) := by
        have hseg := hFp_seg (μSeq k) (idLp (μSeq k)) (TSeq k) t ht
        rw [pushforwardP2_idLp] at hseg
        rw [wcccpSubObj_def, hdiff, inner_smul_right]
        linarith
      have hopt : wcccpSubObj Fp Fm (μSeq k) (TSeq k) ≤
          wcccpSubObj Fp Fm (μSeq k) (idLp (μSeq k)) :=
        (isWCCCPStep_iff.mp (isWCCCPSeq_apply hseq k)).1 (Set.mem_univ _)
      rw [wcccpSubObj_idLp, wcccpSubObj_def] at hopt
      have hQ_le : (1 - t) * Fp (μSeq k) +
          t * (Fp (pushforwardP2 (μSeq k) (TSeq k)) -
            inner ℝ (wassersteinGrad Fm (μSeq k)) (TSeq k - idLp (μSeq k))) ≤
          Fp (μSeq k) := by
        nlinarith [ht.1]
      have hF_k : Fp (μSeq k) - Fm (μSeq k) = F (μSeq k) := (hF (μSeq k)).symm
      dsimp only [μpath]
      linarith
    have hdist_cont : Continuous (fun t : ℝ ↦ dist (μpath t) ν) := by
      rw [Metric.continuous_iff]
      intro t ε hε
      let M : ℝ := ‖TSeq k - idLp (μSeq k)‖ + 1
      have hM_pos : 0 < M := by dsimp only [M]; positivity
      refine ⟨ε / M, div_pos hε hM_pos, fun u hu ↦ ?_⟩
      rw [Real.dist_eq] at hu ⊢
      have htri : |dist (μpath u) ν - dist (μpath t) ν| ≤ dist (μpath u) (μpath t) :=
        abs_dist_sub_le (μpath u) (μpath t) ν
      have hdiff_T : Tpath u - Tpath t = (u - t) • (TSeq k - idLp (μSeq k)) := by
        simp only [Tpath]; module
      have hW_le : dist (μpath u) (μpath t) ≤ |u - t| * ‖TSeq k - idLp (μSeq k)‖ := by
        refine (dist_pushforwardP2_le (μSeq k) (Tpath u) (Tpath t)).trans_eq ?_
        rw [hdiff_T, norm_smul, Real.norm_eq_abs]
      have hM_le : ‖TSeq k - idLp (μSeq k)‖ ≤ M := by dsimp only [M]; linarith
      calc |dist (μpath u) ν - dist (μpath t) ν|
          ≤ dist (μpath u) (μpath t) := htri
        _ ≤ |u - t| * ‖TSeq k - idLp (μSeq k)‖ := hW_le
        _ ≤ |u - t| * M := mul_le_mul_of_nonneg_left hM_le (abs_nonneg _)
        _ < (ε / M) * M := mul_lt_mul_of_pos_right hu hM_pos
        _ = ε := by field_simp
    have hpath_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (μpath t) ν < r := by
      intro t ht
      by_contra hnot
      push Not at hnot
      have hmem_r : r ∈ Set.Icc (dist (μpath 0) ν) (dist (μpath t) ν) :=
        ⟨(hμ0 ▸ hk_ball).le, hnot⟩
      obtain ⟨t_star, ht_star_mem, ht_star_eq⟩ :=
        intermediate_value_Icc ht.1 hdist_cont.continuousOn hmem_r
      have ht_star_Icc : t_star ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨ht_star_mem.1, ht_star_mem.2.trans ht.2⟩
      have hval_star : F (μpath t_star) ≤ F (μSeq 0) :=
        (hpath_val t_star ht_star_Icc).trans hk_val
      have hquad_star : c * r ^ 2 ≤ F (μpath t_star) := by
        dsimp only at ht_star_eq
        have h1 := hquad (μpath t_star) ht_star_eq.le
        rwa [ht_star_eq] at h1
      linarith
    refine ⟨?_, ?_⟩
    · rw [← hμ1]
      exact hpath_ball 1 (Set.right_mem_Icc.2 zero_le_one)
    · rw [← hμ1]
      exact (hpath_val 1 (Set.right_mem_Icc.2 zero_le_one)).trans hk_val
  have hk_inv : ∀ k : ℕ, dist (μSeq k) ν < r ∧ F (μSeq k) ≤ F (μSeq 0) := by
    intro k
    induction k with
    | zero =>
      exact ⟨(ball_invariance_of_local_quad_growth hr hc hquad hinit_val le_rfl hinit_dist).2,
        le_rfl⟩
    | succ k ih => exact hk_step k ih.1 ih.2
  have hball : ∀ k : ℕ, dist (μSeq k) ν < r := fun k ↦ (hk_inv k).1
  have hval_le : ∀ k : ℕ, F (μSeq k) ≤ F (μSeq 0) := fun k ↦ (hk_inv k).2
  have hF_nn : ∀ k : ℕ, 0 ≤ F (μSeq k) := fun k ↦ hF_nonneg_ball (μSeq k) (hball k).le
  have hF_eq : F = fun η : P2 d ↦ Fp η - Fm η := funext hF
  have hstep_q : ∀ k : ℕ, F (μSeq (k + 1)) ≤ q * F (μSeq k) := fun k ↦ by
    have hdesc := ((prop_descent_lemma hF (isWCCCPSeq_apply hseq k)).2.2 (hFp_lifted k)).2
    have hp := (isTotallyConvex_iff.mp hFp_tc) (μSeq k) (idLp (μSeq k)) (TSeq k)
    have hm := (isTotallyConvex_iff.mp hFm_tc) (μSeq k) (TSeq k) (idLp (μSeq k))
    rw [norm_sub_rev] at hp
    have hcomb : (lam / 2) * ‖TSeq k - idLp (μSeq k)‖ ^ 2 ≤
        F (μSeq k) - F (μSeq (k + 1)) := by
      dsimp only [lam]
      linarith
    have hgrad_eq : wassersteinGrad F (μSeq k) =
        wassersteinGrad Fp (μSeq k) - wassersteinGrad Fm (μSeq k) := by
      rw [hF_eq]
      exact wassersteinGrad_sub (hFp_wdiff k) (hFm_wdiff k)
    have hfoc := wcccpStep_foc (isWCCCPSeq_apply hseq k) (hFp_lifted k)
    have hnorm_grad : ‖wassersteinGrad F (μSeq k)‖ ≤ L * ‖TSeq k - idLp (μSeq k)‖ := by
      rw [hgrad_eq, ← hfoc, norm_sub_rev]
      exact hFp_lip k
    have hsq_grad : ‖wassersteinGrad F (μSeq k)‖ ^ 2 ≤ L ^ 2 * ‖TSeq k - idLp (μSeq k)‖ ^ 2 := by
      calc ‖wassersteinGrad F (μSeq k)‖ ^ 2
          ≤ (L * ‖TSeq k - idLp (μSeq k)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_grad 2
        _ = L ^ 2 * ‖TSeq k - idLp (μSeq k)‖ ^ 2 := by ring
    have hpl_k := hPL (μSeq k) (hball k).le (hval_le k)
    have hpl_step : (lam * m / L ^ 2) * F (μSeq k) ≤ F (μSeq k) - F (μSeq (k + 1)) := by
      have hscale : 0 ≤ lam / (2 * L ^ 2) := by positivity
      have hmul := mul_le_mul_of_nonneg_left (hpl_k.trans hsq_grad) hscale
      have h1 : (lam / (2 * L ^ 2)) * (2 * m * F (μSeq k)) = (lam * m / L ^ 2) * F (μSeq k) := by
        field_simp
      have h2 : (lam / (2 * L ^ 2)) * (L ^ 2 * ‖TSeq k - idLp (μSeq k)‖ ^ 2) =
          (lam / 2) * ‖TSeq k - idLp (μSeq k)‖ ^ 2 := by
        field_simp
      rw [h1, h2] at hmul
      exact hmul.trans hcomb
    dsimp only [q]
    linarith
  have hpos_guard : 0 < F (μSeq 0) → m ≤ L ^ 2 / lam ∧ 0 ≤ q := fun hF0_pos ↦ by
    have hq_nn : 0 ≤ q := nonneg_of_mul_nonneg_left ((hF_nn 1).trans (hstep_q 0)) hF0_pos
    have hle1 : lam * m / L ^ 2 ≤ 1 := by dsimp only [q] at hq_nn; linarith
    have hm_le : m ≤ L ^ 2 / lam := (le_div_iff₀ hlam_pos).mpr (by
      have hmul := (div_le_one hL2_pos).mp hle1
      linarith)
    exact ⟨hm_le, hq_nn⟩
  have hlin_F : ∀ k : ℕ, F (μSeq k) ≤ q ^ k * F (μSeq 0) := by
    rcases lt_or_ge 0 (F (μSeq 0)) with hF0_pos | hF0_le
    · have hq_nn : 0 ≤ q := (hpos_guard hF0_pos).2
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc F (μSeq (k + 1)) ≤ q * F (μSeq k) := hstep_q k
          _ ≤ q * (q ^ k * F (μSeq 0)) := mul_le_mul_of_nonneg_left ih hq_nn
          _ = q ^ (k + 1) * F (μSeq 0) := by ring
    · have hF0_eq : F (μSeq 0) = 0 := le_antisymm hF0_le (hF_nn 0)
      intro k
      have hk0 : F (μSeq k) ≤ 0 := hF0_eq ▸ hval_le k
      simpa [hF0_eq] using hk0
  have hlin_dist : ∀ k : ℕ, dist (μSeq k) ν ^ 2 ≤ (F (μSeq 0) / c) * q ^ k := fun k ↦ by
    have h1 : c * dist (μSeq k) ν ^ 2 ≤ q ^ k * F (μSeq 0) :=
      (hquad (μSeq k) (hball k).le).trans (hlin_F k)
    have h2 : dist (μSeq k) ν ^ 2 ≤ (q ^ k * F (μSeq 0)) / c :=
      (le_div_iff₀ hc).2 (by linarith)
    linarith [show (q ^ k * F (μSeq 0)) / c = (F (μSeq 0) / c) * q ^ k by ring]
  have htend : Tendsto μSeq atTop (𝓝 ν) := by
    rcases lt_or_ge 0 (F (μSeq 0)) with hF0_pos | hF0_le
    · have hq_nn : 0 ≤ q := (hpos_guard hF0_pos).2
      have hq_pow : Tendsto (fun k : ℕ ↦ q ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1
      have hlim_rhs : Tendsto (fun k : ℕ ↦ (F (μSeq 0) / c) * q ^ k) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := F (μSeq 0) / c)).mul hq_pow
      have hlim_sq : Tendsto (fun k : ℕ ↦ dist (μSeq k) ν ^ 2) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
          (fun _ ↦ sq_nonneg _) hlin_dist
      have hlim_dist : Tendsto (fun k : ℕ ↦ dist (μSeq k) ν) atTop (𝓝 0) := by
        have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim_sq
        rw [Real.sqrt_zero] at hsqrt
        exact hsqrt.congr fun k ↦ Real.sqrt_sq dist_nonneg
      exact tendsto_iff_dist_tendsto_zero.2 hlim_dist
    · have hF0_eq : F (μSeq 0) = 0 := le_antisymm hF0_le (hF_nn 0)
      have hconst : ∀ k : ℕ, μSeq k = ν := fun k ↦ by
        have hsq0 : dist (μSeq k) ν ^ 2 ≤ 0 := by
          have hk := hlin_dist k
          simpa [hF0_eq] using hk
        have hd0 : dist (μSeq k) ν = 0 := by
          nlinarith [dist_nonneg (x := μSeq k) (y := ν)]
        exact dist_eq_zero.1 hd0
      exact (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ν) atTop (𝓝 ν)).congr fun k ↦
        (hconst k).symm
  exact ⟨hpos_guard, hq_lt1, hball, hlin_F, hlin_dist, htend⟩

end NoncompactLocalConvergence

section NonVacuity

private lemma dist_diracP2_zero_eq_norm_idLp {d : ℕ} (η : P2 d) :
    dist η (diracP2 0) = ‖idLp η‖ := by
  have hed : edist (diracP2 0) η = ENNReal.ofReal ‖idLp η‖ := by
    rw [TauCeti.WassersteinSpace.edist_def, coe_diracP2]
    change TauCeti.wassersteinEDist 2 (Measure.dirac 0) (η : Measure (Euc d)) =
      ENNReal.ofReal ‖idLp η‖
    rw [TauCeti.wassersteinEDist_dirac_left measurable_edist, Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (idLp η)),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (measurable_const.edist measurable_id').aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable (idLp η))]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [idLp_ae_eq η] with y hy
    simp only [ENNReal.toReal_ofNat, eNorm_eq_self, hy, id_eq]
    rw [eDist_eq_eNorm_sub, zero_sub, eNorm_neg]
  rw [dist_comm, dist_edist, hed, ENNReal.toReal_ofReal (norm_nonneg _)]

private lemma halfSecondMoment_eq_half_dist_sq {d : ℕ} (η : P2 d) :
    halfSecondMoment η = (1 / 2 : ℝ) * dist η (diracP2 0) ^ 2 := by
  have h := halfSecondMoment_pushforwardP2 η (idLp η)
  rw [pushforwardP2_idLp, ← dist_diracP2_zero_eq_norm_idLp] at h
  exact h

/-- **Intended-domain non-vacuity witness 1**: on $\Omega = [-1, 1] \subset \mathbb{R}^1$
($S_*^2 = 4$), the distinct Dirac measures $\nu = \delta_0$ and $\mu = \delta_1$ belong to
$\mathcal{P}_2(\Omega)$ with $W_2(\mu, \nu) = 1 > 0$, and the Gaussian kernel
$k(x, y) = \exp(-\|x - y\|_2^2 / 2)$ ($h = 1$) satisfies `prop_DCGaussian_Jordan` with
strictly positive strong convexity modulus $\lambda_- = 1 > 0$ and smoothness bound
$\Lambda_+ = 1 + 2 e^{-3/2} > 0$. -/
theorem nonvacuous_gaussian_jordan_domain :
    let Ω : Set (Euc 1) := {x : Euc 1 | -1 ≤ x 0 ∧ x 0 ≤ 1}
    let ν : P2 1 := diracP2 0
    let μ : P2 1 := diracP2 (EuclideanSpace.single 0 1)
    let k : Euc 1 → Euc 1 → ℝ := fun x y ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * 1))
    let ψp : Euc 1 → ℝ := fun z ↦ Real.exp (-‖z‖ ^ 2 / (2 * 1)) + ‖z‖ ^ 2 / (2 * 1)
    let ψm : Euc 1 → ℝ := fun z ↦ ‖z‖ ^ 2 / (2 * 1)
    Convex ℝ Ω ∧ ν ∈ P2Supported Ω ∧ μ ∈ P2Supported Ω ∧ μ ≠ ν ∧
      (∀ η : P2 1, tiMmdFp ψp ψm ν η - tiMmdFm ψp ψm ν η = mmdHalfSq k ν η) ∧
      IsTotallyConvexOn (P2Supported Ω) (1 / (1 : ℝ)) (tiMmdFp ψp ψm ν) ∧
      IsTotallyConvexOn (P2Supported Ω) (0 : ℝ) (tiMmdFm ψp ψm ν) := by
  dsimp only
  let Ω : Set (Euc 1) := {x : Euc 1 | -1 ≤ x 0 ∧ x 0 ≤ 1}
  let e₁ : Euc 1 := EuclideanSpace.single 0 1
  have hΩ_conv : Convex ℝ Ω := by
    intro x hx y hy a b ha hb hab
    simp only [Ω, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  have h0_mem : (0 : Euc 1) ∈ Ω := by simp [Ω]
  have he₁_mem : e₁ ∈ Ω := by simp [Ω, e₁]
  have hne : diracP2 e₁ ≠ diracP2 (0 : Euc 1) := by
    intro heq
    have hmeas := congrArg (fun η : P2 1 ↦ (η : Measure (Euc 1)) {e₁}) heq
    rw [coe_diracP2, coe_diracP2, Measure.dirac_apply' _ (measurableSet_singleton e₁),
      Measure.dirac_apply' _ (measurableSet_singleton e₁)] at hmeas
    have he₁_ne : e₁ ≠ (0 : Euc 1) := by
      intro h0
      have hcoord := congrArg (fun v : Euc 1 ↦ v 0) h0
      simp [e₁] at hcoord
    simp [he₁_ne] at hmeas
  obtain ⟨hqp_eq, hqp, hq'p, hqm, hq'm, hlamp, hΛp, hlamm, _⟩ :=
    prop_DCGaussian_Jordan (by norm_num : (0 : ℝ) < 1 / 2)
  have hbdd_lop : BddBelow (Set.image (fun s : ℝ ↦
      min (2 * ((1 / 2) * (1 - Real.exp (-(1 / 2) * s))))
        (2 * ((1 / 2) * (1 - Real.exp (-(1 / 2) * s))) +
          4 * s * ((1 / 2) ^ 2 * Real.exp (-(1 / 2) * s)))) (Set.Ici 0)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : 0 ≤ s := hs
    have hexp_le : Real.exp (-(1 / 2) * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hexp_nn : 0 ≤ Real.exp (-(1 / 2) * s) := Real.exp_nonneg _
    have hnn : 0 ≤ 4 * s * ((1 / 2) ^ 2 * Real.exp (-(1 / 2) * s)) := by positivity
    exact le_min (by nlinarith) (by nlinarith)
  have hbdd_lom : BddBelow (Set.image (fun s : ℝ ↦
      min (2 * (1 / 2 : ℝ)) (2 * (1 / 2 : ℝ) + 4 * s * 0)) (Set.Ici 0)) :=
    ⟨1, by rintro _ ⟨s, _, rfl⟩; norm_num⟩
  have hbdd_hi : BddAbove (Set.image (fun s : ℝ ↦
      max (2 * ((1 / 2) * (1 - Real.exp (-(1 / 2) * s))))
        (2 * ((1 / 2) * (1 - Real.exp (-(1 / 2) * s))) +
          4 * s * ((1 / 2) ^ 2 * Real.exp (-(1 / 2) * s)))) (Set.Ici 0)) := by
    refine ⟨1 + 2 * Real.exp (-(3 / 2 : ℝ)), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hle := le_radialUpperEigOn_of_mem
      (q' := fun u ↦ (1 / 2) * (1 - Real.exp (-(1 / 2) * u)))
      (q'' := fun u ↦ (1 / 2) ^ 2 * Real.exp (-(1 / 2) * u))
      (I := Set.Ici 0) ?_ hs
    · have hΛp' : radialUpperEigOn (fun u ↦ (1 / 2) * (1 - Real.exp (-(1 / 2) * u)))
          (fun u ↦ (1 / 2) ^ 2 * Real.exp (-(1 / 2) * u)) (Set.Ici 0) =
          1 + 2 * Real.exp (-(3 / 2 : ℝ)) := by
        rw [hΛp]; ring
      linarith
    · refine ⟨1 + 2 * Real.exp (-(3 / 2 : ℝ)), ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      dsimp only
      have hu0 : 0 ≤ u := hu
      have hexp_nn : 0 ≤ Real.exp (-(1 / 2) * u) := Real.exp_nonneg _
      have hnn : 0 ≤ 4 * u * ((1 / 2) ^ 2 * Real.exp (-(1 / 2) * u)) := by positivity
      rw [max_eq_right (by linarith)]
      have hlin := Real.add_one_le_exp ((1 / 2) * u - 3 / 2)
      have hsplit : Real.exp ((1 / 2) * u - 3 / 2) =
          Real.exp ((1 / 2) * u) * Real.exp (-(3 / 2 : ℝ)) := by
        rw [← Real.exp_add]; ring_nf
      have hprod : Real.exp ((1 / 2) * u) * Real.exp (-(1 / 2) * u) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have hb1 : (u - 1) * Real.exp (-(1 / 2) * u) ≤
          (2 * Real.exp ((1 / 2) * u - 3 / 2)) * Real.exp (-(1 / 2) * u) :=
        mul_le_mul_of_nonneg_right (by linarith) hexp_nn
      rw [hsplit] at hb1
      have hb2 : (u - 1) * Real.exp (-(1 / 2) * u) ≤ 2 * Real.exp (-(3 / 2 : ℝ)) := by
        calc (u - 1) * Real.exp (-(1 / 2) * u)
            ≤ 2 * (Real.exp ((1 / 2) * u) * Real.exp (-(3 / 2 : ℝ))) *
                Real.exp (-(1 / 2) * u) := hb1
          _ = 2 * Real.exp (-(3 / 2 : ℝ)) *
                (Real.exp ((1 / 2) * u) * Real.exp (-(1 / 2) * u)) := by ring
          _ = 2 * Real.exp (-(3 / 2 : ℝ)) := by rw [hprod, mul_one]
      have hrew : 2 * ((1 / 2) * (1 - Real.exp (-(1 / 2) * u))) +
          4 * u * ((1 / 2) ^ 2 * Real.exp (-(1 / 2) * u)) =
          1 + (u - 1) * Real.exp (-(1 / 2) * u) := by ring
      linarith
  have hop_p : ∀ z : Euc 1,
      ‖radialHessianOp ((1 / 2) * (1 - Real.exp (-(1 / 2) * ‖z‖ ^ 2)))
        ((1 / 2) ^ 2 * Real.exp (-(1 / 2) * ‖z‖ ^ 2)) z‖ ≤
        1 + 2 * Real.exp (-(3 / 2 : ℝ)) := fun z ↦ by
    refine (radialHessianOp_opNorm_le _ _ z).trans ?_
    have hz : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
    have hexp_le : Real.exp (-(1 / 2) * ‖z‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hexp_nn : 0 ≤ Real.exp (-(1 / 2) * ‖z‖ ^ 2) := Real.exp_nonneg _
    have hnn : 0 ≤ 4 * ‖z‖ ^ 2 * ((1 / 2) ^ 2 * Real.exp (-(1 / 2) * ‖z‖ ^ 2)) := by positivity
    have ha1 : 0 ≤ 2 * ((1 / 2) * (1 - Real.exp (-(1 / 2) * ‖z‖ ^ 2))) := by nlinarith
    have ha2 : 0 ≤ 2 * ((1 / 2) * (1 - Real.exp (-(1 / 2) * ‖z‖ ^ 2))) +
        4 * ‖z‖ ^ 2 * ((1 / 2) ^ 2 * Real.exp (-(1 / 2) * ‖z‖ ^ 2)) := by linarith
    rw [abs_of_nonneg ha1, abs_of_nonneg ha2]
    have hle := le_radialUpperEigOn_of_mem hbdd_hi (Set.mem_Ici.2 hz)
    have hΛp' : radialUpperEigOn (fun u ↦ (1 / 2) * (1 - Real.exp (-(1 / 2) * u)))
        (fun u ↦ (1 / 2) ^ 2 * Real.exp (-(1 / 2) * u)) (Set.Ici 0) =
        1 + 2 * Real.exp (-(3 / 2 : ℝ)) := by
      rw [hΛp]; ring
    linarith
  have hop_m : ∀ z : Euc 1,
      ‖radialHessianOp (1 / 2 : ℝ) 0 z‖ ≤ 1 := fun z ↦
    (radialHessianOp_opNorm_le _ _ z).trans_eq (by norm_num)
  obtain ⟨hdecomp, hFp_tc, hFm_tc⟩ := pro_StrongConvexMMD hΩ_conv (diracP2_mem_P2Supported h0_mem)
    hqp_eq hqp hq'p hqm hq'm (fun z _ ↦ Set.mem_Ici.2 (sq_nonneg ‖z‖))
    (by rw [hlamp]) (by rw [hlamm]; norm_num) hbdd_lop hbdd_lom
    (by positivity) zero_le_one hop_p hop_m
  have hψp_eq : (fun z : Euc 1 ↦ Real.exp (-(1 / 2) * ‖z‖ ^ 2) + (1 / 2) * ‖z‖ ^ 2) =
      fun z : Euc 1 ↦ Real.exp (-‖z‖ ^ 2 / (2 * 1)) + ‖z‖ ^ 2 / (2 * 1) := by
    ext z; ring_nf
  have hψm_eq : (fun z : Euc 1 ↦ (1 / 2) * ‖z‖ ^ 2) =
      fun z : Euc 1 ↦ ‖z‖ ^ 2 / (2 * 1) := by
    ext z; ring
  have hk_eq : (fun x y : Euc 1 ↦ Real.exp (-(1 / 2) * ‖x - y‖ ^ 2)) =
      fun x y : Euc 1 ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * 1)) := by
    ext x y; ring_nf
  have hlamm_eq : radialLowerEigOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ici 0) =
      1 / (1 : ℝ) := by
    rw [hlamm]; norm_num
  rw [hψp_eq, hψm_eq, hk_eq] at hdecomp
  rw [hψp_eq, hψm_eq, hlamm_eq] at hFp_tc
  rw [hψp_eq, hψm_eq, hlamp] at hFm_tc
  exact ⟨hΩ_conv, diracP2_mem_P2Supported h0_mem, diracP2_mem_P2Supported he₁_mem, hne,
    hdecomp, hFp_tc, hFm_tc⟩

/-- **Intended-domain non-vacuity witness 2**: for $\mathcal{F}^+ = \mathcal{F}^- = \frac{1}{2}
\int \|x\|_2^2\,d\mu(x)$ at $\nu = \delta_0$, the constant sequence $\mu_k = \delta_0$ with
identity transport maps $T_k = \mathrm{id} \in L^2(\delta_0)$ is a valid stationary WCCCP
sequence (`IsWCCCPSeq`) with zero surrogate gap (`wcccpGap = 0`). -/
theorem nonvacuous_stationary_wcccp_dirac {d : ℕ} :
    let ν : P2 d := diracP2 0
    IsWCCCPSeq halfSecondMoment halfSecondMoment
      (fun _ : ℕ ↦ ν) (fun _ : ℕ ↦ idLp ν) ∧
      wcccpGap (fun η ↦ halfSecondMoment η - halfSecondMoment η)
        halfSecondMoment halfSecondMoment ν = 0 := by
  dsimp only
  let ν : P2 d := diracP2 0
  have hstep : IsWCCCPStep halfSecondMoment halfSecondMoment ν ν (idLp ν) := by
    rw [isWCCCPStep_iff]
    refine ⟨fun T _ ↦ ?_, (pushforwardP2_idLp ν).symm⟩
    have hbreg := wassersteinBregmanDiv_idLp halfSecondMoment ν T
    have hnn : 0 ≤ wassersteinBregmanDiv halfSecondMoment ν T (idLp ν) := by
      rw [wassersteinBregmanDiv_halfSecondMoment]
      positivity
    change wcccpSubObj halfSecondMoment halfSecondMoment ν (idLp ν) ≤
      wcccpSubObj halfSecondMoment halfSecondMoment ν T
    rw [wcccpSubObj_idLp, wcccpSubObj_def]
    linarith
  refine ⟨isWCCCPSeq_of_forall fun _ ↦ hstep, ?_⟩
  rw [wcccpGap_eq_of_step (fun _ ↦ rfl) hstep]
  simp

/-- **Intended-domain non-vacuity witness 3 (Moving WCCCP Trajectory for Propositions 11 & 12)**:
for $\mathcal{F}^+(\mu) = \int \|x\|_2^2\,d\mu(x)$, $\mathcal{F}^-(\mu) = \frac{1}{2}\int
\|x\|_2^2\,d\mu(x)$, and $\mathcal{F} = \mathcal{F}^+ - \mathcal{F}^- = \frac{1}{2}W_2^2(\mu,
\delta_0)$ on $\mathcal{P}_2(\mathbb{R}^1)$, the non-stationary sequence
$\mu_k = \delta_{(2^{-k}/4)e_1}$ ($\mu_0 \ne \delta_0$) with maps $T_k = \frac{1}{2}\mathrm{id}$
satisfies `IsWCCCPSeq`, `LocalInitAssumption` on $\Omega = [-1, 1]$ (`prop_convcompact`), and all
hypotheses of `prop_convnoncompact` ($r = 1$, $c = 1/2$, $\lambda_+ = 2$, $\lambda_- = 1$,
$L = 2$, $m = 1$, $q = 1/4$), converging linearly in $W_2$ to $\nu = \delta_0$. -/
theorem nonvacuous_local_convergence_moving_wcccp :
    let Ω : Set (Euc 1) := {x : Euc 1 | -1 ≤ x 0 ∧ x 0 ≤ 1}
    let e₁ : Euc 1 := EuclideanSpace.single 0 1
    let ν : P2 1 := diracP2 0
    let Fp : P2 1 → ℝ := fun η ↦ 2 * halfSecondMoment η
    let Fm : P2 1 → ℝ := halfSecondMoment
    let F : P2 1 → ℝ := halfSecondMoment
    let μSeq : ℕ → P2 1 := fun k ↦ diracP2 (((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) • e₁)
    let TSeq : (k : ℕ) → Lp (Euc 1) 2 (μSeq k : Measure (Euc 1)) :=
      fun k ↦ (1 / 2 : ℝ) • idLp (μSeq k)
    μSeq 0 ≠ ν ∧
      IsWCCCPSeq Fp Fm μSeq TSeq ∧
      LocalInitAssumption Ω ν F Fp Fm 1 2 2 (μSeq 0) ∧
      (∀ k : ℕ, F (μSeq k) ≤ (1 / 4 : ℝ) ^ k * F (μSeq 0)) ∧
      (∀ k : ℕ, dist (μSeq k) ν ^ 2 ≤ (F (μSeq 0) / (1 / 2 : ℝ)) * (1 / 4 : ℝ) ^ k) ∧
      Tendsto μSeq atTop (𝓝 ν) := by
  dsimp only
  let Ω : Set (Euc 1) := {x : Euc 1 | -1 ≤ x 0 ∧ x 0 ≤ 1}
  let e₁ : Euc 1 := EuclideanSpace.single 0 1
  let ν : P2 1 := diracP2 0
  let Fp : P2 1 → ℝ := fun η ↦ 2 * halfSecondMoment η
  let Fm : P2 1 → ℝ := halfSecondMoment
  let F : P2 1 → ℝ := halfSecondMoment
  let xSeq : ℕ → Euc 1 := fun k ↦ ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) • e₁
  let μSeq : ℕ → P2 1 := fun k ↦ diracP2 (xSeq k)
  let TSeq : (k : ℕ) → Lp (Euc 1) 2 (μSeq k : Measure (Euc 1)) :=
    fun k ↦ (1 / 2 : ℝ) • idLp (μSeq k)
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he₁_0 : e₁ 0 = 1 := by simp [e₁]
  have hμ0_ne : μSeq 0 ≠ ν := by
    intro heq
    have hd := congrArg (fun η : P2 1 ↦ dist η ν) heq
    simp only [dist_self] at hd
    have hnorm0 : dist (μSeq 0) ν = 1 / 4 := by
      rw [dist_diracP2_zero_eq_norm_idLp]
      have hsq : ‖idLp (μSeq 0)‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
        rw [norm_Lp_sq_eq_integral]
        have hae := idLp_ae_eq (μSeq 0)
        rw [integral_congr_ae (hae.mono fun y hy ↦ by rw [hy, id_eq]), coe_diracP2,
          integral_dirac]
        simp [xSeq, norm_smul, he₁_norm]
      nlinarith [norm_nonneg (idLp (μSeq 0))]
    linarith
  have hFp_grad : ∀ η : P2 1, wassersteinGrad Fp η = (2 : ℝ) • idLp η := fun η ↦ by
    dsimp only [Fp]
    rw [wassersteinGrad_const_mul 2
        (isWDifferentiableAt_iff.2 ⟨_, isWassersteinGradAt_halfSecondMoment η⟩),
      wassersteinGrad_halfSecondMoment]
  have hFp_lift : ∀ (η : P2 1) (S : Lp (Euc 1) 2 (η : Measure (Euc 1))),
      HasLiftedGradAt Fp η S := fun η S ↦ by
    rw [hasLiftedGradAt_iff]
    refine ⟨isWDifferentiableAt_iff.2
      ⟨_, (isWassersteinGradAt_halfSecondMoment (pushforwardP2 η S)).const_mul 2⟩, ?_⟩
    have hcomp : compLp S (wassersteinGrad Fp (pushforwardP2 η S)) = (2 : ℝ) • S := by
      rw [hFp_grad, compLp_smul]
      congr 1
      ext1
      have hid : ∀ᵐ y ∂((η : Measure (Euc 1)).map S),
          (idLp (pushforwardP2 η S) : Euc 1 → Euc 1) y = y := by
        rw [← coe_pushforwardP2]; exact idLp_ae_eq (pushforwardP2 η S)
      filter_upwards [compLp_ae_eq S (idLp (pushforwardP2 η S)),
        ae_of_ae_map (Lp.aestronglyMeasurable S).aemeasurable hid] with x hx hy
      rw [hx, Function.comp_apply, hy]
    rw [hcomp]
    have hfn : liftedFunctional Fp η = fun U : Lp (Euc 1) 2 (η : Measure (Euc 1)) ↦ ‖U‖ ^ 2 := by
      ext U
      simp [liftedFunctional_apply, Fp, halfSecondMoment_pushforwardP2]
    rw [hfn]
    refine ((hasFDerivAt_id S).norm_sq).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun H ↦ by simp [innerSL_apply_apply]
  have hFp_breg : ∀ (η : P2 1) (T S : Lp (Euc 1) 2 (η : Measure (Euc 1))),
      wassersteinBregmanDiv Fp η T S = ‖T - S‖ ^ 2 := fun η T S ↦ by
    have hcomp : compLp S (wassersteinGrad Fp (pushforwardP2 η S)) = (2 : ℝ) • S := by
      rw [hFp_grad, compLp_smul]
      congr 1
      ext1
      have hid : ∀ᵐ y ∂((η : Measure (Euc 1)).map S),
          (idLp (pushforwardP2 η S) : Euc 1 → Euc 1) y = y := by
        rw [← coe_pushforwardP2]; exact idLp_ae_eq (pushforwardP2 η S)
      filter_upwards [compLp_ae_eq S (idLp (pushforwardP2 η S)),
        ae_of_ae_map (Lp.aestronglyMeasurable S).aemeasurable hid] with x hx hy
      rw [hx, Function.comp_apply, hy]
    rw [wassersteinBregmanDiv_def]
    dsimp only [Fp]
    rw [halfSecondMoment_pushforwardP2, halfSecondMoment_pushforwardP2, hcomp,
      inner_smul_left, RCLike.conj_to_real, inner_sub_right, real_inner_self_eq_norm_sq,
      norm_sub_sq_real, real_inner_comm S T]
    ring
  have hFp_tc_glob : IsTotallyConvex 2 Fp := by
    rw [isTotallyConvex_iff]
    intro η T S
    rw [hFp_breg]; linarith
  have hFm_tc_glob : IsTotallyConvex 1 Fm := by
    rw [isTotallyConvex_iff]
    intro η T S
    dsimp only [Fm]
    rw [wassersteinBregmanDiv_halfSecondMoment]
  have hseq : IsWCCCPSeq Fp Fm μSeq TSeq := by
    refine isWCCCPSeq_of_forall fun k ↦ ?_
    rw [isWCCCPStep_iff]
    refine ⟨fun S _ ↦ ?_, ?_⟩
    · change wcccpSubObj Fp Fm (μSeq k) (TSeq k) ≤ wcccpSubObj Fp Fm (μSeq k) S
      rw [wcccpSubObj_def, wcccpSubObj_def]
      dsimp only [Fp, Fm, TSeq]
      rw [halfSecondMoment_pushforwardP2, halfSecondMoment_pushforwardP2,
        wassersteinGrad_halfSecondMoment]
      have hsq : ‖S - (1 / 2 : ℝ) • idLp (μSeq k)‖ ^ 2 =
          ‖S‖ ^ 2 - inner ℝ (idLp (μSeq k)) S + (1 / 4 : ℝ) * ‖idLp (μSeq k)‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
          inner_smul_right, real_inner_comm S (idLp (μSeq k))]
        ring
      have htk : ‖(1 / 2 : ℝ) • idLp (μSeq k)‖ ^ 2 = (1 / 4 : ℝ) * ‖idLp (μSeq k)‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; ring
      have hin1 : inner ℝ (idLp (μSeq k)) ((1 / 2 : ℝ) • idLp (μSeq k) - idLp (μSeq k)) =
          -(1 / 2 : ℝ) * ‖idLp (μSeq k)‖ ^ 2 := by
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
      have hin2 : inner ℝ (idLp (μSeq k)) (S - idLp (μSeq k)) =
          inner ℝ (idLp (μSeq k)) S - ‖idLp (μSeq k)‖ ^ 2 := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
      rw [htk, hin1, hin2]
      nlinarith [sq_nonneg ‖S - (1 / 2 : ℝ) • idLp (μSeq k)‖]
    · apply TauCeti.WassersteinSpace.ext
      apply ProbabilityMeasure.toMeasure_injective
      rw [coe_pushforwardP2, coe_diracP2]
      have hae : (TSeq k : Euc 1 → Euc 1) =ᵐ[(μSeq k : Measure (Euc 1))]
          fun y : Euc 1 ↦ (1 / 2 : ℝ) • y := by
        filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (idLp (μSeq k)), idLp_ae_eq (μSeq k)]
          with y hsm hid
        rw [hsm, Pi.smul_apply, hid, id_eq]
      have hf_meas : Measurable (fun y : Euc 1 ↦ (1 / 2 : ℝ) • y) :=
        (continuous_id'.const_smul (1 / 2 : ℝ)).measurable
      rw [Measure.map_congr hae, coe_diracP2, Measure.map_dirac' hf_meas]
      congr 1
      dsimp only [xSeq]
      rw [smul_smul]
      congr 1
      ring
  let proj0 : Euc 1 →L[ℝ] ℝ := innerSL ℝ e₁
  have hproj0_apply : ∀ v : Euc 1, proj0 v = v 0 := fun v ↦ by
    simp [proj0, e₁, EuclideanSpace.inner_single_left]
  have hΩ_comp : IsCompact Ω := by
    have heq : Ω = proj0 ⁻¹' Set.Icc (-1 : ℝ) 1 := by
      ext x; simp [Ω, hproj0_apply]
    have hclosed : IsClosed Ω := by
      rw [heq]; exact isClosed_Icc.preimage proj0.continuous
    refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_sq : ‖x‖ ^ 2 = (x 0) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp
    have habs : (x 0) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    nlinarith [norm_nonneg x]
  have hΩ_conv : Convex ℝ Ω := by
    intro x hx y hy a b ha hb hab
    simp only [Ω, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  have hx_mem : ∀ k : ℕ, xSeq k ∈ Ω := fun k ↦ by
    have hp_nn : 0 ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
    have hp_le : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k ≤ 1 := by
      have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hxk_0 : (xSeq k) 0 = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
      simp [xSeq, he₁_0]
    change -1 ≤ (xSeq k) 0 ∧ (xSeq k) 0 ≤ 1
    rw [hxk_0]
    exact ⟨by linarith, hp_le⟩
  have hFp_lip_all : ∀ (μ : P2 1) (T : Lp (Euc 1) 2 (μ : Measure (Euc 1))),
      ‖compLp T (wassersteinGrad Fp (pushforwardP2 μ T)) - wassersteinGrad Fp μ‖ ≤
        2 * ‖T - idLp μ‖ := fun μ T ↦ by
    have hcomp : compLp T (wassersteinGrad Fp (pushforwardP2 μ T)) = (2 : ℝ) • T := by
      rw [hFp_grad, compLp_smul]
      congr 1
      ext1
      have hid : ∀ᵐ y ∂((μ : Measure (Euc 1)).map T),
          (idLp (pushforwardP2 μ T) : Euc 1 → Euc 1) y = y := by
        rw [← coe_pushforwardP2]; exact idLp_ae_eq (pushforwardP2 μ T)
      filter_upwards [compLp_ae_eq T (idLp (pushforwardP2 μ T)),
        ae_of_ae_map (Lp.aestronglyMeasurable T).aemeasurable hid] with x hx hy
      rw [hx, Function.comp_apply, hy]
    rw [hcomp, hFp_grad, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two]
  have hF_cont : Continuous F := by
    have heq : F = fun η : P2 1 ↦ (1 / 2 : ℝ) * dist η ν ^ 2 :=
      funext halfSecondMoment_eq_half_dist_sq
    rw [heq]
    exact continuous_const.mul ((continuous_id.dist continuous_const).pow 2)
  have hgrad_eq_dist : ∀ η : P2 1, ‖wassersteinGrad F η‖ = dist η ν := fun η ↦ by
    dsimp only [F, ν]
    rw [wassersteinGrad_halfSecondMoment, dist_diracP2_zero_eq_norm_idLp]
  have hgrad_cont : Continuous (fun η : P2 1 ↦ ‖wassersteinGrad F η‖) := by
    simp_rw [hgrad_eq_dist]
    exact continuous_id.dist continuous_const
  have hinit_dist : dist (μSeq 0) ν = 1 / 4 := by
    rw [dist_diracP2_zero_eq_norm_idLp]
    have hsq : ‖idLp (μSeq 0)‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
      rw [norm_Lp_sq_eq_integral,
        integral_congr_ae ((idLp_ae_eq (μSeq 0)).mono fun y hy ↦ by rw [hy, id_eq]),
        coe_diracP2, integral_dirac]
      simp [xSeq, norm_smul, he₁_norm]
    nlinarith [norm_nonneg (idLp (μSeq 0))]
  have hassump : LocalInitAssumption Ω ν F Fp Fm 1 2 2 (μSeq 0) :=
    { hΩ_comp := hΩ_comp
      hΩ_conv := hΩ_conv
      hν := diracP2_mem_P2Supported (by simp [Ω])
      hμ₀ := diracP2_mem_P2Supported (hx_mem 0)
      hF := fun η ↦ by dsimp only [F, Fp, Fm]; ring
      hF_nonneg := fun η _ ↦ by dsimp only [F]; rw [halfSecondMoment_eq_half_dist_sq]; positivity
      hF_nu := by dsimp only [F, ν]; rw [halfSecondMoment_eq_half_dist_sq]; simp
      hlamp := zero_le_one
      hlamm := zero_le_two
      hsum := by norm_num
      hFp_tc := hFp_tc_glob.to_on _
      hFm_tc := hFm_tc_glob.to_on _
      hL := zero_le_two
      hFp_lip := fun μ _ T _ ↦ hFp_lip_all μ T
      hF_lsc := hF_cont.lowerSemicontinuous.lowerSemicontinuousOn _
      hgrad_lsc := hgrad_cont.lowerSemicontinuous.lowerSemicontinuousOn _
      hcrit_gap := fun μ _ hne hgrad0 ↦ by
        rw [hgrad_eq_dist, dist_eq_zero] at hgrad0
        exact False.elim (hne hgrad0) }
  have hconv_w2 : Tendsto μSeq atTop (𝓝 ν) :=
    (prop_convcompact hassump hseq (fun k ↦ diracP2_mem_P2Supported (hx_mem (k + 1)))
      (fun k ↦ hFp_lift (μSeq k) (TSeq k))
      (fun k ↦ isWDifferentiableAt_iff.2
        ⟨_, (isWassersteinGradAt_halfSecondMoment (μSeq k)).const_mul 2⟩)
      (fun k ↦ isWDifferentiableAt_iff.2
        ⟨_, isWassersteinGradAt_halfSecondMoment (μSeq k)⟩)).2.2
  obtain ⟨_, _, _, hlin_F, hlin_dist, _⟩ :=
    prop_convnoncompact (F := F) (r := 1) (c := 1 / 2) (lamp := 2) (lamm := 1) (L := 2) (m := 1)
      zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) zero_lt_one
      (fun η ↦ by dsimp only [F, Fp, Fm]; ring)
      hFp_tc_glob hFm_tc_glob
      (fun η _ ↦ by dsimp only [F, ν]; rw [halfSecondMoment_eq_half_dist_sq])
      hseq
      (fun k ↦ hFp_lift (μSeq k) (TSeq k))
      (fun k ↦ isWDifferentiableAt_iff.2
        ⟨_, (isWassersteinGradAt_halfSecondMoment (μSeq k)).const_mul 2⟩)
      (fun k ↦ isWDifferentiableAt_iff.2
        ⟨_, isWassersteinGradAt_halfSecondMoment (μSeq k)⟩)
      (fun k ↦ hFp_lip_all (μSeq k) (TSeq k))
      (by rw [hinit_dist]; norm_num)
      (by dsimp only [F]; rw [halfSecondMoment_eq_half_dist_sq, hinit_dist]; norm_num)
      (fun η _ _ ↦ by
        dsimp only [F, ν]
        rw [halfSecondMoment_eq_half_dist_sq, hgrad_eq_dist]
        ring_nf
        exact le_rfl)
  have hq_eq : (1 - (2 + 1 : ℝ) * 1 / 2 ^ 2) = (1 / 4 : ℝ) := by norm_num
  rw [hq_eq] at hlin_F hlin_dist
  exact ⟨hμ0_ne, hseq, hassump, hlin_F, hlin_dist, hconv_w2⟩

end NonVacuity

end Papers.arxiv_2606_27767
