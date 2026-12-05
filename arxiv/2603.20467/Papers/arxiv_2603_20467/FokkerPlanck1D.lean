module

/-
Source paper attribution (adapted work):
- Title: Goal-oriented learning of stochastic dynamical systems using error bounds on path-space
  observables
- Authors: Joanna Zou, Han Cheng Lie, Youssef Marzouk
- Copyright: Copyright (c) 2026 Joanna Zou, Han Cheng Lie, Youssef Marzouk (retained under
  CC BY 4.0)
- Source: https://arxiv.org/abs/2603.20467 (arXiv:2603.20467v2)
- License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer of Warranties: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0).
- Adaptation Notice: AI-generated Lean 4 formalization adapted from the source preprint.
  No endorsement by or affiliation with the original authors or copyright holders is implied.
-/

public import Papers.arxiv_2603_20467.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# One-Dimensional Stationary Fokker–Planck Equation and Uniqueness

This module establishes two general one-dimensional stationary Fokker–Planck results on
`StateSpace 1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `isStationaryFokkerPlanck_oneD`: verifies `IsStationaryFokkerPlanck b σ π` when the 1D density
  satisfies `π' = 2 b π` via integration by parts against `C_c²` test functions.
- `unique_isStationaryFokkerPlanck_oneD`: proves `L¹(ℝ)` uniqueness (up to Lebesgue-a.e. equality)
  of the stationary Fokker–Planck density for uniformly elliptic 1D diffusions with bounded
  strictly positive reference density via test-function integration and Du Bois–Reymond's lemma.
-/

public section

namespace Papers.arxiv_2603_20467

open MeasureTheory Filter Set
open scoped ContDiff Topology

section OneDFokkerPlanckHelpers

private noncomputable def e0 : StateSpace 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

private noncomputable def lift1CLM : ℝ →L[ℝ] StateSpace 1 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight e0

private noncomputable def proj0CLM : StateSpace 1 →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 1)

private lemma proj0_lift1 (r : ℝ) : (lift1CLM r).ofLp 0 = r := by
  simp [lift1CLM, e0]

private lemma lift1_proj0 (y : StateSpace 1) : lift1CLM (y.ofLp 0) = y := by
  ext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  exact proj0_lift1 (y.ofLp 0)

private lemma norm_lift1 (r : ℝ) : ‖lift1CLM r‖ = |r| := by
  have he0 : ‖e0‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e0]
  rw [lift1CLM, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, norm_smul,
    Real.norm_eq_abs, he0, mul_one]

private def fin1Equiv : StateSpace 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma mp_fin1 : MeasurePreserving (fun y : StateSpace 1 ↦ y.ofLp 0) volume volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

private lemma int_fin1 {g : ℝ → ℝ} :
    (∫ y : StateSpace 1, g (y.ofLp 0) ∂volume) = ∫ r : ℝ, g r ∂volume := by
  have h := fin1Equiv.measurableEmbedding.integral_map (μ := volume) g
  rw [show (fin1Equiv : StateSpace 1 → ℝ) = fun y ↦ y.ofLp 0 from rfl, mp_fin1.map_eq] at h
  exact h.symm

private lemma intbl_fin1 {g : ℝ → ℝ} :
    Integrable (fun y : StateSpace 1 ↦ g (y.ofLp 0)) volume ↔ Integrable g volume := by
  have h := fin1Equiv.measurableEmbedding.integrable_map_iff (μ := volume) (g := g)
  rw [show (fin1Equiv : StateSpace 1 → ℝ) = fun y ↦ y.ofLp 0 from rfl, mp_fin1.map_eq] at h
  exact h.symm

private lemma hasCompactSupport_comp_lift1 {ψ : StateSpace 1 → ℝ}
    (hψ : HasCompactSupport ψ) : HasCompactSupport (fun r : ℝ ↦ ψ (lift1CLM r)) := by
  obtain ⟨R, hR⟩ := hψ.isBounded.subset_closedBall (0 : StateSpace 1)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R)
    fun r hr ↦ ?_
  simpa [norm_lift1] using hR (subset_tsupport ψ hr)

private lemma hasCompactSupport_comp_proj0 {ψ1D : ℝ → ℝ}
    (hψ : HasCompactSupport ψ1D) : HasCompactSupport (fun y : StateSpace 1 ↦ ψ1D (y.ofLp 0)) := by
  obtain ⟨R, hR⟩ := hψ.isBounded.subset_closedBall (0 : ℝ)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : StateSpace 1) R) fun y hy ↦ ?_
  have hy_norm : ‖y‖ = |y.ofLp 0| := by
    conv_lhs => rw [← lift1_proj0 y]
    exact norm_lift1 (y.ofLp 0)
  simpa [hy_norm] using hR (subset_tsupport ψ1D hy)

private lemma subset_Ioo_of_hasCompactSupport {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    ∃ R : ℝ, 0 < R ∧ tsupport f ⊆ Set.Ioo (-R) R := by
  obtain ⟨R₀, hR₀⟩ := hf.isBounded.subset_ball (0 : ℝ)
  exact ⟨max R₀ 1, by positivity, fun r hr ↦
    abs_lt.mp (lt_of_lt_of_le (by simpa using hR₀ hr) (le_max_left _ _))⟩

private lemma deriv_hasCompactSupport {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (deriv f) := by
  obtain ⟨R, _, hR⟩ := subset_Ioo_of_hasCompactSupport hf
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R)
    fun r hr ↦ ?_
  by_contra hnot
  have hev : f =ᶠ[𝓝 r] 0 := Filter.eventuallyEq_of_mem
    ((isOpen_compl_iff.mpr (isClosed_tsupport f)).mem_nhds fun hts ↦
      hnot (by simp [(abs_lt.mpr (hR hts)).le]))
    fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  exact hr (by simp [hev.deriv_eq])

private lemma sdeGenerator_oneD {b : StateSpace 1 → StateSpace 1}
    {σ : StateSpace 1 → Matrix (Fin 1) (Fin 1) ℝ} {b1D : ℝ → ℝ}
    (hb : ∀ y, (b y).ofLp 0 = b1D (y.ofLp 0)) (hσ : ∀ y, σ y = 1)
    {ψ : StateSpace 1 → ℝ} (hψ : ContDiff ℝ 2 ψ) (y : StateSpace 1) :
    let ψ1D : ℝ → ℝ := fun r ↦ ψ (lift1CLM r)
    sdeGenerator b σ ψ y =
      b1D (y.ofLp 0) * deriv ψ1D (y.ofLp 0) + (1 / 2 : ℝ) * deriv (deriv ψ1D) (y.ofLp 0) := by
  intro ψ1D
  have hψ1_diff : Differentiable ℝ ψ := hψ.differentiable (by decide)
  have h1 : lift1CLM 1 = e0 := by simp [lift1CLM]
  have hd1 (r : ℝ) : HasDerivAt ψ1D (fderiv ℝ ψ (lift1CLM r) e0) r := by
    have hc := (hψ1_diff (lift1CLM r)).hasFDerivAt.comp_hasDerivAt r
      (lift1CLM.hasDerivAt (x := r))
    simpa only [Function.comp_def, h1] using hc
  have hderiv1 : deriv ψ1D = fun r ↦ fderiv ℝ ψ (lift1CLM r) e0 :=
    funext fun r ↦ (hd1 r).deriv
  have hdψ_cd : ContDiff ℝ 1 (fun z ↦ fderiv ℝ ψ z e0) :=
    (hψ.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  have hd2 (r : ℝ) :
      HasDerivAt (deriv ψ1D) (fderiv ℝ (fun z ↦ fderiv ℝ ψ z e0) (lift1CLM r) e0) r := by
    rw [hderiv1]
    have hc := (hdψ_cd.differentiable one_ne_zero (lift1CLM r)).hasFDerivAt.comp_hasDerivAt r
      (lift1CLM.hasDerivAt (x := r))
    simpa only [Function.comp_def, h1] using hc
  have hb_vec : b y = b1D (y.ofLp 0) • e0 := by
    rw [← lift1_proj0 (b y), hb y]; rfl
  have hf_b : fderiv ℝ ψ y (b y) = b1D (y.ofLp 0) * deriv ψ1D (y.ofLp 0) := by
    rw [hb_vec, map_smul, smul_eq_mul, hderiv1]; dsimp only; rw [lift1_proj0]
  have hcov : diffusionCov σ y 0 0 = 1 := by simp [diffusionCov_apply, hσ y]
  have hd2_y : fderiv ℝ (fun z ↦ fderiv ℝ ψ z e0) y e0 = deriv (deriv ψ1D) (y.ofLp 0) := by
    have h := (hd2 (y.ofLp 0)).deriv
    rw [lift1_proj0] at h
    exact h.symm
  rw [sdeGenerator_apply, Fin.sum_univ_one, Fin.sum_univ_one, hf_b, hcov, one_mul]
  change b1D (y.ofLp 0) * deriv ψ1D (y.ofLp 0) +
      (1 / 2 : ℝ) * fderiv ℝ (fun z ↦ fderiv ℝ ψ z e0) y e0 =
    b1D (y.ofLp 0) * deriv ψ1D (y.ofLp 0) + (1 / 2 : ℝ) * deriv (deriv ψ1D) (y.ofLp 0)
  rw [hd2_y]

private lemma integral_deriv_eq_zero_of_hasCompactSupport {F : ℝ → ℝ}
    (hF_cd : ContDiff ℝ 1 F) (hF_cs : HasCompactSupport F) :
    ∫ r : ℝ, deriv F r ∂volume = 0 := by
  obtain ⟨R, _, hR⟩ := subset_Ioo_of_hasCompactSupport hF_cs
  have hzero_out : ∀ r : ℝ, R ≤ |r| → F r = 0 := fun r hr ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ (abs_lt.mpr (hR hmem)).not_ge hr
  have hbot : Tendsto F atBot (𝓝 0) := tendsto_const_nhds.congr'
    (eventually_atBot.mpr ⟨-R, fun r hr ↦
      (hzero_out r (by rw [abs_of_nonpos (by linarith)]; linarith)).symm⟩)
  have htop : Tendsto F atTop (𝓝 0) := tendsto_const_nhds.congr'
    (eventually_atTop.mpr ⟨R, fun r hr ↦
      (hzero_out r (by rw [abs_of_nonneg (by linarith)]; exact hr)).symm⟩)
  simpa using MeasureTheory.integral_of_hasDerivAt_of_tendsto
    (fun r ↦ (hF_cd.differentiable one_ne_zero r).hasDerivAt)
    ((hF_cd.continuous_deriv le_rfl).integrable_of_hasCompactSupport
      (deriv_hasCompactSupport hF_cs))
    hbot htop

private lemma integrable_mul_of_hasCompactSupport {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_cs : HasCompactSupport f) (hg_loc : LocallyIntegrable g volume) :
    Integrable (fun r ↦ f r * g r) volume := by
  obtain ⟨R, _, hR⟩ := subset_Ioo_of_hasCompactSupport hf_cs
  have hon : IntegrableOn (fun r ↦ f r * g r) (Metric.closedBall (0 : ℝ) R) volume :=
    ((hg_loc.integrableOn_isCompact (isCompact_closedBall (0 : ℝ) R)).mul_continuousOn
      hf_cont.continuousOn (isCompact_closedBall (0 : ℝ) R)).congr_fun
      (fun r _ ↦ mul_comm _ _) measurableSet_closedBall
  refine (integrableOn_iff_integrable_of_support_subset (s := Metric.closedBall (0 : ℝ) R)
    fun r hr ↦ ?_).mp hon
  simpa using (abs_lt.mpr (hR (subset_tsupport f (Function.support_mul_subset_left f g hr)))).le

private lemma antideriv_aux {h : ℝ → ℝ}
    (hh_cont : Continuous h) (hh_cs : HasCompactSupport h) (hh_zero : ∫ r, h r ∂volume = 0) :
    ∃ G : ℝ → ℝ, HasCompactSupport G ∧ ∀ r, HasDerivAt G (h r) r := by
  obtain ⟨R, _, hR⟩ := subset_Ioo_of_hasCompactSupport hh_cs
  let G : ℝ → ℝ := fun x ↦ ∫ r in (-R)..x, h r
  have hderiv : ∀ x : ℝ, HasDerivAt G (h x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable (-R) x)
      (hh_cont.stronglyMeasurableAtFilter _ _) hh_cont.continuousAt
  refine ⟨G, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R)
    fun x hx ↦ ?_, hderiv⟩
  by_contra hnot
  rcases lt_abs.mp (lt_of_not_ge (by simpa using hnot)) with hx_gt | hlt
  · have hsub : Function.support h ⊆ Set.Ioc (-R) x := fun r hr ↦ by
      have hmem := hR (subset_tsupport h hr)
      exact ⟨hmem.1, hmem.2.le.trans hx_gt.le⟩
    have hint_eq : G x = ∫ r, h r ∂volume := by
      dsimp only [G]
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦
        Function.notMem_support.mp fun hs ↦ hr (hsub hs)
    exact hx (hint_eq.trans hh_zero)
  · have hx_lt : x < -R := by linarith
    have hzero : G x = 0 := by
      dsimp only [G]
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r hr ↦ ?_,
        intervalIntegral.integral_zero]
      rw [Set.uIcc_of_ge hx_lt.le] at hr
      exact image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(hR hm).1, hr.2]
    exact hx hzero

private lemma exists_unit_bump {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ r, 0 < w r) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ ∫ r, η r * w r ∂volume = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hbw_int : Integrable (fun r ↦ b r * w r) volume :=
    (b.continuous.mul hw_cont).integrable_of_hasCompactSupport b.hasCompactSupport.mul_right
  have hsupp : Function.support (fun r ↦ b r * w r) = Metric.ball (0 : ℝ) b.rOut := by
    ext r; simp [Function.mem_support, (hw_pos r).ne', b.support_eq]
  have hZ_pos : 0 < ∫ r, b r * w r ∂volume := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (.of_forall fun r ↦ mul_nonneg b.nonneg (hw_pos r).le) hbw_int, hsupp]
    exact Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by norm_num)⟩
  let Z : ℝ := ∫ r, b r * w r ∂volume
  refine ⟨fun r ↦ Z⁻¹ * b r, contDiff_const.mul b.contDiff,
    b.hasCompactSupport.comp_left (mul_zero _), ?_⟩
  simp_rw [mul_assoc, integral_const_mul]
  exact inv_mul_cancel₀ hZ_pos.ne'

end OneDFokkerPlanckHelpers

/-- **1D Stationary Fokker–Planck Existence**: if a nonnegative normalized `L¹(ℝ)` density `π1D`
solves `(π1D)' = 2 b1D π1D` pointwise on `ℝ`, then `y ↦ π1D (y.ofLp 0)` solves the weak
stationary Fokker–Planck equation `IsStationaryFokkerPlanck b σ` on `StateSpace 1`. -/
theorem isStationaryFokkerPlanck_oneD
    (b : StateSpace 1 → StateSpace 1)
    (σ : StateSpace 1 → Matrix (Fin 1) (Fin 1) ℝ)
    (b1D π1D : ℝ → ℝ)
    (hb : ∀ y, (b y).ofLp 0 = b1D (y.ofLp 0))
    (hσ : ∀ y, σ y = 1)
    (hb_cont : Continuous b1D)
    (hπ_nn : ∀ r, 0 ≤ π1D r)
    (hπ_int : Integrable π1D volume)
    (hπ_one : ∫ r, π1D r ∂volume = 1)
    (hπ_deriv : ∀ r, HasDerivAt π1D (2 * b1D r * π1D r) r) :
    IsStationaryFokkerPlanck b σ (fun y ↦ π1D (y.ofLp 0)) := by
  rw [isStationaryFokkerPlanck_def]
  refine ⟨fun y ↦ hπ_nn (y.ofLp 0), intbl_fin1.mpr hπ_int, by rw [int_fin1, hπ_one], ?_⟩
  intro ψ hψ_cd hψ_cs
  let ψ1D : ℝ → ℝ := fun r ↦ ψ (lift1CLM r)
  have hψ1_cd : ContDiff ℝ 2 ψ1D := hψ_cd.comp lift1CLM.contDiff
  have hπ_diff : Differentiable ℝ π1D := fun r ↦ (hπ_deriv r).differentiableAt
  have hπ_cd1 : ContDiff ℝ 1 π1D := contDiff_one_iff_deriv.mpr ⟨hπ_diff, by
    rw [show deriv π1D = fun r ↦ 2 * b1D r * π1D r from funext fun r ↦ (hπ_deriv r).deriv]
    exact (continuous_const.mul hb_cont).mul hπ_diff.continuous⟩
  have hdψ_cd1 : ContDiff ℝ 1 (deriv ψ1D) := (contDiff_succ_iff_deriv.mp hψ1_cd).2.2
  let F : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * (deriv ψ1D r * π1D r)
  have hF_deriv : ∀ r : ℝ,
      deriv F r = (b1D r * deriv ψ1D r + (1 / 2 : ℝ) * deriv (deriv ψ1D) r) * π1D r := by
    intro r
    have hd_prod :=
      ((hdψ_cd1.differentiable one_ne_zero r).hasDerivAt.mul (hπ_deriv r)).const_mul (1 / 2 : ℝ)
    rw [show F = fun y ↦ (1 / 2 : ℝ) * (deriv ψ1D * π1D) y from rfl, hd_prod.deriv]
    ring
  rw [show (fun y : StateSpace 1 ↦ sdeGenerator b σ ψ y * π1D (y.ofLp 0)) =
      fun y ↦ deriv F (y.ofLp 0) from funext fun y ↦ by
    rw [sdeGenerator_oneD hb hσ hψ_cd y, hF_deriv (y.ofLp 0)], int_fin1]
  have hF_cs : HasCompactSupport F :=
    (deriv_hasCompactSupport (hasCompactSupport_comp_lift1 hψ_cs)).mul_right.comp_left (mul_zero _)
  exact integral_deriv_eq_zero_of_hasCompactSupport
    (contDiff_const.mul (hdψ_cd1.mul hπ_cd1)) hF_cs

/-- **1D Stationary Fokker–Planck Uniqueness**: under the hypotheses of
`isStationaryFokkerPlanck_oneD` together with strict positivity `0 < π1D r` and an upper bound
`π1D r ≤ C`, every weak stationary Fokker–Planck probability density `ρ` on `StateSpace 1` agrees
Lebesgue-almost everywhere with `y ↦ π1D (y.ofLp 0)`. -/
theorem unique_isStationaryFokkerPlanck_oneD
    (b : StateSpace 1 → StateSpace 1)
    (σ : StateSpace 1 → Matrix (Fin 1) (Fin 1) ℝ)
    (b1D π1D : ℝ → ℝ)
    (hb : ∀ y, (b y).ofLp 0 = b1D (y.ofLp 0))
    (hσ : ∀ y, σ y = 1)
    (hb_cont : Continuous b1D)
    (hπ_nn : ∀ r, 0 ≤ π1D r)
    (hπ_int : Integrable π1D volume)
    (hπ_one : ∫ r, π1D r ∂volume = 1)
    (hπ_deriv : ∀ r, HasDerivAt π1D (2 * b1D r * π1D r) r)
    (hπ_pos : ∀ r, 0 < π1D r)
    (hπ_bdd : ∃ C : ℝ, ∀ r, π1D r ≤ C) :
    ∀ ρ : StateSpace 1 → ℝ, IsStationaryFokkerPlanck b σ ρ →
      ρ =ᵐ[volume] (fun y ↦ π1D (y.ofLp 0)) := by
  intro ρ hρ
  rw [isStationaryFokkerPlanck_def] at hρ
  rcases hρ with ⟨hρ_nn, hρ_int, hρ_one, hρ_fp⟩
  let ρ1D : ℝ → ℝ := fun r ↦ ρ (lift1CLM r)
  have hρ_eq : ρ = fun y ↦ ρ1D (y.ofLp 0) := funext fun y ↦ by
    dsimp only [ρ1D]; rw [lift1_proj0 y]
  have hρ1D_nn : ∀ r, 0 ≤ ρ1D r := fun r ↦ hρ_nn (lift1CLM r)
  have hρ1D_int : Integrable ρ1D volume := intbl_fin1.mp (hρ_eq ▸ hρ_int)
  have hρ1D_one : ∫ r, ρ1D r ∂volume = 1 := by rw [← int_fin1, ← hρ_eq, hρ_one]
  have hπ_diff : Differentiable ℝ π1D := fun r ↦ (hπ_deriv r).differentiableAt
  have hπ_cont : Continuous π1D := hπ_diff.continuous
  have hπ_cd1 : ContDiff ℝ 1 π1D := contDiff_one_iff_deriv.mpr ⟨hπ_diff, by
    rw [show deriv π1D = fun r ↦ 2 * b1D r * π1D r from funext fun r ↦ (hπ_deriv r).deriv]
    exact (continuous_const.mul hb_cont).mul hπ_cont⟩
  have hinv_cont : Continuous (fun r ↦ (π1D r)⁻¹) := hπ_cont.inv₀ fun r ↦ (hπ_pos r).ne'
  let q : ℝ → ℝ := fun r ↦ ρ1D r / π1D r
  have hq_loc : LocallyIntegrable q volume := hρ1D_int.locallyIntegrable.mul_continuous hinv_cont
  have hkey : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ r, g r / π1D r ∂volume = 0 → ∫ r, deriv g r * q r ∂volume = 0 := by
    intro g hg_cd hg_cs hg_zero
    have hh_cd1 : ContDiff ℝ 1 (fun r ↦ g r / π1D r) :=
      (hg_cd.of_le (by decide)).div hπ_cd1 fun r ↦ (hπ_pos r).ne'
    obtain ⟨ψ1D, hψ1_cs, hψ1_deriv⟩ := antideriv_aux hh_cd1.continuous hg_cs.mul_right hg_zero
    have hψ1_cd : ContDiff ℝ 2 ψ1D := (contDiff_succ_iff_deriv (n := (1 : ℕ))).mpr
      ⟨fun x ↦ (hψ1_deriv x).differentiableAt, fun hne ↦ absurd hne WithTop.coe_ne_top,
        by rw [funext fun x ↦ (hψ1_deriv x).deriv]; exact hh_cd1⟩
    let ψ : StateSpace 1 → ℝ := fun y ↦ ψ1D (y.ofLp 0)
    have hψ_cd : ContDiff ℝ 2 ψ := hψ1_cd.comp proj0CLM.contDiff
    have hψ_comp : (fun r ↦ ψ (lift1CLM r)) = ψ1D := funext fun r ↦ by simp [ψ, proj0_lift1]
    have hfp := hρ_fp ψ hψ_cd (hasCompactSupport_comp_proj0 hψ1_cs)
    rw [hρ_eq] at hfp
    have hident : ∀ r : ℝ,
        sdeGenerator b σ ψ (lift1CLM r) * ρ1D r = (1 / 2 : ℝ) * (deriv g r * q r) := by
      intro r
      have hsde := sdeGenerator_oneD hb hσ hψ_cd (lift1CLM r)
      rw [proj0_lift1, hψ_comp] at hsde
      have hhd : HasDerivAt (deriv ψ1D) (deriv (deriv ψ1D) r) r :=
        ((contDiff_succ_iff_deriv.mp hψ1_cd).2.2.differentiable one_ne_zero r).hasDerivAt
      have hgd : HasDerivAt g
          (deriv (deriv ψ1D) r * π1D r + deriv ψ1D r * (2 * b1D r * π1D r)) r := by
        rw [show g = fun s ↦ deriv ψ1D s * π1D s from funext fun s ↦ by
          rw [(hψ1_deriv s).deriv]; exact (div_mul_cancel₀ (g s) (hπ_pos s).ne').symm]
        exact hhd.mul (hπ_deriv r)
      rw [hsde, hgd.deriv]
      dsimp only [q]
      field_simp [(hπ_pos r).ne']
      ring
    rw [show (fun y : StateSpace 1 ↦ sdeGenerator b σ ψ y * ρ1D (y.ofLp 0)) =
        fun y ↦ (1 / 2 : ℝ) * (deriv g (y.ofLp 0) * q (y.ofLp 0)) from funext fun y ↦ by
      have h := hident (y.ofLp 0); rwa [lift1_proj0] at h] at hfp
    rw [int_fin1 (g := fun r ↦ (1 / 2 : ℝ) * (deriv g r * q r)), integral_const_mul] at hfp
    linarith
  obtain ⟨η, hη_cd, hη_cs, hη_one⟩ := exists_unit_bump hinv_cont fun r ↦ inv_pos.mpr (hπ_pos r)
  let C₀ : ℝ := ∫ r, deriv η r * q r ∂volume
  have hstep1 : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ r, deriv g r * q r ∂volume = C₀ * ∫ r, g r / π1D r ∂volume := by
    intro g hg_cd hg_cs
    let c : ℝ := ∫ r, g r / π1D r ∂volume
    let gTilde : ℝ → ℝ := fun r ↦ g r - c * η r
    have hg_div_int : Integrable (fun r ↦ g r / π1D r) volume :=
      (hg_cd.continuous.mul hinv_cont).integrable_of_hasCompactSupport hg_cs.mul_right
    have hη_div_int : Integrable (fun r ↦ η r / π1D r) volume :=
      (hη_cd.continuous.mul hinv_cont).integrable_of_hasCompactSupport hη_cs.mul_right
    have hgTilde_zero : ∫ r, gTilde r / π1D r ∂volume = 0 := by
      simp_rw [gTilde, sub_div, mul_div_assoc]
      rw [integral_sub hg_div_int (hη_div_int.const_mul c), integral_const_mul]
      dsimp only [c]; simp_rw [div_eq_mul_inv]; rw [hη_one, mul_one, sub_self]
    have h0 := hkey gTilde (hg_cd.sub (contDiff_const.mul hη_cd))
      (hg_cs.sub (hη_cs.comp_left (mul_zero _))) hgTilde_zero
    have hdg : ∀ r, deriv gTilde r = deriv g r - c * deriv η r := fun r ↦
      ((hg_cd.differentiable (by decide) r).hasDerivAt.sub
        ((hη_cd.differentiable (by decide) r).hasDerivAt.const_mul c)).deriv
    have hi1 : Integrable (fun r ↦ deriv g r * q r) volume :=
      integrable_mul_of_hasCompactSupport (hg_cd.continuous_deriv (by decide))
        (deriv_hasCompactSupport hg_cs) hq_loc
    have hi2 : Integrable (fun r ↦ deriv η r * q r) volume :=
      integrable_mul_of_hasCompactSupport (hη_cd.continuous_deriv (by decide))
        (deriv_hasCompactSupport hη_cs) hq_loc
    rw [show (fun r ↦ deriv gTilde r * q r) = fun r ↦ deriv g r * q r - c * (deriv η r * q r) from
      funext fun r ↦ by rw [hdg r]; ring,
      integral_sub hi1 (hi2.const_mul c), integral_const_mul] at h0
    linarith
  let F : ℝ → ℝ := fun x ↦ ∫ r in (0 : ℝ)..x, (π1D r)⁻¹
  have hF_deriv : ∀ x : ℝ, HasDerivAt F ((π1D x)⁻¹) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hinv_cont.intervalIntegrable 0 x)
      (hinv_cont.stronglyMeasurableAtFilter _ _) hinv_cont.continuousAt
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.mpr fun x ↦ (hF_deriv x).continuousAt
  have hibp : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ r, deriv g r * (q r + C₀ * F r) ∂volume = 0 := by
    intro g hg_cd hg_cs
    have hdg_cont : Continuous (deriv g) := hg_cd.continuous_deriv (by decide)
    have hdg_cs : HasCompactSupport (deriv g) := deriv_hasCompactSupport hg_cs
    obtain ⟨R, _, hR⟩ := subset_Ioo_of_hasCompactSupport hg_cs
    have hzero_out : ∀ r : ℝ, R ≤ |r| → F r * g r = 0 := fun r hr ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ (abs_lt.mpr (hR hm)).not_ge hr]
    have hparts := MeasureTheory.integral_mul_deriv_eq_deriv_mul
      (fun r _ ↦ hF_deriv r) (fun r _ ↦ (hg_cd.differentiable (by decide) r).hasDerivAt)
      ((hF_cont.mul hdg_cont).integrable_of_hasCompactSupport hdg_cs.mul_left)
      ((hinv_cont.mul hg_cd.continuous).integrable_of_hasCompactSupport hg_cs.mul_left)
      (tendsto_const_nhds.congr' (eventually_atBot.mpr ⟨-R, fun r hr ↦
        (hzero_out r (by rw [abs_of_nonpos (by linarith)]; linarith)).symm⟩))
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨R, fun r hr ↦
        (hzero_out r (by rw [abs_of_nonneg (by linarith)]; exact hr)).symm⟩))
    have hdgF : ∫ r, deriv g r * F r ∂volume = - ∫ r, g r / π1D r ∂volume := by
      rw [show (fun r ↦ deriv g r * F r) = fun r ↦ F r * deriv g r from funext fun _ ↦ mul_comm _ _,
        hparts]
      simp_rw [div_eq_inv_mul]; ring
    have hi_q : Integrable (fun r ↦ deriv g r * q r) volume :=
      integrable_mul_of_hasCompactSupport hdg_cont hdg_cs hq_loc
    have hi_F : Integrable (fun r ↦ deriv g r * F r) volume :=
      (hdg_cont.mul hF_cont).integrable_of_hasCompactSupport hdg_cs.mul_right
    rw [show (fun r ↦ deriv g r * (q r + C₀ * F r)) =
        fun r ↦ deriv g r * q r + C₀ * (deriv g r * F r) from funext fun _ ↦ by ring,
      integral_add hi_q (hi_F.const_mul C₀), integral_const_mul, hstep1 g hg_cd hg_cs, hdgF]
    ring
  obtain ⟨φ₀, hφ₀_cd, hφ₀_cs, hφ₀_one⟩ := exists_unit_bump continuous_const fun _ ↦ zero_lt_one
  simp_rw [mul_one] at hφ₀_one
  let C₁ : ℝ := ∫ r, φ₀ r * (q r + C₀ * F r) ∂volume
  have hqF_loc : LocallyIntegrable (fun r ↦ q r + C₀ * F r) volume :=
    hq_loc.add (continuous_const.mul hF_cont).locallyIntegrable
  have hae_diff : ∀ᵐ r : ℝ ∂volume, q r + C₀ * F r - C₁ = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hqF_loc.sub (locallyIntegrable_const C₁)) fun φ hφ_cd hφ_cs ↦ ?_
    let Iφ : ℝ := ∫ r, φ r ∂volume
    let h : ℝ → ℝ := fun r ↦ φ r - Iφ * φ₀ r
    have hh_cd : ContDiff ℝ ∞ h := hφ_cd.sub (contDiff_const.mul hφ₀_cd)
    have hh_cs : HasCompactSupport h := hφ_cs.sub (hφ₀_cs.comp_left (mul_zero _))
    have hφ_int : Integrable φ volume := hφ_cd.continuous.integrable_of_hasCompactSupport hφ_cs
    have hh_zero : ∫ r, h r ∂volume = 0 := by
      rw [integral_sub hφ_int ((hφ₀_cd.continuous.integrable_of_hasCompactSupport
        hφ₀_cs).const_mul Iφ), integral_const_mul, hφ₀_one, mul_one, sub_self]
    obtain ⟨g, hg_cs, hg_deriv⟩ := antideriv_aux hh_cd.continuous hh_cs hh_zero
    have hdg_eq : deriv g = h := funext fun r ↦ (hg_deriv r).deriv
    have hibp_g := hibp g (contDiff_infty_iff_deriv.mpr
      ⟨fun x ↦ (hg_deriv x).differentiableAt, by rw [hdg_eq]; exact hh_cd⟩) hg_cs
    rw [hdg_eq] at hibp_g
    have hi_φ : Integrable (fun r ↦ φ r * (q r + C₀ * F r)) volume :=
      integrable_mul_of_hasCompactSupport hφ_cd.continuous hφ_cs hqF_loc
    have hi_φ₀ : Integrable (fun r ↦ φ₀ r * (q r + C₀ * F r)) volume :=
      integrable_mul_of_hasCompactSupport hφ₀_cd.continuous hφ₀_cs hqF_loc
    simp_rw [smul_eq_mul, mul_sub]
    rw [integral_sub hi_φ (hφ_int.mul_const C₁), integral_mul_const]
    have hsub_int : ∫ r, (φ r - Iφ * φ₀ r) * (q r + C₀ * F r) ∂volume =
        (∫ r, φ r * (q r + C₀ * F r) ∂volume) - Iφ * C₁ := by
      rw [show (fun r ↦ (φ r - Iφ * φ₀ r) * (q r + C₀ * F r)) =
          fun r ↦ φ r * (q r + C₀ * F r) - Iφ * (φ₀ r * (q r + C₀ * F r)) from
        funext fun _ ↦ by ring, integral_sub hi_φ (hi_φ₀.const_mul Iφ), integral_const_mul]
    linarith [hibp_g, hsub_int]
  have hCF_le : ∀ r : ℝ, C₀ * F r ≤ C₁ := by
    have hae_nn : ∀ᵐ r : ℝ ∂volume, 0 ≤ C₁ - C₀ * F r := by
      filter_upwards [hae_diff] with r hr
      have hq_nn : 0 ≤ q r := div_nonneg (hρ1D_nn r) (hπ_nn r)
      linarith
    by_contra! ⟨r₀, hr₀⟩
    have hpos_m : 0 < volume {r : ℝ | C₁ - C₀ * F r < 0} :=
      (isOpen_lt (continuous_const.sub (continuous_const.mul hF_cont))
        continuous_const).measure_pos volume ⟨r₀, by simpa using hr₀⟩
    have hzero_m : volume {r : ℝ | ¬ (0 ≤ C₁ - C₀ * F r)} = 0 := ae_iff.mp hae_nn
    simp only [not_le] at hzero_m
    exact hpos_m.ne' hzero_m
  obtain ⟨C, hC⟩ := hπ_bdd
  have hC_pos : 0 < C := lt_of_lt_of_le (hπ_pos 0) (hC 0)
  have hF_nonneg : ∀ r : ℝ, 0 ≤ r → r * C⁻¹ ≤ F r := fun r hr ↦ by
    simpa [F] using intervalIntegral.integral_mono_on hr (intervalIntegrable_const (μ := volume))
      (hinv_cont.intervalIntegrable 0 r) fun u _ ↦ inv_anti₀ (hπ_pos u) (hC u)
  have hF_nonpos : ∀ r : ℝ, r ≤ 0 → F r ≤ r * C⁻¹ := fun r hr ↦ by
    have hle := intervalIntegral.integral_mono_on hr (intervalIntegrable_const (μ := volume))
      (hinv_cont.intervalIntegrable r 0) fun u _ ↦ inv_anti₀ (hπ_pos u) (hC u)
    have hsymm : F r = - ∫ u in r..(0 : ℝ), (π1D u)⁻¹ := intervalIntegral.integral_symm r 0
    simp only [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at hle
    linarith
  have hC₀ : C₀ = 0 := by
    rcases lt_trichotomy C₀ 0 with hneg | hzero | hpos
    · let r : ℝ := min 0 ((C₁ + 1) * C / C₀)
      have hmul : C₀ * ((C₁ + 1) * C / C₀) ≤ C₀ * r :=
        mul_le_mul_of_nonpos_left (min_le_right _ _) hneg.le
      have h1 : C₁ + 1 ≤ C₀ * (r * C⁻¹) := by
        calc C₁ + 1 = (C₀ * ((C₁ + 1) * C / C₀)) * C⁻¹ := by
              field_simp [hneg.ne, hC_pos.ne']
          _ ≤ (C₀ * r) * C⁻¹ := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hC_pos.le)
          _ = C₀ * (r * C⁻¹) := by ring
      have h2 := mul_le_mul_of_nonpos_left (hF_nonpos r (min_le_left _ _)) hneg.le
      linarith [hCF_le r]
    · exact hzero
    · let r : ℝ := max 0 ((C₁ + 1) * C / C₀)
      have hmul : C₀ * ((C₁ + 1) * C / C₀) ≤ C₀ * r :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hpos.le
      have h1 : C₁ + 1 ≤ C₀ * (r * C⁻¹) := by
        calc C₁ + 1 = (C₀ * ((C₁ + 1) * C / C₀)) * C⁻¹ := by
              field_simp [hpos.ne', hC_pos.ne']
          _ ≤ (C₀ * r) * C⁻¹ := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hC_pos.le)
          _ = C₀ * (r * C⁻¹) := by ring
      have h2 := mul_le_mul_of_nonneg_left (hF_nonneg r (le_max_left _ _)) hpos.le
      linarith [hCF_le r]
  have hae_mul : ∀ᵐ r : ℝ ∂volume, ρ1D r = C₁ * π1D r := by
    filter_upwards [hae_diff] with r hr
    have hqr : q r = C₁ := by rw [hC₀, zero_mul, add_zero, sub_eq_zero] at hr; exact hr
    exact (div_eq_iff (hπ_pos r).ne').mp hqr
  have hC₁ : C₁ = 1 := by
    have hzero : ∫ r, (ρ1D r - C₁ * π1D r) ∂volume = 0 :=
      integral_eq_zero_of_ae (hae_mul.mono fun r hr ↦ sub_eq_zero.mpr hr)
    rw [integral_sub hρ1D_int (hπ_int.const_mul C₁), integral_const_mul, hρ1D_one, hπ_one, mul_one,
      sub_eq_zero] at hzero
    exact hzero.symm
  have hae_1D : ∀ᵐ r : ℝ ∂volume, ρ1D r = π1D r :=
    hae_mul.mono fun r hr ↦ by rw [hr, hC₁, one_mul]
  rw [hρ_eq]
  exact mp_fin1.quasiMeasurePreserving.ae hae_1D

end Papers.arxiv_2603_20467
