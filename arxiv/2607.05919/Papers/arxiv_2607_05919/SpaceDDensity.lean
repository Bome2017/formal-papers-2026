/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Distribution
   solutions of a static dispersion Schrödinger equation", arXiv:2607.05919,
   https://arxiv.org/abs/2607.05919. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_05919/README.md.
-/

public import Papers.arxiv_2607_05919.Cutoff
public import Papers.arxiv_2607_05919.SpaceDCore

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Density of Test Functions in the Energy Space $\mathcal{D}$

This module proves that $C_0^\infty(\mathbb{R}^3)$ is dense in $\mathcal{D}$ with respect to
`SpaceD.normD a` and $L^6(\mathbb{R}^3)$ (`exists_ofTestFunction_normD_sub_lt`,
`exists_seq_ofTestFunction_tendsto_normD`), using mollification and the cutoff family
`cutoffRadius` from `Cutoff.lean`.

## Source correspondence

- §1 (`20236.tex:177-180`), §2 (`20236.tex:555-557`): `exists_ofTestFunction_normD_sub_lt`,
  `exists_seq_ofTestFunction_tendsto_normD`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05919

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TopologicalSpace
  Topology
open scoped Convolution ContDiff Distributions ENNReal Gradient RealInnerProductSpace

local instance instFactOneLeSixDensity : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instFactOneLeThreeDensity : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instFactOneLeTwoDensity : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance instHolderTripleSixThreeTwo : ENNReal.HolderTriple 6 3 2 := by
  refine ⟨?_⟩
  rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num

private lemma convolution_lsmul_comm {f g : EuclideanSpace ℝ (Fin 3) → ℝ} :
    f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g =
      g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
  ext x
  rw [convolution_def, convolution_def, ← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]

private lemma eLpNorm_tail_tendsto_zero {F : Type*} [NormedAddCommGroup F]
    {v : EuclideanSpace ℝ (Fin 3) → F} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hv : MemLp v p volume) :
    Tendsto (fun R : ℝ ↦ eLpNorm (Set.indicator {x | R ≤ ‖x‖} v) p volume) atTop (𝓝 0) := by
  set r := p.toReal
  have hrpos : 0 < r := ENNReal.toReal_pos hp0 hp_top
  have hint_norm : Integrable (fun x ↦ ‖v x‖ ^ r) volume := hv.integrable_norm_rpow hp0 hp_top
  have hmeas_norm : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖) :=
    continuous_norm.measurable
  have hclosed_tail : ∀ R : ℝ, MeasurableSet {x : EuclideanSpace ℝ (Fin 3) | R ≤ ‖x‖} :=
    fun R ↦ (isClosed_le continuous_const continuous_norm).measurableSet
  have hlim : Tendsto (fun R : ℝ ↦ ∫ x, Set.indicator {x | R ≤ ‖x‖} (fun y ↦ ‖v y‖ ^ r) x)
      atTop (𝓝 0) := by
    have h0 : (∫ _x : EuclideanSpace ℝ (Fin 3), (0 : ℝ)) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖v x‖ ^ r)
      (Eventually.of_forall fun R ↦
        hint_norm.aestronglyMeasurable.indicator (hclosed_tail R))
      (Eventually.of_forall fun R ↦ ae_of_all _ fun x ↦ ?_) hint_norm ?_
    · have hnn : 0 ≤ Set.indicator {x | R ≤ ‖x‖} (fun y ↦ ‖v y‖ ^ r) x :=
        Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) x
      rw [Real.norm_of_nonneg hnn]
      exact Set.indicator_le_self' (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) x
    · refine ae_of_all _ fun x ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop ‖x‖] with R hR
      rw [Set.indicator_of_notMem (by simpa using not_le.mpr hR)]
  have hlim_e : Tendsto (fun R : ℝ ↦ ENNReal.ofReal
      (∫ x, Set.indicator {x | R ≤ ‖x‖} (fun y ↦ ‖v y‖ ^ r) x) ^ r⁻¹) atTop (𝓝 0) := by
    have h0 : Tendsto (fun R : ℝ ↦ ENNReal.ofReal
        (∫ x, Set.indicator {x | R ≤ ‖x‖} (fun y ↦ ‖v y‖ ^ r) x)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hlim
    have hc : Continuous (fun t : ℝ≥0∞ ↦ t ^ r⁻¹) := ENNReal.continuous_rpow_const
    have hcomp := (hc.tendsto (0 : ℝ≥0∞)).comp h0
    rw [ENNReal.zero_rpow_of_pos (inv_pos.mpr hrpos)] at hcomp
    exact hcomp
  refine hlim_e.congr fun R ↦ ?_
  have hmem : MemLp (Set.indicator {x | R ≤ ‖x‖} v) p volume :=
    hv.indicator (hclosed_tail R).nullMeasurableSet
  have hint_nn : 0 ≤ ∫ x, ‖Set.indicator {y : EuclideanSpace ℝ (Fin 3) | R ≤ ‖y‖} v x‖ ^ r :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [hmem.eLpNorm_eq_integral_rpow_norm hp0 hp_top,
    ← ENNReal.ofReal_rpow_of_nonneg hint_nn (inv_nonneg.mpr hrpos.le)]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : R ≤ ‖x‖
  · simp [Set.indicator_of_mem (show x ∈ {y : EuclideanSpace ℝ (Fin 3) | R ≤ ‖y‖} from hx)]
  · simp [Set.indicator_of_notMem (show x ∉ {y : EuclideanSpace ℝ (Fin 3) | R ≤ ‖y‖} from hx),
      Real.zero_rpow hrpos.ne']

private lemma eLpNorm_cutoff_sub_one_smul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : EuclideanSpace ℝ (Fin 3) → F} (hv : AEStronglyMeasurable v volume)
    {R : ℝ} (hR : 0 < R) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ (cutoffRadius R x - 1) • v x) p volume ≤
      eLpNorm (Set.indicator {x | R ≤ ‖x‖} v) p volume := by
  have hm : AEStronglyMeasurable (fun x ↦ (cutoffRadius R x - 1) • v x) volume :=
    ((contDiff_cutoffRadius R).continuous.sub continuous_const).aestronglyMeasurable.smul hv
  refine eLpNorm_mono_eNorm hm fun x ↦ ?_
  by_cases hx : R ≤ ‖x‖
  · rw [Set.indicator_of_mem (show x ∈ {y : EuclideanSpace ℝ (Fin 3) | R ≤ ‖y‖} from hx),
      eNorm_smul, Real.eNorm_eq_ofReal_abs]
    have habs : |cutoffRadius R x - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [cutoffRadius_nonneg R x], by linarith [cutoffRadius_le_one R x]⟩
    calc ENNReal.ofReal |cutoffRadius R x - 1| * ‖v x‖ₑ
        ≤ ENNReal.ofReal 1 * ‖v x‖ₑ :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal habs) zero_le
      _ = ‖v x‖ₑ := by simp
  · push Not at hx
    rw [cutoffRadius_eq_one_of_norm_le hR hx.le, sub_self, zero_smul, eNorm_zero]
    exact zero_le

private lemma mollify_grad_eq (u : SpaceD) {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g) (hg_cs : HasCompactSupport g) :
    ∇ (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.sobolevFun) =
      g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.gradFun := by
  ext x i
  suffices hpt : ∇ (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.sobolevFun) x =
      (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.gradFun) x by rw [hpt]
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_gradient_left]
  have hv_eq : g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.sobolevFun =
      u.sobolevFun ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g :=
    convolution_lsmul_comm
  have hf := hg_cs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (u.memLp_six_sobolevFun.locallyIntegrable (by norm_num)) (hg_cd.of_le (by simp)) x
  have hconv_fd := (hg_cs.fderiv (𝕜 := ℝ)).convolutionExists_right
    ((ContinuousLinearMap.lsmul ℝ ℝ).precompR (EuclideanSpace ℝ (Fin 3)))
    (u.memLp_six_sobolevFun.locallyIntegrable (by norm_num))
    (hg_cd.continuous_fderiv (by simp)) x
  have hfd : fderiv ℝ (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.sobolevFun) x w =
      ∫ t, u.sobolevFun t * fderiv ℝ g (x - t) w := by
    rw [hv_eq, hf.fderiv, convolution_def, ContinuousLinearMap.integral_apply hconv_fd w]
    simp [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.lsmul_apply]
  let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ) :=
    ⟨fun t ↦ g (x - t), hg_cd.comp (contDiff_const.sub contDiff_id),
      hg_cs.comp_homeomorph (Homeomorph.subLeft x), fun _ _ ↦ trivial⟩
  have hψ_eval : ∀ t, (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) t = g (x - t) := fun _ ↦ rfl
  have hline : ∀ t, lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) t w =
      -(fderiv ℝ g (x - t) w) := fun t ↦ by
    have h1 := ((hg_cd.differentiable (by simp) (x - t)).hasFDerivAt.comp t
      ((hasFDerivAt_const x t).sub (hasFDerivAt_id t))).hasLineDerivAt w
    rw [show (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) = g ∘ (fun y ↦ x - y) from rfl, h1.lineDeriv]
    simp
  have hweak :=
    ((u.hasWeakFDerivOn_sobolevFun).hasWeakLineDerivOn
      w).integral_lineDeriv_smul_eq_neg_integral_smul ψ
  have hψ_rhs : ∫ t, (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) t * ⟪u.gradFun t, w⟫_ℝ =
      ⟪(g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.gradFun) x, w⟫_ℝ := by
    have hint := hg_cs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      hg_cd.continuous (u.memLp_two_gradFun.locallyIntegrable (by norm_num)) x
    have hcomm : ⟪∫ t, ((ContinuousLinearMap.lsmul ℝ ℝ) (g t)) (u.gradFun (x - t)), w⟫_ℝ =
        ⟪w, ∫ t, ((ContinuousLinearMap.lsmul ℝ ℝ) (g t)) (u.gradFun (x - t))⟫_ℝ :=
      real_inner_comm _ _
    rw [convolution_def, hcomm, ← integral_inner hint w,
      ← integral_sub_left_eq_self (fun t ↦ (ψ : _ → ℝ) t * ⟪u.gradFun t, w⟫_ℝ) volume x]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [hψ_eval, sub_sub_cancel, ContinuousLinearMap.lsmul_apply, real_inner_smul_right,
      real_inner_comm w]
  rw [hfd, ← hψ_rhs]
  calc ∫ t, u.sobolevFun t * fderiv ℝ g (x - t) w
      = -∫ t, lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) t w * u.sobolevFun t := by
        rw [← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only
        rw [hline]; ring
    _ = ∫ t, (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) t * ⟪u.gradFun t, w⟫_ℝ := by
        simpa [innerSL_apply_apply, smul_eq_mul] using neg_eq_iff_eq_neg.mpr hweak

private lemma mollify_laplacian_eq (u : SpaceD) {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g) (hg_cs : HasCompactSupport g) :
    Δ (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.sobolevFun) =
      g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.laplacianFun := by
  ext x
  have hv_eq : g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.sobolevFun =
      u.sobolevFun ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g :=
    convolution_lsmul_comm
  have hconv := hg_cs.laplacian_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (u.memLp_six_sobolevFun.locallyIntegrable (by norm_num)) (hg_cd.of_le (by simp))
  have hlv : Δ (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.sobolevFun) x =
      ∫ t, u.sobolevFun t * Δ g (x - t) := by
    rw [hv_eq, hconv]
    simp [convolution_def]
  let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ) :=
    ⟨fun t ↦ g (x - t), hg_cd.comp (contDiff_const.sub contDiff_id),
      hg_cs.comp_homeomorph (Homeomorph.subLeft x), fun _ _ ↦ trivial⟩
  have hψ_eval : ∀ t, (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) t = g (x - t) := fun _ ↦ rfl
  have hψ_lap : ∀ t, Δ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) t = Δ g (x - t) := fun t ↦ by
    have heq : (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) = fun w ↦ (fun z ↦ g (z + x)) ((-1 : ℝ) • w) := by
      ext w; simp [ψ, sub_eq_neg_add]
    rw [heq, TauCeti.laplacian_comp_smul_right (-1) (fun z ↦ g (z + x)),
      TauCeti.laplacian_comp_add_right]
    simp [sub_eq_neg_add]
  have hweak := u.integral_laplacian_mul_sobolevFun_eq_laplacian ψ
  have hrhs : ∫ t, (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) t * u.laplacianFun t =
      (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.laplacianFun) x := by
    rw [convolution_def, ← integral_sub_left_eq_self _ volume x]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [hψ_eval, sub_sub_cancel, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [hlv, ← hrhs]
  calc ∫ t, u.sobolevFun t * Δ g (x - t)
      = ∫ t, Δ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) t * u.sobolevFun t := by
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only
        rw [hψ_lap, mul_comm]
    _ = ∫ t, (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) t * u.laplacianFun t := hweak

private lemma exists_smooth_mollified_approx (u : SpaceD) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) v ∧ MemLp v 6 volume ∧ MemLp (∇ v) 2 volume ∧
        MemLp (Δ v) 2 volume ∧
        eLpNorm (v - u.sobolevFun) 6 volume < ENNReal.ofReal (δ / 2) ∧
        eLpNorm (∇ v - u.gradFun) 2 volume < ENNReal.ofReal (δ / 4) ∧
        eLpNorm (Δ v - u.laplacianFun) 2 volume < ENNReal.ofReal (δ / 4) := by
  set ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ContDiffBump.shrinking zero_lt_one
  have hρ_tend : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking zero_lt_one
  have hm0 : Tendsto (fun k ↦ eLpNorm ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      u.sobolevFun - u.sobolevFun) 6 volume) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_normed_convolution_sub (by norm_num) hρ_tend u.memLp_six_sobolevFun
  have hm1 : Tendsto (fun k ↦ eLpNorm ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      u.gradFun - u.gradFun) 2 volume) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_normed_convolution_sub (by norm_num) hρ_tend u.memLp_two_gradFun
  have hm2 : Tendsto (fun k ↦ eLpNorm ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      u.laplacianFun - u.laplacianFun) 2 volume) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_normed_convolution_sub (by norm_num) hρ_tend u.memLp_two_laplacianFun
  have hev : ∀ᶠ k in atTop,
      eLpNorm ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.sobolevFun -
        u.sobolevFun) 6 volume < ENNReal.ofReal (δ / 2) ∧
      eLpNorm ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.gradFun -
        u.gradFun) 2 volume < ENNReal.ofReal (δ / 4) ∧
      eLpNorm ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.laplacianFun -
        u.laplacianFun) 2 volume < ENNReal.ofReal (δ / 4) :=
    ((hm0.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))).and
      (hm1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity))))).and
      (hm2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity))))
      |>.mono fun _ h ↦ ⟨h.1.1, h.1.2, h.2⟩
  obtain ⟨k, hk0, hk1, hk2⟩ := hev.exists
  set g := (ρ k).normed (volume : Measure (EuclideanSpace ℝ (Fin 3)))
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := (ρ k).contDiff_normed
  have hg_cs : HasCompactSupport g := (ρ k).hasCompactSupport_normed
  set v : EuclideanSpace ℝ (Fin 3) → ℝ := g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.sobolevFun
  have hv_eq : v = u.sobolevFun ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g :=
    convolution_lsmul_comm
  have hv_cd : ContDiff ℝ (⊤ : ℕ∞) v := by
    rw [hv_eq]
    exact hg_cs.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (u.memLp_six_sobolevFun.locallyIntegrable (by norm_num)) hg_cd
  have hgrad_v : ∇ v = g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.gradFun :=
    mollify_grad_eq u hg_cd hg_cs
  have hlap_v : Δ v = g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.laplacianFun :=
    mollify_laplacian_eq u hg_cd hg_cs
  have hv_mem6 : MemLp v 6 volume := memLp_iff.mpr
    ((TauCeti.eLpNorm_normed_convolution_le (by norm_num) (ρ k) u.memLp_six_sobolevFun).trans_lt
      u.memLp_six_sobolevFun.eLpNorm_lt_top)
  have hgv_mem2 : MemLp (∇ v) 2 volume := by
    rw [hgrad_v]
    exact memLp_iff.mpr
      ((TauCeti.eLpNorm_normed_convolution_le (by norm_num) (ρ k) u.memLp_two_gradFun).trans_lt
        u.memLp_two_gradFun.eLpNorm_lt_top)
  have hlv_mem2 : MemLp (Δ v) 2 volume := by
    rw [hlap_v]
    exact memLp_iff.mpr
      ((TauCeti.eLpNorm_normed_convolution_le (by norm_num) (ρ k)
        u.memLp_two_laplacianFun).trans_lt u.memLp_two_laplacianFun.eLpNorm_lt_top)
  refine ⟨v, hv_cd, hv_mem6, hgv_mem2, hlv_mem2, hk0, ?_, ?_⟩
  · rwa [hgrad_v]
  · rwa [hlap_v]

private lemma exists_cutoff_testFunction_approx {v : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hv_cd : ContDiff ℝ (⊤ : ℕ∞) v) (hv_mem6 : MemLp v 6 volume)
    (hgv_mem2 : MemLp (∇ v) 2 volume) (hlv_mem2 : MemLp (Δ v) 2 volume)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ),
      eLpNorm ((φ : EuclideanSpace ℝ (Fin 3) → ℝ) - v) 6 volume < ENNReal.ofReal (δ / 2) ∧
      eLpNorm (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - ∇ v) 2 volume < ENNReal.ofReal (δ / 4) ∧
      eLpNorm (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - Δ v) 2 volume < ENNReal.ofReal (δ / 4) := by
  have hgv_cont : Continuous (∇ v) := continuous_gradient_of_contDiff hv_cd
  have hlv_cont : Continuous (Δ v) := (hv_cd.of_le (by simp)).continuous_laplacian
  have ht0 : Tendsto (fun R : ℝ ↦ eLpNorm (Set.indicator {x | R ≤ ‖x‖} v) 6 volume)
      atTop (𝓝 0) :=
    eLpNorm_tail_tendsto_zero (by norm_num) ENNReal.ofNat_ne_top hv_mem6
  have ht1 : Tendsto (fun R : ℝ ↦ eLpNorm (Set.indicator {x | R ≤ ‖x‖} (∇ v)) 2 volume)
      atTop (𝓝 0) :=
    eLpNorm_tail_tendsto_zero (by norm_num) ENNReal.ofNat_ne_top hgv_mem2
  have ht2 : Tendsto (fun R : ℝ ↦ eLpNorm (Set.indicator {x | R ≤ ‖x‖} (Δ v)) 2 volume)
      atTop (𝓝 0) :=
    eLpNorm_tail_tendsto_zero (by norm_num) ENNReal.ofNat_ne_top hlv_mem2
  obtain ⟨Cg, hCg_nn, hCg⟩ := exists_bound_gradient_cutoffUnit
  have hgrad_tail : Tendsto (fun R : ℝ ↦
      eLpNorm (Set.indicator {x | R ≤ ‖x‖} v) 6 volume * eLpNorm (∇ cutoffUnit) 3 volume)
      atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const ht0
      (Or.inr memLp_three_gradient_cutoffUnit.eLpNorm_lt_top.ne)
    rwa [zero_mul] at h
  have hgrad_inv : Tendsto (fun R : ℝ ↦ ENNReal.ofReal (2 * R⁻¹ * Cg) * eLpNorm (∇ v) 2 volume)
      atTop (𝓝 0) := by
    have hsc : Tendsto (fun R : ℝ ↦ ENNReal.ofReal (2 * R⁻¹ * Cg)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun R : ℝ ↦ 2 * R⁻¹ * Cg) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul tendsto_inv_atTop_zero).mul_const Cg
      simpa using ENNReal.tendsto_ofReal h0
    have h := ENNReal.Tendsto.mul_const hsc (Or.inr hgv_mem2.eLpNorm_lt_top.ne)
    rwa [zero_mul] at h
  have hlap_inv : Tendsto (fun R : ℝ ↦
      eLpNorm v 6 volume * (ENNReal.ofReal R⁻¹ * eLpNorm (Δ cutoffUnit) 3 volume)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun R : ℝ ↦ ENNReal.ofReal R⁻¹) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_inv_atTop_zero
    have h := ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.mul_const h0 (Or.inr memLp_three_laplacian_cutoffUnit.eLpNorm_lt_top.ne))
      (Or.inr hv_mem6.eLpNorm_lt_top.ne)
    rwa [zero_mul, mul_zero] at h
  have hR_ev : ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧
      eLpNorm (Set.indicator {x | R ≤ ‖x‖} v) 6 volume < ENNReal.ofReal (δ / 2) ∧
      eLpNorm (Set.indicator {x | R ≤ ‖x‖} (∇ v)) 2 volume < ENNReal.ofReal (δ / 8) ∧
      eLpNorm (Set.indicator {x | R ≤ ‖x‖} v) 6 volume * eLpNorm (∇ cutoffUnit) 3 volume <
        ENNReal.ofReal (δ / 8) ∧
      eLpNorm (Set.indicator {x | R ≤ ‖x‖} (Δ v)) 2 volume < ENNReal.ofReal (δ / 12) ∧
      ENNReal.ofReal (2 * R⁻¹ * Cg) * eLpNorm (∇ v) 2 volume < ENNReal.ofReal (δ / 12) ∧
      eLpNorm v 6 volume * (ENNReal.ofReal R⁻¹ * eLpNorm (Δ cutoffUnit) 3 volume) <
        ENNReal.ofReal (δ / 12) := by
    refine ((((((eventually_ge_atTop (1 : ℝ)).and
      (ht0.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity))))).and
      (ht1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity))))).and
      (hgrad_tail.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity))))).and
      (ht2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity))))).and
      (hgrad_inv.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity))))).and
      (hlap_inv.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity))))
      |>.mono fun R h ↦
        ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  obtain ⟨R, hR1, hR0, hR1a, hR1b, hR2a, hR2b, hR2c⟩ := hR_ev.exists
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ) :=
    ⟨fun x ↦ cutoffRadius R x * v x, (contDiff_cutoffRadius R).mul hv_cd,
      (hasCompactSupport_cutoffRadius hRpos).mul_right, fun _ _ ↦ trivial⟩
  have hφ_eval : ∀ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x = cutoffRadius R x * v x :=
    fun _ ↦ rfl
  have hφ_fun : (φ : EuclideanSpace ℝ (Fin 3) → ℝ) = cutoffRadius R * v := rfl
  refine ⟨φ, ?_, ?_, ?_⟩
  · have hsplit : (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - v =
        fun x ↦ (cutoffRadius R x - 1) • v x := by
      ext x; rw [Pi.sub_apply, hφ_eval, smul_eq_mul]; ring
    rw [hsplit]
    exact (eLpNorm_cutoff_sub_one_smul_le hv_mem6.aestronglyMeasurable hRpos 6).trans_lt hR0
  · have hgrad_φ : ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) =
        fun x ↦ cutoffRadius R x • ∇ v x + v x • ∇ (cutoffRadius R) x := by
      ext x i
      have hd1 : HasFDerivAt (cutoffRadius R)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (∇ (cutoffRadius R) x)) x := by
        rw [toDual_gradient]
        exact ((contDiff_cutoffRadius R).differentiable (by simp) x).hasFDerivAt
      have hd2 : HasFDerivAt v
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (∇ v x)) x := by
        rw [toDual_gradient]
        exact (hv_cd.differentiable (by simp) x).hasFDerivAt
      have hmul := hd1.mul hd2
      have hfderiv : fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x =
          cutoffRadius R x •
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (∇ v x) +
            v x • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (∇ (cutoffRadius R) x) := by
        rw [hφ_fun, hmul.fderiv]
      have hg : ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x =
          cutoffRadius R x • ∇ v x + v x • ∇ (cutoffRadius R) x := by
        refine ext_inner_right ℝ fun w ↦ ?_
        rw [inner_gradient_left, hfderiv]
        simp [inner_add_left, real_inner_smul_left]
      rw [hg]
    have hgrad_b1 : eLpNorm (fun x ↦ v x • ∇ (cutoffRadius R) x) 2 volume ≤
        eLpNorm (Set.indicator {x | R ≤ ‖x‖} v) 6 volume * eLpNorm (∇ cutoffUnit) 3 volume := by
      have heq_ind : (fun x ↦ v x • ∇ (cutoffRadius R) x) =
          fun x ↦ (Set.indicator {x | R ≤ ‖x‖} v x) • ∇ (cutoffRadius R) x := by
        ext x
        by_cases hx : R ≤ ‖x‖
        · rw [Set.indicator_of_mem (show x ∈ {y : EuclideanSpace ℝ (Fin 3) | R ≤ ‖y‖} from hx)]
        · push Not at hx
          rw [gradient_cutoffRadius_eq_zero_of_norm_lt hRpos hx, smul_zero, smul_zero]
      rw [heq_ind]
      calc eLpNorm (fun x ↦ (Set.indicator {x | R ≤ ‖x‖} v x) • ∇ (cutoffRadius R) x) 2 volume
          ≤ eLpNorm (Set.indicator {x | R ≤ ‖x‖} v) 6 volume *
              eLpNorm (∇ (cutoffRadius R)) 3 volume :=
            eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := Set.indicator {x | R ≤ ‖x‖} v)
              (f := ∇ (cutoffRadius R)) (p := 6) (q := 3) (r := 2) (by norm_num)
        _ = eLpNorm (Set.indicator {x | R ≤ ‖x‖} v) 6 volume *
              eLpNorm (∇ cutoffUnit) 3 volume := by rw [eLpNorm_three_gradient_cutoffRadius hRpos]
    have hsplit_v : ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - ∇ v =
        (fun x ↦ (cutoffRadius R x - 1) • ∇ v x) + (fun x ↦ v x • ∇ (cutoffRadius R) x) := by
      ext x i
      simp only [Pi.sub_apply, Pi.add_apply, hgrad_φ, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    calc eLpNorm (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - ∇ v) 2 volume
        ≤ eLpNorm (fun x ↦ (cutoffRadius R x - 1) • ∇ v x) 2 volume +
            eLpNorm (fun x ↦ v x • ∇ (cutoffRadius R) x) 2 volume := by
          rw [hsplit_v]; exact eLpNorm_add_le (by norm_num)
      _ ≤ eLpNorm (Set.indicator {x | R ≤ ‖x‖} (∇ v)) 2 volume +
            eLpNorm (Set.indicator {x | R ≤ ‖x‖} v) 6 volume * eLpNorm (∇ cutoffUnit) 3 volume := by
          gcongr
          exact eLpNorm_cutoff_sub_one_smul_le hgv_cont.aestronglyMeasurable hRpos 2
      _ < ENNReal.ofReal (δ / 8) + ENNReal.ofReal (δ / 8) := ENNReal.add_lt_add hR1a hR1b
      _ = ENNReal.ofReal (δ / 4) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  · have hlap_φ : Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) = fun x ↦
        cutoffRadius R x * Δ v x + 2 * ⟪∇ (cutoffRadius R) x, ∇ v x⟫_ℝ +
          v x * Δ (cutoffRadius R) x := by
      ext x
      have hmul := ((contDiff_cutoffRadius R).contDiffAt (x := x).of_le (by simp)).laplacian_fun_mul
        (hv_cd.contDiffAt (x := x).of_le (by simp))
      change Δ (fun y ↦ cutoffRadius R y * v y) x = _
      rw [hmul]
    have hlap_b1 : eLpNorm (fun x ↦ 2 * ⟪∇ (cutoffRadius R) x, ∇ v x⟫_ℝ) 2 volume ≤
        ENNReal.ofReal (2 * R⁻¹ * Cg) * eLpNorm (∇ v) 2 volume := by
      have hm_in : AEStronglyMeasurable (fun x ↦ 2 * ⟪∇ (cutoffRadius R) x, ∇ v x⟫_ℝ) volume :=
        (continuous_const.mul ((continuous_gradient_of_contDiff
          (contDiff_cutoffRadius R)).inner hgv_cont)).aestronglyMeasurable
      calc eLpNorm (fun x ↦ 2 * ⟪∇ (cutoffRadius R) x, ∇ v x⟫_ℝ) 2 volume
          ≤ eLpNorm ((2 * R⁻¹ * Cg) • ∇ v) 2 volume := by
            refine eLpNorm_mono hm_in fun x ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
            have hin : |⟪∇ (cutoffRadius R) x, ∇ v x⟫_ℝ| ≤
                ‖∇ (cutoffRadius R) x‖ * ‖∇ v x‖ := abs_real_inner_le_norm _ _
            have hgr_le : ‖∇ (cutoffRadius R) x‖ ≤ R⁻¹ * Cg := by
              rw [gradient_cutoffRadius, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le)]
              exact mul_le_mul_of_nonneg_left (hCg _) (inv_nonneg.mpr hRpos.le)
            calc 2 * |⟪∇ (cutoffRadius R) x, ∇ v x⟫_ℝ|
                ≤ 2 * (‖∇ (cutoffRadius R) x‖ * ‖∇ v x‖) :=
                  mul_le_mul_of_nonneg_left hin (by positivity)
              _ ≤ 2 * (R⁻¹ * Cg * ‖∇ v x‖) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgr_le (norm_nonneg _))
                    (by positivity)
              _ = 2 * R⁻¹ * Cg * ‖∇ v x‖ := by ring
        _ = ENNReal.ofReal (2 * R⁻¹ * Cg) * eLpNorm (∇ v) 2 volume := by
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    have hlap_b2 : eLpNorm (fun x ↦ v x * Δ (cutoffRadius R) x) 2 volume ≤
        eLpNorm v 6 volume * (ENNReal.ofReal R⁻¹ * eLpNorm (Δ cutoffUnit) 3 volume) := by
      have hsmul_eq : (fun x ↦ v x * Δ (cutoffRadius R) x) = v • Δ (cutoffRadius R) := rfl
      calc eLpNorm (fun x ↦ v x * Δ (cutoffRadius R) x) 2 volume
          = eLpNorm (v • Δ (cutoffRadius R)) 2 volume := by rw [hsmul_eq]
        _ ≤ eLpNorm v 6 volume * eLpNorm (Δ (cutoffRadius R)) 3 volume :=
            eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := v) (f := Δ (cutoffRadius R))
              (p := 6) (q := 3) (r := 2) (by norm_num)
        _ = eLpNorm v 6 volume * (ENNReal.ofReal R⁻¹ * eLpNorm (Δ cutoffUnit) 3 volume) := by
            rw [eLpNorm_three_laplacian_cutoffRadius hRpos]
    set f₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (cutoffRadius R x - 1) • Δ v x
    set f₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 2 * ⟪∇ (cutoffRadius R) x, ∇ v x⟫_ℝ
    set f₃ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ v x * Δ (cutoffRadius R) x
    have hsplit_v : Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - Δ v = (f₁ + f₂) + f₃ := by
      ext x; simp only [f₁, f₂, f₃, Pi.sub_apply, Pi.add_apply, hlap_φ, smul_eq_mul]; ring
    have htri1 : eLpNorm (f₁ + f₂) 2 volume ≤ eLpNorm f₁ 2 volume + eLpNorm f₂ 2 volume :=
      eLpNorm_add_le (by norm_num)
    have htri2 : eLpNorm ((f₁ + f₂) + f₃) 2 volume ≤
        eLpNorm (f₁ + f₂) 2 volume + eLpNorm f₃ 2 volume :=
      eLpNorm_add_le (by norm_num)
    calc eLpNorm (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - Δ v) 2 volume
        ≤ (eLpNorm f₁ 2 volume + eLpNorm f₂ 2 volume) + eLpNorm f₃ 2 volume := by
          rw [hsplit_v]; exact htri2.trans (by gcongr)
      _ ≤ (eLpNorm (Set.indicator {x | R ≤ ‖x‖} (Δ v)) 2 volume +
            ENNReal.ofReal (2 * R⁻¹ * Cg) * eLpNorm (∇ v) 2 volume) +
            eLpNorm v 6 volume * (ENNReal.ofReal R⁻¹ * eLpNorm (Δ cutoffUnit) 3 volume) := by
          gcongr
          exact eLpNorm_cutoff_sub_one_smul_le hlv_cont.aestronglyMeasurable hRpos 2
      _ < (ENNReal.ofReal (δ / 12) + ENNReal.ofReal (δ / 12)) + ENNReal.ofReal (δ / 12) :=
          ENNReal.add_lt_add (ENNReal.add_lt_add hR2a hR2b) hR2c
      _ = ENNReal.ofReal (δ / 4) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

/-- Smooth $C_0^\infty(\mathbb{R}^3)$ approximation in $\mathcal{D}$-norm and $L^6(\mathbb{R}^3)$
(§1, `20236.tex:177-180`). -/
theorem exists_ofTestFunction_normD_sub_lt {a : ℝ} (ha : 0 < a) (u : SpaceD)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ),
      SpaceD.normD a (SpaceD.ofTestFunction φ - u) < ε ∧
        eLpNorm ((φ : EuclideanSpace ℝ (Fin 3) → ℝ) - u.sobolevFun) 6 volume <
          ENNReal.ofReal ε := by
  set C_a := max 1 a
  have hCa_pos : 0 < C_a := lt_of_lt_of_le zero_lt_one (le_max_left 1 a)
  set δ := min (ε / (2 * C_a)) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (div_pos hε (by positivity)) (half_pos hε)
  obtain ⟨v, hv_cd, hv_mem6, hgv_mem2, hlv_mem2, hk0, hk1, hk2⟩ :=
    exists_smooth_mollified_approx u hδ_pos
  obtain ⟨φ, hφ0, hφ1, hφ2⟩ :=
    exists_cutoff_testFunction_approx hv_cd hv_mem6 hgv_mem2 hlv_mem2 hδ_pos
  have hφ_sub0 : eLpNorm ((φ : EuclideanSpace ℝ (Fin 3) → ℝ) - u.sobolevFun) 6 volume <
      ENNReal.ofReal δ := by
    have hsplit : (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - u.sobolevFun =
        ((φ : EuclideanSpace ℝ (Fin 3) → ℝ) - v) + (v - u.sobolevFun) := by
      ext x; simp
    calc eLpNorm ((φ : EuclideanSpace ℝ (Fin 3) → ℝ) - u.sobolevFun) 6 volume
        ≤ eLpNorm ((φ : EuclideanSpace ℝ (Fin 3) → ℝ) - v) 6 volume +
            eLpNorm (v - u.sobolevFun) 6 volume := by
          rw [hsplit]; exact eLpNorm_add_le (by norm_num)
      _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := ENNReal.add_lt_add hφ0 hk0
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have hgrad_err : eLpNorm (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - u.gradFun) 2 volume <
      ENNReal.ofReal (δ / 2) := by
    have hsplit : ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - u.gradFun =
        (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - ∇ v) + (∇ v - u.gradFun) := by
      ext x i; simp
    calc eLpNorm (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - u.gradFun) 2 volume
        ≤ eLpNorm (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - ∇ v) 2 volume +
            eLpNorm (∇ v - u.gradFun) 2 volume := by
          rw [hsplit]; exact eLpNorm_add_le (by norm_num)
      _ < ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) := ENNReal.add_lt_add hφ1 hk1
      _ = ENNReal.ofReal (δ / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hlap_err : eLpNorm (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - u.laplacianFun) 2 volume <
      ENNReal.ofReal (δ / 2) := by
    have hsplit : Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - u.laplacianFun =
        (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - Δ v) + (Δ v - u.laplacianFun) := by
      ext x; simp
    calc eLpNorm (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - u.laplacianFun) 2 volume
        ≤ eLpNorm (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - Δ v) 2 volume +
            eLpNorm (Δ v - u.laplacianFun) 2 volume := by
          rw [hsplit]; exact eLpNorm_add_le (by norm_num)
      _ < ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) := ENNReal.add_lt_add hφ2 hk2
      _ = ENNReal.ofReal (δ / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hδ_le : δ ≤ ε := (min_le_right (ε / (2 * C_a)) (ε / 2)).trans (half_le_self hε.le)
  refine ⟨φ, ?_, hφ_sub0.trans_le (ENNReal.ofReal_le_ofReal hδ_le)⟩
  have hd12 : ‖(SpaceD.ofTestFunction φ - u).d12‖ < δ / 2 := by
    have hgrad_ae : (SpaceD.ofTestFunction φ - u).gradFun =ᵐ[volume]
        ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - u.gradFun := by
      filter_upwards [SpaceD.gradFun_sub_ae (SpaceD.ofTestFunction φ) u,
        SpaceD.gradFun_ofTestFunction_ae φ] with x hx1 hx2
      rw [hx1, hx2, Pi.sub_apply]
    have he1 : ‖(SpaceD.ofTestFunction φ - u).d12‖ =
        (eLpNorm (SpaceD.ofTestFunction φ - u).gradFun 2 volume).toReal := by
      rw [SpaceD.gradFun_def]
      have hnorm : ‖((SpaceD.ofTestFunction φ - u).d12 : Lp (EuclideanSpace ℝ (Fin 3)) 2
          ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
            (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))))‖ =
          ‖(SpaceD.ofTestFunction φ - u).d12‖ := Submodule.norm_coe _
      rw [← hnorm, Lp.norm_def]
      simp [Opens.coe_top]
    rw [he1, eLpNorm_congr_ae hgrad_ae]
    exact ENNReal.toReal_lt_of_lt_ofReal hgrad_err
  have hlap : ‖(SpaceD.ofTestFunction φ - u).laplacian‖ < δ / 2 := by
    have hlap_ae : (SpaceD.ofTestFunction φ - u).laplacianFun =ᵐ[volume]
        Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - u.laplacianFun := by
      filter_upwards [SpaceD.laplacianFun_sub_ae (SpaceD.ofTestFunction φ) u,
        SpaceD.laplacianFun_ofTestFunction_ae φ] with x hx1 hx2
      rw [hx1, hx2, Pi.sub_apply]
    have he2 : ‖(SpaceD.ofTestFunction φ - u).laplacian‖ =
        (eLpNorm (SpaceD.ofTestFunction φ - u).laplacianFun 2 volume).toReal := by
      rw [SpaceD.laplacianFun_def, Lp.norm_def]
    rw [he2, eLpNorm_congr_ae hlap_ae]
    exact ENNReal.toReal_lt_of_lt_ofReal hlap_err
  have hnorm1 : SpaceD.normD 1 (SpaceD.ofTestFunction φ - u) < δ := by
    have hle : SpaceD.normD 1 (SpaceD.ofTestFunction φ - u) ≤
        ‖(SpaceD.ofTestFunction φ - u).d12‖ + ‖(SpaceD.ofTestFunction φ - u).laplacian‖ := by
      rw [SpaceD.normD_def, one_pow, one_mul]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h1 := norm_nonneg (SpaceD.ofTestFunction φ - u).d12
      have h2 := norm_nonneg (SpaceD.ofTestFunction φ - u).laplacian
      nlinarith
    linarith
  calc SpaceD.normD a (SpaceD.ofTestFunction φ - u)
      ≤ C_a * SpaceD.normD 1 (SpaceD.ofTestFunction φ - u) := SpaceD.normD_le_of_pos ha _
    _ < C_a * δ := mul_lt_mul_of_pos_left hnorm1 hCa_pos
    _ ≤ C_a * (ε / (2 * C_a)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hCa_pos.le
    _ = ε / 2 := by field_simp [hCa_pos.ne']
    _ < ε := half_lt_self hε

/-- Every $u \in \mathcal{D}$ is the limit in $\mathcal{D}$-norm (and in $L^6$) of a sequence of
smooth compactly supported test functions. -/
theorem exists_seq_ofTestFunction_tendsto_normD {a : ℝ} (ha : 0 < a) (u : SpaceD) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ),
      Tendsto (fun n ↦ SpaceD.normD a (SpaceD.ofTestFunction (φ n) - u)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm ((φ n : EuclideanSpace ℝ (Fin 3) → ℝ) - u.sobolevFun) 6 volume)
          atTop (𝓝 0) := by
  choose φ hφ1 hφ2 using fun n : ℕ ↦
    exists_ofTestFunction_normD_sub_lt ha u (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
  refine ⟨φ, ?_, ?_⟩
  · refine squeeze_zero (fun n ↦ SpaceD.normD_nonneg a _) (fun n ↦ (hφ1 n).le) ?_
    simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ zero_le) (fun n ↦ (hφ2 n).le)
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using ENNReal.tendsto_ofReal h0

end Papers.arxiv_2607_05919

end
