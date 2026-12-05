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

public import Papers.arxiv_2607_05919.CoulombKernel
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.Analysis.Distribution.TestFunction

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Distributional Properties of the Modified Coulomb Kernel

This module proves the weak gradient, fundamental solution identity, and $L^2$ pairing formula
for the modified Coulomb potential $\mathcal{K}_a$ (`20236.tex`, §1–§2):

- `hasWeakFDerivOn_coulombKernel`: $\nabla \mathcal{K}_a$ is the weak gradient via smoothed
  approximation $\mathcal{K}_{a,t}$.
- `integral_coulombKernel_mul_neg_laplacian_add_biharmonic`: $(-\Delta + a^2\Delta^2)\mathcal{K}_a
  = 4\pi \delta_0$ (`\eqref{peng}`).
- `testFunction_eq_coulombPairing`: $L^2$ integration-by-parts pairing formula on test functions.

## Source correspondence

- `\eqref{peng}` (`20236.tex:212`): `integral_coulombKernel_mul_neg_laplacian_add_biharmonic`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05919

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TopologicalSpace
  Topology
open scoped ContDiff Distributions Gradient RealInnerProductSpace

/-! ### Weak Gradient, Fundamental Solution Identity, and Pairing -/

private def regCoulomb (a t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 - Real.exp (-√(‖x‖ ^ 2 + t ^ 2) / a)) / √(‖x‖ ^ 2 + t ^ 2)

private def regCoulombGrad (a t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ((-1 + (√(‖x‖ ^ 2 + t ^ 2) / a + 1) * Real.exp (-√(‖x‖ ^ 2 + t ^ 2) / a)) /
    (√(‖x‖ ^ 2 + t ^ 2)) ^ 3) • x

private lemma hasFDerivAt_regCoulomb {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (regCoulomb a t) (innerSL ℝ (regCoulombGrad a t x)) x := by
  have hpos : 0 < ‖x‖ ^ 2 + t ^ 2 := by positivity
  have hrpos : 0 < √(‖x‖ ^ 2 + t ^ 2) := Real.sqrt_pos.mpr hpos
  have hr_fderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ √(‖y‖ ^ 2 + t ^ 2))
      ((√(‖x‖ ^ 2 + t ^ 2))⁻¹ • innerSL ℝ x) x := by
    have h1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (t ^ 2))
    have h2 := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x h1
    refine h2.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    field_simp [hrpos.ne']; ring
  have hcomp := (coulombRadial_hasDerivAt ha hrpos).comp_hasFDerivAt x hr_fderiv
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [regCoulombGrad, smul_apply, smul_eq_mul, innerSL_apply_apply,
    real_inner_smul_left]
  field_simp [hrpos.ne']

private lemma abs_regCoulomb_le {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 3)) : |regCoulomb a t x| ≤ a⁻¹ := by
  have hrpos : 0 < √(‖x‖ ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hnonneg : 0 ≤ regCoulomb a t x := by
    refine div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_)) hrpos.le
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrpos.le) ha.le
  rw [abs_of_nonneg hnonneg, regCoulomb]
  have hs : 1 - √(‖x‖ ^ 2 + t ^ 2) / a ≤ Real.exp (-√(‖x‖ ^ 2 + t ^ 2) / a) := by
    have h1 := Real.add_one_le_exp (-√(‖x‖ ^ 2 + t ^ 2) / a)
    rw [neg_div] at h1 ⊢
    linarith
  rw [div_le_iff₀ hrpos]
  calc 1 - Real.exp (-√(‖x‖ ^ 2 + t ^ 2) / a) ≤ √(‖x‖ ^ 2 + t ^ 2) / a := by linarith
    _ = a⁻¹ * √(‖x‖ ^ 2 + t ^ 2) := by ring

private lemma norm_regCoulombGrad_le {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 3)) : ‖regCoulombGrad a t x‖ ≤ (2 * a ^ 2)⁻¹ := by
  have hrpos : 0 < √(‖x‖ ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hnr : ‖x‖ ≤ √(‖x‖ ^ 2 + t ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg t])
  rw [regCoulombGrad, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hrpos 3)]
  set r := √(‖x‖ ^ 2 + t ^ 2)
  set s := r / a
  have hbounds := one_sub_one_add_mul_exp_neg_bounds (div_pos hrpos ha).le
  have heq : |-1 + (s + 1) * Real.exp (-s)| = 1 - (1 + s) * Real.exp (-s) := by
    rw [show -1 + (s + 1) * Real.exp (-s) = -(1 - (1 + s) * Real.exp (-s)) by ring, abs_neg,
      abs_of_nonneg hbounds.1]
  have hs_eq : -r / a = -s := by ring
  rw [hs_eq, heq]
  calc (1 - (1 + s) * Real.exp (-s)) / r ^ 3 * ‖x‖
      ≤ (1 - (1 + s) * Real.exp (-s)) / r ^ 3 * r := by
        gcongr
        exact div_nonneg hbounds.1 (pow_pos hrpos 3).le
    _ = (1 - (1 + s) * Real.exp (-s)) / r ^ 2 := by field_simp [hrpos.ne']
    _ ≤ (s ^ 2 / 2) / r ^ 2 := div_le_div_of_nonneg_right hbounds.2.1 (sq_nonneg r)
    _ = (2 * a ^ 2)⁻¹ := by simp only [s]; field_simp [ha.ne', hrpos.ne']

private lemma continuous_regCoulomb {a t : ℝ} (ht : 0 < t) : Continuous (regCoulomb a t) := by
  have hr : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ √(‖x‖ ^ 2 + t ^ 2) :=
    Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const)
  exact (continuous_const.sub (Real.continuous_exp.comp (hr.neg.div_const a))).div hr
    fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma continuous_regCoulombGrad_inner {a t : ℝ} (ht : 0 < t)
    (v : EuclideanSpace ℝ (Fin 3)) :
    Continuous fun x ↦ ⟪regCoulombGrad a t x, v⟫_ℝ := by
  have hr : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ √(‖x‖ ^ 2 + t ^ 2) :=
    Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const)
  have hcoef : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
      (-1 + (√(‖x‖ ^ 2 + t ^ 2) / a + 1) * Real.exp (-√(‖x‖ ^ 2 + t ^ 2) / a)) /
        (√(‖x‖ ^ 2 + t ^ 2)) ^ 3 :=
    (continuous_const.add (((hr.div_const a).add continuous_const).mul
      (Real.continuous_exp.comp (hr.neg.div_const a)))).div (hr.pow 3)
        fun x ↦ pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  exact (hcoef.smul continuous_id).inner continuous_const

theorem integral_coulombKernel_mul_fderiv_eq_neg_grad_mul {a : ℝ} (ha : 0 < a)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ∫ x, coulombKernel a x * fderiv ℝ g x v = -∫ x, ⟪coulombGrad a x, v⟫_ℝ * g x := by
  have hg' : Continuous fun x ↦ fderiv ℝ g x v :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcg' : HasCompactSupport fun x ↦ fderiv ℝ g x v :=
    (hc.fderiv ℝ).comp_left (g := fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ L v) rfl
  have hibp : ∀ t ∈ Ioi (0 : ℝ),
      ∫ x, regCoulomb a t x * fderiv ℝ g x v = -∫ x, ⟪regCoulombGrad a t x, v⟫_ℝ * g x := by
    intro t ht
    simpa using integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℝ) (f := regCoulomb a t)
      (f' := fun x ↦ ⟪regCoulombGrad a t x, v⟫_ℝ) (g := g) (g' := fun x ↦ fderiv ℝ g x v)
      (((continuous_regCoulombGrad_inner ht v).mul hg.continuous).integrable_of_hasCompactSupport
        hc.mul_left)
      (((continuous_regCoulomb ht).mul hg').integrable_of_hasCompactSupport hcg'.mul_left)
      (((continuous_regCoulomb ht).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left)
      (fun x _ ↦ by
        simpa [innerSL_apply_apply] using (hasFDerivAt_regCoulomb ha ht x).hasLineDerivAt v)
      (fun x _ ↦ ((hg.differentiable one_ne_zero) x).hasFDerivAt.hasLineDerivAt v)
  have hL : Tendsto (fun t : ℝ ↦ ∫ x, regCoulomb a t x * fderiv ℝ g x v) (𝓝[>] 0)
      (𝓝 (∫ x, coulombKernel a x * fderiv ℝ g x v)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ a⁻¹ * ‖fderiv ℝ g x v‖)
      (eventually_mem_nhdsWithin.mono fun t ht ↦
        ((continuous_regCoulomb ht).mul hg').aestronglyMeasurable)
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_regCoulomb_le ha ht x) (abs_nonneg _))
      (hg'.norm.integrable_of_hasCompactSupport hcg'.norm |>.const_mul a⁻¹)
      (ae_of_all _ fun x ↦ ?_)
    have hK_lim : Tendsto (fun t : ℝ ↦ regCoulomb a t x) (𝓝[>] 0) (𝓝 (coulombKernel a x)) := by
      rcases eq_or_ne x 0 with rfl | hx
      · simp only [coulombKernel_zero, regCoulomb, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_add]
        have heq : (fun t : ℝ ↦ (1 - Real.exp (-√(t ^ 2) / a)) / √(t ^ 2)) =ᶠ[𝓝[>] 0]
            fun t : ℝ ↦ CoulombEigenfunction.yukawaCoulombAux (t / a) / a := by
          filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
          rw [Real.sqrt_sq ht.le, CoulombEigenfunction.yukawaCoulombAux_eq_of_pos (div_pos ht ha)]
          rw [show -(t / a) = -t / a by ring]
          field_simp [ha.ne', ht.ne']
        refine Tendsto.congr' heq.symm ?_
        have h0 : Tendsto (fun t : ℝ ↦ CoulombEigenfunction.yukawaCoulombAux (t / a)) (𝓝[>] 0)
            (𝓝 1) := by
          rw [Metric.tendsto_nhdsWithin_nhds]
          intro ε hε
          refine ⟨a * ε, mul_pos ha hε, fun {t} ht0 ht ↦ ?_⟩
          have htpos : 0 < t := mem_Ioi.mp ht0
          rw [Real.dist_eq, sub_zero, abs_of_pos htpos] at ht
          rw [Real.dist_eq, ← CoulombEigenfunction.yukawaCoulombAux_zero]
          calc |CoulombEigenfunction.yukawaCoulombAux (t / a) -
                  CoulombEigenfunction.yukawaCoulombAux 0|
              ≤ (1 / 2 : ℝ) * |t / a - 0| :=
                CoulombEigenfunction.abs_yukawaCoulombAux_sub_le (div_nonneg htpos.le ha.le) le_rfl
            _ < ε := by
                rw [sub_zero, abs_of_pos (div_pos htpos ha)]
                have hlt : t < ε * a := by linarith
                linarith [div_pos htpos ha, (div_lt_iff₀ ha).mpr hlt]
        simpa using h0.div_const a
      · rw [coulombKernel_eq_of_ne_zero ha hx]
        have hc_r : Continuous fun t : ℝ ↦ √(‖x‖ ^ 2 + t ^ 2) :=
          Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))
        have hr : Tendsto (fun t : ℝ ↦ √(‖x‖ ^ 2 + t ^ 2)) (𝓝 0) (𝓝 ‖x‖) := by
          simpa [Real.sqrt_sq (norm_nonneg x)] using hc_r.tendsto 0
        have hlim : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-√(‖x‖ ^ 2 + t ^ 2) / a)) /
            √(‖x‖ ^ 2 + t ^ 2)) (𝓝 0) (𝓝 ((1 - Real.exp (-‖x‖ / a)) / ‖x‖)) :=
          ((tendsto_const_nhds (x := (1 : ℝ))).sub
            (Real.continuous_exp.tendsto _ |>.comp (hr.neg.div_const a))).div hr
            (norm_pos_iff.mpr hx).ne'
        exact hlim.mono_left nhdsWithin_le_nhds
    exact hK_lim.mul_const _
  have hR : Tendsto (fun t : ℝ ↦ ∫ x, ⟪regCoulombGrad a t x, v⟫_ℝ * g x) (𝓝[>] 0)
      (𝓝 (∫ x, ⟪coulombGrad a x, v⟫_ℝ * g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ((2 * a ^ 2)⁻¹ * ‖v‖) * ‖g x‖)
      (eventually_mem_nhdsWithin.mono fun t ht ↦
        ((continuous_regCoulombGrad_inner ht v).mul hg.continuous).aestronglyMeasurable)
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
            (norm_regCoulombGrad_le ha ht x) (norm_nonneg v))) (abs_nonneg _))
      (hg.continuous.norm.integrable_of_hasCompactSupport hc.norm |>.const_mul _) ?_
    have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hae] with x hx
    have hc_r : Continuous fun t : ℝ ↦ √(‖x‖ ^ 2 + t ^ 2) :=
      Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))
    have hr : Tendsto (fun t : ℝ ↦ √(‖x‖ ^ 2 + t ^ 2)) (𝓝 0) (𝓝 ‖x‖) := by
      simpa [Real.sqrt_sq (norm_nonneg x)] using hc_r.tendsto 0
    have hgrad_lim : Tendsto (fun t : ℝ ↦ regCoulombGrad a t x) (𝓝 0) (𝓝 (coulombGrad a x)) := by
      simp only [regCoulombGrad, coulombGrad_def]
      refine Tendsto.smul_const ?_ x
      exact (tendsto_const_nhds.add (((hr.div_const a).add tendsto_const_nhds).mul
        (Real.continuous_exp.tendsto _ |>.comp (hr.neg.div_const a)))).div (hr.pow 3)
        (pow_ne_zero 3 (norm_pos_iff.mpr hx).ne')
    exact ((hgrad_lim.inner tendsto_const_nhds).mul_const _).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (hL.congr' (eventually_mem_nhdsWithin.mono fun t ht ↦ hibp t ht))
    hR.neg

theorem hasWeakFDerivOn_coulombKernel {a : ℝ} (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    HasWeakFDerivOn volume Ω (coulombKernel a) (fun x ↦ innerSL ℝ (coulombGrad a x)) := by
  refine hasWeakFDerivOn_of_forall_integral_fderiv_smul (locallyIntegrable_coulombKernel ha) ?_ ?_ Ω
  · exact ((memLp_coulombGrad ha).continuousLinearMap_comp
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin 3)))).locallyIntegrable (by norm_num)
  · intro g hg hc v
    simpa only [smul_eq_mul, mul_comm, innerSL_apply_apply] using
      integral_coulombKernel_mul_fderiv_eq_neg_grad_mul ha hg hc v

private lemma integrable_comp_sub_left_mul_of_hasCompactSupport
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : LocallyIntegrable f volume)
    (hg : Continuous g) (hcg : HasCompactSupport g) (x : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun y ↦ f (x - y) * g y) volume := by
  let g' : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ g (x - z)
  have hg' : Continuous g' := hg.comp (continuous_const.sub continuous_id)
  have hcg' : HasCompactSupport g' := hcg.comp_homeomorph (Homeomorph.subLeft x)
  have hi : Integrable (fun z ↦ f z * g (x - z)) volume :=
    hf.integrable_smul_right_of_hasCompactSupport hg' hcg'
  have hi2 := ((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
    (Homeomorph.subLeft x).measurableEmbedding).mpr hi
  refine hi2.congr (ae_of_all _ fun y ↦ ?_)
  simp [sub_sub_cancel]

private lemma integrable_newtonian_sub_mul (x : EuclideanSpace ℝ (Fin 3))
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : Continuous g) (hcg : HasCompactSupport g) :
    Integrable (fun y ↦ TauCeti.newtonianKernel 3 (x - y) * g y) volume := by
  have hsub :=
    (TauCeti.hasWeakFDerivOn_newtonianKernel (n := 3) ⊤).locallyIntegrableOn
  have hloc : LocallyIntegrable (TauCeti.newtonianKernel 3) volume :=
    locallyIntegrableOn_univ.mp (by simpa using hsub)
  exact integrable_comp_sub_left_mul_of_hasCompactSupport hloc hg hcg x

private lemma integrable_yukawaKernel_sub_mul {a : ℝ} (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin 3)) {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : Continuous g) (hcg : HasCompactSupport g) :
    Integrable (fun y ↦ CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) * g y) volume := by
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hcg
  have hIY : Integrable (CoulombEigenfunction.yukawaKernel a⁻¹ :
      EuclideanSpace ℝ (Fin 3) → ℝ) volume :=
    CoulombEigenfunction.integrable_yukawaKernel (E := EuclideanSpace ℝ (Fin 3)) (inv_pos.mpr ha)
  refine ((hIY.comp_sub_left x).mul_const M).mono'
    ((hIY.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_left_of_right_invariant volume x)).mul
      hg.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (CoulombEigenfunction.yukawaKernel_nonneg a⁻¹ _)]
  exact mul_le_mul_of_nonneg_left (hM y) (CoulombEigenfunction.yukawaKernel_nonneg a⁻¹ _)

/-- Distributional fundamental solution identity `\eqref{peng}`:
$(-\Delta + a^2 \Delta^2) \mathcal{K}_a = 4\pi \delta_0$. -/
theorem integral_coulombKernel_mul_neg_laplacian_add_biharmonic {a : ℝ} (ha : 0 < a)
    (φ : 𝓓(⊤, ℝ)) (x : EuclideanSpace ℝ (Fin 3)) :
    ∫ y, coulombKernel a (x - y) * (-Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y +
      a ^ 2 * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y) = 4 * Real.pi * φ x := by
  have hφ2 : ContDiff ℝ 2 (φ : EuclideanSpace ℝ (Fin 3) → ℝ) := φ.contDiff.of_le (by simp)
  have hΔφ2 : ContDiff ℝ 2 (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) :=
    φ.contDiff.laplacian (by norm_num : (2 : WithTop ℕ∞) + 2 ≤ ∞)
  have hΔ2φ_cont : Continuous (Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ))) :=
    (hΔφ2.laplacian (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
  have hΔφc : HasCompactSupport (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) :=
    φ.hasCompactSupport.laplacian
  have hΔ2φc : HasCompactSupport (Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ))) :=
    hΔφc.laplacian
  set f : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
    -Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y +
      a ^ 2 * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y
  have hf_cont : Continuous f := hΔφ2.continuous.neg.add (continuous_const.mul hΔ2φ_cont)
  have hf_cpt : HasCompactSupport f := hΔφc.neg.add hΔ2φc.mul_left
  have hint_N : Integrable (fun y ↦ TauCeti.newtonianKernel 3 (x - y) * f y) volume :=
    integrable_newtonian_sub_mul x hf_cont hf_cpt
  have hint_Y : Integrable (fun y ↦ CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) * f y) volume :=
    integrable_yukawaKernel_sub_mul ha x hf_cont hf_cpt
  have hae : ∀ᵐ y : EuclideanSpace ℝ (Fin 3) ∂volume, x - y ≠ 0 := by
    rw [ae_iff]
    have : {y : EuclideanSpace ℝ (Fin 3) | ¬x - y ≠ 0} = {x} := by
      ext y; simp [sub_eq_zero, eq_comm]
    rw [this]; exact measure_singleton x
  have hsplit : (∫ y, coulombKernel a (x - y) * f y) =
      4 * Real.pi * ((∫ y, TauCeti.newtonianKernel 3 (x - y) * f y) -
        ∫ y, CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) * f y) := by
    rw [← integral_sub hint_N hint_Y, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with y hy
    rw [coulombKernel_eq_four_pi_sub ha hy]
    ring
  have hN1 : Integrable (fun y ↦ TauCeti.newtonianKernel 3 (x - y) *
      (-Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y)) volume :=
    integrable_newtonian_sub_mul x hΔφ2.continuous.neg hΔφc.neg
  have hN2 : Integrable (fun y ↦ TauCeti.newtonianKernel 3 (x - y) *
      (a ^ 2 * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y)) volume :=
    integrable_newtonian_sub_mul x (continuous_const.mul hΔ2φ_cont) hΔ2φc.mul_left
  have hN_val : (∫ y, TauCeti.newtonianKernel 3 (x - y) * f y) =
      φ x - a ^ 2 * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
    have heqf : (fun y ↦ TauCeti.newtonianKernel 3 (x - y) * f y) =
        fun y ↦ TauCeti.newtonianKernel 3 (x - y) * (-Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y) +
          TauCeti.newtonianKernel 3 (x - y) *
            (a ^ 2 * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y) := by
      ext y; simp only [f, mul_add]
    rw [heqf, integral_add hN1 hN2]
    have h1 : (∫ y, TauCeti.newtonianKernel 3 (x - y) * (-Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y)) =
        φ x := by
      have hcomm : (fun y ↦ TauCeti.newtonianKernel 3 (x - y) *
            (-Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y)) =
          fun y ↦ -(Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y *
            TauCeti.newtonianKernel 3 (y - x)) := by
        ext y; rw [TauCeti.newtonianKernel_sub_comm]; ring
      rw [hcomm, integral_neg,
        TauCeti.integral_laplacian_mul_newtonianKernel_sub (by norm_num) (by norm_num) hφ2
          φ.hasCompactSupport x, neg_neg]
    have h2 : (∫ y, TauCeti.newtonianKernel 3 (x - y) *
          (a ^ 2 * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y)) =
        -(a ^ 2 * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) := by
      have hcomm : (fun y ↦ TauCeti.newtonianKernel 3 (x - y) *
            (a ^ 2 * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y)) =
          fun y ↦ a ^ 2 * (Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y *
            TauCeti.newtonianKernel 3 (y - x)) := by
        ext y; rw [TauCeti.newtonianKernel_sub_comm]; ring
      rw [hcomm, integral_const_mul,
        TauCeti.integral_laplacian_mul_newtonianKernel_sub (by norm_num) (by norm_num)
          hΔφ2 hΔφc x]
      ring
    rw [h1, h2]; ring
  have hY_val : (∫ y, CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) * f y) =
      -(a ^ 2 * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) := by
    have hy := CoulombEigenfunction.yukawaConv_neg_laplacian_add (E := EuclideanSpace ℝ (Fin 3))
      (inv_pos.mpr ha) hΔφ2.neg hΔφc.neg x
    have hy' : CoulombEigenfunction.yukawaConv a⁻¹
        (fun y ↦ -Δ (-Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y +
          (a⁻¹) ^ 2 • (-Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y)) x =
        -Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x := hy
    rw [CoulombEigenfunction.yukawaConv_def] at hy'
    have hf_rel : ∀ y, CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) * f y =
        a ^ 2 * (CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) •
          (-Δ (-Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y +
            (a⁻¹) ^ 2 • (-Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y))) := fun y ↦ by
      simp only [smul_eq_mul, f, laplacian_neg, Pi.neg_apply, neg_neg]
      field_simp [ha.ne']; ring
    simp_rw [hf_rel, integral_const_mul, hy']
    ring
  rw [hsplit, hN_val, hY_val]
  ring

/-- $L^2$-pairing representation on test functions:
$4\pi \varphi(x) = (-\int \langle \nabla \mathcal{K}_a(x - y), \nabla \varphi(y) \rangle \, dy)
  + a^2 \int \Delta \mathcal{K}_a(x - y) \, \Delta \varphi(y) \, dy$. -/
theorem testFunction_eq_coulombPairing {a : ℝ} (ha : 0 < a) (φ : 𝓓(⊤, ℝ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    4 * Real.pi * φ x =
      (-∫ y, ⟪coulombGrad a (x - y), ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y⟫_ℝ) +
        a ^ 2 * ∫ y, coulombLaplacian a (x - y) * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y := by
  have hφ2 : ContDiff ℝ 2 (φ : EuclideanSpace ℝ (Fin 3) → ℝ) := φ.contDiff.of_le (by simp)
  have hΔφ2 : ContDiff ℝ 2 (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) :=
    φ.contDiff.laplacian (by norm_num : (2 : WithTop ℕ∞) + 2 ≤ ∞)
  have hΔ2φ_cont : Continuous (Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ))) :=
    (hΔφ2.laplacian (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
  have hΔφc : HasCompactSupport (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) :=
    φ.hasCompactSupport.laplacian
  have hΔ2φc : HasCompactSupport (Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ))) :=
    hΔφc.laplacian
  have hK1 : Integrable (fun y ↦ coulombKernel a (x - y) *
      (-Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y)) volume :=
    integrable_comp_sub_left_mul_of_hasCompactSupport (locallyIntegrable_coulombKernel ha)
      hΔφ2.continuous.neg hΔφc.neg x
  have hK2 : Integrable (fun y ↦ coulombKernel a (x - y) *
      (a ^ 2 * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y)) volume :=
    integrable_comp_sub_left_mul_of_hasCompactSupport (locallyIntegrable_coulombKernel ha)
      (continuous_const.mul hΔ2φ_cont) hΔ2φc.mul_left x
  have hmain := integral_coulombKernel_mul_neg_laplacian_add_biharmonic ha φ x
  have hsplit_lhs :
      (∫ y, coulombKernel a (x - y) * (-Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y +
        a ^ 2 * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y)) =
      (∫ y, coulombKernel a (x - y) * (-Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y)) +
        ∫ y, coulombKernel a (x - y) *
          (a ^ 2 * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y) := by
    simpa only [mul_add] using integral_add hK1 hK2
  have hterm1 : (∫ y, coulombKernel a (x - y) * (-Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y)) =
      -∫ y, ⟪coulombGrad a (x - y), ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y⟫_ℝ := by
    let ψ : 𝓓(⊤, ℝ) := ⟨fun z ↦ φ (x - z),
      φ.contDiff.comp (contDiff_const.sub contDiff_id),
      φ.hasCompactSupport.comp_homeomorph (Homeomorph.subLeft x), fun _ _ ↦ trivial⟩
    have hibp :=
      (hasWeakFDerivOn_coulombKernel ha ⊤).integral_laplacian_smul_eq_neg_integral_inner ψ
    have hψ_lap : ∀ z, Δ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) z =
        Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x - z) := fun z ↦ by
      have heq : (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) =
          fun w ↦ (fun u ↦ φ (u + x)) ((-1 : ℝ) • w) := by
        ext w; simp [ψ, sub_eq_neg_add]
      rw [heq, TauCeti.laplacian_comp_smul_right (-1) (fun u ↦ φ (u + x)),
        TauCeti.laplacian_comp_add_right]
      simp [sub_eq_neg_add]
    have hψ_grad : ∀ z, ∇ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) z =
        -∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x - z) := fun z ↦ by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_gradient_left, inner_neg_left, inner_gradient_left]
      have hd := (φ.contDiff.differentiable (by simp) (x - z)).hasFDerivAt.comp z
        ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))
      change (fderiv ℝ ((φ : EuclideanSpace ℝ (Fin 3) → ℝ) ∘ HSub.hSub x) z) v = _
      rw [hd.fderiv]
      simp
    have hlhs : (∫ z, Δ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) z • coulombKernel a z) =
        -(∫ y, coulombKernel a (x - y) * (-Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y)) := by
      have hsub_eq : (fun z ↦ Δ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) z • coulombKernel a z) =
          fun z ↦ coulombKernel a (x - (x - z)) * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x - z) := by
        ext z; rw [hψ_lap, smul_eq_mul, sub_sub_cancel, mul_comm]
      have hc := integral_sub_left_eq_self
        (fun y ↦ coulombKernel a (x - y) * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y) volume x
      rw [hsub_eq, hc]
      simp_rw [mul_neg, integral_neg, neg_neg]
    have hrhs : (-∫ z, ⟪∇ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) z, coulombGrad a z⟫_ℝ) =
        ∫ y, ⟪coulombGrad a (x - y), ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y⟫_ℝ := by
      have hsub_eq : (fun z ↦ ⟪∇ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) z, coulombGrad a z⟫_ℝ) =
          fun z ↦ -(⟪coulombGrad a (x - (x - z)),
            ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x - z)⟫_ℝ) := by
        ext z; rw [hψ_grad, inner_neg_left, sub_sub_cancel, real_inner_comm]
      have hc := integral_sub_left_eq_self
        (fun y ↦ ⟪coulombGrad a (x - y), ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y⟫_ℝ) volume x
      rw [hsub_eq, integral_neg, neg_neg, hc]
    linarith [hibp]
  have hterm2 : (∫ y, coulombKernel a (x - y) *
        (a ^ 2 * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y)) =
      a ^ 2 * ∫ y, coulombLaplacian a (x - y) * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y := by
    have hint_N2 : Integrable (fun y ↦ TauCeti.newtonianKernel 3 (x - y) *
        (a ^ 2 * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y)) volume :=
      integrable_newtonian_sub_mul x (continuous_const.mul hΔ2φ_cont) hΔ2φc.mul_left
    have hint_Y2 : Integrable (fun y ↦ CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) *
        (a ^ 2 * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y)) volume :=
      integrable_yukawaKernel_sub_mul ha x (continuous_const.mul hΔ2φ_cont) hΔ2φc.mul_left
    have hae : ∀ᵐ y : EuclideanSpace ℝ (Fin 3) ∂volume, x - y ≠ 0 := by
      rw [ae_iff]
      have : {y : EuclideanSpace ℝ (Fin 3) | ¬x - y ≠ 0} = {x} := by
        ext y; simp [sub_eq_zero, eq_comm]
      rw [this]; exact measure_singleton x
    have hsp : (∫ y, coulombKernel a (x - y) *
          (a ^ 2 * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y)) =
        4 * Real.pi * ((∫ y, TauCeti.newtonianKernel 3 (x - y) *
            (a ^ 2 * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y)) -
          ∫ y, CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) *
            (a ^ 2 * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y)) := by
      rw [← integral_sub hint_N2 hint_Y2, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hae] with y hy
      rw [coulombKernel_eq_four_pi_sub ha hy]; ring
    have hN : (∫ y, TauCeti.newtonianKernel 3 (x - y) *
          (a ^ 2 * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y)) =
        -(a ^ 2 * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) := by
      have hcomm : (fun y ↦ TauCeti.newtonianKernel 3 (x - y) *
            (a ^ 2 * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y)) =
          fun y ↦ a ^ 2 * (Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y *
            TauCeti.newtonianKernel 3 (y - x)) := by
        ext y; rw [TauCeti.newtonianKernel_sub_comm]; ring
      rw [hcomm, integral_const_mul,
        TauCeti.integral_laplacian_mul_newtonianKernel_sub (by norm_num) (by norm_num)
          hΔφ2 hΔφc x]
      ring
    have hy := CoulombEigenfunction.yukawaConv_neg_laplacian_add (E := EuclideanSpace ℝ (Fin 3))
      (inv_pos.mpr ha) hΔφ2 hΔφc x
    rw [CoulombEigenfunction.yukawaConv_def] at hy
    have hY1 : Integrable (fun y ↦ CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) *
        (-Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y)) volume := by
      have : (fun y ↦ CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) *
            (-Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y)) =
          fun y ↦ -(a ^ 2)⁻¹ * (CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) *
            (a ^ 2 * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y)) := by
        ext y; field_simp [ha.ne']
      rw [this]; exact hint_Y2.const_mul _
    have hY2 : Integrable (fun y ↦ CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) *
        ((a⁻¹) ^ 2 * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y)) volume :=
      integrable_yukawaKernel_sub_mul ha x (continuous_const.mul hΔφ2.continuous) hΔφc.mul_left
    have hy_split : (∫ y, CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) *
          (-Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y)) +
        ∫ y, CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) *
          ((a⁻¹) ^ 2 * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y) =
        Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
      rw [← integral_add hY1 hY2]
      simpa [smul_eq_mul, mul_add] using hy
    have hY : (∫ y, CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) *
          (a ^ 2 * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y)) =
        -(a ^ 2 * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) +
          ∫ y, CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) *
            Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y := by
      have hY1_eq : (∫ y, CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) *
            (a ^ 2 * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y)) =
          -(a ^ 2) * ∫ y, CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) *
            (-Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y ↦ by ring)
      have hY2_eq : (∫ y, CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) *
            ((a⁻¹) ^ 2 * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y)) =
          (a⁻¹) ^ 2 * ∫ y, CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) *
            Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y ↦ by ring)
      rw [hY2_eq] at hy_split
      rw [hY1_eq]
      have hsolve : (∫ y, CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) *
            (-Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) y)) =
          Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x -
            (a⁻¹) ^ 2 * ∫ y, CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) *
              Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y := by linarith
      rw [hsolve]
      field_simp [ha.ne']; ring
    have hL : a ^ 2 * ∫ y, coulombLaplacian a (x - y) *
          Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y =
        -(4 * Real.pi) * ∫ y, CoulombEigenfunction.yukawaKernel a⁻¹ (x - y) *
          Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hae] with y hy
      rw [coulombLaplacian_eq_yukawaKernel ha hy]
      field_simp [ha.ne']
    rw [hsp, hN, hY, hL]; ring
  rw [← hmain, hsplit_lhs, hterm1, hterm2]

end Papers.arxiv_2607_05919

end
