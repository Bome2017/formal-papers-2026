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

public import Papers.arxiv_2607_05919.SpaceD

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2607_05919.RegularityDiffSymDecay
import Papers.arxiv_2607_05919.RegularityIntegrability
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Equivalence of Integral and Distributional Solutions (Integral to Distributional)

This module proves the integral-to-distributional direction of Theorem `\ref{thD}`
(`20236.tex:1817-1955`): any positive solution $u \in L^{3(q-1)/2}(\mathbb{R}^3)$ of the scaled
modified Coulomb integral equation $u = c\,\mathcal{K}_a * u^q$ belongs to the energy space
$\mathcal{D}$ with canonical continuous representative `U.contFun = u` and satisfies the
distributional equation $(-\Delta + a^2 \Delta^2) U = (4\pi c)\,u^q$.

## Source correspondence

- §5, Theorem `\ref{thD}` (`20236.tex:1817-1955`): `thD_scaled`, `thD_sharp`, `thD_unscaled`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05919

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TopologicalSpace
  Topology
open scoped Convolution ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

local instance instFactOneLeSixEq2 : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instFactOneLeThreeEq2 : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instFactOneLeTwoEq2 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance instHolderTripleSixThreeTwoEq2 : ENNReal.HolderTriple 6 3 2 := by
  refine ⟨?_⟩
  rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num

/-! ### Young's $L^2 * L^1 \to L^2$ Convolution Estimate -/

private lemma measurable_coulombGrad (a : ℝ) : Measurable (coulombGrad a) := by
  have h : coulombGrad a = fun x ↦
      ((-1 + (‖x‖ / a + 1) * Real.exp (-‖x‖ / a)) / ‖x‖ ^ 3) • x :=
    funext (coulombGrad_def a)
  rw [h]
  have hn : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖) := continuous_norm.measurable
  have hcoeff : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (-1 + (‖x‖ / a + 1) * Real.exp (-‖x‖ / a)) / ‖x‖ ^ 3) :=
    (measurable_const.add (((hn.div_const a).add measurable_const).mul
      (Real.measurable_exp.comp (hn.neg.div_const a)))).div (hn.pow_const 3)
  exact hcoeff.smul measurable_id

private lemma measurable_coulombLaplacian (a : ℝ) : Measurable (coulombLaplacian a) := by
  have h : coulombLaplacian a = fun x ↦ -Real.exp (-‖x‖ / a) / (a ^ 2 * ‖x‖) :=
    funext (coulombLaplacian_def a)
  rw [h]
  have hn : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖) := continuous_norm.measurable
  exact (Real.measurable_exp.comp (hn.neg.div_const a)).neg.div (measurable_const.mul hn)

private lemma memLp_two_conv_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {K : EuclideanSpace ℝ (Fin 3) → F} (hK_meas : Measurable K) (hK : MemLp K 2 volume)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f volume) :
    MemLp (fun x ↦ ∫ y, f y • K (x - y)) 2 volume := by
  have hprod_meas : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      f p.2 • K (p.1 - p.2)) :=
    (hf_meas.comp measurable_snd).smul (hK_meas.comp (measurable_fst.sub measurable_snd))
  have hconv_aesm : AEStronglyMeasurable (fun x ↦ ∫ y, f y • K (x - y)) volume :=
    hprod_meas.aestronglyMeasurable.integral_prod_right'
  refine memLp_iff.mpr ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hconv_aesm]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hf_lt : (∫⁻ y : EuclideanSpace ℝ (Fin 3), ‖f y‖ₑ ∂volume) < (∞ : ℝ≥0∞) :=
    hf_int.hasFiniteIntegral
  have hK_lt : (∫⁻ z : EuclideanSpace ℝ (Fin 3), ‖K z‖ₑ ^ (2 : ℝ) ∂volume) < (∞ : ℝ≥0∞) := by
    have hlt := hK.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hK.aestronglyMeasurable] at hlt
    simp only [ENNReal.toReal_ofNat] at hlt
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
    exact lt_irrefl (∞ : ℝ≥0∞) hlt
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖∫ y, f y • K (x - y)‖ₑ ^ (2 : ℝ) ≤
        (∫⁻ y, ‖f y‖ₑ ∂volume) * ∫⁻ y, ‖f y‖ₑ * ‖K (x - y)‖ₑ ^ (2 : ℝ) ∂volume := by
    intro x
    have h1 : ‖∫ y, f y • K (x - y)‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ * ‖K (x - y)‖ₑ ∂volume := by
      calc ‖∫ y, f y • K (x - y)‖ₑ
          ≤ ∫⁻ y, ‖f y • K (x - y)‖ₑ ∂volume := eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ y, ‖f y‖ₑ * ‖K (x - y)‖ₑ ∂volume := by
            refine lintegral_congr fun y ↦ ?_
            rw [eNorm_smul]
    have hcs : ∫⁻ y, ‖f y‖ₑ * ‖K (x - y)‖ₑ ∂volume ≤
        (∫⁻ y, ‖f y‖ₑ ∂volume) ^ (1 / 2 : ℝ) *
          (∫⁻ y, ‖f y‖ₑ * ‖K (x - y)‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) := by
      have hconj : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
      have hA : AEMeasurable (fun y ↦ ‖f y‖ₑ ^ (2 : ℝ)⁻¹) volume :=
        (hf_meas.eNorm.pow_const _).aemeasurable
      have hB : AEMeasurable (fun y ↦ ‖f y‖ₑ ^ (2 : ℝ)⁻¹ * ‖K (x - y)‖ₑ) volume :=
        ((hf_meas.eNorm.pow_const _).mul
          (hK_meas.comp (measurable_const.sub measurable_id)).eNorm).aemeasurable
      have hle := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hA hB
      have hL : (∫⁻ y, ‖f y‖ₑ * ‖K (x - y)‖ₑ ∂volume) =
          ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)⁻¹ * (‖f y‖ₑ ^ (2 : ℝ)⁻¹ * ‖K (x - y)‖ₑ) ∂volume := by
        refine lintegral_congr fun y ↦ ?_
        rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
          show (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 by norm_num, ENNReal.rpow_one]
      have hR1 : (∫⁻ y, (‖f y‖ₑ ^ (2 : ℝ)⁻¹) ^ (2 : ℝ) ∂volume) =
          ∫⁻ y, ‖f y‖ₑ ∂volume := by
        refine lintegral_congr fun y ↦ ?_
        rw [← ENNReal.rpow_mul, show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one]
      have hR2 : (∫⁻ y, (‖f y‖ₑ ^ (2 : ℝ)⁻¹ * ‖K (x - y)‖ₑ) ^ (2 : ℝ) ∂volume) =
          ∫⁻ y, ‖f y‖ₑ * ‖K (x - y)‖ₑ ^ (2 : ℝ) ∂volume := by
        refine lintegral_congr fun y ↦ ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one]
      rw [hL, one_div]
      simpa only [Pi.mul_apply, hR1, hR2, one_div] using hle
    calc ‖∫ y, f y • K (x - y)‖ₑ ^ (2 : ℝ)
        ≤ (∫⁻ y, ‖f y‖ₑ * ‖K (x - y)‖ₑ ∂volume) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow h1 (by positivity)
      _ ≤ ((∫⁻ y, ‖f y‖ₑ ∂volume) ^ (1 / 2 : ℝ) *
            (∫⁻ y, ‖f y‖ₑ * ‖K (x - y)‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hcs (by positivity)
      _ = (∫⁻ y, ‖f y‖ₑ ∂volume) * ∫⁻ y, ‖f y‖ₑ * ‖K (x - y)‖ₑ ^ (2 : ℝ) ∂volume := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
            ENNReal.rpow_one]
  have hton_meas : AEMeasurable
      (Function.uncurry fun x y : EuclideanSpace ℝ (Fin 3) ↦
        ‖f y‖ₑ * ‖K (x - y)‖ₑ ^ (2 : ℝ)) (volume.prod volume) :=
    ((hf_meas.comp measurable_snd).eNorm.mul
      ((hK_meas.comp (measurable_fst.sub measurable_snd)).eNorm.pow_const 2)).aemeasurable
  have hbound : (∫⁻ x, ‖∫ y, f y • K (x - y)‖ₑ ^ (2 : ℝ) ∂volume) ≤
      (∫⁻ y, ‖f y‖ₑ ∂volume) * ((∫⁻ y, ‖f y‖ₑ ∂volume) *
        ∫⁻ z, ‖K z‖ₑ ^ (2 : ℝ) ∂volume) := by
    calc ∫⁻ x, ‖∫ y, f y • K (x - y)‖ₑ ^ (2 : ℝ) ∂volume
        ≤ ∫⁻ x, (∫⁻ y, ‖f y‖ₑ ∂volume) *
            ∫⁻ y, ‖f y‖ₑ * ‖K (x - y)‖ₑ ^ (2 : ℝ) ∂volume ∂volume :=
          lintegral_mono hpt
      _ = (∫⁻ y, ‖f y‖ₑ ∂volume) *
            ∫⁻ x, ∫⁻ y, ‖f y‖ₑ * ‖K (x - y)‖ₑ ^ (2 : ℝ) ∂volume ∂volume :=
          lintegral_const_mul' _ _ hf_lt.ne
      _ = (∫⁻ y, ‖f y‖ₑ ∂volume) *
            ∫⁻ y, ∫⁻ x, ‖f y‖ₑ * ‖K (x - y)‖ₑ ^ (2 : ℝ) ∂volume ∂volume := by
          rw [lintegral_lintegral_swap hton_meas]
      _ = (∫⁻ y, ‖f y‖ₑ ∂volume) *
            ∫⁻ y, ‖f y‖ₑ * ∫⁻ z, ‖K z‖ₑ ^ (2 : ℝ) ∂volume ∂volume := by
          congr 1
          refine lintegral_congr fun y ↦ ?_
          rw [lintegral_const_mul' _ _ eNorm_ne_top]
          congr 1
          exact lintegral_sub_right_eq_self (fun z ↦ ‖K z‖ₑ ^ (2 : ℝ)) y
      _ = (∫⁻ y, ‖f y‖ₑ ∂volume) * ((∫⁻ y, ‖f y‖ₑ ∂volume) *
            ∫⁻ z, ‖K z‖ₑ ^ (2 : ℝ) ∂volume) := by
          congr 1
          exact lintegral_mul_const _ hf_meas.eNorm
  exact (hbound.trans_lt (ENNReal.mul_lt_top hf_lt (ENNReal.mul_lt_top hf_lt hK_lt))).ne

/-! ### Weak Laplacian Identity for the Modified Coulomb Kernel -/

private lemma coulombLaplacian_sub_comm (a : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    coulombLaplacian a (x - y) = coulombLaplacian a (y - x) := by
  rw [coulombLaplacian_def, coulombLaplacian_def, norm_sub_rev]

private lemma integrable_comp_sub_left_mul_of_hasCompactSupport_eq2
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

private lemma integrable_newtonian_sub_mul_eq2 (x : EuclideanSpace ℝ (Fin 3))
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : Continuous g) (hcg : HasCompactSupport g) :
    Integrable (fun y ↦ TauCeti.newtonianKernel 3 (x - y) * g y) volume := by
  have hsub :=
    (TauCeti.hasWeakFDerivOn_newtonianKernel (n := 3) ⊤).locallyIntegrableOn
  have hloc : LocallyIntegrable (TauCeti.newtonianKernel 3) volume :=
    locallyIntegrableOn_univ.mp (by simpa using hsub)
  exact integrable_comp_sub_left_mul_of_hasCompactSupport_eq2 hloc hg hcg x

private lemma integrable_yukawaKernel_sub_mul_eq2 {a : ℝ} (ha : 0 < a)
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

/-- Weak Laplacian identity for the translated modified Coulomb kernel:
$\int \Delta\varphi(x)\,\mathcal{K}_a(x - y)\,dx =
  \int \varphi(x)\,\Delta\mathcal{K}_a(x - y)\,dx$. -/
private lemma integral_laplacian_mul_coulombKernel_sub {a : ℝ} (ha : 0 < a)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) (y : EuclideanSpace ℝ (Fin 3)) :
    ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * coulombKernel a (x - y) =
      ∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * coulombLaplacian a (x - y) := by
  have hφ2 : ContDiff ℝ 2 (φ : EuclideanSpace ℝ (Fin 3) → ℝ) := φ.contDiff.of_le (by simp)
  have hΔφ_cont : Continuous (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) := hφ2.continuous_laplacian
  have hΔφc : HasCompactSupport (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) :=
    φ.hasCompactSupport.laplacian
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume, y - x ≠ 0 := by
    rw [ae_iff]
    have : {x : EuclideanSpace ℝ (Fin 3) | ¬y - x ≠ 0} = {y} := by
      ext x; simp [sub_eq_zero, eq_comm]
    rw [this]; exact measure_singleton y
  have hint_N : Integrable (fun x ↦ TauCeti.newtonianKernel 3 (y - x) *
      Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) volume :=
    integrable_newtonian_sub_mul_eq2 y hΔφ_cont hΔφc
  have hint_Y : Integrable (fun x ↦ CoulombEigenfunction.yukawaKernel a⁻¹ (y - x) *
      Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) volume :=
    integrable_yukawaKernel_sub_mul_eq2 ha y hΔφ_cont hΔφc
  have hsp : (∫ x, Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * coulombKernel a (x - y)) =
      4 * Real.pi * ((∫ x, TauCeti.newtonianKernel 3 (y - x) *
          Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) -
        ∫ x, CoulombEigenfunction.yukawaKernel a⁻¹ (y - x) *
          Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) := by
    rw [← integral_sub hint_N hint_Y, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [coulombKernel_sub_comm a x y, coulombKernel_eq_four_pi_sub ha hx]; ring
  have hN : (∫ x, TauCeti.newtonianKernel 3 (y - x) *
        Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) = -(φ : EuclideanSpace ℝ (Fin 3) → ℝ) y := by
    have hcomm : (fun x ↦ TauCeti.newtonianKernel 3 (y - x) *
          Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) =
        fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * TauCeti.newtonianKernel 3 (x - y) := by
      ext x; rw [TauCeti.newtonianKernel_sub_comm, mul_comm]
    rw [hcomm, TauCeti.integral_laplacian_mul_newtonianKernel_sub (by norm_num) (by norm_num) hφ2
      φ.hasCompactSupport y]
  have hy := CoulombEigenfunction.yukawaConv_neg_laplacian_add (E := EuclideanSpace ℝ (Fin 3))
    (inv_pos.mpr ha) hφ2 φ.hasCompactSupport y
  rw [CoulombEigenfunction.yukawaConv_def] at hy
  have hY1 : Integrable (fun x ↦ CoulombEigenfunction.yukawaKernel a⁻¹ (y - x) *
      (-Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x)) volume := by
    simpa [mul_neg] using hint_Y.neg
  have hY2 : Integrable (fun x ↦ CoulombEigenfunction.yukawaKernel a⁻¹ (y - x) *
      ((a⁻¹) ^ 2 * (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x)) volume :=
    integrable_yukawaKernel_sub_mul_eq2 ha y (continuous_const.mul hφ2.continuous)
      φ.hasCompactSupport.mul_left
  have hy_split : (∫ x, CoulombEigenfunction.yukawaKernel a⁻¹ (y - x) *
        (-Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x)) +
      ∫ x, CoulombEigenfunction.yukawaKernel a⁻¹ (y - x) *
        ((a⁻¹) ^ 2 * (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) =
      (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y := by
    rw [← integral_add hY1 hY2]
    simpa [smul_eq_mul, mul_add] using hy
  have hY1_eq : (∫ x, CoulombEigenfunction.yukawaKernel a⁻¹ (y - x) *
        (-Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x)) =
      -∫ x, CoulombEigenfunction.yukawaKernel a⁻¹ (y - x) *
        Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hY2_eq : (∫ x, CoulombEigenfunction.yukawaKernel a⁻¹ (y - x) *
        ((a⁻¹) ^ 2 * (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x)) =
      (a⁻¹) ^ 2 * ∫ x, CoulombEigenfunction.yukawaKernel a⁻¹ (y - x) *
        (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [hY1_eq, hY2_eq] at hy_split
  have hY : (∫ x, CoulombEigenfunction.yukawaKernel a⁻¹ (y - x) *
        Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) =
      -(φ : EuclideanSpace ℝ (Fin 3) → ℝ) y +
        (a⁻¹) ^ 2 * ∫ x, CoulombEigenfunction.yukawaKernel a⁻¹ (y - x) *
          (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x := by linarith
  have hR : (∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * coulombLaplacian a (x - y)) =
      -(4 * Real.pi / a ^ 2) * ∫ x, CoulombEigenfunction.yukawaKernel a⁻¹ (y - x) *
        (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [coulombLaplacian_sub_comm a x y, coulombLaplacian_eq_yukawaKernel ha hx]; ring
  rw [hsp, hN, hY, hR]
  field_simp [ha.ne']; ring

/-! ### Construction of `D^{1,2}_0(ℝ³)` from $L^6$ Function with $L^2$ Weak Gradient -/

private lemma convolution_lsmul_comm_eq2 {f g : EuclideanSpace ℝ (Fin 3) → ℝ} :
    f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g =
      g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
  ext x
  rw [convolution_def, convolution_def, ← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]

private lemma eLpNorm_tail_tendsto_zero_eq2 {F : Type*} [NormedAddCommGroup F]
    {v : EuclideanSpace ℝ (Fin 3) → F} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hv : MemLp v p volume) :
    Tendsto (fun R : ℝ ↦ eLpNorm (Set.indicator {x | R ≤ ‖x‖} v) p volume) atTop (𝓝 0) := by
  set r := p.toReal
  have hrpos : 0 < r := ENNReal.toReal_pos hp0 hp_top
  have hint_norm : Integrable (fun x ↦ ‖v x‖ ^ r) volume := hv.integrable_norm_rpow hp0 hp_top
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
    have hcomp := ((ENNReal.continuous_rpow_const (y := r⁻¹)).tendsto (0 : ℝ≥0∞)).comp h0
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

private lemma eLpNorm_cutoff_sub_one_smul_le_eq2 {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v : EuclideanSpace ℝ (Fin 3) → F} (hv : AEStronglyMeasurable v volume)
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

private lemma mollify_grad_eq_of_weak {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu6 : MemLp u 6 volume) (hg2 : MemLp g 2 volume)
    (hweak : HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) u
      (fun x ↦ innerSL ℝ (g x)))
    {k : EuclideanSpace ℝ (Fin 3) → ℝ} (hk_cd : ContDiff ℝ (⊤ : ℕ∞) k)
    (hk_cs : HasCompactSupport k) :
    ∇ (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) =
      k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
  ext x i
  suffices hpt : ∇ (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x =
      (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x by rw [hpt]
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_gradient_left]
  have hv_eq : k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u =
      u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k :=
    convolution_lsmul_comm_eq2
  have hf := hk_cs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (hu6.locallyIntegrable (by norm_num)) (hk_cd.of_le (by simp)) x
  have hconv_fd := (hk_cs.fderiv (𝕜 := ℝ)).convolutionExists_right
    ((ContinuousLinearMap.lsmul ℝ ℝ).precompR (EuclideanSpace ℝ (Fin 3)))
    (hu6.locallyIntegrable (by norm_num)) (hk_cd.continuous_fderiv (by simp)) x
  have hfd : fderiv ℝ (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x w =
      ∫ t, u t * fderiv ℝ k (x - t) w := by
    rw [hv_eq, hf.fderiv, convolution_def, ContinuousLinearMap.integral_apply hconv_fd w]
    simp [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.lsmul_apply]
  let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ) :=
    ⟨fun t ↦ k (x - t), hk_cd.comp (contDiff_const.sub contDiff_id),
      hk_cs.comp_homeomorph (Homeomorph.subLeft x), fun _ _ ↦ trivial⟩
  have hψ_eval : ∀ t, (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) t = k (x - t) := fun _ ↦ rfl
  have hline : ∀ t, lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) t w =
      -(fderiv ℝ k (x - t) w) := fun t ↦ by
    have h1 := ((hk_cd.differentiable (by simp) (x - t)).hasFDerivAt.comp t
      ((hasFDerivAt_const x t).sub (hasFDerivAt_id t))).hasLineDerivAt w
    rw [show (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) = k ∘ (fun y ↦ x - y) from rfl, h1.lineDeriv]
    simp
  have hweak_w := (hweak.hasWeakLineDerivOn w).integral_lineDeriv_smul_eq_neg_integral_smul ψ
  have hψ_rhs : ∫ t, (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) t * ⟪g t, w⟫_ℝ =
      ⟪(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x, w⟫_ℝ := by
    have hint := hk_cs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      hk_cd.continuous (hg2.locallyIntegrable (by norm_num)) x
    have hcomm : ⟪∫ t, ((ContinuousLinearMap.lsmul ℝ ℝ) (k t)) (g (x - t)), w⟫_ℝ =
        ⟪w, ∫ t, ((ContinuousLinearMap.lsmul ℝ ℝ) (k t)) (g (x - t))⟫_ℝ :=
      real_inner_comm _ _
    rw [convolution_def, hcomm, ← integral_inner hint w,
      ← integral_sub_left_eq_self (fun t ↦ (ψ : _ → ℝ) t * ⟪g t, w⟫_ℝ) volume x]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [hψ_eval, sub_sub_cancel, ContinuousLinearMap.lsmul_apply, real_inner_smul_right,
      real_inner_comm w]
  rw [hfd, ← hψ_rhs]
  calc ∫ t, u t * fderiv ℝ k (x - t) w
      = -∫ t, lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) t w * u t := by
        rw [← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only; rw [hline]; ring
    _ = ∫ t, (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) t * ⟪g t, w⟫_ℝ := by
        simpa [innerSL_apply_apply, smul_eq_mul] using neg_eq_iff_eq_neg.mpr hweak_w

/-- Any $u \in L^6(\mathbb{R}^3)$ with weak gradient $g \in L^2(\mathbb{R}^3, \mathbb{R}^3)$
is represented by an element of $D^{1,2}_0(\mathbb{R}^3)$. -/
private lemma exists_d1p0_of_memLp_six_weak_grad {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu6 : MemLp u 6 volume) (hg2 : MemLp g 2 volume)
    (hweak : HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) u
      (fun x ↦ innerSL ℝ (g x))) :
    ∃ d : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3)))
        (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2,
      (sobolev6L d : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume] u ∧
      (d : Lp (EuclideanSpace ℝ (Fin 3)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin 3))))) =ᵐ[volume] g := by
  have hex_eps : ∀ ε : ℝ, 0 < ε →
      ∃ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ),
        eLpNorm ((φ : EuclideanSpace ℝ (Fin 3) → ℝ) - u) 6 volume < ENNReal.ofReal ε ∧
        eLpNorm (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - g) 2 volume < ENNReal.ofReal ε := by
    intro ε hε
    -- Step 1: mollify `u` and `g`
    set ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ContDiffBump.shrinking zero_lt_one
    have hρ_tend : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) :=
      ContDiffBump.tendsto_rOut_shrinking zero_lt_one
    have hm0 : Tendsto (fun k ↦ eLpNorm ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
        volume] u - u) 6 volume) atTop (𝓝 0) :=
      TauCeti.tendsto_eLpNorm_normed_convolution_sub (by norm_num) hρ_tend hu6
    have hm1 : Tendsto (fun k ↦ eLpNorm ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
        volume] g - g) 2 volume) atTop (𝓝 0) :=
      TauCeti.tendsto_eLpNorm_normed_convolution_sub (by norm_num) hρ_tend hg2
    obtain ⟨k, hk0, hk1⟩ := ((hm0.eventually (gt_mem_nhds
      (ENNReal.ofReal_pos.mpr (half_pos hε)))).and
      (hm1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε))))).exists
    set ψk := (ρ k).normed (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    have hψk_cd : ContDiff ℝ (⊤ : ℕ∞) ψk := (ρ k).contDiff_normed
    have hψk_cs : HasCompactSupport ψk := (ρ k).hasCompactSupport_normed
    set v : EuclideanSpace ℝ (Fin 3) → ℝ := ψk ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
    have hv_cd : ContDiff ℝ (⊤ : ℕ∞) v := by
      rw [show v = u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψk from convolution_lsmul_comm_eq2]
      exact hψk_cs.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        (hu6.locallyIntegrable (by norm_num)) hψk_cd
    have hgrad_v : ∇ v = ψk ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g :=
      mollify_grad_eq_of_weak hu6 hg2 hweak hψk_cd hψk_cs
    have hv_mem6 : MemLp v 6 volume := memLp_iff.mpr
      ((TauCeti.eLpNorm_normed_convolution_le (by norm_num) (ρ k) hu6).trans_lt hu6.eLpNorm_lt_top)
    have hgv_mem2 : MemLp (∇ v) 2 volume := by
      rw [hgrad_v]
      exact memLp_iff.mpr
        ((TauCeti.eLpNorm_normed_convolution_le (by norm_num) (ρ k) hg2).trans_lt
          hg2.eLpNorm_lt_top)
    -- Step 2: cutoff `v` at large radius `R`
    have ht0 : Tendsto (fun R : ℝ ↦ eLpNorm (Set.indicator {x | R ≤ ‖x‖} v) 6 volume)
        atTop (𝓝 0) :=
      eLpNorm_tail_tendsto_zero_eq2 (by norm_num) ENNReal.ofNat_ne_top hv_mem6
    have ht1 : Tendsto (fun R : ℝ ↦ eLpNorm (Set.indicator {x | R ≤ ‖x‖} (∇ v)) 2 volume)
        atTop (𝓝 0) :=
      eLpNorm_tail_tendsto_zero_eq2 (by norm_num) ENNReal.ofNat_ne_top hgv_mem2
    have hgrad_tail : Tendsto (fun R : ℝ ↦
        eLpNorm (Set.indicator {x | R ≤ ‖x‖} v) 6 volume * eLpNorm (∇ cutoffUnit) 3 volume)
        atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.mul_const ht0
        (Or.inr memLp_three_gradient_cutoffUnit.eLpNorm_lt_top.ne)
      rwa [zero_mul] at h
    have hR_ev : ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧
        eLpNorm (Set.indicator {x | R ≤ ‖x‖} v) 6 volume < ENNReal.ofReal (ε / 2) ∧
        eLpNorm (Set.indicator {x | R ≤ ‖x‖} (∇ v)) 2 volume < ENNReal.ofReal (ε / 4) ∧
        eLpNorm (Set.indicator {x | R ≤ ‖x‖} v) 6 volume * eLpNorm (∇ cutoffUnit) 3 volume <
          ENNReal.ofReal (ε / 4) := by
      refine ((((eventually_ge_atTop (1 : ℝ)).and
        (ht0.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity))))).and
        (ht1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity))))).and
        (hgrad_tail.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))))
        |>.mono fun R h ↦ ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
    obtain ⟨R, hR1, hR0, hR1a, hR1b⟩ := hR_ev.exists
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ) :=
      ⟨fun x ↦ cutoffRadius R x * v x, (contDiff_cutoffRadius R).mul hv_cd,
        (hasCompactSupport_cutoffRadius hRpos).mul_right, fun _ _ ↦ trivial⟩
    have hφ_sub_v : eLpNorm ((φ : EuclideanSpace ℝ (Fin 3) → ℝ) - v) 6 volume <
        ENNReal.ofReal (ε / 2) := by
      have hsplit : (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - v =
          fun x ↦ (cutoffRadius R x - 1) • v x := by
        ext x; change cutoffRadius R x * v x - v x = _; rw [smul_eq_mul]; ring
      rw [hsplit]
      exact (eLpNorm_cutoff_sub_one_smul_le_eq2 hv_mem6.aestronglyMeasurable hRpos 6).trans_lt hR0
    have hgrad_φ_sub_v : eLpNorm (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - ∇ v) 2 volume <
        ENNReal.ofReal (ε / 2) := by
      have hgrad_φ : ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) =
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
        have hφ_fun : (φ : EuclideanSpace ℝ (Fin 3) → ℝ) = cutoffRadius R * v := rfl
        have hg : ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x =
            cutoffRadius R x • ∇ v x + v x • ∇ (cutoffRadius R) x := by
          refine ext_inner_right ℝ fun w ↦ ?_
          rw [inner_gradient_left, hφ_fun, hmul.fderiv]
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
                eLpNorm (∇ cutoffUnit) 3 volume := by
              rw [eLpNorm_three_gradient_cutoffRadius hRpos]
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
              eLpNorm (Set.indicator {x | R ≤ ‖x‖} v) 6 volume *
                eLpNorm (∇ cutoffUnit) 3 volume := by
            gcongr
            exact eLpNorm_cutoff_sub_one_smul_le_eq2
              (continuous_gradient_of_contDiff hv_cd).aestronglyMeasurable hRpos 2
        _ < ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := ENNReal.add_lt_add hR1a hR1b
        _ = ENNReal.ofReal (ε / 2) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    refine ⟨φ, ?_, ?_⟩
    · have hsp : (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - u =
          ((φ : EuclideanSpace ℝ (Fin 3) → ℝ) - v) + (v - u) := by ext x; simp
      calc eLpNorm ((φ : EuclideanSpace ℝ (Fin 3) → ℝ) - u) 6 volume
          ≤ eLpNorm ((φ : EuclideanSpace ℝ (Fin 3) → ℝ) - v) 6 volume +
              eLpNorm (v - u) 6 volume := by
            rw [hsp]; exact eLpNorm_add_le (by norm_num)
        _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hφ_sub_v hk0
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    · have hsp : ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - g =
          (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - ∇ v) + (∇ v - g) := by ext x i; simp
      have hk1' : eLpNorm (∇ v - g) 2 volume < ENNReal.ofReal (ε / 2) := by rwa [hgrad_v]
      calc eLpNorm (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - g) 2 volume
          ≤ eLpNorm (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) - ∇ v) 2 volume +
              eLpNorm (∇ v - g) 2 volume := by
            rw [hsp]; exact eLpNorm_add_le (by norm_num)
        _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
            ENNReal.add_lt_add hgrad_φ_sub_v hk1'
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  choose φ hφ0 hφ1 using fun n : ℕ ↦ hex_eps ((n : ℝ) + 1)⁻¹ (by positivity)
  have hlim0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using ENNReal.tendsto_ofReal h0
  have hfun : Tendsto (fun n ↦ eLpNorm ((φ n : EuclideanSpace ℝ (Fin 3) → ℝ) - u) 6
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin 3))))) atTop (𝓝 0) := by
    simp only [Opens.coe_top, Measure.restrict_univ]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
      (fun _ ↦ zero_le) (fun n ↦ (hφ0 n).le)
  have hgrad : Tendsto (fun n ↦ eLpNorm (∇ (φ n : EuclideanSpace ℝ (Fin 3) → ℝ) - g) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin 3))))) atTop (𝓝 0) := by
    simp only [Opens.coe_top, Measure.restrict_univ]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
      (fun _ ↦ zero_le) (fun n ↦ (hφ1 n).le)
  have hu6' : MemLp u 6 ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
      (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))) := by
    simpa [Opens.coe_top] using hu6
  have hg2' : MemLp g 2 ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
      (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))) := by
    simpa [Opens.coe_top] using hg2
  obtain ⟨d, hd_u, hd_g⟩ := TauCeti.D1p0.exists_sobolevEmbeddingL_ae_eq_of_tendsto
    ENNReal.ofNat_ne_top hexp32 hu6' hg2' φ hfun hgrad
  refine ⟨d, ?_, ?_⟩
  · rw [sobolev6L_def]
    simpa [Opens.coe_top] using hd_u
  · simpa [Opens.coe_top] using hd_g

/-! ### Weak Gradient, Weak Laplacian, and Distributional PDE for Scaled Integral Solutions -/

private lemma hasWeakFDerivOn_of_scaled_conv {a c : ℝ} (ha : 0 < a)
    {u f : EuclideanSpace ℝ (Fin 3) → ℝ} (hu6 : MemLp u 6 volume)
    (hf_meas : Measurable f) (hf_int : Integrable f volume)
    (heq : ∀ x, u x = c * ∫ y, coulombKernel a (x - y) * f y) :
    HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) u
      (fun x ↦ innerSL ℝ (c • ∫ y, f y • coulombGrad a (x - y))) := by
  set g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ c • ∫ y, f y • coulombGrad a (x - y)
  have hg2 : MemLp g 2 volume :=
    (memLp_two_conv_smul (measurable_coulombGrad a) (memLp_coulombGrad ha) hf_meas
      hf_int).const_smul c
  rw [hasWeakFDerivOn_iff]
  intro v
  have hu_loc : LocallyIntegrableOn u (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) volume :=
    (hu6.locallyIntegrable (by norm_num)).locallyIntegrableOn _
  have hgv_loc : LocallyIntegrableOn (fun x ↦ innerSL ℝ (g x) v)
      (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) volume := by
    have hmem : MemLp (fun x ↦ ⟪g x, v⟫_ℝ) 2 volume := by
      have h1 : MemLp (fun x ↦ ‖g x‖ * ‖v‖) 2 volume := hg2.norm.mul_const ‖v‖
      refine h1.mono' (hg2.aestronglyMeasurable.inner aestronglyMeasurable_const)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _
    exact (hmem.locallyIntegrable (by norm_num)).locallyIntegrableOn _
  rw [hasWeakLineDerivOn_iff hu_loc hgv_loc]
  intro φ hφ_cd hφ_cs _
  have hline_cont : Continuous (fun x ↦ lineDeriv ℝ φ x v) := by
    have hfd : Continuous (fun x ↦ fderiv ℝ φ x v) :=
      ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
    refine hfd.congr fun x ↦ ?_
    exact ((hφ_cd.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v).lineDeriv.symm
  have hline_cs : HasCompactSupport (fun x ↦ lineDeriv ℝ φ x v) := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun x hx ↦ ?_
    by_contra hnot
    have h0 : lineDeriv ℝ φ x v = 0 := by
      have hev : φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_tsupport φ |>.isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfd : fderiv ℝ φ x = 0 := by
        rw [hev.fderiv_eq]
        exact fderiv_const_apply (0 : ℝ)
      have hld := ((hφ_cd.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v).lineDeriv
      rw [hld, hfd, zero_apply]
    exact hx h0
  have hline_int : Integrable (fun x ↦ ‖lineDeriv ℝ φ x v‖) volume :=
    hline_cont.norm.integrable_of_hasCompactSupport hline_cs.norm
  have hφ_int : Integrable (fun x ↦ ‖φ x‖) volume :=
    hφ_cd.continuous.norm.integrable_of_hasCompactSupport hφ_cs.norm
  -- Fubini 1: swap `x` and `y` on LHS
  have hfub1 : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      lineDeriv ℝ φ p.1 v * (coulombKernel a (p.1 - p.2) * f p.2)) (volume.prod volume) := by
    have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        a⁻¹ * (‖lineDeriv ℝ φ p.1 v‖ * ‖f p.2‖)) (volume.prod volume) :=
      (hline_int.mul_prod hf_int.norm).const_mul a⁻¹
    have hmeas_p : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          lineDeriv ℝ φ p.1 v * (coulombKernel a (p.1 - p.2) * f p.2)) (volume.prod volume) :=
      (hline_cont.comp continuous_fst).aestronglyMeasurable.mul
        (((continuous_coulombKernel ha).comp
          (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
          (hf_meas.comp measurable_snd).aestronglyMeasurable)
    refine hdom.mono' hmeas_p (ae_of_all _ fun p ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (coulombKernel_nonneg ha.le _)]
    calc ‖lineDeriv ℝ φ p.1 v‖ * (coulombKernel a (p.1 - p.2) * ‖f p.2‖)
        = coulombKernel a (p.1 - p.2) * (‖lineDeriv ℝ φ p.1 v‖ * ‖f p.2‖) := by ring
      _ ≤ a⁻¹ * (‖lineDeriv ℝ φ p.1 v‖ * ‖f p.2‖) :=
          mul_le_mul_of_nonneg_right (coulombKernel_le_inv ha _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  -- Fubini 2: swap `y` and `x` on RHS
  have hfub2 : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      φ p.1 * (f p.2 * ⟪coulombGrad a (p.1 - p.2), v⟫_ℝ)) (volume.prod volume) := by
    have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        ((2 * a ^ 2)⁻¹ * ‖v‖) * (‖φ p.1‖ * ‖f p.2‖)) (volume.prod volume) :=
      (hφ_int.mul_prod hf_int.norm).const_mul ((2 * a ^ 2)⁻¹ * ‖v‖)
    have hmeas_p : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          φ p.1 * (f p.2 * ⟪coulombGrad a (p.1 - p.2), v⟫_ℝ)) (volume.prod volume) :=
      (hφ_cd.continuous.comp continuous_fst).aestronglyMeasurable.mul
        ((hf_meas.comp measurable_snd).aestronglyMeasurable.mul
          (((measurable_coulombGrad a).comp
            (measurable_fst.sub measurable_snd)).aestronglyMeasurable.inner
            aestronglyMeasurable_const))
    refine hdom.mono' hmeas_p (ae_of_all _ fun p ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs ⟪_, _⟫_ℝ]
    have hin : |⟪coulombGrad a (p.1 - p.2), v⟫_ℝ| ≤ (2 * a ^ 2)⁻¹ * ‖v‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_coulombGrad_le ha _) (norm_nonneg _))
    calc ‖φ p.1‖ * (‖f p.2‖ * |⟪coulombGrad a (p.1 - p.2), v⟫_ℝ|)
        = |⟪coulombGrad a (p.1 - p.2), v⟫_ℝ| * (‖φ p.1‖ * ‖f p.2‖) := by ring
      _ ≤ (2 * a ^ 2)⁻¹ * ‖v‖ * (‖φ p.1‖ * ‖f p.2‖) :=
          mul_le_mul_of_nonneg_right hin (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  -- For each `y`, apply weak gradient of `coulombKernel a` to shifted `φ`
  have hshift : ∀ y : EuclideanSpace ℝ (Fin 3),
      (∫ x, lineDeriv ℝ φ x v * coulombKernel a (x - y)) =
        -∫ x, φ x * ⟪coulombGrad a (x - y), v⟫_ℝ := by
    intro y
    let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ) :=
      ⟨fun z ↦ φ (z + y), hφ_cd.comp (contDiff_id.add contDiff_const),
        hφ_cs.comp_homeomorph (Homeomorph.addRight y), fun _ _ ↦ trivial⟩
    have hψ_line : ∀ z, lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) z v =
        lineDeriv ℝ φ (z + y) v := fun z ↦ by
      have h1 := ((hφ_cd.differentiable (by simp) (z + y)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).add_const y)).hasLineDerivAt v
      have h2 := ((hφ_cd.differentiable (by simp) (z + y)).hasFDerivAt.hasLineDerivAt v)
      change lineDeriv ℝ (φ ∘ fun x ↦ id x + y) z v = _
      rw [h1.lineDeriv, h2.lineDeriv]
      simp
    have hwk := ((hasWeakFDerivOn_coulombKernel ha ⊤).hasWeakLineDerivOn
      v).integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hlhs : (∫ x, lineDeriv ℝ φ x v * coulombKernel a (x - y)) =
        ∫ z, lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) z v • coulombKernel a z := by
      rw [← integral_add_right_eq_self
        (fun x ↦ lineDeriv ℝ φ x v * coulombKernel a (x - y)) y]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [hψ_line, smul_eq_mul, add_sub_cancel_right]
    have hrhs : (∫ x, φ x * ⟪coulombGrad a (x - y), v⟫_ℝ) =
        ∫ z, (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) z • innerSL ℝ (coulombGrad a z) v := by
      rw [← integral_add_right_eq_self (fun x ↦ φ x * ⟪coulombGrad a (x - y), v⟫_ℝ) y]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      change φ (z + y) * ⟪coulombGrad a (z + y - y), v⟫_ℝ = φ (z + y) • ⟪coulombGrad a z, v⟫_ℝ
      rw [add_sub_cancel_right, smul_eq_mul]
    rw [hlhs, hrhs]
    exact hwk
  -- Pointwise inner product passes under the `y`-integral
  have hint_g : ∀ x : EuclideanSpace ℝ (Fin 3),
      Integrable (fun y ↦ f y • coulombGrad a (x - y)) volume := fun x ↦ by
    refine (hf_int.norm.mul_const (2 * a ^ 2)⁻¹).mono'
      (hf_meas.aestronglyMeasurable.smul
        ((measurable_coulombGrad a).comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_coulombGrad_le ha _) (norm_nonneg _)
  -- Assemble the chain of equalities
  calc ∫ x, lineDeriv ℝ φ x v • u x
      = c * ∫ x, ∫ y, lineDeriv ℝ φ x v * (coulombKernel a (x - y) * f y) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [smul_eq_mul, heq x, ← mul_assoc, mul_comm (lineDeriv ℝ φ x v) c, mul_assoc]
        congr 1
        rw [← integral_const_mul]
    _ = c * ∫ y, ∫ x, lineDeriv ℝ φ x v * (coulombKernel a (x - y) * f y) := by
        rw [integral_integral_swap hfub1]
    _ = c * ∫ y, f y * (-∫ x, φ x * ⟪coulombGrad a (x - y), v⟫_ℝ) := by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [← hshift y, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
    _ = -c * ∫ y, ∫ x, φ x * (f y * ⟪coulombGrad a (x - y), v⟫_ℝ) := by
        rw [neg_mul, ← mul_neg, ← integral_neg]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [show f y * (-∫ x, φ x * ⟪coulombGrad a (x - y), v⟫_ℝ) =
          -(f y * ∫ x, φ x * ⟪coulombGrad a (x - y), v⟫_ℝ) by ring,
          ← integral_const_mul]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
    _ = -c * ∫ x, ∫ y, φ x * (f y * ⟪coulombGrad a (x - y), v⟫_ℝ) := by
        rw [← integral_integral_swap hfub2]
    _ = -∫ x, φ x • innerSL ℝ (g x) v := by
        rw [neg_mul, ← integral_const_mul]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [g]
        have hcomm : ⟪∫ y, f y • coulombGrad a (x - y), v⟫_ℝ =
            ⟪v, ∫ y, f y • coulombGrad a (x - y)⟫_ℝ := real_inner_comm _ _
        rw [smul_eq_mul, innerSL_apply_apply, real_inner_smul_left, hcomm,
          ← integral_inner (hint_g x) v, ← mul_assoc, mul_comm (φ x) c, mul_assoc]
        congr 1
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [real_inner_smul_right, real_inner_comm v]

private lemma integrable_prod_phi_coulombLaplacian_mul {a : ℝ} (ha : 0 < a)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ))
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f volume) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      (φ : EuclideanSpace ℝ (Fin 3) → ℝ) p.1 * (coulombLaplacian a (p.1 - p.2) * f p.2))
      (volume.prod volume) := by
  have hmeas_p : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      (φ : EuclideanSpace ℝ (Fin 3) → ℝ) p.1 * (coulombLaplacian a (p.1 - p.2) * f p.2)) :=
    (φ.contDiff.continuous.measurable.comp measurable_fst).mul
      (((measurable_coulombLaplacian a).comp (measurable_fst.sub measurable_snd)).mul
        (hf_meas.comp measurable_snd))
  refine ⟨hmeas_p.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hmeas_p.eNorm.aemeasurable]
  have hswap_meas : AEMeasurable
      (Function.uncurry fun x y : EuclideanSpace ℝ (Fin 3) ↦
        ‖(φ : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (coulombLaplacian a (x - y) * f y)‖ₑ) (volume.prod volume) :=
    hmeas_p.eNorm.aemeasurable
  rw [lintegral_lintegral_swap hswap_meas]
  have hφ2 : MemLp (φ : EuclideanSpace ℝ (Fin 3) → ℝ) 2 volume :=
    φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hL2 : MemLp (coulombLaplacian a) 2 volume := memLp_coulombLaplacian ha
  have hconj : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hinner : ∀ y : EuclideanSpace ℝ (Fin 3),
      (∫⁻ x, ‖(φ : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (coulombLaplacian a (x - y) * f y)‖ₑ ∂volume) ≤
        ‖f y‖ₑ * (eLpNorm (φ : EuclideanSpace ℝ (Fin 3) → ℝ) 2 volume *
          eLpNorm (coulombLaplacian a) 2 volume) := by
    intro y
    have hrew : (fun x ↦ ‖(φ : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (coulombLaplacian a (x - y) * f y)‖ₑ) =
        fun x ↦ ‖f y‖ₑ * (‖(φ : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ₑ *
          ‖coulombLaplacian a (x - y)‖ₑ) := by
      ext x; rw [eNorm_mul, eNorm_mul]; ring
    rw [hrew, lintegral_const_mul' _ _ eNorm_ne_top]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hA : AEMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ‖(φ : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ₑ) volume :=
      φ.contDiff.continuous.measurable.eNorm.aemeasurable
    have hB : AEMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ‖coulombLaplacian a (x - y)‖ₑ) volume :=
      ((measurable_coulombLaplacian a).comp
        (measurable_id.sub (measurable_const (a := y)))).eNorm.aemeasurable
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hA hB
    have h1 : (∫⁻ x, ‖(φ : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ₑ ^ (2 : ℝ) ∂volume) ^ (2 : ℝ)⁻¹ =
        eLpNorm (φ : EuclideanSpace ℝ (Fin 3) → ℝ) 2 volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hφ2.aestronglyMeasurable]
      simp
    have h2 : (∫⁻ x, ‖coulombLaplacian a (x - y)‖ₑ ^ (2 : ℝ) ∂volume) ^ (2 : ℝ)⁻¹ =
        eLpNorm (coulombLaplacian a) 2 volume := by
      rw [lintegral_sub_right_eq_self (fun z ↦ ‖coulombLaplacian a z‖ₑ ^ (2 : ℝ)) y,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          hL2.aestronglyMeasurable]
      simp
    simpa only [Pi.mul_apply, one_div, h1, h2] using hcs
  calc ∫⁻ y, ∫⁻ x, ‖(φ : EuclideanSpace ℝ (Fin 3) → ℝ) x *
        (coulombLaplacian a (x - y) * f y)‖ₑ ∂volume ∂volume
      ≤ ∫⁻ y, ‖f y‖ₑ * (eLpNorm (φ : EuclideanSpace ℝ (Fin 3) → ℝ) 2 volume *
          eLpNorm (coulombLaplacian a) 2 volume) ∂volume :=
        lintegral_mono hinner
    _ = (∫⁻ y, ‖f y‖ₑ ∂volume) * (eLpNorm (φ : EuclideanSpace ℝ (Fin 3) → ℝ) 2 volume *
          eLpNorm (coulombLaplacian a) 2 volume) :=
        lintegral_mul_const _ hf_meas.eNorm
    _ < (∞ : ℝ≥0∞) :=
        ENNReal.mul_lt_top hf_int.hasFiniteIntegral
          (ENNReal.mul_lt_top hφ2.eLpNorm_lt_top hL2.eLpNorm_lt_top)

private lemma weak_laplacian_of_scaled_conv {a c : ℝ} (ha : 0 < a)
    {u f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_meas : Measurable f) (hf_int : Integrable f volume)
    (heq : ∀ x, u x = c * ∫ y, coulombKernel a (x - y) * f y)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * u x =
      ∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x *
        (c * ∫ y, coulombLaplacian a (x - y) * f y) := by
  have hΔφ_cont : Continuous (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) :=
    (φ.contDiff.of_le (by simp)).continuous_laplacian
  have hΔφ_cs : HasCompactSupport (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) :=
    φ.hasCompactSupport.laplacian
  have hΔφ_int : Integrable (fun x ↦ ‖Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x‖) volume :=
    hΔφ_cont.norm.integrable_of_hasCompactSupport hΔφ_cs.norm
  have hfub1 : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) p.1 * (coulombKernel a (p.1 - p.2) * f p.2))
      (volume.prod volume) := by
    have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        a⁻¹ * (‖Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) p.1‖ * ‖f p.2‖)) (volume.prod volume) :=
      (hΔφ_int.mul_prod hf_int.norm).const_mul a⁻¹
    have hmeas_p : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) p.1 * (coulombKernel a (p.1 - p.2) * f p.2))
        (volume.prod volume) :=
      (hΔφ_cont.comp continuous_fst).aestronglyMeasurable.mul
        (((continuous_coulombKernel ha).comp
          (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
          (hf_meas.comp measurable_snd).aestronglyMeasurable)
    refine hdom.mono' hmeas_p (ae_of_all _ fun p ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (coulombKernel_nonneg ha.le _)]
    calc ‖Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) p.1‖ * (coulombKernel a (p.1 - p.2) * ‖f p.2‖)
        = coulombKernel a (p.1 - p.2) * (‖Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) p.1‖ * ‖f p.2‖) := by
          ring
      _ ≤ a⁻¹ * (‖Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) p.1‖ * ‖f p.2‖) :=
          mul_le_mul_of_nonneg_right (coulombKernel_le_inv ha _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hfub2 := integrable_prod_phi_coulombLaplacian_mul ha φ hf_meas hf_int
  calc ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * u x
      = c * ∫ x, ∫ y, Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (coulombKernel a (x - y) * f y) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [heq x, ← mul_assoc, mul_comm (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) c, mul_assoc]
        congr 1
        rw [← integral_const_mul]
    _ = c * ∫ y, ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (coulombKernel a (x - y) * f y) := by
        rw [integral_integral_swap hfub1]
    _ = c * ∫ y, f y * ∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          coulombLaplacian a (x - y) := by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [← integral_laplacian_mul_coulombKernel_sub ha φ y, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
    _ = c * ∫ y, ∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (coulombLaplacian a (x - y) * f y) := by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
    _ = c * ∫ x, ∫ y, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (coulombLaplacian a (x - y) * f y) := by
        rw [← integral_integral_swap hfub2]
    _ = ∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (c * ∫ y, coulombLaplacian a (x - y) * f y) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [← mul_assoc, mul_comm ((φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) c, mul_assoc]
        congr 1
        rw [← integral_const_mul]

private lemma dist_pde_of_scaled_conv {a c : ℝ} (ha : 0 < a)
    {u f : EuclideanSpace ℝ (Fin 3) → ℝ} (hu_cont : Continuous u)
    (hf_meas : Measurable f) (hf_int : Integrable f volume)
    (heq : ∀ x, u x = c * ∫ y, coulombKernel a (x - y) * f y)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    (-∫ x, u x * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) +
      a ^ 2 * ∫ x, u x * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) x =
        (4 * Real.pi * c) * ∫ x, f x * (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
  have hΔφ_cont : Continuous (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) :=
    (φ.contDiff.of_le (by simp)).continuous_laplacian
  have hΔ2φ_cont : Continuous (Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ))) :=
    (φ.contDiff.laplacian (m := (2 : ℕ∞)) (by simp)).continuous_laplacian
  have hΔφ_cs : HasCompactSupport (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) :=
    φ.hasCompactSupport.laplacian
  have hΔ2φ_cs : HasCompactSupport (Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ))) :=
    hΔφ_cs.laplacian
  set ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    -Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x +
      a ^ 2 * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) x
  have hψ_cont : Continuous ψ := hΔφ_cont.neg.add (continuous_const.mul hΔ2φ_cont)
  have hψ_cs : HasCompactSupport ψ := hΔφ_cs.neg.add hΔ2φ_cs.mul_left
  have hψ_int : Integrable (fun x ↦ ‖ψ x‖) volume :=
    hψ_cont.norm.integrable_of_hasCompactSupport hψ_cs.norm
  have hint1 : Integrable (fun x ↦ -(u x * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x)) volume :=
    (hu_cont.mul hΔφ_cont).neg.integrable_of_hasCompactSupport hΔφ_cs.mul_left.neg
  have hint2 : Integrable (fun x ↦ a ^ 2 * (u x *
      Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) x)) volume :=
    (continuous_const.mul (hu_cont.mul hΔ2φ_cont)).integrable_of_hasCompactSupport
      hΔ2φ_cs.mul_left.mul_left
  have hfub : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      (coulombKernel a (p.1 - p.2) * ψ p.1) * f p.2) (volume.prod volume) := by
    have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        a⁻¹ * (‖ψ p.1‖ * ‖f p.2‖)) (volume.prod volume) :=
      (hψ_int.mul_prod hf_int.norm).const_mul a⁻¹
    have hmeas_p : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          (coulombKernel a (p.1 - p.2) * ψ p.1) * f p.2) (volume.prod volume) :=
      (((continuous_coulombKernel ha).comp
        (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
        (hψ_cont.comp continuous_fst).aestronglyMeasurable).mul
        (hf_meas.comp measurable_snd).aestronglyMeasurable
    refine hdom.mono' hmeas_p (ae_of_all _ fun p ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (coulombKernel_nonneg ha.le _)]
    calc coulombKernel a (p.1 - p.2) * ‖ψ p.1‖ * ‖f p.2‖
        = coulombKernel a (p.1 - p.2) * (‖ψ p.1‖ * ‖f p.2‖) := by ring
      _ ≤ a⁻¹ * (‖ψ p.1‖ * ‖f p.2‖) :=
          mul_le_mul_of_nonneg_right (coulombKernel_le_inv ha _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc (-∫ x, u x * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) +
        a ^ 2 * ∫ x, u x * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) x
      = (∫ x, -(u x * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x)) +
          ∫ x, a ^ 2 * (u x * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) x) := by
        rw [integral_neg, integral_const_mul]
    _ = ∫ x, u x * ψ x := by
        rw [← integral_add hint1 hint2]
        refine integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [ψ]; ring)
    _ = c * ∫ x, ∫ y, (coulombKernel a (x - y) * ψ x) * f y := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [heq x, mul_assoc]
        congr 1
        rw [← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring)
    _ = c * ∫ y, ∫ x, (coulombKernel a (x - y) * ψ x) * f y := by
        rw [integral_integral_swap hfub]
    _ = c * ∫ y, (4 * Real.pi * (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y) * f y := by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [integral_mul_const]
        congr 1
        have hcomm : (fun x ↦ coulombKernel a (x - y) * ψ x) =
            fun x ↦ coulombKernel a (y - x) * ψ x := by
          ext x; rw [coulombKernel_sub_comm]
        rw [hcomm]
        exact integral_coulombKernel_mul_neg_laplacian_add_biharmonic ha φ y
    _ = (4 * Real.pi * c) * ∫ x, f x * (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring)

/-! ### Main Theorems (Section 5: Theorem `\ref{thD}`) -/

/-- For any `a > 0`, `c > 0`, `q > 0`, if `u ∈ L^{3(q-1)/2}(ℝ³)` is a positive pointwise solution
of the scaled Coulomb integral equation `u(x) = c ∫ K_a(x - y) u(y)^q dy`, then `u` belongs to
`SpaceD` (with `U.contFun = u`) and satisfies `(-Δ + a² Δ²) U = (4π c) u^q` in distribution
sense. -/
theorem thD_scaled {a c q : ℝ} (ha : 0 < a) (hc : 0 < c) (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hmeas : AEStronglyMeasurable u volume)
    (hpos : ∀ x, 0 < u x)
    (hint : ∀ x, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume)
    (heq : ∀ x, u x = c * ∫ y, coulombKernel a (x - y) * (u y) ^ q)
    (hu_mem : MemLp u (ENNReal.ofReal (3 * (q - 1) / 2)) volume) :
    ∃ U : SpaceD, U.contFun = u ∧
      ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ),
        (-∫ x, U.contFun x * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) +
          a ^ 2 * ∫ x, U.contFun x * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) x =
            (4 * Real.pi * c) *
              ∫ x, (U.contFun x) ^ q * (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
  have hsol_ae : IsScaledIntegralSolAE a c q u :=
    IsScaledIntegralSolAE.mk' hmeas (ae_of_all _ hpos) (ae_of_all _ hint) (ae_of_all _ heq)
  have hq3 : 3 < q := by
    by_contra hle
    exact tha1_scaled_ae ha hc hq (not_lt.mp hle) hsol_ae.toSuperSolAE
  have hq1 : 1 < q := by linarith
  -- Continuity of `u` via rescaling to an unscaled integral solution
  have hu_cont : Continuous u := by
    let k : ℝ := c ^ (1 / (q - 1))
    have hk_pos : 0 < k := Real.rpow_pos_of_pos hc _
    have hsol_v : IsIntegralSol a q (k • u) :=
      isIntegralSol_rescaled hc hq1 hmeas hpos hint heq
    have hv_cont : Continuous (k • u) :=
      continuous_of_isIntegralSol ha hq hsol_v (hu_mem.const_smul k)
    have hu_eq : u = k⁻¹ • (k • u) := by
      ext x; simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hk_pos.ne']
    rw [hu_eq]
    exact hv_cont.const_smul k⁻¹
  -- Integrability of `u ∈ L^6` and `f := u^q ∈ L^1`
  have hu6 : MemLp u 6 volume := by
    simpa [show ENNReal.ofReal 6 = (6 : ℝ≥0∞) by norm_num] using
      memLp_of_isScaledIntegralSolAE ha hc hq hsol_ae hu_mem (by norm_num : (3 : ℝ) < 6)
  set f : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (u y) ^ q
  have hf_meas : Measurable f :=
    (hu_cont.measurable.pow_const q)
  have hf_int : Integrable f volume :=
    integrable_rpow_of_isScaledIntegralSolAE ha hc hq hsol_ae hu_mem
  -- Weak gradient `g ∈ L^2` and `d12 : D^{1,2}_0(ℝ³)`
  set g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ c • ∫ y, f y • coulombGrad a (x - y)
  have hg2 : MemLp g 2 volume :=
    (memLp_two_conv_smul (measurable_coulombGrad a) (memLp_coulombGrad ha) hf_meas
      hf_int).const_smul c
  have hweak_g : HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) u
      (fun x ↦ innerSL ℝ (g x)) :=
    hasWeakFDerivOn_of_scaled_conv ha hu6 hf_meas hf_int heq
  obtain ⟨d, hd_u, _⟩ := exists_d1p0_of_memLp_six_weak_grad hu6 hg2 hweak_g
  -- Weak Laplacian `w ∈ L^2`
  set w : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ c * ∫ y, coulombLaplacian a (x - y) * f y
  have hw2 : MemLp w 2 volume := by
    have h1 := (memLp_two_conv_smul (measurable_coulombLaplacian a)
      (memLp_coulombLaplacian ha) hf_meas hf_int).const_smul c
    refine h1.ae_eq (ae_of_all _ fun x ↦ ?_)
    dsimp only [w, Pi.smul_apply, smul_eq_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [mul_comm])
  -- Construct `U : SpaceD`
  let U : SpaceD :=
    { d12 := d
      laplacian := hw2.toLp w
      weak_laplacian := fun φ ↦ by
        calc ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * (sobolev6L d : _ → ℝ) x
            = ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * u x :=
              integral_congr_ae (hd_u.mono fun x hx ↦ by dsimp only; rw [hx])
          _ = ∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * w x :=
              weak_laplacian_of_scaled_conv ha hf_meas hf_int heq φ
          _ = ∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x * (hw2.toLp w) x :=
              integral_congr_ae ((hw2.coeFn_toLp).symm.mono fun x hx ↦ by dsimp only; rw [hx]) }
  have hU_cont : U.contFun = u := by
    have hae : u =ᵐ[volume] U.sobolevFun := by
      rw [SpaceD.sobolevFun_def]
      exact hd_u.symm
    exact (SpaceD.contFun_eq_of_continuous_ae hu_cont hae).symm
  refine ⟨U, hU_cont, fun φ ↦ ?_⟩
  rw [hU_cont]
  exact dist_pde_of_scaled_conv ha hu_cont hf_meas hf_int heq φ

/-- Repaired Theorem `\ref{thD}` (`20236.tex:1821-1824`) for the exact scaled integral equation
`u = (4π)⁻¹ K_a * u^q`: `u` belongs to `SpaceD` and solves `\eqref{A2}` in distribution sense. -/
theorem thD_sharp {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hmeas : AEStronglyMeasurable u volume)
    (hpos : ∀ x, 0 < u x)
    (hint : ∀ x, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume)
    (heq : ∀ x, u x = (4 * Real.pi)⁻¹ * ∫ y, coulombKernel a (x - y) * (u y) ^ q)
    (hu_mem : MemLp u (ENNReal.ofReal (3 * (q - 1) / 2)) volume) :
    ∃ U : SpaceD, U.contFun = u ∧ IsDistSol a q U := by
  have hc : 0 < (4 * Real.pi)⁻¹ := by positivity
  obtain ⟨U, hU_cont, hdist⟩ := thD_scaled ha hc hq hmeas hpos hint heq hu_mem
  refine ⟨U, hU_cont, (isDistSol_iff a q U).mpr fun φ ↦ ?_⟩
  have h1 := hdist φ
  have h4pi : 4 * Real.pi * (4 * Real.pi)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  rw [h4pi, one_mul] at h1
  exact h1

/-- Repaired Theorem `\ref{thD}` for unscaled `IsIntegralSol a q u`: `u` belongs to `SpaceD`,
satisfies `(-Δ + a² Δ²) U = 4π u^q`, and its rescaling `(4π)^((q-1)⁻¹) • U` solves
`IsDistSol a q`. -/
theorem thD_unscaled {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsIntegralSol a q u)
    (hu_mem : MemLp u (ENNReal.ofReal (3 * (q - 1) / 2)) volume) :
    ∃ U : SpaceD, U.contFun = u ∧
      (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ),
        (-∫ x, U.contFun x * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) +
          a ^ 2 * ∫ x, U.contFun x * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) x =
            (4 * Real.pi) *
              ∫ x, (U.contFun x) ^ q * (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) ∧
      IsDistSol a q ((4 * Real.pi) ^ ((q - 1)⁻¹) • U) := by
  have heq1 : ∀ x, u x = 1 * ∫ y, coulombKernel a (x - y) * (u y) ^ q := fun x ↦ by
    rw [one_mul]; exact hsol.eq x
  obtain ⟨U, hU_cont, hdist⟩ := thD_scaled ha one_pos hq hsol.aestronglyMeasurable
    hsol.pos hsol.integrable heq1 hu_mem
  have hdist1 : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ),
      (-∫ x, U.contFun x * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) +
        a ^ 2 * ∫ x, U.contFun x * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) x =
          (4 * Real.pi) *
            ∫ x, (U.contFun x) ^ q * (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x := fun φ ↦ by
    simpa [mul_one] using hdist φ
  have hq3 : 3 < q := by
    by_contra hle
    exact tha1_scaled_ae ha one_pos hq (not_lt.mp hle) hsol.toScaledAE.toSuperSolAE
  have hq1 : 0 < q - 1 := by linarith
  set k : ℝ := (4 * Real.pi) ^ ((q - 1)⁻¹)
  have hk_pos : 0 < k := Real.rpow_pos_of_pos (by positivity) _
  have hk_pow : k ^ q = k * (4 * Real.pi) := by
    dsimp only [k]
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4 * Real.pi),
      ← Real.rpow_add_one (by positivity : (4 * Real.pi : ℝ) ≠ 0)]
    congr 1; field_simp [hq1.ne']; ring
  refine ⟨U, hU_cont, hdist1, (isDistSol_iff a q (k • U)).mpr fun φ ↦ ?_⟩
  have hsmul : ∀ x, (k • U).contFun x = k * U.contFun x := SpaceD.contFun_smul k U
  have h1 : (∫ x, (k • U).contFun x * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) =
      k * ∫ x, U.contFun x * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hsmul]; ring)
  have h2 : (∫ x, (k • U).contFun x * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) x) =
      k * ∫ x, U.contFun x * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hsmul]; ring)
  have h3 : (∫ x, ((k • U).contFun x) ^ q * (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) =
      k ^ q * ∫ x, (U.contFun x) ^ q * (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hnn : 0 ≤ U.contFun x := by rw [hU_cont]; exact (hsol.pos x).le
    rw [hsmul, Real.mul_rpow hk_pos.le hnn]; ring
  rw [h1, h2, h3, hk_pow]
  have hd := hdist1 φ
  calc -(k * ∫ x, U.contFun x * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) +
        a ^ 2 * (k * ∫ x, U.contFun x * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) x)
      = k * ((-∫ x, U.contFun x * Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) +
          a ^ 2 * ∫ x, U.contFun x * Δ (Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) x) := by ring
    _ = k * ((4 * Real.pi) *
          ∫ x, (U.contFun x) ^ q * (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) := by rw [hd]
    _ = k * (4 * Real.pi) *
          ∫ x, (U.contFun x) ^ q * (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x := by ring

end Papers.arxiv_2607_05919

end
