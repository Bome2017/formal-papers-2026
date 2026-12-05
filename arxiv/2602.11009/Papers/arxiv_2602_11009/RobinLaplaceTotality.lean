module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Nafia, Aziz El Ghazouani, M'hamed
   El Omari, "Relative Chaos for $C_0$-Semigroups Beyond Topological Notions", arXiv:2602.11009,
   https://arxiv.org/abs/2602.11009v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11009.RobinComplexModes

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Weak Holomorphicity and Laplace--Liouville--Weierstrass Totality of Robin Eigenmodes

This module proves weak holomorphicity (`differentiableOn_dual_robinEigenMode`) and totality
(`dense_span_robinEigenMode`) of the complexified $(1, 6, 8, 0)$ Robin eigenfunction family
`robinEigenMode` on $B(4\sqrt{3}\,i, 1/2)$ via Riesz representation, holomorphic Laplace transforms,
analytic continuation across the strip $0 < \mathrm{Re}(s) < 6$, Liouville's theorem, and
polynomial-exponential density on $L^2(\mathbb{R}_+)$.

## Main declarations

- `Papers.arxiv_2602_11009.differentiableOn_dual_robinEigenMode`: weak holomorphicity of
  $z \mapsto \ell(\mathrm{robinEigenMode}(z))$ on $B(4\sqrt{3}\,i, 1/2)$ for every continuous
  complex-linear functional $\ell$.
- `Papers.arxiv_2602_11009.dense_span_robinEigenMode`: density of the complex linear span of
  `robinEigenMode '' robinSpectralBall` in `TauCeti.Complexification L2PosHalfLine`.

## Source correspondence

- `Chaos_relative_Beyond_topolo.tex` (`arXiv:2602.11009v1`),
  Section 8.2 (`ABDPDES`, lines 1365--1401): weak holomorphicity and dual-separating totality
  of the Robin eigenfunction family for the Desch--Schappacher--Webb criterion.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2602_11009

open TauCeti TauCeti.Semigroups

/-! ### Laplace transform representation, weak holomorphicity, and totality -/

private lemma memLp_exp_neg (a : ℝ) (ha : 0 < a) :
    MemLp (fun x : ℝ ↦ Real.exp (-a * x)) 2 (volume.restrict (posHalfLine : Set ℝ)) := by
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-a * x)) := by fun_prop
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-(2 * a) * x))
      (volume.restrict (posHalfLine : Set ℝ)) := by
    have h0 := exp_neg_integrableOn_Ioi 0 (by positivity : 0 < 2 * a)
    rw [← coe_posHalfLine] at h0
    exact h0
  refine hint.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← Real.exp_nat_mul]
  congr 1; ring

private lemma integrable_complex_l2_cexp (g₁ g₂ : L2PosHalfLine) {c : ℂ} (hc : 0 < c.re) :
    Integrable (fun x : ℝ ↦ ((g₁ x : ℂ) + Complex.I * (g₂ x : ℂ)) * Complex.exp (-c * (x : ℂ)))
      (volume.restrict (posHalfLine : Set ℝ)) := by
  have hm1 : AEStronglyMeasurable (fun x : ℝ ↦ (g₁ x : ℂ))
      (volume.restrict (posHalfLine : Set ℝ)) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g₁)
  have hm2 : AEStronglyMeasurable (fun x : ℝ ↦ Complex.I * (g₂ x : ℂ))
      (volume.restrict (posHalfLine : Set ℝ)) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g₂)).const_mul _
  have hm_exp : AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp (-c * (x : ℂ)))
      (volume.restrict (posHalfLine : Set ℝ)) :=
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-c * (x : ℂ))).aestronglyMeasurable
  have hint_dom : Integrable (fun x : ℝ ↦ (|g₁ x| + |g₂ x|) * Real.exp (-c.re * x))
      (volume.restrict (posHalfLine : Set ℝ)) := by
    have hsum : MemLp (fun x : ℝ ↦ |g₁ x| + |g₂ x|) 2 (volume.restrict (posHalfLine : Set ℝ)) :=
      (Lp.memLp g₁).norm.add (Lp.memLp g₂).norm
    exact hsum.integrable_mul (memLp_exp_neg c.re hc)
  refine hint_dom.mono' ((hm1.add hm2).mul hm_exp) ?_
  filter_upwards with x
  rw [norm_mul, Complex.norm_exp]
  have hexp_re : (-c * (x : ℂ)).re = -c.re * x := by simp
  rw [hexp_re]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc ‖(g₁ x : ℂ) + Complex.I * (g₂ x : ℂ)‖
      ≤ ‖(g₁ x : ℂ)‖ + ‖Complex.I * (g₂ x : ℂ)‖ := norm_add_le _ _
    _ = |g₁ x| + |g₂ x| := by simp [Complex.norm_real]

private def laplaceTransformL2 (g₁ g₂ : L2PosHalfLine) (c : ℂ) : ℂ :=
  ∫ x in (posHalfLine : Set ℝ),
    ((g₁ x : ℂ) + Complex.I * (g₂ x : ℂ)) * Complex.exp (-c * (x : ℂ))

private lemma dual_complexification_riesz
    (ℓ : StrongDual ℂ (TauCeti.Complexification L2PosHalfLine)) :
    ∃ g₁ g₂ : L2PosHalfLine,
      (∀ z : TauCeti.Complexification L2PosHalfLine,
        ℓ z = ⟨(⟪g₁, z.re⟫_ℝ - ⟪g₂, z.im⟫_ℝ), (⟪g₂, z.re⟫_ℝ + ⟪g₁, z.im⟫_ℝ)⟩) ∧
      (∀ (c : ℂ) (hc : 0 < c.re), ℓ (cExpMode c hc) = laplaceTransformL2 g₁ g₂ c) := by
  let ℓ_re : StrongDual ℝ L2PosHalfLine :=
    Complex.reCLM.comp ((ℓ.restrictScalars ℝ).comp
      (TauCeti.Complexification.ofRealLI L2PosHalfLine).toContinuousLinearMap)
  let ℓ_im : StrongDual ℝ L2PosHalfLine :=
    Complex.imCLM.comp ((ℓ.restrictScalars ℝ).comp
      (TauCeti.Complexification.ofRealLI L2PosHalfLine).toContinuousLinearMap)
  let g₁ : L2PosHalfLine := (InnerProductSpace.toDual ℝ L2PosHalfLine).symm ℓ_re
  let g₂ : L2PosHalfLine := (InnerProductSpace.toDual ℝ L2PosHalfLine).symm ℓ_im
  have hg₁ : ∀ h : L2PosHalfLine, (ℓ (TauCeti.Complexification.ofReal h)).re = ⟪g₁, h⟫_ℝ :=
    fun h ↦ by simp [g₁, ℓ_re]
  have hg₂ : ∀ h : L2PosHalfLine, (ℓ (TauCeti.Complexification.ofReal h)).im = ⟪g₂, h⟫_ℝ :=
    fun h ↦ by simp [g₂, ℓ_im]
  have hℓ_ofReal : ∀ h : L2PosHalfLine,
      ℓ (TauCeti.Complexification.ofReal h) = ⟨⟪g₁, h⟫_ℝ, ⟪g₂, h⟫_ℝ⟩ := fun h ↦
    Complex.ext (hg₁ h) (hg₂ h)
  have hℓ_z : ∀ z : TauCeti.Complexification L2PosHalfLine,
      ℓ z = ⟨(⟪g₁, z.re⟫_ℝ - ⟪g₂, z.im⟫_ℝ), (⟪g₂, z.re⟫_ℝ + ⟪g₁, z.im⟫_ℝ)⟩ := fun z ↦ by
    have hdecomp := TauCeti.Complexification.re_add_I_smul_im z
    conv_lhs => rw [← hdecomp]
    rw [map_add, map_smul, hℓ_ofReal z.re, hℓ_ofReal z.im]
    apply Complex.ext
    · simp [sub_eq_add_neg]
    · simp
  refine ⟨g₁, g₂, hℓ_z, fun c hc ↦ ?_⟩
  rw [hℓ_z (cExpMode c hc), cExpMode_re, cExpMode_im, value_reExpH2, value_reExpH2]
  have hint := integrable_complex_l2_cexp g₁ g₂ hc
  have hre_int := Complex.reCLM.integral_comp_comm hint
  have him_int := Complex.imCLM.integral_comp_comm hint
  have hinner_d : ∀ (g : L2PosHalfLine) (d : ℂ),
      ⟪g, (memLp_reExpFun d c hc).toLp _⟫_ℝ =
        ∫ x in (posHalfLine : Set ℝ), g x * (d * Complex.exp (-c * (x : ℂ))).re := by
    intro g d
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_reExpFun d c hc).coeFn_toLp] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, reExpFun_apply, mul_comm]
  have hint_d : ∀ (g : L2PosHalfLine) (d : ℂ),
      Integrable (fun x : ℝ ↦ g x * (d * Complex.exp (-c * (x : ℂ))).re)
        (volume.restrict (posHalfLine : Set ℝ)) := fun g d ↦ by
    have hmul := (Lp.memLp g).integrable_mul (memLp_reExpFun d c hc)
    exact hmul.congr (Filter.Eventually.of_forall fun x ↦ by simp [reExpFun_apply])
  apply Complex.ext
  · change ⟪g₁, _⟫_ℝ - ⟪g₂, _⟫_ℝ = (Complex.reCLM (∫ x in _, _))
    rw [← hre_int, hinner_d g₁ 1, hinner_d g₂ (-Complex.I),
      ← integral_sub (hint_d g₁ 1) (hint_d g₂ (-Complex.I))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Complex.mul_re]
  · change ⟪g₂, _⟫_ℝ + ⟪g₁, _⟫_ℝ = (Complex.imCLM (∫ x in _, _))
    rw [← him_int, hinner_d g₂ 1, hinner_d g₁ (-Complex.I),
      ← integral_add (hint_d g₂ 1) (hint_d g₁ (-Complex.I))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Complex.mul_re, Complex.mul_im]; ring

private lemma differentiableOn_laplaceTransformL2 (g₁ g₂ : L2PosHalfLine) :
    DifferentiableOn ℂ (laplaceTransformL2 g₁ g₂) {c : ℂ | 0 < c.re} := by
  intro c₀ hc₀
  let μ := volume.restrict (posHalfLine : Set ℝ)
  let g : ℝ → ℂ := fun x ↦ (g₁ x : ℂ) + Complex.I * (g₂ x : ℂ)
  let F : ℂ → ℝ → ℂ := fun c x ↦ g x * Complex.exp (-c * (x : ℂ))
  let F' : ℂ → ℝ → ℂ := fun c x ↦ g x * (-(x : ℂ) * Complex.exp (-c * (x : ℂ)))
  let δ : ℝ := c₀.re / 2
  have hδ : 0 < δ := half_pos hc₀
  let s : Set ℂ := Metric.ball c₀ δ
  have hs : s ∈ 𝓝 c₀ := Metric.ball_mem_nhds c₀ hδ
  have hm_g : AEStronglyMeasurable g μ :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g₁)).add
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable g₂)).const_mul _)
  have hF_meas : ∀ᶠ c in 𝓝 c₀, AEStronglyMeasurable (F c) μ :=
    Filter.Eventually.of_forall fun c ↦
      hm_g.mul
        (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-c * (x : ℂ))).aestronglyMeasurable
  have hF_int : Integrable (F c₀) μ := integrable_complex_l2_cexp g₁ g₂ hc₀
  have hF'_meas : AEStronglyMeasurable (F' c₀) μ :=
    hm_g.mul
      (by fun_prop : Continuous fun x : ℝ ↦
        -(x : ℂ) * Complex.exp (-c₀ * (x : ℂ))).aestronglyMeasurable
  let bound : ℝ → ℝ := fun x ↦ (2 / δ) * ((|g₁ x| + |g₂ x|) * Real.exp (-(δ / 2) * x))
  have bound_integrable : Integrable bound μ :=
    (((Lp.memLp g₁).norm.add (Lp.memLp g₂).norm).integrable_mul
      (memLp_exp_neg (δ / 2) (half_pos hδ))).const_mul (2 / δ)
  have h_bound : ∀ᵐ x ∂μ, ∀ c ∈ s, ‖F' c x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem posHalfLine.isOpen.measurableSet] with x hx c hc
    have hx_pos : (0 : ℝ) < x := by rw [posHalfLine_def] at hx; exact hx
    have hc_dist : ‖c₀ - c‖ < δ := by
      simpa [s, Metric.mem_ball, dist_comm, dist_eq_norm] using hc
    have hre_diff : c₀.re - c.re < δ :=
      (le_abs_self _).trans_lt ((Complex.abs_re_le_norm (c₀ - c)).trans_lt hc_dist)
    have hc_re : δ < c.re := by dsimp [δ] at hre_diff ⊢; linarith
    have hexp_le : Real.exp (-c.re * x) ≤ Real.exp (-δ * x) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hx_le : x ≤ (2 / δ) * Real.exp ((δ / 2) * x) := by
      have hexp := Real.add_one_le_exp ((δ / 2) * x)
      have h1 : (δ / 2) * x ≤ Real.exp ((δ / 2) * x) := by linarith
      calc x = (2 / δ) * ((δ / 2) * x) := by field_simp [hδ.ne']
        _ ≤ (2 / δ) * Real.exp ((δ / 2) * x) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hg_norm : ‖g x‖ ≤ |g₁ x| + |g₂ x| := by
      calc ‖(g₁ x : ℂ) + Complex.I * (g₂ x : ℂ)‖
          ≤ ‖(g₁ x : ℂ)‖ + ‖Complex.I * (g₂ x : ℂ)‖ := norm_add_le _ _
        _ = |g₁ x| + |g₂ x| := by simp [Complex.norm_real]
    have hnormF' : ‖F' c x‖ = ‖g x‖ * (x * Real.exp (-c.re * x)) := by
      dsimp [F']
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx_pos.le,
        Complex.norm_exp]
      simp
    rw [hnormF']
    calc ‖g x‖ * (x * Real.exp (-c.re * x))
        ≤ (|g₁ x| + |g₂ x|) * (((2 / δ) * Real.exp ((δ / 2) * x)) * Real.exp (-δ * x)) := by
          refine mul_le_mul hg_norm ?_ (by positivity) (by positivity)
          exact mul_le_mul hx_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = (2 / δ) * ((|g₁ x| + |g₂ x|) * Real.exp (-(δ / 2) * x)) := by
          rw [mul_assoc, ← Real.exp_add]
          have : (δ / 2) * x + -δ * x = -(δ / 2) * x := by ring
          rw [this]; ring
  have h_diff : ∀ᵐ x ∂μ, ∀ c ∈ s, HasDerivAt (F · x) (F' c x) c := by
    refine Filter.Eventually.of_forall fun x c _ ↦ ?_
    have h1 : HasDerivAt (fun z : ℂ ↦ -z * (x : ℂ)) (-(x : ℂ)) c := by
      simpa using ((hasDerivAt_id c).neg.mul_const (x : ℂ))
    have h2 : HasDerivAt (fun z : ℂ ↦ Complex.exp (-z * (x : ℂ)))
        (Complex.exp (-c * (x : ℂ)) * (-(x : ℂ))) c := h1.cexp
    simpa [F, F', mul_comm, mul_left_comm, mul_assoc] using h2.const_mul (g x)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound bound_integrable h_diff).2.differentiableAt.differentiableWithinAt

private lemma differentiableOn_robinDispersionRoot :
    DifferentiableOn ℂ robinDispersionRoot robinSpectralBall := by
  intro z hz
  have h1 : DifferentiableAt ℂ (fun ζ : ℂ ↦ ζ + 1) z :=
    (differentiableAt_id).add (differentiableAt_const 1)
  have h2 : DifferentiableAt ℂ Complex.log (z + 1) :=
    Complex.differentiableAt_log (add_one_mem_slitPlane_of_mem_ball hz)
  have h3 : DifferentiableAt ℂ (fun ζ : ℂ ↦ (1 / 2 : ℂ) * Complex.log (ζ + 1)) z :=
    (h2.comp z h1).const_mul (1 / 2 : ℂ)
  have heq : robinDispersionRoot =
      fun ζ : ℂ ↦ Complex.exp ((1 / 2 : ℂ) * Complex.log (ζ + 1)) :=
    funext robinDispersionRoot_def
  rw [heq]
  exact h3.cexp.differentiableWithinAt

/-- Weak holomorphicity of `robinEigenMode` on `robinSpectralBall`. -/
theorem differentiableOn_dual_robinEigenMode
    (ℓ : StrongDual ℂ (TauCeti.Complexification L2PosHalfLine)) :
    DifferentiableOn ℂ (fun z ↦ ℓ (robinEigenMode z)) robinSpectralBall := by
  obtain ⟨g₁, g₂, _, hℓ_exp⟩ := dual_complexification_riesz ℓ
  let G := laplaceTransformL2 g₁ g₂
  have hG : DifferentiableOn ℂ G {c : ℂ | 0 < c.re} := differentiableOn_laplaceTransformL2 g₁ g₂
  have hw : DifferentiableOn ℂ robinDispersionRoot robinSpectralBall :=
    differentiableOn_robinDispersionRoot
  have h3_add : DifferentiableOn ℂ (fun z ↦ 3 + robinDispersionRoot z) robinSpectralBall :=
    (differentiableOn_const 3).add hw
  have h3_sub : DifferentiableOn ℂ (fun z ↦ 3 - robinDispersionRoot z) robinSpectralBall :=
    (differentiableOn_const 3).sub hw
  have hG1 : DifferentiableOn ℂ (fun z ↦ G (3 + robinDispersionRoot z)) robinSpectralBall :=
    hG.comp h3_add fun z hz ↦ (three_add_sub_re_pos_of_mem_ball hz).1
  have hG2 : DifferentiableOn ℂ (fun z ↦ G (3 - robinDispersionRoot z)) robinSpectralBall :=
    hG.comp h3_sub fun z hz ↦ (three_add_sub_re_pos_of_mem_ball hz).2
  have hcomb : DifferentiableOn ℂ
      (fun z ↦ (3 - robinDispersionRoot z) * G (3 + robinDispersionRoot z) -
        (3 + robinDispersionRoot z) * G (3 - robinDispersionRoot z)) robinSpectralBall :=
    (h3_sub.mul hG1).sub (h3_add.mul hG2)
  refine hcomb.congr fun z hz ↦ ?_
  have h := three_add_sub_re_pos_of_mem_ball hz
  rw [robinEigenMode_eq_of_mem_ball hz, map_sub, map_smul, map_smul,
    hℓ_exp (3 + robinDispersionRoot z) h.1, hℓ_exp (3 - robinDispersionRoot z) h.2]
  rfl

private lemma functional_eq_on_strip {g₁ g₂ : L2PosHalfLine}
    (hvanish : ∀ z ∈ robinSpectralBall,
      (3 - robinDispersionRoot z) * laplaceTransformL2 g₁ g₂ (3 + robinDispersionRoot z) -
        (3 + robinDispersionRoot z) * laplaceTransformL2 g₁ g₂ (3 - robinDispersionRoot z) = 0) :
    ∀ s : ℂ, 0 < s.re → s.re < 6 →
      (6 - s) * laplaceTransformL2 g₁ g₂ s - s * laplaceTransformL2 g₁ g₂ (6 - s) = 0 := by
  let G := laplaceTransformL2 g₁ g₂
  let S_strip : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 6}
  let ψ : ℂ → ℂ := fun s ↦ (6 - s) * G s - s * G (6 - s)
  have hS_open : IsOpen S_strip :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hS_conv : Convex ℝ S_strip := by
    intro x hx y hy a b ha hb hab
    simp only [S_strip, Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    constructor
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; simpa using hy.1
      · have h1 : 0 < a * x.re := mul_pos ha_pos hx.1
        have h2 : 0 ≤ b * y.re := mul_nonneg hb hy.1.le
        linarith
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; simpa using hy.2
      · have h1 : a * x.re < a * 6 := mul_lt_mul_of_pos_left hx.2 ha_pos
        have h2 : b * y.re ≤ b * 6 := mul_le_mul_of_nonneg_left hy.2.le hb
        linarith
  have hG : DifferentiableOn ℂ G {c : ℂ | 0 < c.re} := differentiableOn_laplaceTransformL2 g₁ g₂
  have hψ_diff : DifferentiableOn ℂ ψ S_strip := by
    have h6_sub : DifferentiableOn ℂ (fun s : ℂ ↦ 6 - s) S_strip :=
      (differentiableOn_const 6).sub differentiableOn_id
    have hG_s : DifferentiableOn ℂ G S_strip := hG.mono fun s hs ↦ hs.1
    have hG_6s : DifferentiableOn ℂ (fun s : ℂ ↦ G (6 - s)) S_strip :=
      hG.comp h6_sub fun s hs ↦ by simp [sub_eq_add_neg]; linarith [hs.2]
    exact (h6_sub.mul hG_s).sub (differentiableOn_id.mul hG_6s)
  have hψ_ana : AnalyticOnNhd ℂ ψ S_strip := hψ_diff.analyticOnNhd hS_open
  let s₀ : ℂ := ⟨5, Real.sqrt 3⟩
  let Φ : ℂ → ℂ := fun s ↦ (s - 3) ^ 2 - 1
  have hΦ_cont : Continuous Φ := by fun_prop
  have hΦ_s₀ : Φ s₀ = robinSpectralCenter := by
    rw [robinSpectralCenter_def]
    apply Complex.ext
    · simp only [Φ, s₀, sq, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
        Complex.sub_im, Complex.im_ofNat, Complex.one_re]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · simp only [Φ, s₀, sq, Complex.sub_im, Complex.mul_im, Complex.re_ofNat,
        Complex.sub_re, Complex.im_ofNat, Complex.one_im]
      ring
  let W : Set ℂ := (Φ ⁻¹' robinSpectralBall) ∩ Metric.ball s₀ 1 ∩ S_strip
  have hW_open : IsOpen W := by
    dsimp only [W]
    rw [robinSpectralBall_def]
    exact ((Metric.isOpen_ball.preimage hΦ_cont).inter Metric.isOpen_ball).inter hS_open
  have hs₀_W : s₀ ∈ W := by
    refine ⟨⟨?_, Metric.mem_ball_self zero_lt_one⟩, ?_⟩
    · change Φ s₀ ∈ robinSpectralBall
      rw [hΦ_s₀, robinSpectralBall_def]
      exact Metric.mem_ball_self (by norm_num)
    · simp only [S_strip, Set.mem_ofPred_eq, s₀]
      norm_num
  have hψ_W : ∀ s ∈ W, ψ s = 0 := by
    rintro s ⟨⟨hs_ball, hs_s₀⟩, _⟩
    change Φ s ∈ robinSpectralBall at hs_ball
    have hw_sq : robinDispersionRoot (Φ s) ^ 2 = (s - 3) ^ 2 := by
      rw [robinDispersionRoot_sq (add_one_ne_zero_of_mem_ball hs_ball)]
      dsimp [Φ]; ring
    have hmul : (robinDispersionRoot (Φ s) - (s - 3)) *
        (robinDispersionRoot (Φ s) + (s - 3)) = 0 := by
      linear_combination hw_sq
    have hw_eq : robinDispersionRoot (Φ s) = s - 3 := by
      rcases mul_eq_zero.mp hmul with heq | hneg
      · exact sub_eq_zero.mp heq
      · exfalso
        have hw_pos : 0 < (robinDispersionRoot (Φ s)).re := by
          rw [robinDispersionRoot_def]
          exact robinDispersionRoot_re_pos_of_slitPlane (add_one_mem_slitPlane_of_mem_ball hs_ball)
        have hs_dist : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs_s₀
        have hs_re : 1 < (s - 3).re := by
          have hre_diff : |(s - s₀).re| ≤ ‖s - s₀‖ := Complex.abs_re_le_norm _
          have hsub : (s - 3).re = 2 + (s - s₀).re := by simp [s₀]; ring
          have h1 := (abs_lt.mp (hre_diff.trans_lt hs_dist)).1
          linarith [hsub]
        have hneg_eq : robinDispersionRoot (Φ s) = -(s - 3) := eq_neg_of_add_eq_zero_left hneg
        rw [hneg_eq] at hw_pos
        simp only [Complex.neg_re] at hw_pos
        linarith
    have hv := hvanish (Φ s) hs_ball
    have h3m : 3 - robinDispersionRoot (Φ s) = 6 - s := by rw [hw_eq]; ring
    have h3p : 3 + robinDispersionRoot (Φ s) = s := by rw [hw_eq]; ring
    dsimp [ψ, G]
    rwa [h3m, h3p] at hv
  have hfreq : ∃ᶠ s in nhdsWithin s₀ {s₀}ᶜ, ψ s = 0 := by
    have hnhds : W ∈ nhdsWithin s₀ {s₀}ᶜ :=
      nhdsWithin_le_nhds (hW_open.mem_nhds hs₀_W)
    exact Filter.Eventually.frequently (Filter.eventually_of_mem hnhds hψ_W)
  have heq0 := hψ_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero
    hS_conv.isPreconnected hs₀_W.2 hfreq
  exact fun s hs1 hs2 ↦ heq0 ⟨hs1, hs2⟩

private lemma laplaceTransformL2_eq_zero_of_functional_eq {g₁ g₂ : L2PosHalfLine}
    (hfeq : ∀ s : ℂ, 0 < s.re → s.re < 6 →
      (6 - s) * laplaceTransformL2 g₁ g₂ s - s * laplaceTransformL2 g₁ g₂ (6 - s) = 0) :
    ∀ s : ℂ, 0 < s.re → laplaceTransformL2 g₁ g₂ s = 0 := by
  let G := laplaceTransformL2 g₁ g₂
  let H : ℂ → ℂ := fun s ↦ if 0 < s.re then G s else (s / (6 - s)) * G (6 - s)
  have hG : DifferentiableOn ℂ G {c : ℂ | 0 < c.re} := differentiableOn_laplaceTransformL2 g₁ g₂
  have hH_pos : Set.EqOn H G {s : ℂ | 0 < s.re} :=
    fun s hs ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd hs hnot
  have hH_lt6 : Set.EqOn H (fun s : ℂ ↦ (s / (6 - s)) * G (6 - s)) {s : ℂ | s.re < 6} := by
    intro s hs
    have hs_lt : s.re < 6 := hs
    dsimp only [H]
    by_cases hs0 : 0 < s.re
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hs0 hnot]
      have hrel := hfeq s hs0 hs_lt
      have h6s_ne : (6 - s) ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp at this
        linarith
      have heq : (6 - s) * G s = s * G (6 - s) := sub_eq_zero.mp hrel
      calc G s = ((6 - s) * G s) / (6 - s) := (mul_div_cancel_left₀ _ h6s_ne).symm
        _ = (s * G (6 - s)) / (6 - s) := by rw [heq]
        _ = (s / (6 - s)) * G (6 - s) := by ring
    · exact ite_eq_right_iff.mpr fun hpos ↦ absurd hpos hs0
  have hH_diff : Differentiable ℂ H := by
    intro s
    rcases lt_or_ge 0 s.re with hs0 | hs0
    · have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      exact (hG.differentiableAt (hopen.mem_nhds hs0)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hs0) hH_pos)
    · have hlt6 : s.re < 6 := by linarith
      have hopen : IsOpen {z : ℂ | z.re < 6} := isOpen_lt Complex.continuous_re continuous_const
      have h6_sub : DifferentiableOn ℂ (fun z : ℂ ↦ 6 - z) {z : ℂ | z.re < 6} :=
        (differentiableOn_const 6).sub differentiableOn_id
      have h6_ne : ∀ z ∈ {z : ℂ | z.re < 6}, 6 - z ≠ 0 := fun z hz h0 ↦ by
        have := congrArg Complex.re h0
        simp at this
        linarith [show z.re < 6 from hz]
      have hG_6z : DifferentiableOn ℂ (fun z : ℂ ↦ G (6 - z)) {z : ℂ | z.re < 6} :=
        hG.comp h6_sub fun z hz ↦ by simp [sub_eq_add_neg]; linarith [show z.re < 6 from hz]
      have hquot : DifferentiableOn ℂ (fun z : ℂ ↦ (z / (6 - z)) * G (6 - z)) {z : ℂ | z.re < 6} :=
        (differentiableOn_id.div h6_sub h6_ne).mul hG_6z
      exact (hquot.differentiableAt (hopen.mem_nhds hlt6)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hlt6) hH_lt6)
  let C₀ : ℝ := ∫ x in (posHalfLine : Set ℝ), (|g₁ x| + |g₂ x|) * Real.exp (-3 * x)
  have hG_bound : ∀ c : ℂ, 3 ≤ c.re → ‖G c‖ ≤ C₀ := fun c hc ↦ by
    have hc_pos : 0 < c.re := by linarith
    have hint_dom : Integrable (fun x : ℝ ↦ (|g₁ x| + |g₂ x|) * Real.exp (-3 * x))
        (volume.restrict (posHalfLine : Set ℝ)) :=
      ((Lp.memLp g₁).norm.add (Lp.memLp g₂).norm).integrable_mul (memLp_exp_neg 3 (by norm_num))
    calc ‖G c‖
        ≤ ∫ x in (posHalfLine : Set ℝ),
            ‖((g₁ x : ℂ) + Complex.I * (g₂ x : ℂ)) * Complex.exp (-c * (x : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ C₀ := by
          refine integral_mono_ae (integrable_complex_l2_cexp g₁ g₂ hc_pos).norm hint_dom ?_
          filter_upwards [ae_restrict_mem posHalfLine.isOpen.measurableSet] with x hx
          have hx_pos : (0 : ℝ) < x := by rw [posHalfLine_def] at hx; exact hx
          rw [norm_mul, Complex.norm_exp]
          have hexp_re : (-c * (x : ℂ)).re = -c.re * x := by simp
          rw [hexp_re]
          refine mul_le_mul ?_ (Real.exp_le_exp.mpr (by nlinarith))
            (Real.exp_pos _).le (by positivity)
          calc ‖(g₁ x : ℂ) + Complex.I * (g₂ x : ℂ)‖
              ≤ ‖(g₁ x : ℂ)‖ + ‖Complex.I * (g₂ x : ℂ)‖ := norm_add_le _ _
            _ = |g₁ x| + |g₂ x| := by simp [Complex.norm_real]
  have hH_bound : ∀ s : ℂ, ‖H s‖ ≤ C₀ := fun s ↦ by
    rcases le_or_gt 3 s.re with hs3 | hs3
    · rw [hH_pos (by linarith : 0 < s.re)]
      exact hG_bound s hs3
    · rw [hH_lt6 (by linarith : s.re < 6)]
      have h6s_re : 3 ≤ (6 - s).re := by simp; linarith
      have h6s_ne : 6 - s ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp at this
        linarith
      have hnorm_le : ‖s‖ ≤ ‖6 - s‖ := by
        rw [Complex.norm_def, Complex.norm_def]
        refine Real.sqrt_le_sqrt ?_
        rw [Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.re_ofNat, Complex.sub_im, Complex.im_ofNat, zero_sub]
        nlinarith
      have hdiv_le : ‖s / (6 - s)‖ ≤ 1 := by
        rw [norm_div, div_le_one (norm_pos_iff.mpr h6s_ne)]
        exact hnorm_le
      calc ‖(s / (6 - s)) * G (6 - s)‖
          = ‖s / (6 - s)‖ * ‖G (6 - s)‖ := norm_mul _ _
        _ ≤ 1 * C₀ := mul_le_mul hdiv_le (hG_bound (6 - s) h6s_re) (norm_nonneg _) zero_le_one
        _ = C₀ := one_mul C₀
  have hH0 : H 0 = 0 := by
    dsimp only [H]
    rw [ite_eq_right_iff.mpr fun hpos ↦ by simp at hpos]
    simp
  have hbdd : Bornology.IsBounded (Set.range H) :=
    (isBounded_iff_forall_norm_le (s := Set.range H)).mpr
      ⟨C₀, by rintro _ ⟨s, rfl⟩; exact hH_bound s⟩
  intro s hs
  change G s = 0
  rw [← hH_pos hs, hH_diff.apply_eq_apply_of_bounded hbdd s 0, hH0]

private lemma eq_zero_of_laplaceTransformL2_eq_zero_single {f : L2PosHalfLine}
    (hmom : ∀ n : ℕ, ∫ x in (posHalfLine : Set ℝ), f x * Real.exp (-((n : ℝ) + 1) * x) = 0) :
    f = 0 := by
  let μ := volume.restrict (posHalfLine : Set ℝ)
  have hint_dom : Integrable (fun x : ℝ ↦ |f x| * Real.exp (-x)) μ := by
    have h1 := (Lp.memLp f).norm.integrable_mul (memLp_exp_neg 1 zero_lt_one)
    refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [Real.norm_eq_abs, neg_one_mul]
  have hint_poly_exp : ∀ P : Polynomial ℝ,
      Integrable (fun x : ℝ ↦ f x * Real.exp (-x) * P.eval (Real.exp (-x))) μ := by
    intro P
    obtain ⟨MP, hMP⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).image_of_continuousOn
      P.continuous.continuousOn |>.isBounded.exists_norm_le
    refine (hint_dom.const_mul (max MP 0)).mono'
      (((Lp.aestronglyMeasurable f).mul
        (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x)).aestronglyMeasurable).mul
        (P.continuous.comp
          (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem posHalfLine.isOpen.measurableSet] with x hx
    have hx_pos : (0 : ℝ) < x := by rw [posHalfLine_def] at hx; exact hx
    have hexp_mem : Real.exp (-x) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
    have hP_le : |P.eval (Real.exp (-x))| ≤ max MP 0 :=
      (by simpa [Real.norm_eq_abs] using hMP _ ⟨Real.exp (-x), hexp_mem, rfl⟩ :
        |P.eval (Real.exp (-x))| ≤ MP).trans (le_max_left MP 0)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-x))]
    calc |f x| * Real.exp (-x) * |P.eval (Real.exp (-x))|
        ≤ |f x| * Real.exp (-x) * max MP 0 :=
          mul_le_mul_of_nonneg_left hP_le (by positivity)
      _ = max MP 0 * (|f x| * Real.exp (-x)) := by ring
  have hpoly : ∀ P : Polynomial ℝ,
      ∫ x in (posHalfLine : Set ℝ), f x * Real.exp (-x) * P.eval (Real.exp (-x)) = 0 := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      have hcongr : (fun x : ℝ ↦ f x * Real.exp (-x) * (p + q).eval (Real.exp (-x))) =
          fun x : ℝ ↦ f x * Real.exp (-x) * p.eval (Real.exp (-x)) +
            f x * Real.exp (-x) * q.eval (Real.exp (-x)) := by
        funext x; rw [Polynomial.eval_add]; ring
      rw [hcongr, integral_add (hint_poly_exp p) (hint_poly_exp q), hp, hq, add_zero]
    | monomial n a =>
      have hcongr :
          (fun x : ℝ ↦ f x * Real.exp (-x) * (Polynomial.monomial n a).eval (Real.exp (-x))) =
          fun x : ℝ ↦ a * (f x * Real.exp (-((n : ℝ) + 1) * x)) := by
        funext x
        rw [Polynomial.eval_monomial, ← Real.exp_nat_mul]
        have hexp : Real.exp (-x) * Real.exp ((n : ℝ) * (-x)) = Real.exp (-((n : ℝ) + 1) * x) := by
          rw [← Real.exp_add]; congr 1; ring
        calc f x * Real.exp (-x) * (a * Real.exp ((n : ℝ) * (-x)))
            = a * (f x * (Real.exp (-x) * Real.exp ((n : ℝ) * (-x)))) := by ring
          _ = a * (f x * Real.exp (-((n : ℝ) + 1) * x)) := by rw [hexp]
      rw [hcongr, integral_const_mul, hmom n, mul_zero]
  apply Lp.ext
  have hzero : ∀ᵐ x ∂μ, f x = 0 := by
    rw [ae_restrict_iff' posHalfLine.isOpen.measurableSet]
    refine posHalfLine.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (Lp.locallyIntegrableOn f (by simp)) fun g hg hgc hgs ↦ ?_
    let C : ℝ := ∫ x in (posHalfLine : Set ℝ), |f x| * Real.exp (-x)
    have hC_nonneg : 0 ≤ C := integral_nonneg fun x ↦ by positivity
    obtain ⟨M, hM⟩ := hgc.isCompact.bddAbove
    let b : ℝ := max M 0 + 1
    let h : ℝ → ℝ := fun t ↦ if 0 < t then g (-Real.log t) / t else 0
    have hh_cont : Continuous h := by
      rw [continuous_iff_continuousAt]
      intro t
      by_cases ht : t < Real.exp (-b)
      · have heq : h =ᶠ[𝓝 t] 0 := by
          filter_upwards [Iio_mem_nhds ht] with u hu
          dsimp only [h, Pi.zero_apply]
          by_cases hu0 : 0 < u
          · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hu0 hnot]
            have hlog : Real.log u < -b := by
              rw [← Real.log_exp (-b)]
              exact Real.log_lt_log hu0 hu
            have hnot_supp : -Real.log u ∉ Function.support g := by
              intro hmem
              have hle := hM (subset_tsupport g hmem)
              dsimp [b] at hlog
              linarith [le_max_left M 0]
            rw [Function.notMem_support.mp hnot_supp, zero_div]
          · exact ite_eq_right_iff.mpr fun hpos ↦ absurd hpos hu0
        exact continuousAt_const.congr heq.symm
      · push Not at ht
        have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos (-b)) ht
        have heq : h =ᶠ[𝓝 t] fun u : ℝ ↦ g (-Real.log u) / u := by
          filter_upwards [Ioi_mem_nhds ht_pos] with u hu
          exact ite_eq_left_iff.mpr fun hnot ↦ absurd hu hnot
        have hcont_at : ContinuousAt (fun u : ℝ ↦ g (-Real.log u) / u) t :=
          ContinuousAt.div (hg.continuous.continuousAt.comp (Real.continuousAt_log ht_pos.ne').neg)
            continuousAt_id ht_pos.ne'
        exact hcont_at.congr heq.symm
    have h_eq_Ioi : ∫ x, g x • f x = ∫ x in (posHalfLine : Set ℝ), f x * g x := by
      rw [← integral_indicator posHalfLine.isOpen.measurableSet]
      congr 1
      funext x
      by_cases hx : x ∈ (posHalfLine : Set ℝ)
      · rw [Set.indicator_of_mem hx, smul_eq_mul, mul_comm]
      · rw [Set.indicator_of_notMem hx]
        have hg0 : g x = 0 := Function.notMem_support.mp fun hm ↦ hx (hgs (subset_tsupport g hm))
        simp [hg0]
    obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).image_of_continuousOn
      hg.continuous.continuousOn |>.isBounded.exists_norm_le
    have hint_fg : Integrable (fun x : ℝ ↦ f x * g x) μ := by
      refine (hint_dom.const_mul (max Mg 0 * Real.exp b)).mono'
        ((Lp.aestronglyMeasurable f).mul hg.continuous.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem posHalfLine.isOpen.measurableSet] with x hx
      have hx_pos : (0 : ℝ) < x := by rw [posHalfLine_def] at hx; exact hx
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hxb : x ≤ b
      · have hg_le : |g x| ≤ max Mg 0 :=
          (by simpa [Real.norm_eq_abs] using hMg _ ⟨x, ⟨hx_pos.le, hxb⟩, rfl⟩ : |g x| ≤ Mg).trans
            (le_max_left Mg 0)
        have hexp_le : (1 : ℝ) ≤ Real.exp b * Real.exp (-x) := by
          rw [← Real.exp_add, ← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by linarith)
        calc |f x| * |g x|
            ≤ |f x| * (max Mg 0 * (Real.exp b * Real.exp (-x))) :=
              mul_le_mul_of_nonneg_left (hg_le.trans (by
                simpa using mul_le_mul_of_nonneg_left hexp_le (le_max_right Mg 0))) (abs_nonneg _)
          _ = max Mg 0 * Real.exp b * (|f x| * Real.exp (-x)) := by ring
      · push Not at hxb
        have hnot_supp : x ∉ Function.support g := fun hm ↦ by
          have := hM (subset_tsupport g hm)
          dsimp [b] at hxb; linarith [le_max_left M 0]
        rw [Function.notMem_support.mp hnot_supp, abs_zero, mul_zero]
        positivity
    rw [h_eq_Ioi]
    suffices h_abs : |∫ x in (posHalfLine : Set ℝ), f x * g x| ≤ 0 from abs_nonpos_iff.mp h_abs
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let ε' : ℝ := ε / (2 * (C + 1))
    have hε' : 0 < ε' := by positivity
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 h hh_cont.continuousOn ε' hε'
    have hint_fP := hint_poly_exp P
    have hdiff_eq : (∫ x in (posHalfLine : Set ℝ), f x * g x) =
        ∫ x in (posHalfLine : Set ℝ),
          (f x * g x - f x * Real.exp (-x) * P.eval (Real.exp (-x))) := by
      rw [integral_sub hint_fg hint_fP, hpoly P, sub_zero]
    rw [hdiff_eq]
    calc |∫ x in (posHalfLine : Set ℝ),
            (f x * g x - f x * Real.exp (-x) * P.eval (Real.exp (-x)))|
        ≤ ∫ x in (posHalfLine : Set ℝ),
            ‖f x * g x - f x * Real.exp (-x) * P.eval (Real.exp (-x))‖ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ x in (posHalfLine : Set ℝ), ε' * (|f x| * Real.exp (-x)) := by
          refine integral_mono_ae (hint_fg.sub hint_fP).norm (hint_dom.const_mul ε') ?_
          filter_upwards [ae_restrict_mem posHalfLine.isOpen.measurableSet] with x hx
          have hx_pos : (0 : ℝ) < x := by rw [posHalfLine_def] at hx; exact hx
          have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
          have hexp_mem : Real.exp (-x) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨hexp_pos.le, Real.exp_le_one_iff.mpr (by linarith)⟩
          have hh_eq : Real.exp (-x) * h (Real.exp (-x)) = g x := by
            dsimp only [h]
            rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hexp_pos hnot, Real.log_exp, neg_neg,
              mul_div_cancel₀ _ hexp_pos.ne']
          have hsub_eq : f x * g x - f x * Real.exp (-x) * P.eval (Real.exp (-x)) =
              f x * Real.exp (-x) * (h (Real.exp (-x)) - P.eval (Real.exp (-x))) := by
            calc f x * g x - f x * Real.exp (-x) * P.eval (Real.exp (-x))
                = f x * (Real.exp (-x) * h (Real.exp (-x))) -
                    f x * Real.exp (-x) * P.eval (Real.exp (-x)) := by rw [hh_eq]
              _ = f x * Real.exp (-x) * (h (Real.exp (-x)) - P.eval (Real.exp (-x))) := by ring
          have hP_err : |h (Real.exp (-x)) - P.eval (Real.exp (-x))| ≤ ε' := by
            rw [abs_sub_comm]; exact (hP (Real.exp (-x)) hexp_mem).le
          rw [hsub_eq, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hexp_pos]
          calc |f x| * Real.exp (-x) * |h (Real.exp (-x)) - P.eval (Real.exp (-x))|
              ≤ |f x| * Real.exp (-x) * ε' := mul_le_mul_of_nonneg_left hP_err (by positivity)
            _ = ε' * (|f x| * Real.exp (-x)) := by ring
      _ = ε' * C := by rw [integral_const_mul]
      _ ≤ ε := by
          dsimp [ε']
          have hC1 : 0 < C + 1 := by linarith
          have hle1 : C / (2 * (C + 1)) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          calc (ε / (2 * (C + 1))) * C
              = (C / (2 * (C + 1))) * ε := by ring
            _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hle1 hε.le
            _ = ε := one_mul ε
  exact Filter.EventuallyEq.trans hzero (Lp.coeFn_zero ℝ 2 μ).symm

private lemma eq_zero_of_laplaceTransformL2_eq_zero {g₁ g₂ : L2PosHalfLine}
    (hG0 : ∀ s : ℂ, 0 < s.re → laplaceTransformL2 g₁ g₂ s = 0) :
    g₁ = 0 ∧ g₂ = 0 := by
  have hmom : ∀ n : ℕ,
      (∫ x in (posHalfLine : Set ℝ), g₁ x * Real.exp (-((n : ℝ) + 1) * x) = 0) ∧
      (∫ x in (posHalfLine : Set ℝ), g₂ x * Real.exp (-((n : ℝ) + 1) * x) = 0) := by
    intro n
    let s : ℂ := ((n : ℝ) + 1 : ℝ)
    have hs_re : 0 < s.re := by dsimp [s]; positivity
    have h0 := hG0 s hs_re
    have hint := integrable_complex_l2_cexp g₁ g₂ hs_re
    have hre := Complex.reCLM.integral_comp_comm hint
    have him := Complex.imCLM.integral_comp_comm hint
    have hre0 : Complex.reCLM (laplaceTransformL2 g₁ g₂ s) = 0 := by
      change (laplaceTransformL2 g₁ g₂ s).re = 0; rw [h0, Complex.zero_re]
    have him0 : Complex.imCLM (laplaceTransformL2 g₁ g₂ s) = 0 := by
      change (laplaceTransformL2 g₁ g₂ s).im = 0; rw [h0, Complex.zero_im]
    dsimp only [laplaceTransformL2] at hre0 him0
    rw [← hre] at hre0
    rw [← him] at him0
    have hcongr1 : (fun x : ℝ ↦ Complex.reCLM
        (((g₁ x : ℂ) + Complex.I * (g₂ x : ℂ)) * Complex.exp (-s * (x : ℂ)))) =
        fun x : ℝ ↦ g₁ x * Real.exp (-((n : ℝ) + 1) * x) := by
      funext x
      have hexp : Complex.exp (-s * (x : ℂ)) = (Real.exp (-((n : ℝ) + 1) * x) : ℂ) := by
        dsimp [s]
        rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp]
      rw [Complex.reCLM_apply, hexp]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    have hcongr2 : (fun x : ℝ ↦ Complex.imCLM
        (((g₁ x : ℂ) + Complex.I * (g₂ x : ℂ)) * Complex.exp (-s * (x : ℂ)))) =
        fun x : ℝ ↦ g₂ x * Real.exp (-((n : ℝ) + 1) * x) := by
      funext x
      have hexp : Complex.exp (-s * (x : ℂ)) = (Real.exp (-((n : ℝ) + 1) * x) : ℂ) := by
        dsimp [s]
        rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp]
      rw [Complex.imCLM_apply, hexp]
      simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, one_mul, zero_add]
    rw [hcongr1] at hre0
    rw [hcongr2] at him0
    exact ⟨hre0, him0⟩
  exact ⟨eq_zero_of_laplaceTransformL2_eq_zero_single fun n ↦ (hmom n).1,
    eq_zero_of_laplaceTransformL2_eq_zero_single fun n ↦ (hmom n).2⟩

/-- Totality of `{robinEigenMode z | z ∈ robinSpectralBall}` in
`TauCeti.Complexification L2PosHalfLine`. -/
theorem dense_span_robinEigenMode :
    Dense (Submodule.span ℂ (robinEigenMode '' robinSpectralBall) :
      Set (TauCeti.Complexification L2PosHalfLine)) := by
  let S : Submodule ℂ (TauCeti.Complexification L2PosHalfLine) :=
    Submodule.span ℂ (robinEigenMode '' robinSpectralBall)
  let Sc : Submodule ℂ (TauCeti.Complexification L2PosHalfLine) := S.topologicalClosure
  have hSc_closed : IsClosed (Sc : Set (TauCeti.Complexification L2PosHalfLine)) :=
    S.isClosed_topologicalClosure
  rw [Dense]
  intro y
  by_contra hy
  have hmk_ne : Sc.mkQL y ≠ 0 := fun h0 ↦ hy ((Submodule.Quotient.mk_eq_zero Sc).mp h0)
  obtain ⟨ψ, _, hψ_eq⟩ := exists_dual_vector ℂ (Sc.mkQL y) (norm_ne_zero_iff.mpr hmk_ne)
  let ℓ : StrongDual ℂ (TauCeti.Complexification L2PosHalfLine) := ψ.comp Sc.mkQL
  have hℓ_y : ℓ y ≠ 0 := by
    change ψ (Sc.mkQL y) ≠ 0
    rw [hψ_eq]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hmk_ne)
  have hℓ_ball : ∀ z ∈ robinSpectralBall, ℓ (robinEigenMode z) = 0 := fun z hz ↦ by
    have hmem : robinEigenMode z ∈ Sc :=
      S.le_topologicalClosure (Submodule.subset_span ⟨z, hz, rfl⟩)
    simp [ℓ, (Submodule.Quotient.mk_eq_zero Sc).mpr hmem]
  obtain ⟨g₁, g₂, hℓ_z, hℓ_exp⟩ := dual_complexification_riesz ℓ
  have hvanish : ∀ z ∈ robinSpectralBall,
      (3 - robinDispersionRoot z) * laplaceTransformL2 g₁ g₂ (3 + robinDispersionRoot z) -
        (3 + robinDispersionRoot z) * laplaceTransformL2 g₁ g₂ (3 - robinDispersionRoot z) = 0 := by
    intro z hz
    have h := three_add_sub_re_pos_of_mem_ball hz
    have heq := hℓ_ball z hz
    rw [robinEigenMode_eq_of_mem_ball hz, map_sub, map_smul, map_smul,
      hℓ_exp (3 + robinDispersionRoot z) h.1, hℓ_exp (3 - robinDispersionRoot z) h.2] at heq
    exact heq
  have hfeq := functional_eq_on_strip hvanish
  have hG0 := laplaceTransformL2_eq_zero_of_functional_eq hfeq
  obtain ⟨hg₁0, hg₂0⟩ := eq_zero_of_laplaceTransformL2_eq_zero hG0
  have hℓ0 : ℓ y = 0 := by
    rw [hℓ_z y, hg₁0, hg₂0]
    apply Complex.ext <;> simp
  exact hℓ_y hℓ0

end Papers.arxiv_2602_11009

end
