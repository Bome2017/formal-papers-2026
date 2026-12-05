module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chika Hayashida, Joe Kamimoto, "Unbounded
   Reinhardt domains with finite-dimensional Bergman spaces in $\C^n$", arXiv:2602.13732,
   https://arxiv.org/abs/2602.13732, DOI: https://doi.org/10.1007/s12220-025-02297-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2602_13732.Domain
public import Papers.arxiv_2602_13732.ReinhardtBergman
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Complex.Wirtinger.LeviForm
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.MeasureTheory.Group.Integral

/-!
# Bergman Kernel Smoothness, Bergman `T`-Matrix, and Invariant `B_Ω`

This module formalizes under standard Lean axioms the analytic smoothness and invariant kernel
machinery on open domains in `EuclideanSpace ℂ (Fin n)`:

1. Banach-space-valued holomorphicity and `C^∞` smoothness of `Complex.bergmanEvalCLM`, yielding
   joint real `C^∞` smoothness of `Complex.bergmanKernel` on `Ω ×ˢ Ω` and real `C^∞` smoothness of
   the diagonal Bergman kernel `z ↦ (K_Ω(z, z)).re`.
2. The complex Jacobian matrix `jacobianMatrix`, the branch-free mixed Wirtinger Hessian matrix
   `bergmanTMatrix` (`T_Ω(z, w)`), its agreement with mixed Wirtinger derivatives of
   `Complex.log (K_Ω(z, w))` on `Complex.slitPlane`, its quotient expansion, its diagonal
   identification with `Complex.bergmanMetric`, and the biholomorphic scalar invariant
   `bergmanInvariantB` (`B_Ω(z) = \mathrm{det}\, T_Ω(z, z) / K_Ω(z, z)`).

## Main declarations

* `Papers.arxiv_2602_13732.differentiableOn_bergmanEvalCLM`,
  `Papers.arxiv_2602_13732.contDiffOn_bergmanEvalCLM`,
  `Papers.arxiv_2602_13732.contDiffOn_bergmanKernel_uncurry`,
  `Papers.arxiv_2602_13732.contDiffOn_re_bergmanKernel_self`:
  holomorphicity of `Complex.bergmanEvalCLM` and joint `C^∞` smoothness of `Complex.bergmanKernel`.
* `Papers.arxiv_2602_13732.jacobianMatrix`,
  `Papers.arxiv_2602_13732.det_jacobianMatrix_eq`,
  `Papers.arxiv_2602_13732.jacobianMatrix_comp`,
  `Papers.arxiv_2602_13732.jacobianMatrix_id`:
  the complex Jacobian matrix `J_F(z)` and its determinant/chain rules.
* `Papers.arxiv_2602_13732.bergmanTMatrix`,
  `Papers.arxiv_2602_13732.bergmanTMatrix_apply_eq_log`,
  `Papers.arxiv_2602_13732.bergmanTMatrix_apply_eq_wirtinger_conjWirtinger_log`,
  `Papers.arxiv_2602_13732.bergmanTMatrix_apply_eq_quotient`,
  `Papers.arxiv_2602_13732.bergmanTMatrix_self_apply_eq_bergmanMetric`,
  `Papers.arxiv_2602_13732.isHermitian_bergmanTMatrix_self`,
  `Papers.arxiv_2602_13732.im_det_bergmanTMatrix_self`,
  `Papers.arxiv_2602_13732.bergmanInvariantB`,
  `Papers.arxiv_2602_13732.ofReal_bergmanInvariantB`:
  the Bergman `T`-matrix `T_Ω(z, w)`, diagonal Hermitian identification, and scalar invariant `B_Ω`.

## Source correspondence

In `hsc251010.tex` (`arXiv:2602.13732`):

* Section 4, display (lines 665--682) and `\label{eqn:4.1}` (lines 684--688): `bergmanTMatrix`,
  `bergmanTMatrix_apply_eq_log`, `bergmanTMatrix_apply_eq_wirtinger_conjWirtinger_log`,
  `bergmanTMatrix_apply_eq_quotient`, `bergmanTMatrix_self_apply_eq_bergmanMetric`,
  `isHermitian_bergmanTMatrix_self`, `im_det_bergmanTMatrix_self`, `bergmanInvariantB`,
  `ofReal_bergmanInvariantB`.

## Formalization Notes

None.
-/

public section

open Filter Function Matrix MeasureTheory Metric Set
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal Matrix Topology

namespace Papers.arxiv_2602_13732

/-! ### Part 1: Holomorphicity of Point Evaluation and Joint Smoothness of the Bergman Kernel -/

private lemma norm_fderiv_le_of_closedBall_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℂ} (hf : DifferentiableOn ℂ f Ω)
    {z₀ : E} {r M : ℝ} (hr : 0 < r) (hcb : closedBall z₀ r ⊆ Ω)
    (hM : ∀ z ∈ closedBall z₀ r, ‖f z‖ ≤ M) (v : E) :
    ‖fderiv ℂ f z₀ v‖ ≤ M / r * ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : E := (‖v‖ : ℂ)⁻¹ • v
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
      inv_mul_cancel₀ hv_pos.ne']
  let g : ℂ → ℂ := fun ζ ↦ f (z₀ + ζ • w)
  have hmem : ∀ ζ ∈ closedBall (0 : ℂ) r, z₀ + ζ • w ∈ closedBall z₀ r := fun ζ hζ ↦ by
    rw [mem_closedBall_zero_iff] at hζ
    simpa [mem_closedBall, dist_self_add_left, norm_smul, hw_norm] using hζ
  have hg_diff : DifferentiableOn ℂ g (closedBall (0 : ℂ) r) := fun ζ hζ ↦
    ((hf.differentiableAt (hΩ.mem_nhds (hcb (hmem ζ hζ)))).comp ζ
      ((differentiableAt_id.smul_const w).const_add z₀)).differentiableWithinAt
  have hg_dc : DiffContOnCl ℂ g (ball (0 : ℂ) r) :=
    (hg_diff.mono closure_ball_subset_closedBall).diffContOnCl
  have hderiv_bound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hg_dc
    fun ζ hζ ↦ hM _ (hmem ζ (sphere_subset_closedBall hζ))
  have hz₀ : z₀ ∈ Ω := hcb (mem_closedBall_self hr.le)
  have hhd_line : HasDerivAt (fun ζ : ℂ ↦ z₀ + ζ • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add z₀
  have hf_at0 : HasFDerivAt f (fderiv ℂ f z₀) (z₀ + (0 : ℂ) • w) := by
    simpa using (hf.differentiableAt (hΩ.mem_nhds hz₀)).hasFDerivAt
  have hhd_g : HasDerivAt g (fderiv ℂ f z₀ w) 0 := hf_at0.comp_hasDerivAt 0 hhd_line
  have hv_eq : v = (‖v‖ : ℂ) • w := by
    calc v = ((1 : ℂ)) • v := (one_smul ℂ v).symm
      _ = ((‖v‖ : ℂ) * (‖v‖ : ℂ)⁻¹) • v := by
          rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hv_pos.ne')]
      _ = (‖v‖ : ℂ) • ((‖v‖ : ℂ)⁻¹ • v) := mul_smul _ _ _
  calc ‖fderiv ℂ f z₀ v‖
      = ‖(‖v‖ : ℂ) * fderiv ℂ f z₀ w‖ := by
          conv_lhs => rw [hv_eq, (fderiv ℂ f z₀).map_smul, smul_eq_mul]
    _ = ‖v‖ * ‖deriv g 0‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv_pos.le, hhd_g.deriv]
    _ ≤ ‖v‖ * (M / r) := mul_le_mul_of_nonneg_left hderiv_bound hv_pos.le
    _ = M / r * ‖v‖ := mul_comm _ _

private lemma norm_taylor_remainder_le_of_closedBall_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℂ} (hf : DifferentiableOn ℂ f Ω)
    {z₀ h : E} {r M : ℝ} (hr : 0 < r) (hcb : closedBall z₀ (2 * r) ⊆ Ω)
    (hM : ∀ z ∈ closedBall z₀ (2 * r), ‖f z‖ ≤ M) (hh : ‖h‖ ≤ r) :
    ‖f (z₀ + h) - f z₀ - fderiv ℂ f z₀ h‖ ≤ 2 * M / r ^ 2 * ‖h‖ ^ 2 := by
  rcases eq_or_ne h 0 with rfl | hh_ne
  · simp
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh_ne
  let w : E := (‖h‖ : ℂ)⁻¹ • h
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hh_pos.le,
      inv_mul_cancel₀ hh_pos.ne']
  let U : Set ℂ := (fun ζ : ℂ ↦ z₀ + ζ • w) ⁻¹' Ω
  have hU_open : IsOpen U :=
    hΩ.preimage (continuous_const.add (continuous_id.smul continuous_const))
  let g : ℂ → ℂ := fun ζ ↦ f (z₀ + ζ • w)
  have hg_U : DifferentiableOn ℂ g U := fun ζ hζ ↦
    ((hf.differentiableAt (hΩ.mem_nhds hζ)).comp ζ
      ((differentiableAt_id.smul_const w).const_add z₀)).differentiableWithinAt
  have hcb2_sub : closedBall (0 : ℂ) (2 * r) ⊆ U := fun ζ hζ ↦ by
    apply hcb
    rw [mem_closedBall_zero_iff] at hζ
    simpa [mem_closedBall, dist_self_add_left, norm_smul, hw_norm] using hζ
  have hg'_U : DifferentiableOn ℂ (deriv g) U := hg_U.deriv hU_open
  have hd2_le : ∀ ζ ∈ closedBall (0 : ℂ) r, ‖deriv (deriv g) ζ‖ ≤ 2 * M / r ^ 2 := by
    intro ζ hζ
    have hsub : closedBall ζ r ⊆ closedBall (0 : ℂ) (2 * r) := fun ξ hξ ↦ by
      rw [mem_closedBall_zero_iff] at hζ ⊢
      rw [mem_closedBall, dist_eq_norm] at hξ
      calc ‖ξ‖ = ‖(ξ - ζ) + ζ‖ := by abel_nf
        _ ≤ ‖ξ - ζ‖ + ‖ζ‖ := norm_add_le _ _
        _ ≤ r + r := add_le_add hξ hζ
        _ = 2 * r := by ring
    have hg_dc : DiffContOnCl ℂ g (ball ζ r) :=
      ((hg_U.mono (hsub.trans hcb2_sub)).mono closure_ball_subset_closedBall).diffContOnCl
    have hsphere : ∀ ξ ∈ sphere ζ r, ‖g ξ‖ ≤ M := fun ξ hξ ↦ by
      apply hM
      have h2 := hsub (sphere_subset_closedBall hξ)
      rw [mem_closedBall_zero_iff] at h2
      simpa [mem_closedBall, dist_self_add_left, norm_smul, hw_norm] using h2
    have hca := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr hg_dc hsphere
    simpa [iteratedDeriv_succ, iteratedDeriv_one, Nat.factorial_two] using hca
  have hd1_diff : ∀ ζ ∈ closedBall (0 : ℂ) ‖h‖, ‖deriv g ζ - deriv g 0‖ ≤
      2 * M / r ^ 2 * ‖h‖ := by
    intro ζ hζ
    have hmvt := (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le
      (fun ξ hξ ↦ hg'_U.differentiableAt (hU_open.mem_nhds (hcb2_sub
        (closedBall_subset_closedBall (by linarith) hξ))))
      hd2_le (mem_closedBall_self hr.le) (closedBall_subset_closedBall hh hζ)
    rw [sub_zero] at hmvt
    have hM_nonneg : 0 ≤ 2 * M / r ^ 2 :=
      (norm_nonneg _).trans (hd2_le 0 (mem_closedBall_self hr.le))
    exact hmvt.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hζ) hM_nonneg)
  let H : ℂ → ℂ := fun ζ ↦ g ζ - ζ * deriv g 0
  have hH_deriv : ∀ ζ ∈ closedBall (0 : ℂ) ‖h‖, HasDerivAt H (deriv g ζ - deriv g 0) ζ := by
    intro ζ hζ
    have hζ_U : ζ ∈ U := hcb2_sub (closedBall_subset_closedBall (by linarith) hζ)
    have hd_g := (hg_U.differentiableAt (hU_open.mem_nhds hζ_U)).hasDerivAt
    have hd_lin : HasDerivAt (fun y : ℂ ↦ y * deriv g 0) (deriv g 0) ζ := by
      simpa using (hasDerivAt_id ζ).mul_const (deriv g 0)
    exact hd_g.sub hd_lin
  let t₀ : ℂ := (‖h‖ : ℂ)
  have ht₀_mem : t₀ ∈ closedBall (0 : ℂ) ‖h‖ := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hh_pos.le]
  have hH_mvt := (convex_closedBall (0 : ℂ) ‖h‖).norm_image_sub_le_of_norm_deriv_le
    (fun ζ hζ ↦ (hH_deriv ζ hζ).differentiableAt)
    (fun ζ hζ ↦ by rw [(hH_deriv ζ hζ).deriv]; exact hd1_diff ζ hζ)
    (mem_closedBall_self hh_pos.le) ht₀_mem
  have hz₀_mem : z₀ ∈ Ω := hcb (mem_closedBall_self (by positivity))
  have hhd_line : HasDerivAt (fun ζ : ℂ ↦ z₀ + ζ • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add z₀
  have hf_at0 : HasFDerivAt f (fderiv ℂ f z₀) (z₀ + (0 : ℂ) • w) := by
    simpa using (hf.differentiableAt (hΩ.mem_nhds hz₀_mem)).hasFDerivAt
  have hhd_g0 : HasDerivAt g (fderiv ℂ f z₀ w) 0 := hf_at0.comp_hasDerivAt 0 hhd_line
  have ht₀_w : t₀ • w = h := by
    calc t₀ • w = ((‖h‖ : ℂ) * (‖h‖ : ℂ)⁻¹) • h := (mul_smul _ _ _).symm
      _ = (1 : ℂ) • h := by rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hh_pos.ne')]
      _ = h := one_smul ℂ h
  have hH_diff : H t₀ - H 0 = f (z₀ + h) - f z₀ - fderiv ℂ f z₀ h := by
    dsimp [H, g]
    rw [hhd_g0.deriv, zero_smul, add_zero, zero_mul, sub_zero, ht₀_w]
    have hsm : t₀ * fderiv ℂ f z₀ w = fderiv ℂ f z₀ h := by
      rw [← smul_eq_mul, ← (fderiv ℂ f z₀).map_smul t₀ w, ht₀_w]
    rw [hsm]
    ring
  rw [hH_diff, sub_zero, Complex.norm_real, Real.norm_of_nonneg hh_pos.le] at hH_mvt
  linarith

/-- On an open subset `Ω ⊆ EuclideanSpace ℂ (Fin n)` equipped with an additive Haar measure `μ`,
the Bergman point-evaluation map `Complex.bergmanEvalCLM μ hΩ` is complex differentiable on `Ω`
into the Banach dual `Complex.bergmanSpace μ Ω →L[ℂ] ℂ`. -/
theorem differentiableOn_bergmanEvalCLM {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) [μ.IsAddHaarMeasure]
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) :
    DifferentiableOn ℂ (Complex.bergmanEvalCLM μ hΩ) Ω := by
  let E := EuclideanSpace ℂ (Fin n)
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  intro z₀ hz₀
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀
  let r : ℝ := r₀ / 3
  have hr : 0 < r := by positivity
  have hcb2 : closedBall z₀ (2 * r) ⊆ Ω :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans hball
  have hcb1 : closedBall z₀ r ⊆ Ω :=
    (closedBall_subset_closedBall (by linarith)).trans hcb2
  obtain ⟨C, hC_nonneg, hC⟩ := Complex.BergmanSpace.exists_norm_representative_le (μ := μ) hΩ
    (isCompact_closedBall z₀ (2 * r)) hcb2
  let evalDerivAux : E → Complex.bergmanSpace μ Ω →L[ℂ] ℂ := fun v ↦
    LinearMap.mkContinuous
      { toFun := fun u ↦ fderiv ℂ (Complex.BergmanSpace.representative u) z₀ v
        map_add' := fun u₁ u₂ ↦ by
          have hev : Complex.BergmanSpace.representative (u₁ + u₂) =ᶠ[𝓝 z₀]
              Complex.BergmanSpace.representative u₁ +
                Complex.BergmanSpace.representative u₂ :=
            Filter.eventually_of_mem (hΩ.mem_nhds hz₀) fun z hz ↦
              Complex.BergmanSpace.representative_add hΩ u₁ u₂ hz
          have hd₁ := (Complex.BergmanSpace.differentiableOn_representative u₁).differentiableAt
            (hΩ.mem_nhds hz₀)
          have hd₂ := (Complex.BergmanSpace.differentiableOn_representative u₂).differentiableAt
            (hΩ.mem_nhds hz₀)
          rw [hev.fderiv_eq, fderiv_add hd₁ hd₂, add_apply]
        map_smul' := fun c u ↦ by
          have hev : Complex.BergmanSpace.representative (c • u) =ᶠ[𝓝 z₀]
              c • Complex.BergmanSpace.representative u :=
            Filter.eventually_of_mem (hΩ.mem_nhds hz₀) fun z hz ↦
              Complex.BergmanSpace.representative_smul hΩ c u hz
          rw [hev.fderiv_eq, fderiv_const_smul
            ((Complex.BergmanSpace.differentiableOn_representative u).differentiableAt
              (hΩ.mem_nhds hz₀)), FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply, smul_eq_mul] }
      (C / r * ‖v‖)
      (fun u ↦ by
        have hfb := norm_fderiv_le_of_closedBall_bound hΩ
          (Complex.BergmanSpace.differentiableOn_representative u) hr hcb1
          (fun z hz ↦ hC u z (closedBall_subset_closedBall (by linarith) hz)) v
        have hmul : C * ‖u‖ / r * ‖v‖ = C / r * ‖v‖ * ‖u‖ := by ring
        exact hfb.trans_eq hmul)
  have hevalDerivAux_norm : ∀ v : E, ‖evalDerivAux v‖ ≤ C / r * ‖v‖ := fun v ↦
    LinearMap.mkContinuous_norm_le _
      (mul_nonneg (div_nonneg hC_nonneg hr.le) (norm_nonneg v)) _
  let L : E →L[ℂ] (Complex.bergmanSpace μ Ω →L[ℂ] ℂ) :=
    LinearMap.mkContinuous
      { toFun := evalDerivAux
        map_add' := fun v₁ v₂ ↦ by ext u; simp [evalDerivAux]
        map_smul' := fun c v ↦ by ext u; simp [evalDerivAux] }
      (C / r)
      hevalDerivAux_norm
  refine (HasFDerivAt.differentiableAt (f' := L) ?_).differentiableWithinAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let K : ℝ := 2 * C / r ^ 2 + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let δ : ℝ := min r (ε / K)
  have hδ_pos : 0 < δ := lt_min hr (div_pos hε hK_pos)
  filter_upwards [ball_mem_nhds (0 : E) hδ_pos] with h hh_ball
  rw [mem_ball_zero_iff] at hh_ball
  have hh_le_r : ‖h‖ ≤ r := hh_ball.le.trans (min_le_left _ _)
  have hh_le_εK : ‖h‖ ≤ ε / K := hh_ball.le.trans (min_le_right _ _)
  have hzh_mem : z₀ + h ∈ Ω := hcb1 (by simpa [mem_closedBall, dist_self_add_left] using hh_le_r)
  have hop : ‖Complex.bergmanEvalCLM μ hΩ (z₀ + h) - Complex.bergmanEvalCLM μ hΩ z₀ - L h‖ ≤
      (2 * C / r ^ 2 * ‖h‖ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    have happ : (Complex.bergmanEvalCLM μ hΩ (z₀ + h) - Complex.bergmanEvalCLM μ hΩ z₀ - L h) u =
        Complex.BergmanSpace.representative u (z₀ + h) -
          Complex.BergmanSpace.representative u z₀ -
          fderiv ℂ (Complex.BergmanSpace.representative u) z₀ h := by
      simp [L, evalDerivAux, hz₀, hzh_mem]
    rw [happ]
    have hrem := norm_taylor_remainder_le_of_closedBall_bound hΩ
      (Complex.BergmanSpace.differentiableOn_representative u) hr hcb2 (hC u) hh_le_r
    calc ‖Complex.BergmanSpace.representative u (z₀ + h) -
            Complex.BergmanSpace.representative u z₀ -
            fderiv ℂ (Complex.BergmanSpace.representative u) z₀ h‖
        ≤ 2 * (C * ‖u‖) / r ^ 2 * ‖h‖ ^ 2 := hrem
      _ = (2 * C / r ^ 2 * ‖h‖ ^ 2) * ‖u‖ := by ring
  calc ‖Complex.bergmanEvalCLM μ hΩ (z₀ + h) - Complex.bergmanEvalCLM μ hΩ z₀ - L h‖
      ≤ 2 * C / r ^ 2 * ‖h‖ ^ 2 := hop
    _ ≤ K * ‖h‖ * ‖h‖ := by
        have h1 : 2 * C / r ^ 2 ≤ K := by dsimp [K]; linarith
        nlinarith [sq_nonneg ‖h‖]
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right ((le_div_iff₀' hK_pos).mp hh_le_εK) (norm_nonneg h)

/-- On an open subset `Ω ⊆ EuclideanSpace ℂ (Fin n)` with an additive Haar measure `μ`, the
Bergman point-evaluation map `Complex.bergmanEvalCLM μ hΩ` is complex `C^∞` on `Ω`. -/
theorem contDiffOn_bergmanEvalCLM {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) [μ.IsAddHaarMeasure]
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) :
    ContDiffOn ℂ ∞ (Complex.bergmanEvalCLM μ hΩ) Ω :=
  (differentiableOn_bergmanEvalCLM μ hΩ).contDiffOn_of_finiteDimensional hΩ

/-- On an open subset `Ω ⊆ EuclideanSpace ℂ (Fin n)` with an additive Haar measure `μ`, the
uncurried Bergman kernel `(z, w) ↦ Complex.bergmanKernel μ Ω z w` is jointly real `C^∞` on
`Ω ×ˢ Ω`. -/
theorem contDiffOn_bergmanKernel_uncurry {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) [hm : μ.IsAddHaarMeasure]
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) :
    ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
        Complex.bergmanKernel μ Ω p.1 p.2) (Ω ×ˢ Ω) := by
  have : Fact (IsOpen Ω) := ⟨hΩ⟩
  let H := Complex.bergmanSpace μ Ω
  let R : (H →L[ℂ] ℂ) →L[ℝ] H :=
    LinearMap.mkContinuous
      { toFun := fun ℓ ↦ (InnerProductSpace.toDual ℂ H).symm ℓ
        map_add' := fun ℓ₁ ℓ₂ ↦ map_add _ ℓ₁ ℓ₂
        map_smul' := fun c ℓ ↦ by
          change (InnerProductSpace.toDual ℂ H).symm ((c : ℂ) • ℓ) =
            (c : ℂ) • (InnerProductSpace.toDual ℂ H).symm ℓ
          rw [map_smulₛₗ, Complex.conj_ofReal] }
      1 (fun ℓ ↦ by simp)
  let S : (H →L[ℂ] ℂ) →L[ℝ] (H →L[ℝ] ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun ℓ ↦ ℓ.restrictScalars ℝ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 (fun ℓ ↦ by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ℓ) fun u ↦ ℓ.le_opNorm u)
  have h1 : ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
        S (Complex.bergmanEvalCLM μ hΩ p.1)) (Ω ×ˢ Ω) :=
    S.contDiff.comp_contDiffOn
      (((contDiffOn_bergmanEvalCLM μ hΩ).restrict_scalars ℝ).comp contDiff_fst.contDiffOn
        fun p hp ↦ hp.1)
  have h2 : ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
        R (Complex.bergmanEvalCLM μ hΩ p.2)) (Ω ×ˢ Ω) :=
    R.contDiff.comp_contDiffOn
      (((contDiffOn_bergmanEvalCLM μ hΩ).restrict_scalars ℝ).comp contDiff_snd.contDiffOn
        fun p hp ↦ hp.2)
  refine (h1.clm_apply h2).congr fun p ⟨hz, hw⟩ ↦ ?_
  have hc : IsOpen Ω ∧ μ.IsAddHaarMeasure ∧ p.1 ∈ Ω ∧ p.2 ∈ Ω := ⟨hΩ, hm, hz, hw⟩
  rw [Complex.bergmanKernel_def]
  split_ifs with hcond
  · exact (Complex.bergmanEvalCLM_apply_of_mem μ hΩ hz _).symm
  · exact (hcond hc).elim

/-- On an open subset `Ω ⊆ EuclideanSpace ℂ (Fin n)` with an additive Haar measure `μ`, the real
part of the diagonal Bergman kernel `z ↦ (Complex.bergmanKernel μ Ω z z).re` is real `C^∞` on
`Ω`. -/
theorem contDiffOn_re_bergmanKernel_self {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) [μ.IsAddHaarMeasure]
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) :
    ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℂ (Fin n) ↦ (Complex.bergmanKernel μ Ω z z).re) Ω :=
  Complex.reCLM.contDiff.comp_contDiffOn
    ((contDiffOn_bergmanKernel_uncurry μ hΩ).comp (contDiff_id.prodMk contDiff_id).contDiffOn
      fun _ hz ↦ ⟨hz, hz⟩)

/-! ### Part 2: Complex Jacobian Matrix, Bergman `T`-Matrix, and Scalar Invariant `B_Ω` -/

/-- Complex Jacobian matrix `J_F(z)` of `F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)`
at `z`, whose `(j, k)` entry is `(fderiv ℂ F z (EuclideanSpace.single k 1)) j`. -/
noncomputable def jacobianMatrix {n : ℕ}
    (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦ (fderiv ℂ F z (EuclideanSpace.single k 1)) j

lemma jacobianMatrix_def {n : ℕ}
    (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) :
    jacobianMatrix F z = Matrix.of fun j k ↦ (fderiv ℂ F z (EuclideanSpace.single k 1)) j := by
  rfl

@[simp, grind =] theorem jacobianMatrix_apply {n : ℕ}
    (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) (j k : Fin n) :
    jacobianMatrix F z j k = (fderiv ℂ F z (EuclideanSpace.single k 1)) j := by
  rfl

lemma jacobianMatrix_eq_toMatrix {n : ℕ}
    (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) :
    jacobianMatrix F z = LinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
      (fderiv ℂ F z).toLinearMap := by
  ext j k
  rw [jacobianMatrix_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
  simp

/-- The determinant of `jacobianMatrix F z` equals `LinearMap.det (fderiv ℂ F z).toLinearMap`. -/
theorem det_jacobianMatrix_eq {n : ℕ}
    (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) :
    (jacobianMatrix F z).det = LinearMap.det (fderiv ℂ F z).toLinearMap := by
  rw [jacobianMatrix_eq_toMatrix, LinearMap.det_toMatrix]

/-- Chain rule for `jacobianMatrix`: for `F` complex differentiable at `z` and `G` complex
differentiable at `F z`,
`jacobianMatrix (G ∘ F) z = jacobianMatrix G (F z) * jacobianMatrix F z`. -/
theorem jacobianMatrix_comp {n : ℕ}
    {F G : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} {z : EuclideanSpace ℂ (Fin n)}
    (hF : DifferentiableAt ℂ F z) (hG : DifferentiableAt ℂ G (F z)) :
    jacobianMatrix (G ∘ F) z = jacobianMatrix G (F z) * jacobianMatrix F z := by
  rw [jacobianMatrix_eq_toMatrix, jacobianMatrix_eq_toMatrix, jacobianMatrix_eq_toMatrix,
    fderiv_comp z hG hF]
  exact LinearMap.toMatrix_comp _ _ _ (fderiv ℂ G (F z)).toLinearMap (fderiv ℂ F z).toLinearMap

/-- The complex Jacobian matrix of `id` at any point is the identity matrix. -/
@[simp] theorem jacobianMatrix_id {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    jacobianMatrix (id : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) z = 1 := by
  rw [jacobianMatrix_eq_toMatrix, fderiv_id]
  exact LinearMap.toMatrix_id _

lemma eq_of_jacobianMatrix_eq {n : ℕ}
    {F₁ F₂ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {z₁ z₂ : EuclideanSpace ℂ (Fin n)}
    (h : jacobianMatrix F₁ z₁ = jacobianMatrix F₂ z₂) :
    fderiv ℂ F₁ z₁ = fderiv ℂ F₂ z₂ := by
  rw [jacobianMatrix_eq_toMatrix, jacobianMatrix_eq_toMatrix] at h
  exact ContinuousLinearMap.coe_injective ((LinearMap.toMatrix
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis).injective h)

lemma wirtingerDeriv_const_fn {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (c : W) (x : V) :
    TauCeti.wirtingerDeriv (fun _ : V ↦ c) x = 0 := by
  ext v; simp

lemma conjWirtingerDeriv_const_fn {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (c : W) (x : V) :
    TauCeti.conjWirtingerDeriv (fun _ : V ↦ c) x = 0 := by
  ext v; simp

lemma conjWirtingerDeriv_conj_of_differentiableAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {h : V → ℂ} {x : V} (hh : DifferentiableAt ℂ h x) (v : V) :
    TauCeti.conjWirtingerDeriv (fun y ↦ conj (h y)) x v = conj (fderiv ℂ h x v) := by
  have hfd : HasFDerivAt (fun y ↦ conj (h y))
      (Complex.conjCLE.toContinuousLinearMap.comp ((fderiv ℂ h x).restrictScalars ℝ)) x :=
    Complex.conjCLE.hasFDerivAt.comp x (hh.hasFDerivAt.restrictScalars ℝ)
  rw [TauCeti.conjWirtingerDeriv_apply, hfd.fderiv]
  change (2 : ℂ)⁻¹ * (conj (fderiv ℂ h x v) +
    Complex.I * conj (fderiv ℂ h x (Complex.I • v))) = conj (fderiv ℂ h x v)
  rw [map_smul, smul_eq_mul, map_mul, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma wirtingerDeriv_conj_of_differentiableAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {h : V → ℂ} {x : V} (hh : DifferentiableAt ℂ h x) (v : V) :
    TauCeti.wirtingerDeriv (fun y ↦ conj (h y)) x v = 0 := by
  have hfd : HasFDerivAt (fun y ↦ conj (h y))
      (Complex.conjCLE.toContinuousLinearMap.comp ((fderiv ℂ h x).restrictScalars ℝ)) x :=
    Complex.conjCLE.hasFDerivAt.comp x (hh.hasFDerivAt.restrictScalars ℝ)
  rw [TauCeti.wirtingerDeriv_apply, hfd.fderiv]
  change (2 : ℂ)⁻¹ * (conj (fderiv ℂ h x v) -
    Complex.I * conj (fderiv ℂ h x (Complex.I • v))) = 0
  rw [map_smul, smul_eq_mul, map_mul, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma conjWirtingerDeriv_inv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {g : V → ℂ} {x : V} (hg : DifferentiableAt ℝ g x) (hx : g x ≠ 0) :
    TauCeti.conjWirtingerDeriv (fun y ↦ (g y)⁻¹) x =
      -((g x) ^ 2)⁻¹ • TauCeti.conjWirtingerDeriv g x := by
  have hinv_d : DifferentiableAt ℝ (fun y ↦ (g y)⁻¹) x := hg.inv hx
  have hev : (fun y ↦ (g y)⁻¹ * g y) =ᶠ[𝓝 x] fun _ ↦ (1 : ℂ) :=
    (hg.continuousAt.eventually_ne hx).mono fun y hy ↦ inv_mul_cancel₀ hy
  have hmul := TauCeti.conjWirtingerDeriv_fun_mul hinv_d hg
  rw [hev.conjWirtingerDeriv_eq, conjWirtingerDeriv_const_fn] at hmul
  ext v
  have hv : 0 = (g x)⁻¹ * TauCeti.conjWirtingerDeriv g x v +
      g x * TauCeti.conjWirtingerDeriv (fun y ↦ (g y)⁻¹) x v := by
    simpa [smul_eq_mul] using congr($hmul v)
  change TauCeti.conjWirtingerDeriv (fun y ↦ (g y)⁻¹) x v =
    -((g x) ^ 2)⁻¹ * TauCeti.conjWirtingerDeriv g x v
  apply mul_left_cancel₀ hx
  calc g x * TauCeti.conjWirtingerDeriv (fun y ↦ (g y)⁻¹) x v
      = -((g x)⁻¹ * TauCeti.conjWirtingerDeriv g x v) := eq_neg_of_add_eq_zero_right hv.symm
    _ = g x * (-((g x) ^ 2)⁻¹ * TauCeti.conjWirtingerDeriv g x v) := by field_simp [hx]

lemma conjWirtingerDeriv_comp_differentiableAt_complex
    {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {ψ : V → W} {F : U → V} {w : U}
    (hψ : DifferentiableAt ℝ ψ (F w)) (hF : DifferentiableAt ℂ F w) (v : U) :
    TauCeti.conjWirtingerDeriv (ψ ∘ F) w v =
      TauCeti.conjWirtingerDeriv ψ (F w) (fderiv ℂ F w v) := by
  have hcomp : HasFDerivAt (ψ ∘ F)
      ((fderiv ℝ ψ (F w)).comp ((fderiv ℂ F w).restrictScalars ℝ)) w :=
    hψ.hasFDerivAt.comp w (hF.hasFDerivAt.restrictScalars ℝ)
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', map_smul]

lemma hasFDerivAt_wirtingerDeriv_fst {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {G : V × V → ℂ} {z w : V} (hG : ContDiffAt ℝ 2 G (z, w)) (u : V) :
    HasFDerivAt (fun w' ↦ TauCeti.wirtingerDeriv (fun z' ↦ G (z', w')) z u)
      ((2 : ℂ)⁻¹ •
        (((fderiv ℝ (fderiv ℝ G) (z, w)).comp (ContinuousLinearMap.inr ℝ V V)).flip (u, 0) -
          Complex.I •
            ((fderiv ℝ (fderiv ℝ G) (z, w)).comp (ContinuousLinearMap.inr ℝ V V)).flip
              (Complex.I • u, 0))) w := by
  have hDG : DifferentiableAt ℝ (fderiv ℝ G) (z, w) :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hG_diff_eventually : ∀ᶠ w' in 𝓝 w, DifferentiableAt ℝ G (z, w') :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually
      (hG.eventually (by simp))).mono fun _ hw' ↦ hw'.differentiableAt (by norm_num)
  have hfst_eq : (fun w' ↦ TauCeti.wirtingerDeriv (fun z' ↦ G (z', w')) z u) =ᶠ[𝓝 w]
      fun w' ↦ (2 : ℂ)⁻¹ • (fderiv ℝ G (z, w') (u, 0) -
        Complex.I • fderiv ℝ G (z, w') (Complex.I • u, 0)) := by
    filter_upwards [hG_diff_eventually] with w' hw'
    have hinl : HasFDerivAt (fun z' : V ↦ (z', w')) (ContinuousLinearMap.inl ℝ V V) z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const w' z)
    have hslice : HasFDerivAt (fun z' ↦ G (z', w'))
        ((fderiv ℝ G (z, w')).comp (ContinuousLinearMap.inl ℝ V V)) z :=
      hw'.hasFDerivAt.comp z hinl
    rw [TauCeti.wirtingerDeriv_apply, hslice.fderiv]
    simp
  have hinr : HasFDerivAt (fun w' : V ↦ (z, w')) (ContinuousLinearMap.inr ℝ V V) w :=
    (hasFDerivAt_const z w).prodMk (hasFDerivAt_id w)
  have hslice_D : HasFDerivAt (fun w' ↦ fderiv ℝ G (z, w'))
      ((fderiv ℝ (fderiv ℝ G) (z, w)).comp (ContinuousLinearMap.inr ℝ V V)) w :=
    hDG.hasFDerivAt.comp w hinr
  have hterm (a : V × V) : HasFDerivAt (fun w' ↦ fderiv ℝ G (z, w') a)
      (((fderiv ℝ (fderiv ℝ G) (z, w)).comp (ContinuousLinearMap.inr ℝ V V)).flip a) w :=
    (hslice_D.clm_apply (hasFDerivAt_const a w)).congr_fderiv (by ext b; simp)
  exact (((hterm (u, 0)).sub ((hterm (Complex.I • u, 0)).const_smul Complex.I)).const_smul
    (2 : ℂ)⁻¹).congr_of_eventuallyEq hfst_eq

lemma hasFDerivAt_conjWirtingerDeriv_snd {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {G : V × V → ℂ} {z w : V} (hG : ContDiffAt ℝ 2 G (z, w)) (v : V) :
    HasFDerivAt (fun z' ↦ TauCeti.conjWirtingerDeriv (fun w' ↦ G (z', w')) w v)
      ((2 : ℂ)⁻¹ •
        (((fderiv ℝ (fderiv ℝ G) (z, w)).comp (ContinuousLinearMap.inl ℝ V V)).flip (0, v) +
          Complex.I •
            ((fderiv ℝ (fderiv ℝ G) (z, w)).comp (ContinuousLinearMap.inl ℝ V V)).flip
              (0, Complex.I • v))) z := by
  have hDG : DifferentiableAt ℝ (fderiv ℝ G) (z, w) :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hG_diff_eventually : ∀ᶠ z' in 𝓝 z, DifferentiableAt ℝ G (z', w) :=
    ((continuous_id.prodMk continuous_const).continuousAt.eventually
      (hG.eventually (by simp))).mono fun _ hz' ↦ hz'.differentiableAt (by norm_num)
  have hsnd_eq : (fun z' ↦ TauCeti.conjWirtingerDeriv (fun w' ↦ G (z', w')) w v) =ᶠ[𝓝 z]
      fun z' ↦ (2 : ℂ)⁻¹ • (fderiv ℝ G (z', w) (0, v) +
        Complex.I • fderiv ℝ G (z', w) (0, Complex.I • v)) := by
    filter_upwards [hG_diff_eventually] with z' hz'
    have hinr : HasFDerivAt (fun w' : V ↦ (z', w')) (ContinuousLinearMap.inr ℝ V V) w :=
      (hasFDerivAt_const z' w).prodMk (hasFDerivAt_id w)
    have hslice : HasFDerivAt (fun w' ↦ G (z', w'))
        ((fderiv ℝ G (z', w)).comp (ContinuousLinearMap.inr ℝ V V)) w :=
      hz'.hasFDerivAt.comp w hinr
    rw [TauCeti.conjWirtingerDeriv_apply, hslice.fderiv]
    simp
  have hinl : HasFDerivAt (fun z' : V ↦ (z', w)) (ContinuousLinearMap.inl ℝ V V) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const w z)
  have hslice_D : HasFDerivAt (fun z' ↦ fderiv ℝ G (z', w))
      ((fderiv ℝ (fderiv ℝ G) (z, w)).comp (ContinuousLinearMap.inl ℝ V V)) z :=
    hDG.hasFDerivAt.comp z hinl
  have hterm (b : V × V) : HasFDerivAt (fun z' ↦ fderiv ℝ G (z', w) b)
      (((fderiv ℝ (fderiv ℝ G) (z, w)).comp (ContinuousLinearMap.inl ℝ V V)).flip b) z :=
    (hslice_D.clm_apply (hasFDerivAt_const b z)).congr_fderiv (by ext a; simp)
  exact (((hterm (0, v)).add ((hterm (0, Complex.I • v)).const_smul Complex.I)).const_smul
    (2 : ℂ)⁻¹).congr_of_eventuallyEq hsnd_eq

lemma conjWirtingerDeriv_wirtingerDeriv_prod_comm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {G : V × V → ℂ} {z w : V} (hG : ContDiffAt ℝ 2 G (z, w)) (u v : V) :
    TauCeti.conjWirtingerDeriv
        (fun w' ↦ TauCeti.wirtingerDeriv (fun z' ↦ G (z', w')) z u) w v =
      TauCeti.wirtingerDeriv
        (fun z' ↦ TauCeti.conjWirtingerDeriv (fun w' ↦ G (z', w')) w v) z u := by
  have hsymm := hG.isSymmSndFDerivAt (by simp)
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply,
    (hasFDerivAt_wirtingerDeriv_fst hG u).fderiv,
    (hasFDerivAt_conjWirtingerDeriv_snd hG v).fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_add, Pi.smul_apply, Pi.sub_apply,
    Pi.add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.inl_apply,
    hsymm (0, v) (u, 0), hsymm (0, Complex.I • v) (u, 0),
    hsymm (0, v) (Complex.I • u, 0), hsymm (0, Complex.I • v) (Complex.I • u, 0)]
  module

/-- Branch-free Bergman `T`-matrix `T_Ω(z, w)` on `EuclideanSpace ℂ (Fin n)`, whose `(j, k)` entry
is `\bar∂_{w_j} (K_Ω(z, w)⁻¹ ∂_{z_k} K_Ω(z, w))`, representing `\frac{∂²}{∂z_k ∂\overline{w_j}}
\log K_Ω(z, w)` without branch-cut dependence whenever `K_Ω(z, w) ≠ 0`. -/
noncomputable def bergmanTMatrix {n : ℕ} (μ : Measure (EuclideanSpace ℂ (Fin n)))
    (Ω : Set (EuclideanSpace ℂ (Fin n))) (z w : EuclideanSpace ℂ (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦
    TauCeti.conjWirtingerDeriv
      (fun w' ↦ (Complex.bergmanKernel μ Ω z w')⁻¹ *
        TauCeti.wirtingerDeriv (fun z' ↦ Complex.bergmanKernel μ Ω z' w') z
          (EuclideanSpace.single k 1))
      w (EuclideanSpace.single j 1)

lemma bergmanTMatrix_def {n : ℕ} (μ : Measure (EuclideanSpace ℂ (Fin n)))
    (Ω : Set (EuclideanSpace ℂ (Fin n))) (z w : EuclideanSpace ℂ (Fin n)) :
    bergmanTMatrix μ Ω z w =
      Matrix.of fun j k ↦
        TauCeti.conjWirtingerDeriv
          (fun w' ↦ (Complex.bergmanKernel μ Ω z w')⁻¹ *
            TauCeti.wirtingerDeriv (fun z' ↦ Complex.bergmanKernel μ Ω z' w') z
              (EuclideanSpace.single k 1))
          w (EuclideanSpace.single j 1) := by
  rfl

@[simp, grind =] theorem bergmanTMatrix_apply {n : ℕ} (μ : Measure (EuclideanSpace ℂ (Fin n)))
    (Ω : Set (EuclideanSpace ℂ (Fin n))) (z w : EuclideanSpace ℂ (Fin n)) (j k : Fin n) :
    bergmanTMatrix μ Ω z w j k =
      TauCeti.conjWirtingerDeriv
        (fun w' ↦ (Complex.bergmanKernel μ Ω z w')⁻¹ *
          TauCeti.wirtingerDeriv (fun z' ↦ Complex.bergmanKernel μ Ω z' w') z
            (EuclideanSpace.single k 1))
        w (EuclideanSpace.single j 1) := by
  rfl

lemma contDiffAt_bergmanKernel_prod {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) [μ.IsAddHaarMeasure]
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) (hw : w ∈ Ω) {m : ℕ} :
    ContDiffAt ℝ m
      (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
        Complex.bergmanKernel μ Ω p.1 p.2) (z, w) :=
  ((contDiffOn_bergmanKernel_uncurry μ hΩ).contDiffAt
    ((hΩ.prod hΩ).mem_nhds ⟨hz, hw⟩)).of_le (by simp)

lemma differentiableAt_bergmanKernel_snd {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) [μ.IsAddHaarMeasure]
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    DifferentiableAt ℝ (fun w' ↦ Complex.bergmanKernel μ Ω z w') w := by
  have hinr : DifferentiableAt ℝ (fun w' : EuclideanSpace ℂ (Fin n) ↦ (z, w')) w :=
    (differentiableAt_const z).prodMk differentiableAt_id
  exact ((contDiffAt_bergmanKernel_prod μ hΩ hz hw (m := 1)).differentiableAt
    one_ne_zero).comp w hinr

/-- When `Complex.bergmanKernel μ Ω z w ∈ Complex.slitPlane`, the `(j, k)` entry of
`bergmanTMatrix μ Ω z w` equals `\bar∂_{w_j} ∂_{z_k} \log K_Ω(z, w)` formed with the principal
branch `Complex.log`. -/
theorem bergmanTMatrix_apply_eq_log {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) [μ.IsAddHaarMeasure]
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) (hw : w ∈ Ω)
    (hK : Complex.bergmanKernel μ Ω z w ∈ Complex.slitPlane) (j k : Fin n) :
    bergmanTMatrix μ Ω z w j k =
      TauCeti.conjWirtingerDeriv
        (fun w' ↦ TauCeti.wirtingerDeriv
          (fun z' ↦ Complex.log (Complex.bergmanKernel μ Ω z' w')) z
            (EuclideanSpace.single k 1))
        w (EuclideanSpace.single j 1) := by
  rw [bergmanTMatrix_apply]
  have hcont : ContinuousAt (fun w' ↦ Complex.bergmanKernel μ Ω z w') w :=
    (differentiableAt_bergmanKernel_snd μ hΩ hz hw).continuousAt
  have hev : (fun w' ↦ (Complex.bergmanKernel μ Ω z w')⁻¹ *
        TauCeti.wirtingerDeriv (fun z' ↦ Complex.bergmanKernel μ Ω z' w') z
          (EuclideanSpace.single k 1)) =ᶠ[𝓝 w]
      fun w' ↦ TauCeti.wirtingerDeriv
        (fun z' ↦ Complex.log (Complex.bergmanKernel μ Ω z' w')) z
          (EuclideanSpace.single k 1) := by
    filter_upwards [hΩ.mem_nhds hw, hcont.eventually (Complex.isOpen_slitPlane.mem_nhds hK)] with
      w' hw' hslit
    have hd : DifferentiableAt ℂ (fun z' ↦ Complex.bergmanKernel μ Ω z' w') z :=
      (Complex.differentiableOn_bergmanKernel_left hΩ hw').differentiableAt (hΩ.mem_nhds hz)
    have hlog_fd := hd.hasFDerivAt.clog hslit
    rw [(hlog_fd.differentiableAt).wirtingerDeriv_eq_fderiv, hlog_fd.fderiv,
      hd.wirtingerDeriv_eq_fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact hev.conjWirtingerDeriv_eq ▸ rfl

/-- Commuted mixed Wirtinger order `∂_{z_k} \bar∂_{w_j} \log K_Ω(z, w)` for
`bergmanTMatrix μ Ω z w` when `Complex.bergmanKernel μ Ω z w ∈ Complex.slitPlane`. -/
theorem bergmanTMatrix_apply_eq_wirtinger_conjWirtinger_log {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) [μ.IsAddHaarMeasure]
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) (hw : w ∈ Ω)
    (hK : Complex.bergmanKernel μ Ω z w ∈ Complex.slitPlane) (j k : Fin n) :
    bergmanTMatrix μ Ω z w j k =
      TauCeti.wirtingerDeriv
        (fun z' ↦ TauCeti.conjWirtingerDeriv
          (fun w' ↦ Complex.log (Complex.bergmanKernel μ Ω z' w')) w
            (EuclideanSpace.single j 1))
        z (EuclideanSpace.single k 1) := by
  rw [bergmanTMatrix_apply_eq_log μ hΩ hz hw hK j k]
  have hlog_c2 : ContDiffAt ℝ (2 : ℕ)
      (Complex.log ∘ fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
        Complex.bergmanKernel μ Ω p.1 p.2) (z, w) :=
    ((Complex.contDiffAt_log hK (n := (2 : ℕ))).restrict_scalars ℝ).comp (z, w)
      (contDiffAt_bergmanKernel_prod μ hΩ hz hw (m := 2))
  exact conjWirtingerDeriv_wirtingerDeriv_prod_comm hlog_c2
    (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)

/-- Expanded quotient formula for `bergmanTMatrix μ Ω z w j k` at any `(z, w) ∈ Ω ×ˢ Ω` where
`Complex.bergmanKernel μ Ω z w ≠ 0`. -/
theorem bergmanTMatrix_apply_eq_quotient {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) [μ.IsAddHaarMeasure]
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) (hw : w ∈ Ω)
    (hK : Complex.bergmanKernel μ Ω z w ≠ 0) (j k : Fin n) :
    bergmanTMatrix μ Ω z w j k =
      (Complex.bergmanKernel μ Ω z w)⁻¹ *
        TauCeti.conjWirtingerDeriv
          (fun w' ↦ TauCeti.wirtingerDeriv (fun z' ↦ Complex.bergmanKernel μ Ω z' w') z
            (EuclideanSpace.single k 1)) w (EuclideanSpace.single j 1) -
      ((Complex.bergmanKernel μ Ω z w) ^ 2)⁻¹ *
        (TauCeti.conjWirtingerDeriv (fun w' ↦ Complex.bergmanKernel μ Ω z w') w
            (EuclideanSpace.single j 1) *
          TauCeti.wirtingerDeriv (fun z' ↦ Complex.bergmanKernel μ Ω z' w) z
            (EuclideanSpace.single k 1)) := by
  rw [bergmanTMatrix_apply]
  have hd_K : DifferentiableAt ℝ (fun w' ↦ Complex.bergmanKernel μ Ω z w') w :=
    differentiableAt_bergmanKernel_snd μ hΩ hz hw
  have hd_inv : DifferentiableAt ℝ (fun w' ↦ (Complex.bergmanKernel μ Ω z w')⁻¹) w :=
    hd_K.inv hK
  have hd_wirt : DifferentiableAt ℝ
      (fun w' ↦ TauCeti.wirtingerDeriv (fun z' ↦ Complex.bergmanKernel μ Ω z' w') z
        (EuclideanSpace.single k 1)) w :=
    (hasFDerivAt_wirtingerDeriv_fst (contDiffAt_bergmanKernel_prod μ hΩ hz hw (m := 2))
      (EuclideanSpace.single k 1)).differentiableAt
  have h1 := congr($(TauCeti.conjWirtingerDeriv_fun_mul hd_inv hd_wirt)
    (EuclideanSpace.single j 1))
  have h2 := congr($(conjWirtingerDeriv_inv hd_K hK) (EuclideanSpace.single j 1))
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h1 h2
  rw [h1, h2]
  change (Complex.bergmanKernel μ Ω z w)⁻¹ *
      TauCeti.conjWirtingerDeriv
        (fun w' ↦ TauCeti.wirtingerDeriv (fun z' ↦ Complex.bergmanKernel μ Ω z' w') z
          (EuclideanSpace.single k 1)) w (EuclideanSpace.single j 1) +
    TauCeti.wirtingerDeriv (fun z' ↦ Complex.bergmanKernel μ Ω z' w) z
        (EuclideanSpace.single k 1) *
      (-((Complex.bergmanKernel μ Ω z w) ^ 2)⁻¹ *
        TauCeti.conjWirtingerDeriv (fun w' ↦ Complex.bergmanKernel μ Ω z w') w
          (EuclideanSpace.single j 1)) = _
  ring

private lemma contDiffAt_bergmanPotential {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) [μ.IsAddHaarMeasure]
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω)
    (hK : 0 < (Complex.bergmanKernel μ Ω z z).re) :
    ContDiffAt ℝ 2 (Complex.bergmanPotential μ Ω) z := by
  have hev_pot : Complex.bergmanPotential μ Ω =ᶠ[𝓝 z]
      fun y ↦ Real.log (Complex.bergmanKernel μ Ω y y).re :=
    Eventually.of_forall fun y ↦ Complex.bergmanPotential_def μ Ω y
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev_pot
  have hlog : ContDiffAt ℝ (2 : ℕ) Real.log (Complex.bergmanKernel μ Ω z z).re :=
    Real.contDiffAt_log.mpr hK.ne'
  have hre : ContDiffAt ℝ (2 : ℕ)
      (fun y : EuclideanSpace ℂ (Fin n) ↦ (Complex.bergmanKernel μ Ω y y).re) z :=
    ((contDiffOn_re_bergmanKernel_self μ hΩ).contDiffAt (hΩ.mem_nhds hz)).of_le (by simp)
  exact hlog.comp z hre

/-- On the diagonal `w = z` where `0 < (Complex.bergmanKernel μ Ω z z).re`, the `(j, k)` entry of
`bergmanTMatrix μ Ω z z` coincides with `Complex.bergmanMetric μ Ω z` evaluated on the coordinate
basis vectors `EuclideanSpace.single j 1` and `EuclideanSpace.single k 1`. -/
theorem bergmanTMatrix_self_apply_eq_bergmanMetric {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) [μ.IsAddHaarMeasure]
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω)
    (hK : 0 < (Complex.bergmanKernel μ Ω z z).re) (j k : Fin n) :
    bergmanTMatrix μ Ω z z j k =
      Complex.bergmanMetric μ Ω z (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) := by
  let E := EuclideanSpace ℂ (Fin n)
  let ej : E := EuclideanSpace.single j 1
  let ek : E := EuclideanSpace.single k 1
  have hKzz_eq : Complex.bergmanKernel μ Ω z z = ((Complex.bergmanKernel μ Ω z z).re : ℂ) := by
    apply Complex.ext <;> simp
  have hK_slit : Complex.bergmanKernel μ Ω z z ∈ Complex.slitPlane :=
    hKzz_eq ▸ Complex.ofReal_mem_slitPlane.mpr hK
  let L : E × E → ℂ := fun p ↦ Complex.log (Complex.bergmanKernel μ Ω p.1 p.2)
  have hK_cont : ContinuousOn (fun p : E × E ↦ Complex.bergmanKernel μ Ω p.1 p.2) (Ω ×ˢ Ω) :=
    (contDiffOn_bergmanKernel_uncurry μ hΩ).continuousOn
  have hre_cont : ContinuousOn (fun y : E ↦ (Complex.bergmanKernel μ Ω y y).re) Ω :=
    (contDiffOn_re_bergmanKernel_self μ hΩ).continuousOn
  have hU_prod_nhds : (Ω ×ˢ Ω) ∩ (fun p : E × E ↦ Complex.bergmanKernel μ Ω p.1 p.2) ⁻¹'
      Complex.slitPlane ∈ 𝓝 (z, z) :=
    Filter.inter_mem ((hΩ.prod hΩ).mem_nhds ⟨hz, hz⟩)
      ((hK_cont.continuousAt ((hΩ.prod hΩ).mem_nhds ⟨hz, hz⟩)).preimage_mem_nhds
        (Complex.isOpen_slitPlane.mem_nhds hK_slit))
  obtain ⟨r₁, hr₁, hball_prod⟩ := Metric.nhds_basis_ball.mem_iff.mp hU_prod_nhds
  obtain ⟨r₂, hr₂, hball_re⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (Filter.inter_mem (hΩ.mem_nhds hz)
      ((hre_cont.continuousAt (hΩ.mem_nhds hz)).preimage_mem_nhds (isOpen_Ioi.mem_nhds hK)))
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let B : Set E := ball z r
  have hB_open : IsOpen B := isOpen_ball
  have hzB : z ∈ B := mem_ball_self hr
  have hB_Ω : B ⊆ Ω := fun y hy ↦ (hball_re (ball_subset_ball (min_le_right _ _) hy)).1
  have hB_re : ∀ y ∈ B, 0 < (Complex.bergmanKernel μ Ω y y).re := fun y hy ↦
    (hball_re (ball_subset_ball (min_le_right _ _) hy)).2
  have hB_slit : ∀ y₁ ∈ B, ∀ y₂ ∈ B, Complex.bergmanKernel μ Ω y₁ y₂ ∈ Complex.slitPlane := by
    intro y₁ hy₁ y₂ hy₂
    have hp : (y₁, y₂) ∈ ball (z, z) r₁ := by
      rw [← ball_prod_same]
      exact ⟨ball_subset_ball (min_le_left _ _) hy₁, ball_subset_ball (min_le_left _ _) hy₂⟩
    exact (hball_prod hp).2
  have hpot_c2 := contDiffAt_bergmanPotential μ hΩ hz hK
  rw [Complex.bergmanMetric_apply,
    ← TauCeti.wirtingerDeriv_conjWirtingerDeriv_eq_leviForm hpot_c2 ej ek,
    bergmanTMatrix_apply_eq_wirtinger_conjWirtinger_log μ hΩ hz hz hK_slit j k]
  have hd_eq : ∀ y ∈ B, (Complex.bergmanPotential μ Ω y : ℂ) = L (y, y) := fun y hy ↦ by
    have hyy : Complex.bergmanKernel μ Ω y y = ((Complex.bergmanKernel μ Ω y y).re : ℂ) := by
      apply Complex.ext <;> simp
    rw [Complex.bergmanPotential_def, Complex.ofReal_log (hB_re y hy).le]
    dsimp [L]
    exact congrArg Complex.log hyy.symm
  have hL_at : ∀ y₁ ∈ B, ∀ y₂ ∈ B, ∀ m : ℕ, ContDiffAt ℝ m L (y₁, y₂) := fun y₁ hy₁ y₂ hy₂ m ↦ by
    have hlog :=
      (Complex.contDiffAt_log (hB_slit y₁ hy₁ y₂ hy₂) (n := m)).restrict_scalars ℝ
    have hKpair := contDiffAt_bergmanKernel_prod μ hΩ (hB_Ω hy₁) (hB_Ω hy₂) (m := m)
    exact ContDiffAt.comp (y₁, y₂) hlog hKpair
  have hstep1 : ∀ y ∈ B,
      TauCeti.conjWirtingerDeriv (fun ξ ↦ (Complex.bergmanPotential μ Ω ξ : ℂ)) y ej =
        TauCeti.conjWirtingerDeriv (fun w' ↦ L (y, w')) y ej := by
    intro y hy
    have hev_d : (fun ξ ↦ (Complex.bergmanPotential μ Ω ξ : ℂ)) =ᶠ[𝓝 y] fun ξ ↦ L (ξ, ξ) :=
      Filter.eventually_of_mem (hB_open.mem_nhds hy) fun ξ hξ ↦ hd_eq ξ hξ
    rw [hev_d.conjWirtingerDeriv_eq]
    have hL_diff : DifferentiableAt ℝ L (y, y) := (hL_at y hy y hy 1).differentiableAt one_ne_zero
    have hdiag_in : HasFDerivAt (fun ξ : E ↦ (ξ, ξ))
        (ContinuousLinearMap.inl ℝ E E + ContinuousLinearMap.inr ℝ E E) y := by
      refine ((hasFDerivAt_id y).prodMk (hasFDerivAt_id y)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun x ↦ Prod.ext ?_ ?_ <;> simp
    have hdiag_fd : HasFDerivAt (fun ξ ↦ L (ξ, ξ))
        ((fderiv ℝ L (y, y)).comp
          (ContinuousLinearMap.inl ℝ E E + ContinuousLinearMap.inr ℝ E E)) y :=
      HasFDerivAt.comp (f := fun ξ : E ↦ (ξ, ξ)) y hL_diff.hasFDerivAt hdiag_in
    have hfst_fd : HasFDerivAt (fun z' ↦ L (z', y))
        ((fderiv ℝ L (y, y)).comp (ContinuousLinearMap.inl ℝ E E)) y :=
      HasFDerivAt.comp (f := fun z' : E ↦ (z', y)) y hL_diff.hasFDerivAt
        ((hasFDerivAt_id y).prodMk (hasFDerivAt_const y y))
    have hsnd_fd : HasFDerivAt (fun w' ↦ L (y, w'))
        ((fderiv ℝ L (y, y)).comp (ContinuousLinearMap.inr ℝ E E)) y :=
      HasFDerivAt.comp (f := fun w' : E ↦ (y, w')) y hL_diff.hasFDerivAt
        ((hasFDerivAt_const y y).prodMk (hasFDerivAt_id y))
    have hsplit : TauCeti.conjWirtingerDeriv (fun ξ ↦ L (ξ, ξ)) y ej =
        TauCeti.conjWirtingerDeriv (fun z' ↦ L (z', y)) y ej +
          TauCeti.conjWirtingerDeriv (fun w' ↦ L (y, w')) y ej := by
      rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply,
        TauCeti.conjWirtingerDeriv_apply, hdiag_fd.fderiv, hfst_fd.fderiv, hsnd_fd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, add_apply, map_add]
      module
    have hhol_fst : DifferentiableAt ℂ (fun z' ↦ L (z', y)) y :=
      ((Complex.differentiableOn_bergmanKernel_left hΩ (hB_Ω hy)).differentiableAt
        (hΩ.mem_nhds (hB_Ω hy))).clog (hB_slit y hy y hy)
    rw [hsplit, hhol_fst.conjWirtingerDeriv_eq_zero, zero_apply, zero_add]
  let Φ : E × E → ℂ := fun p ↦ TauCeti.conjWirtingerDeriv (fun w' ↦ L (p.1, w')) p.2 ej
  have hΦ_diff : DifferentiableAt ℝ Φ (z, z) := by
    have hΦ_eq : EqOn Φ
        (fun p : E × E ↦ (2 : ℂ)⁻¹ • (fderiv ℝ L p (0, ej) +
          Complex.I • fderiv ℝ L p (0, Complex.I • ej))) (B ×ˢ B) := by
      intro p hp
      have hp_diff : DifferentiableAt ℝ L p :=
        (hL_at p.1 hp.1 p.2 hp.2 1).differentiableAt one_ne_zero
      have hsnd : HasFDerivAt (fun w' ↦ L (p.1, w'))
          ((fderiv ℝ L p).comp (ContinuousLinearMap.inr ℝ E E)) p.2 :=
        HasFDerivAt.comp (f := fun w' : E ↦ (p.1, w')) p.2 hp_diff.hasFDerivAt
          ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
      dsimp [Φ]
      rw [TauCeti.conjWirtingerDeriv_apply, hsnd.fderiv]
      simp
    have hD_c2 : ContDiffAt ℝ 2 (fderiv ℝ L) (z, z) :=
      (hL_at z hzB z hzB 3).fderiv_right (m := 2) (by norm_num)
    have hd1 := (hD_c2.differentiableAt (by norm_num)).clm_apply (differentiableAt_const (0, ej))
    have hd2 := (hD_c2.differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const (0, Complex.I • ej))
    exact ((hd1.add (hd2.const_smul Complex.I)).const_smul (2 : ℂ)⁻¹).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((hB_open.prod hB_open).mem_nhds ⟨hzB, hzB⟩) fun p hp ↦ hΦ_eq hp)
  have hΦ_anti : TauCeti.wirtingerDeriv (fun w' ↦ Φ (z, w')) z ek = 0 := by
    let ψ : E → ℂ := fun w' ↦ (Complex.bergmanKernel μ Ω w' z)⁻¹ *
      fderiv ℂ (fun ξ ↦ Complex.bergmanKernel μ Ω ξ z) w' ej
    have hψ_hol : DifferentiableOn ℂ ψ B := by
      have hk_hol : DifferentiableOn ℂ (fun ξ ↦ Complex.bergmanKernel μ Ω ξ z) Ω :=
        Complex.differentiableOn_bergmanKernel_left hΩ hz
      have hk_c2 : ContDiffOn ℂ ∞ (fun ξ ↦ Complex.bergmanKernel μ Ω ξ z) Ω :=
        hk_hol.contDiffOn_of_finiteDimensional hΩ
      have hfd_hol : DifferentiableOn ℂ
          (fun w' ↦ fderiv ℂ (fun ξ ↦ Complex.bergmanKernel μ Ω ξ z) w' ej) B := fun w' hw' ↦
        ((((hk_c2.contDiffAt (hΩ.mem_nhds (hB_Ω hw'))).fderiv_right (m := 1)
          (by simp)).differentiableAt one_ne_zero).clm_apply
          (differentiableAt_const ej)).differentiableWithinAt
      have hinv_hol : DifferentiableOn ℂ (fun w' ↦ (Complex.bergmanKernel μ Ω w' z)⁻¹) B :=
        fun w' hw' ↦ ((hk_hol.differentiableAt (hΩ.mem_nhds (hB_Ω hw'))).inv
          (Complex.slitPlane_ne_zero (hB_slit w' hw' z hzB))).differentiableWithinAt
      exact hinv_hol.mul hfd_hol
    have hΦ_eq_conj : ∀ w' ∈ B, Φ (z, w') = conj (ψ w') := by
      intro w' hw'
      dsimp [Φ, L]
      have hl_eq : ∀ ξ ∈ B, Complex.log (Complex.bergmanKernel μ Ω z ξ) =
          conj (Complex.log (Complex.bergmanKernel μ Ω ξ z)) := fun ξ hξ ↦ by
        rw [Complex.bergmanKernel_conj_symm μ Ω ξ z,
          Complex.log_conj _ (Complex.slitPlane_arg_ne_pi (hB_slit ξ hξ z hzB))]
      have hev_l : (fun ξ ↦ Complex.log (Complex.bergmanKernel μ Ω z ξ)) =ᶠ[𝓝 w']
          fun ξ ↦ conj (Complex.log (Complex.bergmanKernel μ Ω ξ z)) :=
        Filter.eventually_of_mem (hB_open.mem_nhds hw') fun ξ hξ ↦ hl_eq ξ hξ
      have hk_at : DifferentiableAt ℂ (fun ξ ↦ Complex.bergmanKernel μ Ω ξ z) w' :=
        (Complex.differentiableOn_bergmanKernel_left hΩ hz).differentiableAt
          (hΩ.mem_nhds (hB_Ω hw'))
      have hlog_fd := hk_at.hasFDerivAt.clog (hB_slit w' hw' z hzB)
      rw [hev_l.conjWirtingerDeriv_eq,
        conjWirtingerDeriv_conj_of_differentiableAt hlog_fd.differentiableAt ej,
        hlog_fd.fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hev_Φ : (fun w' ↦ Φ (z, w')) =ᶠ[𝓝 z] fun w' ↦ conj (ψ w') :=
      Filter.eventually_of_mem (hB_open.mem_nhds hzB) fun w' hw' ↦ hΦ_eq_conj w' hw'
    rw [hev_Φ.wirtingerDeriv_eq]
    exact wirtingerDeriv_conj_of_differentiableAt
      (hψ_hol.differentiableAt (hB_open.mem_nhds hzB)) ek
  have hev_step1 : (fun y ↦ TauCeti.conjWirtingerDeriv
        (fun ξ ↦ (Complex.bergmanPotential μ Ω ξ : ℂ)) y ej) =ᶠ[𝓝 z] fun y ↦ Φ (y, y) :=
    Filter.eventually_of_mem (hB_open.mem_nhds hzB) fun y hy ↦ hstep1 y hy
  rw [hev_step1.wirtingerDeriv_eq]
  have hdiag_z_in : HasFDerivAt (fun y : E ↦ (y, y))
      (ContinuousLinearMap.inl ℝ E E + ContinuousLinearMap.inr ℝ E E) z := by
    refine ((hasFDerivAt_id z).prodMk (hasFDerivAt_id z)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun x ↦ Prod.ext ?_ ?_
    · change (x, x).1 = (x, (0 : E)).1 + ((0 : E), x).1
      simp
    · change (x, x).2 = (x, (0 : E)).2 + ((0 : E), x).2
      simp
  have hΦ_diag : HasFDerivAt (fun y ↦ Φ (y, y))
      ((fderiv ℝ Φ (z, z)).comp
        (ContinuousLinearMap.inl ℝ E E + ContinuousLinearMap.inr ℝ E E)) z :=
    HasFDerivAt.comp (f := fun y : E ↦ (y, y)) z hΦ_diff.hasFDerivAt hdiag_z_in
  have hΦ_fst : HasFDerivAt (fun z' ↦ Φ (z', z))
      ((fderiv ℝ Φ (z, z)).comp (ContinuousLinearMap.inl ℝ E E)) z :=
    HasFDerivAt.comp (f := fun z' : E ↦ (z', z)) z hΦ_diff.hasFDerivAt
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const z z))
  have hΦ_snd : HasFDerivAt (fun w' ↦ Φ (z, w'))
      ((fderiv ℝ Φ (z, z)).comp (ContinuousLinearMap.inr ℝ E E)) z :=
    HasFDerivAt.comp (f := fun w' : E ↦ (z, w')) z hΦ_diff.hasFDerivAt
      ((hasFDerivAt_const z z).prodMk (hasFDerivAt_id z))
  have hΦ_split : TauCeti.wirtingerDeriv (fun y ↦ Φ (y, y)) z ek =
      TauCeti.wirtingerDeriv (fun z' ↦ Φ (z', z)) z ek +
        TauCeti.wirtingerDeriv (fun w' ↦ Φ (z, w')) z ek := by
    rw [TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply,
      TauCeti.wirtingerDeriv_apply, hΦ_diag.fderiv, hΦ_fst.fderiv, hΦ_snd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, add_apply, map_add]
    module
  rw [hΦ_split, hΦ_anti, add_zero]

/-- On the diagonal `w = z`, `bergmanTMatrix μ Ω z z` is always a Hermitian matrix. -/
theorem isHermitian_bergmanTMatrix_self {n : ℕ} (μ : Measure (EuclideanSpace ℂ (Fin n)))
    (Ω : Set (EuclideanSpace ℂ (Fin n))) (z : EuclideanSpace ℂ (Fin n)) :
    (bergmanTMatrix μ Ω z z).IsHermitian := by
  by_cases hcond : IsOpen Ω ∧ μ.IsAddHaarMeasure ∧ z ∈ Ω
  · rcases hcond with ⟨hΩ, hm, hz⟩
    by_cases hK : 0 < (Complex.bergmanKernel μ Ω z z).re
    · have hpot_c2 := contDiffAt_bergmanPotential μ hΩ hz hK
      ext j k
      simp only [conjTranspose_apply,
        bergmanTMatrix_self_apply_eq_bergmanMetric μ hΩ hz hK, Complex.bergmanMetric_apply]
      exact (TauCeti.isSymm_leviForm hpot_c2).eq
        (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)
    · have hre_zero : (Complex.bergmanKernel μ Ω z z).re = 0 :=
        le_antisymm (not_lt.mp hK) (Complex.re_bergmanKernel_self_nonneg μ Ω z)
      have : Fact (IsOpen Ω) := ⟨hΩ⟩
      let rz := (InnerProductSpace.toDual ℂ (Complex.bergmanSpace μ Ω)).symm
        (Complex.bergmanEvalCLM μ hΩ z)
      have hK_inner : ∀ w ∈ Ω, Complex.bergmanKernel μ Ω z w =
          inner ℂ rz ((InnerProductSpace.toDual ℂ (Complex.bergmanSpace μ Ω)).symm
            (Complex.bergmanEvalCLM μ hΩ w)) := by
        intro w hw
        have hc : IsOpen Ω ∧ μ.IsAddHaarMeasure ∧ z ∈ Ω ∧ w ∈ Ω := ⟨hΩ, hm, hz, hw⟩
        rw [Complex.bergmanKernel_def]
        split_ifs with hc'
        · rw [← Complex.bergmanEvalCLM_apply_of_mem μ hΩ hz, InnerProductSpace.toDual_symm_apply]
        · exact (hc' hc).elim
      have hrz_zero : rz = 0 := by
        have hsq : ‖rz‖ ^ 2 = 0 := by
          rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_eq_complex_re, ← hK_inner z hz, hre_zero]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have hK_zero : ∀ w', Complex.bergmanKernel μ Ω z w' = 0 := fun w' ↦ by
        by_cases hw' : w' ∈ Ω
        · rw [hK_inner w' hw', hrz_zero, inner_zero_left]
        · exact Complex.bergmanKernel_of_notMem_right μ z hw'
      have hT_zero : bergmanTMatrix μ Ω z z = 0 := by
        ext j k
        simp [bergmanTMatrix_apply, hK_zero]
      rw [hT_zero]
      exact isHermitian_zero
  · have hK_zero : ∀ w', Complex.bergmanKernel μ Ω z w' = 0 := fun w' ↦ by
      have hc : ¬(IsOpen Ω ∧ μ.IsAddHaarMeasure ∧ z ∈ Ω ∧ w' ∈ Ω) :=
        fun ⟨h1, h2, h3, _⟩ ↦ hcond ⟨h1, h2, h3⟩
      rw [Complex.bergmanKernel_def]
      split_ifs with hc'
      · exact (hc hc').elim
      · rfl
    have hT_zero : bergmanTMatrix μ Ω z z = 0 := by
      ext j k
      simp [bergmanTMatrix_apply, hK_zero]
    rw [hT_zero]
    exact isHermitian_zero

/-- The determinant of the Hermitian matrix `bergmanTMatrix μ Ω z z` has vanishing imaginary
part. -/
@[simp] theorem im_det_bergmanTMatrix_self {n : ℕ} (μ : Measure (EuclideanSpace ℂ (Fin n)))
    (Ω : Set (EuclideanSpace ℂ (Fin n))) (z : EuclideanSpace ℂ (Fin n)) :
    (bergmanTMatrix μ Ω z z).det.im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  calc conj (bergmanTMatrix μ Ω z z).det
      = (bergmanTMatrix μ Ω z z)ᴴ.det := (Matrix.det_conjTranspose _).symm
    _ = (bergmanTMatrix μ Ω z z).det := by rw [(isHermitian_bergmanTMatrix_self μ Ω z).eq]

/-- Scalar Bergman biholomorphic invariant `B_Ω(z) = \mathrm{det}\, T_Ω(z, z) / K_Ω(z, z)` on
`EuclideanSpace ℂ (Fin n)`, taking real values via the real parts of the Hermitian determinant and
diagonal Bergman kernel. -/
noncomputable def bergmanInvariantB {n : ℕ} (μ : Measure (EuclideanSpace ℂ (Fin n)))
    (Ω : Set (EuclideanSpace ℂ (Fin n))) (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (bergmanTMatrix μ Ω z z).det.re / (Complex.bergmanKernel μ Ω z z).re

lemma bergmanInvariantB_def {n : ℕ} (μ : Measure (EuclideanSpace ℂ (Fin n)))
    (Ω : Set (EuclideanSpace ℂ (Fin n))) (z : EuclideanSpace ℂ (Fin n)) :
    bergmanInvariantB μ Ω z =
      (bergmanTMatrix μ Ω z z).det.re / (Complex.bergmanKernel μ Ω z z).re := by
  rfl

/-- Coerced to `ℂ`, `bergmanInvariantB μ Ω z` equals the complex quotient
`(bergmanTMatrix μ Ω z z).det / Complex.bergmanKernel μ Ω z z`. -/
theorem ofReal_bergmanInvariantB {n : ℕ} (μ : Measure (EuclideanSpace ℂ (Fin n)))
    (Ω : Set (EuclideanSpace ℂ (Fin n))) (z : EuclideanSpace ℂ (Fin n)) :
    ((bergmanInvariantB μ Ω z : ℝ) : ℂ) =
      (bergmanTMatrix μ Ω z z).det / Complex.bergmanKernel μ Ω z z := by
  have hT : (((bergmanTMatrix μ Ω z z).det.re : ℝ) : ℂ) = (bergmanTMatrix μ Ω z z).det := by
    apply Complex.ext <;> simp
  have hK : (((Complex.bergmanKernel μ Ω z z).re : ℝ) : ℂ) = Complex.bergmanKernel μ Ω z z := by
    apply Complex.ext <;> simp
  rw [bergmanInvariantB_def, Complex.ofReal_div, hT, hK]

end Papers.arxiv_2602_13732
