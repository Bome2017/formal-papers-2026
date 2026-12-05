module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Lu, Zeyu Bian, Kaiyue Wen, Beining Wu,
   Siyu Chen, Tianhao Wang, Zhiyuan Li, "Towards Understanding Momentum Acceleration in
   River-Valley Loss Landscape", arXiv:2609.30957 (v1), https://arxiv.org/abs/2609.30957.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30957.Defs
public import PaperLib.Analysis.ODE.AutonomousFlow

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Analysis.Calculus.FDeriv.MixedPartial
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# River-Valley Projection Flow and Spinning Estimates

This module constructs and analyzes the river projection ODE flow $\phi(w, t)$ and limiting river
projection $\Phi(w) = \lim_{t \to +\infty} \phi(w, t)$ for arXiv:2609.30957v1:

- Spectral lower and upper bounds for the Hessian $\nabla^2 L(w)$ restricted to the sharp
  subspace (`sharpProj_inner_hessianOp_ge`, `norm_hessianOp_sharpProj_le`).
- Projection spinning bounds `lem_river_spinning` (`tex/appendix/technical.tex:383-393`).
- Global existence, exponential decay of sharp gradients, convergence onto $\mathcal{M}$, and
  distance bounds `lem_existence_of_projection_1_2_3` (`tex/appendix/technical.tex:355-374`).
- Differentiability of $\Phi$ (`differentiableAt_riverProj`,
  `tex/appendix/technical.tex:373`) and the $5\kappa\Vert u \Vert_2$ Jacobian approximation
  `norm_fderiv_riverProj_sub_flatProj_le`.
-/

public section

namespace Papers.arxiv_2609_30957

open Filter Function Manifold Metric Set TopologicalSpace
open scoped ContDiff Manifold NNReal RealInnerProductSpace Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Parameter Bounds and Hessian Spectral Estimates -/

section HessianBounds

theorem RiverValleyLandscape.κ_le_inv_200_pow_32 {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) : R.κ ≤ (200 : ℝ)⁻¹ ^ 32 := by
  obtain ⟨_, hgmax, _⟩ := R.pos_of_mem_U hw; have hpow : R.κ ^ (1 / 32 : ℝ) ≤ (200 : ℝ)⁻¹ :=
    le_of_mul_le_mul_right (by linarith [R.item2_scales.2.2.1, R.item2_scales.2.2.2]) hgmax
  have hlhs : (R.κ ^ (1 / 32 : ℝ)) ^ 32 = R.κ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul R.κ_nonneg]; norm_num
  simpa only [hlhs] using pow_le_pow_left₀ (Real.rpow_nonneg R.κ_nonneg _) hpow 32

theorem RiverValleyLandscape.γ_flat_le_γ_max {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) : R.γ_flat ≤ R.γ_max := by
  have hhalf : R.κ ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one R.κ_nonneg (R.κ_le_one hw) (by norm_num)
  linarith [R.item2_scales.2.1, mul_le_mul_of_nonneg_right hhalf R.γ_max_nonneg]

private lemma fin_le_sub_two_of_ne {d : ℕ} (hd : 2 ≤ d) (i : Fin d)
    (hi : i ≠ ⟨d - 1, by omega⟩) : i ≤ ⟨d - 2, by omega⟩ := by
  have hne : (i : ℕ) ≠ d - 1 := fun h ↦ hi (Fin.ext h)
  change (i : ℕ) ≤ d - 2; have := i.isLt; omega

private lemma v_d_inner_eigenvector_eq_zero {d : ℕ} (R : RiverValleyLandscape d)
    {w : Euc d} (hw : w ∈ R.U) (i : Fin d) (hi : i ≠ ⟨d - 1, by have := R.hd; omega⟩) :
    ⟪((hessianOp_isSymmetric R.L_contDiff_two w).eigenvectorBasis
        finrank_euclideanSpace_fin) i, R.v_d w⟫ = 0 := by
  have hT := hessianOp_isSymmetric R.L_contDiff_two w
  set hn : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  set b := hT.eigenvectorBasis hn; set lam := hT.eigenvalues hn
  set m : Fin d := ⟨d - 1, by have := R.hd; omega⟩
  have hmul : lam i * ⟪b i, R.v_d w⟫ = lam m * ⟪b i, R.v_d w⟫ := by
    have hv_eig : hessianOp R.L w (R.v_d w) = lam m • R.v_d w := by
      simpa only [hessianEigenvalue_def] using R.v_d_eig w hw
    have hs := hT (b i) (R.v_d w); change ⟪(hessianOp R.L w : Euc d →ₗ[ℝ] _) (b i), R.v_d w⟫ =
      ⟪b i, hessianOp R.L w (R.v_d w)⟫ at hs
    rwa [hT.apply_eigenvectorBasis hn i, hv_eig, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real] at hs
  have hle_i := hT.eigenvalues_antitone hn (fin_le_sub_two_of_ne R.hd i hi)
  have heigs := R.item2_eigs w hw; simp only [hessianEigenvalue_def] at heigs
  exact (mul_eq_zero.mp (by linarith : (lam i - lam m) * ⟪b i, R.v_d w⟫ = 0)).resolve_left
    (by linarith [(abs_lt.mp heigs.2.2).2, heigs.2.1, R.γ_pos, R.γ_flat_nonneg])

private lemma inner_eigenvector_last_eq_zero_of_perp {d : ℕ} (R : RiverValleyLandscape d)
    {w x : Euc d} (hw : w ∈ R.U) (hx : ⟪R.v_d w, x⟫ = 0) :
    ⟪((hessianOp_isSymmetric R.L_contDiff_two w).eigenvectorBasis
        finrank_euclideanSpace_fin) ⟨d - 1, by have := R.hd; omega⟩, x⟫ = 0 := by
  classical
  have hT := hessianOp_isSymmetric R.L_contDiff_two w
  set b := hT.eigenvectorBasis finrank_euclideanSpace_fin
  set m : Fin d := ⟨d - 1, by have := R.hd; omega⟩
  have hv_single : R.v_d w = ⟪b m, R.v_d w⟫ • b m := by
    nth_rw 1 [(b.sum_repr (R.v_d w)).symm]; rw [Finset.sum_eq_single m (fun i _ hi ↦ by
        rw [b.repr_apply_apply, v_d_inner_eigenvector_eq_zero R hw i hi, zero_smul])
      (fun hm ↦ absurd (Finset.mem_univ m) hm), b.repr_apply_apply]
  have hcoef_ne : ⟪b m, R.v_d w⟫ ≠ 0 := fun h0 ↦ by
    have hv0 : R.v_d w = 0 := by rw [hv_single, h0, zero_smul]
    linarith [R.v_d_unit w hw, show ‖R.v_d w‖ = 0 by rw [hv0, norm_zero]]
  rw [hv_single, inner_smul_left, RCLike.conj_to_real] at hx
  exact (mul_eq_zero.mp hx).resolve_left hcoef_ne

private lemma inner_v_d_sharpProj {d : ℕ} (R : RiverValleyLandscape d)
    {w : Euc d} (hw : w ∈ R.U) (u : Euc d) : ⟪R.v_d w, sharpProj R.v_d w u⟫ = 0 := by
  have hvu := R.v_d_unit w hw
  have hnorm := congrArg norm ((DFunLike.congr_fun (flatProj_comp_sharpProj R.v_d w) u).symm.trans
    (flatProj_apply_of_norm_eq_one hvu _))
  simp only [zero_apply, norm_zero, norm_smul, hvu, mul_one, Real.norm_eq_abs] at hnorm
  exact abs_eq_zero.mp hnorm.symm

theorem RiverValleyLandscape.sharpProj_inner_hessianOp_ge {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) (u : EuclideanSpace ℝ (Fin d)) :
    (R.γ + 4 * R.γ_flat) * ‖sharpProj R.v_d w u‖ ^ 2 ≤
      ⟪sharpProj R.v_d w u, hessianOp R.L w (sharpProj R.v_d w u)⟫ := by
  have hT := hessianOp_isSymmetric R.L_contDiff_two w
  set hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  let b := hT.eigenvectorBasis hn; let x := sharpProj R.v_d w u
  let m : Fin d := ⟨d - 1, by have := R.hd; omega⟩
  have hxm : b.repr x m = 0 := (b.repr_apply_apply x m).trans
    (inner_eigenvector_last_eq_zero_of_perp R hw (inner_v_d_sharpProj R hw u))
  rw [real_inner_comm]; change (R.γ + 4 * R.γ_flat) * ‖x‖ ^ 2 ≤
    RCLike.re ⟪(hessianOp R.L w : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) x, x⟫
  rw [hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn x,
    show ‖x‖ ^ 2 = ∑ i : Fin d, ‖b.repr x i‖ ^ 2 by
      symm; simp_rw [OrthonormalBasis.repr_apply_apply]; exact b.sum_sq_norm_inner_right x,
    Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases him : i = m
  · subst him; dsimp only [b] at *; simp [hxm]
  · have heigs := (R.item2_eigs w hw).2.1.le; rw [hessianEigenvalue_def] at heigs
    exact mul_le_mul_of_nonneg_right
      (heigs.trans (hT.eigenvalues_antitone hn (fin_le_sub_two_of_ne R.hd i him))) (sq_nonneg _)

theorem RiverValleyLandscape.norm_hessianOp_apply_le {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) (x : EuclideanSpace ℝ (Fin d)) :
    ‖hessianOp R.L w x‖ ≤ R.γ_max * ‖x‖ := by
  have hT := hessianOp_isSymmetric R.L_contDiff_two w
  set hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  set b := hT.eigenvectorBasis hn; set lam := hT.eigenvalues hn
  have hsq := LinearMap.sq_norm_apply_eq_sum_of_eigenbasis
    (hessianOp R.L w : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) b (hT.apply_eigenvectorBasis hn) x
  change ‖hessianOp R.L w x‖ ^ 2 = ∑ i : Fin d, ‖lam i‖ ^ 2 * ‖b.repr x i‖ ^ 2 at hsq
  have heigs := R.item2_eigs w hw; simp only [hessianEigenvalue_def] at heigs
  have hgflat_le := R.γ_flat_le_γ_max hw
  have hlam_bd : ∀ i : Fin d, ‖lam i‖ ^ 2 ≤ R.γ_max ^ 2 := fun i ↦ by
    have hupper := (hT.eigenvalues_antitone hn (Fin.mk_le_of_le_val (Nat.zero_le i.1) :
      ⟨0, by have := R.hd; omega⟩ ≤ i)).trans heigs.1
    have h1 := hT.eigenvalues_antitone hn (Fin.mk_le_of_le_val (Nat.le_pred_of_lt i.isLt) :
      i ≤ ⟨d - 1, by have := R.hd; omega⟩)
    rw [Real.norm_eq_abs, sq_abs]; exact sq_le_sq' (by linarith [(abs_lt.mp heigs.2.2).1]) hupper
  refine le_of_sq_le_sq ?_ (mul_nonneg R.γ_max_nonneg (norm_nonneg x))
  rw [hsq, mul_pow, show ‖x‖ ^ 2 = ∑ i : Fin d, ‖b.repr x i‖ ^ 2 by
    symm; simp_rw [OrthonormalBasis.repr_apply_apply]; exact b.sum_sq_norm_inner_right x,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hlam_bd i) (sq_nonneg _)

theorem RiverValleyLandscape.norm_hessianOp_le {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) : ‖hessianOp R.L w‖ ≤ R.γ_max :=
  ContinuousLinearMap.opNorm_le_bound _ R.γ_max_nonneg (R.norm_hessianOp_apply_le hw)

theorem RiverValleyLandscape.norm_hessianOp_sharpProj_le {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) (u : EuclideanSpace ℝ (Fin d)) :
    ‖hessianOp R.L w (sharpProj R.v_d w u)‖ ≤ R.γ_max * ‖sharpProj R.v_d w u‖ :=
  R.norm_hessianOp_apply_le hw (sharpProj R.v_d w u)

end HessianBounds

/-! ### 2. Spinning Derivatives of Projections (`lem: river spinning`) -/

section Spinning

private noncomputable def rankOneProjCLM (d : ℕ) : Euc d →L[ℝ] Euc d →L[ℝ] (Euc d →L[ℝ] Euc d) :=
  (ContinuousLinearMap.smulRightL ℝ (Euc d) (Euc d)).comp (innerSL ℝ)

@[simp] private lemma rankOneProjCLM_apply (d : ℕ) (z₁ z₂ u : Euc d) :
    rankOneProjCLM d z₁ z₂ u = ⟪z₁, u⟫ • z₂ := rfl

theorem RiverValleyLandscape.contDiffOn_flatProj {d : ℕ} (R : RiverValleyLandscape d) :
    ContDiffOn ℝ 1 (flatProj R.v_d) R.U := by
  refine (((rankOneProjCLM d).contDiff.comp_contDiffOn R.v_d_smooth).clm_apply
    R.v_d_smooth).congr fun y hy ↦ ContinuousLinearMap.ext fun u ↦ ?_
  rw [flatProj_apply_of_norm_eq_one (R.v_d_unit y hy) u]; rfl

theorem RiverValleyLandscape.contDiffOn_sharpProj {d : ℕ} (R : RiverValleyLandscape d) :
    ContDiffOn ℝ 1 (sharpProj R.v_d) R.U :=
  (contDiffOn_const.sub R.contDiffOn_flatProj).congr fun y _ ↦ sharpProj_eq_id_sub R.v_d y

theorem RiverValleyLandscape.differentiableAt_flatProj {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) : DifferentiableAt ℝ (flatProj R.v_d) w :=
  (R.contDiffOn_flatProj.differentiableOn one_ne_zero).differentiableAt (R.U_open.mem_nhds hw)

theorem RiverValleyLandscape.differentiableAt_sharpProj {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) : DifferentiableAt ℝ (sharpProj R.v_d) w :=
  (R.contDiffOn_sharpProj.differentiableOn one_ne_zero).differentiableAt (R.U_open.mem_nhds hw)

theorem RiverValleyLandscape.inner_v_d_fderiv_v_d {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) (h : EuclideanSpace ℝ (Fin d)) :
    ⟪R.v_d w, fderiv ℝ R.v_d w h⟫ = 0 := by
  have hdiff : DifferentiableAt ℝ R.v_d w :=
    (R.v_d_smooth.differentiableOn one_ne_zero).differentiableAt (R.U_open.mem_nhds hw)
  have hev : (fun y ↦ ⟪R.v_d y, R.v_d y⟫) =ᶠ[𝓝 w] fun _ ↦ (1 : ℝ) := by
    filter_upwards [R.U_open.mem_nhds hw] with y hy
    rw [real_inner_self_eq_norm_sq, R.v_d_unit y hy, one_pow]
  have hf := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L h)
    (hev.fderiv_eq.trans (hasFDerivAt_const (1 : ℝ) w).fderiv)
  rw [fderiv_inner_apply ℝ hdiff hdiff h] at hf; simp only [zero_apply] at hf
  linarith [real_inner_comm (R.v_d w) (fderiv ℝ R.v_d w h)]

private lemma fderiv_flatProj_apply {d : ℕ} (R : RiverValleyLandscape d)
    {w : Euc d} (hw : w ∈ R.U) (h u : Euc d) : fderiv ℝ (flatProj R.v_d) w h u =
      ⟪R.v_d w, u⟫ • fderiv ℝ R.v_d w h + ⟪fderiv ℝ R.v_d w h, u⟫ • R.v_d w := by
  have hdiff : DifferentiableAt ℝ R.v_d w :=
    (R.v_d_smooth.differentiableOn one_ne_zero).differentiableAt (R.U_open.mem_nhds hw)
  have hev : flatProj R.v_d =ᶠ[𝓝 w] fun y ↦ rankOneProjCLM d (R.v_d y) (R.v_d y) := by
    filter_upwards [R.U_open.mem_nhds hw] with y hy
    exact ContinuousLinearMap.ext fun v ↦ flatProj_apply_of_norm_eq_one (R.v_d_unit y hy) v
  have hf := (((rankOneProjCLM d).hasFDerivAt.comp w hdiff.hasFDerivAt).clm_apply
    hdiff.hasFDerivAt).congr_of_eventuallyEq hev
  rw [hf.fderiv]; simp only [add_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.flip_apply, rankOneProjCLM_apply]

private lemma bessel_two_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₁ e₂ : E} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) (u : E) :
    ⟪e₁, u⟫ ^ 2 + ⟪e₂, u⟫ ^ 2 ≤ ‖u‖ ^ 2 := by
  set p := ⟪e₁, u⟫ • e₁ + ⟪e₂, u⟫ • e₂; have hp_norm : ‖p‖ ^ 2 = ⟪e₁, u⟫ ^ 2 + ⟪e₂, u⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]; simp only [p, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq, h1, h2,
      one_pow, mul_one, h12, show ⟪e₂, e₁⟫ = 0 by rw [real_inner_comm, h12], mul_zero, zero_add]
    ring
  have hnonneg : 0 ≤ ‖u - p‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, real_inner_comm, show ⟪p, u⟫ = ‖p‖ ^ 2 by
    simp only [p, hp_norm, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring,
    hp_norm] at hnonneg; linarith

theorem RiverValleyLandscape.norm_fderiv_flatProj_le {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) :
    ‖fderiv ℝ (flatProj R.v_d) w‖ ≤ R.κ * R.γ / (2 * R.g_max) := by
  have hrhs_nn : 0 ≤ R.κ * R.γ / (2 * R.g_max) :=
    div_nonneg (mul_nonneg R.κ_nonneg R.γ_pos.le) (by linarith [R.g_max_pos])
  refine ContinuousLinearMap.opNorm_le_bound _ hrhs_nn fun h ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hrhs_nn (norm_nonneg h)) fun u ↦ ?_
  set dh := fderiv ℝ R.v_d w h
  have hvu := R.v_d_unit w hw; have hperp := R.inner_v_d_fderiv_v_d hw h
  have hsq_add : ‖fderiv ℝ (flatProj R.v_d) w h u‖ ^ 2 =
      ⟪R.v_d w, u⟫ ^ 2 * ‖dh‖ ^ 2 + ⟪dh, u⟫ ^ 2 := by
    rw [fderiv_flatProj_apply R hw h u, norm_add_sq_real, show ⟪⟪R.v_d w, u⟫ • dh,
      ⟪dh, u⟫ • R.v_d w⟫ = 0 by simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        show ⟪dh, R.v_d w⟫ = 0 by rw [real_inner_comm]; exact hperp, mul_zero],
      mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, sq_abs, hvu, one_pow, mul_one]
  have hsq : ‖fderiv ℝ (flatProj R.v_d) w h u‖ ^ 2 ≤ (‖dh‖ * ‖u‖) ^ 2 := by
    rw [hsq_add]; by_cases hdh : dh = 0
    · simp [hdh]
    · have hne : ‖dh‖ ≠ 0 := norm_ne_zero_iff.mpr hdh
      have hmul := mul_le_mul_of_nonneg_left (bessel_two_orthonormal hvu (norm_smul_inv_norm hdh)
        (by rw [inner_smul_right, hperp, mul_zero]) u) (sq_nonneg ‖dh‖)
      change ‖dh‖ ^ 2 * (⟪R.v_d w, u⟫ ^ 2 + ⟪‖dh‖⁻¹ • dh, u⟫ ^ 2) ≤ ‖dh‖ ^ 2 * ‖u‖ ^ 2 at hmul
      have hid : ‖dh‖ ^ 2 * (⟪R.v_d w, u⟫ ^ 2 + ⟪‖dh‖⁻¹ • dh, u⟫ ^ 2) =
          ⟪R.v_d w, u⟫ ^ 2 * ‖dh‖ ^ 2 + ⟪dh, u⟫ ^ 2 := by
        rw [inner_smul_left, RCLike.conj_to_real]; field_simp [hne]
      linarith [show ‖dh‖ ^ 2 * ‖u‖ ^ 2 = (‖dh‖ * ‖u‖) ^ 2 by ring]
  exact (le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
    (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ h).trans
      (mul_le_mul_of_nonneg_right (R.item3_spin w hw).1 (norm_nonneg h))) (norm_nonneg u))

private lemma fderiv_sharpProj_eq_neg {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) :
    fderiv ℝ (sharpProj R.v_d) w = -(fderiv ℝ (flatProj R.v_d) w) := by
  rw [show sharpProj R.v_d = fun y ↦ ContinuousLinearMap.id ℝ _ - flatProj R.v_d y from
    funext (sharpProj_eq_id_sub R.v_d)]
  exact (((hasFDerivAt_const _ w).sub (R.differentiableAt_flatProj hw).hasFDerivAt).congr_fderiv
    (by simp)).fderiv

theorem RiverValleyLandscape.norm_fderiv_sharpProj_le {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) :
    ‖fderiv ℝ (sharpProj R.v_d) w‖ ≤ R.κ * R.γ / (2 * R.g_max) := by
  rw [fderiv_sharpProj_eq_neg R hw, norm_neg]; exact R.norm_fderiv_flatProj_le hw

theorem lem_river_spinning {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) (v : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (sharpProj R.v_d) w v‖ ≤ (R.γ * R.κ / R.g_max) * ‖v‖ ∧
      ‖fderiv ℝ (flatProj R.v_d) w v‖ ≤ (R.γ * R.κ / R.g_max) * ‖v‖ := by
  have hhalf : R.κ * R.γ / (2 * R.g_max) ≤ R.γ * R.κ / R.g_max :=
    (show R.κ * R.γ / (2 * R.g_max) = (R.γ * R.κ / R.g_max) / 2 by ring).trans_le
      (half_le_self (div_nonneg (mul_nonneg R.γ_pos.le R.κ_nonneg) R.g_max_pos.le))
  have hf : ‖fderiv ℝ (flatProj R.v_d) w v‖ ≤ (R.γ * R.κ / R.g_max) * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right ((R.norm_fderiv_flatProj_le hw).trans hhalf) (norm_nonneg v))
  refine ⟨?_, hf⟩; rw [fderiv_sharpProj_eq_neg R hw, neg_apply, norm_neg]; exact hf

end Spinning

/-! ### 3. Projection ODE Flow `projFlow` and Limit `riverProj` -/

section ProjectionFlow

/-- Projection ODE vector field $w \mapsto -\mathbf{P}_{\mathrm{s}}(w)\nabla L(w)$ on
$\mathcal{U}$. -/
noncomputable def projVecField {d : ℕ} (R : RiverValleyLandscape d)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -sharpProj R.v_d w (gradient R.L w)

theorem projVecField_def {d : ℕ} (R : RiverValleyLandscape d) (w : EuclideanSpace ℝ (Fin d)) :
    projVecField R w = -sharpProj R.v_d w (gradient R.L w) := by rfl

private lemma gradient_contDiff_two {d : ℕ} (R : RiverValleyLandscape d) :
    ContDiff ℝ 2 (gradient R.L) :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv
    |>.toContinuousLinearMap.contDiff).comp
    (contDiff_succ_iff_fderiv.mp (R.L_contDiff_three : ContDiff ℝ ((2 : ℕ) + 1) R.L)).2.2

private lemma hasFDerivAt_gradient {d : ℕ} (R : RiverValleyLandscape d)
    (w : EuclideanSpace ℝ (Fin d)) : HasFDerivAt (gradient R.L) (hessianOp R.L w) w := by
  rw [hessianOp_def]; exact ((gradient_contDiff_two R).differentiable (by norm_num) w).hasFDerivAt

theorem projVecField_contDiffOn {d : ℕ} (R : RiverValleyLandscape d) :
    ContDiffOn ℝ 1 (projVecField R) R.U :=
  (R.contDiffOn_sharpProj.clm_apply ((gradient_contDiff_two R).of_le (by norm_num)).contDiffOn).neg

private noncomputable def projOpenVecField {d : ℕ} (R : RiverValleyLandscape d)
    (x : (⟨R.U, R.U_open⟩ : Opens (EuclideanSpace ℝ (Fin d)))) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x := projVecField R x.1

private lemma contMDiff_projOpenVecField {d : ℕ} (R : RiverValleyLandscape d) :
    let M : Opens (EuclideanSpace ℝ (Fin d)) := ⟨R.U, R.U_open⟩
    CMDiff 1 (fun x : M ↦
      (⟨x, projOpenVecField R x⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) M)) := by
  intro M x; let E := EuclideanSpace ℝ (Fin d)
  rw [Bundle.contMDiffAt_totalSpace_iff]; refine ⟨contMDiffAt_id, ?_⟩
  have hcoord : (fun y : M ↦ (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x
      ⟨y, projOpenVecField R y⟩).2) =ᶠ[𝓝 x] fun y : M ↦ projVecField R (y : E) := by
    let tr := trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x
    filter_upwards [tr.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E _ x),
      TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
        (I := 𝓘(ℝ, E)) (U := M) x] with y hy hsymm
    rw [(tr.continuousLinearMapAt_apply_of_mem (R := ℝ) hy (projOpenVecField R y)).symm]
    let z := tr.continuousLinearMapAt ℝ y (projOpenVecField R y); have hz2 := hsymm z
    have hmodel : (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type _) (x : E)).symmL ℝ
        (y : E) z = z := by
      rw [TangentBundle.symmL_trivializationAt_eq_core (by simp)]; exact DFunLike.congr_fun
        (tangentBundleCore_coordChange_model_space (I := 𝓘(ℝ, E)) (x : E) (y : E) (y : E)) z
    rw [tr.symmL_continuousLinearMapAt hy (projOpenVecField R y), hmodel,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hz2; exact hz2.symm
  exact (((projVecField_contDiffOn R).contDiffAt (R.U_open.mem_nhds x.2)).contMDiffAt.comp x
    (contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := M) x)).congr_of_eventuallyEq hcoord

/-- Maximal projection ODE flow $\phi(w, t)$ of `projVecField R` starting at $\phi(w, 0) = w$
(`eq: projection ode flow restate`, `tex/appendix/technical.tex:357`). -/
noncomputable def projFlow {d : ℕ} (R : RiverValleyLandscape d)
    (w : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  let _ := Classical.propDecidable
  if hw : w ∈ R.U then (TauCeti.flowOf (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
    (M := (⟨R.U, R.U_open⟩ : Opens (EuclideanSpace ℝ (Fin d))))
    (projOpenVecField R) t ⟨w, hw⟩ : EuclideanSpace ℝ (Fin d)) else w

private lemma projFlow_eq_flowOf {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) (t : ℝ) :
    projFlow R w t = (TauCeti.flowOf (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
      (M := (⟨R.U, R.U_open⟩ : Opens (EuclideanSpace ℝ (Fin d))))
      (projOpenVecField R) t ⟨w, hw⟩ : EuclideanSpace ℝ (Fin d)) := by
  dsimp only [projFlow]; exact dite_eq_left hw

theorem projFlow_zero {d : ℕ} (R : RiverValleyLandscape d) (w : EuclideanSpace ℝ (Fin d)) :
    projFlow R w 0 = w := by
  classical
  by_cases hw : w ∈ R.U <;> simp [projFlow, hw]

/-- Limiting river projection $\Phi(w) = \lim_{t \to +\infty} \phi(w, t)$ onto $\mathcal{M}$
(`lem: existence of projection onto river and further properties`,
`tex/appendix/technical.tex:364`). -/
noncomputable def riverProj {d : ℕ} (R : RiverValleyLandscape d)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Filter.limUnder Filter.atTop (projFlow R w)

theorem riverProj_def {d : ℕ} (R : RiverValleyLandscape d) (w : EuclideanSpace ℝ (Fin d)) :
    riverProj R w = Filter.limUnder Filter.atTop (projFlow R w) := by rfl

private lemma hasFDerivAt_sharpGrad {d : ℕ} (R : RiverValleyLandscape d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ R.U) :
    HasFDerivAt (fun y ↦ sharpProj R.v_d y (gradient R.L y))
      ((sharpProj R.v_d x).comp (hessianOp R.L x) +
        (fderiv ℝ (sharpProj R.v_d) x).flip (gradient R.L x)) x :=
  (R.differentiableAt_sharpProj hx).hasFDerivAt.clm_apply (hasFDerivAt_gradient R x)

private lemma tendsto_mul_exp_neg_zero {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Tendsto (fun t ↦ a * Real.exp (-c * t)) atTop (𝓝 0) := by
  simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
    ((tendsto_id.atTop_mul_const_of_neg (neg_lt_zero.mpr hc)).congr fun t ↦ mul_comm t (-c)))

private lemma ev_mul_exp_lt {c : ℝ} (hc : 0 < c) (a b : ℝ) (hb : 0 < b) :
    ∀ᶠ t in atTop, a * Real.exp (-c * t) < b :=
  (tendsto_mul_exp_neg_zero hc a).eventually (Iio_mem_nhds hb)

private lemma ev_mul_exp_le {c : ℝ} (hc : 0 < c) (a b : ℝ) (hb : 0 < b) :
    ∀ᶠ t in atTop, a * Real.exp (-c * t) ≤ b :=
  (tendsto_mul_exp_neg_zero hc a).eventually (Iic_mem_nhds hb)

private lemma norm_sub_le_exp_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {a b C c : ℝ} (hc : 0 < c) (hab : a ≤ b) (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ r ∈ Ico a b, HasDerivWithinAt f (f' r) (Ici r) r)
    (hf_bd : ∀ r ∈ Ico a b, ‖f' r‖ ≤ C * Real.exp (-c * r)) :
    ‖f b - f a‖ ≤ (C / c) * (Real.exp (-c * a) - Real.exp (-c * b)) := by
  let B : ℝ → ℝ := fun r ↦ (C / c) * (Real.exp (-c * a) - Real.exp (-c * r))
  have hB : ∀ r : ℝ, HasDerivAt B (C * Real.exp (-c * r)) r := fun r ↦
    (((hasDerivAt_const r (Real.exp (-c * a))).sub (by simpa [mul_comm] using
      ((hasDerivAt_id r).const_mul (-c)).exp)).const_mul (C / c)).congr_deriv
      (by field_simp [hc.ne']; ring)
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary (hf_cont.sub continuousOn_const)
    (fun r hr ↦ (hf_deriv r hr).sub_const (f a)) (by simp [B]) hB hf_bd ⟨hab, le_rfl⟩

private lemma abs_inner_vd_grad_le {d : ℕ} (R : RiverValleyLandscape d) {x : Euc d} (hx : x ∈ R.U) :
    |⟪R.v_d x, gradient R.L x⟫| ≤ R.g_max / 3 := by
  have h1 := R.item1_flatGrad x hx; have hvu := R.v_d_unit x hx
  rwa [flatProj_apply_of_norm_eq_one hvu, norm_smul, hvu, mul_one, Real.norm_eq_abs] at h1

private lemma spin_term_le {d : ℕ} (R : RiverValleyLandscape d)
    {x : Euc d} (hx : x ∈ R.U) (v : Euc d) :
    ‖⟪R.v_d x, gradient R.L x⟫ • fderiv ℝ R.v_d x v‖ ≤ (R.κ * R.γ / 6) * ‖v‖ := by
  have hdv := (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (R.item3_spin x hx).1 (norm_nonneg v))
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul (abs_inner_vd_grad_le R hx) hdv (norm_nonneg _)
    (by linarith [R.g_max_pos])).trans_eq (by field_simp [R.g_max_pos.ne']; ring)

private lemma sharpGrad_lyap_inner_le {d : ℕ} (R : RiverValleyLandscape d)
    {x : Euc d} (hx : x ∈ R.U) :
    let gs := sharpProj R.v_d x (gradient R.L x)
    ⟪gs, sharpProj R.v_d x (hessianOp R.L x (-gs)) +
        (fderiv ℝ (sharpProj R.v_d) x (-gs)) (gradient R.L x)⟫ ≤
      -(R.γ + 4 * R.γ_flat - R.κ * R.γ / 6) * ‖gs‖ ^ 2 := by
  intro gs
  have hgs_sharp : sharpProj R.v_d x gs = gs :=
    DFunLike.congr_fun (sharpProj_comp_sharpProj R.v_d x) (gradient R.L x)
  have hterm1 : ⟪gs, sharpProj R.v_d x (hessianOp R.L x (-gs))⟫ ≤
      -(R.γ + 4 * R.γ_flat) * ‖gs‖ ^ 2 := by
    rw [← R.hessianOp_sharpProj_comm hx (-gs), map_neg, map_neg, hgs_sharp, inner_neg_right]
    linarith [R.sharpProj_inner_hessianOp_ge hx (gradient R.L x)]
  have hterm2 : ⟪gs, (fderiv ℝ (sharpProj R.v_d) x (-gs)) (gradient R.L x)⟫ ≤
      (R.κ * R.γ / 6) * ‖gs‖ ^ 2 := by
    rw [fderiv_sharpProj_eq_neg R hx, neg_apply, neg_apply,
      fderiv_flatProj_apply R hx (-gs) (gradient R.L x), inner_neg_right, map_neg,
      inner_add_right, inner_smul_right, inner_smul_right,
      (real_inner_comm _ _).trans (inner_v_d_sharpProj R hx _), mul_zero, add_zero]
    simp only [inner_neg_right, mul_neg, neg_neg]
    have h1 := real_inner_le_norm gs (⟪R.v_d x, gradient R.L x⟫ • fderiv ℝ R.v_d x gs)
    rw [inner_smul_right] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left (spin_term_le R hx gs) (norm_nonneg _)).trans_eq
      (by ring))
  rw [inner_add_right]; linarith

private lemma sharpGrad_contDiffOn {d : ℕ} (R : RiverValleyLandscape d) :
    ContDiffOn ℝ 1 (fun x ↦ sharpProj R.v_d x (gradient R.L x)) R.U :=
  R.contDiffOn_sharpProj.clm_apply ((gradient_contDiff_two R).of_le (by norm_num)).contDiffOn

private lemma sharp_decay_and_trap_on_Ico {d : ℕ} (R : RiverValleyLandscape d)
    {y : Euc d} (hyU : y ∈ R.U) {T : ℝ} {φ : ℝ → Euc d} (hφ0 : φ 0 = y)
    (hφ : ∀ t ∈ Ico 0 T, φ t ∈ R.U ∧ HasDerivWithinAt φ (projVecField R (φ t)) (Ici 0) t) :
    let gs0 := sharpProj R.v_d y (gradient R.L y)
    (∀ t ∈ Ico 0 T,
      ‖sharpProj R.v_d (φ t) (gradient R.L (φ t))‖ ≤ Real.exp (-0.99 * R.γ * t) * ‖gs0‖ ∧
      ‖sharpProj R.v_d (φ t) (gradient R.L (φ t))‖ ≤
        Real.exp (-((R.γ + 2 * R.γ_flat) / 2) * t) * ‖gs0‖) ∧
    (∀ s ∈ Ico 0 T, ∀ t ∈ Ico 0 T, s ≤ t → ‖φ t - φ s‖ ≤ (2 * ‖gs0‖ / (R.γ + 2 * R.γ_flat)) *
        (Real.exp (-((R.γ + 2 * R.γ_flat) / 2) * s) -
          Real.exp (-((R.γ + 2 * R.γ_flat) / 2) * t))) ∧
    (∀ t ∈ Ico 0 T, φ t ∈ Metric.closedBall y (2 * ‖gs0‖ / R.γ)) := by
  intro gs0
  have hκγ : R.κ * R.γ ≤ (1 / 200) * R.γ :=
    mul_le_mul_of_nonneg_right ((R.κ_le_inv_200_pow_32 hyU).trans (by norm_num)) R.γ_pos.le
  let gs := fun t ↦ sharpProj R.v_d (φ t) (gradient R.L (φ t))
  have hφ_cont : ContinuousOn φ (Ico 0 T) :=
    fun t ht ↦ (hφ t ht).2.continuousWithinAt.mono Ico_subset_Ici_self
  have hgs_cont : ContinuousOn gs (Ico 0 T) := fun t ht ↦ ((sharpGrad_contDiffOn R).continuousOn
    |>.continuousAt (R.U_open.mem_nhds (hφ t ht).1)).comp_continuousWithinAt (hφ_cont t ht)
  have hgs_rate {lam : ℝ} (hlam : lam ≤ 2 * (R.γ + 4 * R.γ_flat - R.κ * R.γ / 6))
      {t : ℝ} (ht : t ∈ Ico 0 T) : ‖gs t‖ ≤ Real.exp (-(lam / 2) * t) * ‖gs0‖ := by
    have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hWb := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun r ↦ ‖gs r‖ ^ 2)
      (lam := lam) ((hgs_cont.mono hsub).norm.pow 2) (fun s hs ↦ by
        have hc := (hasFDerivAt_sharpGrad R (hφ s (hsub (Ico_subset_Icc_self hs))).1
          ).comp_hasDerivWithinAt s ((hφ s (hsub (Ico_subset_Icc_self hs))).2.mono
          (Ici_subset_Ici.mpr hs.1))
        change HasDerivWithinAt gs ((sharpProj R.v_d (φ s)).comp (hessianOp R.L (φ s))
          (projVecField R (φ s)) + ((fderiv ℝ (sharpProj R.v_d) (φ s)).flip
          (gradient R.L (φ s))) (projVecField R (φ s))) (Ici s) s at hc
        rw [projVecField_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] at hc
        exact ODE.hasDerivWithinAt_norm_sq hc) (fun s hs ↦ by
        have h1 := sharpGrad_lyap_inner_le R (hφ s (hsub (Ico_subset_Icc_self hs))).1
        dsimp only at h1; nlinarith [sq_nonneg ‖gs s‖]) ⟨ht.1, le_rfl⟩; simp only [sub_zero] at hWb
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm (Real.exp _)]
    simpa only [gs, gs0, hφ0, show (↑(2 : ℕ) : ℝ) * (-(lam / 2) * t) = -(lam * t) by
      push_cast; ring] using hWb
  have hgs_norm : ∀ t ∈ Ico 0 T,
      ‖sharpProj R.v_d (φ t) (gradient R.L (φ t))‖ ≤ Real.exp (-0.99 * R.γ * t) * ‖gs0‖ ∧
      ‖sharpProj R.v_d (φ t) (gradient R.L (φ t))‖ ≤
        Real.exp (-((R.γ + 2 * R.γ_flat) / 2) * t) * ‖gs0‖ := fun t ht ↦
    ⟨by simpa only [gs, show -(2 * (0.99 * R.γ) / 2) * t = -0.99 * R.γ * t by ring] using
        hgs_rate (lam := 2 * (0.99 * R.γ)) (by linarith [R.γ_pos, R.γ_flat_nonneg, hκγ]) ht,
      hgs_rate (lam := R.γ + 2 * R.γ_flat) (by linarith [R.γ_pos, R.γ_flat_nonneg, hκγ]) ht⟩
  let μ := (R.γ + 2 * R.γ_flat) / 2
  have hdisp := fun s (hs : s ∈ Ico 0 T) t (ht : t ∈ Ico 0 T) (hst : s ≤ t) ↦ by
    have hsub : Icc s t ⊆ Ico 0 T := fun r hr ↦ ⟨hs.1.trans hr.1, hr.2.trans_lt ht.2⟩
    exact (norm_sub_le_exp_integral (c := μ)
      (by dsimp [μ]; linarith [R.γ_pos, R.γ_flat_nonneg]) hst (hφ_cont.mono hsub)
      (fun r hr ↦ (hφ r (hsub (Ico_subset_Icc_self hr))).2.mono
        (Ici_subset_Ici.mpr (hs.1.trans hr.1))) fun r hr ↦ by
        rw [projVecField_def, norm_neg, mul_comm]
        exact (hgs_norm r (hsub (Ico_subset_Icc_self hr))).2).trans_eq
      (by rw [show ‖gs0‖ / μ = 2 * ‖gs0‖ / (R.γ + 2 * R.γ_flat) by dsimp [μ]; field_simp])
  refine ⟨hgs_norm, hdisp, fun t ht ↦ ?_⟩; rw [Metric.mem_closedBall, dist_eq_norm, ← hφ0]
  have hbd0 : ‖φ t - φ 0‖ ≤ (2 * ‖gs0‖ / (R.γ + 2 * R.γ_flat)) * 1 :=
    (hdisp 0 ⟨le_rfl, ht.1.trans_lt ht.2⟩ t ht ht.1).trans (mul_le_mul_of_nonneg_left
      (by simp only [mul_zero, Real.exp_zero]; linarith [Real.exp_pos (-μ * t)])
      (by positivity [R.γ_pos.le, R.γ_flat_nonneg]))
  rw [mul_one] at hbd0; exact hbd0.trans
    (div_le_div_of_nonneg_left (by positivity) R.γ_pos (by linarith [R.γ_flat_nonneg]))

private abbrev ProjFlowGlobalProp {d : ℕ} (R : RiverValleyLandscape d)
    (y : EuclideanSpace ℝ (Fin d)) (hyU : y ∈ R.U) : Prop :=
  let gs0 := sharpProj R.v_d y (gradient R.L y)
  (∀ t ≥ 0, (t, (⟨y, hyU⟩ : (⟨R.U, R.U_open⟩ : Opens (EuclideanSpace ℝ (Fin d))))) ∈
    TauCeti.flowDomain (projOpenVecField R)) ∧
  (∀ t ≥ 0, projFlow R y t ∈ Metric.closedBall y (2 * ‖gs0‖ / R.γ)) ∧
  (∀ t ≥ 0, HasDerivAt (projFlow R y) (projVecField R (projFlow R y t)) t) ∧
  (∀ t ≥ 0, ‖sharpProj R.v_d (projFlow R y t) (gradient R.L (projFlow R y t))‖ ≤
    Real.exp (-0.99 * R.γ * t) * ‖gs0‖) ∧
  (∀ s ≥ 0, ∀ t ≥ s, ‖projFlow R y t - projFlow R y s‖ ≤ (2 * ‖gs0‖ / (R.γ + 2 * R.γ_flat)) *
      (Real.exp (-((R.γ + 2 * R.γ_flat) / 2) * s) -
        Real.exp (-((R.γ + 2 * R.γ_flat) / 2) * t))) ∧
  Tendsto (projFlow R y) atTop (𝓝 (riverProj R y)) ∧ riverProj R y ∈ R.M ∧
  (∀ t ≥ 0, ‖projFlow R y t - riverProj R y‖ ≤
    (2 * ‖gs0‖ / (R.γ + 2 * R.γ_flat)) * Real.exp (-((R.γ + 2 * R.γ_flat) / 2) * t))

private lemma projFlow_global_of_closedBall {d : ℕ} (R : RiverValleyLandscape d)
    {y : EuclideanSpace ℝ (Fin d)} (hyU : y ∈ R.U)
    (hKU : Metric.closedBall y (2 * ‖sharpProj R.v_d y (gradient R.L y)‖ / R.γ) ⊆ R.U) :
    ProjFlowGlobalProp R y hyU := by
  classical
  dsimp only [ProjFlowGlobalProp]; let gs0 := sharpProj R.v_d y (gradient R.L y)
  let E := EuclideanSpace ℝ (Fin d); let M : Opens E := ⟨R.U, R.U_open⟩
  let vM := projOpenVecField R; have hvM := contMDiff_projOpenVecField R
  let yM : M := ⟨y, hyU⟩; let J : Set ℝ := maximalIntegralCurveInterval vM yM
  have hJ_ord : J.OrdConnected := ordConnected_maximalIntegralCurveInterval
  have h0J : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval hvM.contMDiffAt
  have hflow_deriv : ∀ t ∈ J, HasDerivAt (projFlow R y) (projVecField R (projFlow R y t)) t :=
    fun t ht ↦ by
      have hd := TauCeti.hasDerivAt_comp_flowOf (I := 𝓘(ℝ, E)) hvM
        (TauCeti.mem_flowDomain.mpr ht) (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
      rw [TauCeti.Manifold.mvfderiv_subtype_val_apply] at hd
      dsimp only [vM, projOpenVecField, yM] at hd
      rw [show (fun s ↦ (TauCeti.flowOf (I := 𝓘(ℝ, E)) (M := M) (projOpenVecField R) s
          ⟨y, hyU⟩ : E)) = projFlow R y from funext fun s ↦ (projFlow_eq_flowOf R hyU s).symm,
        ← projFlow_eq_flowOf R hyU t] at hd; exact hd
  have hIci_sub : Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_maximalIntegralCurveInterval 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball; have hb_pos : 0 < sSup J :=
        lt_of_lt_of_le (half_pos hε) (hlub.1 (hball ⟨by linarith, by linarith⟩))
      have htrap := (sharp_decay_and_trap_on_Ico R hyU (projFlow_zero R y)
        (fun t (ht : t ∈ Ico 0 (sSup J)) ↦
          ⟨by rw [projFlow_eq_flowOf R hyU t]; exact (TauCeti.flowOf _ t yM).2,
           (hflow_deriv t (by obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
                              exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩)).hasDerivWithinAt⟩)).2.2
      have hKM : IsCompact ((Subtype.val : M → E) ⁻¹' Metric.closedBall y (2 * ‖gs0‖ / R.γ)) := by
        rw [Topology.IsInducing.subtypeVal.isCompact_iff]
        convert isCompact_closedBall y (2 * ‖gs0‖ / R.γ) using 1
        ext z; exact ⟨fun ⟨_, hx, hxz⟩ ↦ hxz ▸ hx, fun hz ↦ ⟨(⟨z, hKU hz⟩ : M), hz, rfl⟩⟩
      obtain ⟨t, ht_Ioo, ht_notK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hb_pos)
        (TauCeti.eventually_flowOf_notMem (I := 𝓘(ℝ, E)) (M := M) hvM
          (by convert hlub using 1; ext t; exact TauCeti.mem_flowDomain) hKM)).exists
      apply ht_notK; rw [Set.mem_preimage, ← projFlow_eq_flowOf R hyU t]
      exact htrap t ⟨ht_Ioo.1.le, ht_Ioo.2⟩
    intro t ht; obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
  have hT := fun t ↦ sharp_decay_and_trap_on_Ico R hyU (T := t + 1) (projFlow_zero R y)
    fun s hs ↦ ⟨by rw [projFlow_eq_flowOf R hyU s]; exact (TauCeti.flowOf _ s yM).2,
      (hflow_deriv s (hIci_sub hs.1)).hasDerivWithinAt⟩
  have hdisp := fun s hs t hst ↦ (hT t).2.1 s ⟨hs, by linarith⟩ t ⟨hs.trans hst, lt_add_one t⟩ hst
  let μ := (R.γ + 2 * R.γ_flat) / 2
  have hμ : 0 < μ := by dsimp [μ]; linarith [R.γ_pos, R.γ_flat_nonneg]
  have hconv : Tendsto (projFlow R y) atTop (𝓝 (riverProj R y)) := by
    have h_cauchy : Cauchy (Filter.map (projFlow R y) atTop) := by
      refine Metric.cauchy_iff.mpr ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
        (ev_mul_exp_lt hμ (2 * ‖gs0‖ / (R.γ + 2 * R.γ_flat)) ε hε)
      refine ⟨projFlow R y '' Ici (max T₀ 0), image_mem_map (Ici_mem_atTop _), ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; wlog hab : a ≤ b generalizing a b
      · rw [dist_comm]; exact this b hb a ha (le_of_not_ge hab)
      rw [dist_comm, dist_eq_norm]
      exact ((hdisp a ((le_max_right _ _).trans ha) b hab).trans (mul_le_mul_of_nonneg_left
        (by linarith [Real.exp_pos (-μ * b)]) (by positivity [R.γ_pos.le, R.γ_flat_nonneg]))
        ).trans_lt (hT₀ a ((le_max_left _ _).trans ha))
    obtain ⟨p, (hp : Tendsto _ _ _)⟩ := CompleteSpace.complete h_cauchy
    rw [riverProj_def, hp.limUnder_eq]; exact hp
  have hpU : riverProj R y ∈ R.U := hKU (isClosed_closedBall.mem_of_tendsto hconv
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hT t).2.2 t ⟨ht, lt_add_one t⟩))
  have hpM : riverProj R y ∈ R.M := by
    have hexp0 : Tendsto (fun t ↦ Real.exp (-0.99 * R.γ * t) * ‖gs0‖) atTop (𝓝 0) := by
      simpa [mul_comm, neg_mul] using
        tendsto_mul_exp_neg_zero (by linarith [R.γ_pos] : 0 < 0.99 * R.γ) ‖gs0‖
    have hlim0 : Tendsto (fun t ↦ sharpProj R.v_d (projFlow R y t) (gradient R.L (projFlow R y t)))
        atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ((hT t).1 t ⟨ht, lt_add_one t⟩).1) hexp0)
    have hgs_eq0 := tendsto_nhds_unique (((sharpGrad_contDiffOn R).continuousOn.continuousAt
      (R.U_open.mem_nhds hpU)).tendsto.comp hconv) hlim0
    have hgrad : gradient R.L (riverProj R y) =
        ⟪R.v_d (riverProj R y), gradient R.L (riverProj R y)⟫ • R.v_d (riverProj R y) :=
      eq_of_sub_eq_zero ((sharpProj_apply_of_norm_eq_one (R.v_d_unit _ hpU) _).symm.trans hgs_eq0)
    by_contra hp_nM; exact R.item4_unique (riverProj R y) ⟨hpU, hp_nM⟩ ⟨_, hgrad⟩
  refine ⟨fun t ht ↦ TauCeti.mem_flowDomain.mpr (hIci_sub ht),
    fun t ht ↦ (hT t).2.2 t ⟨ht, lt_add_one t⟩, fun t ht ↦ hflow_deriv t (hIci_sub ht),
    fun t ht ↦ ((hT t).1 t ⟨ht, lt_add_one t⟩).1, hdisp, hconv, hpM, fun t ht ↦ ?_⟩
  rw [norm_sub_rev]; refine le_of_tendsto (hconv.sub tendsto_const_nhds).norm ?_
  filter_upwards [eventually_ge_atTop t] with s hts
  exact (hdisp t ht s hts).trans (mul_le_mul_of_nonneg_left
    (by linarith [Real.exp_pos (-μ * s)]) (by positivity [R.γ_pos.le, R.γ_flat_nonneg]))

private lemma closedBall_subset_U_of_ball {d : ℕ} (R : RiverValleyLandscape d)
    {w : Euc d} (hwB : Metric.ball w (2 * R.g_max / R.γ) ⊆ R.U)
    (hws : ‖sharpProj R.v_d w (gradient R.L w)‖ < R.g_max) :
    Metric.closedBall w (2 * ‖sharpProj R.v_d w (gradient R.L w)‖ / R.γ) ⊆ R.U := fun _ hx ↦
  hwB ((Metric.mem_closedBall.mp hx).trans_lt (by gcongr; exact R.γ_pos))

private lemma mem_U_of_ball {d : ℕ} (R : RiverValleyLandscape d)
    {w : Euc d} (hwB : Metric.ball w (2 * R.g_max / R.γ) ⊆ R.U) : w ∈ R.U :=
  hwB (Metric.mem_ball_self (div_pos (mul_pos two_pos R.g_max_pos) R.γ_pos))

private lemma projFlow_global_of_ball {d : ℕ} (R : RiverValleyLandscape d)
    {w : Euc d} (hwB : Metric.ball w (2 * R.g_max / R.γ) ⊆ R.U)
    (hws : ‖sharpProj R.v_d w (gradient R.L w)‖ < R.g_max) :
    ProjFlowGlobalProp R w (mem_U_of_ball R hwB) :=
  projFlow_global_of_closedBall R (mem_U_of_ball R hwB) (closedBall_subset_U_of_ball R hwB hws)

theorem projFlow_mem_U {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hwB : Metric.ball w (2 * R.g_max / R.γ) ⊆ R.U)
    (hws : ‖sharpProj R.v_d w (gradient R.L w)‖ < R.g_max) {t : ℝ} (ht : 0 ≤ t) :
    projFlow R w t ∈ R.U :=
  closedBall_subset_U_of_ball R hwB hws ((projFlow_global_of_ball R hwB hws).2.1 t ht)

theorem hasDerivAt_projFlow {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hwB : Metric.ball w (2 * R.g_max / R.γ) ⊆ R.U)
    (hws : ‖sharpProj R.v_d w (gradient R.L w)‖ < R.g_max) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (projFlow R w) (projVecField R (projFlow R w t)) t :=
  (projFlow_global_of_ball R hwB hws).2.2.1 t ht

theorem projFlow_sharp_norm_le {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hwB : Metric.ball w (2 * R.g_max / R.γ) ⊆ R.U)
    (hws : ‖sharpProj R.v_d w (gradient R.L w)‖ < R.g_max) {t : ℝ} (ht : 0 ≤ t) :
    ‖sharpProj R.v_d (projFlow R w t) (gradient R.L (projFlow R w t))‖ ≤
      Real.exp (-0.99 * R.γ * t) * ‖sharpProj R.v_d w (gradient R.L w)‖ :=
  (projFlow_global_of_ball R hwB hws).2.2.2.1 t ht

theorem projFlow_dist_riverProj_le {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hwB : Metric.ball w (2 * R.g_max / R.γ) ⊆ R.U)
    (hws : ‖sharpProj R.v_d w (gradient R.L w)‖ < R.g_max) {t : ℝ} (ht : 0 ≤ t) :
    ‖projFlow R w t - riverProj R w‖ ≤
      (2 * ‖sharpProj R.v_d w (gradient R.L w)‖ / (R.γ + 2 * R.γ_flat)) *
        Real.exp (-((R.γ + 2 * R.γ_flat) / 2) * t) :=
  (projFlow_global_of_ball R hwB hws).2.2.2.2.2.2.2 t ht

theorem projFlow_add {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hwB : Metric.ball w (2 * R.g_max / R.γ) ⊆ R.U)
    (hws : ‖sharpProj R.v_d w (gradient R.L w)‖ < R.g_max) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    projFlow R w (s + t) = projFlow R (projFlow R w s) t := by
  let E := EuclideanSpace ℝ (Fin d); let M : Opens E := ⟨R.U, R.U_open⟩
  have hwU := mem_U_of_ball R hwB; have hgl := projFlow_global_of_ball R hwB hws
  have hsU : projFlow R w s ∈ R.U := closedBall_subset_U_of_ball R hwB hws (hgl.2.1 s hs)
  have hsub : TauCeti.flowOf (I := 𝓘(ℝ, E)) (M := M) (projOpenVecField R) s ⟨w, hwU⟩ =
      ⟨projFlow R w s, hsU⟩ := Subtype.ext (projFlow_eq_flowOf R hwU s).symm
  have hdom_st : (t, TauCeti.flowOf (I := 𝓘(ℝ, E)) (M := M) (projOpenVecField R) s ⟨w, hwU⟩) ∈
      TauCeti.flowDomain (projOpenVecField R) := by
    rw [TauCeti.mem_flowDomain, TauCeti.flowOf_apply,
      TauCeti.mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff
        (contMDiff_projOpenVecField R) (TauCeti.mem_flowDomain.mp (hgl.1 s hs))]
    exact TauCeti.mem_flowDomain.mp (hgl.1 (s + t) (add_nonneg hs ht))
  have hadd := (TauCeti.flowOf_add (I := 𝓘(ℝ, E)) (M := M)
    (contMDiff_projOpenVecField R) (hgl.1 s hs) hdom_st).2
  rw [hsub] at hadd; rw [projFlow_eq_flowOf R hwU (s + t), projFlow_eq_flowOf R hsU t]
  exact (congrArg Subtype.val hadd).symm

theorem riverProj_projFlow {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hwB : Metric.ball w (2 * R.g_max / R.γ) ⊆ R.U)
    (hws : ‖sharpProj R.v_d w (gradient R.L w)‖ < R.g_max) {s : ℝ} (hs : 0 ≤ s) :
    riverProj R (projFlow R w s) = riverProj R w :=
  (((projFlow_global_of_ball R hwB hws).2.2.2.2.2.1.comp
    (tendsto_atTop_add_const_left atTop s tendsto_id)).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ projFlow_add R hwB hws hs ht)).limUnder_eq

theorem riverProj_eq_self_of_mem {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.M) : riverProj R w = w := by
  have hgs0 := R.sharpProj_gradient_eq_zero_of_mem hw
  have hdist := (projFlow_global_of_closedBall R (R.M_subset_U hw)
    (by simpa [hgs0] using R.M_subset_U hw)).2.2.2.2.2.2.2 0 le_rfl
  simp only [projFlow_zero, hgs0, norm_zero, mul_zero, zero_div, Real.exp_zero, mul_one] at hdist
  exact (eq_of_sub_eq_zero (norm_le_zero_iff.mp hdist)).symm

theorem lem_existence_of_projection_1_2_3 {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hwB : Metric.ball w (2 * R.g_max / R.γ) ⊆ R.U)
    (hws : ‖sharpProj R.v_d w (gradient R.L w)‖ < R.g_max) :
    (Tendsto (projFlow R w) atTop (𝓝 (riverProj R w)) ∧ riverProj R w ∈ R.M) ∧
    (‖w - riverProj R w‖ ≤ 2 * ‖sharpProj R.v_d w (gradient R.L w)‖ / (R.γ + 2 * R.γ_flat) ∧
      riverProj R w ∈ Metric.ball w (2 * R.g_max / R.γ)) ∧
    (∀ t ≥ 0, ‖sharpProj R.v_d (projFlow R w t) (gradient R.L (projFlow R w t))‖ ^ 2 ≤
        Real.exp (-R.γ * t / 2) * ‖sharpProj R.v_d w (gradient R.L w)‖ ^ 2) := by
  have hgl := projFlow_global_of_ball R hwB hws; have hdist0 : ‖w - riverProj R w‖ ≤
      2 * ‖sharpProj R.v_d w (gradient R.L w)‖ / (R.γ + 2 * R.γ_flat) := by
    simpa only [projFlow_zero, mul_zero, Real.exp_zero, mul_one] using hgl.2.2.2.2.2.2.2 0 le_rfl
  refine ⟨⟨hgl.2.2.2.2.2.1, hgl.2.2.2.2.2.2.1⟩, ⟨hdist0, ?_⟩, fun t ht ↦ ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    exact (hdist0.trans (div_le_div_of_nonneg_left (by positivity) R.γ_pos
      (by linarith [R.γ_flat_nonneg]))).trans_lt (by gcongr; exact R.γ_pos)
  · refine (pow_le_pow_left₀ (norm_nonneg _) (hgl.2.2.2.1 t ht) 2).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [R.γ_pos])) (sq_nonneg _)

end ProjectionFlow

/-! ### 4. Differentiability of `riverProj` and the `5 κ ‖u‖` Jacobian Bound -/

section ProjectionDerivative

private lemma contDiffAt_projFlow_of_mem_flowDomain {d : ℕ} (R : RiverValleyLandscape d)
    {y : EuclideanSpace ℝ (Fin d)} (hyU : y ∈ R.U) {t : ℝ}
    (ht : (t, (⟨y, hyU⟩ : (⟨R.U, R.U_open⟩ : Opens (EuclideanSpace ℝ (Fin d))))) ∈
      TauCeti.flowDomain (projOpenVecField R)) :
    ContDiffAt ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ projFlow R p.2 p.1) (t, y) := by
  classical
  let E := EuclideanSpace ℝ (Fin d); let M : Opens E := ⟨R.U, R.U_open⟩
  let lift : E → M := fun z ↦ if hz : z ∈ R.U then ⟨z, hz⟩ else ⟨y, hyU⟩
  have hU_ev : {p : ℝ × E | p.2 ∈ R.U} ∈ 𝓝 (t, y) :=
    continuousAt_snd.preimage_mem_nhds (R.U_open.mem_nhds hyU)
  have hlift_mdiff : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) 1 (fun p : ℝ × E ↦ lift p.2) (t, y) :=
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := M) _ univ (t, y)).mp
      (contDiffAt_snd.contMDiffAt.congr_of_eventuallyEq (eventually_of_mem hU_ev fun p hp ↦ by
        have hp2 : p.2 ∈ R.U := hp; dsimp [lift]; rw [dite_eq_left hp2]))
  exact ((contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := M) _).comp (t, y)
    (TauCeti.contMDiffAt_flowOf_comp (I := 𝓘(ℝ, E)) (M := M) le_rfl
      (contMDiff_projOpenVecField R) contDiffAt_fst.contMDiffAt hlift_mdiff
      (by dsimp [lift]; rw [dite_eq_left hyU]; exact ht))).contDiffAt.congr_of_eventuallyEq
    (eventually_of_mem hU_ev fun p hp ↦ by
      have hp2 : p.2 ∈ R.U := hp; dsimp [lift]; rw [dite_eq_left hp2, projFlow_eq_flowOf R hp2 p.1])

private structure TrapBall {d : ℕ} (R : RiverValleyLandscape d) (w : Euc d) where
  δ₀ : ℝ
  r₁ : ℝ
  hδ₀ : 0 < δ₀
  hU : Metric.ball w δ₀ ⊆ R.U
  hK₁U : Metric.closedBall w r₁ ⊆ R.U
  hball : ∀ y ∈ Metric.ball w δ₀, ‖sharpProj R.v_d y (gradient R.L y)‖ < R.g_max ∧
    Metric.closedBall y (2 * ‖sharpProj R.v_d y (gradient R.L y)‖ / R.γ) ⊆ Metric.closedBall w r₁

private lemma TrapBall.sub_U {d : ℕ} {R : RiverValleyLandscape d}
    {w y : Euc d} (tb : TrapBall R w) (hy : y ∈ Metric.ball w tb.δ₀) :
    Metric.closedBall y (2 * ‖sharpProj R.v_d y (gradient R.L y)‖ / R.γ) ⊆ R.U :=
  (tb.hball y hy).2.trans tb.hK₁U

private lemma TrapBall.global {d : ℕ} {R : RiverValleyLandscape d}
    {w y : Euc d} (tb : TrapBall R w) (hy : y ∈ Metric.ball w tb.δ₀) :
    ProjFlowGlobalProp R y (tb.hU hy) := projFlow_global_of_closedBall R (tb.hU hy) (tb.sub_U hy)

private lemma exists_trapBall {d : ℕ} (R : RiverValleyLandscape d)
    {w : Euc d} (hwB : Metric.ball w (2 * R.g_max / R.γ) ⊆ R.U)
    (hws : ‖sharpProj R.v_d w (gradient R.L w)‖ < R.g_max) : Nonempty (TrapBall R w) := by
  let gs := fun y ↦ sharpProj R.v_d y (gradient R.L y)
  let r₁ : ℝ := (2 * ‖gs w‖ / R.γ + 2 * R.g_max / R.γ) / 2
  have hlt_max : 2 * ‖gs w‖ / R.γ < 2 * R.g_max / R.γ := by gcongr; exact R.γ_pos
  have hgs_c : ContinuousAt gs w :=
    (sharpGrad_contDiffOn R).continuousOn.continuousAt (R.U_open.mem_nhds (mem_U_of_ball R hwB))
  have hrad_c : ContinuousAt (fun y ↦ ‖y - w‖ + 2 * ‖gs y‖ / R.γ) w :=
    (continuous_id.sub continuous_const).norm.continuousAt.add
      ((hgs_c.norm.const_mul 2).div_const R.γ)
  have hrad0 : ‖w - w‖ + 2 * ‖gs w‖ / R.γ < r₁ := by
    rw [sub_self, norm_zero, zero_add]; dsimp [r₁]; linarith
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp (Filter.Eventually.and
    (R.U_open.mem_nhds (mem_U_of_ball R hwB)) ((hgs_c.norm.eventually (Iio_mem_nhds hws)).and
      (hrad_c.eventually (Iio_mem_nhds hrad0))))
  refine ⟨⟨δ₀, r₁, hδ₀, fun y hy ↦ (hball hy).1,
    fun z hz ↦ hwB ((Metric.mem_closedBall.mp hz).trans_lt (by dsimp [r₁]; linarith)),
    fun y hy ↦ ⟨(hball hy).2.1, fun z hz ↦ ?_⟩⟩⟩; rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
  linarith [norm_sub_le_norm_sub_add_norm_sub z y w, (hball hy).2.2]

private lemma hasDerivWithinAt_spatialDeriv_projFlow {d : ℕ} {R : RiverValleyLandscape d}
    {w : EuclideanSpace ℝ (Fin d)} (tb : TrapBall R w)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Metric.ball w tb.δ₀) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ fderiv ℝ (fun z ↦ projFlow R z s) y)
      ((fderiv ℝ (projVecField R) (projFlow R y t)).comp
        (fderiv ℝ (fun z ↦ projFlow R z t) y)) (Ici 0) t := by
  let E := EuclideanSpace ℝ (Fin d); let Φp : ℝ × E → E := fun p ↦ projFlow R p.2 p.1
  have hΦ_at : ∀ z ∈ Metric.ball w tb.δ₀, ∀ τ ≥ 0, ContDiffAt ℝ 1 Φp (τ, z) := fun z hz τ hτ ↦
    contDiffAt_projFlow_of_mem_flowDomain R (tb.hU hz) ((tb.global hz).1 τ hτ)
  have hΦ_t : ContDiffAt ℝ 1 Φp (t, y) := hΦ_at y hy t ht
  have hΦ_nhds : {p : ℝ × E | ContDiffAt ℝ 1 Φp p} ∈ 𝓝 t ×ˢ 𝓝 y := by
    rw [← nhds_prod_eq]; exact hΦ_t.eventually (by simp)
  obtain ⟨St, hSt, Sy, hSy, hStSy⟩ := Filter.mem_prod_iff.mp hΦ_nhds
  have hfderiv_cont : ContinuousAt (fderiv ℝ Φp) (t, y) := by
    obtain ⟨_, ⟨_, hu, hf'⟩, hcf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hΦ_t
    exact hcf'.continuousAt.congr_of_eventuallyEq
      (eventually_of_mem hu fun q hq ↦ (hf' q hq).fderiv)
  have hJ_eq (z : E) (τ : ℝ) (hcd : ContDiffAt ℝ 1 Φp (τ, z)) :
      fderiv ℝ (fun ζ ↦ projFlow R ζ τ) z =
        (fderiv ℝ Φp (τ, z)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    ((hcd.differentiableAt one_ne_zero).hasFDerivAt.comp z
      ((hasFDerivAt_const τ z).prodMk (hasFDerivAt_id z))).fderiv
  refine TauCeti.hasDerivWithinAt_spatialDeriv_of_continuousWithinAt
    (u := projFlow R) (v := fun s ↦ fderiv ℝ (fun z ↦ projFlow R z s) y)
    (g := fun z s ↦ projVecField R (projFlow R z s))
    (w := fun z s ↦ (fderiv ℝ (projVecField R) (projFlow R z s)).comp
      (fderiv ℝ (fun ζ ↦ projFlow R ζ s) z)) (convex_Ici 0) ht ?_ ?_ ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds hSt] with τ hτ
    exact (((hStSy (mk_mem_prod hτ (mem_of_mem_nhds hSy))).comp y
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero).hasFDerivAt
  · filter_upwards [prod_mem_prod (Metric.isOpen_ball.mem_nhds hy) self_mem_nhdsWithin]
      with p ⟨hp1, hp2⟩; exact ((tb.global hp1).2.2.1 p.2 hp2).hasDerivWithinAt
  · filter_upwards [prod_mem_prod (Metric.isOpen_ball.mem_nhds hy) self_mem_nhdsWithin]
      with p ⟨hp1, hp2⟩
    have hf := (((projVecField_contDiffOn R).differentiableOn one_ne_zero).differentiableAt
      (R.U_open.mem_nhds ((tb.sub_U hp1) ((tb.global hp1).2.1 p.2 hp2)))).hasFDerivAt
    have hg : HasFDerivAt (fun ζ ↦ projFlow R ζ p.2)
        (fderiv ℝ (fun ζ ↦ projFlow R ζ p.2) p.1) p.1 :=
      (((hΦ_at p.1 hp1 p.2 hp2).comp p.1
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp := HasFDerivAt.comp p.1 hf hg; exact hcomp
  · have hvf_cont := ((projVecField_contDiffOn R).continuousOn_fderiv_of_isOpen R.U_open
      le_rfl).continuousAt (R.U_open.mem_nhds ((tb.sub_U hy) ((tb.global hy).2.1 t ht)))
    have hswap : ContinuousAt (fun p : E × ℝ ↦ (p.2, p.1)) (y, t) :=
      continuousAt_snd.prodMk continuousAt_fst
    have hΦ_swap : ContinuousAt (fun p : E × ℝ ↦ Φp (p.2, p.1)) (y, t) :=
      ContinuousAt.comp (f := fun p : E × ℝ ↦ (p.2, p.1)) (g := Φp) hΦ_t.continuousAt hswap
    have hDf_swap : ContinuousAt (fun p : E × ℝ ↦ fderiv ℝ Φp (p.2, p.1)) (y, t) :=
      ContinuousAt.comp (f := fun p : E × ℝ ↦ (p.2, p.1)) (g := fderiv ℝ Φp) hfderiv_cont hswap
    have hw_at : ContinuousWithinAt (fun p : E × ℝ ↦
        (fderiv ℝ (projVecField R) (projFlow R p.1 p.2)).comp
          ((fderiv ℝ Φp (p.2, p.1)).comp (ContinuousLinearMap.inr ℝ ℝ E)))
        (univ ×ˢ Ici 0) (y, t) :=
      ((hvf_cont.comp (f := fun p : E × ℝ ↦ Φp (p.2, p.1)) hΦ_swap).clm_comp
        (hDf_swap.clm_comp continuousAt_const)).continuousWithinAt
    refine hw_at.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (prod_mem_nhds hSy hSt)] with p ⟨hp1, hp2⟩
      rw [hJ_eq p.1 p.2 (hStSy (mk_mem_prod hp2 hp1))]
    · rw [hJ_eq y t hΦ_t]

private noncomputable def varOp {d : ℕ} (R : RiverValleyLandscape d) (x : Euc d) :
    Euc d →L[ℝ] Euc d :=
  (hessianOp R.L x).comp (sharpProj R.v_d x) -
    ⟪R.v_d x, gradient R.L x⟫ • ((fderiv ℝ R.v_d x).comp (sharpProj R.v_d x)) +
    R.γ • flatProj R.v_d x

private noncomputable def spinOp {d : ℕ} (R : RiverValleyLandscape d) (x : Euc d) :
    Euc d →L[ℝ] Euc d :=
  ⟪R.v_d x, gradient R.L x⟫ • fderiv ℝ R.v_d x

private lemma varOp_inner_ge {d : ℕ} (R : RiverValleyLandscape d)
    {x : Euc d} (hx : x ∈ R.U) (v : Euc d) : 0.99 * R.γ * ‖v‖ ^ 2 ≤ ⟪v, varOp R x v⟫ := by
  let vf := flatProj R.v_d x v; let vs := sharpProj R.v_d x v
  have hvf_dv : ⟪vf, fderiv ℝ R.v_d x vs⟫ = 0 := by
    rw [show vf = ⟪R.v_d x, v⟫ • R.v_d x from flatProj_apply_of_norm_eq_one (R.v_d_unit x hx) v,
      inner_smul_left, RCLike.conj_to_real, R.inner_v_d_fderiv_v_d hx vs, mul_zero]
  have hvf_Hvs : ⟪vf, hessianOp R.L x vs⟫ = 0 := by
    dsimp [vf, vs]; rw [R.hessianOp_sharpProj_comm hx v]; exact inner_flatProj_sharpProj R.v_d x v _
  have hdv_bound : ⟪R.v_d x, gradient R.L x⟫ * ⟪vs, fderiv ℝ R.v_d x vs⟫ ≤
      (R.κ * R.γ / 6) * ‖vs‖ ^ 2 := by
    have h1 := (real_inner_le_norm vs (⟪R.v_d x, gradient R.L x⟫ • fderiv ℝ R.v_d x vs)).trans
      (mul_le_mul_of_nonneg_left (spin_term_le R hx vs) (norm_nonneg _))
    rw [inner_smul_right] at h1; exact h1.trans_eq (by ring)
  have hκγ : R.κ * R.γ ≤ (1 / 200) * R.γ :=
    mul_le_mul_of_nonneg_right ((R.κ_le_inv_200_pow_32 hx).trans (by norm_num)) R.γ_pos.le
  have hinner_eq : ⟪v, varOp R x v⟫ = ⟪vs, hessianOp R.L x vs⟫ -
      ⟪R.v_d x, gradient R.L x⟫ * ⟪vs, fderiv ℝ R.v_d x vs⟫ + R.γ * ‖vf‖ ^ 2 := by
    simp only [varOp, add_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_apply]
    change ⟪v, hessianOp R.L x vs - _ + R.γ • vf⟫ = _
    have hi (z : Euc d) (hz : ⟪vf, z⟫ = 0) : ⟪v, z⟫ = ⟪vs, z⟫ := by
      nth_rw 1 [← flatProj_add_sharpProj R.v_d x v]; rw [inner_add_left, hz, zero_add]
    have hi3 : ⟪v, vf⟫ = ‖vf‖ ^ 2 := by
      nth_rw 1 [← flatProj_add_sharpProj R.v_d x v]
      rw [inner_add_left, (real_inner_comm _ _).trans (inner_flatProj_sharpProj _ _ _ _),
        add_zero, real_inner_self_eq_norm_sq]
    rw [inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, hi _ hvf_Hvs,
      hi _ hvf_dv, hi3]
  nlinarith [R.sharpProj_inner_hessianOp_ge hx v, norm_sq_eq_flatProj_add_sharpProj R.v_d x v,
    sq_nonneg ‖vs‖, sq_nonneg ‖vf‖, R.γ_pos, R.γ_flat_nonneg]

private lemma varOp_continuousOn {d : ℕ} (R : RiverValleyLandscape d) :
    ContinuousOn (varOp R) R.U :=
  ((((show ContinuousOn (hessianOp R.L) R.U from (show hessianOp R.L = fderiv ℝ (gradient R.L)
    from funext (hessianOp_def R.L)) ▸ ((gradient_contDiff_two R).continuous_fderiv
      (by norm_num)).continuousOn).clm_comp R.contDiffOn_sharpProj.continuousOn).sub
    ((R.v_d_smooth.continuousOn.inner (𝕜 := ℝ) (gradient_contDiff_two R).continuous.continuousOn
      ).smul ((R.v_d_smooth.continuousOn_fderiv_of_isOpen R.U_open le_rfl).clm_comp
      R.contDiffOn_sharpProj.continuousOn))).add
    ((continuousOn_const : ContinuousOn (fun _ ↦ R.γ) R.U).smul R.contDiffOn_flatProj.continuousOn))

private lemma spinOp_continuousOn {d : ℕ} (R : RiverValleyLandscape d) :
    ContinuousOn (spinOp R) R.U :=
  ((R.v_d_smooth.continuousOn).inner (𝕜 := ℝ) (gradient_contDiff_two
    R).continuous.continuousOn).smul (R.v_d_smooth.continuousOn_fderiv_of_isOpen R.U_open le_rfl)

private lemma clm_le_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E →L[ℝ] E) {C : ℝ} (hA : ‖A‖ ≤ C) (v w : E) : ‖A v w‖ ≤ C * ‖v‖ * ‖w‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
    (norm_nonneg _))

private lemma hasDerivWithinAt_variational_split {d : ℕ} {R : RiverValleyLandscape d}
    {w : EuclideanSpace ℝ (Fin d)} (tb : TrapBall R w)
    {y u : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Metric.ball w tb.δ₀) {t : ℝ} (ht : 0 ≤ t) :
    let φ := projFlow R y
    let ξ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ fderiv ℝ (fun z ↦ projFlow R z s) y u
    let zf := fun s ↦ flatProj R.v_d (φ s) (ξ s); let zs := fun s ↦ sharpProj R.v_d (φ s) (ξ s)
    let zf' := fderiv ℝ (flatProj R.v_d) (φ t) (projVecField R (φ t)) (ξ t) +
      ⟪fderiv ℝ R.v_d (φ t) (ξ t), sharpProj R.v_d (φ t) (gradient R.L (φ t))⟫ • R.v_d (φ t)
    let zs' := -varOp R (φ t) (zs t) +
      fderiv ℝ (sharpProj R.v_d) (φ t) (projVecField R (φ t)) (ξ t) + spinOp R (φ t) (zf t)
    ContinuousOn ξ (Ici 0) ∧ HasDerivWithinAt zf zf' (Ici t) t ∧
    HasDerivWithinAt zs zs' (Ici t) t ∧
    ‖zf'‖ ≤ (R.κ * R.γ / R.g_max) * ‖projVecField R (φ t)‖ * ‖ξ t‖ ∧
    ⟪zs t, zs'⟫ ≤ -R.γ * ‖zs t‖ ^ 2 +
      ((R.κ * R.γ / (2 * R.g_max)) * ‖projVecField R (φ t)‖ + R.κ * R.γ / 6) * ‖ξ t‖ * ‖zs t‖ := by
  intro φ ξ zf zs zf' zs'; have hgl := tb.global hy
  have hξ_deriv : ∀ s ≥ 0, HasDerivWithinAt ξ (fderiv ℝ (projVecField R) (φ s) (ξ s)) (Ici 0) s :=
    fun s hs ↦ (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) u).hasFDerivAt
      |>.comp_hasDerivWithinAt s (hasDerivWithinAt_spatialDeriv_projFlow tb hy hs)
  have hφU : φ t ∈ R.U := (tb.sub_U hy) (hgl.2.1 t ht)
  have hφ_d := (hgl.2.2.1 t ht).hasDerivWithinAt (s := Ici t)
  have hξ_dt := (hξ_deriv t ht).mono (Ici_subset_Ici.mpr ht)
  have hvf_fderiv : fderiv ℝ (projVecField R) (φ t) (ξ t) =
      -(sharpProj R.v_d (φ t) (hessianOp R.L (φ t) (ξ t)) +
        fderiv ℝ (sharpProj R.v_d) (φ t) (ξ t) (gradient R.L (φ t))) := by
    rw [show projVecField R = -fun y ↦ sharpProj R.v_d y (gradient R.L y) from rfl,
      ((hasFDerivAt_sharpGrad R hφU).neg).fderiv]
    simp only [neg_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  have hvu := R.v_d_unit (φ t) hφU; have hperp := R.inner_v_d_fderiv_v_d hφU (ξ t)
  have hfs (v) : flatProj R.v_d (φ t) (sharpProj R.v_d (φ t) v) = 0 :=
    DFunLike.congr_fun (flatProj_comp_sharpProj R.v_d (φ t)) v
  have hss (v) : sharpProj R.v_d (φ t) (sharpProj R.v_d (φ t) v) = sharpProj R.v_d (φ t) v :=
    DFunLike.congr_fun (sharpProj_comp_sharpProj R.v_d (φ t)) v
  have hflat_ξ : flatProj R.v_d (φ t) (fderiv ℝ (projVecField R) (φ t) (ξ t)) =
      ⟪fderiv ℝ R.v_d (φ t) (ξ t), sharpProj R.v_d (φ t) (gradient R.L (φ t))⟫ • R.v_d (φ t) := by
    rw [hvf_fderiv, map_neg, map_add, hfs, zero_add, fderiv_sharpProj_eq_neg R hφU, neg_apply,
      neg_apply, map_neg, neg_neg, fderiv_flatProj_apply R hφU (ξ t) (gradient R.L (φ t)),
      map_add, map_smul, map_smul, flatProj_apply_of_norm_eq_one hvu (fderiv ℝ R.v_d (φ t) (ξ t)),
      hperp, zero_smul, smul_zero, zero_add, flatProj_apply_of_norm_eq_one hvu (R.v_d (φ t)),
      real_inner_self_eq_norm_sq, hvu, one_pow, one_smul]
    congr 1; nth_rw 1 [← flatProj_add_sharpProj R.v_d (φ t) (gradient R.L (φ t))]
    have hperp' : ⟪fderiv ℝ R.v_d (φ t) (ξ t), R.v_d (φ t)⟫ = 0 :=
      (real_inner_comm _ _).trans hperp
    rw [inner_add_right, flatProj_apply_of_norm_eq_one hvu _, inner_smul_right, hperp', mul_zero,
      zero_add]
  have hsharp_ξ : sharpProj R.v_d (φ t) (fderiv ℝ (projVecField R) (φ t) (ξ t)) =
      -hessianOp R.L (φ t) (zs t) +
        ⟪R.v_d (φ t), gradient R.L (φ t)⟫ • fderiv ℝ R.v_d (φ t) (ξ t) := by
    rw [hvf_fderiv, map_neg, map_add, hss, ← R.hessianOp_sharpProj_comm hφU (ξ t),
      fderiv_sharpProj_eq_neg R hφU, neg_apply, neg_apply, map_neg,
      fderiv_flatProj_apply R hφU (ξ t) (gradient R.L (φ t)), map_add, map_smul, map_smul,
      sharpProj_apply_of_norm_eq_one hvu (R.v_d (φ t)), real_inner_self_eq_norm_sq, hvu, one_pow,
      one_smul, sub_self, smul_zero, add_zero,
      sharpProj_apply_of_norm_eq_one hvu (fderiv ℝ R.v_d (φ t) (ξ t)), hperp, zero_smul,
      sub_zero]; abel
  have hzf_d : HasDerivWithinAt zf zf' (Ici t) t := by
    have h1 := ((R.differentiableAt_flatProj hφU).hasFDerivAt.comp_hasDerivWithinAt t
      hφ_d).clm_apply hξ_dt
    change HasDerivWithinAt zf (fderiv ℝ (flatProj R.v_d) (φ t) (projVecField R (φ t)) (ξ t) +
      flatProj R.v_d (φ t) (fderiv ℝ (projVecField R) (φ t) (ξ t))) (Ici t) t at h1
    rwa [hflat_ξ] at h1
  have hvar : -hessianOp R.L (φ t) (zs t) +
      ⟪R.v_d (φ t), gradient R.L (φ t)⟫ • fderiv ℝ R.v_d (φ t) (ξ t) =
      -varOp R (φ t) (zs t) + spinOp R (φ t) (zf t) := by
    simp only [varOp, spinOp, add_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_apply]
    rw [show sharpProj R.v_d (φ t) (zs t) = zs t from hss (ξ t),
      show flatProj R.v_d (φ t) (zs t) = 0 from hfs (ξ t), smul_zero, add_zero,
      sub_eq_add_neg, neg_add, neg_neg, add_assoc, ← smul_add, ← map_add, add_comm (zs t) (zf t),
      flatProj_add_sharpProj]
  have hzs_d : HasDerivWithinAt zs zs' (Ici t) t := by
    have h1 := ((R.differentiableAt_sharpProj hφU).hasFDerivAt.comp_hasDerivWithinAt t
      hφ_d).clm_apply hξ_dt
    change HasDerivWithinAt zs (fderiv ℝ (sharpProj R.v_d) (φ t) (projVecField R (φ t)) (ξ t) +
      sharpProj R.v_d (φ t) (fderiv ℝ (projVecField R) (φ t) (ξ t))) (Ici t) t at h1
    rw [hsharp_ξ, hvar] at h1; exact h1.congr_deriv (by dsimp only [zs']; abel)
  have hzf_bd : ‖zf'‖ ≤ (R.κ * R.γ / R.g_max) * ‖projVecField R (φ t)‖ * ‖ξ t‖ := by
    have hdv := (ContinuousLinearMap.le_opNorm _ (ξ t)).trans
      (mul_le_mul_of_nonneg_right (R.item3_spin (φ t) hφU).1 (norm_nonneg _))
    have h2 : ‖⟪fderiv ℝ R.v_d (φ t) (ξ t), sharpProj R.v_d (φ t) (gradient R.L (φ t))⟫ •
        R.v_d (φ t)‖ ≤ (R.κ * R.γ / (2 * R.g_max)) * ‖projVecField R (φ t)‖ * ‖ξ t‖ := by
      rw [norm_smul, hvu, mul_one, Real.norm_eq_abs, projVecField_def, norm_neg]
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right hdv (norm_nonneg _)).trans_eq (by ring))
    exact (norm_add_le _ _).trans ((add_le_add (clm_le_mul _ (R.norm_fderiv_flatProj_le hφU)
      (projVecField R (φ t)) (ξ t)) h2).trans_eq (by ring))
  have hzs_inner : ⟪zs t, zs'⟫ ≤ -R.γ * ‖zs t‖ ^ 2 +
      ((R.κ * R.γ / (2 * R.g_max)) * ‖projVecField R (φ t)‖ + R.κ * R.γ / 6) * ‖ξ t‖ * ‖zs t‖ := by
    have hspin1 : ⟪zs t, fderiv ℝ (sharpProj R.v_d) (φ t) (projVecField R (φ t)) (ξ t)⟫ ≤
        (R.κ * R.γ / (2 * R.g_max)) * ‖projVecField R (φ t)‖ * ‖ξ t‖ * ‖zs t‖ :=
      (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (clm_le_mul _
        (R.norm_fderiv_sharpProj_le hφU) (projVecField R (φ t)) (ξ t))
        (norm_nonneg _)).trans_eq (by ring))
    have hspin2 : ⟪zs t, ⟪R.v_d (φ t), gradient R.L (φ t)⟫ • fderiv ℝ R.v_d (φ t) (ξ t)⟫ ≤
        (R.κ * R.γ / 6) * ‖ξ t‖ * ‖zs t‖ :=
      (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (spin_term_le R hφU (ξ t))
        (norm_nonneg _)).trans_eq (by ring))
    rw [show zs' = (-hessianOp R.L (φ t) (zs t) + ⟪R.v_d (φ t), gradient R.L (φ t)⟫ •
        fderiv ℝ R.v_d (φ t) (ξ t)) + fderiv ℝ (sharpProj R.v_d) (φ t) (projVecField R (φ t))
        (ξ t) by dsimp only [zs']; rw [hvar]; abel, inner_add_right, inner_add_right,
      inner_neg_right]
    nlinarith [R.sharpProj_inner_hessianOp_ge hφU (ξ t), R.γ_flat_nonneg, sq_nonneg ‖zs t‖]
  exact ⟨fun s hs ↦ (hξ_deriv s hs).continuousWithinAt, hzf_d, hzs_d, hzf_bd, hzs_inner⟩

private lemma variational_bounds_on_ball {d : ℕ} {R : RiverValleyLandscape d}
    {w : Euc d} (tb : TrapBall R w) {y u : Euc d} (hy : y ∈ Metric.ball w tb.δ₀) :
    let φ := projFlow R y; let ξ : ℝ → Euc d := fun s ↦ fderiv ℝ (fun z ↦ projFlow R z s) y u
    let zf : ℝ → Euc d := fun s ↦ flatProj R.v_d (φ s) (ξ s)
    let zs : ℝ → Euc d := fun s ↦ sharpProj R.v_d (φ s) (ξ s)
    (∀ t ≥ 0, ‖ξ t‖ ≤ 1.05 * ‖u‖) ∧
    (∀ s ≥ 0, ∀ t ≥ s, ‖zf t - zf s‖ ≤ 1.1 * R.κ * ‖u‖ * Real.exp (-0.99 * R.γ * s)) ∧
    (∀ t ≥ 0, ‖zf t - flatProj R.v_d y u‖ ≤ 1.1 * R.κ * ‖u‖) ∧
    (∀ t ≥ 0, ‖zs t‖ ≤ R.κ * ‖u‖ + Real.exp (-0.4 * R.γ * t) * ‖u‖) := by
  intro φ ξ zf zs; have hgl := tb.global hy
  have hsp (s : ℝ) (hs : 0 ≤ s) := hasDerivWithinAt_variational_split tb (u := u) hy hs
  have hκ_le : R.κ ≤ 1 / 200 := (R.κ_le_inv_200_pow_32 (tb.hU hy)).trans (by norm_num)
  have hgs_lt : ‖sharpProj R.v_d y (gradient R.L y)‖ < R.g_max := (tb.hball y hy).1
  have hξ0 : ξ 0 = u := by
    simp [ξ, show (fun z ↦ projFlow R z 0) = id from funext (projFlow_zero R)]
  have hφ_c : ContinuousOn φ (Ici 0) := fun s hs ↦ (hgl.2.2.1 s hs).continuousAt.continuousWithinAt
  have hξ_c : ContinuousOn ξ (Ici 0) := (hsp 0 le_rfl).1
  have hzf_c : ContinuousOn zf (Ici 0) := (R.contDiffOn_flatProj.continuousOn.comp hφ_c
    fun s hs ↦ (tb.sub_U hy) (hgl.2.1 s hs)).clm_apply hξ_c
  have hzs_c : ContinuousOn zs (Ici 0) := (R.contDiffOn_sharpProj.continuousOn.comp hφ_c
    fun s hs ↦ (tb.sub_U hy) (hgl.2.1 s hs)).clm_apply hξ_c
  have hc₀_nn : 0 ≤ R.κ * R.γ / R.g_max := by positivity [R.κ_nonneg, R.γ_pos.le, R.g_max_pos.le]
  have hcoef_le (s : ℝ) (hs : 0 ≤ s) : (R.κ * R.γ / (2 * R.g_max)) * ‖projVecField R (φ s)‖ +
      R.κ * R.γ / 6 ≤ (2 / 3 : ℝ) * R.κ * R.γ := by
    have hφ'_le : ‖projVecField R (φ s)‖ ≤ R.g_max := by
      rw [projVecField_def, norm_neg]
      exact (hgl.2.2.2.1 s hs).trans ((mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [R.γ_pos]))).trans hgs_lt.le)
    linarith [(mul_le_mul_of_nonneg_left hφ'_le (by positivity [R.κ_nonneg, R.γ_pos.le,
      R.g_max_pos.le])).trans_eq (by field_simp [R.g_max_pos.ne'] : (R.κ * R.γ / (2 * R.g_max)) *
      R.g_max = R.κ * R.γ / 2)]
  have hzf_int (C s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (hC : ∀ r ∈ Ico s t, ‖ξ r‖ ≤ C)
      (hCnn : 0 ≤ C) : ‖zf t - zf s‖ ≤ (R.κ * C / 0.99) * Real.exp (-0.99 * R.γ * s) := by
    have hbd := norm_sub_le_exp_integral (C := R.κ * R.γ * C)
      (by linarith [R.γ_pos] : 0 < 0.99 * R.γ) hst
      (hzf_c.mono fun r hr ↦ hs.trans hr.1) (fun r hr ↦ (hsp r (hs.trans hr.1)).2.1)
      fun r hr ↦ by
        have hr0 := hs.trans hr.1; have h1 := (hsp r hr0).2.2.2.1
        rw [projVecField_def, norm_neg] at h1
        have hle1 : ‖sharpProj R.v_d (φ r) (gradient R.L (φ r))‖ ≤
            Real.exp (-(0.99 * R.γ) * r) * R.g_max := by
          simpa [neg_mul] using (hgl.2.2.2.1 r hr0).trans
            (mul_le_mul_of_nonneg_left hgs_lt.le (Real.exp_pos _).le)
        exact h1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hle1 hc₀_nn) (hC r hr)
          (norm_nonneg _) (mul_nonneg hc₀_nn (by positivity [R.g_max_pos.le]))).trans_eq
          (by field_simp [R.g_max_pos.ne']))
    rw [show (R.κ * R.γ * C) / (0.99 * R.γ) = R.κ * C / 0.99 by field_simp [R.γ_pos.ne']] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left (by
      rw [neg_mul, neg_mul, show -(0.99 * R.γ * s) = -0.99 * R.γ * s by ring]
      exact sub_le_self _ (Real.exp_pos _).le) (by positivity [R.κ_nonneg, hCnn]))
  have hM (t : ℝ) (ht : 0 ≤ t) : ‖ξ t‖ ≤ 1.05 * ‖u‖ := by
    let T := max t 1; have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨tm, htm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, hT_pos.le⟩
      (hξ_c.mono Icc_subset_Ici_self).norm; let Mv := ‖ξ tm‖
    have hzf_tm : ‖zf tm‖ ≤ ‖zf 0‖ + 1.02 * R.κ * Mv := by
      have h1 := hzf_int Mv 0 tm le_rfl htm.1 (fun r hr ↦ hmax ⟨hr.1, hr.2.le.trans htm.2⟩)
        (norm_nonneg _)
      rw [mul_zero, Real.exp_zero, mul_one, le_div_iff₀ (by norm_num)] at h1
      exact (norm_le_norm_sub_add (zf tm) (zf 0)).trans
        (by linarith [mul_nonneg R.κ_nonneg (norm_nonneg (ξ tm))])
    have hzs_tm : ‖zs tm‖ ≤ ‖zs 0‖ + R.κ * Mv := by
      let B0 := max ‖zs 0‖ (R.κ * Mv)
      have hIco : ∀ s ∈ Ico 0 T, ‖zs s‖ ^ 2 ≤ B0 ^ 2 := ODE.le_of_hasDerivWithinAt_nonpos_of_gt
        (fun r hr ↦ ((hzs_c r hr.1).mono Ico_subset_Ici_self).norm.pow 2)
        (fun s hs ↦ ODE.hasDerivWithinAt_norm_sq (hsp s hs.1).2.2.1)
        (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2) fun s hs hgt ↦ by
        have hKM : R.κ * Mv < ‖zs s‖ :=
          (le_max_right _ _).trans_lt (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hgt)
        have hcross : ((R.κ * R.γ / (2 * R.g_max)) * ‖projVecField R (φ s)‖ + R.κ * R.γ / 6) *
            ‖ξ s‖ ≤ R.γ * ‖zs s‖ := by
          have hKM_γ : R.γ * (R.κ * Mv) ≤ R.γ * ‖zs s‖ :=
            mul_le_mul_of_nonneg_left hKM.le R.γ_pos.le; have hκMv_nn : 0 ≤ R.κ * R.γ * Mv :=
            mul_nonneg (mul_nonneg R.κ_nonneg R.γ_pos.le) (norm_nonneg _)
          have h1 := mul_le_mul (hcoef_le s hs.1) (hmax (Ico_subset_Icc_self hs) : ‖ξ s‖ ≤ Mv)
            (norm_nonneg _) (by positivity [R.κ_nonneg, R.γ_pos.le, R.g_max_pos.le]); linarith
        nlinarith [(hsp s hs.1).2.2.2.2, mul_le_mul_of_nonneg_right hcross (norm_nonneg (zs s)),
          sq_nonneg ‖zs s‖]
      have hsq : ‖zs tm‖ ^ 2 ≤ B0 ^ 2 := htm.2.lt_or_eq.elim (fun h ↦ hIco tm ⟨htm.1, h⟩)
        fun h ↦ h ▸ le_of_tendsto ((((hzs_c T hT_pos.le).continuousAt
          (Ici_mem_nhds hT_pos)).norm.pow 2).tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_of_mem (Ioo_mem_nhdsLT hT_pos) fun r hr ↦ hIco r ⟨hr.1.le, hr.2⟩)
      exact (le_of_sq_le_sq hsq (le_max_of_le_left (norm_nonneg _))).trans
        (max_le (by linarith [mul_nonneg R.κ_nonneg (norm_nonneg (ξ tm))])
          (by linarith [norm_nonneg (zs 0)]))
    have htm_sq : Mv ^ 2 ≤ ‖u‖ ^ 2 + 4.04 * R.κ * ‖u‖ * Mv + 2.05 * R.κ ^ 2 * Mv ^ 2 := by
      have hptm : Mv ^ 2 = ‖zf tm‖ ^ 2 + ‖zs tm‖ ^ 2 := norm_sq_eq_flatProj_add_sharpProj _ _ _
      have hp0 : ‖u‖ ^ 2 = ‖zf 0‖ ^ 2 + ‖zs 0‖ ^ 2 := hξ0 ▸ norm_sq_eq_flatProj_add_sharpProj _ _ _
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hzf_tm 2, pow_le_pow_left₀ (norm_nonneg _) hzs_tm
        2, show ‖zf 0‖ ≤ ‖u‖ from hξ0 ▸ norm_flatProj_apply_le _ _ _, show ‖zs 0‖ ≤ ‖u‖ from
        hξ0 ▸ norm_sharpProj_apply_le _ _ _, mul_nonneg R.κ_nonneg (norm_nonneg (ξ tm)),
        sq_nonneg (R.κ * Mv)]
    have hMv_sq : Mv ^ 2 ≤ (1.05 * ‖u‖) ^ 2 := by
      have : 4.04 * R.κ * ‖u‖ * Mv ≤ 0.03 * ‖u‖ * Mv := by gcongr; linarith
      have : 2.05 * R.κ ^ 2 * Mv ^ 2 ≤ 0.0001 * Mv ^ 2 := by gcongr; nlinarith [R.κ_nonneg]
      nlinarith [sq_nonneg (‖u‖ - Mv)]
    exact (hmax ⟨ht, le_max_left _ _⟩).trans (le_of_sq_le_sq hMv_sq (by positivity [norm_nonneg u]))
  have hzf_cauchy (s : ℝ) (hs : 0 ≤ s) (t : ℝ) (hst : s ≤ t) :
      ‖zf t - zf s‖ ≤ 1.1 * R.κ * ‖u‖ * Real.exp (-0.99 * R.γ * s) :=
    (hzf_int (1.05 * ‖u‖) s t hs hst (fun r hr ↦ hM r (hs.trans hr.1))
      (by positivity [norm_nonneg u])).trans (mul_le_mul_of_nonneg_right
      (by rw [div_le_iff₀ (by norm_num)]; linarith [mul_nonneg R.κ_nonneg (norm_nonneg u)])
      (Real.exp_pos _).le)
  have hzf_0 (t : ℝ) (ht : 0 ≤ t) : ‖zf t - flatProj R.v_d y u‖ ≤ 1.1 * R.κ * ‖u‖ := by
    simpa [show zf 0 = flatProj R.v_d y u by simp [zf, φ, projFlow_zero, hξ0]] using
      hzf_cauchy 0 le_rfl t ht
  have hzs_exp (t : ℝ) (ht : 0 ≤ t) : ‖zs t‖ ≤ R.κ * ‖u‖ + Real.exp (-0.4 * R.γ * t) * ‖u‖ := by
    have hW := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg (V := fun s ↦ ‖zs s‖ ^ 2)
      (μ := 0.8 * R.γ) (c := 0.7 * R.γ * (R.κ * ‖u‖) ^ 2) (by linarith [R.γ_pos])
      (fun r hr ↦ (hzs_c r hr).norm.pow 2) (fun s hs ↦ ODE.hasDerivWithinAt_norm_sq
      (hsp s hs).2.2.1) (fun s hs ↦ by
        have hcross := (mul_le_mul_of_nonneg_right (mul_le_mul (hcoef_le s hs) (hM s hs)
          (norm_nonneg _) (by positivity [R.κ_nonneg, R.γ_pos.le, R.g_max_pos.le]))
          (norm_nonneg (zs s))).trans_eq (show
            (2 / 3 * R.κ * R.γ * (1.05 * ‖u‖)) * ‖zs s‖ = 0.7 * R.γ * (R.κ * ‖u‖) * ‖zs s‖
            by ring); have halg : 0 ≤ R.γ * (0.5 * ‖zs s‖ ^ 2 + 0.7 * (‖zs s‖ - R.κ * ‖u‖) ^ 2) :=
          mul_nonneg R.γ_pos.le (by positivity)
        have h1 := (hsp s hs).2.2.2.2; dsimp only [φ, ξ, zf, zs] at h1 hcross halg ⊢; linarith) ht
    have hzs0_eq : zs 0 = sharpProj R.v_d y u := by simp [zs, φ, projFlow_zero, hξ0]
    have hzs0 : ‖zs 0‖ ≤ ‖u‖ := hzs0_eq ▸ norm_sharpProj_apply_le _ _ _
    have hc_div : 0.7 * R.γ * (R.κ * ‖u‖) ^ 2 / (0.8 * R.γ) ≤ (R.κ * ‖u‖) ^ 2 := by
      rw [show 0.7 * R.γ * (R.κ * ‖u‖) ^ 2 / (0.8 * R.γ) = (7 / 8 : ℝ) * (R.κ * ‖u‖) ^ 2 by
        field_simp [R.γ_pos.ne']; ring]; nlinarith [sq_nonneg (R.κ * ‖u‖)]
    have hexp_sq : Real.exp (-(0.8 * R.γ) * t) = (Real.exp (-0.4 * R.γ * t)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_le := Real.exp_le_one_iff.mpr (by nlinarith [R.γ_pos, ht] : -(0.8 * R.γ) * t ≤ 0)
    have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hzs0 2)
      (Real.exp_pos (-(0.8 * R.γ) * t)).le
    have h2 : 0.7 * R.γ * (R.κ * ‖u‖) ^ 2 / (0.8 * R.γ) * (1 - Real.exp (-(0.8 * R.γ) * t)) ≤
        (R.κ * ‖u‖) ^ 2 := (mul_le_mul_of_nonneg_right hc_div (sub_nonneg.mpr hexp_le)).trans
      (mul_le_of_le_one_right (sq_nonneg _) (by linarith [Real.exp_pos (-(0.8 * R.γ) * t)]))
    have h3 := mul_nonneg (mul_nonneg R.κ_nonneg (norm_nonneg u))
      (mul_nonneg (Real.exp_pos (-0.4 * R.γ * t)).le (norm_nonneg u))
    exact le_of_sq_le_sq (by nlinarith [h1, h2, h3, hexp_sq])
      (by positivity [R.κ_nonneg, norm_nonneg u])
  exact ⟨hM, hzf_cauchy, hzf_0, hzs_exp⟩

private lemma sharpVar_le_two_norm {d : ℕ} {R : RiverValleyLandscape d}
    {w : Euc d} (tb : TrapBall R w) {y u : Euc d} (hy : y ∈ Metric.ball w tb.δ₀)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖sharpProj R.v_d (projFlow R y r) (fderiv ℝ (fun z ↦ projFlow R z r) y u)‖ ≤ 2 * ‖u‖ := by
  have h1 := (variational_bounds_on_ball tb (u := u) hy).2.2.2 r hr
  have hκ : R.κ ≤ 1 / 200 := (R.κ_le_inv_200_pow_32 (tb.hU hy)).trans (by norm_num)
  have h2 := mul_le_of_le_one_left (norm_nonneg u) (Real.exp_le_one_iff.mpr
    (by nlinarith [R.γ_pos] : -0.4 * R.γ * r ≤ 0))
  linarith only [h1, h2, mul_le_of_le_one_left (norm_nonneg u) (hκ.trans (by norm_num))]

private lemma sharpVar_rem_bound {d : ℕ} {R : RiverValleyLandscape d}
    {w : Euc d} (tb : TrapBall R w) (u : Euc d) {δ_r η₁ η₂ Msp T : ℝ}
    (hδr : 0 < δ_r) (hMsp_nn : 0 ≤ Msp) (hT0 : 0 ≤ T)
    (hvar_mod : ∀ x ∈ Metric.closedBall w tb.r₁, ∀ y ∈ Metric.closedBall w tb.r₁,
      dist x y < η₁ → dist (varOp R x) (varOp R y) < δ_r / (3 * max (2 * ‖u‖) 1))
    (hspin_mod : ∀ x ∈ Metric.closedBall w tb.r₁, ∀ y ∈ Metric.closedBall w tb.r₁,
      dist x y < η₂ → dist (spinOp R x) (spinOp R y) < δ_r / (6 * max (2 * ‖u‖) 1))
    (hMsp : ∀ x ∈ Metric.closedBall w tb.r₁, ‖spinOp R x‖ ≤ Msp)
    (hT1 : (2 * R.g_max / R.γ) * Real.exp (-((R.γ + 2 * R.γ_flat) / 2) * T) < min η₁ η₂)
    (hT2 : (R.κ * R.γ / 2 * (1.05 * ‖u‖)) * Real.exp (-(0.99 * R.γ) * T) ≤ δ_r / 6)
    (hT3 : (Msp * (1.1 * R.κ * ‖u‖)) * Real.exp (-(0.99 * R.γ) * T) ≤ δ_r / 6)
    {s h : ℝ} (hs : T ≤ s) (hh : 0 ≤ h) {y : Euc d} (hy : y ∈ Metric.ball w tb.δ₀) :
    let φ := projFlow R y; let J := fun t ↦ fderiv ℝ (fun z ↦ projFlow R z t) y u
    let zf := fun t ↦ flatProj R.v_d (φ t) (J t); let zs := fun t ↦ sharpProj R.v_d (φ t) (J t)
    ‖(varOp R (φ s) - varOp R (φ (s + h))) (zs (s + h)) +
      (fderiv ℝ (sharpProj R.v_d) (φ (s + h)) (projVecField R (φ (s + h))) (J (s + h)) -
        fderiv ℝ (sharpProj R.v_d) (φ s) (projVecField R (φ s)) (J s)) +
      (spinOp R (φ (s + h)) (zf (s + h)) - spinOp R (φ s) (zf s))‖ ≤ δ_r := by
  intro φ J zf zs
  let C₁ := max (2 * ‖u‖) 1; have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hs0 : 0 ≤ s := hT0.trans hs; have hsh0 : 0 ≤ s + h := add_nonneg hs0 hh
  have hgl := tb.global hy; have hbd := variational_bounds_on_ball tb (u := u) hy; dsimp only at hbd
  have hφs_K : φ s ∈ Metric.closedBall w tb.r₁ := (tb.hball y hy).2 (hgl.2.1 s hs0)
  have hφsh_K : φ (s + h) ∈ Metric.closedBall w tb.r₁ := (tb.hball y hy).2 (hgl.2.1 (s + h) hsh0)
  have hdist_le : dist (φ s) (φ (s + h)) < min η₁ η₂ := by
    rw [dist_comm, dist_eq_norm]
    have hnum : 2 * ‖sharpProj R.v_d y (gradient R.L y)‖ / (R.γ + 2 * R.γ_flat) ≤
        2 * R.g_max / R.γ := (div_le_div_of_nonneg_right (by gcongr; exact (tb.hball y hy).1.le)
      (by linarith [R.γ_pos, R.γ_flat_nonneg])).trans (div_le_div_of_nonneg_left
      (by positivity [R.g_max_pos.le]) R.γ_pos (by linarith [R.γ_flat_nonneg]))
    exact ((hgl.2.2.2.2.1 s hs0 (s + h) (le_add_of_nonneg_right hh)).trans (mul_le_mul hnum
      ((sub_le_self _ (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr
        (by nlinarith [R.γ_pos, R.γ_flat_nonneg]))) (sub_nonneg.mpr (Real.exp_le_exp.mpr
        (by nlinarith [R.γ_pos, R.γ_flat_nonneg]))) (by positivity [R.γ_pos.le,
        R.g_max_pos.le]))).trans_lt hT1
  have hzs_le : ‖zs (s + h)‖ ≤ C₁ := (sharpVar_le_two_norm tb hy hsh0).trans (le_max_left _ _)
  have hzf_le : ‖zf (s + h)‖ ≤ C₁ := by
    have hκ : R.κ ≤ 1 / 200 := (R.κ_le_inv_200_pow_32 (tb.hU hy)).trans (by norm_num)
    have hm := mul_le_of_le_one_left (norm_nonneg u) (by linarith only [hκ] : 1.1 * R.κ ≤ 1)
    exact (show ‖zf (s + h)‖ ≤ 2 * ‖u‖ by
      linarith only [norm_le_norm_sub_add (zf (s + h)) (flatProj R.v_d y u),
        hbd.2.2.1 (s + h) hsh0, norm_flatProj_apply_le R.v_d y u, hm]).trans (le_max_left _ _)
  have ht1 : ‖(varOp R (φ s) - varOp R (φ (s + h))) (zs (s + h))‖ ≤ δ_r / 3 := by
    have hmod := (hvar_mod _ hφs_K _ hφsh_K (hdist_le.trans_le (min_le_left _ _))).le
    rw [dist_eq_norm] at hmod
    exact (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul hmod hzs_le (norm_nonneg _)
      (by positivity)).trans_eq (by dsimp only [C₁]; field_simp [hC₁.ne']))
  have ht2_each (r : ℝ) (hrT : T ≤ r) :
      ‖fderiv ℝ (sharpProj R.v_d) (φ r) (projVecField R (φ r)) (J r)‖ ≤ δ_r / 6 := by
    have hr0 := hT0.trans hrT; have hc_nn : 0 ≤ R.κ * R.γ / (2 * R.g_max) :=
      by positivity [R.κ_nonneg, R.γ_pos.le, R.g_max_pos.le]
    have hφ'_le : ‖projVecField R (φ r)‖ ≤ R.g_max * Real.exp (-(0.99 * R.γ) * T) := by
      rw [projVecField_def, norm_neg]
      exact (hgl.2.2.2.1 r hr0).trans ((mul_le_mul (Real.exp_le_exp.mpr
        (by nlinarith [R.γ_pos] : -0.99 * R.γ * r ≤ -(0.99 * R.γ) * T)) (tb.hball y hy).1.le
        (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_comm _ _))
    exact (((clm_le_mul _ (R.norm_fderiv_sharpProj_le ((tb.sub_U hy) (hgl.2.1 r hr0)))
      (projVecField R (φ r)) (J r)).trans (mul_le_mul (mul_le_mul_of_nonneg_left hφ'_le hc_nn)
      (hbd.1 r hr0) (norm_nonneg _) (mul_nonneg hc_nn (by positivity [R.g_max_pos.le])))).trans_eq
      (by field_simp [R.g_max_pos.ne'])).trans hT2
  have ht2 : ‖fderiv ℝ (sharpProj R.v_d) (φ (s + h)) (projVecField R (φ (s + h))) (J (s + h)) -
      fderiv ℝ (sharpProj R.v_d) (φ s) (projVecField R (φ s)) (J s)‖ ≤ δ_r / 3 := (norm_sub_le _
    _).trans ((add_le_add (ht2_each (s + h) (by linarith)) (ht2_each s hs)).trans_eq (by ring))
  have ht3 : ‖spinOp R (φ (s + h)) (zf (s + h)) - spinOp R (φ s) (zf s)‖ ≤ δ_r / 3 := by
    rw [show spinOp R (φ (s + h)) (zf (s + h)) - spinOp R (φ s) (zf s) = (spinOp R (φ (s + h)) -
      spinOp R (φ s)) (zf (s + h)) + spinOp R (φ s) (zf (s + h) - zf s) by
      simp only [sub_apply, map_sub]; abel]
    refine (norm_add_le _ _).trans ((add_le_add (b := δ_r / 6) (d := δ_r / 6) ?_ ?_).trans_eq
      (by ring))
    · have hmod := (hspin_mod _ hφsh_K _ hφs_K
        (by rw [dist_comm]; exact hdist_le.trans_le (min_le_right _ _))).le
      rw [dist_eq_norm] at hmod
      exact (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul hmod hzf_le (norm_nonneg _)
        (by positivity)).trans_eq (by dsimp only [C₁]; field_simp [hC₁.ne']))
    · have hexp := Real.exp_le_exp.mpr
        (by nlinarith [R.γ_pos] : -0.99 * R.γ * s ≤ -(0.99 * R.γ) * T)
      exact ((ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (hMsp _ hφs_K)
        ((hbd.2.1 s hs0 (s + h) (le_add_of_nonneg_right hh)).trans (mul_le_mul_of_nonneg_left
          hexp (by positivity [R.κ_nonneg, norm_nonneg u]))) (norm_nonneg _) hMsp_nn).trans_eq
        (by ring))).trans hT3
  exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring)))

private lemma uniformCauchySeqOn_sharpVar {d : ℕ} {R : RiverValleyLandscape d}
    {w : Euc d} (tb : TrapBall R w) (u : Euc d) :
    UniformCauchySeqOn (fun t y ↦ sharpProj R.v_d (projFlow R y t)
      (fderiv ℝ (fun z ↦ projFlow R z t) y u)) atTop (Metric.ball w tb.δ₀) := by
  let J : ℝ → _ := fun t y ↦ fderiv ℝ (fun z ↦ projFlow R z t) y u
  let zf := fun y s ↦ flatProj R.v_d (projFlow R y s) (J s y)
  let zs := fun y s ↦ sharpProj R.v_d (projFlow R y s) (J s y)
  rw [Metric.uniformCauchySeqOn_iff]; intro ε hε; have hK₁_c := isCompact_closedBall w tb.r₁
  let δ_r := (R.γ * ε) / 4; have hδr_pos : 0 < δ_r := by positivity [R.γ_pos]
  let C₁ := max (2 * ‖u‖) 1; have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨η₁, hη₁, hvar_mod⟩ := Metric.uniformContinuousOn_iff.mp
    (hK₁_c.uniformContinuousOn_of_continuous ((varOp_continuousOn R).mono tb.hK₁U))
    (δ_r / (3 * C₁)) (div_pos hδr_pos (by positivity))
  obtain ⟨η₂, hη₂, hspin_mod⟩ := Metric.uniformContinuousOn_iff.mp
    (hK₁_c.uniformContinuousOn_of_continuous ((spinOp_continuousOn R).mono tb.hK₁U))
    (δ_r / (6 * C₁)) (div_pos hδr_pos (by positivity))
  obtain ⟨Msp0, hMsp0⟩ := hK₁_c.exists_bound_of_continuousOn ((spinOp_continuousOn R).mono tb.hK₁U)
  let Msp := max Msp0 0; have hMsp_nn : 0 ≤ Msp := le_max_right _ _
  have hMsp : ∀ x ∈ Metric.closedBall w tb.r₁, ‖spinOp R x‖ ≤ Msp :=
    fun x hx ↦ (hMsp0 x hx).trans (le_max_left _ _)
  have hc : 0 < 0.99 * R.γ := by linarith [R.γ_pos]
  have hμ : 0 < (R.γ + 2 * R.γ_flat) / 2 := by linarith [R.γ_pos, R.γ_flat_nonneg]
  obtain ⟨T, hT0, hT1, hT2, hT3⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((ev_mul_exp_lt hμ (2 * R.g_max / R.γ) (min η₁ η₂) (lt_min hη₁ hη₂)).and
      ((ev_mul_exp_le hc (R.κ * R.γ / 2 * (1.05 * ‖u‖)) (δ_r / 6) (by positivity)).and
        (ev_mul_exp_le hc (Msp * (1.1 * R.κ * ‖u‖)) (δ_r / 6) (by positivity))))).exists
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (ev_mul_exp_lt R.γ_pos
    ((4 * ‖u‖) ^ 2 * Real.exp (R.γ * T)) (ε ^ 2 / 4) (by positivity))
  refine ⟨max T T₂, fun m hm n hn y hy ↦ ?_⟩; wlog hmn : m ≤ n generalizing m n
  · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
  set h := n - m; have hh : 0 ≤ h := sub_nonneg.mpr hmn
  have hmT : T ≤ m := (le_max_left _ _).trans hm; have hmT₂ : T₂ ≤ m := (le_max_right _ _).trans hm
  have hgl := tb.global hy; let φ := projFlow R y
  let zsp : ℝ → Euc d := fun s ↦ -varOp R (φ s) (zs y s) +
    fderiv ℝ (sharpProj R.v_d) (φ s) (projVecField R (φ s)) (J s y) + spinOp R (φ s) (zf y s)
  let e : ℝ → Euc d := fun s ↦ zs y (s + h) - zs y s
  let e' : ℝ → Euc d := fun s ↦ zsp (s + h) - zsp s
  have hzs_c : ContinuousOn (zs y) (Ici 0) := (R.contDiffOn_sharpProj.continuousOn.comp
    (fun s hs ↦ (hgl.2.2.1 s hs).continuousAt.continuousWithinAt) fun s hs ↦ (tb.sub_U hy)
    (hgl.2.1 s hs)).clm_apply (hasDerivWithinAt_variational_split tb (u := u) hy le_rfl).1
  have he_c : ContinuousOn e (Ici T) := (hzs_c.comp (continuous_id.add continuous_const
    ).continuousOn fun s hs ↦ add_nonneg (hT0.trans hs) hh).sub (hzs_c.mono fun s hs ↦ hT0.trans hs)
  have hW := ODE.le_affine_exp_of_hasDerivWithinAt_le (V := fun s ↦ ‖e s‖ ^ 2)
    (V' := fun s ↦ 2 * ⟪e s, e' s⟫) (a := T) (μ := R.γ) (c := R.γ * ε ^ 2 / 4) R.γ_pos
    (fun r hr ↦ (he_c r hr).norm.pow 2) (fun s hs ↦ by
      have hsp1 := (hasDerivWithinAt_variational_split tb (u := u) hy
        (add_nonneg (hT0.trans hs) hh)).2.2.1
      have hsp0 := (hasDerivWithinAt_variational_split tb (u := u) hy (hT0.trans hs)).2.2.1
      have hshift : HasDerivWithinAt (fun x : ℝ ↦ x + h) 1 (Ici s) s :=
        ((hasDerivAt_id' s).add_const h).hasDerivWithinAt
      have hzs_sh : HasDerivWithinAt (fun x ↦ zs y (x + h)) (zsp (s + h)) (Ici s) s := by
        have h1 := hsp1.scomp s hshift (fun _ hx ↦ by simp only [Set.mem_Ici] at hx ⊢; linarith)
        rw [one_smul] at h1; exact h1
      exact ODE.hasDerivWithinAt_norm_sq (hzs_sh.sub hsp0)) fun s hs ↦ by
      have hφU : φ s ∈ R.U := (tb.sub_U hy) (hgl.2.1 s (hT0.trans hs))
      set rem := (varOp R (φ s) - varOp R (φ (s + h))) (zs y (s + h)) +
        (fderiv ℝ (sharpProj R.v_d) (φ (s + h)) (projVecField R (φ (s + h))) (J (s + h) y) -
          fderiv ℝ (sharpProj R.v_d) (φ s) (projVecField R (φ s)) (J s y)) +
        (spinOp R (φ (s + h)) (zf y (s + h)) - spinOp R (φ s) (zf y s))
      have hrem := sharpVar_rem_bound tb u hδr_pos hMsp_nn hT0 hvar_mod hspin_mod hMsp
        hT1 hT2 hT3 hs hh hy
      have hinner1 : ⟪e s, -varOp R (φ s) (e s)⟫ ≤ -0.99 * R.γ * ‖e s‖ ^ 2 := by
        rw [inner_neg_right]; linarith only [varOp_inner_ge R hφU (e s)]
      have hc1 : 2 * ⟪e s, rem⟫ ≤ 2 * (‖e s‖ * δ_r) := mul_le_mul_of_nonneg_left
        ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hrem (norm_nonneg _))) two_pos.le
      have hc2 : 2 * (‖e s‖ * δ_r) ≤ 0.98 * R.γ * ‖e s‖ ^ 2 + R.γ * ε ^ 2 / 4 := by
        refine le_of_mul_le_mul_left ?_ (by positivity [R.γ_pos] : 0 < 0.98 * R.γ)
        have hδsq : 4 * δ_r ^ 2 = R.γ * (R.γ * ε ^ 2 / 4) := by dsimp [δ_r]; ring
        nlinarith only [sq_nonneg (0.98 * R.γ * ‖e s‖ - δ_r), sq_nonneg δ_r, hδsq]
      rw [show e' s = -varOp R (φ s) (e s) + rem by
        simp only [e, e', zsp, rem, map_sub, sub_apply]; abel, inner_add_right, mul_add]
      linarith only [hinner1, hc1, hc2, sq_nonneg ‖e s‖, R.γ_pos]
    hmT
  have heT : ‖e T‖ ≤ 4 * ‖u‖ := (norm_sub_le _ _).trans
    ((add_le_add (sharpVar_le_two_norm tb hy (add_nonneg hT0 hh))
      (sharpVar_le_two_norm tb hy hT0)).trans_eq (by ring))
  have hE_lt : (4 * ‖u‖) ^ 2 * Real.exp (-R.γ * (m - T)) < ε ^ 2 / 4 := by
    have h1 := hT₂ m hmT₂
    rwa [mul_assoc, ← Real.exp_add, show R.γ * T + -R.γ * m = -R.γ * (m - T) by ring] at h1
  have hdiv : (R.γ * ε ^ 2 / 4) / R.γ * (1 - Real.exp (-R.γ * (m - T))) ≤ ε ^ 2 / 4 := by
    rw [show R.γ * ε ^ 2 / 4 / R.γ = ε ^ 2 / 4 by field_simp [R.γ_pos.ne']]
    nlinarith only [sq_nonneg ε, Real.exp_pos (-R.γ * (m - T))]
  have hsq_lt : ‖e m‖ ^ 2 < ε ^ 2 := by
    have heT_sq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) heT 2)
      (Real.exp_pos (-R.γ * (m - T))).le; linarith only [hW, heT_sq, hdiv, hE_lt, sq_pos_of_pos hε]
  have hnorm_lt : ‖zs y (m + (n - m)) - zs y m‖ < ε := lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt
  rw [add_sub_cancel] at hnorm_lt; rwa [dist_comm, dist_eq_norm]

private lemma tendstoUniformlyOn_spatialDeriv {d : ℕ} {R : RiverValleyLandscape d}
    {w : Euc d} (tb : TrapBall R w) : ∃ J_inf : Euc d → Euc d →L[ℝ] Euc d,
      TendstoUniformlyOn (fun t y ↦ fderiv ℝ (fun z ↦ projFlow R z t) y)
        J_inf atTop (Metric.ball w tb.δ₀) ∧
      ∀ u : Euc d, ‖J_inf w u - flatProj R.v_d w u‖ ≤ 5 * R.κ * ‖u‖ := by
  let J : ℝ → _ := fun t y ↦ fderiv ℝ (fun z ↦ projFlow R z t) y
  let zf := fun u y s ↦ flatProj R.v_d (projFlow R y s) (J s y u)
  let zs := fun u y s ↦ sharpProj R.v_d (projFlow R y s) (J s y u)
  have hzf_uc (u : Euc d) : UniformCauchySeqOn (fun t y ↦ zf u y t) atTop (Metric.ball w tb.δ₀) :=
    Metric.uniformCauchySeqOn_iff.mpr fun ε hε ↦ by
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (ev_mul_exp_lt
        (by linarith [R.γ_pos] : 0 < 0.99 * R.γ) (1.1 * R.κ * ‖u‖) ε hε)
      refine ⟨max T₀ 0, fun m hm n hn y hy ↦ ?_⟩; wlog hmn : m ≤ n generalizing m n
      · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
      have hlt0 := hT₀ m ((le_max_left _ _).trans hm)
      rw [show -(0.99 * R.γ) * m = -0.99 * R.γ * m by ring] at hlt0; rw [dist_comm, dist_eq_norm]
      exact ((variational_bounds_on_ball tb hy (u := u)).2.1 m ((le_max_right _ _).trans hm) n
        hmn).trans_lt hlt0
  have hJ_vec_unif (u : Euc d) : ∃ Lu : Euc d → Euc d,
    TendstoUniformlyOn (fun t y ↦ J t y u) Lu atTop (Metric.ball w tb.δ₀) := by
    have hF_uc : UniformCauchySeqOn (fun t y ↦ J t y u) atTop (Metric.ball w tb.δ₀) :=
      Metric.uniformCauchySeqOn_iff.mpr fun ε hε ↦ by
        obtain ⟨N₁, hN₁⟩ := Metric.uniformCauchySeqOn_iff.mp (hzf_uc u) (ε / 2) (half_pos hε)
        obtain ⟨N₂, hN₂⟩ := Metric.uniformCauchySeqOn_iff.mp
          (uniformCauchySeqOn_sharpVar tb u) (ε / 2) (half_pos hε)
        refine ⟨max N₁ N₂, fun m hm n hn y hy ↦ ?_⟩
        rw [dist_eq_norm, ← flatProj_add_sharpProj R.v_d (projFlow R y m) (J m y u),
          ← flatProj_add_sharpProj R.v_d (projFlow R y n) (J n y u),
          show zf u y m + zs u y m - (zf u y n + zs u y n) =
            (zf u y m - zf u y n) + (zs u y m - zs u y n) by dsimp [zf, zs]; abel]
        have h1 := hN₁ m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn) y hy
        have h2 := hN₂ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn) y hy
        rw [dist_eq_norm] at h1 h2; exact (norm_add_le _ _).trans_lt (by linarith)
    refine ⟨fun y ↦ limUnder atTop (J · y u), hF_uc.tendstoUniformlyOn_of_tendsto fun y hy ↦ ?_⟩
    obtain ⟨p, (hp : Tendsto _ _ _)⟩ := CompleteSpace.complete
      (hF_uc.cauchy_map (hp := atTop_neBot) hy)
    exact hp.limUnder_eq.symm ▸ hp
  let e := EuclideanSpace.basisFun (Fin d) ℝ; choose L hL using fun i : Fin d ↦ hJ_vec_unif (e i)
  let J_inf : Euc d → Euc d →L[ℝ] Euc d :=
    fun y ↦ ∑ i : Fin d, (innerSL ℝ (e i)).smulRight (L i y)
  have hJ_unif : TendstoUniformlyOn J J_inf atTop (Metric.ball w tb.δ₀) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε; have hd_pos : (0 : ℝ) < d + 1 := by positivity
    choose T_vec hT_vec using fun i : Fin d ↦ eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hL i) (ε / (d + 1)) (div_pos hε hd_pos))
    have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      ⟨⟨0, by have := R.hd; omega⟩, Finset.mem_univ _⟩
    refine eventually_atTop.mpr ⟨Finset.univ.sup' hne T_vec, fun t ht y hy ↦ ?_⟩; rw [dist_eq_norm]
    have hdiff_op : ‖J_inf y - J t y‖ ≤ ∑ i : Fin d, ‖L i y - J t y (e i)‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        fun v ↦ ?_
      have hInf_rep : J_inf y v = ∑ i : Fin d, ⟪e i, v⟫ • L i y := by
        simp [J_inf, ContinuousLinearMap.smulRight_apply]
      have hJ_rep : J t y v = ∑ i : Fin d, ⟪e i, v⟫ • J t y (e i) := by
        conv_lhs => rw [← e.sum_repr' v]
        simp only [map_sum, map_smul]
      rw [sub_apply, hInf_rep, hJ_rep, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_comm _ ‖v‖]; exact mul_le_mul_of_nonneg_right
        (by simpa [e.norm_eq_one i] using abs_real_inner_le_norm (e i) v) (norm_nonneg _)
    refine hdiff_op.trans_lt (lt_trans (Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ (by
      rw [← dist_eq_norm]
      exact hT_vec i t ((Finset.le_sup' T_vec (Finset.mem_univ i)).trans ht) y hy)) ?_)
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_assoc', div_lt_iff₀ hd_pos]
    nlinarith
  refine ⟨J_inf, hJ_unif, fun u ↦ ?_⟩
  have hw_ball : w ∈ Metric.ball w tb.δ₀ := Metric.mem_ball_self tb.hδ₀
  have hlim_J := ((ContinuousLinearMap.apply ℝ (Euc d) u).continuous.continuousAt.tendsto).comp
    (hJ_unif.tendsto_at hw_ball)
  have hbd_w := variational_bounds_on_ball tb hw_ball (u := u)
  have hlim_rhs : Tendsto (fun t ↦ 2.1 * R.κ * ‖u‖ + Real.exp (-0.4 * R.γ * t) * ‖u‖) atTop
      (𝓝 (2.1 * R.κ * ‖u‖ + 0)) := by
    simpa [neg_mul, mul_comm] using (tendsto_const_nhds (x := 2.1 * R.κ * ‖u‖)).add
      (tendsto_mul_exp_neg_zero (by linarith [R.γ_pos] : 0 < 0.4 * R.γ) ‖u‖)
  refine (le_of_tendsto_of_tendsto (hlim_J.sub tendsto_const_nhds).norm hlim_rhs ?_).trans
    (by nlinarith [R.κ_nonneg, norm_nonneg u])
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
  rw [show J t w u - flatProj R.v_d w u = (zf u w t - flatProj R.v_d w u) + zs u w t by
    rw [← flatProj_add_sharpProj R.v_d (projFlow R w t) (J t w u)]; dsimp [zf, zs]; abel]
  exact (norm_add_le _ _).trans (by linarith [hbd_w.2.2.1 t ht, hbd_w.2.2.2 t ht])

private lemma hasFDerivAt_riverProj {d : ℕ} (R : RiverValleyLandscape d)
    {w : Euc d} (hwB : Metric.ball w (2 * R.g_max / R.γ) ⊆ R.U)
    (hws : ‖sharpProj R.v_d w (gradient R.L w)‖ < R.g_max) :
    ∃ Jw : Euc d →L[ℝ] Euc d, HasFDerivAt (riverProj R) Jw w ∧
      ∀ u : Euc d, ‖Jw u - flatProj R.v_d w u‖ ≤ 5 * R.κ * ‖u‖ := by
  obtain ⟨tb⟩ := exists_trapBall R hwB hws
  obtain ⟨J_inf, hJ_unif, hJ_bd⟩ := tendstoUniformlyOn_spatialDeriv tb
  have hJ_nat : TendstoUniformlyOn (fun (n : ℕ) y ↦ fderiv ℝ (fun z ↦ projFlow R z n) y)
      J_inf atTop (Metric.ball w tb.δ₀) :=
    fun u hu ↦ tendsto_natCast_atTop_atTop.eventually (hJ_unif u hu)
  refine ⟨J_inf w, hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hJ_nat (fun n y hy ↦
    (((contDiffAt_projFlow_of_mem_flowDomain R (tb.hU hy) ((tb.global hy).1 n
      (Nat.cast_nonneg n))).comp y (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      one_ne_zero).hasFDerivAt) (fun y hy ↦ (tb.global hy).2.2.2.2.2.1.comp
      tendsto_natCast_atTop_atTop) (Metric.mem_ball_self tb.hδ₀), hJ_bd⟩

theorem differentiableAt_riverProj {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hwB : Metric.ball w (2 * R.g_max / R.γ) ⊆ R.U)
    (hws : ‖sharpProj R.v_d w (gradient R.L w)‖ < R.g_max) : DifferentiableAt ℝ (riverProj R) w :=
  (hasFDerivAt_riverProj R hwB hws).choose_spec.1.differentiableAt

theorem norm_fderiv_riverProj_sub_flatProj_le {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hwB : Metric.ball w (2 * R.g_max / R.γ) ⊆ R.U)
    (hws : ‖sharpProj R.v_d w (gradient R.L w)‖ < R.g_max) (u : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (riverProj R) w u - flatProj R.v_d w u‖ ≤ 5 * R.κ * ‖u‖ := by
  obtain ⟨Jw, hJw, hbd⟩ := hasFDerivAt_riverProj R hwB hws; rw [hJw.fderiv]; exact hbd u

end ProjectionDerivative

end Papers.arxiv_2609_30957
