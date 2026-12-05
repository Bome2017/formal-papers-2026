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

public import Papers.arxiv_2609_30957.RiverGeometry

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Improved Step-Size Analysis for Vanilla Gradient Descent

Formalizes vanilla GD ($\beta = 0$) in river-valley loss landscapes for arXiv:2609.30957v1:
`lem_sharp_dominance` (`tex/appendix/proofs_gd.tex:33-39`), `thm_gd_formal`
(`tex/appendix/proofs_gd.tex:9-21`), and `thm_gd` (`tex/theory.tex:21-32`).
Main declarations: `Papers.arxiv_2609_30957.lem_sharp_dominance`,
`Papers.arxiv_2609_30957.thm_gd_formal`, `Papers.arxiv_2609_30957.thm_gd`.
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2609_30957

open Filter Function Metric Set
open scoped ContDiff RealInnerProductSpace Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Hessian Variation, Spectral Bounds, and One-Step Sharp Dominance -/

section SharpDominance

private lemma clm_le_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E →L[ℝ] E) {C : ℝ} (hA : ‖A‖ ≤ C) (u v : E) : ‖A u v‖ ≤ C * ‖u‖ * ‖v‖ :=
  (A u).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right
    ((A.le_opNorm u).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg u))) (norm_nonneg v))

private lemma gradient_contDiff_two {d : ℕ} (R : RiverValleyLandscape d) :
    ContDiff ℝ 2 (gradient R.L) :=
  ((InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearEquiv
    |>.toContinuousLinearMap.contDiff).comp
    (contDiff_succ_iff_fderiv.mp (R.L_contDiff_three : ContDiff ℝ ((2 : ℕ) + 1) R.L)).2.2

private lemma hasFDerivAt_gradient {d : ℕ} (R : RiverValleyLandscape d) (w : Euc d) :
    HasFDerivAt (gradient R.L) (hessianOp R.L w) w :=
  hessianOp_def R.L w ▸ ((gradient_contDiff_two R).differentiable (by norm_num) w).hasFDerivAt

private lemma differentiableAt_hessianOp {d : ℕ} (R : RiverValleyLandscape d) (z : Euc d) :
    DifferentiableAt ℝ (hessianOp R.L) z :=
  (show hessianOp R.L = fderiv ℝ (gradient R.L) from funext (hessianOp_def R.L)) ▸
    ((gradient_contDiff_two R).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z

private lemma norm_fderiv_hessianOp_apply_le {d : ℕ} (R : RiverValleyLandscape d)
    {z : Euc d} (hz : z ∈ R.U) (u v : Euc d) :
    ‖fderiv ℝ (hessianOp R.L) z u v‖ ≤ (R.κ * R.γ ^ 2 / (2 * R.g_max)) * ‖u‖ * ‖v‖ := by
  let X : Euc d := fderiv ℝ (hessianOp R.L) z u v
  by_cases hX : X = 0
  · rw [show fderiv ℝ (hessianOp R.L) z u v = X from rfl, hX, norm_zero]
    have := R.κ_nonneg; have := R.γ_pos.le; have := R.g_max_pos.le; positivity
  have hd_fderiv : Differentiable ℝ (fderiv ℝ R.L) := ((contDiff_succ_iff_fderiv.mp
    (R.L_contDiff_two : ContDiff ℝ ((1 : ℕ) + 1) R.L)).2.2).differentiable one_ne_zero
  let toDualSymm : StrongDual ℝ (Euc d) →L[ℝ] Euc d :=
    (InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h1 : ∀ y : Euc d, ⟪hessianOp R.L y v, X⟫ = iteratedFDeriv ℝ 2 R.L y ![v, X] := fun y ↦ by
    have hfg : fderiv ℝ (gradient R.L) y = toDualSymm.comp (fderiv ℝ (fderiv ℝ R.L) y) :=
      (toDualSymm.hasFDerivAt.comp y (hd_fderiv y).hasFDerivAt).fderiv
    rw [hessianOp_def, hfg, ContinuousLinearMap.comp_apply]
    change ⟪(InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ (fderiv ℝ R.L) y v), X⟫ = _
    rw [InnerProductSpace.toDual_symm_apply, iteratedFDeriv_two_apply]; rfl
  have h2_diff : Differentiable ℝ (iteratedFDeriv ℝ 2 R.L) :=
    R.L_contDiff_three.differentiable_iteratedFDeriv (m := 2) (by norm_num)
  have hd_lhs : HasFDerivAt (fun y ↦ iteratedFDeriv ℝ 2 R.L y ![v, X])
      ((innerSL ℝ X).comp ((ContinuousLinearMap.apply ℝ (Euc d) v).comp
        (fderiv ℝ (hessianOp R.L) z))) z :=
    ((innerSL ℝ X).hasFDerivAt.comp z ((ContinuousLinearMap.apply ℝ (Euc d) v).hasFDerivAt.comp
      z (differentiableAt_hessianOp R z).hasFDerivAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp; rw [real_inner_comm, h1])
  have huniq := congrArg (fun L : Euc d →L[ℝ] ℝ ↦ L u) (hd_lhs.unique
    (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc d) ℝ ![v, X]).differentiableAt.comp
      z (h2_diff z)).hasFDerivAt))
  have hsq : ‖X‖ ^ 2 = iteratedFDeriv ℝ 3 R.L z (Fin.cons u ![v, X]) := by
    have hfg : ⟪X, X⟫ = fderiv ℝ (fun y ↦ iteratedFDeriv ℝ 2 R.L y ![v, X]) z u := by
      simpa only [X, Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, ContinuousMultilinearMap.apply_apply,
        innerSL_apply_apply, real_inner_comm] using huniq
    rw [← real_inner_self_eq_norm_sq, hfg, (h2_diff z).iteratedFDeriv_succ_apply_left']; rfl
  have hop := (iteratedFDeriv ℝ 3 R.L z).le_opNorm (Fin.cons u ![v, X])
  rw [Fin.prod_univ_three] at hop
  exact le_of_mul_le_mul_right (by rw [← sq, hsq]; exact (le_abs_self _).trans ((by simpa
    [Real.norm_eq_abs, mul_assoc] using hop : |iteratedFDeriv ℝ 3 R.L z (Fin.cons u ![v, X])| ≤
    _).trans ((mul_le_mul_of_nonneg_right (R.item3_spin z hz).2 (by positivity)).trans_eq
    (by ring)))) (norm_pos_iff.mpr hX)

private lemma norm_hessianOp_sub_le {d : ℕ} (R : RiverValleyLandscape d)
    {w₁ w₂ : Euc d} (hseg : segment ℝ w₁ w₂ ⊆ R.U) :
    ‖hessianOp R.L w₁ - hessianOp R.L w₂‖ ≤ (R.κ * R.γ ^ 2 / (2 * R.g_max)) * ‖w₁ - w₂‖ := by
  have hc_nn : 0 ≤ R.κ * R.γ ^ 2 / (2 * R.g_max) := by
    have := R.κ_nonneg; have := R.γ_pos.le; have := R.g_max_pos.le; positivity
  exact (convex_segment w₁ w₂).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ differentiableAt_hessianOp R z) (fun z hz ↦ ContinuousLinearMap.opNorm_le_bound _
      hc_nn fun u ↦ ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc_nn (norm_nonneg u)) fun v ↦
        norm_fderiv_hessianOp_apply_le R (hseg hz) u v)
    (right_mem_segment ℝ w₁ w₂) (left_mem_segment ℝ w₁ w₂)

private lemma norm_flatProj_hessianOp_le {d : ℕ} (R : RiverValleyLandscape d)
    {w : Euc d} (hw : w ∈ R.U) (u : Euc d) :
    ‖flatProj R.v_d w (hessianOp R.L w u)‖ ≤ R.γ_flat * ‖u‖ := by
  have hvu := R.v_d_unit w hw
  have hsymm : ⟪R.v_d w, hessianOp R.L w u⟫ = ⟪hessianOp R.L w (R.v_d w), u⟫ :=
    (hessianOp_isSymmetric R.L_contDiff_two w (R.v_d w) u).symm
  rw [flatProj_apply_of_norm_eq_one hvu, norm_smul, hvu, mul_one, Real.norm_eq_abs, hsymm,
    R.v_d_eig w hw, inner_smul_left, RCLike.conj_to_real, abs_mul]
  exact mul_le_mul (R.item2_eigs w hw).2.2.le
    (by simpa only [hvu, one_mul] using abs_real_inner_le_norm (R.v_d w) u)
    (abs_nonneg _) R.γ_flat_nonneg

private lemma γ_flat_le_mul_γ_max {d : ℕ} (R : RiverValleyLandscape d)
    {w : Euc d} (hw : w ∈ R.U) : R.γ_flat ≤ (200 : ℝ)⁻¹ ^ 16 * R.γ_max :=
  R.item2_scales.2.1.trans (mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow R.κ_nonneg (R.κ_le_inv_200_pow_32 hw) (by norm_num)).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num)) R.γ_max_nonneg)

private lemma grad_bounds_of_sharp_dom {d : ℕ} (R : RiverValleyLandscape d) {w : Euc d}
    (hw : w ∈ R.U) (hdom : ‖sharpProj R.v_d w (gradient R.L w)‖ ≤
      120 * R.κ * ‖flatProj R.v_d w (gradient R.L w)‖) :
    ‖sharpProj R.v_d w (gradient R.L w)‖ ≤ 120 * R.κ * (R.g_max / 3) ∧
      ‖sharpProj R.v_d w (gradient R.L w)‖ < R.g_max ∧
      ‖gradient R.L w‖ ≤ 1.001 * (R.g_max / 3) ∧ ‖gradient R.L w‖ ≤ R.g_max / 2 := by
  have hκ : 120 * R.κ ≤ 1 / 1000 :=
    (mul_le_mul_of_nonneg_left (R.κ_le_inv_200_pow_32 hw) (by norm_num)).trans (by norm_num)
  have hpf := R.item1_flatGrad w hw
  have hps := hdom.trans (mul_le_mul_of_nonneg_left hpf (mul_nonneg (by norm_num) R.κ_nonneg))
  have h120 := mul_le_mul_of_nonneg_right hκ (div_nonneg R.g_max_pos.le three_pos.le)
  have hle := (norm_le_flatProj_add_sharpProj R.v_d w (gradient R.L w)).trans (add_le_add hpf hps)
  exact ⟨hps, by linarith [R.g_max_pos], by linarith, by linarith [R.g_max_pos]⟩

private lemma fin_le_sub_two_of_ne {d : ℕ} (hd : 2 ≤ d) (i : Fin d)
    (hi : i ≠ ⟨d - 1, by omega⟩) : i ≤ ⟨d - 2, by omega⟩ := by
  have : (i : ℕ) ≠ d - 1 := fun h ↦ hi (Fin.ext h); change (i : ℕ) ≤ d - 2; have := i.isLt; omega

private lemma norm_sharpProj_sub_smul_hessianOp_le {d : ℕ} (R : RiverValleyLandscape d)
    {w : Euc d} (hw : w ∈ R.U) {a : ℝ} (ha : 0 ≤ a) (u : Euc d) : let v := sharpProj R.v_d w u
    ‖v - a • hessianOp R.L w v‖ ≤
      max |1 - a * R.γ_max| |1 - a * (R.γ + 4 * R.γ_flat)| * ‖v‖ := by
  intro v; have hT := hessianOp_isSymmetric R.L_contDiff_two w
  set hn : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  set b := hT.eigenvectorBasis hn; set lam := hT.eigenvalues hn
  set m : Fin d := ⟨d - 1, by have := R.hd; omega⟩
  have heigs := R.item2_eigs w hw; have hvd := R.v_d_eig w hw
  simp only [hessianEigenvalue_def] at heigs hvd
  have h_orth : ∀ i : Fin d, i ≠ m → ⟪b i, R.v_d w⟫ = 0 := fun i hi ↦ by
    have hmul : lam i * ⟪b i, R.v_d w⟫ = lam m * ⟪b i, R.v_d w⟫ := by
      have hs : ⟪hessianOp R.L w (b i), R.v_d w⟫ = ⟪b i, hessianOp R.L w (R.v_d w)⟫ := hT _ _
      rwa [show hessianOp R.L w (b i) = lam i • b i from hT.apply_eigenvectorBasis hn i, hvd,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hs
    have hle_i := hT.eigenvalues_antitone hn (fin_le_sub_two_of_ne R.hd i hi)
    exact (mul_eq_zero.mp (by linarith : (lam i - lam m) * ⟪b i, R.v_d w⟫ = 0)).resolve_left
      (by linarith [(abs_lt.mp heigs.2.2).2, heigs.2.1, R.γ_pos, R.γ_flat_nonneg])
  have hv_single : R.v_d w = ⟪b m, R.v_d w⟫ • b m := by
    nth_rw 1 [(b.sum_repr (R.v_d w)).symm]; rw [Finset.sum_eq_single m
      (fun i _ hi ↦ by rw [b.repr_apply_apply, h_orth i hi, zero_smul])
      (fun hm ↦ absurd (Finset.mem_univ m) hm), b.repr_apply_apply]
  have hvm : b.repr v m = 0 := by
    have hvu := R.v_d_unit w hw; have hvnz : R.v_d w ≠ 0 := fun h ↦ by simp [h] at hvu
    have hvs := (smul_eq_zero.mp ((flatProj_apply_of_norm_eq_one hvu v).symm.trans
      (DFunLike.congr_fun (flatProj_comp_sharpProj R.v_d w) u))).resolve_right hvnz
    rw [hv_single, inner_smul_left, RCLike.conj_to_real] at hvs
    rw [b.repr_apply_apply]; refine (mul_eq_zero.mp hvs).resolve_left fun hc ↦ ?_
    rw [hv_single, hc, zero_smul, norm_zero] at hvu; norm_num at hvu
  let A : Euc d →ₗ[ℝ] Euc d := LinearMap.id - a • (hessianOp R.L w : Euc d →ₗ[ℝ] Euc d)
  have hAeig : ∀ i : Fin d, A (b i) = (1 - a * lam i) • b i := fun i ↦ by
    change b i - a • (hessianOp R.L w : Euc d →ₗ[ℝ] _) (b i) = _
    rw [hT.apply_eigenvectorBasis hn i, sub_smul, one_smul, smul_smul]; rfl
  let M : ℝ := max |1 - a * R.γ_max| |1 - a * (R.γ + 4 * R.γ_flat)|
  have hv_sq : ‖v‖ ^ 2 = ∑ i : Fin d, ‖b.repr v i‖ ^ 2 := by
    symm; simp_rw [OrthonormalBasis.repr_apply_apply]; exact b.sum_sq_norm_inner_right v
  refine le_of_sq_le_sq ?_ (mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (norm_nonneg v))
  rw [show v - a • hessianOp R.L w v = A v from rfl,
    LinearMap.sq_norm_apply_eq_sum_of_eigenbasis A b hAeig v, mul_pow, hv_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases him : i = m
  · subst him; simp [hvm]
  · have h_up := (hT.eigenvalues_antitone hn (Fin.mk_le_of_le_val (Nat.zero_le i.1) :
      ⟨0, by have := R.hd; omega⟩ ≤ i)).trans heigs.1
    have h_lo := heigs.2.1.le.trans (hT.eigenvalues_antitone hn (fin_le_sub_two_of_ne R.hd i him))
    have h_abs : |1 - a * lam i| ≤ M := abs_le.mpr ⟨by
      linarith [mul_le_mul_of_nonneg_left h_up ha,
        (neg_le_abs (1 - a * R.γ_max)).trans (le_max_left _ _ : |1 - a * R.γ_max| ≤ M)], by
      linarith [mul_le_mul_of_nonneg_left h_lo ha,
        (le_abs_self (1 - a * (R.γ + 4 * R.γ_flat))).trans (le_max_right _ _ : _ ≤ M)]⟩
    exact mul_le_mul_of_nonneg_right
      (by rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h_abs 2) (sq_nonneg _)

private lemma norm_flatProj_sub_smul_hessianOp_ge {d : ℕ} (R : RiverValleyLandscape d)
    {w : Euc d} (hw : w ∈ R.U) {a : ℝ} (ha : 0 ≤ a) (u : Euc d) :
    let v := flatProj R.v_d w u; (1 - a * R.γ_flat) * ‖v‖ ≤ ‖v - a • hessianOp R.L w v‖ := by
  intro v; let lam_d := hessianEigenvalue R.L R.L_contDiff_two w ⟨d - 1, by have := R.hd; omega⟩
  have heig : hessianOp R.L w v = lam_d • v := by
    dsimp [v]; rw [flatProj_apply_of_norm_eq_one (R.v_d_unit w hw), map_smul, R.v_d_eig w hw,
      smul_comm, ← flatProj_apply_of_norm_eq_one (R.v_d_unit w hw) u]
  rw [heig, show v - a • (lam_d • v) = (1 - a * lam_d) • v by module, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((sub_le_sub_left (mul_le_mul_of_nonneg_left
    (abs_lt.mp (R.item2_eigs w hw).2.2).2.le ha) 1).trans (le_abs_self _)) (norm_nonneg v)

private lemma gd_proj_mvt_bound {d : ℕ} (R : RiverValleyLandscape d) (b : Bool)
    {w : Euc d} (hwU : w ∈ R.U) {η' : ℝ} (hη'_nn : 0 ≤ η') (hη'_gmax : η' * R.γ_max ≤ 2)
    (hg0_half : ‖gradient R.L w‖ ≤ R.g_max / 2)
    (hws_U : ∀ s ∈ Set.Icc (0 : ℝ) 1, w - (s * η') • gradient R.L w ∈ R.U) (hgrad_ws :
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖gradient R.L (w - (s * η') • gradient R.L w)‖ ≤ R.g_max) :
    let P := cond b (sharpProj R.v_d) (flatProj R.v_d); let g0 := gradient R.L w
    let w1 := w - η' • g0
    ‖P w1 (gradient R.L w1) - (P w g0 - η' • hessianOp R.L w (P w g0))‖ ≤
      2.5 * η' * R.κ * R.γ * ‖g0‖ := by
  intro P g0 w1; let Q := cond b (flatProj R.v_d) (sharpProj R.v_d)
  have hprops : (∀ y u, P y u + Q y u = u) ∧ (∀ y u, P y (Q y u) = 0) ∧
      (∀ y u, P y (P y u) = P y u) ∧ (∀ y ∈ R.U, ∀ u, P y (hessianOp R.L y (Q y u)) = 0) ∧
      (∀ y ∈ R.U, ∀ u, hessianOp R.L y (P y u) = P y (hessianOp R.L y u)) ∧
      (∀ y u, ‖P y u‖ ≤ ‖u‖) ∧ (∀ y u, ‖Q y u‖ ≤ ‖u‖) ∧
      (∀ y ∈ R.U, DifferentiableAt ℝ P y) ∧
      (∀ y ∈ R.U, ‖fderiv ℝ P y‖ ≤ R.κ * R.γ / (2 * R.g_max)) := by
    cases b
    · exact ⟨flatProj_add_sharpProj R.v_d,
        fun _ _ ↦ DFunLike.congr_fun (flatProj_comp_sharpProj _ _) _,
        fun _ _ ↦ DFunLike.congr_fun (flatProj_comp_flatProj _ _) _,
        fun _ hy _ ↦ DFunLike.congr_fun (R.flatProj_comp_hessianOp_comp_sharpProj hy) _,
        fun _ hy ↦ R.hessianOp_flatProj_comm hy, norm_flatProj_apply_le R.v_d,
        norm_sharpProj_apply_le R.v_d, fun _ hy ↦ R.differentiableAt_flatProj hy,
        fun _ hy ↦ R.norm_fderiv_flatProj_le hy⟩
    · exact ⟨fun _ _ ↦ by rw [add_comm]; exact flatProj_add_sharpProj _ _ _,
        fun _ _ ↦ DFunLike.congr_fun (sharpProj_comp_flatProj _ _) _,
        fun _ _ ↦ DFunLike.congr_fun (sharpProj_comp_sharpProj _ _) _,
        fun _ hy _ ↦ DFunLike.congr_fun (R.sharpProj_comp_hessianOp_comp_flatProj hy) _,
        fun _ hy ↦ R.hessianOp_sharpProj_comm hy, norm_sharpProj_apply_le R.v_d,
        norm_flatProj_apply_le R.v_d, fun _ hy ↦ R.differentiableAt_sharpProj hy,
        fun _ hy ↦ R.norm_fderiv_sharpProj_le hy⟩
  obtain ⟨hPQ_add, hPQ_zero, hPP, hPHQ, hHP, hP_norm, hQ_norm, hP_diff, hP_fderiv⟩ := hprops
  let ws : ℝ → Euc d := fun s ↦ w - (s * η') • g0
  have hws_d : ∀ t : ℝ, HasDerivAt ws (-η' • g0) t := fun t ↦ by
    rw [show ws = fun s : ℝ ↦ w + s • (-η' • g0) by funext s; dsimp [ws]; module]
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (-η' • g0)).const_add w
  let g : ℝ → Euc d := fun s ↦ P (ws s) (gradient R.L (ws s)) + s • (η' • hessianOp R.L w (P w g0))
  let err : ℝ → Euc d := fun s ↦ η' • (-(fderiv ℝ P (ws s) g0 (gradient R.L (ws s))) -
    P (ws s) (hessianOp R.L (ws s) ((P (ws s) - P w) (Q w g0))) +
    (P w (hessianOp R.L w (P w (P w g0))) - P (ws s) (hessianOp R.L (ws s) (P (ws s) (P w g0)))))
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (err s) s := fun s hs ↦ by
    refine ((((hP_diff (ws s) (hws_U s hs)).hasFDerivAt.comp_hasDerivAt s (hws_d s)).clm_apply
      ((hasFDerivAt_gradient R (ws s)).comp_hasDerivAt s (hws_d s))).add
      (by simpa only [one_smul] using (hasDerivAt_id' s).smul_const _)).congr_deriv ?_
    have hsplit : P (ws s) (hessianOp R.L (ws s) g0) = P (ws s) (hessianOp R.L (ws s)
        (P (ws s) (P w g0))) + P (ws s) (hessianOp R.L (ws s) ((P (ws s) - P w) (Q w g0))) := by
      nth_rw 1 [← hPQ_add (ws s) g0]; rw [map_add, map_add, hPHQ (ws s) (hws_U s hs) g0, add_zero]
      conv_lhs => rw [← hPQ_add w g0, map_add, map_add, map_add]
      rw [sub_apply, hPQ_zero w g0, sub_zero]
    dsimp [err]; simp only [map_smul, smul_apply]
    rw [hsplit, hPP w g0, ← hHP w hwU (P w g0), hPP w g0]; module
  have := R.κ_nonneg; have := R.γ_pos.le; have := R.g_max_pos.le; have := R.γ_max_nonneg
  have herr_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖err s‖ ≤ 2.5 * η' * R.κ * R.γ * ‖g0‖ := fun s hs ↦ by
    have hseg : segment ℝ (ws s) w ⊆ R.U := fun x hx ↦ by
      rw [segment_symm] at hx; obtain ⟨a, b, _, hb, hab, rfl⟩ := hx
      rw [show a • w + b • ws s = ws (b * s) by
        dsimp [ws]; rw [smul_sub, smul_smul, ← add_sub_assoc, ← add_smul, hab, one_smul, mul_assoc]]
      exact hws_U (b * s) ⟨mul_nonneg hb hs.1, by nlinarith [hs.1, hs.2]⟩
    have hdist : ‖ws s - w‖ ≤ η' * (R.g_max / 2) := by
      rw [show ws s - w = -(s * η') • g0 by dsimp [ws]; module, norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_nonneg (mul_nonneg hs.1 hη'_nn)]
      exact mul_le_mul ((mul_le_mul_of_nonneg_right hs.2 hη'_nn).trans_eq (one_mul _))
        hg0_half (norm_nonneg _) hη'_nn
    have hP_dist : ‖P (ws s) - P w‖ ≤ (1 / 4 : ℝ) * η' * R.κ * R.γ := ((convex_segment (ws s)
      w).norm_image_sub_le_of_norm_fderiv_le (fun _ hx ↦ hP_diff _ (hseg hx)) (fun _ hx ↦
        hP_fderiv _ (hseg hx)) (right_mem_segment _ _ _) (left_mem_segment _ _ _)).trans
      ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq
        (by field_simp [R.g_max_pos.ne']; ring))
    have hγ_le : R.γ ≤ R.γ_max := by linarith [R.item2_scales.2.2.2, R.γ_pos]
    have hH_dist : ‖hessianOp R.L (ws s) - hessianOp R.L w‖ ≤
        (1 / 4 : ℝ) * η' * R.γ_max * R.κ * R.γ :=
      (norm_hessianOp_sub_le R hseg).trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans
        ((show (R.κ * R.γ ^ 2 / (2 * R.g_max)) * (η' * (R.g_max / 2)) = (1 / 4 : ℝ) * η' * R.γ *
          R.κ * R.γ by field_simp [R.g_max_pos.ne']; ring).trans_le (by gcongr)))
    have ht1 : ‖-(fderiv ℝ P (ws s) g0 (gradient R.L (ws s)))‖ ≤ (1 / 2 : ℝ) * R.κ * R.γ * ‖g0‖ :=
      (norm_neg _).trans_le (((clm_le_mul _ (hP_fderiv _ (hws_U s hs)) g0 _).trans
        (mul_le_mul_of_nonneg_left (hgrad_ws s hs) (by positivity))).trans_eq
        (by field_simp [R.g_max_pos.ne']))
    have ht2 : ‖P (ws s) (hessianOp R.L (ws s) ((P (ws s) - P w) (Q w g0)))‖ ≤
        (1 / 2 : ℝ) * R.κ * R.γ * ‖g0‖ :=
      (((hP_norm _ _).trans ((R.norm_hessianOp_apply_le (hws_U s hs) _).trans
        (mul_le_mul_of_nonneg_left (((P (ws s) - P w).le_opNorm _).trans (mul_le_mul hP_dist
          (hQ_norm w g0) (norm_nonneg _) (by positivity))) R.γ_max_nonneg))).trans_eq
        (by ring)).trans ((mul_le_mul_of_nonneg_left hη'_gmax
          (by positivity : 0 ≤ (1 / 4 : ℝ) * R.κ * R.γ * ‖g0‖)).trans_eq (by ring))
    have ht3 : ‖P w (hessianOp R.L w (P w (P w g0))) -
        P (ws s) (hessianOp R.L (ws s) (P (ws s) (P w g0)))‖ ≤ (3 / 2 : ℝ) * R.κ * R.γ * ‖g0‖ := by
      set v := P w g0; set P₀ := P w; set P₁ := P (ws s); set H₀ := hessianOp R.L w
      set H₁ := hessianOp R.L (ws s); let B := (1 / 4 : ℝ) * η' * R.γ_max * R.κ * R.γ * ‖g0‖
      have hv := (hP_norm w v).trans (hP_norm w g0); have hPr := norm_sub_rev P₁ P₀ ▸ hP_dist
      have ha : ‖(P₀ - P₁) (H₀ (P₀ v))‖ ≤ B := ((P₀ - P₁).le_opNorm _ |>.trans (mul_le_mul hPr
        ((R.norm_hessianOp_apply_le hwU _).trans (mul_le_mul_of_nonneg_left hv R.γ_max_nonneg))
        (norm_nonneg _) (by positivity))).trans_eq (by dsimp [B]; ring)
      have hb : ‖P₁ ((H₀ - H₁) (P₀ v))‖ ≤ B := (hP_norm _ _).trans ((H₀ - H₁).le_opNorm _ |>.trans
        (mul_le_mul (norm_sub_rev H₁ H₀ ▸ hH_dist) hv (norm_nonneg _) (by positivity)))
      have hc : ‖P₁ (H₁ ((P₀ - P₁) v))‖ ≤ B := ((hP_norm _ _).trans ((R.norm_hessianOp_apply_le
        (hws_U s hs) _).trans (mul_le_mul_of_nonneg_left ((P₀ - P₁).le_opNorm _ |>.trans
          (mul_le_mul hPr (hP_norm w g0) (norm_nonneg _) (by positivity)))
          R.γ_max_nonneg))).trans_eq (by dsimp [B]; ring)
      rw [show P₀ (H₀ (P₀ v)) - P₁ (H₁ (P₁ v)) = (P₀ - P₁) (H₀ (P₀ v)) + P₁ ((H₀ - H₁) (P₀ v)) +
        P₁ (H₁ ((P₀ - P₁) v)) by simp only [sub_apply, map_sub]; abel]
      exact (((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb))
        hc)).trans_eq (by dsimp [B]; ring)).trans ((mul_le_mul_of_nonneg_right hη'_gmax
          (by positivity : 0 ≤ (3 / 4 : ℝ) * R.κ * R.γ * ‖g0‖)).trans_eq (by ring))
    dsimp [err]; rw [norm_smul, Real.norm_of_nonneg hη'_nn]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add ht1 ht2)) ht3)) hη'_nn).trans_eq (by ring)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun s hs ↦ (hg_deriv s hs).differentiableAt) (fun s hs ↦ (hg_deriv s hs).deriv ▸ herr_bd s hs)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rwa [show g 1 - g 0 = P w1 (gradient R.L w1) - (P w g0 - η' • hessianOp R.L w (P w g0)) by
    dsimp [g, ws, w1]; simp only [one_smul, zero_smul, one_mul, zero_mul, sub_zero, add_zero]; abel,
    Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt

private lemma gd_step_sharp_dominance {d : ℕ} (R : RiverValleyLandscape d)
    {w : Euc d} (hwB : Metric.ball w (2 * R.g_max / R.γ) ⊆ R.U)
    (hdom : ‖sharpProj R.v_d w (gradient R.L w)‖ ≤ 120 * R.κ *
      ‖flatProj R.v_d w (gradient R.L w)‖) {η : ℝ} (hη0 : 0 ≤ η)
    (hη_ub : η ≤ (1.9 - 2 * R.γ_flat / R.γ_max - 12 * R.κ) / R.γ_max) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : let wτ := w - (τ * η) • gradient R.L w
    Metric.ball wτ (2 * R.g_max / R.γ) ⊆ R.U ∧ ‖gradient R.L w‖ ≤ R.g_max ∧
      ‖gradient R.L wτ‖ ≤ R.g_max ∧ ‖sharpProj R.v_d wτ (gradient R.L wτ)‖ ≤
        120 * R.κ * ‖flatProj R.v_d wτ (gradient R.L wτ)‖ := by
  intro wτ
  have hwU : w ∈ R.U := hwB (Metric.mem_ball_self (div_pos (mul_pos two_pos R.g_max_pos) R.γ_pos))
  have hgmax_pos := (R.pos_of_mem_U hwU).2.1
  obtain ⟨_, hws_lt, hg_w_1001, hg_w_half⟩ := grad_bounds_of_sharp_dom R hwU hdom
  have hg_w_le : ‖gradient R.L w‖ ≤ R.g_max := hg_w_half.trans (half_le_self R.g_max_pos.le)
  let η' := τ * η; have hη'_nn := mul_nonneg hτ.1 hη0
  have hη'_gmax : η' * R.γ_max ≤ 1.9 - 2 * R.γ_flat / R.γ_max - 12 * R.κ :=
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hη0 hτ.2) hgmax_pos.le).trans
      ((le_div_iff₀ hgmax_pos).mp hη_ub)
  have hη'_gmax2 : η' * R.γ_max ≤ 1.9 := by
    linarith [div_nonneg (mul_nonneg two_pos.le R.γ_flat_nonneg) hgmax_pos.le, R.κ_nonneg]
  have hη'_ub2 : η' ≤ 2 / R.γ_max := (le_div_iff₀ hgmax_pos).mpr (by linarith)
  have hΦ := lem_existence_of_projection_1_2_3 R hwB hws_lt
  have hwΦ : ‖w - riverProj R w‖ ≤ 2 * (R.g_max / R.γ) := (mul_div_assoc 2 R.g_max R.γ).symm ▸
    hΦ.2.1.1.trans (div_le_div₀ (by positivity [R.g_max_pos.le]) (by linarith) R.γ_pos
      (by linarith [R.γ_flat_nonneg]))
  let g0 := gradient R.L w; let ws : ℝ → Euc d := fun s ↦ w - (s * η') • g0
  have hws_ball : ∀ s ∈ Set.Icc (0 : ℝ) 1, Metric.ball (ws s) (2 * R.g_max / R.γ) ⊆ R.U :=
    fun s hs z hz ↦ by
      have hdist_w : ‖ws s - w‖ ≤ R.g_max / R.γ := by
        rw [show ws s - w = -(s * η') • g0 by dsimp [ws]; module, norm_smul, Real.norm_eq_abs,
          abs_neg, abs_of_nonneg (mul_nonneg hs.1 hη'_nn)]
        exact (mul_le_mul (mul_le_mul hs.2 hη'_ub2 hη'_nn zero_le_one) hg_w_le (norm_nonneg g0)
          (by positivity [hgmax_pos.le])).trans (by
            rw [one_mul, div_mul_eq_mul_div, div_le_div_iff₀ hgmax_pos R.γ_pos]
            nlinarith [R.item2_scales.2.2.2, R.g_max_pos])
      refine R.item1_ball (riverProj R w) hΦ.1.2 (Metric.mem_ball.mpr ?_)
      rw [mul_div_assoc]; linarith [dist_triangle z (ws s) (riverProj R w),
        dist_triangle (ws s) w (riverProj R w), div_pos R.g_max_pos R.γ_pos,
        show dist z (ws s) < 2 * (R.g_max / R.γ) by simpa [mul_div_assoc] using mem_ball.mp hz,
        show dist (ws s) w ≤ R.g_max / R.γ by simpa [dist_eq_norm] using hdist_w,
        show dist w (riverProj R w) ≤ 2 * (R.g_max / R.γ) by simpa [dist_eq_norm] using hwΦ]
  have hws_U : ∀ s ∈ Set.Icc (0 : ℝ) 1, ws s ∈ R.U := fun s hs ↦
    hws_ball s hs (Metric.mem_ball_self (div_pos (mul_pos two_pos R.g_max_pos) R.γ_pos))
  have hws_d : ∀ t : ℝ, HasDerivAt ws (-η' • g0) t := fun t ↦ by
    rw [show ws = fun s : ℝ ↦ w + s • (-η' • g0) by funext s; dsimp [ws]; module]
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const _).const_add w
  have hgrad_ws : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖gradient R.L (ws s)‖ ≤ R.g_max := fun s hs ↦ by
    have hmvt := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_deriv_le
      (fun u _ ↦ ((hasFDerivAt_gradient R (ws u)).comp_hasDerivAt u (hws_d u)).differentiableAt)
      (fun u hu ↦ by
        rw [((hasFDerivAt_gradient R (ws u)).comp_hasDerivAt u (hws_d u)).deriv]
        have hop := R.norm_hessianOp_apply_le (hws_U u ⟨hu.1, hu.2.trans hs.2⟩) (-η' • g0)
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hη'_nn] at hop
        exact (hop.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right hη'_gmax2 (norm_nonneg _)))
      (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
    change ‖gradient R.L (ws s) - gradient R.L (ws 0)‖ ≤ 1.9 * ‖g0‖ * ‖s - 0‖ at hmvt
    rw [show ws 0 = w by simp [ws], Real.norm_of_nonneg (sub_nonneg.mpr hs.1), sub_zero] at hmvt
    have := mul_le_mul_of_nonneg_left hs.2 (by positivity : (0 : ℝ) ≤ 1.9 * ‖g0‖)
    linarith [norm_le_norm_sub_add (gradient R.L (ws s)) g0, hg_w_1001, R.g_max_pos]
  have hgs_mvt := gd_proj_mvt_bound R true hwU hη'_nn (by linarith) hg_w_half hws_U hgrad_ws
  have hgf_mvt := gd_proj_mvt_bound R false hwU hη'_nn (by linarith) hg_w_half hws_U hgrad_ws
  dsimp only at hgs_mvt hgf_mvt; simp only [Bool.cond_true, Bool.cond_false] at hgs_mvt hgf_mvt
  let M_spec := max |1 - η' * R.γ_max| |1 - η' * (R.γ + 4 * R.γ_flat)|
  have hsharp_up : ‖sharpProj R.v_d wτ (gradient R.L wτ)‖ ≤ M_spec * ‖sharpProj R.v_d w g0‖ +
      2.5 * η' * R.κ * R.γ * ‖g0‖ := by
    linarith [(norm_le_norm_sub_add _ (sharpProj R.v_d w g0 - η' • hessianOp R.L w
      (sharpProj R.v_d w g0))).trans (add_le_add hgs_mvt
      (norm_sharpProj_sub_smul_hessianOp_le R hwU hη'_nn g0))]
  have hflat_lo : (1 - η' * R.γ_flat) * ‖flatProj R.v_d w g0‖ - 2.5 * η' * R.κ * R.γ * ‖g0‖ ≤
      ‖flatProj R.v_d wτ (gradient R.L wτ)‖ := by
    have hlo := (norm_flatProj_sub_smul_hessianOp_ge R hwU hη'_nn g0).trans
      (norm_le_norm_sub_add _ (flatProj R.v_d wτ (gradient R.L wτ)))
    rw [norm_sub_rev (flatProj R.v_d w g0 - _)] at hlo; linarith [hgf_mvt]
  let α : ℝ := 120 * R.κ; let E : ℝ := 5 * η' * R.κ * R.γ
  have hα_nn := mul_nonneg (by norm_num : (0 : ℝ) ≤ 120) R.κ_nonneg
  have hE_nn : 0 ≤ E := by dsimp [E]; positivity [hη'_nn, R.κ_nonneg, R.γ_pos.le]
  have hM_nn : 0 ≤ M_spec := le_trans (abs_nonneg _) (le_max_left _ _)
  have hκ_tiny : 120 * R.κ ≤ 1 / 1000 :=
    (mul_le_mul_of_nonneg_left (R.κ_le_inv_200_pow_32 hwU) (by norm_num)).trans (by norm_num)
  have hcomb : ‖sharpProj R.v_d wτ (gradient R.L wτ)‖ - α * ‖flatProj R.v_d wτ (gradient R.L wτ)‖
      ≤ -((1 - η' * R.γ_flat - M_spec - E) * α - E) * ‖flatProj R.v_d w g0‖ := by
    have hE_bd : (1 + α) * (2.5 * η' * R.κ * R.γ * ‖g0‖) ≤ E * (‖flatProj R.v_d w g0‖ +
        ‖sharpProj R.v_d w g0‖) := ((mul_le_mul_of_nonneg_right (by linarith : 1 + α ≤ 2)
      (by positivity [hη'_nn, R.κ_nonneg, R.γ_pos.le, norm_nonneg g0])).trans_eq
      (by dsimp [E]; ring)).trans (mul_le_mul_of_nonneg_left
        (norm_le_flatProj_add_sharpProj R.v_d w g0) hE_nn)
    linarith [mul_le_mul_of_nonneg_left hflat_lo hα_nn,
      mul_le_mul_of_nonneg_left hdom (add_nonneg hM_nn hE_nn),
      show (1 + α) * (2.5 * η' * R.κ * R.γ * ‖g0‖) = 2.5 * η' * R.κ * R.γ * ‖g0‖ +
        α * (2.5 * η' * R.κ * R.γ * ‖g0‖) by ring,
      show -((1 - η' * R.γ_flat - M_spec - E) * α - E) * ‖flatProj R.v_d w g0‖ =
        (M_spec + E) * (α * ‖flatProj R.v_d w g0‖) + E * ‖flatProj R.v_d w g0‖ -
        α * ((1 - η' * R.γ_flat) * ‖flatProj R.v_d w g0‖) by ring]
  have hmargin : E ≤ (1 - η' * R.γ_flat - M_spec - E) * α := by
    let c₁ := η' * R.γ_max; let c₂ := η' * (R.γ + 4 * R.γ_flat)
    have hgf_le_small := (γ_flat_le_mul_γ_max R hwU).trans (mul_le_mul_of_nonneg_right
      (by norm_num : (200 : ℝ)⁻¹ ^ 16 ≤ 1 / 1000) R.γ_max_nonneg)
    have h_scale : R.γ + 4 * R.γ_flat ≤ R.γ_max / 100 := by linarith [R.item2_scales.2.2.2]
    have hc₂_le_one : c₂ ≤ 1 := (mul_le_mul_of_nonneg_left h_scale hη'_nn).trans (by
      rw [show η' * (R.γ_max / 100) = (η' * R.γ_max) / 100 by ring]; linarith)
    have h_abs2 : |1 - c₂| = 1 - c₂ := abs_of_nonneg (sub_nonneg.mpr hc₂_le_one)
    rcases le_or_gt (c₁ + c₂) 2 with hcut | hcut
    · have hc₂_le_c₁ : c₂ ≤ c₁ := mul_le_mul_of_nonneg_left
        (by linarith [hgmax_pos, R.item2_scales.2.2.2] : R.γ + 4 * R.γ_flat ≤ R.γ_max) hη'_nn
      have hM_eq : M_spec = 1 - c₂ := by dsimp [M_spec, c₁, c₂] at *; rw [h_abs2,
        max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
      have hE1 : E ≤ (1 / 100 : ℝ) * (η' * R.γ) := (mul_le_mul_of_nonneg_right (by linarith :
        5 * R.κ ≤ 1 / 100) (mul_nonneg hη'_nn R.γ_pos.le)).trans_eq' (by dsimp [E]; ring)
      have h_rhs : 0.99 * (η' * R.γ) ≤ 1 - η' * R.γ_flat - M_spec - E := by
        rw [hM_eq]; dsimp [c₂]; linarith [mul_nonneg hη'_nn R.γ_flat_nonneg]
      exact (((mul_le_mul_of_nonneg_right (by dsimp [α]; linarith [R.κ_nonneg] : 5 * R.κ ≤
        0.99 * α) (mul_nonneg hη'_nn R.γ_pos.le)).trans_eq' (by dsimp [E]; ring)).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_right h_rhs hα_nn)
    · have hM_eq : M_spec = c₁ - 1 := by dsimp [M_spec, c₁, c₂] at *; rw [abs_of_neg
        (by linarith [hc₂_le_one] : 1 - c₁ < 0), neg_sub, h_abs2, max_eq_left (by linarith)]
      have hflat_bd : η' * R.γ_flat ≤ 2 * R.γ_flat / R.γ_max :=
        (le_div_iff₀ hgmax_pos).mpr (by have := R.γ_flat_nonneg; nlinarith)
      have hE_le : E ≤ 0.05 * R.κ := ((mul_le_mul_of_nonneg_left (mul_le_mul hη'_ub2
        R.item2_scales.2.2.2 R.γ_pos.le (div_nonneg zero_le_two hgmax_pos.le))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) R.κ_nonneg)).trans_eq'
          (by dsimp [E]; ring)).trans_eq (by field_simp [hgmax_pos.ne']; ring)
      have h_rhs : 0.1 ≤ 1 - η' * R.γ_flat - M_spec - E := by rw [hM_eq]; dsimp [c₁]; linarith
      exact (hE_le.trans (by dsimp [α]; linarith [R.κ_nonneg] : 0.05 * R.κ ≤ 0.1 * α)).trans
        (mul_le_mul_of_nonneg_right h_rhs hα_nn)
  exact ⟨by simpa [ws, wτ, η'] using hws_ball 1 (right_mem_Icc.mpr zero_le_one), hg_w_le,
    by simpa [ws, wτ, η'] using hgrad_ws 1 (right_mem_Icc.mpr zero_le_one),
    by have := hcomb.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _)); linarith⟩

/-- Sharp-direction dominance along the vanilla GD trajectory and its linear interpolation
(`lem: sharp dominance`, `tex/appendix/proofs_gd.tex:33-39`). -/
theorem lem_sharp_dominance {d : ℕ} (R : RiverValleyLandscape d)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ R.M) {η : ℝ} (hη0 : 0 ≤ η)
    (hη_ub : η ≤ (1.9 - 2 * R.γ_flat / R.γ_max - 12 * R.κ) / R.γ_max)
    (k : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    Metric.ball (gdInterp R.L η w₀ k τ) (2 * R.g_max / R.γ) ⊆ R.U ∧
      ‖gradient R.L (gdIter R.L η w₀ k)‖ ≤ R.g_max ∧
      ‖sharpProj R.v_d (gdInterp R.L η w₀ k τ) (gradient R.L (gdInterp R.L η w₀ k τ))‖ ≤
        120 * R.κ *
          ‖flatProj R.v_d (gdInterp R.L η w₀ k τ) (gradient R.L (gdInterp R.L η w₀ k τ))‖ := by
  have hiter : ∀ n : ℕ, Metric.ball (gdIter R.L η w₀ n) (2 * R.g_max / R.γ) ⊆ R.U ∧
      ‖sharpProj R.v_d (gdIter R.L η w₀ n) (gradient R.L (gdIter R.L η w₀ n))‖ ≤
        120 * R.κ * ‖flatProj R.v_d (gdIter R.L η w₀ n) (gradient R.L (gdIter R.L η w₀ n))‖ := by
    intro n; induction n with
    | zero =>
      rw [gdIter_zero]; refine ⟨fun z hz ↦ R.item1_ball w₀ hw₀ (Metric.mem_ball.mpr ?_), ?_⟩
      · have h := mem_ball.mp hz; rw [mul_div_assoc] at h ⊢; linarith [div_pos R.g_max_pos R.γ_pos]
      · rw [R.sharpProj_gradient_eq_zero_of_mem hw₀, norm_zero]; positivity [R.κ_nonneg]
    | succ n ih =>
      have hstep := gd_step_sharp_dominance R ih.1 ih.2 hη0 hη_ub (right_mem_Icc.mpr zero_le_one)
      rw [one_mul, ← gdIter_succ] at hstep; exact ⟨hstep.1, hstep.2.2.2⟩
  have hstep := gd_step_sharp_dominance R (hiter k).1 (hiter k).2 hη0 hη_ub hτ
  rw [← gdInterp_def] at hstep; exact ⟨hstep.1, hstep.2.1, hstep.2.2.2⟩

end SharpDominance

/-! ### 2. Reparametrization, Linear Reference-Time Growth, and Tracking Theorems -/

section GDTracking

private lemma gdCurve_eq_gdInterp_of_mem_Icc {d : ℕ} (L : Euc d → ℝ) (η : ℝ) (w₀ : Euc d)
    (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1)) :
    gdCurve L η w₀ t = gdInterp L η w₀ k (t - (k : ℝ)) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [gdCurve_def, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    push_cast; rw [sub_self, gdInterp_zero, add_sub_cancel_left, gdInterp_one]
  · rw [gdCurve_def, Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) ht.1) |>.mpr ⟨ht.1, hlt⟩]

private lemma continuousOn_gdCurve {d : ℕ} (L : Euc d → ℝ) (η : ℝ) (w₀ : Euc d) :
    ContinuousOn (gdCurve L η w₀) (Set.Ici 0) := by
  have hIcc : ∀ k : ℕ, ContinuousOn (gdCurve L η w₀) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := fun k ↦
    ((by simp only [gdInterp_def]; fun_prop : Continuous fun t : ℝ ↦
      gdInterp L η w₀ k (t - k)).continuousOn).congr fun _ ht ↦
      gdCurve_eq_gdInterp_of_mem_Icc L η w₀ k ht
  intro t ht; rcases eq_or_lt_of_le (ht : (0 : ℝ) ≤ t) with rfl | ht_pos
  · exact (hIcc 0 0 (by simp)).mono_of_mem_nhdsWithin (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
      with x h0 h1; exact ⟨by simpa using h0, by simpa using h1.le⟩)
  · rcases eq_or_lt_of_le (Nat.floor_le ht_pos.le) with hk_eq | hk_lt
    · obtain ⟨m, hm⟩ : ∃ m, ⌊t⌋₊ = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 ↦ by
        rw [h0, Nat.cast_zero] at hk_eq; linarith
      rw [hm] at hk_eq; push_cast at hk_eq
      have hsub : Set.Ioo (m : ℝ) ((m : ℝ) + 2) ⊆ Set.Icc (m : ℝ) ((m : ℝ) + 1) ∪
          Set.Icc ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) + 1) := fun x hx ↦ by
        push_cast at hx ⊢; rcases le_or_gt x ((m : ℝ) + 1) with h1 | h1
        exacts [Or.inl ⟨hx.1.le, h1⟩, Or.inr ⟨h1.le, by linarith [hx.2]⟩]
      exact (((hIcc m).union_of_isClosed (hIcc (m + 1)) isClosed_Icc isClosed_Icc).mono
        hsub |>.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))).continuousWithinAt
    · exact ((hIcc ⌊t⌋₊).continuousAt (mem_nhds_iff.mpr ⟨_, Ioo_subset_Icc_self, isOpen_Ioo,
        ⟨hk_lt, Nat.lt_floor_add_one t⟩⟩)).continuousWithinAt

private lemma hasDerivAt_gdCurve {d : ℕ} (L : Euc d → ℝ) (η : ℝ) (w₀ : Euc d)
    (k : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (gdCurve L η w₀) (-η • gradient L (gdIter L η w₀ k)) ((k : ℝ) + τ) := by
  refine (((((hasDerivAt_id' ((k : ℝ) + τ)).sub_const (k : ℝ)).smul_const
    (-η • gradient L (gdIter L η w₀ k))).const_add (gdIter L η w₀ k)).congr_deriv
    (one_smul _ _)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by linarith [hτ.1] : (k : ℝ) < (k : ℝ) + τ)
    (by linarith [hτ.2] : (k : ℝ) + τ < (k : ℝ) + 1)] with s hs
  rw [gdCurve_eq_gdInterp_of_mem_Icc L η w₀ k (Ioo_subset_Icc_self hs), gdInterp_def]; module

private lemma gd_reparam_deriv_bound {d : ℕ} (R : RiverValleyLandscape d)
    {w₀ : Euc d} (hw₀ : w₀ ∈ R.M) {η : ℝ} (hη0 : 0 ≤ η)
    (hη_ub : η ≤ (1.9 - 2 * R.γ_flat / R.γ_max - 12 * R.κ) / R.γ_max)
    (k : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    let w := gdInterp R.L η w₀ k τ; let wk := gdIter R.L η w₀ k
    let u := -riverTangentProj R.M (riverProj R w) (gradient R.L (riverProj R w))
    u ≠ 0 ∧ ‖u + fderiv ℝ (riverProj R) w (gradient R.L wk)‖ ≤
      11 * (R.κ + η * R.γ_flat) * ‖u‖ := by
  intro w wk u; have hτ_cc : τ ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ
  obtain ⟨hwB, hgrad_wk, hdom_w⟩ := lem_sharp_dominance R hw₀ hη0 hη_ub k hτ_cc
  have hwU : w ∈ R.U := hwB (Metric.mem_ball_self (div_pos (mul_pos two_pos R.g_max_pos) R.γ_pos))
  obtain ⟨_, hgmax_pos, hκ_pos⟩ := R.pos_of_mem_U hwU; have hκ_pow := R.κ_le_inv_200_pow_32 hwU
  have hκ_le : R.κ ≤ 1 / 1000 := hκ_pow.trans (by norm_num)
  have hηgf_nn : 0 ≤ η * R.γ_flat := mul_nonneg hη0 R.γ_flat_nonneg
  have hη_gmax : η * R.γ_max ≤ 1.9 := by
    linarith [(le_div_iff₀ hgmax_pos).mp hη_ub,
      div_nonneg (mul_nonneg two_pos.le R.γ_flat_nonneg) hgmax_pos.le, R.κ_nonneg]
  have hη_flat : η * R.γ_flat ≤ 1 / 1000 := (mul_le_mul_of_nonneg_left
    (γ_flat_le_mul_γ_max R hwU) hη0).trans (((mul_le_mul_of_nonneg_left hη_gmax
      (by positivity : (0 : ℝ) ≤ (200 : ℝ)⁻¹ ^ 16)).trans_eq' (by ring)).trans (by norm_num))
  have hws := (grad_bounds_of_sharp_dom R hwU hdom_w).2.1
  have hΦ := lem_existence_of_projection_1_2_3 R hwB hws
  have hu_ne : u ≠ 0 := neg_ne_zero.mpr (riverTangentProj_grad_ne_zero R hΦ.1.2)
  have hu_nn : 0 ≤ ‖u‖ := norm_nonneg u
  have hdist : ‖w - riverProj R w‖ ≤ 240 * R.κ * ‖flatProj R.v_d w (gradient R.L w)‖ /
      (R.γ + 2 * R.γ_flat) := hΦ.2.1.1.trans (div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hdom_w two_pos.le).trans_eq (by ring))
    (by linarith [R.γ_pos, R.γ_flat_nonneg]))
  let ρ : ℝ := 240 * R.κ * ((R.γ_flat + R.γ * R.κ) / (R.γ + 2 * R.γ_flat))
  have hρ_le : ρ ≤ 0.001 * R.κ := by
    have hrpow : R.κ ^ (15 / 32 : ℝ) ≤ (200 : ℝ)⁻¹ ^ 15 :=
      (Real.rpow_le_rpow R.κ_nonneg hκ_pow (by norm_num)).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num)
    have hgf_γ : R.γ_flat ≤ (200 : ℝ)⁻¹ ^ 15 * R.γ := by
      have h1 := R.item2_scales.2.1
      rw [show R.κ ^ (1 / 2 : ℝ) = R.κ ^ (15 / 32 : ℝ) * R.κ ^ (1 / 32 : ℝ) by
        rw [← Real.rpow_add hκ_pos]; norm_num, mul_assoc] at h1
      exact h1.trans (mul_le_mul hrpow R.item2_scales.2.2.1
        (mul_nonneg (Real.rpow_nonneg R.κ_nonneg _) R.γ_max_nonneg) (by positivity))
    have hγκ : R.γ * R.κ ≤ (200 : ℝ)⁻¹ ^ 15 * R.γ :=
      (mul_le_mul_of_nonneg_left (hκ_pow.trans (by norm_num)) R.γ_pos.le).trans_eq (mul_comm _ _)
    have hfrac : (R.γ_flat + R.γ * R.κ) / (R.γ + 2 * R.γ_flat) ≤ 2 * (200 : ℝ)⁻¹ ^ 15 :=
      (div_le_iff₀ (by linarith [R.γ_pos, R.γ_flat_nonneg])).mpr
        (by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ (200 : ℝ)⁻¹ ^ 15) R.γ_flat_nonneg])
    exact ((mul_le_mul_of_nonneg_left hfrac (by positivity [R.κ_nonneg])).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (by norm_num : 240 * (2 * (200 : ℝ)⁻¹ ^ 15) ≤ 0.001) R.κ_nonneg)
  have hρ_lt : ρ < 1 := hρ_le.trans_lt (by linarith)
  have hpiece1 : ‖u + flatProj R.v_d w (gradient R.L w)‖ ≤ 5 * R.κ * ‖u‖ := by
    have h2 : ρ * (1 + 4 * R.κ) / (1 - ρ) ≤ R.κ := (div_le_iff₀ (sub_pos.mpr hρ_lt)).mpr <| by
      linarith [mul_le_mul hρ_le (by linarith : 1 + 4 * R.κ ≤ 2) (by positivity [R.κ_nonneg])
        (by positivity [R.κ_nonneg]),
        mul_le_mul_of_nonneg_right (by linarith : 0.5 ≤ 1 - ρ) R.κ_nonneg]
    exact (lem_tangent_vector_flat_direction R hwB hws 240 R.κ (by norm_num) hκ_pos hdist
      hρ_lt).trans (mul_le_mul_of_nonneg_right (by linarith) hu_nn)
  have hpfw_le : ‖flatProj R.v_d w (gradient R.L w)‖ ≤ 1.01 * ‖u‖ := by
    have htri := (norm_le_norm_sub_add (flatProj R.v_d w (gradient R.L w)) (-u)).trans
      (add_le_add (by simpa only [sub_neg_eq_add, add_comm _ u] using hpiece1) (norm_neg u).le)
    linarith [mul_le_mul_of_nonneg_right (by linarith : 5 * R.κ ≤ 0.01) hu_nn]
  have h0 := lem_sharp_dominance R hw₀ hη0 hη_ub k (left_mem_Icc.mpr zero_le_one)
  simp only [gdInterp_zero] at h0
  have hseg_U : ∀ s ∈ Set.Icc (0 : ℝ) 1, gdInterp R.L η w₀ k s ∈ R.U := fun s hs ↦
    (lem_sharp_dominance R hw₀ hη0 hη_ub k hs).1
      (Metric.mem_ball_self (div_pos (mul_pos two_pos R.g_max_pos) R.γ_pos))
  have hpf_mvt : ‖flatProj R.v_d wk (gradient R.L wk) - flatProj R.v_d w (gradient R.L w)‖ ≤
      3.5 * (η * R.γ_flat) * ‖gradient R.L wk‖ := by
    have hwkU : wk ∈ R.U := h0.1 (Metric.mem_ball_self (by positivity [R.g_max_pos, R.γ_pos]))
    let η' := τ * η; have hη'_nn := mul_nonneg hτ_cc.1 hη0
    have hη'_le : η' ≤ η := mul_le_of_le_one_left hη0 hτ_cc.2
    have hseg_eq : ∀ s : ℝ, wk - (s * η') • gradient R.L wk = gdInterp R.L η w₀ k (s * τ) :=
      fun s ↦ by dsimp [wk, η']; rw [gdInterp_def, mul_assoc]
    have hst : ∀ {s}, s ∈ Set.Icc (0 : ℝ) 1 → s * τ ∈ Set.Icc (0 : ℝ) 1 := fun hs ↦
      ⟨mul_nonneg hs.1 hτ_cc.1, (mul_le_of_le_one_left hτ_cc.1 hs.2).trans hτ_cc.2⟩
    have hmvt : ‖flatProj R.v_d w (gradient R.L w) - (flatProj R.v_d wk (gradient R.L wk) -
        η' • hessianOp R.L wk (flatProj R.v_d wk (gradient R.L wk)))‖ ≤
        2.5 * η' * R.κ * R.γ * ‖gradient R.L wk‖ := by
      have hbd := gd_proj_mvt_bound R false hwkU hη'_nn
        ((mul_le_mul_of_nonneg_right hη'_le hgmax_pos.le).trans (by linarith))
        (grad_bounds_of_sharp_dom R hwkU h0.2.2).2.2.2 (fun _ hs ↦ hseg_eq _ ▸ hseg_U _ (hst hs))
        (fun s hs ↦ (hseg_eq s).symm ▸ (grad_bounds_of_sharp_dom R (hseg_U _ (hst hs))
          (lem_sharp_dominance R hw₀ hη0 hη_ub k (hst hs)).2.2).2.2.2.trans
          (half_le_self R.g_max_pos.le))
      dsimp only at hbd; rwa [Bool.cond_false, show wk - η' • gradient R.L wk = w by
        dsimp [w, wk, η']; rw [gdInterp_def]] at hbd
    have hhess : ‖η' • hessianOp R.L wk (flatProj R.v_d wk (gradient R.L wk))‖ ≤
        η' * R.γ_flat * ‖gradient R.L wk‖ := by
      rw [norm_smul, Real.norm_of_nonneg hη'_nn, R.hessianOp_flatProj_comm hwkU]
      exact (mul_le_mul_of_nonneg_left (norm_flatProj_hessianOp_le R hwkU (gradient R.L wk))
        hη'_nn).trans_eq (mul_assoc η' R.γ_flat ‖gradient R.L wk‖).symm
    have h_kγ : 2.5 * η' * R.κ * R.γ ≤ 2.5 * (η * R.γ_flat) := by
      have h := mul_le_mul (mul_le_mul_of_nonneg_left hη'_le (by norm_num : (0 : ℝ) ≤ 2.5))
        R.item2_scales.1 (mul_nonneg R.κ_nonneg R.γ_pos.le) (by positivity [hη0])
      linarith [show 2.5 * η' * (R.κ * R.γ) = 2.5 * η' * R.κ * R.γ by ring]
    calc ‖flatProj R.v_d wk (gradient R.L wk) - flatProj R.v_d w (gradient R.L w)‖
      _ = ‖(flatProj R.v_d w (gradient R.L w) - (flatProj R.v_d wk (gradient R.L wk) -
          η' • hessianOp R.L wk (flatProj R.v_d wk (gradient R.L wk)))) -
          η' • hessianOp R.L wk (flatProj R.v_d wk (gradient R.L wk))‖ := by
        rw [norm_sub_rev]; congr 1; abel
      _ ≤ 2.5 * η' * R.κ * R.γ * ‖gradient R.L wk‖ + η' * R.γ_flat * ‖gradient R.L wk‖ :=
        (norm_sub_le _ _).trans (add_le_add hmvt hhess)
      _ ≤ 3.5 * (η * R.γ_flat) * ‖gradient R.L wk‖ := by
        linarith [mul_le_mul_of_nonneg_right h_kγ (norm_nonneg (gradient R.L wk)),
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη'_le R.γ_flat_nonneg)
            (norm_nonneg (gradient R.L wk))]
  have hgrad_wk_pf : ‖gradient R.L wk‖ ≤ 1.01 * ‖flatProj R.v_d wk (gradient R.L wk)‖ := by
    have := (norm_le_flatProj_add_sharpProj R.v_d wk (gradient R.L wk)).trans
      (add_le_add le_rfl h0.2.2)
    linarith [mul_le_mul_of_nonneg_right (by linarith : 120 * R.κ ≤ 0.01)
      (norm_nonneg (flatProj R.v_d wk (gradient R.L wk)))]
  have hgrad_wk_u : ‖gradient R.L wk‖ ≤ 1.1 * ‖u‖ := by
    have htri := (norm_le_norm_sub_add (flatProj R.v_d wk (gradient R.L wk))
      (flatProj R.v_d w (gradient R.L w))).trans (add_le_add hpf_mvt hpfw_le)
    have hmul : 3.5 * (η * R.γ_flat) * ‖gradient R.L wk‖ ≤
        3.5 * (1 / 1000 : ℝ) * ‖gradient R.L wk‖ := by gcongr
    linarith [hu_nn]
  have hpiece2 : ‖flatProj R.v_d wk (gradient R.L wk) - flatProj R.v_d w (gradient R.L w)‖ ≤
      4 * (η * R.γ_flat) * ‖u‖ := (hpf_mvt.trans (mul_le_mul_of_nonneg_left hgrad_wk_u
    (by positivity))).trans (by linarith [mul_nonneg hηgf_nn hu_nn])
  have hpiece3 : ‖flatProj R.v_d w (gradient R.L wk) - flatProj R.v_d wk (gradient R.L wk)‖ ≤
      2 * (η * R.γ_flat) * ‖u‖ := by
    have hch := (lem_change_sharp_gd_of_grad_le R η w₀ k hη0 hseg_U hgrad_wk hτ_cc
      (left_mem_Icc.mpr zero_le_one)).2; simp only [gdInterp_zero] at hch
    have h1 := ((ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right hch
      (norm_nonneg _)).trans_eq (by ring))).trans (by have := R.item2_scales.1; gcongr :
      (η * (R.κ * R.γ)) * ‖gradient R.L wk‖ ≤ (η * R.γ_flat) * (1.1 * ‖u‖))
    exact h1.trans (by linarith [mul_nonneg hηgf_nn hu_nn])
  have hpiece4 : ‖fderiv ℝ (riverProj R) w (gradient R.L wk) -
      flatProj R.v_d w (gradient R.L wk)‖ ≤ 6 * R.κ * ‖u‖ := ((lem_change_of_projection_to_river
    R hwB hws _).trans (mul_le_mul_of_nonneg_left hgrad_wk_u (by positivity [R.κ_nonneg]))).trans
    (by linarith [mul_nonneg R.κ_nonneg hu_nn])
  refine ⟨hu_ne, ?_⟩
  rw [show u + fderiv ℝ (riverProj R) w (gradient R.L wk) = (u + flatProj R.v_d w (gradient R.L w))
    + (flatProj R.v_d wk (gradient R.L wk) - flatProj R.v_d w (gradient R.L w))
    + (flatProj R.v_d w (gradient R.L wk) - flatProj R.v_d wk (gradient R.L wk))
    + (fderiv ℝ (riverProj R) w (gradient R.L wk) - flatProj R.v_d w (gradient R.L wk)) by abel]
  have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hpiece1 hpiece2)) hpiece3)) hpiece4)
  linarith [mul_nonneg hηgf_nn hu_nn]

/-- Formal tracking and reference-flow progress theorem for vanilla GD
(`thm: gd formal`, `tex/appendix/proofs_gd.tex:9-21`). -/
theorem thm_gd_formal {d : ℕ} (R : RiverValleyLandscape d)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ R.M) {η : ℝ} (hη0 : 0 ≤ η)
    (hη_ub : η ≤ (1.9 - 2 * R.γ_flat / R.γ_max - 12 * R.κ) / R.γ_max) :
    ∃ T₀ : ℝ, ∀ k : ℕ, ∃ Tk : ℝ,
      ‖refFlow R w₀ (T₀ + Tk) - gdIter R.L η w₀ k‖ ≤ 80 * R.κ * R.g_max / R.γ ∧
        |Tk - η * (k : ℝ)| ≤ 11 * (R.κ + η * R.γ_flat) * (η * (k : ℝ)) := by
  have hdom_all : ∀ t ≥ 0, Metric.ball (gdCurve R.L η w₀ t) (2 * R.g_max / R.γ) ⊆ R.U ∧
      ‖sharpProj R.v_d (gdCurve R.L η w₀ t) (gradient R.L (gdCurve R.L η w₀ t))‖ < R.g_max :=
    fun t ht ↦ by
      have h := lem_sharp_dominance R hw₀ hη0 hη_ub ⌊t⌋₊
        ⟨sub_nonneg.mpr (Nat.floor_le ht), by linarith [Nat.lt_floor_add_one t]⟩
      rw [← gdCurve_def] at h
      exact ⟨h.1, (grad_bounds_of_sharp_dom R (h.1 (Metric.mem_ball_self
        (div_pos (mul_pos two_pos R.g_max_pos) R.γ_pos))) h.2.2).2.1⟩
  obtain ⟨S, hS0, hS_cont, hS_eq, hS_deriv⟩ := exists_reparam_refFlow R hw₀
    (continuousOn_gdCurve R.L η w₀) (by simp [gdCurve_def]) hdom_all
  refine ⟨S 0, fun k ↦ ⟨S (k : ℝ), ?_, ?_⟩⟩
  · have hk := lem_sharp_dominance R hw₀ hη0 hη_ub k (left_mem_Icc.mpr zero_le_one)
    simp only [gdInterp_zero] at hk
    obtain ⟨hsharp_bd, hws, _⟩ := grad_bounds_of_sharp_dom R (hk.1 (Metric.mem_ball_self
      (div_pos (mul_pos two_pos R.g_max_pos) R.γ_pos))) hk.2.2
    rw [show S 0 + S (k : ℝ) = S (k : ℝ) by rw [hS0, zero_add], hS_eq (k : ℝ) (Nat.cast_nonneg k),
      show gdCurve R.L η w₀ (k : ℝ) = gdIter R.L η w₀ k by simp [gdCurve_def], norm_sub_rev]
    exact (lem_existence_of_projection_1_2_3 R hk.1 hws).2.1.1.trans (div_le_div₀
      (by positivity [R.κ_nonneg, R.g_max_pos.le]) (by linarith [hsharp_bd]) R.γ_pos
      (by linarith [R.γ_flat_nonneg]))
  · induction k with
    | zero => simp [hS0]
    | succ k ih =>
      let f : ℝ → ℝ := fun t ↦ S t - η * t
      have hf_cont : ContinuousOn f (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := (hS_cont.mono
        fun _ (ht : _ ∈ Set.Icc (k : ℝ) _) ↦ le_trans (Nat.cast_nonneg k) ht.1).sub (by fun_prop)
      have hf_deriv : ∀ t ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1),
          HasDerivAt f (deriv S t - η) t ∧ |deriv S t - η| ≤ 11 * (R.κ + η * R.γ_flat) * η :=
        fun t ht ↦ by
          let τ := t - (k : ℝ)
          have hτ : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have ht_pos : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg k) ht.1
          obtain ⟨s', hs'_d, hs'_eq⟩ := hS_deriv t ht_pos (-η • gradient R.L (gdIter R.L η w₀ k))
            ((by dsimp [τ]; ring : (k : ℝ) + τ = t) ▸ hasDerivAt_gdCurve R.L η w₀ k hτ)
          rw [hS_eq t ht_pos.le, gdCurve_eq_gdInterp_of_mem_Icc R.L η w₀ k
            (Ioo_subset_Icc_self ht)] at hs'_eq
          obtain ⟨hu_ne, hbd⟩ := gd_reparam_deriv_bound R hw₀ hη0 hη_ub k hτ
          set w := gdInterp R.L η w₀ k τ
          set u := -riverTangentProj R.M (riverProj R w) (gradient R.L (riverProj R w))
          have hnorm_eq := congrArg norm (show (s' - η) • u = -η • (u + fderiv ℝ (riverProj R) w
            (gradient R.L (gdIter R.L η w₀ k))) by rw [sub_smul, hs'_eq, map_smul]; module)
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg hη0] at hnorm_eq
          rw [hs'_d.deriv]; exact ⟨hs'_d.sub (by simpa using (hasDerivAt_id' t).const_mul η),
            le_of_mul_le_mul_right (hnorm_eq ▸ (mul_le_mul_of_nonneg_left hbd hη0).trans_eq
              (by ring)) (norm_pos_iff.mpr hu_ne)⟩
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ deriv S t - η)
        (by linarith) hf_cont (fun t ht ↦ (hf_deriv t ht).1)
      have hstep_bd := (hf_deriv c hc).2
      rw [show deriv S c - η = f ((k : ℝ) + 1) - f (k : ℝ) by rw [hslope]; ring] at hstep_bd
      rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]; change |f ((k : ℝ) + 1)| ≤ _
      exact ((add_sub_cancel (f (k : ℝ)) (f ((k : ℝ) + 1))) ▸ abs_add_le (f (k : ℝ))
        (f ((k : ℝ) + 1) - f (k : ℝ))).trans ((add_le_add ih hstep_bd).trans_eq (by ring))

/-- Informal tracking and speed theorem for vanilla GD (`thm: gd`, `tex/theory.tex:21-32`). -/
theorem thm_gd {d : ℕ} (R : RiverValleyLandscape d) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {w₀ : EuclideanSpace ℝ (Fin d)}, w₀ ∈ R.M →
        ∀ {η : ℝ}, 0 ≤ η → η < (1.9 - 2 * R.γ_flat / R.γ_max - 12 * R.κ) / R.γ_max →
          ∃ T₀ : ℝ, ∀ k : ℕ, ∃ Tk : ℝ,
            ‖refFlow R w₀ (T₀ + Tk) - gdIter R.L η w₀ k‖ ≤ C₁ * (R.κ * R.g_max / R.γ) ∧
              |Tk - η * (k : ℝ)| ≤ C₂ * (R.κ + η * R.γ_flat) * (η * (k : ℝ)) := by
  refine ⟨80, by norm_num, 11, by norm_num, fun {w₀} hw₀ {η} hη0 hη_ub ↦ ?_⟩
  obtain ⟨T₀, hT⟩ := thm_gd_formal R hw₀ hη0 hη_ub.le
  exact ⟨T₀, fun k ↦ let ⟨Tk, hc, hs⟩ := hT k; ⟨Tk, hc.trans_eq (by ring), hs⟩⟩

end GDTracking

end Papers.arxiv_2609_30957
