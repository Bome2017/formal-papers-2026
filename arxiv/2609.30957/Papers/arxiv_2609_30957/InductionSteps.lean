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

public import Papers.arxiv_2609_30957.SharpDirections

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Flat-Direction Inductive Step Lemmas

Formalizes the four step-by-step flat-direction and dominance induction lemmas of
arXiv:2609.30957v1 (`tex/appendix/momentum_lemmas.tex:2037-2558`):

- `lem_flat_gradient_one_step_change` (`lem: flat gradient one step change`, lines 2037-2151)
- `lem_induction_1` (`lem: induction 1`, lines 2154-2201)
- `lem_induction_2` (`lem: induction 2`, lines 2206-2279)
- `lem_induction_3` (`lem: induction 3`, lines 2282-2558)
-/

public section

namespace Papers.arxiv_2609_30957

open Filter Matrix Metric Set
open scoped ContDiff RealInnerProductSpace

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Shared Segment Variation, Hessian Bounds, and Momentum Step Estimates -/

private lemma gradient_contDiff_two {d : ℕ} (R : RiverValleyLandscape d) :
    ContDiff ℝ 2 (gradient R.L) :=
  ((InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearEquiv
    |>.toContinuousLinearMap.contDiff).comp
    (contDiff_succ_iff_fderiv.mp (R.L_contDiff_three : ContDiff ℝ ((2 : ℕ) + 1) R.L)).2.2

private lemma differentiableAt_hessianOp {d : ℕ} (R : RiverValleyLandscape d) (z : Euc d) :
    DifferentiableAt ℝ (hessianOp R.L) z := by
  rw [show hessianOp R.L = fderiv ℝ (gradient R.L) from funext (hessianOp_def R.L)]
  exact ((gradient_contDiff_two R).fderiv_right (m := 1) (by norm_num)).differentiable
    one_ne_zero z

private lemma norm_fderiv_hessianOp_le {d : ℕ} (R : RiverValleyLandscape d)
    {z : Euc d} (hz : z ∈ R.U) :
    ‖fderiv ℝ (hessianOp R.L) z‖ ≤ R.κ * R.γ ^ 2 / (2 * R.g_max) := by
  have hrhs_nn : 0 ≤ R.κ * R.γ ^ 2 / (2 * R.g_max) :=
    div_nonneg (mul_nonneg R.κ_nonneg (sq_nonneg _)) (by linarith [R.g_max_pos])
  refine ContinuousLinearMap.opNorm_le_bound _ hrhs_nn fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hrhs_nn (norm_nonneg u)) fun v ↦ ?_
  let X : Euc d := fderiv ℝ (hessianOp R.L) z u v
  by_cases hX : X = 0
  · rw [show fderiv ℝ (hessianOp R.L) z u v = X from rfl, hX, norm_zero]
    positivity
  have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have hd_fderiv : Differentiable ℝ (fderiv ℝ R.L) :=
    ((contDiff_succ_iff_fderiv.mp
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
  have hinner_d1 : HasFDerivAt (fun y ↦ ⟪hessianOp R.L y v, X⟫)
      ((innerSL ℝ X).comp ((ContinuousLinearMap.apply ℝ (Euc d) v).comp
        (fderiv ℝ (hessianOp R.L) z))) z :=
    (((innerSL ℝ X).hasFDerivAt.comp z ((ContinuousLinearMap.apply ℝ (Euc d) v).hasFDerivAt.comp
      z (differentiableAt_hessianOp R z).hasFDerivAt))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [real_inner_comm])
  have hinner_d2 : HasFDerivAt (fun y ↦ iteratedFDeriv ℝ 2 R.L y ![v, X])
      (fderiv ℝ (fun y ↦ iteratedFDeriv ℝ 2 R.L y ![v, X]) z) z :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc d) ℝ ![v, X]).differentiableAt.comp
      z (h2_diff z)).hasFDerivAt
  have huniq := congrArg (fun L : Euc d →L[ℝ] ℝ ↦ L u)
    (((funext h1 : (fun y ↦ ⟪hessianOp R.L y v, X⟫) = _) ▸ hinner_d1).unique hinner_d2)
  have hsq : ‖X‖ ^ 2 = iteratedFDeriv ℝ 3 R.L z (Fin.cons u ![v, X]) := by
    rw [← real_inner_self_eq_norm_sq]
    have hX_eq : ⟪X, X⟫ = fderiv ℝ (fun y ↦ iteratedFDeriv ℝ 2 R.L y ![v, X]) z u := by
      simpa only [X, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        innerSL_apply_apply, real_inner_comm] using huniq
    rw [hX_eq, (h2_diff z).iteratedFDeriv_succ_apply_left']; rfl
  have hbd3 : |iteratedFDeriv ℝ 3 R.L z (Fin.cons u ![v, X])| ≤
      ‖iteratedFDeriv ℝ 3 R.L z‖ * (‖u‖ * ‖v‖ * ‖X‖) := by
    have hop := (iteratedFDeriv ℝ 3 R.L z).le_opNorm (Fin.cons u ![v, X])
    rw [Fin.prod_univ_three] at hop; simpa [Real.norm_eq_abs, mul_assoc] using hop
  have hsq_le : ‖X‖ ^ 2 ≤ (R.κ * R.γ ^ 2 / (2 * R.g_max)) * ‖u‖ * ‖v‖ * ‖X‖ :=
    hsq ▸ (le_abs_self _).trans (hbd3.trans ((mul_le_mul_of_nonneg_right
      (R.item3_spin z hz).2 (by positivity)).trans_eq (by ring)))
  nlinarith

private lemma norm_hessianOp_sub_le_of_segment {d : ℕ} (R : RiverValleyLandscape d)
    {w₁ w₂ : Euc d} (hseg : segment ℝ w₁ w₂ ⊆ R.U) :
    ‖hessianOp R.L w₂ - hessianOp R.L w₁‖ ≤ (R.κ * R.γ ^ 2 / (2 * R.g_max)) * ‖w₂ - w₁‖ :=
  (convex_segment w₁ w₂).norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ ↦ differentiableAt_hessianOp R _)
    (fun _ hx ↦ norm_fderiv_hessianOp_le R (hseg hx))
    (left_mem_segment ℝ w₁ w₂) (right_mem_segment ℝ w₁ w₂)

private lemma norm_flatProj_hessianOp_flatProj_le {d : ℕ} (R : RiverValleyLandscape d)
    {w : Euc d} (hw : w ∈ R.U) (u : Euc d) :
    ‖flatProj R.v_d w (hessianOp R.L w (flatProj R.v_d w u))‖ ≤
      R.γ_flat * ‖flatProj R.v_d w u‖ := by
  have hvu := R.v_d_unit w hw
  let lam_d := hessianEigenvalue R.L R.L_contDiff_two w ⟨d - 1, by have := R.hd; omega⟩
  have heig : hessianOp R.L w (flatProj R.v_d w u) = lam_d • flatProj R.v_d w u := by
    rw [flatProj_apply_of_norm_eq_one hvu u, map_smul, R.v_d_eig w hw, smul_comm,
      ← flatProj_apply_of_norm_eq_one hvu u]
  rw [heig, map_smul, norm_smul, Real.norm_eq_abs,
    show flatProj R.v_d w (flatProj R.v_d w u) = flatProj R.v_d w u from
      DFunLike.congr_fun (flatProj_comp_flatProj R.v_d w) u]
  exact mul_le_mul_of_nonneg_right (abs_lt.mp (R.item2_eigs w hw).2.2 |> fun _ ↦
    (R.item2_eigs w hw).2.2.le) (norm_nonneg _)

private lemma flatProj_grad_next_mvt_le {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} (w₀ : Euc d) (j : ℕ) (hη_pos : 0 < η)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, gdmInterp R.L η β w₀ 0 j s ∈ R.U)
    (hm_next : ‖gdmM R.L η β w₀ 0 (j + 1)‖ ≤ R.g_max)
    (hgrad_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖gradient R.L (gdmInterp R.L η β w₀ 0 j s)‖ ≤ R.g_max)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    let w_j := gdmW R.L η β w₀ 0 j
    let w_τ := gdmInterp R.L η β w₀ 0 j τ
    let m_next := gdmM R.L η β w₀ 0 (j + 1)
    ‖flatProj R.v_d w_τ (gradient R.L w_τ) -
        (flatProj R.v_d w_j (gradient R.L w_j) -
          (τ * η) • flatProj R.v_d w_j (hessianOp R.L w_j (flatProj R.v_d w_j m_next)))‖ ≤
      η * R.γ * R.κ * (1 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ) * ‖m_next‖ := by
  intro w_j w_τ m_next
  have := R.γ_pos; have := R.κ_nonneg; have := R.g_max_pos; have := R.γ_max_nonneg
  have hw_j : w_j ∈ R.U := by simpa [w_j] using hseg 0 ⟨le_rfl, zero_le_one⟩
  let ψ : ℝ → Euc d := fun s ↦
    flatProj R.v_d (gdmInterp R.L η β w₀ 0 j s) (gradient R.L (gdmInterp R.L η β w₀ 0 j s)) +
      s • (η • flatProj R.v_d w_j (hessianOp R.L w_j (flatProj R.v_d w_j m_next)))
  have heq : flatProj R.v_d w_τ (gradient R.L w_τ) -
      (flatProj R.v_d w_j (gradient R.L w_j) -
        (τ * η) • flatProj R.v_d w_j (hessianOp R.L w_j (flatProj R.v_d w_j m_next))) =
      ψ τ - ψ 0 := by
    dsimp [ψ]
    rw [gdmInterp_zero, zero_smul, add_zero, ← smul_assoc, smul_eq_mul]
    abel
  have hψ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) τ, HasDerivAt ψ
      (-η • ((flatProj R.v_d (gdmInterp R.L η β w₀ 0 j s)
          (hessianOp R.L (gdmInterp R.L η β w₀ 0 j s)
            (flatProj R.v_d (gdmInterp R.L η β w₀ 0 j s) m_next)) -
          flatProj R.v_d w_j (hessianOp R.L w_j (flatProj R.v_d w_j m_next))) +
        fderiv ℝ (flatProj R.v_d) (gdmInterp R.L η β w₀ 0 j s) m_next
          (gradient R.L (gdmInterp R.L η β w₀ 0 j s)))) s := by
    intro s hs
    have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hτ.2⟩
    let z := fun r : ℝ ↦ gdmInterp R.L η β w₀ 0 j r
    have hz_U : z s ∈ R.U := hseg s hs1
    have hz_d : HasDerivAt z (-η • m_next) s := by
      rw [show z = fun r : ℝ ↦ w_j + r • (-η • m_next) by
        funext r; dsimp [z, w_j, m_next]; rw [gdmInterp_def]; module]
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (-η • m_next)).const_add w_j
    have hPf_d : HasDerivAt (fun r ↦ flatProj R.v_d (z r))
        (fderiv ℝ (flatProj R.v_d) (z s) (-η • m_next)) s :=
      (R.differentiableAt_flatProj hz_U).hasFDerivAt.comp_hasDerivAt s hz_d
    have hgrad_d : HasDerivAt (fun r ↦ gradient R.L (z r))
        (hessianOp R.L (z s) (-η • m_next)) s := by
      have hg : DifferentiableAt ℝ (gradient R.L) (z s) :=
        (gradient_contDiff_two R).differentiable (by norm_num) (z s)
      rw [hessianOp_def]
      exact hg.hasFDerivAt.comp_hasDerivAt s hz_d
    have hprod : HasDerivAt (fun r ↦ flatProj R.v_d (z r) (gradient R.L (z r)))
        (flatProj R.v_d (z s) (hessianOp R.L (z s) (-η • m_next)) +
          fderiv ℝ (flatProj R.v_d) (z s) (-η • m_next) (gradient R.L (z s))) s :=
      (hPf_d.clm_apply hgrad_d).congr_deriv (add_comm _ _)
    have hlin : HasDerivAt
        (fun r : ℝ ↦ r • (η • flatProj R.v_d w_j (hessianOp R.L w_j (flatProj R.v_d w_j m_next))))
        (η • flatProj R.v_d w_j (hessianOp R.L w_j (flatProj R.v_d w_j m_next))) s := by
      simpa using (hasDerivAt_id' s).smul_const
        (η • flatProj R.v_d w_j (hessianOp R.L w_j (flatProj R.v_d w_j m_next)))
    refine (hprod.add hlin).congr_deriv ?_
    have hsplit_m : flatProj R.v_d (z s) (hessianOp R.L (z s) m_next) =
        flatProj R.v_d (z s) (hessianOp R.L (z s) (flatProj R.v_d (z s) m_next)) := by
      conv_lhs => rw [← flatProj_add_sharpProj R.v_d (z s) m_next, map_add, map_add]
      have hs0 : flatProj R.v_d (z s) (hessianOp R.L (z s) (sharpProj R.v_d (z s) m_next)) = 0 :=
        DFunLike.congr_fun (R.flatProj_comp_hessianOp_comp_sharpProj hz_U) m_next
      rw [hs0, add_zero]
    simp only [map_smul, smul_apply, hsplit_m]
    module
  have hψ_bd : ∀ s ∈ Set.Icc (0 : ℝ) τ,
      ‖-η • ((flatProj R.v_d (gdmInterp R.L η β w₀ 0 j s)
          (hessianOp R.L (gdmInterp R.L η β w₀ 0 j s)
            (flatProj R.v_d (gdmInterp R.L η β w₀ 0 j s) m_next)) -
          flatProj R.v_d w_j (hessianOp R.L w_j (flatProj R.v_d w_j m_next))) +
        fderiv ℝ (flatProj R.v_d) (gdmInterp R.L η β w₀ 0 j s) m_next
          (gradient R.L (gdmInterp R.L η β w₀ 0 j s)))‖ ≤
      η * R.γ * R.κ * (1 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ) * ‖m_next‖ := by
    intro s hs
    have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hτ.2⟩
    set ws := gdmInterp R.L η β w₀ 0 j s
    have hws : ws ∈ R.U := hseg s hs1
    have hP_ch : ‖flatProj R.v_d ws - flatProj R.v_d w_j‖ ≤ η * R.γ * R.κ := by
      simpa [ws, w_j, gdmInterp_zero] using (lem_change_sharp R η β w₀ j hη_pos.le hseg
        hm_next hs1 ⟨le_rfl, zero_le_one⟩).2
    have hseg_s : segment ℝ w_j ws ⊆ R.U := by
      rintro x ⟨a, b, _, hb, hab, rfl⟩
      have hx : a • w_j + b • ws = gdmInterp R.L η β w₀ 0 j (b * s) := by
        have ha' : a = 1 - b := by linarith
        dsimp only [w_j, ws]; rw [gdmInterp_def, gdmInterp_def, ha']; module
      rw [hx]; exact hseg (b * s) ⟨mul_nonneg hb hs1.1, by nlinarith [hs1.2]⟩
    have hdist_s : ‖ws - w_j‖ ≤ η * R.g_max := by
      have hdiff : ws - w_j = (-(s * η)) • m_next := by
        simp only [ws, w_j, gdmInterp_def]; module
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hs1.1,
        abs_of_pos hη_pos]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hs1.2 hη_pos.le |>.trans_eq (one_mul η))
        hm_next (norm_nonneg _) hη_pos.le
    have hH_ch : ‖hessianOp R.L ws - hessianOp R.L w_j‖ ≤ (1 / 2 : ℝ) * η * R.γ ^ 2 * R.κ :=
      (norm_hessianOp_sub_le_of_segment R hseg_s).trans
        ((mul_le_mul_of_nonneg_left hdist_s (by positivity)).trans_eq (by
          field_simp [R.g_max_pos.ne']))
    have h_op : ‖(flatProj R.v_d ws).comp ((hessianOp R.L ws).comp (flatProj R.v_d ws)) -
        (flatProj R.v_d w_j).comp ((hessianOp R.L w_j).comp (flatProj R.v_d w_j))‖ ≤
        2 * η * R.γ * R.γ_max * R.κ + (1 / 2 : ℝ) * η * R.γ ^ 2 * R.κ := by
      have hdecomp : (flatProj R.v_d ws).comp ((hessianOp R.L ws).comp (flatProj R.v_d ws)) -
          (flatProj R.v_d w_j).comp ((hessianOp R.L w_j).comp (flatProj R.v_d w_j)) =
          (flatProj R.v_d ws - flatProj R.v_d w_j).comp
            ((hessianOp R.L ws).comp (flatProj R.v_d ws)) +
          (flatProj R.v_d w_j).comp
            ((hessianOp R.L ws - hessianOp R.L w_j).comp (flatProj R.v_d ws)) +
          (flatProj R.v_d w_j).comp
            ((hessianOp R.L w_j).comp (flatProj R.v_d ws - flatProj R.v_d w_j)) := by
        ext v; simp
      rw [hdecomp]
      have hP1 := norm_flatProj_le_one R.v_d w_j; have hP2 := norm_flatProj_le_one R.v_d ws
      have hH1 := R.norm_hessianOp_le hw_j; have hH2 := R.norm_hessianOp_le hws
      have ht1 : ‖(flatProj R.v_d ws - flatProj R.v_d w_j).comp
          ((hessianOp R.L ws).comp (flatProj R.v_d ws))‖ ≤ η * R.γ * R.κ * R.γ_max :=
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hP_ch ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul hH2 hP2 (norm_nonneg _) R.γ_max_nonneg))
            (norm_nonneg _) (by positivity))).trans_eq (by ring)
      have ht2 : ‖(flatProj R.v_d w_j).comp
          ((hessianOp R.L ws - hessianOp R.L w_j).comp (flatProj R.v_d ws))‖ ≤
          (1 / 2 : ℝ) * η * R.γ ^ 2 * R.κ :=
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hP1 ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul hH_ch hP2 (norm_nonneg _) (by positivity)))
            (norm_nonneg _) zero_le_one)).trans_eq (by ring)
      have ht3 : ‖(flatProj R.v_d w_j).comp
          ((hessianOp R.L w_j).comp (flatProj R.v_d ws - flatProj R.v_d w_j))‖ ≤
          η * R.γ * R.κ * R.γ_max :=
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hP1 ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul hH1 hP_ch (norm_nonneg _) R.γ_max_nonneg))
            (norm_nonneg _) zero_le_one)).trans_eq (by ring)
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
    have hspin : ‖fderiv ℝ (flatProj R.v_d) ws m_next (gradient R.L ws)‖ ≤
        R.γ * R.κ * ‖m_next‖ := by
      have h1 := (ContinuousLinearMap.le_opNorm _ (gradient R.L ws)).trans
        (mul_le_mul (lem_river_spinning R hws m_next).2 (hgrad_seg s hs1) (norm_nonneg _)
          (by positivity))
      exact h1.trans_eq (by field_simp [R.g_max_pos.ne'])
    rw [norm_smul, Real.norm_of_nonpos (neg_lt_zero.mpr hη_pos).le, neg_neg]
    have hdiff_m := (ContinuousLinearMap.le_opNorm _ m_next).trans
      (mul_le_mul_of_nonneg_right h_op (norm_nonneg _))
    have htri' : ‖flatProj R.v_d ws (hessianOp R.L ws (flatProj R.v_d ws m_next)) -
        flatProj R.v_d w_j (hessianOp R.L w_j (flatProj R.v_d w_j m_next)) +
        fderiv ℝ (flatProj R.v_d) ws m_next (gradient R.L ws)‖ ≤
        (2 * η * R.γ * R.γ_max * R.κ + (1 / 2 : ℝ) * η * R.γ ^ 2 * R.κ + R.γ * R.κ) *
          ‖m_next‖ :=
      (norm_add_le _ _).trans (add_le_add hdiff_m hspin |>.trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left htri' hη_pos.le).trans_eq (by ring)
  rw [heq]
  have hmvt := (convex_Icc (0 : ℝ) τ).norm_image_sub_le_of_norm_deriv_le
    (fun s hs ↦ (hψ_deriv s hs).differentiableAt)
    (fun s hs ↦ by rw [(hψ_deriv s hs).deriv]; exact hψ_bd s hs)
    ⟨le_rfl, hτ.1⟩ ⟨hτ.1, le_rfl⟩
  rw [sub_zero, Real.norm_of_nonneg hτ.1] at hmvt
  exact hmvt.trans (mul_le_of_le_one_right (by positivity) hτ.2)

private noncomputable def prevStepFactor (β η γ_flat : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0
  else ((1 - β) * ∑ r ∈ Finset.range j, β ^ r + bSeq β η γ_flat (j - 1)) *
    (1 + 2 * qUnderSeq β η γ_flat (j - 1))

private lemma momentum_plus_grad_step_bound {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} (w₀ : Euc d) (j : ℕ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hη2 : η ∈ intervalI2 β R.γ_flat) (hcEnd : cEnd β R.κ ≤ (3 / 8 : ℝ) * (1 - β))
    (hI2 : ∀ i < j,
      (1 - qUnderSeq β η R.γ_flat i) * ‖flatProj R.v_d (gdmW R.L η β w₀ 0 i)
          (gradient R.L (gdmW R.L η β w₀ 0 i))‖ ≤
        ‖flatProj R.v_d (gdmW R.L η β w₀ 0 (i + 1))
          (gradient R.L (gdmW R.L η β w₀ 0 (i + 1)))‖)
    (hI3 : ∀ i < j,
      ‖((1 - β) * ∑ r ∈ Finset.range (i + 1), β ^ r) •
            flatProj R.v_d (gdmW R.L η β w₀ 0 i) (gradient R.L (gdmW R.L η β w₀ 0 i)) -
          flatProj R.v_d (gdmW R.L η β w₀ 0 i) (gdmM R.L η β w₀ 0 (i + 1))‖ ≤
        bSeq β η R.γ_flat i *
          ‖flatProj R.v_d (gdmW R.L η β w₀ 0 i) (gradient R.L (gdmW R.L η β w₀ 0 i))‖)
    (hI4 : ∀ n ≤ j,
      max ‖sharpProj R.v_d (gdmW R.L η β w₀ 0 n) (gradient R.L (gdmW R.L η β w₀ 0 n))‖
          ‖sharpProj R.v_d (gdmW R.L η β w₀ 0 n) (gdmM R.L η β w₀ 0 n)‖ ≤
        cEnd β R.κ *
          ‖flatProj R.v_d (gdmW R.L η β w₀ 0 n) (gradient R.L (gdmW R.L η β w₀ 0 n))‖) :
    β * ‖gdmM R.L η β w₀ 0 j‖ + (1 - β) * ‖gradient R.L (gdmW R.L η β w₀ 0 j)‖ ≤
      2 * ((1 - β) + β * prevStepFactor β η R.γ_flat j) *
        ‖flatProj R.v_d (gdmW R.L η β w₀ 0 j) (gradient R.L (gdmW R.L η β w₀ 0 j))‖ := by
  let w := gdmW R.L η β w₀ 0; let m := gdmM R.L η β w₀ 0
  let G := fun n ↦ flatProj R.v_d (w n) (gradient R.L (w n))
  have h1mb : 0 ≤ 1 - β := (sub_pos.mpr hβ1).le
  have hη0 : 0 ≤ η := by rw [intervalI2_def, Set.mem_Ioo] at hη2; exact hη2.1.le
  cases j with
  | zero =>
    change β * ‖m 0‖ + (1 - β) * ‖gradient R.L (w 0)‖ ≤
      2 * ((1 - β) + β * prevStepFactor β η R.γ_flat 0) * ‖G 0‖
    have hm0 : m 0 = 0 := gdmM_zero _ _ _ _ _
    have hg0 : ‖gradient R.L (w 0)‖ ≤ (1 + cEnd β R.κ) * ‖G 0‖ := by
      have htri := norm_le_flatProj_add_sharpProj R.v_d (w 0) (gradient R.L (w 0))
      have hps := (le_max_left _ _).trans (hI4 0 le_rfl)
      linarith
    have hprev0 : prevStepFactor β η R.γ_flat 0 = 0 := by simp [prevStepFactor]
    have hc_le : cEnd β R.κ ≤ 1 := by linarith
    rw [hm0, norm_zero, mul_zero, zero_add, hprev0, mul_zero, add_zero]
    nlinarith [mul_le_mul_of_nonneg_left hg0 h1mb, mul_nonneg h1mb (norm_nonneg (G 0))]
  | succ i =>
    change β * ‖m (i + 1)‖ + (1 - β) * ‖gradient R.L (w (i + 1))‖ ≤
      2 * ((1 - β) + β * prevStepFactor β η R.γ_flat (i + 1)) * ‖G (i + 1)‖
    have hi_lt : i < i + 1 := Nat.lt_succ_self i
    have hq_le : qUnderSeq β η R.γ_flat i ≤ 1 / 2 :=
      (qUnderSeq_le_one_div_sixteen hβ0 hβ1 hη2 i).trans (by norm_num : (1 / 16 : ℝ) ≤ 1 / 2)
    have hq_nn : 0 ≤ qUnderSeq β η R.γ_flat i :=
      qUnderSeq_nonneg hβ0.le hβ1 hη0 R.γ_flat_nonneg i
    have hGi_le : ‖G i‖ ≤ (1 + 2 * qUnderSeq β η R.γ_flat i) * ‖G (i + 1)‖ :=
      lem_auxiliary_inequality_1 R hq_nn hq_le (hI2 i hi_lt)
    have hPf_m : ‖flatProj R.v_d (w i) (m (i + 1))‖ ≤
        ((1 - β) * ∑ r ∈ Finset.range (i + 1), β ^ r + bSeq β η R.γ_flat i) * ‖G i‖ := by
      have h1 := hI3 i hi_lt
      have h2 := norm_le_norm_sub_add (flatProj R.v_d (w i) (m (i + 1)))
        (((1 - β) * ∑ r ∈ Finset.range (i + 1), β ^ r) • G i)
      rw [norm_sub_rev] at h2
      have h3 : ‖((1 - β) * ∑ r ∈ Finset.range (i + 1), β ^ r) • G i‖ =
          ((1 - β) * ∑ r ∈ Finset.range (i + 1), β ^ r) * ‖G i‖ := by
        rw [norm_smul, Real.norm_of_nonneg
          (mul_nonneg h1mb (Finset.sum_nonneg fun r _ ↦ pow_nonneg hβ0.le r))]
      linarith
    have hPs_m : ‖sharpProj R.v_d (w i) (m (i + 1))‖ ≤ cEnd β R.κ * ‖G i‖ := by
      have hrec : sharpProj R.v_d (w i) (m (i + 1)) =
          β • sharpProj R.v_d (w i) (m i) +
            (1 - β) • sharpProj R.v_d (w i) (gradient R.L (w i)) := by
        change sharpProj R.v_d (w i) (gdmM R.L η β w₀ 0 (i + 1)) = _
        rw [gdmM_succ, map_add, map_smul, map_smul]
      have htri := hrec ▸ norm_add_le (β • sharpProj R.v_d (w i) (m i))
        ((1 - β) • sharpProj R.v_d (w i) (gradient R.L (w i)))
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ0.le, Real.norm_of_nonneg h1mb] at htri
      have h4i := hI4 i hi_lt.le
      nlinarith [(le_max_left _ _).trans h4i, (le_max_right _ _).trans h4i]
    have hm_le : ‖m (i + 1)‖ ≤
        (prevStepFactor β η R.γ_flat (i + 1) +
          cEnd β R.κ * (1 + 2 * qUnderSeq β η R.γ_flat i)) * ‖G (i + 1)‖ := by
      have htri := norm_le_flatProj_add_sharpProj R.v_d (w i) (m (i + 1))
      have hsum : ‖m (i + 1)‖ ≤
          (((1 - β) * ∑ r ∈ Finset.range (i + 1), β ^ r + bSeq β η R.γ_flat i) +
            cEnd β R.κ) * ‖G i‖ := by linarith
      have hsum_nn : 0 ≤ ((1 - β) * ∑ r ∈ Finset.range (i + 1), β ^ r +
          bSeq β η R.γ_flat i) + cEnd β R.κ := by
        have hb_nn := bSeq_nonneg hβ0.le hβ1 hη0 R.γ_flat_nonneg i
        have hce_nn : 0 ≤ cEnd β R.κ := by
          rw [cEnd_def]; exact mul_nonneg (mul_nonneg zero_le_three (paramB_pos hβ1).le)
            (Real.rpow_nonneg R.κ_nonneg _)
        exact add_nonneg (add_nonneg (mul_nonneg h1mb (Finset.sum_nonneg fun r _ ↦
          pow_nonneg hβ0.le r)) hb_nn) hce_nn
      calc ‖m (i + 1)‖
          ≤ (((1 - β) * ∑ r ∈ Finset.range (i + 1), β ^ r + bSeq β η R.γ_flat i) +
              cEnd β R.κ) * ‖G i‖ := hsum
        _ ≤ (((1 - β) * ∑ r ∈ Finset.range (i + 1), β ^ r + bSeq β η R.γ_flat i) +
              cEnd β R.κ) * ((1 + 2 * qUnderSeq β η R.γ_flat i) * ‖G (i + 1)‖) :=
            mul_le_mul_of_nonneg_left hGi_le hsum_nn
        _ = (prevStepFactor β η R.γ_flat (i + 1) +
              cEnd β R.κ * (1 + 2 * qUnderSeq β η R.γ_flat i)) * ‖G (i + 1)‖ := by
            simp only [prevStepFactor, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            ring
    have hg_le : ‖gradient R.L (w (i + 1))‖ ≤ (1 + cEnd β R.κ) * ‖G (i + 1)‖ := by
      have htri := norm_le_flatProj_add_sharpProj R.v_d (w (i + 1)) (gradient R.L (w (i + 1)))
      have h4 := (le_max_left _ _).trans (hI4 (i + 1) le_rfl)
      linarith
    have hR_ge : 1 - β ≤ prevStepFactor β η R.γ_flat (i + 1) := by
      simp only [prevStepFactor, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have hsum1 : 1 ≤ ∑ r ∈ Finset.range (i + 1), β ^ r := by
        rw [Finset.sum_range_succ']
        have := Finset.sum_nonneg (s := Finset.range i) fun r _ ↦ pow_nonneg hβ0.le (r + 1)
        simp only [pow_zero]; linarith
      have hb_nn := bSeq_nonneg hβ0.le hβ1 hη0 R.γ_flat_nonneg i
      have hs1 : 1 - β ≤ (1 - β) * ∑ r ∈ Finset.range (i + 1), β ^ r :=
        le_mul_of_one_le_right h1mb hsum1
      nlinarith
    have hc_small : cEnd β R.κ * (1 + 2 * β * qUnderSeq β η R.γ_flat i) ≤
        (1 - β) + β * prevStepFactor β η R.γ_flat (i + 1) := by
      have hce_nn : 0 ≤ cEnd β R.κ := by
        rw [cEnd_def]; exact mul_nonneg (mul_nonneg zero_le_three (paramB_pos hβ1).le)
          (Real.rpow_nonneg R.κ_nonneg _)
      have h1 : 1 + 2 * β * qUnderSeq β η R.γ_flat i ≤ 1 + β := by nlinarith
      have h2 : cEnd β R.κ * (1 + 2 * β * qUnderSeq β η R.γ_flat i) ≤ (1 - β) * (1 + β) :=
        mul_le_mul (by linarith) h1 (by positivity) h1mb
      nlinarith
    have hcomb : β * (prevStepFactor β η R.γ_flat (i + 1) +
          cEnd β R.κ * (1 + 2 * qUnderSeq β η R.γ_flat i)) + (1 - β) * (1 + cEnd β R.κ) ≤
        2 * ((1 - β) + β * prevStepFactor β η R.γ_flat (i + 1)) := by
      linarith [show β * (prevStepFactor β η R.γ_flat (i + 1) +
          cEnd β R.κ * (1 + 2 * qUnderSeq β η R.γ_flat i)) + (1 - β) * (1 + cEnd β R.κ) =
        ((1 - β) + β * prevStepFactor β η R.γ_flat (i + 1)) +
          cEnd β R.κ * (1 + 2 * β * qUnderSeq β η R.γ_flat i) by ring]
    exact (add_le_add (mul_le_mul_of_nonneg_left hm_le hβ0.le)
      (mul_le_mul_of_nonneg_left hg_le h1mb)).trans <|
      (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hcomb (norm_nonneg _))

/-! ### 2. `lem: flat gradient one step change` and `lem: induction 1` -/

/-- One-step variation of the flat-direction gradient (`lem: flat gradient one step change`,
`tex/appendix/momentum_lemmas.tex:2037-2151`). -/
theorem lem_flat_gradient_one_step_change {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} (w₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : 1 ≤ k)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβS : paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β)
    (hη1 : η ∈ intervalI1 β R.γ_max R.κ)
    (hη2 : η ∈ intervalI2 β R.γ_flat) (hη3 : η ∈ intervalI3 β R.γ_flat)
    (hseg : ∀ j ≤ k - 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, gdmInterp R.L η β w₀ 0 j s ∈ R.U)
    (hgrad : ∀ j ≤ k - 1, ‖gradient R.L (gdmW R.L η β w₀ 0 j)‖ ≤ R.g_max)
    (hgrad_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖gradient R.L (gdmInterp R.L η β w₀ 0 (k - 1) s)‖ ≤ R.g_max)
    (hI2 : ∀ j ≤ k - 1,
      (1 - qUnderSeq β η R.γ_flat j) * ‖flatProj R.v_d (gdmW R.L η β w₀ 0 j)
          (gradient R.L (gdmW R.L η β w₀ 0 j))‖ ≤
        ‖flatProj R.v_d (gdmW R.L η β w₀ 0 (j + 1))
          (gradient R.L (gdmW R.L η β w₀ 0 (j + 1)))‖)
    (hI3 : ∀ j ≤ k - 1,
      ‖((1 - β) * ∑ r ∈ Finset.range (j + 1), β ^ r) •
            flatProj R.v_d (gdmW R.L η β w₀ 0 j) (gradient R.L (gdmW R.L η β w₀ 0 j)) -
          flatProj R.v_d (gdmW R.L η β w₀ 0 j) (gdmM R.L η β w₀ 0 (j + 1))‖ ≤
        bSeq β η R.γ_flat j *
          ‖flatProj R.v_d (gdmW R.L η β w₀ 0 j) (gradient R.L (gdmW R.L η β w₀ 0 j))‖)
    (hI4 : ∀ n ≤ k - 1,
      max ‖sharpProj R.v_d (gdmW R.L η β w₀ 0 n) (gradient R.L (gdmW R.L η β w₀ 0 n))‖
          ‖sharpProj R.v_d (gdmW R.L η β w₀ 0 n) (gdmM R.L η β w₀ 0 n)‖ ≤
        cEnd β R.κ *
          ‖flatProj R.v_d (gdmW R.L η β w₀ 0 n) (gradient R.L (gdmW R.L η β w₀ 0 n))‖) :
    let G := fun n ↦ flatProj R.v_d (gdmW R.L η β w₀ 0 n) (gradient R.L (gdmW R.L η β w₀ 0 n))
    ‖G k - G (k - 1)‖ ≤
      qUnderSeq β η R.γ_flat (k - 1) * (1 + 2 * qUnderSeq β η R.γ_flat (k - 1)) * ‖G k‖ := by
  intro G
  let w := gdmW R.L η β w₀ 0; let m := gdmM R.L η β w₀ 0
  have hkm : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hw_km : w (k - 1) ∈ R.U := by simpa [w] using hseg (k - 1) le_rfl 0 ⟨le_rfl, zero_le_one⟩
  have hη_pos := (intervalI_eta_γmax_le R hw_km hβ1 hη1).1
  have hm_k : ‖m k‖ ≤ R.g_max := by
    have h1 := lem_uniform_momentum_bound R hβ0.le hβ1 hgrad
    dsimp only [m]; rwa [← hkm]
  have hmvt := flatProj_grad_next_mvt_le R w₀ (k - 1) hη_pos (hseg (k - 1) le_rfl)
    (by simpa only [hkm] using hm_k) hgrad_seg ⟨zero_le_one, le_rfl⟩
  dsimp only at hmvt
  rw [gdmInterp_one, hkm, one_mul] at hmvt
  have hfirst : ‖η • flatProj R.v_d (w (k - 1)) (hessianOp R.L (w (k - 1))
      (flatProj R.v_d (w (k - 1)) (m k)))‖ ≤
      η * R.γ_flat * ((1 - β) * ∑ r ∈ Finset.range k, β ^ r + bSeq β η R.γ_flat (k - 1)) *
        ‖G (k - 1)‖ := by
    have hPf_m : ‖flatProj R.v_d (w (k - 1)) (m k)‖ ≤
        ((1 - β) * ∑ r ∈ Finset.range k, β ^ r + bSeq β η R.γ_flat (k - 1)) * ‖G (k - 1)‖ := by
      have h1 := hI3 (k - 1) le_rfl
      rw [hkm] at h1
      have h2 := norm_le_norm_sub_add (flatProj R.v_d (w (k - 1)) (m k))
        (((1 - β) * ∑ r ∈ Finset.range k, β ^ r) • G (k - 1))
      rw [norm_sub_rev] at h2
      have h3 : ‖((1 - β) * ∑ r ∈ Finset.range k, β ^ r) • G (k - 1)‖ =
          ((1 - β) * ∑ r ∈ Finset.range k, β ^ r) * ‖G (k - 1)‖ := by
        rw [norm_smul, Real.norm_of_nonneg
          (mul_nonneg (sub_pos.mpr hβ1).le (Finset.sum_nonneg fun r _ ↦ pow_nonneg hβ0.le r))]
      linarith
    rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
    exact (mul_le_mul_of_nonneg_left
      ((norm_flatProj_hessianOp_flatProj_le R hw_km _).trans
        (mul_le_mul_of_nonneg_left hPf_m R.γ_flat_nonneg)) hη_pos.le).trans_eq (by ring)
  have hm_bd : ‖m k‖ ≤
      2 * ((1 - β) + β * prevStepFactor β η R.γ_flat (k - 1)) * ‖G (k - 1)‖ := by
    have hrec : m k = β • m (k - 1) + (1 - β) • gradient R.L (w (k - 1)) := by
      change gdmM R.L η β w₀ 0 k = _
      conv_lhs => rw [← hkm, gdmM_succ]
    have htri := hrec ▸ norm_add_le (β • m (k - 1)) ((1 - β) • gradient R.L (w (k - 1)))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ0.le,
      Real.norm_of_nonneg (sub_pos.mpr hβ1).le] at htri
    have hcEnd := (prop_useful_properties_item6 R hw_km hβ0 hβ1 hβS).1
    have hstep := momentum_plus_grad_step_bound R w₀ (k - 1) hβ0 hβ1 hη2 hcEnd
      (fun i hi ↦ hI2 i hi.le) (fun i hi ↦ hI3 i hi.le) hI4
    exact htri.trans hstep
  have hrem_nn : 0 ≤ η * R.γ * R.κ * (1 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ) := by
    have := R.γ_pos; have := R.κ_nonneg; have := R.γ_max_nonneg; positivity
  have hpre : ‖G k - G (k - 1)‖ ≤
      (η * R.γ_flat * ((1 - β) * ∑ r ∈ Finset.range k, β ^ r + bSeq β η R.γ_flat (k - 1)) +
        2 * η * R.γ * R.κ * (1 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ) *
          ((1 - β) + β * prevStepFactor β η R.γ_flat (k - 1))) * ‖G (k - 1)‖ := by
    have htri : ‖G k - G (k - 1)‖ ≤
        ‖G k - (G (k - 1) - η • flatProj R.v_d (w (k - 1)) (hessianOp R.L (w (k - 1))
          (flatProj R.v_d (w (k - 1)) (m k))))‖ +
        ‖η • flatProj R.v_d (w (k - 1)) (hessianOp R.L (w (k - 1))
          (flatProj R.v_d (w (k - 1)) (m k)))‖ := by
      have h := norm_le_norm_sub_add (G k - G (k - 1))
        (-(η • flatProj R.v_d (w (k - 1)) (hessianOp R.L (w (k - 1))
          (flatProj R.v_d (w (k - 1)) (m k)))))
      rw [sub_neg_eq_add, norm_neg] at h
      rwa [show G k - G (k - 1) + η • flatProj R.v_d (w (k - 1)) (hessianOp R.L (w (k - 1))
          (flatProj R.v_d (w (k - 1)) (m k))) =
          G k - (G (k - 1) - η • flatProj R.v_d (w (k - 1)) (hessianOp R.L (w (k - 1))
            (flatProj R.v_d (w (k - 1)) (m k)))) by abel] at h
    linarith [htri, hfirst, hmvt.trans (mul_le_mul_of_nonneg_left hm_bd hrem_nn)]
  have hqhat_le :
      η * R.γ_flat * ((1 - β) * ∑ r ∈ Finset.range k, β ^ r + bSeq β η R.γ_flat (k - 1)) +
      2 * η * R.γ * R.κ * (1 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ) *
        ((1 - β) + β * prevStepFactor β η R.γ_flat (k - 1)) ≤ qUnderSeq β η R.γ_flat (k - 1) := by
    have hC1 := prop_useful_properties_item1 R hw_km hβ0 hβ1 hη1
    have hκγ := R.item2_scales.1
    have hb_k1 := prop_useful_properties_item4 hβ0 hβ1 hη3 (k - 1)
    have hfactor2 : (1 - β) + β * prevStepFactor β η R.γ_flat (k - 1) ≤
        2 * (1 - β) * (∑ r ∈ Finset.range k, β ^ r) *
          (1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β))) := by
      have hq_2 := mul_le_mul_of_nonneg_left
        (prop_useful_properties_item2 hη2) (by norm_num : (0 : ℝ) ≤ 2)
      cases k with
      | zero => omega
      | succ j =>
        cases j with
        | zero =>
          simp only [prevStepFactor, Nat.sub_self, ↓reduceIte, mul_zero, add_zero,
            Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one]
          have h1mb := (sub_pos.mpr hβ1).le
          have hq_nn' : 0 ≤ 2 * η * R.γ_flat * (1 + 6 * paramC β) := by
            have := (paramC_pos hβ0 hβ1).le; positivity [R.γ_flat_nonneg]
          nlinarith
        | succ m =>
          have hb_m := prop_useful_properties_item4 hβ0 hβ1 hη3 m
          have hq_m := prop_useful_properties_item7 R hβ0 hβ1 ⟨⟨hη1, hη2⟩, hη3⟩ m
          have hq_nn' : 0 ≤ 2 * η * R.γ_flat * (1 + 6 * paramC β) := by
            have := (paramC_pos hβ0 hβ1).le; positivity [R.γ_flat_nonneg]
          have h12 : 1 + 2 * qUnderSeq β η R.γ_flat m ≤
              1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β)) := by linarith
          have hsum_eq : (1 - β) + β * (2 * (1 - β) * ∑ r ∈ Finset.range (m + 1), β ^ r) =
              (1 - β) * (1 + 2 * ∑ r ∈ Finset.range (m + 1), β ^ (r + 1)) := by
            have h : ∑ r ∈ Finset.range (m + 1), β ^ (r + 1) =
                β * ∑ r ∈ Finset.range (m + 1), β ^ r := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
            rw [h]; ring
          have hsum_le : 1 + 2 * ∑ r ∈ Finset.range (m + 1), β ^ (r + 1) ≤
              2 * ∑ r ∈ Finset.range (m + 1 + 1), β ^ r := by
            linarith [Finset.sum_range_succ' (fun r ↦ β ^ r) (m + 1), pow_zero β]
          have h1mb := (sub_pos.mpr hβ1).le
          have hsum_nn : 0 ≤ ∑ r ∈ Finset.range (m + 1), β ^ r :=
            Finset.sum_nonneg fun r _ ↦ pow_nonneg hβ0.le r
          have hprev_le : prevStepFactor β η R.γ_flat (m + 1) ≤
              (2 * (1 - β) * ∑ r ∈ Finset.range (m + 1), β ^ r) *
                (1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β))) := by
            simp only [prevStepFactor, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            exact mul_le_mul (by linarith) h12 (by
              have := qUnderSeq_nonneg hβ0.le hβ1 hη_pos.le R.γ_flat_nonneg m; linarith)
              (mul_nonneg (mul_nonneg zero_le_two h1mb) hsum_nn)
          have h1p_ge : 1 ≤ 1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β)) := by linarith
          calc (1 - β) + β * prevStepFactor β η R.γ_flat (m + 1)
              ≤ (1 - β) * (1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β))) +
                  β * ((2 * (1 - β) * ∑ r ∈ Finset.range (m + 1), β ^ r) *
                    (1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β)))) :=
                add_le_add (le_mul_of_one_le_right h1mb h1p_ge)
                  (mul_le_mul_of_nonneg_left hprev_le hβ0.le)
            _ = ((1 - β) + β * (2 * (1 - β) * ∑ r ∈ Finset.range (m + 1), β ^ r)) *
                  (1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β))) := by ring
            _ = (1 - β) * (1 + 2 * ∑ r ∈ Finset.range (m + 1), β ^ (r + 1)) *
                  (1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β))) := by rw [hsum_eq]
            _ ≤ (1 - β) * (2 * ∑ r ∈ Finset.range (m + 1 + 1), β ^ r) *
                  (1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β))) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hsum_le h1mb) (by linarith)
            _ = 2 * (1 - β) * (∑ r ∈ Finset.range (m + 1 + 1), β ^ r) *
                  (1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β))) := by ring
    have ht1 : η * R.γ_flat * ((1 - β) * ∑ r ∈ Finset.range k, β ^ r + bSeq β η R.γ_flat (k - 1)) ≤
        2 * η * R.γ_flat * (1 - β) * ∑ r ∈ Finset.range k, β ^ r := by
      rw [← hkm, Nat.add_sub_cancel] at hb_k1 ⊢
      have := mul_le_mul_of_nonneg_left (by linarith :
        (1 - β) * ∑ r ∈ Finset.range (k - 1 + 1), β ^ r + bSeq β η R.γ_flat (k - 1) ≤
          2 * (1 - β) * ∑ r ∈ Finset.range (k - 1 + 1), β ^ r)
        (mul_nonneg hη_pos.le R.γ_flat_nonneg)
      linarith
    have ht2 : 2 * η * R.γ * R.κ * (1 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ) *
        ((1 - β) + β * prevStepFactor β η R.γ_flat (k - 1)) ≤
        4 * η * R.γ_flat * paramC β *
          (1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β))) *
          (1 - β) * ∑ r ∈ Finset.range k, β ^ r := by
      have hA : 2 * η * R.γ * R.κ * (1 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ) ≤
          2 * η * R.γ_flat * paramC β := by
        have h1 : 2 * η * (R.γ * R.κ) ≤ 2 * η * R.γ_flat :=
          mul_le_mul_of_nonneg_left (by linarith [hκγ]) (mul_nonneg zero_le_two hη_pos.le)
        have h2 : 1 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ ≤ paramC β := by linarith
        have hp1 : 0 ≤ 2 * η * (R.γ * R.κ) := by have := R.γ_pos; have := R.κ_nonneg; positivity
        have hp2 : 0 ≤ 1 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ := by
          have := R.γ_pos; have := R.γ_max_nonneg; positivity
        have hgf_nn := R.γ_flat_nonneg
        exact ((mul_le_mul h1 h2 hp2 (by positivity)).trans_eq' (by ring)).trans_eq (by ring)
      have hfac_nn : 0 ≤ (1 - β) + β * prevStepFactor β η R.γ_flat (k - 1) := by
        cases k with
        | zero => omega
        | succ j =>
          cases j with
          | zero =>
            simp only [prevStepFactor, zero_add, tsub_self, ↓reduceIte, mul_zero, add_zero]
            exact sub_nonneg.mpr hβ1.le
          | succ m =>
            simp only [prevStepFactor, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            have hb_nn := bSeq_nonneg hβ0.le hβ1 hη_pos.le R.γ_flat_nonneg m
            have hq_nn' := qUnderSeq_nonneg hβ0.le hβ1 hη_pos.le R.γ_flat_nonneg m
            have h1mb := (sub_pos.mpr hβ1).le
            have hsum_nn : 0 ≤ ∑ r ∈ Finset.range (m + 1), β ^ r :=
              Finset.sum_nonneg fun r _ ↦ pow_nonneg hβ0.le r
            positivity
      have hpos : 0 ≤ 2 * η * R.γ_flat * paramC β :=
        by have := (paramC_pos hβ0 hβ1).le; positivity [R.γ_flat_nonneg]
      exact (mul_le_mul hA hfactor2 hfac_nn hpos).trans_eq (by ring)
    rw [qUnderSeq_def, ← hkm, Nat.add_sub_cancel]
    rw [← hkm, Nat.add_sub_cancel] at ht1 ht2
    linarith [ht1, ht2, show 2 * η * R.γ_flat *
        (1 + 2 * paramC β * (1 + 4 * η * R.γ_flat * (1 + 6 * paramC β))) *
        (1 - β) * ∑ r ∈ Finset.range (k - 1 + 1), β ^ r =
      2 * η * R.γ_flat * (1 - β) * ∑ r ∈ Finset.range (k - 1 + 1), β ^ r +
        4 * η * R.γ_flat * paramC β *
          (1 + 2 * (2 * η * R.γ_flat * (1 + 6 * paramC β))) *
          (1 - β) * ∑ r ∈ Finset.range (k - 1 + 1), β ^ r by ring]
  have hq_nn := qUnderSeq_nonneg hβ0.le hβ1 hη_pos.le R.γ_flat_nonneg (k - 1)
  have hq_half := (qUnderSeq_le_one_div_sixteen hβ0 hβ1 hη2 (k - 1)).trans
    (by norm_num : (1 / 16 : ℝ) ≤ 1 / 2)
  have hGi := lem_auxiliary_inequality_1 R hq_nn hq_half (hI2 (k - 1) le_rfl)
  rw [hkm] at hGi
  exact (hpre.trans (mul_le_mul_of_nonneg_right hqhat_le (norm_nonneg _))).trans
    ((mul_le_mul_of_nonneg_left hGi hq_nn).trans_eq (by ring))

/-- Induction step 1 for the flat-direction momentum moving-average error (`lem: induction 1`,
`tex/appendix/momentum_lemmas.tex:2154-2201`). -/
theorem lem_induction_1 {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} (w₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : 1 ≤ k)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβS : paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β)
    (hη1 : η ∈ intervalI1 β R.γ_max R.κ)
    (hη2 : η ∈ intervalI2 β R.γ_flat) (hη3 : η ∈ intervalI3 β R.γ_flat)
    (hw₀ : w₀ ∈ R.M)
    (hseg : ∀ j ≤ k - 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, gdmInterp R.L η β w₀ 0 j s ∈ R.U)
    (hgrad : ∀ j ≤ k - 1, ‖gradient R.L (gdmW R.L η β w₀ 0 j)‖ ≤ R.g_max)
    (hgrad_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖gradient R.L (gdmInterp R.L η β w₀ 0 (k - 1) s)‖ ≤ R.g_max)
    (hI2 : ∀ j ≤ k - 1,
      (1 - qUnderSeq β η R.γ_flat j) * ‖flatProj R.v_d (gdmW R.L η β w₀ 0 j)
          (gradient R.L (gdmW R.L η β w₀ 0 j))‖ ≤
        ‖flatProj R.v_d (gdmW R.L η β w₀ 0 (j + 1))
          (gradient R.L (gdmW R.L η β w₀ 0 (j + 1)))‖)
    (hI3 : ∀ j ≤ k - 1,
      ‖((1 - β) * ∑ r ∈ Finset.range (j + 1), β ^ r) •
            flatProj R.v_d (gdmW R.L η β w₀ 0 j) (gradient R.L (gdmW R.L η β w₀ 0 j)) -
          flatProj R.v_d (gdmW R.L η β w₀ 0 j) (gdmM R.L η β w₀ 0 (j + 1))‖ ≤
        bSeq β η R.γ_flat j *
          ‖flatProj R.v_d (gdmW R.L η β w₀ 0 j) (gradient R.L (gdmW R.L η β w₀ 0 j))‖)
    (hI4 : ∀ n ≤ k - 1,
      max ‖sharpProj R.v_d (gdmW R.L η β w₀ 0 n) (gradient R.L (gdmW R.L η β w₀ 0 n))‖
          ‖sharpProj R.v_d (gdmW R.L η β w₀ 0 n) (gdmM R.L η β w₀ 0 n)‖ ≤
        cEnd β R.κ *
          ‖flatProj R.v_d (gdmW R.L η β w₀ 0 n) (gradient R.L (gdmW R.L η β w₀ 0 n))‖) :
    let G := fun n ↦ flatProj R.v_d (gdmW R.L η β w₀ 0 n) (gradient R.L (gdmW R.L η β w₀ 0 n))
    let qtildeB := (1 + 2 * qUnderSeq β η R.γ_flat (k - 1)) *
      (β * bSeq β η R.γ_flat (k - 1) +
        β * (1 - β) * (∑ j ∈ Finset.range k, β ^ j) * qUnderSeq β η R.γ_flat (k - 1) +
        R.κ * η * R.γ * β *
          (1 + (1 - β) * ∑ j ∈ Finset.range k, β ^ j + bSeq β η R.γ_flat (k - 1)))
    ‖((1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j) • G k -
        flatProj R.v_d (gdmW R.L η β w₀ 0 k) (gdmM R.L η β w₀ 0 (k + 1))‖ ≤
      qtildeB * ‖G k‖ := by
  intro G qtildeB
  let w := gdmW R.L η β w₀ 0; let m := gdmM R.L η β w₀ 0
  have hkm : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hw_km : w (k - 1) ∈ R.U := by simpa [w] using hseg (k - 1) le_rfl 0 ⟨le_rfl, zero_le_one⟩
  have hη_pos := (intervalI_eta_γmax_le R hw_km hβ1 hη1).1
  have hq_nn := qUnderSeq_nonneg hβ0.le hβ1 hη_pos.le R.γ_flat_nonneg (k - 1)
  have hq_half := (qUnderSeq_le_one_div_sixteen hβ0 hβ1 hη2 (k - 1)).trans
    (by norm_num : (1 / 16 : ℝ) ≤ 1 / 2)
  have hGk1 : ‖G (k - 1)‖ ≤ (1 + 2 * qUnderSeq β η R.γ_flat (k - 1)) * ‖G k‖ := by
    have h := lem_auxiliary_inequality_1 R hq_nn hq_half (hI2 (k - 1) le_rfl)
    rwa [hkm] at h
  have hdiff_G := lem_flat_gradient_one_step_change R w₀ k hk hβ0 hβ1 hβS hη1 hη2 hη3
    hseg hgrad hgrad_seg hI2 hI3 hI4
  have hm_k_norm : ‖m k‖ ≤ R.g_max := by
    have h1 := lem_uniform_momentum_bound R hβ0.le hβ1 hgrad
    dsimp only [m]; rwa [← hkm]
  have hch_Pf : ‖(flatProj R.v_d (w (k - 1)) - flatProj R.v_d (w k)) (m k)‖ ≤
      η * R.γ * R.κ * ‖m k‖ := by
    have hm_km : ‖gdmM R.L η β w₀ 0 (k - 1 + 1)‖ ≤ R.g_max := by
      dsimp only [m] at hm_k_norm; rwa [hkm]
    have hch := (lem_change_sharp R η β w₀ (k - 1) hη_pos.le (hseg (k - 1) le_rfl) hm_km
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).2
    rw [gdmInterp_zero, gdmInterp_one, hkm] at hch
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hch (norm_nonneg _))
  have hPf_mk : ‖flatProj R.v_d (w (k - 1)) (m k)‖ ≤
      ((1 - β) * ∑ j ∈ Finset.range k, β ^ j + bSeq β η R.γ_flat (k - 1)) *
        (1 + 2 * qUnderSeq β η R.γ_flat (k - 1)) * ‖G k‖ := by
    have h1 := hI3 (k - 1) le_rfl; rw [hkm] at h1
    have h2 := norm_le_norm_sub_add (flatProj R.v_d (w (k - 1)) (m k))
      (((1 - β) * ∑ j ∈ Finset.range k, β ^ j) • G (k - 1))
    rw [norm_sub_rev] at h2
    have h3 : ‖((1 - β) * ∑ j ∈ Finset.range k, β ^ j) • G (k - 1)‖ =
        ((1 - β) * ∑ j ∈ Finset.range k, β ^ j) * ‖G (k - 1)‖ := by
      rw [norm_smul, Real.norm_of_nonneg
        (mul_nonneg (sub_pos.mpr hβ1).le (Finset.sum_nonneg fun j _ ↦ pow_nonneg hβ0.le j))]
    have h4 : ‖flatProj R.v_d (w (k - 1)) (m k)‖ ≤
        ((1 - β) * ∑ j ∈ Finset.range k, β ^ j + bSeq β η R.γ_flat (k - 1)) * ‖G (k - 1)‖ := by
      linarith
    have hb_nn := bSeq_nonneg hβ0.le hβ1 hη_pos.le R.γ_flat_nonneg (k - 1)
    have hsum_nn := mul_nonneg (sub_pos.mpr hβ1).le
      (Finset.sum_nonneg (s := Finset.range k) fun j _ ↦ pow_nonneg hβ0.le j)
    exact (h4.trans (mul_le_mul_of_nonneg_left hGk1 (add_nonneg hsum_nn hb_nn))).trans_eq
      (by ring)
  have hPs_mk : ‖sharpProj R.v_d (w (k - 1)) (m k)‖ ≤
      (1 + 2 * qUnderSeq β η R.γ_flat (k - 1)) * ‖G k‖ := by
    cases k with
    | zero => omega
    | succ j =>
      cases j with
      | zero =>
        change ‖sharpProj R.v_d (w 0) (m 1)‖ ≤ _
        have hm1 : sharpProj R.v_d (w 0) (m 1) = 0 := by
          dsimp only [w, m]
          rw [gdmM_succ, gdmM_zero, gdmW_zero, smul_zero, zero_add, map_smul,
            R.sharpProj_gradient_eq_zero_of_mem hw₀, smul_zero]
        rw [hm1, norm_zero]
        exact mul_nonneg (by linarith) (norm_nonneg _)
      | succ i =>
        have hrec : sharpProj R.v_d (w (i + 1)) (m (i + 2)) =
            β • sharpProj R.v_d (w (i + 1)) (m (i + 1)) +
              (1 - β) • sharpProj R.v_d (w (i + 1)) (gradient R.L (w (i + 1))) := by
          change sharpProj R.v_d (w (i + 1)) (gdmM R.L η β w₀ 0 (i + 2)) = _
          rw [gdmM_succ, map_add, map_smul, map_smul]
        have htri := hrec ▸ norm_add_le (β • sharpProj R.v_d (w (i + 1)) (m (i + 1)))
          ((1 - β) • sharpProj R.v_d (w (i + 1)) (gradient R.L (w (i + 1))))
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ0.le,
          Real.norm_of_nonneg (sub_pos.mpr hβ1).le] at htri
        have h4 := hI4 (i + 1) le_rfl
        have hle1 : ‖sharpProj R.v_d (w (i + 1)) (m (i + 2))‖ ≤
            cEnd β R.κ * ‖G (i + 1)‖ := by
          nlinarith [(le_max_left _ _).trans h4, (le_max_right _ _).trans h4]
        have hc_le : cEnd β R.κ ≤ 1 := by
          linarith [(prop_useful_properties_item6 R hw_km hβ0 hβ1 hβS).1]
        have hle2 : cEnd β R.κ * ‖G (i + 1)‖ ≤ 1 * ‖G (i + 1)‖ :=
          mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)
        rw [one_mul] at hle2
        exact (hle1.trans hle2).trans hGk1
  have hdecomp : ((1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j) • G k -
      flatProj R.v_d (w k) (m (k + 1)) =
      β • (((1 - β) * ∑ r ∈ Finset.range k, β ^ r) • G (k - 1) -
        flatProj R.v_d (w (k - 1)) (m k)) +
      (β * (1 - β) * ∑ r ∈ Finset.range k, β ^ r) • (G k - G (k - 1)) +
      β • ((flatProj R.v_d (w (k - 1)) - flatProj R.v_d (w k)) (m k)) := by
    have hPf_m1 : flatProj R.v_d (w k) (m (k + 1)) =
        β • flatProj R.v_d (w k) (m k) + (1 - β) • G k := by
      change flatProj R.v_d (w k) (gdmM R.L η β w₀ 0 (k + 1)) = _
      rw [gdmM_succ, map_add, map_smul, map_smul]
    have hsum_split : (1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j =
        (1 - β) + β * ((1 - β) * ∑ r ∈ Finset.range k, β ^ r) := by
      have h : ∑ r ∈ Finset.range k, β ^ (r + 1) = β * ∑ r ∈ Finset.range k, β ^ r := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [Finset.sum_range_succ', pow_zero, mul_add, h]; ring
    rw [hPf_m1, hsum_split, add_smul]
    simp only [sub_apply, smul_sub, smul_smul, mul_assoc]
    abel
  have h1 : ‖β • (((1 - β) * ∑ r ∈ Finset.range k, β ^ r) • G (k - 1) -
      flatProj R.v_d (w (k - 1)) (m k))‖ ≤
      β * bSeq β η R.γ_flat (k - 1) * (1 + 2 * qUnderSeq β η R.γ_flat (k - 1)) * ‖G k‖ := by
    rw [norm_smul, Real.norm_of_nonneg hβ0.le]
    have hi3 := hI3 (k - 1) le_rfl; rw [hkm] at hi3
    have hb_nn := bSeq_nonneg hβ0.le hβ1 hη_pos.le R.γ_flat_nonneg (k - 1)
    exact (mul_le_mul_of_nonneg_left (hi3.trans (mul_le_mul_of_nonneg_left hGk1 hb_nn))
      hβ0.le).trans_eq (by ring)
  have h2 : ‖(β * (1 - β) * ∑ r ∈ Finset.range k, β ^ r) • (G k - G (k - 1))‖ ≤
      β * (1 - β) * (∑ r ∈ Finset.range k, β ^ r) *
        qUnderSeq β η R.γ_flat (k - 1) * (1 + 2 * qUnderSeq β η R.γ_flat (k - 1)) * ‖G k‖ := by
    have hc_nn : 0 ≤ β * (1 - β) * ∑ r ∈ Finset.range k, β ^ r :=
      mul_nonneg (mul_nonneg hβ0.le (sub_pos.mpr hβ1).le)
        (Finset.sum_nonneg fun r _ ↦ pow_nonneg hβ0.le r)
    rw [norm_smul, Real.norm_of_nonneg hc_nn]
    exact (mul_le_mul_of_nonneg_left hdiff_G hc_nn).trans_eq (by ring)
  have h3 : ‖β • ((flatProj R.v_d (w (k - 1)) - flatProj R.v_d (w k)) (m k))‖ ≤
      R.κ * η * R.γ * β * (1 + (1 - β) * ∑ r ∈ Finset.range k, β ^ r +
        bSeq β η R.γ_flat (k - 1)) * (1 + 2 * qUnderSeq β η R.γ_flat (k - 1)) * ‖G k‖ := by
    rw [norm_smul, Real.norm_of_nonneg hβ0.le]
    have hmk_tot : ‖m k‖ ≤
        (1 + (1 - β) * ∑ r ∈ Finset.range k, β ^ r + bSeq β η R.γ_flat (k - 1)) *
          (1 + 2 * qUnderSeq β η R.γ_flat (k - 1)) * ‖G k‖ := by
      have htri := norm_le_flatProj_add_sharpProj R.v_d (w (k - 1)) (m k)
      linarith
    have hbd := hch_Pf.trans
      (mul_le_mul_of_nonneg_left hmk_tot (by positivity [R.γ_pos, R.κ_nonneg]))
    exact (mul_le_mul_of_nonneg_left hbd hβ0.le).trans_eq (by ring)
  rw [hdecomp]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add h1 h2) h3).trans_eq (by dsimp [qtildeB]; ring))

/-! ### 3. `lem: induction 2` and `lem: induction 3` -/

/-- Induction step 2 for flat-gradient persistence along `w_{k, τ}` (`lem: induction 2`,
`tex/appendix/momentum_lemmas.tex:2206-2279`). -/
theorem lem_induction_2 {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} (w₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβS : paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β)
    (hη1 : η ∈ intervalI1 β R.γ_max R.κ)
    (hη2 : η ∈ intervalI2 β R.γ_flat)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, gdmInterp R.L η β w₀ 0 k s ∈ R.U)
    (hgrad : ∀ j ≤ k, ‖gradient R.L (gdmW R.L η β w₀ 0 j)‖ ≤ R.g_max)
    (hgrad_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖gradient R.L (gdmInterp R.L η β w₀ 0 k s)‖ ≤ R.g_max)
    (hI2 : ∀ j < k,
      (1 - qUnderSeq β η R.γ_flat j) * ‖flatProj R.v_d (gdmW R.L η β w₀ 0 j)
          (gradient R.L (gdmW R.L η β w₀ 0 j))‖ ≤
        ‖flatProj R.v_d (gdmW R.L η β w₀ 0 (j + 1))
          (gradient R.L (gdmW R.L η β w₀ 0 (j + 1)))‖)
    (hI3 : ∀ j ≤ k,
      ‖((1 - β) * ∑ r ∈ Finset.range (j + 1), β ^ r) •
            flatProj R.v_d (gdmW R.L η β w₀ 0 j) (gradient R.L (gdmW R.L η β w₀ 0 j)) -
          flatProj R.v_d (gdmW R.L η β w₀ 0 j) (gdmM R.L η β w₀ 0 (j + 1))‖ ≤
        bSeq β η R.γ_flat j *
          ‖flatProj R.v_d (gdmW R.L η β w₀ 0 j) (gradient R.L (gdmW R.L η β w₀ 0 j))‖)
    (hI4 : ∀ n ≤ k,
      max ‖sharpProj R.v_d (gdmW R.L η β w₀ 0 n) (gradient R.L (gdmW R.L η β w₀ 0 n))‖
          ‖sharpProj R.v_d (gdmW R.L η β w₀ 0 n) (gdmM R.L η β w₀ 0 n)‖ ≤
        cEnd β R.κ *
          ‖flatProj R.v_d (gdmW R.L η β w₀ 0 n) (gradient R.L (gdmW R.L η β w₀ 0 n))‖)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    let w_k := gdmW R.L η β w₀ 0 k
    let w_τ := gdmInterp R.L η β w₀ 0 k τ
    let G_k := flatProj R.v_d w_k (gradient R.L w_k)
    let G_τ := flatProj R.v_d w_τ (gradient R.L w_τ)
    let prev := if k = 0 then 0 else ((1 - β) * ∑ r ∈ Finset.range k, β ^ r +
      bSeq β η R.γ_flat (k - 1)) * (1 + 2 * qUnderSeq β η R.γ_flat (k - 1))
    let qtildeUnder := η * R.γ_flat * ((1 - β) * ∑ r ∈ Finset.range (k + 1), β ^ r +
      bSeq β η R.γ_flat k) +
      2 * η * R.γ * R.κ * (1 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ) *
        ((1 - β) + β * prev)
    ‖G_τ - G_k‖ ≤ qtildeUnder * ‖G_k‖ ∧ (1 - qtildeUnder) * ‖G_k‖ ≤ ‖G_τ‖ := by
  intro w_k w_τ G_k G_τ prev qtildeUnder
  have hw_k : w_k ∈ R.U := by simpa [w_k] using hseg 0 ⟨le_rfl, zero_le_one⟩
  have hη_pos := (intervalI_eta_γmax_le R hw_k hβ1 hη1).1
  have hm_next : ‖gdmM R.L η β w₀ 0 (k + 1)‖ ≤ R.g_max :=
    lem_uniform_momentum_bound R hβ0.le hβ1 hgrad
  have hmvt := flatProj_grad_next_mvt_le R w₀ k hη_pos hseg hm_next hgrad_seg hτ
  dsimp only at hmvt
  have hfirst : ‖(τ * η) • flatProj R.v_d w_k (hessianOp R.L w_k
      (flatProj R.v_d w_k (gdmM R.L η β w₀ 0 (k + 1))))‖ ≤
      η * R.γ_flat * ((1 - β) * ∑ r ∈ Finset.range (k + 1), β ^ r +
        bSeq β η R.γ_flat k) * ‖G_k‖ := by
    have hPf_m : ‖flatProj R.v_d w_k (gdmM R.L η β w₀ 0 (k + 1))‖ ≤
        ((1 - β) * ∑ r ∈ Finset.range (k + 1), β ^ r + bSeq β η R.γ_flat k) * ‖G_k‖ := by
      have h1 := hI3 k le_rfl
      have h2 := norm_le_norm_sub_add (flatProj R.v_d w_k (gdmM R.L η β w₀ 0 (k + 1)))
        (((1 - β) * ∑ r ∈ Finset.range (k + 1), β ^ r) • G_k)
      rw [norm_sub_rev] at h2
      have h3 : ‖((1 - β) * ∑ r ∈ Finset.range (k + 1), β ^ r) • G_k‖ =
          ((1 - β) * ∑ r ∈ Finset.range (k + 1), β ^ r) * ‖G_k‖ := by
        rw [norm_smul, Real.norm_of_nonneg
          (mul_nonneg (sub_pos.mpr hβ1).le (Finset.sum_nonneg fun r _ ↦ pow_nonneg hβ0.le r))]
      linarith
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hτ.1 hη_pos.le)]
    have hτ_le : τ * η ≤ η := mul_le_of_le_one_left hη_pos.le hτ.2
    exact (mul_le_mul hτ_le ((norm_flatProj_hessianOp_flatProj_le R hw_k _).trans
      (mul_le_mul_of_nonneg_left hPf_m R.γ_flat_nonneg)) (norm_nonneg _) hη_pos.le).trans_eq
      (by ring)
  have hm_bd : ‖gdmM R.L η β w₀ 0 (k + 1)‖ ≤
      2 * ((1 - β) + β * prev) * ‖G_k‖ := by
    have hrec : gdmM R.L η β w₀ 0 (k + 1) =
        β • gdmM R.L η β w₀ 0 k + (1 - β) • gradient R.L w_k := gdmM_succ _ _ _ _ _ _
    have htri := hrec ▸ norm_add_le (β • gdmM R.L η β w₀ 0 k) ((1 - β) • gradient R.L w_k)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ0.le,
      Real.norm_of_nonneg (sub_pos.mpr hβ1).le] at htri
    have hcEnd := (prop_useful_properties_item6 R hw_k hβ0 hβ1 hβS).1
    have hstep := momentum_plus_grad_step_bound R w₀ k hβ0 hβ1 hη2 hcEnd hI2
      (fun j hj ↦ hI3 j hj.le) hI4
    exact htri.trans hstep
  have hrem_nn : 0 ≤ η * R.γ * R.κ * (1 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ) := by
    have := R.γ_pos; have := R.κ_nonneg; have := R.γ_max_nonneg; positivity
  have hdiff_le : ‖G_τ - G_k‖ ≤ qtildeUnder * ‖G_k‖ := by
    have htri := (norm_le_norm_sub_add (G_τ - G_k)
      (-((τ * η) • flatProj R.v_d w_k (hessianOp R.L w_k
        (flatProj R.v_d w_k (gdmM R.L η β w₀ 0 (k + 1))))))).trans le_rfl
    rw [sub_neg_eq_add, show G_τ - G_k + (τ * η) • flatProj R.v_d w_k (hessianOp R.L w_k
        (flatProj R.v_d w_k (gdmM R.L η β w₀ 0 (k + 1)))) =
        G_τ - (G_k - (τ * η) • flatProj R.v_d w_k (hessianOp R.L w_k
          (flatProj R.v_d w_k (gdmM R.L η β w₀ 0 (k + 1))))) by abel, norm_neg] at htri
    have h2 := hmvt.trans (mul_le_mul_of_nonneg_left hm_bd hrem_nn)
    dsimp only [qtildeUnder]
    linarith
  refine ⟨hdiff_le, ?_⟩
  have htri_rev := norm_le_norm_sub_add G_k G_τ
  rw [norm_sub_rev] at htri_rev
  linarith

/-- Induction step 3 closing the sharp-over-flat dominance invariant `(I4)` at step `k`
(`lem: induction 3`, `tex/appendix/momentum_lemmas.tex:2282-2558`). -/
theorem lem_induction_3 {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} (w₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hs4 : 4 * paramS β R.κ R.γ_flat R.γ_max ≤ 1 - β)
    (hη1 : η ∈ intervalI1 β R.γ_max R.κ)
    (hη2 : η ∈ intervalI2 β R.γ_flat) (hη3 : η ∈ intervalI3 β R.γ_flat)
    (hη4 : η ∈ intervalI4 β R.γ_max R.γ_flat R.κ)
    (hw_prev : gdmW R.L η β w₀ 0 (k - 1) ∈ R.U)
    (hw_k : gdmW R.L η β w₀ 0 k ∈ R.U)
    (hI1 :
      let w_k := gdmW R.L η β w₀ 0 k
      let w_next := gdmW R.L η β w₀ 0 (k + 1)
      let w_prev := gdmW R.L η β w₀ 0 (k - 1)
      let m_k := gdmM R.L η β w₀ 0 k
      let m_next := gdmM R.L η β w₀ 0 (k + 1)
      let lam : Fin (d - 1) → ℝ := fun i ↦
        hessianEigenvalue R.L R.L_contDiff_two w_k ⟨i.1, by have := R.hd; omega⟩
      let qbar : ℝ := qBar R.hd β η lam
      ‖sharpWeightedVec R β η w_k (sharpStateVec R w_next m_next)‖ ≤
        (1 - qbar / 2) * (1 + paramA β * R.κ ^ (3 / 16 : ℝ)) *
          ‖sharpWeightedVec R β η w_prev (sharpStateVec R w_k m_k)‖ +
        paramB β * R.κ ^ (15 / 16 : ℝ) * ‖stackVec (β • m_k) ((1 - β) • gradient R.L w_k)‖)
    (hI2_k : (1 - qUnderSeq β η R.γ_flat k) *
        ‖flatProj R.v_d (gdmW R.L η β w₀ 0 k) (gradient R.L (gdmW R.L η β w₀ 0 k))‖ ≤
      ‖flatProj R.v_d (gdmW R.L η β w₀ 0 (k + 1))
        (gradient R.L (gdmW R.L η β w₀ 0 (k + 1)))‖)
    (hI3_k : ‖((1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j) •
          flatProj R.v_d (gdmW R.L η β w₀ 0 k) (gradient R.L (gdmW R.L η β w₀ 0 k)) -
        flatProj R.v_d (gdmW R.L η β w₀ 0 k) (gdmM R.L η β w₀ 0 (k + 1))‖ ≤
      bSeq β η R.γ_flat k *
        ‖flatProj R.v_d (gdmW R.L η β w₀ 0 k) (gradient R.L (gdmW R.L η β w₀ 0 k))‖)
    (hI4_prev :
      ‖sharpWeightedVec R β η (gdmW R.L η β w₀ 0 (k - 1))
          (sharpStateVec R (gdmW R.L η β w₀ 0 k) (gdmM R.L η β w₀ 0 k))‖ ≤
        cEnd β R.κ *
          ‖flatProj R.v_d (gdmW R.L η β w₀ 0 k) (gradient R.L (gdmW R.L η β w₀ 0 k))‖) :
    let w_k := gdmW R.L η β w₀ 0 k
    let w_next := gdmW R.L η β w₀ 0 (k + 1)
    let m_next := gdmM R.L η β w₀ 0 (k + 1)
    ‖sharpWeightedVec R β η w_k (sharpStateVec R w_next m_next)‖ ≤
      cEnd β R.κ * ‖flatProj R.v_d w_next (gradient R.L w_next)‖ ∧
    max ‖sharpProj R.v_d w_next (gradient R.L w_next)‖ ‖sharpProj R.v_d w_next m_next‖ ≤
      cEnd β R.κ * ‖flatProj R.v_d w_next (gradient R.L w_next)‖ := by
  intro w_k w_next m_next
  let w_prev := gdmW R.L η β w₀ 0 (k - 1)
  let m_k := gdmM R.L η β w₀ 0 k
  let G_k := flatProj R.v_d w_k (gradient R.L w_k)
  let G_next := flatProj R.v_d w_next (gradient R.L w_next)
  let lam : Fin (d - 1) → ℝ := fun i ↦
    hessianEigenvalue R.L R.L_contDiff_two w_k ⟨i.1, by have := R.hd; omega⟩
  let qbar : ℝ := qBar R.hd β η lam
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have hκ0 := (R.pos_of_mem_U hw_k).2.2
  have hκ1 := R.κ_le_one hw_k
  have hη_gmax := (intervalI_eta_γmax_le R hw_k hβ1 hη1).2.1
  have hη_pos := (intervalI_eta_γmax_le R hw_k hβ1 hη1).1
  have hq_simp : 1 - 2 * η * R.γ_flat * (1 + 6 * paramC β) ≤ 1 - qUnderSeq β η R.γ_flat k := by
    have h7 := prop_useful_properties_item7 R hβ0 hβ1 ⟨⟨hη1, hη2⟩, hη3⟩ k
    have hpos : 0 ≤ η * R.γ_flat * (1 + 6 * paramC β) := by
      have := (paramC_pos hβ0 hβ1).le; positivity [R.γ_flat_nonneg]
    linarith
  have hG_step : (1 - 2 * η * R.γ_flat * (1 + 6 * paramC β)) * ‖G_k‖ ≤ ‖G_next‖ :=
    (mul_le_mul_of_nonneg_right hq_simp (norm_nonneg _)).trans hI2_k
  have hstack_split : ‖stackVec (β • m_k) ((1 - β) • gradient R.L w_k)‖ ≤
      ‖sharpWeightedVec R β η w_prev (sharpStateVec R w_k m_k)‖ + 3 * ‖G_k‖ := by
    have hsplit : stackVec (β • m_k) ((1 - β) • gradient R.L w_k) =
        stackVec (β • sharpProj R.v_d w_k m_k)
          (sharpProj R.v_d w_k ((1 - β) • gradient R.L w_k)) +
        stackVec (β • flatProj R.v_d w_k m_k) ((1 - β) • G_k) := by
      ext i; simp only [PiLp.add_apply, stackVec_apply]
      cases finTwoMulEquivSum d i with
      | inl r =>
        simp only [Sum.elim_inl, map_smul, PiLp.smul_apply, smul_eq_mul]
        have hsum := congrFun (congrArg WithLp.ofLp (flatProj_add_sharpProj R.v_d w_k m_k)) r
        simp only [PiLp.add_apply] at hsum
        nlinarith [hsum]
      | inr r =>
        simp only [Sum.elim_inr, map_smul, PiLp.smul_apply, smul_eq_mul]
        have hsum := congrFun (congrArg WithLp.ofLp
          (flatProj_add_sharpProj R.v_d w_k (gradient R.L w_k))) r
        simp only [PiLp.add_apply] at hsum; dsimp only [G_k]
        nlinarith [hsum]
    have hsharp_le :
        ‖stackVec (β • sharpProj R.v_d w_k m_k)
          (sharpProj R.v_d w_k ((1 - β) • gradient R.L w_k))‖ ≤
          ‖sharpWeightedVec R β η w_prev (sharpStateVec R w_k m_k)‖ := by
      have hnorm_le : ‖stackVec (β • sharpProj R.v_d w_k m_k)
            (sharpProj R.v_d w_k ((1 - β) • gradient R.L w_k))‖ ≤
          ‖sharpStateVec R w_k m_k‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [norm_stackVec_sq, norm_sharpStateVec_sq, map_smul, norm_smul, norm_smul,
          Real.norm_of_nonneg hβ0.le, Real.norm_of_nonneg h1mb.le, mul_pow, mul_pow]
        have hb1 : β ^ 2 ≤ 1 := pow_le_one₀ hβ0.le hβ1.le
        have h1mb1 : (1 - β) ^ 2 ≤ 1 := pow_le_one₀ h1mb.le (by linarith)
        nlinarith [sq_nonneg ‖sharpProj R.v_d w_k m_k‖,
          sq_nonneg ‖sharpProj R.v_d w_k (gradient R.L w_k)‖]
      exact hnorm_le.trans (norm_le_norm_sharpWeightedVec R hβ0 hβ1 hη1 hw_prev _)
    have hflat_le : ‖stackVec (β • flatProj R.v_d w_k m_k) ((1 - β) • G_k)‖ ≤ 3 * ‖G_k‖ := by
      have htri : ‖stackVec (β • flatProj R.v_d w_k m_k) ((1 - β) • G_k)‖ ≤
          ‖β • flatProj R.v_d w_k m_k‖ + ‖(1 - β) • G_k‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [norm_stackVec_sq]; nlinarith [norm_nonneg (β • flatProj R.v_d w_k m_k),
          norm_nonneg ((1 - β) • G_k)]
      have hm_eq :
          β • flatProj R.v_d w_k m_k - ((1 - β) * ∑ r ∈ Finset.range k, β ^ (r + 1)) • G_k =
          -(((1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j) • G_k -
            flatProj R.v_d w_k m_next) := by
        have h1 : flatProj R.v_d w_k m_next = β • flatProj R.v_d w_k m_k + (1 - β) • G_k := by
          change flatProj R.v_d w_k (gdmM R.L η β w₀ 0 (k + 1)) = _
          rw [gdmM_succ, map_add, map_smul, map_smul]
        have h2 : (1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j =
            (1 - β) + (1 - β) * ∑ r ∈ Finset.range k, β ^ (r + 1) := by
          rw [Finset.sum_range_succ']; simp only [pow_zero]; ring
        rw [h1, h2, add_smul]; abel
      have hterm1 : ‖β • flatProj R.v_d w_k m_k‖ ≤ (bSeq β η R.γ_flat k + 1) * ‖G_k‖ := by
        have htri1 := norm_le_norm_sub_add (β • flatProj R.v_d w_k m_k)
          (((1 - β) * ∑ r ∈ Finset.range k, β ^ (r + 1)) • G_k)
        have he1 : ‖β • flatProj R.v_d w_k m_k -
            ((1 - β) * ∑ r ∈ Finset.range k, β ^ (r + 1)) • G_k‖ ≤
            bSeq β η R.γ_flat k * ‖G_k‖ := by
          rw [hm_eq, norm_neg]; exact hI3_k
        have hsum_le : (1 - β) * ∑ r ∈ Finset.range k, β ^ (r + 1) ≤ 1 := by
          have h1 : ∑ r ∈ Finset.range k, β ^ (r + 1) = β * ∑ r ∈ Finset.range k, β ^ r := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
          rw [h1, show (1 - β) * (β * ∑ r ∈ Finset.range k, β ^ r) =
            β * ((1 - β) * ∑ r ∈ Finset.range k, β ^ r) by ring,
            mul_comm (1 - β), geom_sum_mul_neg]
          have := pow_nonneg hβ0.le k
          nlinarith
        have he2 : ‖((1 - β) * ∑ r ∈ Finset.range k, β ^ (r + 1)) • G_k‖ ≤ ‖G_k‖ := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg h1mb.le
            (Finset.sum_nonneg fun r _ ↦ pow_nonneg hβ0.le (r + 1)))]
          exact mul_le_of_le_one_left (norm_nonneg _) hsum_le
        linarith
      have hterm2 : ‖(1 - β) • G_k‖ ≤ ‖G_k‖ := by
        rw [norm_smul, Real.norm_of_nonneg h1mb.le]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      have hb_le := prop_useful_properties_item3 hβ0 hβ1 hη3 k
      linarith [mul_le_mul_of_nonneg_right hb_le (norm_nonneg G_k)]
    exact hsplit ▸ (norm_add_le _ _).trans (add_le_add hsharp_le hflat_le)
  have hlam : ∀ i : Fin (d - 1), R.γ ≤ lam i ∧ lam i ≤ R.γ_max := fun i ↦ by
    have heigs := R.item2_eigs w_k hw_k
    have h_le : (⟨i.1, by have := R.hd; omega⟩ : Fin d) ≤ ⟨d - 2, by have := R.hd; omega⟩ :=
      Fin.mk_le_mk.mpr (by omega)
    have h_ge : (⟨0, by have := R.hd; omega⟩ : Fin d) ≤ ⟨i.1, by have := R.hd; omega⟩ :=
      Fin.mk_le_mk.mpr (Nat.zero_le _)
    exact ⟨by linarith [hessianEigenvalue_antitone R.L R.L_contDiff_two w_k h_le, heigs.2.1,
        R.γ_flat_nonneg],
      (hessianEigenvalue_antitone R.L R.L_contDiff_two w_k h_ge).trans heigs.1⟩
  have hqbar_ge : paramS β R.κ R.γ_flat R.γ_max ≤ qbar :=
    paramS_le_qBar_of_mem_intervalI4 R hw_k hβ0 hβ1 hs4 hη4 hlam
  have hA_nn := (paramA_pos hβ0 hβ1).le
  have hB_nn := (paramB_pos hβ1).le
  have hmargin : (1 - qbar / 2) * (1 + paramA β * R.κ ^ (3 / 16 : ℝ)) +
      paramB β * R.κ ^ (15 / 16 : ℝ) ≤
      (1 - 2 * η * R.γ_flat * (1 + 6 * paramC β)) - R.κ ^ (3 / 16 : ℝ) := by
    have hA_mul : (qbar / 2) * (1 + paramA β * R.κ ^ (3 / 16 : ℝ)) ≥
        paramS β R.κ R.γ_flat R.γ_max / 2 := by
      have hqbar_nn : 0 ≤ qbar / 2 := by linarith [paramS_pos R hw_k hβ0 hβ1]
      have := mul_nonneg hA_nn (Real.rpow_nonneg R.κ_nonneg (3 / 16 : ℝ))
      nlinarith
    have hflat_bd : 2 * η * R.γ_flat * (1 + 6 * paramC β) ≤
        4 * (1 + 6 * paramC β) * (1 + β) / (1 - β) * (R.γ_flat / R.γ_max) := by
      have hC_nn := (paramC_pos hβ0 hβ1).le
      have hgmax := (R.pos_of_mem_U hw_k).2.1
      have h1 : η * R.γ_flat ≤ (2 * (1 + β) / (1 - β)) * (R.γ_flat / R.γ_max) := by
        have hm := mul_le_mul_of_nonneg_right hη_gmax.le R.γ_flat_nonneg
        rw [mul_right_comm η R.γ_max R.γ_flat, ← le_div_iff₀ hgmax] at hm
        simpa [mul_div_assoc] using hm
      calc 2 * η * R.γ_flat * (1 + 6 * paramC β)
          = 2 * (1 + 6 * paramC β) * (η * R.γ_flat) := by ring
        _ ≤ 2 * (1 + 6 * paramC β) * ((2 * (1 + β) / (1 - β)) * (R.γ_flat / R.γ_max)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 4 * (1 + 6 * paramC β) * (1 + β) / (1 - β) * (R.γ_flat / R.γ_max) := by ring
    have hκ_mono : R.κ ^ (15 / 16 : ℝ) ≤ R.κ ^ (3 / 16 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hκ0 hκ1 (by norm_num)
    have hS_eq : paramS β R.κ R.γ_flat R.γ_max / 2 =
        (1 + paramA β + paramB β) * R.κ ^ (3 / 16 : ℝ) +
          4 * (1 + 6 * paramC β) * (1 + β) / (1 - β) * (R.γ_flat / R.γ_max) := by
      rw [paramS_def, paramD1_def, paramD2_def]; ring
    linarith [mul_le_mul_of_nonneg_left hκ_mono hB_nn]
  have hc_mul : cEnd β R.κ * R.κ ^ (3 / 16 : ℝ) = 3 * paramB β * R.κ ^ (15 / 16 : ℝ) := by
    rw [cEnd_def, mul_assoc, ← Real.rpow_add hκ0]; norm_num
  have hc_nn : 0 ≤ cEnd β R.κ := by
    rw [cEnd_def]; exact mul_nonneg (mul_nonneg zero_le_three hB_nn) (Real.rpow_nonneg R.κ_nonneg _)
  have hfac_nn : 0 ≤ (1 - qbar / 2) * (1 + paramA β * R.κ ^ (3 / 16 : ℝ)) +
      paramB β * R.κ ^ (15 / 16 : ℝ) := by
    have hx0 : ∀ i, 0 < η * lam i := fun i ↦
      mul_pos hη_pos (R.γ_pos.trans_le (hlam i).1)
    have hx1 : ∀ i, η * lam i < 2 * (1 + β) / (1 - β) := fun i ↦
      (mul_le_mul_of_nonneg_left (hlam i).2 hη_pos.le).trans_lt hη_gmax
    have hq_half := qBar_le_half R.hd hβ0 hβ1 hx0 hx1
    have := mul_nonneg hA_nn (Real.rpow_nonneg R.κ_nonneg (3 / 16 : ℝ))
    have := mul_nonneg hB_nn (Real.rpow_nonneg R.κ_nonneg (15 / 16 : ℝ))
    nlinarith
  have hcomb :
      ‖sharpWeightedVec R β η w_k (sharpStateVec R w_next m_next)‖ - cEnd β R.κ * ‖G_next‖ ≤ 0 := by
    have h1 : ‖sharpWeightedVec R β η w_k (sharpStateVec R w_next m_next)‖ ≤
        ((1 - qbar / 2) * (1 + paramA β * R.κ ^ (3 / 16 : ℝ)) + paramB β * R.κ ^ (15 / 16 : ℝ)) *
          ‖sharpWeightedVec R β η w_prev (sharpStateVec R w_k m_k)‖ +
        3 * paramB β * R.κ ^ (15 / 16 : ℝ) * ‖G_k‖ := by
      have hmul := mul_le_mul_of_nonneg_left hstack_split
        (mul_nonneg hB_nn (Real.rpow_nonneg R.κ_nonneg (15 / 16 : ℝ)))
      linarith
    have h2 : ((1 - qbar / 2) * (1 + paramA β * R.κ ^ (3 / 16 : ℝ)) +
          paramB β * R.κ ^ (15 / 16 : ℝ)) *
          ‖sharpWeightedVec R β η w_prev (sharpStateVec R w_k m_k)‖ ≤
        (1 - 2 * η * R.γ_flat * (1 + 6 * paramC β) - R.κ ^ (3 / 16 : ℝ)) *
          (cEnd β R.κ * ‖G_k‖) :=
      mul_le_mul hmargin hI4_prev (norm_nonneg _) (hfac_nn.trans hmargin)
    have h2' : ((1 - qbar / 2) * (1 + paramA β * R.κ ^ (3 / 16 : ℝ)) +
          paramB β * R.κ ^ (15 / 16 : ℝ)) *
          ‖sharpWeightedVec R β η w_prev (sharpStateVec R w_k m_k)‖ ≤
        cEnd β R.κ * ((1 - 2 * η * R.γ_flat * (1 + 6 * paramC β)) * ‖G_k‖) -
          3 * paramB β * R.κ ^ (15 / 16 : ℝ) * ‖G_k‖ := by
      calc _ ≤ (1 - 2 * η * R.γ_flat * (1 + 6 * paramC β) - R.κ ^ (3 / 16 : ℝ)) *
            (cEnd β R.κ * ‖G_k‖) := h2
        _ = cEnd β R.κ * ((1 - 2 * η * R.γ_flat * (1 + 6 * paramC β)) * ‖G_k‖) -
            (cEnd β R.κ * R.κ ^ (3 / 16 : ℝ)) * ‖G_k‖ := by ring
        _ = _ := by rw [hc_mul]
    have h3 : cEnd β R.κ * ((1 - 2 * η * R.γ_flat * (1 + 6 * paramC β)) * ‖G_k‖) ≤
        cEnd β R.κ * ‖G_next‖ := mul_le_mul_of_nonneg_left hG_step hc_nn
    linarith [h1, h2', h3]
  have hmain : ‖sharpWeightedVec R β η w_k (sharpStateVec R w_next m_next)‖ ≤
      cEnd β R.κ * ‖G_next‖ := by linarith
  refine ⟨hmain, max_le ?_ ?_⟩
  · have hbot := (norm_unstack_le (sharpStateVec R w_next m_next)).2
    rw [unstackBot_sharpStateVec] at hbot
    exact hbot.trans ((norm_le_norm_sharpWeightedVec R hβ0 hβ1 hη1 hw_k _).trans hmain)
  · have htop := (norm_unstack_le (sharpStateVec R w_next m_next)).1
    rw [unstackTop_sharpStateVec] at htop
    exact htop.trans ((norm_le_norm_sharpWeightedVec R hβ0 hβ1 hη1 hw_k _).trans hmain)

end Papers.arxiv_2609_30957
