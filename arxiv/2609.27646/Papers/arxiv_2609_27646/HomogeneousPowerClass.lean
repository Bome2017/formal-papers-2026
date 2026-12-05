module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bang-Yen Chen, Sharief Deshmukh, Nasser Bin
   Turki, Alina-Daniela Vîlcu, Gabriel-Eduard Vîlcu, "A Rigidity Theorem for Flat Graph
   Hypersurfaces of Variable-Returns-to-Scale Cobb--Douglas Production Functions",
   arXiv:2609.27646, https://arxiv.org/abs/2609.27646. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27646.GraphFlatness
public import Papers.arxiv_2609_27646.VariableReturnsModel

import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2609_27646.HomogeneousEuler
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Degree-Zero Exclusion and Non-Degree-One Homogeneous Classification

Formalization of the degree-zero nonconstancy exclusion and the non-degree-one (`β ≠ 0, 1`)
power-of-linear-form classification from Section 6 (`\label{sec:classification}`, part (1) of
`\label{thm:corrected-homogeneous-classification}`) of Bang-Yen Chen, Sharief Deshmukh, Nasser Bin
Turki, Alina-Daniela Vîlcu, and Gabriel-Eduard Vîlcu, *A Rigidity Theorem for Flat Graph
Hypersurfaces of Variable-Returns-to-Scale Cobb--Douglas Production Functions* (`arXiv:2609.27646`).

## Main declarations

- `Papers.arxiv_2609_27646.const_of_isHomogeneousOn_zero_of_isFlatGraphOn`: every `C²`
  degree-zero homogeneous flat graph function on a connected open set is constant.
- `Papers.arxiv_2609_27646.isFlatGraphOn_power_linear`: every power of a positive linear
  functional `C * ⟪c, x⟫_ℝ ^ β` has a flat graph hypersurface.
- `Papers.arxiv_2609_27646.homogeneous_flat_non_degOne_iff`: classification of flat `C²`
  positive homogeneous functions of degree `β ≠ 0, 1` as `C * ⟪c, x⟫_ℝ ^ β`.

## Source correspondence

From `A_Rigidity_Theorem_for_Flat_Graph_Hypersurfaces.tex`
(Section 6, lines 1438–1523):
- Degree-zero nonexistence (lines 1438–1446):
  `Papers.arxiv_2609_27646.const_of_isHomogeneousOn_zero_of_isFlatGraphOn`.
- Non-degree-one branch of `\label{thm:corrected-homogeneous-classification}`:
  `Papers.arxiv_2609_27646.isFlatGraphOn_power_linear`,
  `Papers.arxiv_2609_27646.homogeneous_flat_non_degOne_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_27646

noncomputable section

open Filter Matrix Module Set Topology
open TauCeti.PDE (hessianMatrix hessianMatrix_apply)
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace

private lemma contDiffOn_normalized_gradient {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hGradNe : ∀ x ∈ U, ∇ F x ≠ 0) :
    ContDiffOn ℝ 1 (fun x ↦ (‖∇ F x‖)⁻¹ • ∇ F x) U := by
  have hGrad : ContDiffOn ℝ 1 (∇ F) U := by
    intro x hx
    exact (hF.contDiffAt (hU.mem_nhds hx)).gradient_right (m := 1) (by norm_num)
      |>.contDiffWithinAt
  have hNorm : ContDiffOn ℝ 1 (fun x ↦ ‖∇ F x‖) U := hGrad.norm ℝ hGradNe
  have hInv : ContDiffOn ℝ 1 (fun x ↦ (‖∇ F x‖)⁻¹) U :=
    hNorm.inv fun x hx ↦ (norm_pos_iff.mpr (hGradNe x hx)).ne'
  exact hInv.smul hGrad

private lemma normalized_gradient_eq_const_of_range_subset_span {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hV_conn : IsPreconnected V)
    (hV_ne : V.Nonempty)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiffOn ℝ 2 F V)
    (hGradNe : ∀ x ∈ V, ∇ F x ≠ 0)
    (hPar : ∀ x ∈ V, ∀ v : EuclideanSpace ℝ (Fin n), ∃ c : ℝ, fderiv ℝ (∇ F) x v = c • ∇ F x) :
    ∃ u : EuclideanSpace ℝ (Fin n), u ≠ 0 ∧
      ∀ x ∈ V, ∃ q : ℝ, q ≠ 0 ∧ ∇ F x = q • u := by
  obtain ⟨x₀, hx₀⟩ := hV_ne
  have hNormCD : ContDiffOn ℝ 1 (fun x ↦ (‖∇ F x‖)⁻¹ • ∇ F x) V :=
    contDiffOn_normalized_gradient hV hF hGradNe
  have hFderivZero : V.EqOn (fderiv ℝ (fun x ↦ (‖∇ F x‖)⁻¹ • ∇ F x)) 0 := by
    intro x hx
    have hGradAt : ContDiffAt ℝ 1 (∇ F) x :=
      (hF.contDiffAt (hV.mem_nhds hx)).gradient_right (m := 1) (by norm_num)
    have hGradDiff : DifferentiableAt ℝ (∇ F) x := hGradAt.differentiableAt one_ne_zero
    have hNormPos : 0 < ‖∇ F x‖ := norm_pos_iff.mpr (hGradNe x hx)
    have hNormSq : HasFDerivAt (fun y ↦ ‖∇ F y‖ ^ 2)
        (2 • (innerSL ℝ (∇ F x)).comp (fderiv ℝ (∇ F) x)) x :=
      hGradDiff.hasFDerivAt.norm_sq
    have hNormAt : HasFDerivAt (fun y ↦ ‖∇ F y‖)
        ((2 * ‖∇ F x‖)⁻¹ • (2 • (innerSL ℝ (∇ F x)).comp (fderiv ℝ (∇ F) x))) x := by
      have hSqrt : HasFDerivAt (fun y ↦ √(‖∇ F y‖ ^ 2))
          ((1 / (2 * √(‖∇ F x‖ ^ 2))) • (2 • (innerSL ℝ (∇ F x)).comp (fderiv ℝ (∇ F) x))) x :=
        hNormSq.sqrt (pow_ne_zero 2 hNormPos.ne')
      rw [Real.sqrt_sq hNormPos.le, one_div] at hSqrt
      exact hSqrt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg _)).symm)
    have hInvAt : HasFDerivAt (fun y ↦ (‖∇ F y‖)⁻¹)
        (-(‖∇ F x‖ ^ 2)⁻¹ •
          ((2 * ‖∇ F x‖)⁻¹ • (2 • (innerSL ℝ (∇ F x)).comp (fderiv ℝ (∇ F) x)))) x :=
      (hasDerivAt_inv hNormPos.ne').comp_hasFDerivAt x hNormAt
    have hProdAt := hInvAt.fun_smul hGradDiff.hasFDerivAt
    change fderiv ℝ (fun x ↦ ‖∇ F x‖⁻¹ • ∇ F x) x = 0
    rw [hProdAt.fderiv]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    obtain ⟨c, hc⟩ := hPar x hx v
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply]
    rw [hc, real_inner_smul_right, real_inner_self_eq_norm_sq, smul_smul]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    have hScal : ‖∇ F x‖⁻¹ * c +
        -(‖∇ F x‖ ^ 2)⁻¹ * ((2 * ‖∇ F x‖)⁻¹ * (2 * (c * ‖∇ F x‖ ^ 2))) = 0 := by
      field_simp [hNormPos.ne']
      ring
    rw [← add_smul, hScal, zero_smul]
  obtain ⟨u, hu⟩ := hV.exists_is_const_of_fderiv_eq_zero hV_conn
    (hNormCD.differentiableOn one_ne_zero) hFderivZero
  have huEq : (‖∇ F x₀‖)⁻¹ • ∇ F x₀ = u := hu x₀ hx₀
  have huNe : u ≠ 0 := by
    rw [← huEq]
    exact smul_ne_zero (inv_ne_zero (norm_pos_iff.mpr (hGradNe x₀ hx₀)).ne') (hGradNe x₀ hx₀)
  refine ⟨u, huNe, fun x hx ↦ ⟨‖∇ F x‖, (norm_pos_iff.mpr (hGradNe x hx)).ne', ?_⟩⟩
  have hux : (‖∇ F x‖)⁻¹ • ∇ F x = u := hu x hx
  rw [← hux, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr (hGradNe x hx)).ne', one_smul]

/-- **Degree-zero nonconstancy exclusion**: if `U ⊆ ℝⁿ` is open and connected and `F ∈ C²(U)` is
relatively homogeneous of degree `0` with a flat graph hypersurface on `U`, then `F` is constant
on `U`. -/
theorem const_of_isHomogeneousOn_zero_of_isFlatGraphOn {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hU_conn : IsPreconnected U)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hHom : IsHomogeneousOn U 0 F) (hFlat : IsFlatGraphOn U F) :
    ∃ C : ℝ, ∀ x ∈ U, F x = C := by
  have hGradZero : ∀ x ∈ U, ∇ F x = 0 := by
    intro x hx
    by_contra hne
    have hDiffOn : DifferentiableOn ℝ F U := hF.differentiableOn (by decide)
    have hGradCont : ContinuousOn (∇ F) U := by
      intro y hy
      exact ((hF.contDiffAt (hU.mem_nhds hy)).gradient_right (m := 0) (by norm_num)).continuousAt
        |>.continuousWithinAt
    have hOpenNe : IsOpen (U ∩ {y | ∇ F y ≠ 0}) :=
      hGradCont.isOpen_inter_preimage hU isOpen_ne
    obtain ⟨r, hr, hBallSub⟩ := Metric.isOpen_iff.mp hOpenNe x ⟨hx, hne⟩
    let V : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball x r
    have hV_open : IsOpen V := Metric.isOpen_ball
    have hV_conn : IsPreconnected V := (convex_ball x r).isPreconnected
    have hV_ne : V.Nonempty := ⟨x, Metric.mem_ball_self hr⟩
    have hV_sub : V ⊆ U := hBallSub.trans Set.inter_subset_left
    have hV_grad : ∀ y ∈ V, ∇ F y ≠ 0 := fun y hy ↦ (hBallSub hy).2
    have hV_F : ContDiffOn ℝ 2 F V := hF.mono hV_sub
    have hV_flat : IsFlatGraphOn V F := hFlat.mono_set hV_sub
    have hV_rank : ∀ y ∈ V, (hessianMatrix F y).rank ≤ 1 :=
      (isFlatGraphOn_iff_rank_hessianMatrix_le_one hV_open hV_F).mp hV_flat
    have hPar : ∀ y ∈ V, ∀ v : EuclideanSpace ℝ (Fin n),
        ∃ c : ℝ, fderiv ℝ (∇ F) y v = c • ∇ F y := by
      intro y hy v
      have hyU : y ∈ U := hV_sub hy
      have hRad := hHom.fderiv_gradient_apply_self_eq hU hF hyU
      have hRange : -∇ F y ∈ LinearMap.range (fderiv ℝ (∇ F) y).toLinearMap := by
        refine ⟨y, ?_⟩
        change fderiv ℝ (∇ F) y y = -∇ F y
        simpa [zero_sub] using hRad
      have hNegNe : -∇ F y ≠ 0 := neg_ne_zero.mpr (hV_grad y hy)
      obtain ⟨c, hc⟩ := exists_smul_of_rank_le_one (hV_rank y hy) hRange hNegNe v
      exact ⟨-c, by rw [hc, smul_neg, neg_smul]⟩
    obtain ⟨u, huNe, huProp⟩ :=
      normalized_gradient_eq_const_of_range_subset_span hV_open hV_conn hV_ne hV_F hV_grad hPar
    have hDotZero : ∀ y ∈ V, ⟪y, u⟫_ℝ = 0 := by
      intro y hy
      obtain ⟨q, hqNe, hqy⟩ := huProp y hy
      have hyU : y ∈ U := hV_sub hy
      have hEul := hHom.inner_gradient_eq hU hyU (hDiffOn.differentiableAt (hU.mem_nhds hyU))
      rw [zero_mul, hqy, real_inner_smul_right] at hEul
      exact (mul_eq_zero.mp hEul).resolve_left hqNe
    have hStep : x + (r / 2) • ((‖u‖)⁻¹ • u) ∈ V := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
        Real.norm_of_nonneg (half_pos hr).le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr huNe),
        mul_one]
      exact half_lt_self hr
    have h1 := hDotZero x (Metric.mem_ball_self hr)
    have h2 := hDotZero _ hStep
    rw [inner_add_left, h1, zero_add, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at h2
    have hPos : (r / 2) * ((‖u‖)⁻¹ * ‖u‖ ^ 2) > 0 := by
      have huNorm : 0 < ‖u‖ := norm_pos_iff.mpr huNe
      positivity
    linarith
  have hFdZero : U.EqOn (fderiv ℝ F) 0 := by
    intro x hx
    change fderiv ℝ F x = 0
    rw [← TauCeti.gradient_eq_zero_iff]
    exact hGradZero x hx
  exact hU.exists_is_const_of_fderiv_eq_zero hU_conn (hF.differentiableOn (by decide)) hFdZero

private lemma homogeneous_flat_non_degOne_mp {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hU_conn : IsPreconnected U)
    (hU_ne : U.Nonempty) {β : ℝ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hF_pos : ∀ x ∈ U, 0 < F x) (hHom : IsHomogeneousOn U β F)
    (hFlat : IsFlatGraphOn U F) :
    ∃ (c : EuclideanSpace ℝ (Fin n)) (C : ℝ),
      c ≠ 0 ∧ 0 < C ∧ (∀ x ∈ U, 0 < ⟪c, x⟫_ℝ) ∧
        ∀ x ∈ U, F x = C * ⟪c, x⟫_ℝ ^ β := by
  have hDiffOn : DifferentiableOn ℝ F U := hF.differentiableOn (by decide)
  have hGradNe : ∀ x ∈ U, ∇ F x ≠ 0 := by
    intro x hx hGrad
    have hEul := hHom.inner_gradient_eq hU hx (hDiffOn.differentiableAt (hU.mem_nhds hx))
    rw [hGrad, inner_zero_right] at hEul
    have hPos := mul_ne_zero hβ0 (hF_pos x hx).ne'
    exact hPos hEul.symm
  have hRank : ∀ x ∈ U, (hessianMatrix F x).rank ≤ 1 :=
    (isFlatGraphOn_iff_rank_hessianMatrix_le_one hU hF).mp hFlat
  have hPar : ∀ x ∈ U, ∀ v : EuclideanSpace ℝ (Fin n),
      ∃ s : ℝ, fderiv ℝ (∇ F) x v = s • ∇ F x := by
    intro x hx v
    have hRad := hHom.fderiv_gradient_apply_self_eq hU hF hx
    have hRange : (β - 1) • ∇ F x ∈ LinearMap.range (fderiv ℝ (∇ F) x).toLinearMap :=
      ⟨x, hRad⟩
    have hNe : (β - 1) • ∇ F x ≠ 0 :=
      smul_ne_zero (sub_ne_zero.mpr hβ1) (hGradNe x hx)
    obtain ⟨s, hs⟩ := exists_smul_of_rank_le_one (hRank x hx) hRange hNe v
    exact ⟨s * (β - 1), by rw [hs, smul_smul]⟩
  obtain ⟨u, huNe, huProp⟩ :=
    normalized_gradient_eq_const_of_range_subset_span hU hU_conn hU_ne hF hGradNe hPar
  obtain ⟨x₀, hx₀⟩ := hU_ne
  have hDotNe : ∀ x ∈ U, ⟪u, x⟫_ℝ ≠ 0 := by
    intro x hx hDot
    obtain ⟨q, hqNe, hqy⟩ := huProp x hx
    have hEul := hHom.inner_gradient_eq hU hx (hDiffOn.differentiableAt (hU.mem_nhds hx))
    rw [hqy, real_inner_smul_right, real_inner_comm, hDot, mul_zero] at hEul
    exact (mul_ne_zero hβ0 (hF_pos x hx).ne') hEul.symm
  let c : EuclideanSpace ℝ (Fin n) := if 0 < ⟪u, x₀⟫_ℝ then u else -u
  have hcNe : c ≠ 0 := by
    dsimp [c]
    split_ifs <;> simp [huNe]
  have hcPos0 : 0 < ⟪c, x₀⟫_ℝ := by
    dsimp [c]
    split_ifs with h
    · exact h
    · rw [inner_neg_left]
      have hne := hDotNe x₀ hx₀
      have hle : ⟪u, x₀⟫_ℝ ≤ 0 := not_lt.mp h
      linarith [lt_of_le_of_ne hle hne]
  have hcProp : ∀ x ∈ U, ∃ q : ℝ, q ≠ 0 ∧ ∇ F x = q • c := by
    intro x hx
    obtain ⟨q, hqNe, hqy⟩ := huProp x hx
    dsimp [c]
    split_ifs
    · exact ⟨q, hqNe, hqy⟩
    · exact ⟨-q, neg_ne_zero.mpr hqNe, by rw [neg_smul, smul_neg, neg_neg, hqy]⟩
  have hDotPos : ∀ x ∈ U, 0 < ⟪c, x⟫_ℝ := by
    have hcCont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪c, x⟫_ℝ) U :=
      (innerSL ℝ c).continuous.continuousOn
    have hOpenPos : IsOpen (U ∩ (fun x ↦ ⟪c, x⟫_ℝ) ⁻¹' Ioi 0) :=
      hcCont.isOpen_inter_preimage hU isOpen_Ioi
    have hOpenNeg : IsOpen (U ∩ (fun x ↦ ⟪c, x⟫_ℝ) ⁻¹' Iio 0) :=
      hcCont.isOpen_inter_preimage hU isOpen_Iio
    have hcNeOn : ∀ x ∈ U, ⟪c, x⟫_ℝ ≠ 0 := by
      intro x hx
      dsimp [c]
      split_ifs
      · exact hDotNe x hx
      · rw [inner_neg_left]
        exact neg_ne_zero.mpr (hDotNe x hx)
    have hCover : U ⊆ (U ∩ (fun x ↦ ⟪c, x⟫_ℝ) ⁻¹' Ioi 0) ∪
        (U ∩ (fun x ↦ ⟪c, x⟫_ℝ) ⁻¹' Iio 0) := by
      intro x hx
      rcases lt_or_gt_of_ne (hcNeOn x hx) with hlt | hgt
      · right; exact ⟨hx, hlt⟩
      · left; exact ⟨hx, hgt⟩
    intro x hx
    by_contra hnot
    have hlt : ⟪c, x⟫_ℝ < 0 := lt_of_le_of_ne (not_lt.mp hnot) (hcNeOn x hx)
    have hmem0 : (U ∩ (U ∩ (fun x ↦ ⟪c, x⟫_ℝ) ⁻¹' Ioi 0)).Nonempty :=
      ⟨x₀, hx₀, hx₀, hcPos0⟩
    have hmemx : (U ∩ (U ∩ (fun x ↦ ⟪c, x⟫_ℝ) ⁻¹' Iio 0)).Nonempty :=
      ⟨x, hx, hx, hlt⟩
    obtain ⟨y, _, hyPos, hyNeg⟩ := hU_conn _ _ hOpenPos hOpenNeg hCover hmem0 hmemx
    linarith [show 0 < ⟪c, y⟫_ℝ from hyPos.2, show ⟪c, y⟫_ℝ < 0 from hyNeg.2]
  let g₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.log (F x)
  let g₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ β * Real.log ⟪c, x⟫_ℝ
  have hg₁_diff : DifferentiableOn ℝ g₁ U := fun x hx ↦
    ((hDiffOn.differentiableAt (hU.mem_nhds hx)).log (hF_pos x hx).ne').differentiableWithinAt
  have hg₂_diff : DifferentiableOn ℝ g₂ U := fun x hx ↦
    (((innerSL ℝ c).differentiableAt.log (hDotPos x hx).ne').const_mul β)
      |>.differentiableWithinAt
  have hg_fderiv : U.EqOn (fderiv ℝ g₁) (fderiv ℝ g₂) := by
    intro x hx
    obtain ⟨q, _, hqy⟩ := hcProp x hx
    have hEul := hHom.inner_gradient_eq hU hx (hDiffOn.differentiableAt (hU.mem_nhds hx))
    rw [hqy, real_inner_smul_right, real_inner_comm] at hEul
    have hFd1 : fderiv ℝ g₁ x = (F x)⁻¹ • fderiv ℝ F x :=
      ((hDiffOn.differentiableAt (hU.mem_nhds hx)).hasFDerivAt.log (hF_pos x hx).ne').fderiv
    have hFd2 : fderiv ℝ g₂ x = (β * (⟪c, x⟫_ℝ)⁻¹) • innerSL ℝ c := by
      have hLog : HasFDerivAt (fun y ↦ Real.log ⟪c, y⟫_ℝ)
          ((⟪c, x⟫_ℝ)⁻¹ • innerSL ℝ c) x := by
        simpa using ((innerSL ℝ c).hasFDerivAt.log (hDotPos x hx).ne')
      simpa [smul_smul] using (hLog.const_mul β).fderiv
    rw [hFd1, hFd2]
    ext v
    have hv : fderiv ℝ F x v = q * ⟪c, v⟫_ℝ := by
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))]
      change ⟪∇ F x, v⟫_ℝ = q * ⟪c, v⟫_ℝ
      rw [hqy, real_inner_smul_left]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [hv]
    have hFne : F x ≠ 0 := (hF_pos x hx).ne'
    have hCne : ⟪c, x⟫_ℝ ≠ 0 := (hDotPos x hx).ne'
    field_simp [hFne, hCne]
    linear_combination ⟪c, v⟫_ℝ * hEul
  obtain ⟨k, hk⟩ := hU.exists_eq_add_of_fderiv_eq hU_conn hg₁_diff hg₂_diff hg_fderiv
  refine ⟨c, Real.exp k, hcNe, Real.exp_pos k, hDotPos, fun x hx ↦ ?_⟩
  have hlog := hk hx
  change Real.log (F x) = β * Real.log ⟪c, x⟫_ℝ + k at hlog
  have hExp := congrArg Real.exp hlog
  rw [Real.exp_log (hF_pos x hx), Real.exp_add, mul_comm β (Real.log ⟪c, x⟫_ℝ),
    ← Real.rpow_def_of_pos (hDotPos x hx), mul_comm] at hExp
  exact hExp

/-- **Power-of-linear-form graph flatness converse**: on an open set `U ⊆ ℝⁿ` where `0 < ⟪c, x⟫_ℝ`,
the graph of `x ↦ C * ⟪c, x⟫_ℝ ^ β` is flat on `U`. -/
theorem isFlatGraphOn_power_linear {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {c : EuclideanSpace ℝ (Fin n)} {C β : ℝ} (hDot : ∀ x ∈ U, 0 < ⟪c, x⟫_ℝ) :
    IsFlatGraphOn U (fun x ↦ C * ⟪c, x⟫_ℝ ^ β) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ c
  have hDot_ne : ∀ x ∈ U, L x ≠ 0 := fun x hx ↦ (hDot x hx).ne'
  have hCD : ContDiffOn ℝ 2 (fun x ↦ C * (L x) ^ β) U := by
    refine contDiffOn_const.mul fun x hx ↦ ?_
    exact ((Real.contDiffAt_rpow_const_of_ne (hDot_ne x hx)).comp x L.contDiff.contDiffAt)
      |>.contDiffWithinAt
  change IsFlatGraphOn U (fun x ↦ C * (L x) ^ β)
  rw [isFlatGraphOn_iff_rank_hessianMatrix_le_one hU hCD]
  intro x hx
  have hEv : fderiv ℝ (fun y ↦ C * (L y) ^ β) =ᶠ[𝓝 x]
      fun y ↦ (C * β * (L y) ^ (β - 1)) • L := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hPow : HasFDerivAt (fun z ↦ C * (L z) ^ β) ((C * β * (L y) ^ (β - 1)) • L) y := by
      have h1 := (Real.hasDerivAt_rpow_const (Or.inl (hDot_ne y hy)) (p := β)).comp_hasFDerivAt
        y L.hasFDerivAt
      simpa [smul_smul, mul_assoc] using h1.const_mul C
    exact hPow.fderiv
  have hSnd : fderiv ℝ (fderiv ℝ (fun y ↦ C * (L y) ^ β)) x =
      ((C * β * (β - 1) * (L x) ^ (β - 1 - 1)) • L).smulRight L := by
    have h1 := (Real.hasDerivAt_rpow_const (Or.inl (hDot_ne x hx)) (p := β - 1)).comp_hasFDerivAt
      x L.hasFDerivAt
    have hScal : HasFDerivAt (fun y ↦ C * β * (L y) ^ (β - 1))
        ((C * β * ((β - 1) * (L x) ^ (β - 1 - 1))) • L) x := by
      simpa [smul_smul, mul_assoc] using h1.const_mul (C * β)
    have hDer := (hScal.smul_const L).congr_of_eventuallyEq hEv
    simpa [mul_assoc] using hDer.fderiv
  rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
  intro r cidx
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, hessianMatrix_apply, hSnd,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  ring

/-- **Higher-dimensional homogeneous classification (non-degree-one branch)**: for `0 < n`, if
`U ⊆ ℝⁿ` is open and preconnected, and `F ∈ C²(U)` is strictly positive and relatively homogeneous
of degree `β ≠ 0, 1`, then the graph hypersurface of `F` is flat on `U` if and only if there exist
`c ≠ 0` and `C > 0` with `0 < ⟪c, x⟫_ℝ` and `F x = C * ⟪c, x⟫_ℝ ^ β` on `U` (when `U = ∅`, any
nonzero vector `c` in positive dimension `0 < n` and `C = 1` witness the formula vacuously). -/
theorem homogeneous_flat_non_degOne_iff {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hU_conn : IsPreconnected U)
    {β : ℝ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hF_pos : ∀ x ∈ U, 0 < F x) (hHom : IsHomogeneousOn U β F) :
    IsFlatGraphOn U F ↔
      ∃ (c : EuclideanSpace ℝ (Fin n)) (C : ℝ),
        c ≠ 0 ∧ 0 < C ∧ (∀ x ∈ U, 0 < ⟪c, x⟫_ℝ) ∧
          ∀ x ∈ U, F x = C * ⟪c, x⟫_ℝ ^ β := by
  constructor
  · intro hFlat
    obtain rfl | hUne := U.eq_empty_or_nonempty
    · refine ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), 1, ?_, zero_lt_one, ?_, ?_⟩
      · simp
      · intro _ hx
        exact False.elim hx
      · intro _ hx
        exact False.elim hx
    · exact homogeneous_flat_non_degOne_mp hU hU_conn hUne hβ0 hβ1 hF hF_pos hHom hFlat
  · rintro ⟨c, C, _, _, hDot, hEq⟩
    have hFl := isFlatGraphOn_iff.mp
      (isFlatGraphOn_power_linear (n := n) (C := C) (β := β) hU hDot)
    rw [isFlatGraphOn_iff]
    intro x hx u v w z
    have hEv : F =ᶠ[𝓝 x] fun y ↦ C * ⟪c, y⟫_ℝ ^ β :=
      Filter.eventually_of_mem (hU.mem_nhds hx) hEq
    have hSndEq : fderiv ℝ (fderiv ℝ F) x = fderiv ℝ (fderiv ℝ (fun y ↦ C * ⟪c, y⟫_ℝ ^ β)) x := by
      have h1 : fderiv ℝ F =ᶠ[𝓝 x] fderiv ℝ (fun y ↦ C * ⟪c, y⟫_ℝ ^ β) := by
        filter_upwards [eventually_eventuallyEq_nhds.mpr hEv] with y hy
        exact hy.fderiv_eq
      exact h1.fderiv_eq
    have hFAt : ContDiffAt ℝ 2 F x := hF.contDiffAt (hU.mem_nhds hx)
    have hPAt : ContDiffAt ℝ 2 (fun y ↦ C * ⟪c, y⟫_ℝ ^ β) x := by
      let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ c
      have hP : ContDiffOn ℝ 2 (fun y ↦ C * (L y) ^ β) U :=
        contDiffOn_const.mul fun y hy ↦
          ((Real.contDiffAt_rpow_const_of_ne (hDot y hy).ne').comp y
            L.contDiff.contDiffAt).contDiffWithinAt
      exact hP.contDiffAt (hU.mem_nhds hx)
    have hCurv := hFl x hx u v w z
    rw [graphRiemannCurvature_eq_hessian hPAt] at hCurv
    rw [graphRiemannCurvature_eq_hessian hFAt]
    have hGradEq : ∇ F x = ∇ (fun y ↦ C * ⟪c, y⟫_ℝ ^ β) x := by
      rw [gradient, gradient, hEv.fderiv_eq]
    rw [hSndEq, hGradEq]
    exact hCurv

end

end Papers.arxiv_2609_27646
