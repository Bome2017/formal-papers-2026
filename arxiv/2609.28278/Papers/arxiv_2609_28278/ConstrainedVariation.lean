module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, "The Naito--Okuda--Ouyang Biconcave
   Red Blood Cell Profile as a Finite-Energy Unbranched Weak Immersion with Point-Force
   Residues", arXiv:2609.28278, https://arxiv.org/abs/2609.28278. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28278.ConstraintMap

import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Exact Area/Volume-Constrained Residue Detection (Lemma 2.2)

Formalization of Lemma 2.2 (`\label{lem:constraintbump}`, `\eqref{eq:constraintmatrix}`,
lines 318–355) and its unconditional rank-two instantiation on the NOO graph immersion for
Hao Wu, *The Naito--Okuda--Ouyang Biconcave Red Blood Cell Profile as a Finite-Energy Unbranched
Weak Immersion with Point-Force Residues* (`JCP_rev10b-3-2-2.tex`,
`arXiv:2609.28278`).

## Main declarations

- **Lemma 2.2 (`\label{lem:constraintbump}`)**: `constrained_variation_residue_detection`.
- **Unconditional NOO rank-two instantiation**:
  `exists_invertible_constraintMatrix_nooGraphImmersion`,
  `exists_constrained_rank_two_nooGraphImmersion`.

## Source correspondence

- Section 2.5.3 (`\label{lem:constraintbump}`, `\eqref{eq:constraintmatrix}`, lines 318–355):
  `constrained_variation_residue_detection`,
  `exists_invertible_constraintMatrix_nooGraphImmersion`, and
  `exists_constrained_rank_two_nooGraphImmersion`.
-/

public section

namespace Papers.arxiv_2609_28278

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

/-! ### Private locality, Jacobian column, and integrability helpers -/

private lemma exists_radius_disjoint_union {R : ℝ} (hR : 0 < R) {K : Set Plane2}
    (hK : IsClosed K) (h0 : (0 : Plane2) ∉ K) :
    ∃ r₁ ∈ Ioo 0 R, Disjoint (Metric.ball (0 : Plane2) r₁) K := by
  have hopen : IsOpen Kᶜ := hK.isOpen_compl
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0
  refine ⟨min (r / 2) (R / 2), ⟨lt_min (half_pos hr_pos) (half_pos hR),
    (min_le_right _ _).trans_lt (half_lt_self hR)⟩, ?_⟩
  rw [Set.disjoint_left]
  intro x hxB hxK
  have hxr : x ∈ Metric.ball (0 : Plane2) r :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (half_lt_self hr_pos).le) hxB
  exact hr_sub hxr hxK

private lemma helfrichIntegrand_congr_eventuallyEq {c₀ : ℝ} {Y Z : Plane2 → Space3} {x : Plane2}
    (h : Y =ᶠ[𝓝 x] Z) :
    (twoMeanCurvature Y x - c₀) ^ 2 * areaDensity Y x =
      (twoMeanCurvature Z x - c₀) ^ 2 * areaDensity Z x := by
  have hρ : areaDensity Y x = areaDensity Z x := by
    simp only [areaDensity_def, h.fderiv_eq]
  have hg : immersionMetric Y x = immersionMetric Z x := by
    ext i j
    simp only [immersionMetric_apply, h.fderiv_eq]
  have hn : unitNormal Y x = unitNormal Z x := by
    simp only [unitNormal_def, areaDensity_def, h.fderiv_eq]
  have hh : secondFundMatrix Y x = secondFundMatrix Z x := by
    ext i j
    have h2 : (fun y ↦ fderiv ℝ Y y (planeBasisVec j)) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ Z y (planeBasisVec j) :=
      h.eventuallyEq_nhds.mono fun y hy ↦ by simp [hy.fderiv_eq]
    simp only [secondFundMatrix_apply, hn, h2.fderiv_eq]
  have h2H : twoMeanCurvature Y x = twoMeanCurvature Z x := by
    simp only [twoMeanCurvature_def, shapeMatrix_def, hg, hh]
  rw [h2H, hρ]

private lemma helfrichIntegrand_congr_add_const {c₀ : ℝ} {X Y : Plane2 → Space3} (v : Space3)
    {x : Plane2} (hY : Y =ᶠ[𝓝 x] fun y ↦ X y + v) :
    (twoMeanCurvature Y x - c₀) ^ 2 * areaDensity Y x =
      (twoMeanCurvature X x - c₀) ^ 2 * areaDensity X x := by
  have hfd_eq : ∀ᶠ y in 𝓝 x, fderiv ℝ Y y = fderiv ℝ X y := by
    filter_upwards [hY.eventuallyEq_nhds] with y hy
    have h1 : fderiv ℝ Y y = fderiv ℝ (fun z ↦ X z + v) y := hy.fderiv_eq
    rw [h1]
    by_cases hX : DifferentiableAt ℝ X y
    · exact (hX.hasFDerivAt.add_const v).fderiv
    · have hnd : ¬ DifferentiableAt ℝ (fun z ↦ X z + v) y := fun hd ↦ by
        apply hX
        simpa using hd.sub_const v
      rw [fderiv_zero_of_not_differentiableAt hX, fderiv_zero_of_not_differentiableAt hnd]
  have hρ : areaDensity Y x = areaDensity X x := by
    simp only [areaDensity_def, hfd_eq.self_of_nhds]
  have hg : immersionMetric Y x = immersionMetric X x := by
    ext i j
    simp only [immersionMetric_apply, hfd_eq.self_of_nhds]
  have hn : unitNormal Y x = unitNormal X x := by
    simp only [unitNormal_def, areaDensity_def, hfd_eq.self_of_nhds]
  have hh : secondFundMatrix Y x = secondFundMatrix X x := by
    ext i j
    have h2 : (fun y ↦ fderiv ℝ Y y (planeBasisVec j)) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ X y (planeBasisVec j) :=
      hfd_eq.mono fun y hy ↦ by simp [hy]
    simp only [secondFundMatrix_apply, hn, h2.fderiv_eq]
  have h2H : twoMeanCurvature Y x = twoMeanCurvature X x := by
    simp only [twoMeanCurvature_def, shapeMatrix_def, hg, hh]
  rw [h2H, hρ]

private lemma integrableOn_helfrich_ball_additiveVariation {c₀ ρB z₀ R r₁ : ℝ}
    (hρB : 0 < ρB) (hr₁ : 0 < r₁) (hr₁R : r₁ < R) (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1)
    {S : Set Plane2} (hRS : Metric.ball (0 : Plane2) R ⊆ S)
    (hIntCH : IntegrableOn (fun x ↦
      (twoMeanCurvature (nooGraphImmersion c₀ ρB z₀) x - c₀) ^ 2 *
        areaDensity (nooGraphImmersion c₀ ρB z₀) x) S)
    {V₀ : Plane2 → Space3} (hV₀ : ContDiff ℝ 2 V₀)
    (hV₀_const : ∀ x ∈ Metric.ball (0 : Plane2) (r₁ / 4),
      V₀ x = unitNormal (nooGraphImmersion c₀ ρB z₀) 0) :
    let X := nooGraphImmersion c₀ ρB z₀
    let S₁ : Set Plane2 := Metric.ball (0 : Plane2) (3 * r₁ / 4)
    ∃ δ > 0, ∀ t ∈ Ioo (-δ) δ,
      IntegrableOn (fun x ↦
        (twoMeanCurvature (additiveVariation X V₀ t) x - c₀) ^ 2 *
          areaDensity (additiveVariation X V₀ t) x) S₁ := by
  intro X S₁
  let U_punc : Set Plane2 := Metric.ball (0 : Plane2) R \ {0}
  have hU_punc : IsOpen U_punc := Metric.isOpen_ball.sdiff isClosed_singleton
  have hX2_punc : ContDiffOn ℝ 2 X U_punc :=
    ((contDiffOn_nooGraphImmersion hρB hq 4).of_le (by norm_num)).mono fun x hx ↦
      ⟨norm_pos_iff.mpr hx.2, by simpa [Metric.mem_ball, dist_zero_right] using hx.1⟩
  have hx_ne : ∀ x ∈ U_punc, areaDensity X x ≠ 0 := fun x hx ↦
    nooGraphImmersion_areaDensity_ne_zero hρB hq
      (by simpa [Metric.mem_ball, dist_zero_right] using hx.1)
  let K_open : Set Plane2 :=
    Metric.closedBall (0 : Plane2) (7 * r₁ / 8) \ Metric.ball (0 : Plane2) (r₁ / 6)
  have hK_open_cpct : IsCompact K_open :=
    (isCompact_closedBall 0 (7 * r₁ / 8)).diff Metric.isOpen_ball
  have hK_open_sub : K_open ⊆ U_punc := by
    intro x hx
    refine ⟨Metric.mem_ball.mpr ?_, ?_⟩
    · have hle : dist x 0 ≤ 7 * r₁ / 8 := Metric.mem_closedBall.mp hx.1
      linarith
    · intro h0
      subst h0
      exact hx.2 (Metric.mem_ball_self (by positivity : 0 < r₁ / 6))
  obtain ⟨δ, hδ, m₀, hm₀, _, _, hbd_ann, _⟩ := exists_pos_delta_additiveVariation hU_punc
    hK_open_cpct hK_open_sub (hX2_punc.of_le (by norm_num)) hx_ne (hV₀.of_le (by norm_num))
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  let B_tiny : Set Plane2 := Metric.ball (0 : Plane2) (r₁ / 4)
  have hB_tiny_sub : B_tiny ⊆ S₁ := Metric.ball_subset_ball (by linarith)
  have hB_tiny_S : B_tiny ⊆ S :=
    (Metric.ball_subset_ball (by linarith : r₁ / 4 ≤ R)).trans hRS
  have hInt_tiny : IntegrableOn (fun x ↦
      (twoMeanCurvature (additiveVariation X V₀ t) x - c₀) ^ 2 *
        areaDensity (additiveVariation X V₀ t) x) B_tiny := by
    refine (hIntCH.mono_set hB_tiny_S).congr_fun (fun x hx ↦ ?_) measurableSet_ball
    refine (helfrichIntegrand_congr_add_const (t • unitNormal X 0) ?_).symm
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    dsimp only [X]
    simp [additiveVariation_def, hV₀_const y hy]
  let U_ann : Set Plane2 :=
    Metric.ball (0 : Plane2) (7 * r₁ / 8) \ Metric.closedBall (0 : Plane2) (r₁ / 6)
  have hU_ann_open : IsOpen U_ann := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hU_ann_K : U_ann ⊆ K_open := fun x hx ↦
    ⟨Metric.ball_subset_closedBall hx.1,
      fun hb ↦ hx.2 (Metric.ball_subset_closedBall hb)⟩
  have hU_ann_punc : U_ann ⊆ U_punc := hU_ann_K.trans hK_open_sub
  have hYt_cd2 : ContDiffOn ℝ 2 (additiveVariation X V₀ t) U_ann := by
    have hfun : additiveVariation X V₀ t = fun y ↦ X y + t • V₀ y :=
      funext (additiveVariation_def X V₀ t)
    rw [hfun]
    exact (hX2_punc.mono hU_ann_punc).add ((hV₀.contDiffOn).const_smul t)
  have hYt_ne : ∀ x ∈ U_ann, areaDensity (additiveVariation X V₀ t) x ≠ 0 := fun x hx ↦
    (hm₀.trans_le (hbd_ann x (hU_ann_K hx) t ht)).ne'
  have h2H_cont := continuousOn_twoMeanCurvature hU_ann_open hYt_cd2 hYt_ne
  have hYt_sum : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) (additiveVariation X V₀ t) U_ann := by
    convert hYt_cd2; norm_num
  have hρ_cont := (contDiffOn_areaDensity hU_ann_open hYt_sum hYt_ne).continuousOn
  have hcont_ann : ContinuousOn (fun x ↦
      (twoMeanCurvature (additiveVariation X V₀ t) x - c₀) ^ 2 *
        areaDensity (additiveVariation X V₀ t) x) U_ann :=
    ((h2H_cont.sub continuousOn_const).pow 2).mul hρ_cont
  let K_ann : Set Plane2 :=
    Metric.closedBall (0 : Plane2) (3 * r₁ / 4) \ Metric.ball (0 : Plane2) (r₁ / 4)
  have hK_ann_cpct : IsCompact K_ann :=
    (isCompact_closedBall 0 (3 * r₁ / 4)).diff Metric.isOpen_ball
  have hK_ann_sub : K_ann ⊆ U_ann := by
    intro x hx
    refine ⟨Metric.mem_ball.mpr ?_, fun hc ↦ ?_⟩
    · have hle : dist x 0 ≤ 3 * r₁ / 4 := Metric.mem_closedBall.mp hx.1
      linarith
    · have hle : dist x 0 ≤ r₁ / 6 := Metric.mem_closedBall.mp hc
      exact hx.2 (Metric.mem_ball.mpr (by linarith))
  have hAnn_sub : S₁ \ B_tiny ⊆ K_ann := fun x hx ↦ ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩
  have hInt_ann : IntegrableOn (fun x ↦
      (twoMeanCurvature (additiveVariation X V₀ t) x - c₀) ^ 2 *
        areaDensity (additiveVariation X V₀ t) x) (S₁ \ B_tiny) :=
    ((hcont_ann.mono hK_ann_sub).integrableOn_compact hK_ann_cpct).mono_set hAnn_sub
  rw [← union_sdiff_cancel hB_tiny_sub]
  exact hInt_tiny.union hInt_ann

private lemma constraintDeriv_col_eq {c₀ ρB z₀ R : ℝ}
    (hρB : 0 < ρB) (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1)
    {S : Set Plane2} (hS : MeasurableSet S) (hRS : Metric.ball (0 : Plane2) R ⊆ S)
    (hIntA : IntegrableOn (areaDensity (nooGraphImmersion c₀ ρB z₀)) S)
    (hIntV : IntegrableOn (fun x ↦ inner ℝ (nooGraphImmersion c₀ ρB z₀ x)
      (space3Cross (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 0))
        (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 1)))) S)
    {V₀ V₁ V₂ V : Plane2 → Space3}
    (hV : ContDiff ℝ 2 V) (hcV : HasCompactSupport V)
    (hsuppV : tsupport V ⊆ Metric.ball (0 : Plane2) R \ {0})
    {D : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ)}
    (hD : HasStrictFDerivAt
      (areaVolumeConstraintMap S (nooGraphImmersion c₀ ρB z₀) V₀ V₁ V₂) D (0, (0, 0)))
    (c : ℝ × ℝ)
    (hc_eq : ∀ s : ℝ,
      threeParamVariation (nooGraphImmersion c₀ ρB z₀) V₀ V₁ V₂ 0 (s • c).1 (s • c).2 =
        additiveVariation (nooGraphImmersion c₀ ρB z₀) V s) :
    (D (0, c)).1 =
      -2 * ∫ x in S, meanCurvature (nooGraphImmersion c₀ ρB z₀) x *
        inner ℝ (V x) (unitNormal (nooGraphImmersion c₀ ρB z₀) x) *
        areaDensity (nooGraphImmersion c₀ ρB z₀) x ∧
    (D (0, c)).2 =
      ∫ x in S, inner ℝ (V x) (unitNormal (nooGraphImmersion c₀ ρB z₀) x) *
        areaDensity (nooGraphImmersion c₀ ρB z₀) x := by
  let X := nooGraphImmersion c₀ ρB z₀
  let U_punc : Set Plane2 := Metric.ball (0 : Plane2) R \ {0}
  have hU_open : IsOpen U_punc := Metric.isOpen_ball.sdiff isClosed_singleton
  have hUS : U_punc ⊆ S := sdiff_subset.trans hRS
  have hX2_punc : ContDiffOn ℝ 2 X U_punc :=
    ((contDiffOn_nooGraphImmersion hρB hq 4).of_le (by norm_num)).mono fun x hx ↦
      ⟨norm_pos_iff.mpr hx.2, by simpa [Metric.mem_ball, dist_zero_right] using hx.1⟩
  have hx_ne_punc : ∀ x ∈ U_punc, areaDensity X x ≠ 0 := fun x hx ↦
    nooGraphImmersion_areaDensity_ne_zero hρB hq
      (by simpa [Metric.mem_ball, dist_zero_right] using hx.1)
  have hline : HasDerivAt (fun s : ℝ ↦
      areaVolumeConstraintMap S X V₀ V₁ V₂ (0, s • c)) (D (0, c)) 0 := by
    have hl : HasDerivAt (fun s : ℝ ↦ ((0 : ℝ), s • c)) (0, c) 0 := by
      have h1 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
      have h2 : HasDerivAt (fun s : ℝ ↦ s • c) c 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const c
      exact h1.prodMk h2
    have hD' : HasStrictFDerivAt (areaVolumeConstraintMap S X V₀ V₁ V₂) D (0, (0 : ℝ) • c) := by
      dsimp only [X]
      rw [zero_smul]
      exact hD
    exact hD'.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ ((0 : ℝ), s • c)) 0 hl
  have hline_eq : (fun s : ℝ ↦ areaVolumeConstraintMap S X V₀ V₁ V₂ (0, s • c)) =
      fun s : ℝ ↦ (surfaceArea S (additiveVariation X V s) - surfaceArea S X,
        orientedVolume S (additiveVariation X V s) - orientedVolume S X) := by
    ext s <;> rw [areaVolumeConstraintMap_def]
    · have h := hc_eq s
      dsimp only [X]
      rw [h]
    · have h := hc_eq s
      dsimp only [X]
      rw [h]
  rw [hline_eq] at hline
  have hA_d : HasDerivAt (fun s : ℝ ↦ surfaceArea S (additiveVariation X V s) - surfaceArea S X)
      (-∫ x in U_punc, twoMeanCurvature X x * inner ℝ (V x) (unitNormal X x) *
        areaDensity X x) 0 :=
    (hasDerivAt_surfaceArea_additiveVariation hU_open hS hUS hX2_punc hx_ne_punc
      (hV.of_le (by norm_num)) hcV hsuppV hIntA).sub_const _
  have hV_d : HasDerivAt
      (fun s : ℝ ↦ orientedVolume S (additiveVariation X V s) - orientedVolume S X)
      (∫ x in U_punc, inner ℝ (V x) (unitNormal X x) * areaDensity X x) 0 :=
    (hasDerivAt_orientedVolume_additiveVariation hU_open hS hUS hX2_punc hx_ne_punc
      (hV.of_le (by norm_num)) hcV hsuppV hIntV).sub_const _
  have hfst : HasDerivAt (fun s : ℝ ↦ surfaceArea S (additiveVariation X V s) - surfaceArea S X)
      (D (0, c)).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hline
  have hsnd : HasDerivAt
      (fun s : ℝ ↦ orientedVolume S (additiveVariation X V s) - orientedVolume S X)
      (D (0, c)).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hline
  have hU_eq_S_A :
      (-∫ x in U_punc, twoMeanCurvature X x * inner ℝ (V x) (unitNormal X x) *
        areaDensity X x) =
      -2 * ∫ x in S, meanCurvature X x * inner ℝ (V x) (unitNormal X x) * areaDensity X x := by
    have hset : ∫ x in U_punc, twoMeanCurvature X x * inner ℝ (V x) (unitNormal X x) *
        areaDensity X x =
        ∫ x in S, twoMeanCurvature X x * inner ℝ (V x) (unitNormal X x) * areaDensity X x := by
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hUS ?_).symm
      intro x hx
      have hx_not : x ∉ tsupport V := fun hm ↦ hx.2 (hsuppV hm)
      simp [image_eq_zero_of_notMem_tsupport hx_not]
    rw [hset]
    have htwo : ∫ x in S, twoMeanCurvature X x * inner ℝ (V x) (unitNormal X x) *
        areaDensity X x =
        2 * ∫ x in S, meanCurvature X x * inner ℝ (V x) (unitNormal X x) *
          areaDensity X x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hS fun x _ ↦ ?_
      rw [meanCurvature_def]; ring
    rw [htwo]; ring
  have hU_eq_S_V :
      ∫ x in U_punc, inner ℝ (V x) (unitNormal X x) * areaDensity X x =
        ∫ x in S, inner ℝ (V x) (unitNormal X x) * areaDensity X x := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hUS fun x hx ↦ ?_).symm
    have hx_not : x ∉ tsupport V := fun hm ↦ hx.2 (hsuppV hm)
    simp [image_eq_zero_of_notMem_tsupport hx_not]
  exact ⟨(hfst.unique hA_d).trans hU_eq_S_A, (hsnd.unique hV_d).trans hU_eq_S_V⟩

private lemma isInvertible_constraintMap_snd
    {S : Set Plane2} {X V₁ V₂ : Plane2 → Space3}
    {D : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ)}
    (hc1 : (D (0, (1, 0))).1 = constraintMatrix S X V₁ V₂ 0 0 ∧
      (D (0, (1, 0))).2 = constraintMatrix S X V₁ V₂ 1 0)
    (hc2 : (D (0, (0, 1))).1 = constraintMatrix S X V₁ V₂ 0 1 ∧
      (D (0, (0, 1))).2 = constraintMatrix S X V₁ V₂ 1 1)
    (hM : (constraintMatrix S X V₁ V₂).det ≠ 0) :
    (D ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := constraintMatrix S X V₁ V₂
  let D₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := D ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have hD₂_apply : ∀ v : ℝ × ℝ,
      D₂ v = (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2) := by
    intro v
    have hv : ((0 : ℝ), v) = v.1 • ((0 : ℝ), (1, 0)) + v.2 • ((0 : ℝ), (0, 1)) := by
      ext <;> simp
    have hD2v : D₂ v = v.1 • D (0, (1, 0)) + v.2 • D (0, (0, 1)) := by
      change D (0, v) = _
      rw [hv, map_add, map_smul, map_smul]
    ext
    · rw [hD2v]; simp [hc1.1, hc2.1]; ring
    · rw [hD2v]; simp [hc1.2, hc2.2]; ring
  let invLM : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun v ↦ (M⁻¹ 0 0 * v.1 + M⁻¹ 0 1 * v.2, M⁻¹ 1 0 * v.1 + M⁻¹ 1 1 * v.2)
      map_add' := fun u w ↦ by ext <;> simp <;> ring
      map_smul' := fun r u ↦ by ext <;> simp <;> ring }
  let invCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := invLM.toContinuousLinearMap
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM)
  have hMM_entry : ∀ i j : Fin 2,
      M i 0 * M⁻¹ 0 j + M i 1 * M⁻¹ 1 j = if i = j then 1 else 0 := fun i j ↦ by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A i j) hMM
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using h
  have hMinvM_entry : ∀ i j : Fin 2,
      M⁻¹ i 0 * M 0 j + M⁻¹ i 1 * M 1 j = if i = j then 1 else 0 := fun i j ↦ by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A i j) hMinvM
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using h
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := invCLM) ?_ ?_
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hD₂_apply]
    have h00 := hMM_entry 0 0
    have h01 := hMM_entry 0 1
    have h10 := hMM_entry 1 0
    have h11 := hMM_entry 1 1
    simp only [↓reduceIte, zero_ne_one, one_ne_zero] at h00 h01 h10 h11
    ext <;> dsimp [invCLM, invLM]
    · linear_combination v.1 * h00 + v.2 * h01
    · linear_combination v.1 * h10 + v.2 * h11
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hD₂_apply]
    have h00 := hMinvM_entry 0 0
    have h01 := hMinvM_entry 0 1
    have h10 := hMinvM_entry 1 0
    have h11 := hMinvM_entry 1 1
    simp only [↓reduceIte, zero_ne_one, one_ne_zero] at h00 h01 h10 h11
    ext <;> dsimp [invCLM, invLM]
    · linear_combination v.1 * h00 + v.2 * h01
    · linear_combination v.1 * h10 + v.2 * h11

/-! ### Lemma 2.2: Constraint-preserving detection of the residue (`\label{lem:constraintbump}`) -/

/-- Lemma 2.2 (`\label{lem:constraintbump}`, `\eqref{eq:constraintmatrix}`, lines 318–351):
for any two `C_c²` vector fields `V₁, V₂` supported in `B_R \ {0}` whose first-variation
constraint matrix `M` (`\eqref{eq:constraintmatrix}`) is invertible, there exist a smooth
compactly supported normal bump `V₀ = χ • n(0)` disjoint from `V₁, V₂` and `C¹` implicit
coefficient curves `a(t), b(t)` with `a(0) = b(0) = 0` such that
`γ(t) = X + t V₀ + a(t) V₁ + b(t) V₂` stays in `W^{2,p}` as a nondegenerate immersion near `0`,
preserves surface area and oriented volume identically for small `|t| < δ`, has initial velocity
`Vinit = V₀ + a'(0) V₁ + b'(0) V₂` with normal component `1` at `0`, and satisfies
`(d/dt)|_{t=0} F_CH[γ(t)] = 4π κ c₀`. -/
theorem constrained_variation_residue_detection {κ c₀ ρB z₀ R : ℝ}
    (hρB : 0 < ρB) (hR : 0 < R) (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1)
    {S : Set Plane2} (hS : MeasurableSet S) (hRS : Metric.ball (0 : Plane2) R ⊆ S)
    (hIntCH : IntegrableOn (fun x ↦
      (twoMeanCurvature (nooGraphImmersion c₀ ρB z₀) x - c₀) ^ 2 *
        areaDensity (nooGraphImmersion c₀ ρB z₀) x) S)
    (hIntA : IntegrableOn (areaDensity (nooGraphImmersion c₀ ρB z₀)) S)
    (hIntV : IntegrableOn (fun x ↦
      inner ℝ (nooGraphImmersion c₀ ρB z₀ x)
        (space3Cross (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 0))
          (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 1)))) S)
    {V₁ V₂ : Plane2 → Space3}
    (hV₁ : ContDiff ℝ 2 V₁) (hcV₁ : HasCompactSupport V₁)
    (hsuppV₁ : tsupport V₁ ⊆ Metric.ball (0 : Plane2) R \ {0})
    (hV₂ : ContDiff ℝ 2 V₂) (hcV₂ : HasCompactSupport V₂)
    (hsuppV₂ : tsupport V₂ ⊆ Metric.ball (0 : Plane2) R \ {0})
    (hM : (constraintMatrix S (nooGraphImmersion c₀ ρB z₀) V₁ V₂).det ≠ 0) :
    let X := nooGraphImmersion c₀ ρB z₀
    ∃ (V₀ : Plane2 → Space3) (a b : ℝ → ℝ) (Vinit : Plane2 → Space3),
      ContDiff ℝ ∞ V₀ ∧ HasCompactSupport V₀ ∧ tsupport V₀ ⊆ Metric.ball (0 : Plane2) R ∧
      Disjoint (tsupport V₀) (tsupport V₁ ∪ tsupport V₂) ∧
      a 0 = 0 ∧ b 0 = 0 ∧ DifferentiableAt ℝ a 0 ∧ DifferentiableAt ℝ b 0 ∧
      Vinit = (fun x ↦ V₀ x + deriv a 0 • V₁ x + deriv b 0 • V₂ x) ∧
      ContDiff ℝ 2 Vinit ∧ HasCompactSupport Vinit ∧
      tsupport Vinit ⊆ Metric.ball (0 : Plane2) R ∧
      (∀ x : Plane2, HasDerivAt (fun t ↦ threeParamVariation X V₀ V₁ V₂ t (a t) (b t) x)
        (Vinit x) 0) ∧
      inner ℝ (Vinit 0) (unitNormal X 0) = 1 ∧
      (∃ δ > 0, ∀ t ∈ Ioo (-δ) δ,
        surfaceArea S (threeParamVariation X V₀ V₁ V₂ t (a t) (b t)) = surfaceArea S X ∧
        orientedVolume S (threeParamVariation X V₀ V₁ V₂ t (a t) (b t)) = orientedVolume S X) ∧
      (∀ r₀ : ℝ, 0 < r₀ → r₀ < R →
        ∃ δ > 0, ∀ t ∈ Ioo (-δ) δ, ∀ x ∈ Metric.closedBall (0 : Plane2) r₀,
          0 < areaDensity (threeParamVariation X V₀ V₁ V₂ t (a t) (b t)) x) ∧
      (∀ (r₀ : ℝ), 0 < r₀ → r₀ < R →
        ∀ (Ω : Opens Plane2), (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) r₀ →
        ∀ (p : ℝ≥0), 1 ≤ p → [Fact (1 ≤ (p : ℝ≥0∞))] → ∀ (t : ℝ) (k : Fin 3),
          ∃ U : TauCeti.Wkp volume Ω (p : ℝ≥0∞) 2,
            TauCeti.Wkp.value 2 U =ᵐ[volume.restrict Ω]
              fun x ↦ threeParamVariation X V₀ V₁ V₂ t (a t) (b t) x k) ∧
      HasDerivAt
        (fun t ↦ helfrichEnergy κ c₀ S (threeParamVariation X V₀ V₁ V₂ t (a t) (b t)))
        (4 * Real.pi * κ * c₀) 0 := by
  classical
  intro X
  let K₁₂ : Set Plane2 := tsupport V₁ ∪ tsupport V₂
  have hK₁₂_cpct : IsCompact K₁₂ := hcV₁.isCompact.union hcV₂.isCompact
  have hK₁₂_closed : IsClosed K₁₂ := hK₁₂_cpct.isClosed
  have h0_not_K₁₂ : (0 : Plane2) ∉ K₁₂ := by
    intro h0
    rcases h0 with h01 | h02
    · exact (hsuppV₁ h01).2 rfl
    · exact (hsuppV₂ h02).2 rfl
  obtain ⟨r₁, hr₁, hdisj_r₁⟩ := exists_radius_disjoint_union hR hK₁₂_closed h0_not_K₁₂
  have hK₀ : IsCompact (Metric.closedBall (0 : Plane2) (r₁ / 4)) :=
    isCompact_closedBall 0 (r₁ / 4)
  have hK₀_sub : Metric.closedBall (0 : Plane2) (r₁ / 4) ⊆ Metric.ball (0 : Plane2) (r₁ / 2) :=
    Metric.closedBall_subset_ball (by linarith [hr₁.1])
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_supp⟩ :=
    hK₀.exists_contDiff_cutoff Metric.isOpen_ball hK₀_sub
  let V₀ : Plane2 → Space3 := fun x ↦ χ x • unitNormal X 0
  have hV₀_cd : ContDiff ℝ ∞ V₀ := hχ_cd.smul contDiff_const
  have htsupp_V₀ : tsupport V₀ ⊆ Metric.closedBall (0 : Plane2) (r₁ / 2) := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro x hx
    have hxχ : x ∈ tsupport χ := subset_closure fun h0 ↦ hx (by simp [V₀, h0])
    exact Metric.ball_subset_closedBall (hχ_supp.2 hxχ)
  have hcV₀ : HasCompactSupport V₀ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (r₁ / 2))
      (subset_closure.trans htsupp_V₀)
  have htsupp_V₀_r₁ : tsupport V₀ ⊆ Metric.ball (0 : Plane2) r₁ :=
    htsupp_V₀.trans (Metric.closedBall_subset_ball (by linarith [hr₁.1]))
  have hsuppV₀ : tsupport V₀ ⊆ Metric.ball (0 : Plane2) R :=
    htsupp_V₀_r₁.trans (Metric.ball_subset_ball hr₁.2.le)
  have hdisj_V₀ : Disjoint (tsupport V₀) K₁₂ := hdisj_r₁.mono_left htsupp_V₀_r₁
  have hV₀_ball : ∀ x ∈ Metric.ball (0 : Plane2) (r₁ / 4), V₀ x = unitNormal X 0 := by
    intro x hx
    have hχx : χ x = 1 := interior_subset (hχ_one (Metric.ball_subset_closedBall hx))
    simp [V₀, hχx]
  have hV₀_0 : V₀ 0 = unitNormal X 0 := hV₀_ball 0 (Metric.mem_ball_self (by linarith [hr₁.1]))
  have hV₁_0 : V₁ 0 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ h0_not_K₁₂ (Or.inl h)
  have hV₂_0 : V₂ 0 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ h0_not_K₁₂ (Or.inr h)
  have hsuppV₁_ball : tsupport V₁ ⊆ Metric.ball (0 : Plane2) R := hsuppV₁.trans sdiff_subset
  have hsuppV₂_ball : tsupport V₂ ⊆ Metric.ball (0 : Plane2) R := hsuppV₂.trans sdiff_subset
  obtain ⟨D, hD⟩ := hasStrictFDerivAt_areaVolumeConstraintMap (c₀ := c₀) (ρB := ρB) (z₀ := z₀)
    hρB hq hS hRS hIntA hIntV (hV₀_cd.of_le (by norm_num)) hcV₀ hsuppV₀
    (hV₁.of_le (by norm_num)) hcV₁ hsuppV₁_ball (hV₂.of_le (by norm_num)) hcV₂ hsuppV₂_ball
  have hc1 := constraintDeriv_col_eq hρB hq hS hRS hIntA hIntV hV₁ hcV₁ hsuppV₁ hD (1, 0)
    fun s ↦ by ext x i; simp [threeParamVariation_def, additiveVariation_def]
  have hc2 := constraintDeriv_col_eq hρB hq hS hRS hIntA hIntV hV₂ hcV₂ hsuppV₂ hD (0, 1)
    fun s ↦ by ext x i; simp [threeParamVariation_def, additiveVariation_def]
  have hc1' : (D (0, (1, 0))).1 = constraintMatrix S X V₁ V₂ 0 0 ∧
      (D (0, (1, 0))).2 = constraintMatrix S X V₁ V₂ 1 0 := by
    simpa [constraintMatrix_def] using hc1
  have hc2' : (D (0, (0, 1))).1 = constraintMatrix S X V₁ V₂ 0 1 ∧
      (D (0, (0, 1))).2 = constraintMatrix S X V₁ V₂ 1 1 := by
    simpa [constraintMatrix_def] using hc2
  have hD₂_inv := isInvertible_constraintMap_snd hc1' hc2' hM
  let ψ : ℝ → ℝ × ℝ := hD.implicitFunctionOfProdDomain hD₂_inv
  let a : ℝ → ℝ := fun t ↦ (ψ t).1
  let b : ℝ → ℝ := fun t ↦ (ψ t).2
  have hψ0 : ψ 0 = (0, 0) :=
    (hD.eventually_apply_eq_iff_implicitFunctionOfProdDomain hD₂_inv).self_of_nhds.mp rfl
  have ha0 : a 0 = 0 := congrArg Prod.fst hψ0
  have hb0 : b 0 = 0 := congrArg Prod.snd hψ0
  have hψ_strict : HasStrictFDerivAt ψ
      (-(D ∘L .inr ℝ ℝ (ℝ × ℝ)).inverse ∘L (D ∘L .inl ℝ ℝ (ℝ × ℝ))) 0 :=
    hD.hasStrictFDerivAt_implicitFunctionOfProdDomain hD₂_inv
  have ha_diff : DifferentiableAt ℝ a 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp 0
      hψ_strict.hasFDerivAt).differentiableAt
  have hb_diff : DifferentiableAt ℝ b 0 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp 0
      hψ_strict.hasFDerivAt).differentiableAt
  let Vinit : Plane2 → Space3 := fun x ↦ V₀ x + deriv a 0 • V₁ x + deriv b 0 • V₂ x
  have hVinit_cd : ContDiff ℝ 2 Vinit :=
    ((hV₀_cd.of_le (by norm_num)).add (hV₁.const_smul (deriv a 0))).add
      (hV₂.const_smul (deriv b 0))
  have hVinit_supp_sub : Function.support Vinit ⊆ tsupport V₀ ∪ K₁₂ := by
    intro x hx
    by_contra hnot
    apply hx
    have h0 : V₀ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (Or.inl hm)
    have h1 : V₁ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (Or.inr (Or.inl hm))
    have h2 : V₂ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (Or.inr (Or.inr hm))
    simp [Vinit, h0, h1, h2]
  have hKall_cpct : IsCompact (tsupport V₀ ∪ K₁₂) := hcV₀.isCompact.union hK₁₂_cpct
  have hcVinit : HasCompactSupport Vinit :=
    HasCompactSupport.of_support_subset_isCompact hKall_cpct hVinit_supp_sub
  have hsuppVinit : tsupport Vinit ⊆ Metric.ball (0 : Plane2) R :=
    (closure_minimal hVinit_supp_sub hKall_cpct.isClosed).trans
      (union_subset hsuppV₀ (union_subset hsuppV₁_ball hsuppV₂_ball))
  refine ⟨V₀, a, b, Vinit, hV₀_cd, hcV₀, hsuppV₀, hdisj_V₀, ha0, hb0, ha_diff, hb_diff, rfl,
    hVinit_cd, hcVinit, hsuppVinit, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have h0 : HasDerivAt (fun t : ℝ ↦ X x + t • V₀ x) (V₀ x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (V₀ x)).const_add (X x)
    have h1 : HasDerivAt (fun t : ℝ ↦ a t • V₁ x) (deriv a 0 • V₁ x) 0 :=
      ha_diff.hasDerivAt.smul_const (V₁ x)
    have h2 : HasDerivAt (fun t : ℝ ↦ b t • V₂ x) (deriv b 0 • V₂ x) 0 :=
      hb_diff.hasDerivAt.smul_const (V₂ x)
    exact ((h0.add h1).add h2).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [threeParamVariation_def])
  · simp only [Vinit, hV₀_0, hV₁_0, hV₂_0, smul_zero, add_zero]
    exact unitNormal_inner_self
      (by rw [nooGraphImmersion_areaDensity_zero c₀ hρB z₀]; exact one_ne_zero)
  · have hev := hD.eventually_apply_implicitFunctionOfProdDomain hD₂_inv
    rw [areaVolumeConstraintMap_zero] at hev
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hev
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have hmem : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact abs_lt.mpr ht
    have hC := hδ_sub hmem
    have hC' : (surfaceArea S (threeParamVariation X V₀ V₁ V₂ t (a t) (b t)) - surfaceArea S X,
        orientedVolume S (threeParamVariation X V₀ V₁ V₂ t (a t) (b t)) - orientedVolume S X) =
        (0, 0) := by
      simpa [areaVolumeConstraintMap_def, X, ψ, a, b] using hC
    exact ⟨sub_eq_zero.mp (congrArg Prod.fst hC'), sub_eq_zero.mp (congrArg Prod.snd hC')⟩
  · intro r₀ hr₀ hr₀R
    have hK : IsCompact (Metric.closedBall (0 : Plane2) r₀) := isCompact_closedBall 0 r₀
    have hKR : Metric.closedBall (0 : Plane2) r₀ ⊆ Metric.ball (0 : Plane2) R :=
      Metric.closedBall_subset_ball hr₀R
    have hX1 : ContDiffOn ℝ 1 X (Metric.ball (0 : Plane2) R) :=
      contDiffOn_one_nooGraphImmersion hρB hq
    have hx_ne : ∀ x ∈ Metric.ball (0 : Plane2) R, areaDensity X x ≠ 0 := fun x hx ↦
      nooGraphImmersion_areaDensity_ne_zero hρB hq
        (by simpa [Metric.mem_ball, dist_zero_right] using hx)
    obtain ⟨δ₁, hδ₁, m₀, hm₀, hm₀_bd⟩ := exists_pos_delta_threeParamVariation Metric.isOpen_ball
      hK hKR hX1 hx_ne (hV₀_cd.of_le (by norm_num)) (hV₁.of_le (by norm_num))
      (hV₂.of_le (by norm_num))
    have hcont : ContinuousAt (fun t : ℝ ↦ (t, ψ t)) 0 :=
      continuousAt_id.prodMk hψ_strict.continuousAt
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ‖(t, ψ t)‖ < δ₁ := by
      have hnh := hcont.tendsto.eventually (Metric.ball_mem_nhds ((0 : ℝ), ψ 0) hδ₁)
      refine hnh.mono fun t ht ↦ ?_
      have h0 : ((0 : ℝ), ((0 : ℝ), (0 : ℝ))) = 0 := rfl
      rw [hψ0, h0, dist_zero_right] at ht
      exact ht
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hev
    refine ⟨δ, hδ, fun t ht x hx ↦ ?_⟩
    have hmem : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact abs_lt.mpr ht
    exact hm₀.trans_le (hm₀_bd x hx (t, ψ t) (hδ_sub hmem))
  · intro r₀ hr₀ hr₀R Ω hΩ p hp _ t k
    let Vt : Plane2 → Space3 := fun y ↦ t • V₀ y + a t • V₁ y + b t • V₂ y
    have hVt_cd : ContDiff ℝ 2 Vt :=
      (((hV₀_cd.of_le (by norm_num)).const_smul t).add (hV₁.const_smul (a t))).add
        (hV₂.const_smul (b t))
    obtain ⟨U, hU⟩ := exists_wkp_additiveVariation_nooGraphImmersion (z₀ := z₀) (t := 1)
      hρB hr₀ hr₀R hq hVt_cd hΩ hp k
    refine ⟨U, hU.mono fun x hx ↦ ?_⟩
    simpa [threeParamVariation_def, additiveVariation_def, Vt, add_assoc] using hx
  · let S₁ : Set Plane2 := Metric.ball (0 : Plane2) (3 * r₁ / 4)
    let S₂ : Set Plane2 := S \ S₁
    have hS₁R : S₁ ⊆ Metric.ball (0 : Plane2) R :=
      Metric.ball_subset_ball (by linarith [hr₁.1, hr₁.2])
    have hS₁S : S₁ ⊆ S := hS₁R.trans hRS
    have hS₁_meas : MeasurableSet S₁ := measurableSet_ball
    have hS₂_meas : MeasurableSet S₂ := hS.diff hS₁_meas
    have hS₁_r₁ : S₁ ⊆ Metric.ball (0 : Plane2) r₁ := Metric.ball_subset_ball (by linarith [hr₁.1])
    have hV₀_S₁ : tsupport V₀ ⊆ S₁ :=
      htsupp_V₀.trans (Metric.closedBall_subset_ball (by linarith [hr₁.1]))
    have hK₁₂_S₂ : K₁₂ ⊆ S₂ := by
      intro x hx
      refine ⟨hRS (union_subset hsuppV₁_ball hsuppV₂_ball hx), fun hx1 ↦ ?_⟩
      exact (Set.disjoint_left.mp hdisj_r₁) (hS₁_r₁ hx1) hx
    have hIntCH_S₁ : IntegrableOn (fun x ↦
        (twoMeanCurvature X x - c₀) ^ 2 * areaDensity X x) S₁ := hIntCH.mono_set hS₁S
    have hIntCH_S₂ : IntegrableOn (fun x ↦
        (twoMeanCurvature X x - c₀) ^ 2 * areaDensity X x) S₂ := hIntCH.mono_set sdiff_subset
    obtain ⟨δ₁, hδ₁, hInt_S₁⟩ := integrableOn_helfrich_ball_additiveVariation
      (z₀ := z₀) hρB hr₁.1 hr₁.2 hq hRS hIntCH (hV₀_cd.of_le (by norm_num)) hV₀_ball
    obtain ⟨L, hL, δ₂, hδ₂, hInt_S₂⟩ := hasFDerivAt_helfrichEnergy_twoParam_punc
      (κ := κ) (z₀ := z₀) hρB hq hS₂_meas hV₁ hcV₁ hsuppV₁ hV₂ hcV₂ hsuppV₂ hK₁₂_S₂ hIntCH_S₂
    have hL10 : L (1, 0) = 0 := by
      have hcurve1 : HasDerivAt (fun s : ℝ ↦
          helfrichEnergy κ c₀ S₂ (threeParamVariation X 0 V₁ V₂ 0 s 0)) (L (1, 0)) 0 := by
        have hl : HasDerivAt (fun s : ℝ ↦ (s, (0 : ℝ))) (1, 0) 0 :=
          (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
        exact (hL.comp_hasDerivAt (f := fun s : ℝ ↦ (s, (0 : ℝ))) (0 : ℝ) hl).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hcurve_full : HasDerivAt (fun s : ℝ ↦
          helfrichEnergy κ c₀ S (additiveVariation X V₁ s)) 0 0 := by
        have h := hasDerivAt_helfrichEnergy_additiveVariation_noo (κ := κ) (z₀ := z₀) hρB hR hq
          hS hRS hIntCH hV₁ hcV₁ hsuppV₁_ball
        simpa [hV₁_0] using h
      have hev_eq : (fun s : ℝ ↦ helfrichEnergy κ c₀ S (additiveVariation X V₁ s)) =ᶠ[𝓝 0]
          fun s : ℝ ↦ helfrichEnergy κ c₀ S₁ X +
            helfrichEnergy κ c₀ S₂ (threeParamVariation X 0 V₁ V₂ 0 s 0) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₂] with s hs
        have hq_mem : (s, (0 : ℝ)) ∈ Metric.ball (0 : ℝ × ℝ) δ₂ := by
          simpa [Metric.mem_ball, dist_zero_right] using hs
        have hY_eq : additiveVariation X V₁ s = threeParamVariation X 0 V₁ V₂ 0 s 0 := by
          ext x c; simp [additiveVariation_def, threeParamVariation_def]
        have hInt_S₁_s : IntegrableOn (fun x ↦
            (twoMeanCurvature (additiveVariation X V₁ s) x - c₀) ^ 2 *
              areaDensity (additiveVariation X V₁ s) x) S₁ := by
          refine hIntCH_S₁.congr_fun (fun x hx ↦ ?_) hS₁_meas
          refine (helfrichIntegrand_congr_eventuallyEq ?_).symm
          have hx_not : x ∉ tsupport V₁ := fun hm ↦
            (Set.disjoint_left.mp hdisj_r₁) (hS₁_r₁ hx) (Or.inl hm)
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx_not] with y hy
          simp [additiveVariation_def, hy]
        have hInt_S₂_s : IntegrableOn (fun x ↦
            (twoMeanCurvature (additiveVariation X V₁ s) x - c₀) ^ 2 *
              areaDensity (additiveVariation X V₁ s) x) S₂ := by
          rw [hY_eq]; exact hInt_S₂ (s, 0) hq_mem
        have hS₁_en :
            helfrichEnergy κ c₀ S₁ (additiveVariation X V₁ s) = helfrichEnergy κ c₀ S₁ X := by
          rw [helfrichEnergy_def, helfrichEnergy_def]
          congr 1
          refine setIntegral_congr_fun hS₁_meas fun x hx ↦ ?_
          refine helfrichIntegrand_congr_eventuallyEq ?_
          have hx_not : x ∉ tsupport V₁ := fun hm ↦
            (Set.disjoint_left.mp hdisj_r₁) (hS₁_r₁ hx) (Or.inl hm)
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx_not] with y hy
          simp [additiveVariation_def, hy]
        rw [helfrichEnergy_def, ← union_sdiff_cancel hS₁S,
          setIntegral_union disjoint_sdiff_self_right hS₂_meas hInt_S₁_s hInt_S₂_s,
          mul_add, ← helfrichEnergy_def, ← helfrichEnergy_def, hS₁_en, hY_eq]
      have hderiv_sum :=
        (hcurve1.const_add (helfrichEnergy κ c₀ S₁ X)).congr_of_eventuallyEq hev_eq
      exact hderiv_sum.unique hcurve_full
    have hL01 : L (0, 1) = 0 := by
      have hcurve2 : HasDerivAt (fun s : ℝ ↦
          helfrichEnergy κ c₀ S₂ (threeParamVariation X 0 V₁ V₂ 0 0 s)) (L (0, 1)) 0 := by
        have hl : HasDerivAt (fun s : ℝ ↦ ((0 : ℝ), s)) (0, 1) 0 :=
          (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
        exact (hL.comp_hasDerivAt (f := fun s : ℝ ↦ ((0 : ℝ), s)) (0 : ℝ) hl).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hcurve_full : HasDerivAt (fun s : ℝ ↦
          helfrichEnergy κ c₀ S (additiveVariation X V₂ s)) 0 0 := by
        have h := hasDerivAt_helfrichEnergy_additiveVariation_noo (κ := κ) (z₀ := z₀) hρB hR hq
          hS hRS hIntCH hV₂ hcV₂ hsuppV₂_ball
        simpa [hV₂_0] using h
      have hev_eq : (fun s : ℝ ↦ helfrichEnergy κ c₀ S (additiveVariation X V₂ s)) =ᶠ[𝓝 0]
          fun s : ℝ ↦ helfrichEnergy κ c₀ S₁ X +
            helfrichEnergy κ c₀ S₂ (threeParamVariation X 0 V₁ V₂ 0 0 s) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₂] with s hs
        have hq_mem : ((0 : ℝ), s) ∈ Metric.ball (0 : ℝ × ℝ) δ₂ := by
          simpa [Metric.mem_ball, dist_zero_right] using hs
        have hY_eq : additiveVariation X V₂ s = threeParamVariation X 0 V₁ V₂ 0 0 s := by
          ext x c; simp [additiveVariation_def, threeParamVariation_def]
        have hInt_S₁_s : IntegrableOn (fun x ↦
            (twoMeanCurvature (additiveVariation X V₂ s) x - c₀) ^ 2 *
              areaDensity (additiveVariation X V₂ s) x) S₁ := by
          refine hIntCH_S₁.congr_fun (fun x hx ↦ ?_) hS₁_meas
          refine (helfrichIntegrand_congr_eventuallyEq ?_).symm
          have hx_not : x ∉ tsupport V₂ := fun hm ↦
            (Set.disjoint_left.mp hdisj_r₁) (hS₁_r₁ hx) (Or.inr hm)
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx_not] with y hy
          simp [additiveVariation_def, hy]
        have hInt_S₂_s : IntegrableOn (fun x ↦
            (twoMeanCurvature (additiveVariation X V₂ s) x - c₀) ^ 2 *
              areaDensity (additiveVariation X V₂ s) x) S₂ := by
          rw [hY_eq]; exact hInt_S₂ (0, s) hq_mem
        have hS₁_en :
            helfrichEnergy κ c₀ S₁ (additiveVariation X V₂ s) = helfrichEnergy κ c₀ S₁ X := by
          rw [helfrichEnergy_def, helfrichEnergy_def]
          congr 1
          refine setIntegral_congr_fun hS₁_meas fun x hx ↦ ?_
          refine helfrichIntegrand_congr_eventuallyEq ?_
          have hx_not : x ∉ tsupport V₂ := fun hm ↦
            (Set.disjoint_left.mp hdisj_r₁) (hS₁_r₁ hx) (Or.inr hm)
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx_not] with y hy
          simp [additiveVariation_def, hy]
        rw [helfrichEnergy_def, ← union_sdiff_cancel hS₁S,
          setIntegral_union disjoint_sdiff_self_right hS₂_meas hInt_S₁_s hInt_S₂_s,
          mul_add, ← helfrichEnergy_def, ← helfrichEnergy_def, hS₁_en, hY_eq]
      have hderiv_sum :=
        (hcurve2.const_add (helfrichEnergy κ c₀ S₁ X)).congr_of_eventuallyEq hev_eq
      exact hderiv_sum.unique hcurve_full
    have hD1 : HasDerivAt (fun t ↦ helfrichEnergy κ c₀ S₁ (additiveVariation X V₀ t))
        (4 * Real.pi * κ * c₀) 0 := by
      have h := hasDerivAt_helfrichEnergy_additiveVariation_noo (κ := κ) (z₀ := z₀)
        (R := 3 * r₁ / 4) hρB (by linarith [hr₁.1])
        (fun s hs ↦ hq s ⟨hs.1, hs.2.trans (by linarith [hr₁.1, hr₁.2])⟩)
        hS₁_meas Subset.rfl hIntCH_S₁ (hV₀_cd.of_le (by norm_num)) hcV₀ hV₀_S₁
      have hinner : inner ℝ (V₀ 0) (unitNormal X 0) = 1 := by
        rw [hV₀_0]
        exact unitNormal_inner_self
          (by rw [nooGraphImmersion_areaDensity_zero c₀ hρB z₀]; exact one_ne_zero)
      dsimp only [X] at hinner ⊢
      simpa [hinner] using h
    have hD2 : HasDerivAt
        (fun t ↦ helfrichEnergy κ c₀ S₂ (threeParamVariation X 0 V₁ V₂ 0 (a t) (b t)))
        0 0 := by
      have hγ : HasDerivAt (fun t : ℝ ↦ (a t, b t)) (deriv a 0, deriv b 0) 0 :=
        ha_diff.hasDerivAt.prodMk hb_diff.hasDerivAt
      have hL' : HasFDerivAt
          (fun q : ℝ × ℝ ↦ helfrichEnergy κ c₀ S₂ (threeParamVariation X 0 V₁ V₂ 0 q.1 q.2))
          L (a 0, b 0) := by
        rw [ha0, hb0]; exact hL
      have hcomp := hL'.comp_hasDerivAt (f := fun t : ℝ ↦ (a t, b t)) (0 : ℝ) hγ
      have hL_eval : L (deriv a 0, deriv b 0) = 0 := by
        have hvec : (deriv a 0, deriv b 0) = deriv a 0 • (1, 0) + deriv b 0 • (0, 1) := by
          ext <;> simp
        rw [hvec, map_add, map_smul, map_smul, hL10, hL01, smul_zero, smul_zero, add_zero]
      rw [hL_eval] at hcomp
      exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hsplit_ev : (fun t ↦ helfrichEnergy κ c₀ S (threeParamVariation X V₀ V₁ V₂ t (a t) (b t)))
        =ᶠ[𝓝 0] fun t ↦ helfrichEnergy κ c₀ S₁ (additiveVariation X V₀ t) +
          helfrichEnergy κ c₀ S₂ (threeParamVariation X 0 V₁ V₂ 0 (a t) (b t)) := by
      have hψ_ball : ∀ᶠ t in 𝓝 (0 : ℝ), ψ t ∈ Metric.ball (0 : ℝ × ℝ) δ₂ := by
        have hc := hψ_strict.continuousAt.tendsto.eventually (Metric.ball_mem_nhds (ψ 0) hδ₂)
        rwa [hψ0] at hc
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₁, hψ_ball] with t ht₁ ht₂
      have ht₁' : t ∈ Ioo (-δ₁) δ₁ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht₁
        exact abs_lt.mp ht₁
      have hq_mem : (a t, b t) ∈ Metric.ball (0 : ℝ × ℝ) δ₂ := ht₂
      have hγ_S₁ : ∀ x ∈ S₁,
          threeParamVariation X V₀ V₁ V₂ t (a t) (b t) =ᶠ[𝓝 x] additiveVariation X V₀ t := by
        intro x hx
        have hx1 : x ∉ tsupport V₁ := fun hm ↦
          (Set.disjoint_left.mp hdisj_r₁) (hS₁_r₁ hx) (Or.inl hm)
        have hx2 : x ∉ tsupport V₂ := fun hm ↦
          (Set.disjoint_left.mp hdisj_r₁) (hS₁_r₁ hx) (Or.inr hm)
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx1,
          notMem_tsupport_iff_eventuallyEq.mp hx2] with y hy1 hy2
        simp [threeParamVariation_def, additiveVariation_def, hy1, hy2]
      have hγ_S₂ : ∀ x ∈ S₂,
          threeParamVariation X V₀ V₁ V₂ t (a t) (b t) =ᶠ[𝓝 x]
            threeParamVariation X 0 V₁ V₂ 0 (a t) (b t) := by
        intro x hx
        have hx0 : x ∉ tsupport V₀ := fun hm ↦ hx.2 (hV₀_S₁ hm)
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx0] with y hy0
        simp [threeParamVariation_def, hy0]
      have hInt_γ₁ : IntegrableOn (fun x ↦
          (twoMeanCurvature (threeParamVariation X V₀ V₁ V₂ t (a t) (b t)) x - c₀) ^ 2 *
            areaDensity (threeParamVariation X V₀ V₁ V₂ t (a t) (b t)) x) S₁ := by
        refine (hInt_S₁ t ht₁').congr_fun (fun x hx ↦ ?_) hS₁_meas
        exact (helfrichIntegrand_congr_eventuallyEq (hγ_S₁ x hx)).symm
      have hInt_γ₂ : IntegrableOn (fun x ↦
          (twoMeanCurvature (threeParamVariation X V₀ V₁ V₂ t (a t) (b t)) x - c₀) ^ 2 *
            areaDensity (threeParamVariation X V₀ V₁ V₂ t (a t) (b t)) x) S₂ := by
        refine (hInt_S₂ (a t, b t) hq_mem).congr_fun (fun x hx ↦ ?_) hS₂_meas
        exact (helfrichIntegrand_congr_eventuallyEq (hγ_S₂ x hx)).symm
      have hEn_S₁ : helfrichEnergy κ c₀ S₁ (threeParamVariation X V₀ V₁ V₂ t (a t) (b t)) =
          helfrichEnergy κ c₀ S₁ (additiveVariation X V₀ t) := by
        rw [helfrichEnergy_def, helfrichEnergy_def]
        congr 1
        refine setIntegral_congr_fun hS₁_meas fun x hx ↦ ?_
        exact helfrichIntegrand_congr_eventuallyEq (hγ_S₁ x hx)
      have hEn_S₂ : helfrichEnergy κ c₀ S₂ (threeParamVariation X V₀ V₁ V₂ t (a t) (b t)) =
          helfrichEnergy κ c₀ S₂ (threeParamVariation X 0 V₁ V₂ 0 (a t) (b t)) := by
        rw [helfrichEnergy_def, helfrichEnergy_def]
        congr 1
        refine setIntegral_congr_fun hS₂_meas fun x hx ↦ ?_
        exact helfrichIntegrand_congr_eventuallyEq (hγ_S₂ x hx)
      rw [helfrichEnergy_def, ← union_sdiff_cancel hS₁S,
        setIntegral_union disjoint_sdiff_self_right hS₂_meas hInt_γ₁ hInt_γ₂,
        mul_add, ← helfrichEnergy_def, ← helfrichEnergy_def, hEn_S₁, hEn_S₂]
    have hsum := (hD1.add hD2).congr_of_eventuallyEq hsplit_ev
    simpa only [add_zero] using hsum

/-! ### Unconditional rank-two constraint qualification on NOO -/

/-- When `c₀ ≠ 0`, there exist smooth compactly supported normal bumps `V₁, V₂` supported in
`Metric.ball 0 R \ {0}` whose constraint Jacobian matrix `constraintMatrix S X V₁ V₂`
(`\eqref{eq:constraintmatrix}`) is invertible. -/
theorem exists_invertible_constraintMatrix_nooGraphImmersion {c₀ ρB z₀ R : ℝ}
    (hc₀ : c₀ ≠ 0) (hρB : 0 < ρB) (hR : 0 < R)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1)
    {S : Set Plane2} (hS : MeasurableSet S) (hRS : Metric.ball (0 : Plane2) R ⊆ S) :
    let X := nooGraphImmersion c₀ ρB z₀
    ∃ V₁ V₂ : Plane2 → Space3,
      ContDiff ℝ 2 V₁ ∧ HasCompactSupport V₁ ∧
      tsupport V₁ ⊆ Metric.ball (0 : Plane2) R \ {0} ∧
      ContDiff ℝ 2 V₂ ∧ HasCompactSupport V₂ ∧
      tsupport V₂ ⊆ Metric.ball (0 : Plane2) R \ {0} ∧
      (constraintMatrix S X V₁ V₂).det ≠ 0 := by
  intro X
  let U_punc : Set Plane2 := Metric.ball (0 : Plane2) R \ {0}
  have hU_open : IsOpen U_punc := Metric.isOpen_ball.sdiff isClosed_singleton
  have hX4 : ContDiffOn ℝ 4 X U_punc :=
    (contDiffOn_nooGraphImmersion hρB hq 4).mono fun x hx ↦
      ⟨norm_pos_iff.mpr hx.2, by simpa [Metric.mem_ball, dist_zero_right] using hx.1⟩
  have hX3 : ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1) X U_punc := hX4.of_le (by norm_num)
  have hx_ne : ∀ x ∈ U_punc, areaDensity X x ≠ 0 := fun x hx ↦
    nooGraphImmersion_areaDensity_ne_zero hρB hq
      (by simpa [Metric.mem_ball, dist_zero_right] using hx.1)
  have he0_norm : ‖planeBasisVec 0‖ = 1 := by simp [planeBasisVec_def]
  let x₁ : Plane2 := (R / 4) • planeBasisVec 0
  let x₂ : Plane2 := (5 * R / 8) • planeBasisVec 0
  have hx₁_norm : ‖x₁‖ = R / 4 := by
    dsimp only [x₁]; rw [norm_smul, Real.norm_of_nonneg (by positivity), he0_norm, mul_one]
  have hx₂_norm : ‖x₂‖ = 5 * R / 8 := by
    dsimp only [x₂]; rw [norm_smul, Real.norm_of_nonneg (by positivity), he0_norm, mul_one]
  let B₁ : Set Plane2 := Metric.ball x₁ (R / 8)
  let B₂ : Set Plane2 := Metric.ball x₂ (R / 8)
  let K₁ : Set Plane2 := Metric.closedBall x₁ (R / 16)
  let K₂ : Set Plane2 := Metric.closedBall x₂ (R / 16)
  have hB₁_sub : B₁ ⊆ U_punc := fun x hx ↦ by
    have hlt : ‖x - x₁‖ < R / 8 := by simpa [B₁, Metric.mem_ball, dist_eq_norm] using hx
    have hhi : ‖x‖ < 3 * R / 8 := by
      have h := norm_add_le (x - x₁) x₁
      rw [sub_add_cancel] at h
      linarith [hx₁_norm]
    have hlo : R / 8 < ‖x‖ := by
      have h := norm_add_le x (x₁ - x)
      have hneg : ‖x₁ - x‖ = ‖x - x₁‖ := norm_sub_rev x₁ x
      rw [add_sub_cancel] at h
      linarith [hx₁_norm, hneg]
    exact ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith),
      fun h0 ↦ by rw [h0, norm_zero] at hlo; linarith⟩
  have hB₂_sub : B₂ ⊆ U_punc := fun x hx ↦ by
    have hlt : ‖x - x₂‖ < R / 8 := by simpa [B₂, Metric.mem_ball, dist_eq_norm] using hx
    have hhi : ‖x‖ < 3 * R / 4 := by
      have h := norm_add_le (x - x₂) x₂
      rw [sub_add_cancel] at h
      linarith [hx₂_norm]
    have hlo : R / 2 < ‖x‖ := by
      have h := norm_add_le x (x₂ - x)
      have hneg : ‖x₂ - x‖ = ‖x - x₂‖ := norm_sub_rev x₂ x
      rw [add_sub_cancel] at h
      linarith [hx₂_norm, hneg]
    exact ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith),
      fun h0 ↦ by rw [h0, norm_zero] at hlo; linarith⟩
  obtain ⟨χ₁, hχ₁_cd, hχ₁_range, hχ₁_one, hχ₁_supp⟩ :=
    (isCompact_closedBall x₁ (R / 16)).exists_contDiff_cutoff Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by linarith) : K₁ ⊆ B₁)
  obtain ⟨χ₂, hχ₂_cd, hχ₂_range, hχ₂_one, hχ₂_supp⟩ :=
    (isCompact_closedBall x₂ (R / 16)).exists_contDiff_cutoff Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by linarith) : K₂ ⊆ B₂)
  let V₁ : Plane2 → Space3 := fun x ↦ χ₁ x • unitNormal X x
  let V₂ : Plane2 → Space3 := fun x ↦ χ₂ x • unitNormal X x
  have hV₁_cd : ContDiff ℝ 2 V₁ :=
    contDiff_normalVec hU_open hX3 hx_ne (hχ₁_cd.of_le (by norm_num))
      (hχ₁_supp.2.trans hB₁_sub)
  have hV₂_cd : ContDiff ℝ 2 V₂ :=
    contDiff_normalVec hU_open hX3 hx_ne (hχ₂_cd.of_le (by norm_num))
      (hχ₂_supp.2.trans hB₂_sub)
  have hcV₁ : HasCompactSupport V₁ := hasCompactSupport_normalVec hχ₁_supp.1
  have hcV₂ : HasCompactSupport V₂ := hasCompactSupport_normalVec hχ₂_supp.1
  have hsuppV₁ : tsupport V₁ ⊆ U_punc :=
    (tsupport_normalVec_subset X χ₁).trans (hχ₁_supp.2.trans hB₁_sub)
  have hsuppV₂ : tsupport V₂ ⊆ U_punc :=
    (tsupport_normalVec_subset X χ₂).trans (hχ₂_supp.2.trans hB₂_sub)
  let I : (Plane2 → ℝ) → ℝ := fun χ ↦ ∫ x in S, χ x * areaDensity X x
  let A : (Plane2 → ℝ) → ℝ := fun χ ↦ ∫ x in S, meanCurvature X x * χ x * areaDensity X x
  have hχ_prop : ∀ (χ : Plane2 → ℝ) (B : Set Plane2) (x₀ : Plane2),
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ B → B ⊆ U_punc →
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
      (∀ x ∈ Metric.ball x₀ (R / 16), χ x = 1) →
      (∫ x in S, inner ℝ (χ x • unitNormal X x) (unitNormal X x) * areaDensity X x) = I χ ∧
      (∫ x in S, meanCurvature X x * inner ℝ (χ x • unitNormal X x) (unitNormal X x) *
        areaDensity X x) = A χ ∧
      IntegrableOn (fun x ↦ χ x * areaDensity X x) S ∧
      IntegrableOn (fun x ↦ meanCurvature X x * χ x * areaDensity X x) S ∧
      0 < I χ := by
    intro χ B x₀ hχ_cd hcχ hsuppχ hBU hχ_r hχ_ball
    have hV_tsupp : tsupport χ ⊆ U_punc := hsuppχ.trans hBU
    have heq_I : ∀ x, inner ℝ (χ x • unitNormal X x) (unitNormal X x) * areaDensity X x =
        χ x * areaDensity X x := fun x ↦ by
      by_cases hxU : x ∈ U_punc
      · rw [real_inner_smul_left, unitNormal_inner_self (hx_ne x hxU), mul_one]
      · have hnot : x ∉ tsupport χ := fun hm ↦ hxU (hV_tsupp hm)
        simp [image_eq_zero_of_notMem_tsupport hnot]
    have heq_A : ∀ x, meanCurvature X x *
        inner ℝ (χ x • unitNormal X x) (unitNormal X x) * areaDensity X x =
        meanCurvature X x * χ x * areaDensity X x := fun x ↦ by
      rw [mul_assoc (meanCurvature X x), heq_I, mul_assoc]
    have hX2_sum : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) X U_punc := by
      exact hX4.of_le (by norm_num)
    have hρ_cont : ContinuousOn (areaDensity X) U_punc :=
      (contDiffOn_areaDensity hU_open hX2_sum hx_ne).continuousOn
    have hH_cont : ContinuousOn (meanCurvature X) U_punc := by
      rw [show meanCurvature X = fun x ↦ twoMeanCurvature X x / 2 from
        funext fun x ↦ meanCurvature_def X x]
      exact (continuousOn_twoMeanCurvature hU_open (hX4.of_le (by norm_num)) hx_ne).div_const 2
    have hI_cont : ContinuousOn (fun x ↦ χ x * areaDensity X x) U_punc :=
      hχ_cd.continuous.continuousOn.mul hρ_cont
    have hA_cont : ContinuousOn (fun x ↦ meanCurvature X x * χ x * areaDensity X x) U_punc :=
      (hH_cont.mul hχ_cd.continuous.continuousOn).mul hρ_cont
    have hKS : tsupport χ ⊆ S := hV_tsupp.trans (sdiff_subset.trans hRS)
    have hK_cpct : IsCompact (tsupport χ) := hcχ.isCompact
    have hI_int_K : IntegrableOn (fun x ↦ χ x * areaDensity X x) (tsupport χ) :=
      (hI_cont.mono hV_tsupp).integrableOn_compact hK_cpct
    have hI_int : IntegrableOn (fun x ↦ χ x * areaDensity X x) S := by
      have hc : IntegrableOn (fun x ↦ χ x * areaDensity X x) (tsupport χ)ᶜ :=
        integrableOn_zero.congr_fun
          (fun x hx ↦ (by simp [image_eq_zero_of_notMem_tsupport hx] :
            0 = χ x * areaDensity X x))
          (isClosed_tsupport χ).isOpen_compl.measurableSet
      have huniv : IntegrableOn (fun x ↦ χ x * areaDensity X x) univ := by
        rw [← union_compl_self (tsupport χ)]
        exact hI_int_K.union hc
      exact (integrableOn_univ.mp huniv).integrableOn
    have hA_int_K :
        IntegrableOn (fun x ↦ meanCurvature X x * χ x * areaDensity X x) (tsupport χ) :=
      (hA_cont.mono hV_tsupp).integrableOn_compact hK_cpct
    have hA_int : IntegrableOn (fun x ↦ meanCurvature X x * χ x * areaDensity X x) S := by
      have hc :
          IntegrableOn (fun x ↦ meanCurvature X x * χ x * areaDensity X x) (tsupport χ)ᶜ :=
        integrableOn_zero.congr_fun
          (fun x hx ↦ (by simp [image_eq_zero_of_notMem_tsupport hx] :
            0 = meanCurvature X x * χ x * areaDensity X x))
          (isClosed_tsupport χ).isOpen_compl.measurableSet
      have huniv :
          IntegrableOn (fun x ↦ meanCurvature X x * χ x * areaDensity X x) univ := by
        rw [← union_compl_self (tsupport χ)]
        exact hA_int_K.union hc
      exact (integrableOn_univ.mp huniv).integrableOn
    have hI_pos : 0 < I χ := by
      let B₀ : Set Plane2 := Metric.ball x₀ (R / 16)
      have hB₀_sub : B₀ ⊆ tsupport χ := fun x hx ↦
        subset_closure (show χ x ≠ 0 by rw [hχ_ball x hx]; exact one_ne_zero)
      have hIS : I χ = ∫ x in tsupport χ, χ x * areaDensity X x := by
        dsimp only [I]
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hKS ?_
        intro x hx
        simp [image_eq_zero_of_notMem_tsupport hx.2]
      have hvol_pos : 0 < ∫ _x in B₀, (1 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
        have hpos : 0 < volume B₀ := Metric.measure_ball_pos volume x₀ (by positivity)
        exact ENNReal.toReal_pos hpos.ne' measure_ball_lt_top.ne
      have hle_B₀ : (∫ _x in B₀, (1 : ℝ)) ≤ ∫ x in B₀, χ x * areaDensity X x := by
        refine setIntegral_mono_on (integrableOn_const (C := (1 : ℝ))
            measure_ball_lt_top.ne) (hI_int_K.mono_set hB₀_sub) measurableSet_ball ?_
        intro x hx
        have hxU := hV_tsupp (hB₀_sub hx)
        have hxp : 0 < ‖x‖ ∧ ‖x‖ < R :=
          ⟨norm_pos_iff.mpr hxU.2, by simpa [Metric.mem_ball, dist_zero_right] using hxU.1⟩
        have hcos_pos : 0 < nooCosPsi c₀ ρB ‖x‖ :=
          nooCosPsi_pos_of_abs_lt_one (hq ‖x‖ hxp)
        have hcos_le1 : nooCosPsi c₀ ρB ‖x‖ ≤ 1 := by
          rw [nooCosPsi_def]
          exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (nooQ c₀ ρB ‖x‖)])
        rw [hχ_ball x hx, one_mul, nooGraphImmersion_areaDensity_eq hρB hq hxp]
        exact (one_le_div hcos_pos).mpr hcos_le1
      have hle_K :
          (∫ x in B₀, χ x * areaDensity X x) ≤ ∫ x in tsupport χ, χ x * areaDensity X x := by
        refine setIntegral_mono_set hI_int_K (ae_of_all _ fun x ↦ ?_)
          (ae_of_all _ fun _ hx ↦ hB₀_sub hx)
        exact mul_nonneg (hχ_r x).1 (by rw [areaDensity_def]; exact norm_nonneg _)
      rw [hIS]
      exact hvol_pos.trans_le (hle_B₀.trans hle_K)
    refine ⟨?_, ?_, hI_int, hA_int, hI_pos⟩
    · simp_rw [heq_I]; rfl
    · simp_rw [heq_A]; rfl
  have hχ₁_ball : ∀ x ∈ Metric.ball x₁ (R / 16), χ₁ x = 1 := fun x hx ↦
    interior_subset (hχ₁_one (Metric.ball_subset_closedBall hx))
  have hχ₂_ball : ∀ x ∈ Metric.ball x₂ (R / 16), χ₂ x = 1 := fun x hx ↦
    interior_subset (hχ₂_one (Metric.ball_subset_closedBall hx))
  obtain ⟨hI₁_eq, hA₁_eq, hI₁_int, hA₁_int, hI₁_pos⟩ := hχ_prop χ₁ B₁ x₁ hχ₁_cd hχ₁_supp.1
    hχ₁_supp.2 hB₁_sub (fun x ↦ hχ₁_range ⟨x, rfl⟩) hχ₁_ball
  obtain ⟨hI₂_eq, hA₂_eq, hI₂_int, hA₂_int, hI₂_pos⟩ := hχ_prop χ₂ B₂ x₂ hχ₂_cd hχ₂_supp.1
    hχ₂_supp.2 hB₂_sub (fun x ↦ hχ₂_range ⟨x, rfl⟩) hχ₂_ball
  have hdet_eq : (constraintMatrix S X V₁ V₂).det = 2 * (A χ₂ * I χ₁ - A χ₁ * I χ₂) := by
    rw [Matrix.det_fin_two]
    simp only [constraintMatrix_def, V₁, V₂, hI₁_eq, hA₁_eq, hI₂_eq, hA₂_eq]
    simp
    ring
  have hH_eq : ∀ x ∈ U_punc, meanCurvature X x = c₀ * nooLog ρB ‖x‖ + c₀ / 2 := by
    intro x hx
    have hxp : 0 < ‖x‖ ∧ ‖x‖ < R :=
      ⟨norm_pos_iff.mpr hx.2, by simpa [Metric.mem_ball, dist_zero_right] using hx.1⟩
    rw [meanCurvature_def, nooGraphImmersion_twoMeanCurvature_eq hρB hq hxp]
    ring
  have hlog_lt : nooLog ρB (3 * R / 8) < nooLog ρB (R / 2) := by
    rw [nooLog_def, nooLog_def]
    exact Real.log_lt_log (div_pos (by positivity) hρB)
      (div_lt_div_of_pos_right (by linarith) hρB)
  have hB₁_norm_lt : ∀ x ∈ B₁, 0 < ‖x‖ ∧ ‖x‖ < 3 * R / 8 := fun x hx ↦ by
    have hlt : ‖x - x₁‖ < R / 8 := by simpa [B₁, Metric.mem_ball, dist_eq_norm] using hx
    have hhi : ‖x‖ < 3 * R / 8 := by
      have h := norm_add_le (x - x₁) x₁
      rw [sub_add_cancel] at h
      linarith [hx₁_norm]
    exact ⟨norm_pos_iff.mpr (hB₁_sub hx).2, hhi⟩
  have hB₂_norm_gt : ∀ x ∈ B₂, R / 2 < ‖x‖ := fun x hx ↦ by
    have hlt : ‖x - x₂‖ < R / 8 := by simpa [B₂, Metric.mem_ball, dist_eq_norm] using hx
    have h := norm_add_le x (x₂ - x)
    have hneg : ‖x₂ - x‖ = ‖x - x₂‖ := norm_sub_rev x₂ x
    rw [add_sub_cancel] at h
    linarith [hx₂_norm, hneg]
  have hAK₁ : A χ₁ = ∫ x in tsupport χ₁, meanCurvature X x * χ₁ x * areaDensity X x := by
    dsimp only [A]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS
      ((hχ₁_supp.2.trans hB₁_sub).trans (sdiff_subset.trans hRS)) ?_
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx.2]
  have hIK₁ : I χ₁ = ∫ x in tsupport χ₁, χ₁ x * areaDensity X x := by
    dsimp only [I]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS
      ((hχ₁_supp.2.trans hB₁_sub).trans (sdiff_subset.trans hRS)) ?_
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx.2]
  have hAK₂ : A χ₂ = ∫ x in tsupport χ₂, meanCurvature X x * χ₂ x * areaDensity X x := by
    dsimp only [A]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS
      ((hχ₂_supp.2.trans hB₂_sub).trans (sdiff_subset.trans hRS)) ?_
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx.2]
  have hIK₂ : I χ₂ = ∫ x in tsupport χ₂, χ₂ x * areaDensity X x := by
    dsimp only [I]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS
      ((hχ₂_supp.2.trans hB₂_sub).trans (sdiff_subset.trans hRS)) ?_
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx.2]
  have hI_K₁_int : IntegrableOn (fun x ↦ χ₁ x * areaDensity X x) (tsupport χ₁) :=
    hI₁_int.mono_set ((hχ₁_supp.2.trans hB₁_sub).trans (sdiff_subset.trans hRS))
  have hA_K₁_int :
      IntegrableOn (fun x ↦ meanCurvature X x * χ₁ x * areaDensity X x) (tsupport χ₁) :=
    hA₁_int.mono_set ((hχ₁_supp.2.trans hB₁_sub).trans (sdiff_subset.trans hRS))
  have hI_K₂_int : IntegrableOn (fun x ↦ χ₂ x * areaDensity X x) (tsupport χ₂) :=
    hI₂_int.mono_set ((hχ₂_supp.2.trans hB₂_sub).trans (sdiff_subset.trans hRS))
  have hA_K₂_int :
      IntegrableOn (fun x ↦ meanCurvature X x * χ₂ x * areaDensity X x) (tsupport χ₂) :=
    hA₂_int.mono_set ((hχ₂_supp.2.trans hB₂_sub).trans (sdiff_subset.trans hRS))
  let m₁ : ℝ := c₀ * nooLog ρB (3 * R / 8) + c₀ / 2
  let m₂ : ℝ := c₀ * nooLog ρB (R / 2) + c₀ / 2
  have hdet_ne : (constraintMatrix S X V₁ V₂).det ≠ 0 := by
    rw [hdet_eq]
    rcases lt_or_gt_of_ne hc₀ with hc₀_neg | hc₀_pos
    · have hm_lt : m₂ < m₁ := by
        dsimp only [m₁, m₂]
        nlinarith [hlog_lt, hc₀_neg]
      have h1 : m₁ * I χ₁ ≤ A χ₁ := by
        rw [hAK₁, hIK₁, ← integral_const_mul]
        refine setIntegral_mono_on (hI_K₁_int.const_mul m₁) hA_K₁_int
          (isClosed_tsupport χ₁).measurableSet fun x hx ↦ ?_
        have hxB₁ := hχ₁_supp.2 hx
        obtain ⟨hx0, hxh⟩ := hB₁_norm_lt x hxB₁
        have hlogx : nooLog ρB ‖x‖ ≤ nooLog ρB (3 * R / 8) := by
          rw [nooLog_def, nooLog_def]
          exact Real.log_le_log (div_pos hx0 hρB) (div_le_div_of_nonneg_right hxh.le hρB.le)
        have hHx : m₁ ≤ meanCurvature X x := by
          rw [hH_eq x (hB₁_sub hxB₁)]
          dsimp only [m₁]
          nlinarith
        have hnn : 0 ≤ χ₁ x * areaDensity X x :=
          mul_nonneg (hχ₁_range ⟨x, rfl⟩).1 (by rw [areaDensity_def]; exact norm_nonneg _)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hHx hnn
      have h2 : A χ₂ ≤ m₂ * I χ₂ := by
        rw [hAK₂, hIK₂, ← integral_const_mul]
        refine setIntegral_mono_on hA_K₂_int (hI_K₂_int.const_mul m₂)
          (isClosed_tsupport χ₂).measurableSet fun x hx ↦ ?_
        have hxB₂ := hχ₂_supp.2 hx
        have hxl := hB₂_norm_gt x hxB₂
        have hlogx : nooLog ρB (R / 2) ≤ nooLog ρB ‖x‖ := by
          rw [nooLog_def, nooLog_def]
          exact Real.log_le_log (div_pos (by positivity) hρB)
            (div_le_div_of_nonneg_right hxl.le hρB.le)
        have hHx : meanCurvature X x ≤ m₂ := by
          rw [hH_eq x (hB₂_sub hxB₂)]
          dsimp only [m₂]
          nlinarith
        have hnn : 0 ≤ χ₂ x * areaDensity X x :=
          mul_nonneg (hχ₂_range ⟨x, rfl⟩).1 (by rw [areaDensity_def]; exact norm_nonneg _)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hHx hnn
      have h_ineq : A χ₂ * I χ₁ < A χ₁ * I χ₂ := by
        have ha : A χ₂ * I χ₁ ≤ m₂ * I χ₂ * I χ₁ :=
          mul_le_mul_of_nonneg_right h2 hI₁_pos.le
        have hb : m₂ * (I χ₁ * I χ₂) < m₁ * (I χ₁ * I χ₂) :=
          mul_lt_mul_of_pos_right hm_lt (mul_pos hI₁_pos hI₂_pos)
        have hc : m₁ * I χ₁ * I χ₂ ≤ A χ₁ * I χ₂ :=
          mul_le_mul_of_nonneg_right h1 hI₂_pos.le
        linarith
      linarith
    · have hm_lt : m₁ < m₂ := by
        dsimp only [m₁, m₂]
        nlinarith [hlog_lt, hc₀_pos]
      have h1 : A χ₁ ≤ m₁ * I χ₁ := by
        rw [hAK₁, hIK₁, ← integral_const_mul]
        refine setIntegral_mono_on hA_K₁_int (hI_K₁_int.const_mul m₁)
          (isClosed_tsupport χ₁).measurableSet fun x hx ↦ ?_
        have hxB₁ := hχ₁_supp.2 hx
        obtain ⟨hx0, hxh⟩ := hB₁_norm_lt x hxB₁
        have hlogx : nooLog ρB ‖x‖ ≤ nooLog ρB (3 * R / 8) := by
          rw [nooLog_def, nooLog_def]
          exact Real.log_le_log (div_pos hx0 hρB) (div_le_div_of_nonneg_right hxh.le hρB.le)
        have hHx : meanCurvature X x ≤ m₁ := by
          rw [hH_eq x (hB₁_sub hxB₁)]
          dsimp only [m₁]
          nlinarith
        have hnn : 0 ≤ χ₁ x * areaDensity X x :=
          mul_nonneg (hχ₁_range ⟨x, rfl⟩).1 (by rw [areaDensity_def]; exact norm_nonneg _)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hHx hnn
      have h2 : m₂ * I χ₂ ≤ A χ₂ := by
        rw [hAK₂, hIK₂, ← integral_const_mul]
        refine setIntegral_mono_on (hI_K₂_int.const_mul m₂) hA_K₂_int
          (isClosed_tsupport χ₂).measurableSet fun x hx ↦ ?_
        have hxB₂ := hχ₂_supp.2 hx
        have hxl := hB₂_norm_gt x hxB₂
        have hlogx : nooLog ρB (R / 2) ≤ nooLog ρB ‖x‖ := by
          rw [nooLog_def, nooLog_def]
          exact Real.log_le_log (div_pos (by positivity) hρB)
            (div_le_div_of_nonneg_right hxl.le hρB.le)
        have hHx : m₂ ≤ meanCurvature X x := by
          rw [hH_eq x (hB₂_sub hxB₂)]
          dsimp only [m₂]
          nlinarith
        have hnn : 0 ≤ χ₂ x * areaDensity X x :=
          mul_nonneg (hχ₂_range ⟨x, rfl⟩).1 (by rw [areaDensity_def]; exact norm_nonneg _)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hHx hnn
      have h_ineq : A χ₁ * I χ₂ < A χ₂ * I χ₁ := by
        have ha : A χ₁ * I χ₂ ≤ m₁ * I χ₁ * I χ₂ :=
          mul_le_mul_of_nonneg_right h1 hI₂_pos.le
        have hb : m₁ * (I χ₁ * I χ₂) < m₂ * (I χ₁ * I χ₂) :=
          mul_lt_mul_of_pos_right hm_lt (mul_pos hI₁_pos hI₂_pos)
        have hc : m₂ * I χ₂ * I χ₁ ≤ A χ₂ * I χ₁ :=
          mul_le_mul_of_nonneg_right h2 hI₁_pos.le
        linarith
      linarith
  exact ⟨V₁, V₂, hV₁_cd, hcV₁, hsuppV₁, hV₂_cd, hcV₂, hsuppV₂, hdet_ne⟩

/-- Unconditional constrained variation detection of the Canham--Helfrich residue when `c₀ ≠ 0`
(Lemma 2.2 combined with rank-two verification on NOO): there exist smooth compactly supported
`V₀, V₁, V₂`, `C¹` implicit multiplier curves `a(t), b(t)`, and an initial velocity `Vinit` such
that `γ(t) = X + t V₀ + a(t) V₁ + b(t) V₂` stays in `W^{2,p}` as a nondegenerate immersion near
`0`, preserves `surfaceArea S` and `orientedVolume S` identically for small `|t| < δ`, has normal
component `1` at `0`, and satisfies `(d/dt)|_{t=0} F_CH[γ(t)] = 4π κ c₀`. -/
theorem exists_constrained_rank_two_nooGraphImmersion {κ c₀ ρB z₀ R : ℝ}
    (hc₀ : c₀ ≠ 0) (hρB : 0 < ρB) (hR : 0 < R)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1)
    {S : Set Plane2} (hS : MeasurableSet S) (hRS : Metric.ball (0 : Plane2) R ⊆ S)
    (hIntCH : IntegrableOn (fun x ↦
      (twoMeanCurvature (nooGraphImmersion c₀ ρB z₀) x - c₀) ^ 2 *
        areaDensity (nooGraphImmersion c₀ ρB z₀) x) S)
    (hIntA : IntegrableOn (areaDensity (nooGraphImmersion c₀ ρB z₀)) S)
    (hIntV : IntegrableOn (fun x ↦
      inner ℝ (nooGraphImmersion c₀ ρB z₀ x)
        (space3Cross (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 0))
          (fderiv ℝ (nooGraphImmersion c₀ ρB z₀) x (planeBasisVec 1)))) S) :
    let X := nooGraphImmersion c₀ ρB z₀
    ∃ (V₀ V₁ V₂ : Plane2 → Space3) (a b : ℝ → ℝ) (Vinit : Plane2 → Space3),
      ContDiff ℝ ∞ V₀ ∧ HasCompactSupport V₀ ∧ tsupport V₀ ⊆ Metric.ball (0 : Plane2) R ∧
      ContDiff ℝ 2 V₁ ∧ HasCompactSupport V₁ ∧
      tsupport V₁ ⊆ Metric.ball (0 : Plane2) R \ {0} ∧
      ContDiff ℝ 2 V₂ ∧ HasCompactSupport V₂ ∧
      tsupport V₂ ⊆ Metric.ball (0 : Plane2) R \ {0} ∧
      (constraintMatrix S X V₁ V₂).det ≠ 0 ∧
      Disjoint (tsupport V₀) (tsupport V₁ ∪ tsupport V₂) ∧
      a 0 = 0 ∧ b 0 = 0 ∧ DifferentiableAt ℝ a 0 ∧ DifferentiableAt ℝ b 0 ∧
      Vinit = (fun x ↦ V₀ x + deriv a 0 • V₁ x + deriv b 0 • V₂ x) ∧
      ContDiff ℝ 2 Vinit ∧ HasCompactSupport Vinit ∧
      tsupport Vinit ⊆ Metric.ball (0 : Plane2) R ∧
      (∀ x : Plane2, HasDerivAt (fun t ↦ threeParamVariation X V₀ V₁ V₂ t (a t) (b t) x)
        (Vinit x) 0) ∧
      inner ℝ (Vinit 0) (unitNormal X 0) = 1 ∧
      (∃ δ > 0, ∀ t ∈ Ioo (-δ) δ,
        surfaceArea S (threeParamVariation X V₀ V₁ V₂ t (a t) (b t)) = surfaceArea S X ∧
        orientedVolume S (threeParamVariation X V₀ V₁ V₂ t (a t) (b t)) = orientedVolume S X) ∧
      (∀ r₀ : ℝ, 0 < r₀ → r₀ < R →
        ∃ δ > 0, ∀ t ∈ Ioo (-δ) δ, ∀ x ∈ Metric.closedBall (0 : Plane2) r₀,
          0 < areaDensity (threeParamVariation X V₀ V₁ V₂ t (a t) (b t)) x) ∧
      (∀ (r₀ : ℝ), 0 < r₀ → r₀ < R →
        ∀ (Ω : Opens Plane2), (Ω : Set Plane2) ⊆ Metric.ball (0 : Plane2) r₀ →
        ∀ (p : ℝ≥0), 1 ≤ p → [Fact (1 ≤ (p : ℝ≥0∞))] → ∀ (t : ℝ) (k : Fin 3),
          ∃ U : TauCeti.Wkp volume Ω (p : ℝ≥0∞) 2,
            TauCeti.Wkp.value 2 U =ᵐ[volume.restrict Ω]
              fun x ↦ threeParamVariation X V₀ V₁ V₂ t (a t) (b t) x k) ∧
      HasDerivAt
        (fun t ↦ helfrichEnergy κ c₀ S (threeParamVariation X V₀ V₁ V₂ t (a t) (b t)))
        (4 * Real.pi * κ * c₀) 0 := by
  intro X
  obtain ⟨V₁, V₂, hV₁, hcV₁, hsuppV₁, hV₂, hcV₂, hsuppV₂, hM⟩ :=
    exists_invertible_constraintMatrix_nooGraphImmersion (z₀ := z₀) hc₀ hρB hR hq hS hRS
  obtain ⟨V₀, a, b, Vinit, hV₀, hcV₀, hsuppV₀, hdisj, ha0, hb0, ha_d, hb_d, hVi, hVi_cd,
      hcVi, hsuppVi, hγ_d, hinner, hconstr, hdens, hwkp, hF⟩ :=
    constrained_variation_residue_detection (κ := κ) hρB hR hq hS hRS hIntCH hIntA hIntV
      hV₁ hcV₁ hsuppV₁ hV₂ hcV₂ hsuppV₂ hM
  exact ⟨V₀, V₁, V₂, a, b, Vinit, hV₀, hcV₀, hsuppV₀, hV₁, hcV₁, hsuppV₁, hV₂, hcV₂, hsuppV₂,
    hM, hdisj, ha0, hb0, ha_d, hb_d, hVi, hVi_cd, hcVi, hsuppVi, hγ_d, hinner, hconstr, hdens,
    hwkp, hF⟩

end Papers.arxiv_2609_28278
