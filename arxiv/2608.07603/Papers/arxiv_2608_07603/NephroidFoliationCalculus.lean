module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Yakovlev, "Mathematical
   Billiards", arXiv:2608.07603, https://arxiv.org/abs/2608.07603. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_07603/README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2608_07603.NephroidFoliation

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2608_07603.CausticCurve
import TauCeti.Analysis.Analytic.Inverse

/-!
# Analyticity, Jacobian Positivity, and Smooth Inverse for the Nephroid Foliation

Formalizes the differential calculus and analytic inverse theorem for the tangent-intersection
foliation `nephroidTangentPoint : nephroidUpperDomain → nephroidExteriorUpper` in Grigoriy
Yakovlev, *"Mathematical Billiards"* (`arXiv:2608.07603`, lines 126–177 and 212–255):

- Real-analyticity `analyticOnNhd_nephroidTangentPoint` and `C^∞` smoothness
  `contDiffOn_nephroidTangentPoint` on `nephroidUpperDomain`.
- Explicit partial derivatives and invertible Fréchet differential
  `hasFDerivAt_nephroidTangentPoint`, together with the positive Jacobian formula
  `jacobian_nephroidTangentPoint_pos`.
- Real-analyticity `analyticOnNhd_nephroidUpperInv` via the analytic inverse function theorem
  `AnalyticAt.exists_openPartialHomeomorph` and immediate `C^∞` smoothness
  `contDiffOn_nephroidUpperInv` on `nephroidExteriorUpper`.

## Main declarations

- `Papers.arxiv_2608_07603.analyticOnNhd_nephroidTangentPoint`,
  `Papers.arxiv_2608_07603.contDiffOn_nephroidTangentPoint`,
  `Papers.arxiv_2608_07603.hasDerivAt_nephroidUnitTangent`,
  `Papers.arxiv_2608_07603.hasFDerivAt_nephroidTangentPoint`,
  `Papers.arxiv_2608_07603.jacobian_nephroidTangentPoint_pos`,
  `Papers.arxiv_2608_07603.analyticOnNhd_nephroidUpperInv`,
  `Papers.arxiv_2608_07603.contDiffOn_nephroidUpperInv`.

## Source correspondence

Formalizes the smoothness, Jacobian, and inverse regularity of the nephroid foliation in
`main.tex`, lines 126–177 and 212–255.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_07603

open Filter Set Topology
open scoped ContDiff

/-! ### 2. Smoothness, Jacobian positivity, and inverse analyticity -/

section SmoothnessAndJacobian

private lemma nephroidTangentPoint_tangent_evals {t₁ t₂ : ℝ}
    (hsin : Real.sin (2 * (t₁ - t₂)) ≠ 0) :
    (nephroidTangentX t₁ t₂ * Real.sin (2 * t₁) +
        nephroidTangentY t₁ t₂ * Real.cos (2 * t₁) = (4 / 3) * Real.cos t₁) ∧
      (nephroidTangentX t₁ t₂ * Real.sin (2 * t₂) +
        nephroidTangentY t₁ t₂ * Real.cos (2 * t₂) = (4 / 3) * Real.cos t₂) := by
  obtain ⟨hu1, hu2⟩ := nephroidTangentPoint_eq_add_unitTangent' hsin
  refine ⟨?_, ?_⟩
  · have hx := congrArg Prod.fst hu1
    have hy := congrArg Prod.snd hu1
    simp only [nephroidTangentPoint_fst, nephroidTangentPoint_snd, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, nephroidUnitTangent_fst,
      nephroidUnitTangent_snd] at hx hy
    rw [hx, hy]; linear_combination nephroidParam_tangent_eval t₁
  · have hx := congrArg Prod.fst hu2
    have hy := congrArg Prod.snd hu2
    simp only [nephroidTangentPoint_fst, nephroidTangentPoint_snd, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, nephroidUnitTangent_fst,
      nephroidUnitTangent_snd] at hx hy
    rw [hx, hy]; linear_combination nephroidParam_tangent_eval t₂

private lemma nephroidTangentX_eq {t₁ t₂ : ℝ} (hsin : Real.sin (2 * (t₁ - t₂)) ≠ 0) :
    nephroidTangentX t₁ t₂ =
      (4 / 3) * (Real.cos t₁ * Real.cos (2 * t₂) - Real.cos t₂ * Real.cos (2 * t₁)) /
        Real.sin (2 * (t₁ - t₂)) := by
  obtain ⟨h1, h2⟩ := nephroidTangentPoint_tangent_evals hsin
  have hdet : Real.sin (2 * t₁) * Real.cos (2 * t₂) - Real.cos (2 * t₁) * Real.sin (2 * t₂) =
      Real.sin (2 * (t₁ - t₂)) := by
    rw [show 2 * (t₁ - t₂) = 2 * t₁ - 2 * t₂ by ring, Real.sin_sub]
  refine eq_div_of_mul_eq hsin ?_
  linear_combination Real.cos (2 * t₂) * h1 - Real.cos (2 * t₁) * h2 -
    nephroidTangentX t₁ t₂ * hdet

private lemma nephroidTangentY_eq {t₁ t₂ : ℝ} (hsin : Real.sin (2 * (t₁ - t₂)) ≠ 0) :
    nephroidTangentY t₁ t₂ =
      (4 / 3) * (Real.sin (2 * t₁) * Real.cos t₂ - Real.sin (2 * t₂) * Real.cos t₁) /
        Real.sin (2 * (t₁ - t₂)) := by
  obtain ⟨h1, h2⟩ := nephroidTangentPoint_tangent_evals hsin
  have hdet : Real.sin (2 * t₁) * Real.cos (2 * t₂) - Real.cos (2 * t₁) * Real.sin (2 * t₂) =
      Real.sin (2 * (t₁ - t₂)) := by
    rw [show 2 * (t₁ - t₂) = 2 * t₁ - 2 * t₂ by ring, Real.sin_sub]
  refine eq_div_of_mul_eq hsin ?_
  linear_combination -Real.sin (2 * t₂) * h1 + Real.sin (2 * t₁) * h2 -
    nephroidTangentY t₁ t₂ * hdet

/-- Real-analyticity of `nephroidTangentPoint` on `nephroidUpperDomain`. -/
theorem analyticOnNhd_nephroidTangentPoint :
    AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ nephroidTangentPoint q.1 q.2) nephroidUpperDomain := by
  intro q hq
  have hp1 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ p.1) q := analyticAt_fst
  have hp2 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ p.2) q := analyticAt_snd
  have hc1 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ Real.cos p.1) q := Real.analyticAt_cos.comp hp1
  have hc2 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ Real.cos p.2) q := Real.analyticAt_cos.comp hp2
  have hs1 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ Real.sin p.1) q := Real.analyticAt_sin.comp hp1
  have hs2 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ Real.sin p.2) q := Real.analyticAt_sin.comp hp2
  have hc21 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ Real.cos (2 * p.1)) q :=
    Real.analyticAt_cos.comp (analyticAt_const.mul hp1)
  have hc22 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ Real.cos (2 * p.2)) q :=
    Real.analyticAt_cos.comp (analyticAt_const.mul hp2)
  have hs21 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ Real.sin (2 * p.1)) q :=
    Real.analyticAt_sin.comp (analyticAt_const.mul hp1)
  have hs22 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ Real.sin (2 * p.2)) q :=
    Real.analyticAt_sin.comp (analyticAt_const.mul hp2)
  have hden : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ Real.sin (2 * (p.1 - p.2))) q :=
    Real.analyticAt_sin.comp (analyticAt_const.mul (hp1.sub hp2))
  have hsin_ne : Real.sin (2 * (q.1 - q.2)) ≠ 0 :=
    sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hq
  have hfx_an : AnalyticAt ℝ (fun p : ℝ × ℝ ↦
      (4 / 3) * (Real.cos p.1 * Real.cos (2 * p.2) - Real.cos p.2 * Real.cos (2 * p.1)) /
        Real.sin (2 * (p.1 - p.2))) q :=
    (analyticAt_const.mul ((hc1.mul hc22).sub (hc2.mul hc21))).div hden hsin_ne
  have hfy_an : AnalyticAt ℝ (fun p : ℝ × ℝ ↦
      (4 / 3) * (Real.sin (2 * p.1) * Real.cos p.2 - Real.sin (2 * p.2) * Real.cos p.1) /
        Real.sin (2 * (p.1 - p.2))) q :=
    (analyticAt_const.mul ((hs21.mul hc2).sub (hs22.mul hc1))).div hden hsin_ne
  have hev : (fun p : ℝ × ℝ ↦
      ((4 / 3) * (Real.cos p.1 * Real.cos (2 * p.2) - Real.cos p.2 * Real.cos (2 * p.1)) /
          Real.sin (2 * (p.1 - p.2)),
        (4 / 3) * (Real.sin (2 * p.1) * Real.cos p.2 - Real.sin (2 * p.2) * Real.cos p.1) /
          Real.sin (2 * (p.1 - p.2)))) =ᶠ[𝓝 q]
      (fun p : ℝ × ℝ ↦ nephroidTangentPoint p.1 p.2) := by
    filter_upwards [isOpen_nephroidUpperDomain.mem_nhds hq] with p hp
    have hps := sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hp
    ext <;> [rw [nephroidTangentPoint_fst, nephroidTangentX_eq hps];
      rw [nephroidTangentPoint_snd, nephroidTangentY_eq hps]]
  exact (hfx_an.prod hfy_an).congr hev

/-- Smoothness (`C^∞`) of `nephroidTangentPoint` on `nephroidUpperDomain`. -/
theorem contDiffOn_nephroidTangentPoint :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ nephroidTangentPoint q.1 q.2) nephroidUpperDomain :=
  analyticOnNhd_nephroidTangentPoint.contDiffOn isOpen_nephroidUpperDomain.uniqueDiffOn

/-- Derivative of `nephroidUnitTangent` at `t`. -/
lemma hasDerivAt_nephroidUnitTangent (t : ℝ) :
    HasDerivAt nephroidUnitTangent (-2 * Real.sin (2 * t), -2 * Real.cos (2 * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t :=
    (Real.hasDerivAt_cos (2 * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul 2)
  have h2 : HasDerivAt (fun s : ℝ ↦ -Real.sin (2 * s)) (-(Real.cos (2 * t) * 2)) t :=
    ((Real.hasDerivAt_sin (2 * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul 2)).neg
  exact ((hasDerivAt_prodMk h1 h2).congr_deriv
    (Prod.ext (by ring) (by ring))).congr_of_eventuallyEq
    (Eventually.of_forall nephroidUnitTangent_def)

private lemma nephroidTangentPoint_partial_derivs {t₁ t₂ : ℝ}
    (hq : (t₁, t₂) ∈ nephroidUpperDomain) :
    let sinΔ := Real.sin (2 * (t₂ - t₁))
    let v₁ := (2 * nephroidSignedSeg₁ t₁ t₂ / sinΔ) • nephroidUnitTangent t₂
    let v₂ := (2 * nephroidSignedSeg₂ t₁ t₂ / sinΔ) • nephroidUnitTangent t₁
    HasDerivAt (fun s ↦ nephroidTangentPoint s t₂) v₁ t₁ ∧
      HasDerivAt (fun s ↦ nephroidTangentPoint t₁ s) v₂ t₂ := by
  intro sinΔ v₁ v₂
  have hsin_pos : 0 < sinΔ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hq.2.1]) (by linarith [hq.2.2.2])
  have hP_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ nephroidTangentPoint q.1 q.2) (t₁, t₂) :=
    (contDiffOn_nephroidTangentPoint.contDiffAt
      (isOpen_nephroidUpperDomain.mem_nhds hq)).differentiableAt (by simp)
  have hnp_diff : Differentiable ℝ nephroidParam :=
    fun s ↦ (hasDerivAt_nephroidParam s).differentiableAt
  have hr1_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ nephroidSignedSeg₁ q.1 q.2) (t₁, t₂) := by
    rw [show (fun q : ℝ × ℝ ↦ nephroidSignedSeg₁ q.1 q.2) = fun q ↦
      ((nephroidTangentPoint q.1 q.2 - nephroidParam q.1).1 * Real.cos (2 * q.1) -
        (nephroidTangentPoint q.1 q.2 - nephroidParam q.1).2 * Real.sin (2 * q.1)) from
      funext fun q ↦ nephroidSignedSeg₁_def q.1 q.2]
    fun_prop (disch := exact hP_diff)
  have hr2_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ nephroidSignedSeg₂ q.1 q.2) (t₁, t₂) := by
    rw [show (fun q : ℝ × ℝ ↦ nephroidSignedSeg₂ q.1 q.2) = fun q ↦
      -((nephroidTangentPoint q.1 q.2 - nephroidParam q.2).1 * Real.cos (2 * q.2) -
        (nephroidTangentPoint q.1 q.2 - nephroidParam q.2).2 * Real.sin (2 * q.2)) from
      funext fun q ↦ nephroidSignedSeg₂_def q.1 q.2]
    fun_prop (disch := exact hP_diff)
  have h12 : Dynamics.planarDet (nephroidUnitTangent t₁) (nephroidUnitTangent t₂) = -sinΔ := by
    rw [planarDet_nephroidUnitTangent, show 2 * (t₁ - t₂) = -(2 * (t₂ - t₁)) by ring, Real.sin_neg]
  have h21 : Dynamics.planarDet (nephroidUnitTangent t₂) (nephroidUnitTangent t₁) = sinΔ := by
    rw [Dynamics.planarDet_swap, h12, neg_neg]
  have hdet_du : ∀ t : ℝ, Dynamics.planarDet (nephroidUnitTangent t)
      (-2 * Real.sin (2 * t), -2 * Real.cos (2 * t)) = -2 := fun t ↦ by
    simp only [Dynamics.planarDet_apply, nephroidUnitTangent_fst, nephroidUnitTangent_snd]
    linear_combination -2 * Real.cos_sq_add_sin_sq (2 * t)
  constructor
  · have hlin : HasDerivAt (fun s : ℝ ↦ (s, t₂)) (1, (0 : ℝ)) t₁ :=
      hasDerivAt_prodMk (hasDerivAt_id' t₁) (hasDerivAt_const t₁ t₂)
    have hr1 : HasDerivAt (fun s ↦ nephroidSignedSeg₁ s t₂)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ nephroidSignedSeg₁ q.1 q.2) (t₁, t₂) (1, 0)) t₁ := by
      simpa only [Function.comp_def] using hr1_diff.hasFDerivAt.comp_hasDerivAt t₁ hlin
    have hr2 : HasDerivAt (fun s ↦ nephroidSignedSeg₂ s t₂)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ nephroidSignedSeg₂ q.1 q.2) (t₁, t₂) (1, 0)) t₁ := by
      simpa only [Function.comp_def] using hr2_diff.hasFDerivAt.comp_hasDerivAt t₁ hlin
    have hnhd := (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (isOpen_nephroidUpperDomain.mem_nhds hq)
    have hd_lhs : HasDerivAt (fun s ↦ nephroidTangentPoint s t₂)
        ((-(fderiv ℝ (fun q : ℝ × ℝ ↦ nephroidSignedSeg₂ q.1 q.2) (t₁, t₂) (1, 0))) •
          nephroidUnitTangent t₂) t₁ := by
      have hsub : HasDerivAt (fun s ↦ nephroidParam t₂ -
          nephroidSignedSeg₂ s t₂ • nephroidUnitTangent t₂)
          ((-(fderiv ℝ (fun q : ℝ × ℝ ↦ nephroidSignedSeg₂ q.1 q.2) (t₁, t₂) (1, 0))) •
            nephroidUnitTangent t₂) t₁ := by
        simpa only [neg_smul] using
          (hr2.smul_const (nephroidUnitTangent t₂)).const_sub (nephroidParam t₂)
      exact hsub.congr_of_eventuallyEq (Eventually.mono hnhd fun s hs ↦
        (nephroidTangentPoint_eq_add_unitTangent'
          (sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hs)).2)
    have hd_rhs : HasDerivAt (fun s ↦ nephroidTangentPoint s t₂)
        (deriv nephroidParam t₁ +
          fderiv ℝ (fun q : ℝ × ℝ ↦ nephroidSignedSeg₁ q.1 q.2) (t₁, t₂) (1, 0) •
            nephroidUnitTangent t₁ +
          nephroidSignedSeg₁ t₁ t₂ • (-2 * Real.sin (2 * t₁), -2 * Real.cos (2 * t₁))) t₁ := by
      have hadd := ((hasDerivAt_nephroidParam t₁).congr_deriv
        (hasDerivAt_nephroidParam t₁).deriv.symm).add
        (hr1.smul (hasDerivAt_nephroidUnitTangent t₁))
      exact (hadd.congr_of_eventuallyEq (Eventually.mono hnhd fun s hs ↦
        (nephroidTangentPoint_eq_add_unitTangent'
          (sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hs)).1)).congr_deriv (by abel)
    have hdet := congrArg (Dynamics.planarDet (nephroidUnitTangent t₁)) (hd_lhs.unique hd_rhs)
    rw [planarDet_smul_right, h12, planarDet_add_right, planarDet_add_right,
      deriv_nephroidParam_eq_smul, planarDet_smul_right, planarDet_smul_right,
      planarDet_smul_right, Dynamics.planarDet_self, hdet_du] at hdet
    have hsc : -(fderiv ℝ (fun q : ℝ × ℝ ↦ nephroidSignedSeg₂ q.1 q.2) (t₁, t₂) (1, 0)) =
        2 * nephroidSignedSeg₁ t₁ t₂ / sinΔ :=
      eq_div_of_mul_eq hsin_pos.ne' (by linarith)
    exact hd_lhs.congr_deriv (by dsimp only [v₁]; rw [hsc])
  · have hlin : HasDerivAt (fun s : ℝ ↦ (t₁, s)) ((0 : ℝ), 1) t₂ :=
      hasDerivAt_prodMk (hasDerivAt_const t₂ t₁) (hasDerivAt_id' t₂)
    have hr1 : HasDerivAt (fun s ↦ nephroidSignedSeg₁ t₁ s)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ nephroidSignedSeg₁ q.1 q.2) (t₁, t₂) (0, 1)) t₂ := by
      simpa only [Function.comp_def] using hr1_diff.hasFDerivAt.comp_hasDerivAt t₂ hlin
    have hr2 : HasDerivAt (fun s ↦ nephroidSignedSeg₂ t₁ s)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ nephroidSignedSeg₂ q.1 q.2) (t₁, t₂) (0, 1)) t₂ := by
      simpa only [Function.comp_def] using hr2_diff.hasFDerivAt.comp_hasDerivAt t₂ hlin
    have hnhd := (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (isOpen_nephroidUpperDomain.mem_nhds hq)
    have hd_lhs : HasDerivAt (fun s ↦ nephroidTangentPoint t₁ s)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ nephroidSignedSeg₁ q.1 q.2) (t₁, t₂) (0, 1) •
          nephroidUnitTangent t₁) t₂ :=
      ((hr1.smul_const (nephroidUnitTangent t₁)).const_add (nephroidParam t₁)).congr_of_eventuallyEq
        (Eventually.mono hnhd fun s hs ↦ (nephroidTangentPoint_eq_add_unitTangent'
          (sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hs)).1)
    have hd_rhs : HasDerivAt (fun s ↦ nephroidTangentPoint t₁ s)
        (deriv nephroidParam t₂ -
          (fderiv ℝ (fun q : ℝ × ℝ ↦ nephroidSignedSeg₂ q.1 q.2) (t₁, t₂) (0, 1) •
            nephroidUnitTangent t₂ +
           nephroidSignedSeg₂ t₁ t₂ • (-2 * Real.sin (2 * t₂), -2 * Real.cos (2 * t₂)))) t₂ := by
      have hsub := ((hasDerivAt_nephroidParam t₂).congr_deriv
        (hasDerivAt_nephroidParam t₂).deriv.symm).sub
        (hr2.smul (hasDerivAt_nephroidUnitTangent t₂))
      exact (hsub.congr_of_eventuallyEq (Eventually.mono hnhd fun s hs ↦
        (nephroidTangentPoint_eq_add_unitTangent'
          (sin_two_sub_ne_zero_of_mem_nephroidUpperDomain hs)).2)).congr_deriv (by abel)
    have hdet := congrArg (Dynamics.planarDet (nephroidUnitTangent t₂)) (hd_lhs.unique hd_rhs)
    rw [planarDet_smul_right, h21, planarDet_sub_right, planarDet_add_right,
      deriv_nephroidParam_eq_smul, planarDet_smul_right, planarDet_smul_right,
      planarDet_smul_right, Dynamics.planarDet_self, hdet_du] at hdet
    have hsc : fderiv ℝ (fun q : ℝ × ℝ ↦ nephroidSignedSeg₁ q.1 q.2) (t₁, t₂) (0, 1) =
        2 * nephroidSignedSeg₂ t₁ t₂ / sinΔ :=
      eq_div_of_mul_eq hsin_pos.ne' (by linarith)
    exact hd_lhs.congr_deriv (by dsimp only [v₂]; rw [hsc])

private def planarCLEOfDetNeZero {v₁ v₂ : ℝ × ℝ}
    (hdet : Dynamics.planarDet v₁ v₂ ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let hd : v₁.1 * v₂.2 - v₁.2 * v₂.1 ≠ 0 := by simpa [Dynamics.planarDet_apply] using hdet
  have hd2 : v₁.1 * v₂.2 - v₂.1 * v₁.2 ≠ 0 := fun h ↦ hd (by linear_combination h)
  have hd3 : v₂.2 * v₁.1 - v₂.1 * v₁.2 ≠ 0 := fun h ↦ hd (by linear_combination h)
  let leq : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p ↦ p.1 • v₁ + p.2 • v₂
      map_add' := fun p q ↦ by ext <;> simp <;> ring
      map_smul' := fun c p ↦ by ext <;> simp <;> ring
      invFun := fun w ↦
        (Dynamics.planarDet w v₂ / (v₁.1 * v₂.2 - v₁.2 * v₂.1),
         Dynamics.planarDet v₁ w / (v₁.1 * v₂.2 - v₁.2 * v₂.1))
      left_inv := fun p ↦ by
        ext <;> simp only [Dynamics.planarDet_apply, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [hd, hd2, hd3] <;> ring
      right_inv := fun w ↦ by
        ext <;> simp only [Dynamics.planarDet_apply, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [hd, hd2, hd3] <;> ring }
  leq.toContinuousLinearEquiv

/-- Explicit Fréchet derivative of `nephroidTangentPoint` on `nephroidUpperDomain` as a
continuous linear equivalence. -/
theorem hasFDerivAt_nephroidTangentPoint {t₁ t₂ : ℝ}
    (hq : (t₁, t₂) ∈ nephroidUpperDomain) :
    let sinΔ := Real.sin (2 * (t₂ - t₁))
    let v₁ := (2 * nephroidSignedSeg₁ t₁ t₂ / sinΔ) • nephroidUnitTangent t₂
    let v₂ := (2 * nephroidSignedSeg₂ t₁ t₂ / sinΔ) • nephroidUnitTangent t₁
    ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), L (1, 0) = v₁ ∧ L (0, 1) = v₂ ∧
      HasFDerivAt (fun q : ℝ × ℝ ↦ nephroidTangentPoint q.1 q.2)
        (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (t₁, t₂) := by
  intro sinΔ v₁ v₂
  have hr1 := nephroidSignedSeg₁_pos hq
  have hr2 := nephroidSignedSeg₂_pos hq
  have hsin_pos : 0 < sinΔ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hq.2.1]) (by linarith [hq.2.2.2])
  have hdet : Dynamics.planarDet v₁ v₂ ≠ 0 := by
    dsimp only [v₁, v₂]
    rw [planarDet_smul_left, planarDet_smul_right, planarDet_nephroidUnitTangent,
      show 2 * (t₂ - t₁) = 2 * (t₂ - t₁) from rfl]
    change (2 * nephroidSignedSeg₁ t₁ t₂ / sinΔ) *
        ((2 * nephroidSignedSeg₂ t₁ t₂ / sinΔ) * sinΔ) ≠ 0
    positivity
  let L := planarCLEOfDetNeZero hdet
  have hL1_eq : L (1, 0) = v₁ := by
    change (1 : ℝ) • v₁ + (0 : ℝ) • v₂ = v₁; simp
  have hL2_eq : L (0, 1) = v₂ := by
    change (0 : ℝ) • v₁ + (1 : ℝ) • v₂ = v₂; simp
  have hF_fd := ((contDiffOn_nephroidTangentPoint.contDiffAt
    (isOpen_nephroidUpperDomain.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨hd1, hd2⟩ := nephroidTangentPoint_partial_derivs hq
  have hcomp1 : HasDerivAt (fun s ↦ nephroidTangentPoint s t₂)
      (fderiv ℝ (fun q : ℝ × ℝ ↦ nephroidTangentPoint q.1 q.2) (t₁, t₂) (1, 0)) t₁ := by
    simpa only [Function.comp_def] using
      hF_fd.comp_hasDerivAt t₁ (hasDerivAt_prodMk (hasDerivAt_id' t₁) (hasDerivAt_const t₁ t₂))
  have hcomp2 : HasDerivAt (fun s ↦ nephroidTangentPoint t₁ s)
      (fderiv ℝ (fun q : ℝ × ℝ ↦ nephroidTangentPoint q.1 q.2) (t₁, t₂) (0, 1)) t₂ := by
    simpa only [Function.comp_def] using
      hF_fd.comp_hasDerivAt t₂ (hasDerivAt_prodMk (hasDerivAt_const t₂ t₁) (hasDerivAt_id' t₂))
  have hL1 := hcomp1.unique hd1
  have hL2 := hcomp2.unique hd2
  refine ⟨L, hL1_eq, hL2_eq, hF_fd.congr_fderiv ?_⟩
  refine ContinuousLinearMap.ext fun p ↦ ?_
  have hp : p = p.1 • (1, (0 : ℝ)) + p.2 • ((0 : ℝ), 1) := by ext <;> simp
  conv_lhs => rw [hp, map_add, map_smul, map_smul, hL1, hL2]
  conv_rhs => rw [hp, map_add, map_smul, map_smul]
  simp only [ContinuousLinearEquiv.coe_coe, hL1_eq, hL2_eq]; rfl

/-- Positive Jacobian formula `4 * r₁ * r₂ / sin(2(t₂ - t₁)) > 0` for `nephroidTangentPoint` on
`nephroidUpperDomain`. -/
theorem jacobian_nephroidTangentPoint_pos {t₁ t₂ : ℝ} (hq : (t₁, t₂) ∈ nephroidUpperDomain) :
    let F : ℝ × ℝ → ℝ × ℝ := fun q ↦ nephroidTangentPoint q.1 q.2
    let J := Dynamics.planarDet (fderiv ℝ F (t₁, t₂) (1, 0)) (fderiv ℝ F (t₁, t₂) (0, 1))
    J = 4 * nephroidSignedSeg₁ t₁ t₂ * nephroidSignedSeg₂ t₁ t₂ / Real.sin (2 * (t₂ - t₁)) ∧
      0 < J := by
  intro F J
  obtain ⟨L, hL1, hL2, hF_fd⟩ := hasFDerivAt_nephroidTangentPoint hq
  have hr1 := nephroidSignedSeg₁_pos hq
  have hr2 := nephroidSignedSeg₂_pos hq
  have hsin_pos : 0 < Real.sin (2 * (t₂ - t₁)) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hq.2.1]) (by linarith [hq.2.2.2])
  have hJ : J = 4 * nephroidSignedSeg₁ t₁ t₂ * nephroidSignedSeg₂ t₁ t₂ /
      Real.sin (2 * (t₂ - t₁)) := by
    dsimp only [J]
    rw [hF_fd.fderiv, ContinuousLinearEquiv.coe_coe, hL1, hL2, planarDet_smul_left,
      planarDet_smul_right, planarDet_nephroidUnitTangent]
    field_simp [hsin_pos.ne']; ring
  exact ⟨hJ, hJ ▸ by positivity⟩

/-- Real-analyticity of the global inverse `nephroidUpperInv` on `nephroidExteriorUpper`. -/
theorem analyticOnNhd_nephroidUpperInv :
    AnalyticOnNhd ℝ nephroidUpperInv nephroidExteriorUpper := by
  intro P hP
  let F : ℝ × ℝ → ℝ × ℝ := fun q ↦ nephroidTangentPoint q.1 q.2
  let q := nephroidUpperInv P
  have hq : q ∈ nephroidUpperDomain := nephroidUpperInv_mem hP
  have hP_eq : F q = P := nephroidTangentPoint_nephroidUpperInv hP
  have hF_an : AnalyticAt ℝ F q := analyticOnNhd_nephroidTangentPoint q hq
  obtain ⟨L, -, -, hF_fd⟩ := hasFDerivAt_nephroidTangentPoint hq
  obtain ⟨Θ, hΘ_coe, hq_src, hsrc_sub, -, hΘ_symm_an⟩ :=
    hF_an.exists_openPartialHomeomorph hF_fd.fderiv (isOpen_nephroidUpperDomain.mem_nhds hq)
  have hP_tgt : P ∈ Θ.target := by
    rw [← hP_eq, ← hΘ_coe]
    exact Θ.map_source hq_src
  have hev : Θ.symm =ᶠ[𝓝 P] nephroidUpperInv := by
    filter_upwards [Θ.open_target.mem_nhds hP_tgt] with Q hQ
    have hQ_src : Θ.symm Q ∈ nephroidUpperDomain := hsrc_sub (Θ.map_target hQ)
    have hF_Q : F (Θ.symm Q) = Q := by
      rw [← hΘ_coe]
      exact Θ.right_inv hQ
    exact (nephroidUpperInv_nephroidTangentPoint hQ_src).symm.trans
      (congrArg nephroidUpperInv hF_Q)
  exact (hΘ_symm_an P hP_tgt).congr hev

/-- Smoothness (`C^∞`) of the global inverse `nephroidUpperInv` on `nephroidExteriorUpper`. -/
theorem contDiffOn_nephroidUpperInv :
    ContDiffOn ℝ ∞ nephroidUpperInv nephroidExteriorUpper :=
  analyticOnNhd_nephroidUpperInv.contDiffOn isOpen_nephroidExteriorUpper.uniqueDiffOn

end SmoothnessAndJacobian

end Papers.arxiv_2608_07603

end
