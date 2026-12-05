module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beldjilali Gherici, Benaoumeur Bayour,
   Habib Bouzir, "Torse-forming vector field with certain deformations", arXiv:2602.00112 (v1),
   https://arxiv.org/abs/2602.00112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00112.OmegaConformalDeformation
public import Papers.arxiv_2602_00112.WarpedDIsometricExample

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# General-Factor $\omega$-Conformal Warped Diagonal Metric on $\mathbb{R}^3$

Formalization of the general conformal-factor setup in Example 2.8 (Section 2.3, lines 500–511)
of Beldjilali Gherici, Benaoumeur Bayour, and Habib Bouzir, *Torse-forming vector field with
certain deformations* (`arXiv:2602.00112v1`), building on `OmegaConformalDeformation`,
`WarpedThreeDimExamples`, and `WarpedDIsometricExample`.

## Main declarations

- General `σ` metric, scales, and orthonormal frame (lines 500–503):
  `omegaConformalWarped3DMetricOf` (`_def`, `_eq_diagonalRiemannianMetric`, `_inner`,
  `_inner_frame`), `omegaConformalWarped3DScaleOf` (`_zero`, `_one`, `_two`, `contMDiff_`,
  `_ne_zero`), `omegaConformalWarped3DFrameOf` (`_def`, `_zero`, `_one_two`).
- Levi-Civita connection of `ĝ` for general `σ` (lines 505–509):
  `leviCivitaConnection_omegaConformalWarped3DFrameOf_00` .. `_22`.

## Formalization notes

- Line 503 prints `\overline{g}` instead of `\hat{g}`; lines 505–507 print unhatted `e₁, e₂`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_00112

open Bundle ContMDiffRiemannianMetric Manifold TopologicalSpace VectorField
open scoped Bundle ContDiff Manifold Topology

/-! ### 1. General `σ` Metric, Frame, and Levi-Civita Connection (Lines 500–511) -/

/-- General $\omega$-conformal deformation `ĝ = e^{2σ}(g + ω ⊗ ω)` of `warped3DMetric`. -/
def omegaConformalWarped3DMetricOf (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h) (hμ : ContDiff ℝ ∞ μ)
    (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
    (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0)
    (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0)
    (σ : EuclideanSpace ℝ (Fin 3) → ℝ) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ σ) :
    ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace (𝓡 3) x) :=
  omegaConformalMetric (warped3DMetric lam h α β hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne)
    (warped3DVectorField lam h μ α β)
    (contMDiff_warped3DVectorField hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne) σ hσ

/-- Diagonal scale functions `(e^σ λ √(1 + μ² λ²), e^σ h α, e^σ h β)` of `ĝ` for general `σ`. -/
def omegaConformalWarped3DScaleOf (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (σ : EuclideanSpace ℝ (Fin 3) → ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ
  | 0 => fun x ↦ Real.exp (σ x) * (lam (x 0) * Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2))
  | 1 => fun x ↦ Real.exp (σ x) * (h (x 0) * α (x 1) (x 2))
  | 2 => fun x ↦ Real.exp (σ x) * (h (x 0) * β (x 1) (x 2))

section GeneralScalesAndFrames
variable (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ) (σ : EuclideanSpace ℝ (Fin 3) → ℝ)
  (x : EuclideanSpace ℝ (Fin 3))

/-- Zeroth coordinate scale of `omegaConformalWarped3DScaleOf`. -/
@[simp] theorem omegaConformalWarped3DScaleOf_zero :
    omegaConformalWarped3DScaleOf lam h μ α β σ 0 x =
      Real.exp (σ x) * (lam (x 0) * Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2)) := by rfl
/-- First coordinate scale of `omegaConformalWarped3DScaleOf`. -/
@[simp] theorem omegaConformalWarped3DScaleOf_one :
    omegaConformalWarped3DScaleOf lam h μ α β σ 1 x =
      Real.exp (σ x) * (h (x 0) * α (x 1) (x 2)) := by rfl
/-- Second coordinate scale of `omegaConformalWarped3DScaleOf`. -/
@[simp] theorem omegaConformalWarped3DScaleOf_two :
    omegaConformalWarped3DScaleOf lam h μ α β σ 2 x =
      Real.exp (σ x) * (h (x 0) * β (x 1) (x 2)) := by rfl

/-- Orthonormal frame `(ê₀, ê₁, ê₂)` of `ĝ` for general `σ` (line 502). -/
def omegaConformalWarped3DFrameOf (i : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace (𝓡 3) y :=
  diagonalFrame (omegaConformalWarped3DScaleOf lam h μ α β σ) i y

/-- Unfolding identity for `omegaConformalWarped3DFrameOf`. -/
theorem omegaConformalWarped3DFrameOf_def (i : Fin 3) :
    omegaConformalWarped3DFrameOf lam h μ α β σ i x =
      diagonalFrame (omegaConformalWarped3DScaleOf lam h μ α β σ) i x := by rfl

/-- Relation `ê₀ = (e^{-σ} / √(1 + μ² λ²)) • e₀` for general `σ` (line 502). -/
theorem omegaConformalWarped3DFrameOf_zero :
    omegaConformalWarped3DFrameOf lam h μ α β σ 0 x =
      (Real.exp (-σ x) / Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2)) •
        warped3DFrame lam h α β 0 x := by
  rw [omegaConformalWarped3DFrameOf_def, warped3DFrame_def, diagonalFrame_def, diagonalFrame_def,
    omegaConformalWarped3DScaleOf_zero, warped3DScale_zero, ← map_smul, smul_smul, Real.exp_neg,
    div_eq_mul_inv, mul_inv_rev, mul_inv_rev]
  congr 2
  ring

/-- Relations `ê₁ = e^{-σ} • e₁` and `ê₂ = e^{-σ} • e₂` for general `σ` (line 502). -/
theorem omegaConformalWarped3DFrameOf_one_two :
    omegaConformalWarped3DFrameOf lam h μ α β σ 1 x =
        Real.exp (-σ x) • warped3DFrame lam h α β 1 x ∧
      omegaConformalWarped3DFrameOf lam h μ α β σ 2 x =
        Real.exp (-σ x) • warped3DFrame lam h α β 2 x := by
  constructor <;> simp only [omegaConformalWarped3DFrameOf_def, warped3DFrame_def,
    diagonalFrame_def, omegaConformalWarped3DScaleOf_one, omegaConformalWarped3DScaleOf_two,
    warped3DScale_one, warped3DScale_two, ← map_smul, smul_smul, Real.exp_neg, mul_inv_rev,
    mul_comm (Real.exp (σ x))⁻¹]

end GeneralScalesAndFrames

/-- Smoothness of `omegaConformalWarped3DScaleOf`. -/
theorem contMDiff_omegaConformalWarped3DScaleOf {lam h μ : ℝ → ℝ} {α β : ℝ → ℝ → ℝ}
    (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h) (hμ : ContDiff ℝ ∞ μ)
    (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
    {σ : EuclideanSpace ℝ (Fin 3) → ℝ} (hσ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ σ) (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (omegaConformalWarped3DScaleOf lam h μ α β σ i) := by
  have hexp := Real.contDiff_exp.comp_contMDiff hσ
  fin_cases i
  · exact hexp.mul ((contMDiff_dIsometricWarped3DScale hlam hh hμ hα hβ 0).congr
      fun x ↦ (dIsometricWarped3DScale_zero lam h μ α β x).symm)
  · exact hexp.mul ((contMDiff_dIsometricWarped3DScale hlam hh hμ hα hβ 1).congr
      fun x ↦ (dIsometricWarped3DScale_one lam h μ α β x).symm)
  · exact hexp.mul ((contMDiff_dIsometricWarped3DScale hlam hh hμ hα hβ 2).congr
      fun x ↦ (dIsometricWarped3DScale_two lam h μ α β x).symm)

/-- Nowhere-vanishing of `omegaConformalWarped3DScaleOf`. -/
theorem omegaConformalWarped3DScaleOf_ne_zero {lam h μ : ℝ → ℝ} {α β : ℝ → ℝ → ℝ}
    (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0)
    (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0)
    (σ : EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    omegaConformalWarped3DScaleOf lam h μ α β σ i x ≠ 0 := by
  fin_cases i
  · exact mul_ne_zero (Real.exp_ne_zero _)
      (mul_ne_zero (hlam_ne _) (Real.sqrt_pos.mpr (by positivity)).ne')
  · exact mul_ne_zero (Real.exp_ne_zero _) (mul_ne_zero (hh_ne _) (hα_ne _ _))
  · exact mul_ne_zero (Real.exp_ne_zero _) (mul_ne_zero (hh_ne _) (hβ_ne _ _))

section GeneralOmegaProps

variable (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
  (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h) (hμ : ContDiff ℝ ∞ μ)
  (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
  (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0)
  (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0)
  (σ : EuclideanSpace ℝ (Fin 3) → ℝ) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ σ)
include hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne hσ

/-- Unfolding identity for `omegaConformalWarped3DMetricOf`. -/
theorem omegaConformalWarped3DMetricOf_def :
    omegaConformalWarped3DMetricOf lam h μ α β hlam hh hμ hα hβ
        hlam_ne hh_ne hα_ne hβ_ne σ hσ =
      omegaConformalMetric (warped3DMetric lam h α β hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne)
        (warped3DVectorField lam h μ α β)
        (contMDiff_warped3DVectorField hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne) σ hσ := by rfl

/-- `omegaConformalWarped3DMetricOf` coincides with the diagonal metric of
`omegaConformalWarped3DScaleOf`. -/
theorem omegaConformalWarped3DMetricOf_eq_diagonalRiemannianMetric :
    omegaConformalWarped3DMetricOf lam h μ α β hlam hh hμ hα hβ
        hlam_ne hh_ne hα_ne hβ_ne σ hσ =
      diagonalRiemannianMetric (omegaConformalWarped3DScaleOf lam h μ α β σ)
        (contMDiff_omegaConformalWarped3DScaleOf hlam hh hμ hα hβ hσ)
        (omegaConformalWarped3DScaleOf_ne_zero hlam_ne hh_ne hα_ne hβ_ne σ) := by
  apply ContMDiffRiemannianMetric.ext; intro x u w
  rw [omegaConformalWarped3DMetricOf_def, omegaConformalMetric_def, expRescale_inner,
    ← dIsometricWarped3DMetric_def (hμ := hμ), dIsometricWarped3DMetric_inner,
    diagonalRiemannianMetric_inner, Fin.sum_univ_three, omegaConformalWarped3DScaleOf_zero,
    omegaConformalWarped3DScaleOf_one, omegaConformalWarped3DScaleOf_two]
  simp only [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- Coordinate inner product of `omegaConformalWarped3DMetricOf` (line 500). -/
theorem omegaConformalWarped3DMetricOf_inner
    (x : EuclideanSpace ℝ (Fin 3)) (u w : TangentSpace (𝓡 3) x) :
    (omegaConformalWarped3DMetricOf lam h μ α β hlam hh hμ hα hβ
        hlam_ne hh_ne hα_ne hβ_ne σ hσ).inner x u w =
      Real.exp (2 * σ x) *
        (lam (x 0) ^ 2 * (1 + μ (x 0) ^ 2 * lam (x 0) ^ 2) *
            ((tangentSpaceCastModel (𝓡 3) x u) 0 * (tangentSpaceCastModel (𝓡 3) x w) 0) +
          h (x 0) ^ 2 *
            (α (x 1) (x 2) ^ 2 *
                ((tangentSpaceCastModel (𝓡 3) x u) 1 * (tangentSpaceCastModel (𝓡 3) x w) 1) +
              β (x 1) (x 2) ^ 2 *
                ((tangentSpaceCastModel (𝓡 3) x u) 2 * (tangentSpaceCastModel (𝓡 3) x w) 2))) := by
  rw [omegaConformalWarped3DMetricOf_def, omegaConformalMetric_def, expRescale_inner,
    ← dIsometricWarped3DMetric_def (hμ := hμ), dIsometricWarped3DMetric_inner]

/-- Orthonormality `ĝ(ê_i, ê_j) = δ_{ij}` of `omegaConformalWarped3DFrameOf` (line 503). -/
theorem omegaConformalWarped3DMetricOf_inner_frame
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    (omegaConformalWarped3DMetricOf lam h μ α β hlam hh hμ hα hβ
        hlam_ne hh_ne hα_ne hβ_ne σ hσ).inner x
      (omegaConformalWarped3DFrameOf lam h μ α β σ i x)
      (omegaConformalWarped3DFrameOf lam h μ α β σ j x) = if i = j then 1 else 0 := by
  simp only [omegaConformalWarped3DMetricOf_eq_diagonalRiemannianMetric,
    omegaConformalWarped3DFrameOf_def, diagonalRiemannianMetric_inner_diagonalFrame]

end GeneralOmegaProps

section GeneralOmegaConnection

variable {lam h μ : ℝ → ℝ} {α β : ℝ → ℝ → ℝ}
  (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h) (hμ : ContDiff ℝ ∞ μ)
  (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
  (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0)
  (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0)
  {σ : EuclideanSpace ℝ (Fin 3) → ℝ} (hσ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ σ)
include hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne hσ

local notation "gHatOf" => omegaConformalWarped3DMetricOf lam h μ α β hlam hh hμ hα hβ
  hlam_ne hh_ne hα_ne hβ_ne σ hσ
local notation "eHatOf" => omegaConformalWarped3DFrameOf lam h μ α β σ

private lemma omegaOf_lc_frame (j i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    (gHatOf).leviCivitaConnection (eHatOf j) x (eHatOf i x) =
      (let _ : RiemannianBundle (fun y : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace (𝓡 3) y) :=
        ⟨(diagonalRiemannianMetric (omegaConformalWarped3DScaleOf lam h μ α β σ)
          (contMDiff_omegaConformalWarped3DScaleOf hlam hh hμ hα hβ hσ)
          (omegaConformalWarped3DScaleOf_ne_zero hlam_ne hh_ne hα_ne hβ_ne σ)).toRiemannianMetric⟩;
       CovariantDerivative.leviCivitaConnection (𝓡 3) _
         (diagonalFrame (omegaConformalWarped3DScaleOf lam h μ α β σ) j) x
         (diagonalFrame (omegaConformalWarped3DScaleOf lam h μ α β σ) i x)) := by
  rw [omegaConformalWarped3DMetricOf_eq_diagonalRiemannianMetric,
    ContMDiffRiemannianMetric.leviCivitaConnection_def]; rfl

private lemma omegaOf_lc_ne {j i : Fin 3} (hij : i ≠ j) (x : EuclideanSpace ℝ (Fin 3)) :
    (gHatOf).leviCivitaConnection (eHatOf j) x (eHatOf i x) =
      (coordPartial j (omegaConformalWarped3DScaleOf lam h μ α β σ i) x /
        (omegaConformalWarped3DScaleOf lam h μ α β σ i x *
          omegaConformalWarped3DScaleOf lam h μ α β σ j x)) • eHatOf i x := by
  rw [omegaOf_lc_frame hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne hσ,
    leviCivitaConnection_diagonalFrame_of_ne
      (contMDiff_omegaConformalWarped3DScaleOf hlam hh hμ hα hβ hσ)
      (omegaConformalWarped3DScaleOf_ne_zero hlam_ne hh_ne hα_ne hβ_ne σ) hij x]; rfl

omit hh hα hβ hlam_ne hh_ne hα_ne hβ_ne in
private lemma omegaOf_cp0 (k : Fin 3) (hk : k ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    coordPartial k (omegaConformalWarped3DScaleOf lam h μ α β σ 0) x =
      Real.exp (σ x) * coordPartial k σ x *
        (lam (x 0) * Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2)) := by
  have hd_exp : DifferentiableAt ℝ (fun y ↦ Real.exp (σ y)) x :=
    (Real.contDiff_exp.comp_contMDiff hσ).contDiff.differentiable (by simp) x
  have hd_σ : DifferentiableAt ℝ σ x := hσ.contDiff.differentiable (by simp) x
  have hc : ContDiff ℝ ∞ (fun t ↦ lam t * Real.sqrt (1 + (μ t * lam t) ^ 2)) :=
    hlam.mul ((contDiff_const.add ((hμ.mul hlam).pow 2)).sqrt
      fun t ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg (μ t * lam t))).ne')
  rw [show omegaConformalWarped3DScaleOf lam h μ α β σ 0 = fun y ↦ Real.exp (σ y) *
      (lam (y 0) * Real.sqrt (1 + (μ (y 0) * lam (y 0)) ^ 2)) from rfl,
    coordPartial_mul hd_exp (warped3D_differentiableAt_of_coord0 hc x), coordPartial_exp hd_σ,
    warped3D_coordPartial_of_coord0 hc k x]; simp [hk]

omit hlam hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne in
private lemma omegaOf_cp_mul {γ : ℝ → ℝ → ℝ} (hγ : ContDiff ℝ ∞ (Function.uncurry γ))
    (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    coordPartial k (fun y : EuclideanSpace ℝ (Fin 3) ↦
        Real.exp (σ y) * (h (y 0) * γ (y 1) (y 2))) x =
      Real.exp (σ x) * (coordPartial k σ x * (h (x 0) * γ (x 1) (x 2)) +
        ((if k = 0 then deriv h (x 0) else 0) * γ (x 1) (x 2) +
          h (x 0) * (if k = 1 then deriv (fun t ↦ γ t (x 2)) (x 1)
            else if k = 2 then deriv (fun s ↦ γ (x 1) s) (x 2) else 0))) := by
  have hd_exp : DifferentiableAt ℝ (fun y ↦ Real.exp (σ y)) x :=
    (Real.contDiff_exp.comp_contMDiff hσ).contDiff.differentiable (by simp) x
  have hd_σ : DifferentiableAt ℝ σ x := hσ.contDiff.differentiable (by simp) x
  have hm : DifferentiableAt ℝ (fun y ↦ h (y 0) * γ (y 1) (y 2)) x :=
    (warped3D_differentiableAt_of_coord0 hh x).mul (warped3D_differentiableAt_of_coord12 hγ x)
  rw [coordPartial_mul hd_exp hm, coordPartial_exp hd_σ,
    warped3D_coordPartial_mul_coord0_coord12 hh hγ]; ring

/-- Levi-Civita connection component `∇̂_{ê₀} ê₀` for general `σ` (line 505). -/
theorem leviCivitaConnection_omegaConformalWarped3DFrameOf_00 (x : EuclideanSpace ℝ (Fin 3)) :
    (gHatOf).leviCivitaConnection (eHatOf 0) x (eHatOf 0 x) =
      -((Real.exp (-σ x) * coordPartial 1 σ x / (h (x 0) * α (x 1) (x 2))) • eHatOf 1 x) -
        (Real.exp (-σ x) * coordPartial 2 σ x / (h (x 0) * β (x 1) (x 2))) • eHatOf 2 x := by
  rw [omegaOf_lc_frame hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne hσ,
    leviCivitaConnection_diagonalFrame_zero_zero
      (contMDiff_omegaConformalWarped3DScaleOf hlam hh hμ hα hβ hσ)
      (omegaConformalWarped3DScaleOf_ne_zero hlam_ne hh_ne hα_ne hβ_ne σ) x,
    omegaOf_cp0 hlam hμ hσ 1 (by decide), omegaOf_cp0 hlam hμ hσ 2 (by decide)]
  have hlamx := hlam_ne (x 0); have hrt : Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2) ≠ 0 := by
    positivity
  have hexp := Real.exp_ne_zero (σ x)
  simp only [omegaConformalWarped3DScaleOf_zero, omegaConformalWarped3DScaleOf_one,
    omegaConformalWarped3DScaleOf_two, Real.exp_neg, omegaConformalWarped3DFrameOf_def]
  congr 1; · congr 2; field_simp
  · congr 1; field_simp

/-- Levi-Civita connection component `∇̂_{ê₀} ê₁` for general `σ` (line 505). -/
theorem leviCivitaConnection_omegaConformalWarped3DFrameOf_01 (x : EuclideanSpace ℝ (Fin 3)) :
    (gHatOf).leviCivitaConnection (eHatOf 1) x (eHatOf 0 x) =
      (Real.exp (-σ x) * coordPartial 1 σ x / (h (x 0) * α (x 1) (x 2))) • eHatOf 0 x := by
  rw [omegaOf_lc_ne hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne hσ (by decide),
    omegaOf_cp0 hlam hμ hσ 1 (by decide), omegaConformalWarped3DScaleOf_zero,
    omegaConformalWarped3DScaleOf_one, Real.exp_neg]
  have hlamx := hlam_ne (x 0); have hrt : Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2) ≠ 0 := by
    positivity
  have hexp := Real.exp_ne_zero (σ x); congr 1; field_simp

/-- Levi-Civita connection component `∇̂_{ê₀} ê₂` for general `σ` (line 506). -/
theorem leviCivitaConnection_omegaConformalWarped3DFrameOf_02 (x : EuclideanSpace ℝ (Fin 3)) :
    (gHatOf).leviCivitaConnection (eHatOf 2) x (eHatOf 0 x) =
      (Real.exp (-σ x) * coordPartial 2 σ x / (h (x 0) * β (x 1) (x 2))) • eHatOf 0 x := by
  rw [omegaOf_lc_ne hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne hσ (by decide),
    omegaOf_cp0 hlam hμ hσ 2 (by decide), omegaConformalWarped3DScaleOf_zero,
    omegaConformalWarped3DScaleOf_two, Real.exp_neg]
  have hlamx := hlam_ne (x 0); have hrt : Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2) ≠ 0 := by
    positivity
  have hexp := Real.exp_ne_zero (σ x); congr 1; field_simp

/-- Levi-Civita connection component `∇̂_{ê₁} ê₀` for general `σ` (line 506). -/
theorem leviCivitaConnection_omegaConformalWarped3DFrameOf_10 (x : EuclideanSpace ℝ (Fin 3)) :
    (gHatOf).leviCivitaConnection (eHatOf 0) x (eHatOf 1 x) =
      (Real.exp (-σ x) * (coordPartial 0 σ x * h (x 0) + deriv h (x 0)) /
          (h (x 0) * lam (x 0) * Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2))) • eHatOf 1 x := by
  rw [omegaOf_lc_ne hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne hσ (by decide)]
  change (coordPartial 0 (fun y ↦ Real.exp (σ y) * (h (y 0) * α (y 1) (y 2))) x / _) • _ = _
  rw [omegaOf_cp_mul hh hσ hα]
  have hαx := hα_ne (x 1) (x 2); have hexp := Real.exp_ne_zero (σ x)
  simp only [↓reduceIte, zero_ne_one, show (0 : Fin 3) ≠ 2 by decide, mul_zero, add_zero,
    omegaConformalWarped3DScaleOf_one, omegaConformalWarped3DScaleOf_zero, Real.exp_neg]
  congr 1; field_simp

/-- Levi-Civita connection component `∇̂_{ê₁} ê₁` for general `σ` (line 507). -/
theorem leviCivitaConnection_omegaConformalWarped3DFrameOf_11 (x : EuclideanSpace ℝ (Fin 3)) :
    (gHatOf).leviCivitaConnection (eHatOf 1) x (eHatOf 1 x) =
      -((Real.exp (-σ x) * (coordPartial 0 σ x * h (x 0) + deriv h (x 0)) /
            (h (x 0) * lam (x 0) * Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2))) • eHatOf 0 x) -
        (Real.exp (-σ x) *
            (coordPartial 2 σ x * α (x 1) (x 2) + deriv (fun s ↦ α (x 1) s) (x 2)) /
            (h (x 0) * α (x 1) (x 2) * β (x 1) (x 2))) • eHatOf 2 x := by
  rw [omegaOf_lc_frame hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne hσ,
    leviCivitaConnection_diagonalFrame_one_one
      (contMDiff_omegaConformalWarped3DScaleOf hlam hh hμ hα hβ hσ)
      (omegaConformalWarped3DScaleOf_ne_zero hlam_ne hh_ne hα_ne hβ_ne σ) x]
  change -((coordPartial 0 (fun y ↦ Real.exp (σ y) * (h (y 0) * α (y 1) (y 2))) x / _) • _) -
    (coordPartial 2 (fun y ↦ Real.exp (σ y) * (h (y 0) * α (y 1) (y 2))) x / _) • _ = _
  rw [omegaOf_cp_mul hh hσ hα, omegaOf_cp_mul hh hσ hα]
  have hhx := hh_ne (x 0); have hαx := hα_ne (x 1) (x 2); have hexp := Real.exp_ne_zero (σ x)
  simp only [↓reduceIte, zero_ne_one, show (0 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, mul_zero, zero_mul, add_zero,
    zero_add, omegaConformalWarped3DScaleOf_zero, omegaConformalWarped3DScaleOf_one,
    omegaConformalWarped3DScaleOf_two, Real.exp_neg, omegaConformalWarped3DFrameOf_def]
  congr 1; · congr 2; field_simp
  · congr 1; field_simp

/-- Levi-Civita connection component `∇̂_{ê₁} ê₂` for general `σ` (line 507). -/
theorem leviCivitaConnection_omegaConformalWarped3DFrameOf_12 (x : EuclideanSpace ℝ (Fin 3)) :
    (gHatOf).leviCivitaConnection (eHatOf 2) x (eHatOf 1 x) =
      (Real.exp (-σ x) *
          (coordPartial 2 σ x * α (x 1) (x 2) + deriv (fun s ↦ α (x 1) s) (x 2)) /
          (h (x 0) * α (x 1) (x 2) * β (x 1) (x 2))) • eHatOf 1 x := by
  rw [omegaOf_lc_ne hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne hσ (by decide)]
  change (coordPartial 2 (fun y ↦ Real.exp (σ y) * (h (y 0) * α (y 1) (y 2))) x / _) • _ = _
  rw [omegaOf_cp_mul hh hσ hα]
  have hhx := hh_ne (x 0); have hexp := Real.exp_ne_zero (σ x)
  simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
    zero_mul, zero_add, omegaConformalWarped3DScaleOf_one, omegaConformalWarped3DScaleOf_two,
    Real.exp_neg]
  congr 1; field_simp

/-- Levi-Civita connection component `∇̂_{ê₂} ê₀` for general `σ` (line 508). -/
theorem leviCivitaConnection_omegaConformalWarped3DFrameOf_20 (x : EuclideanSpace ℝ (Fin 3)) :
    (gHatOf).leviCivitaConnection (eHatOf 0) x (eHatOf 2 x) =
      (Real.exp (-σ x) * (coordPartial 0 σ x * h (x 0) + deriv h (x 0)) /
          (h (x 0) * lam (x 0) * Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2))) • eHatOf 2 x := by
  rw [omegaOf_lc_ne hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne hσ (by decide)]
  change (coordPartial 0 (fun y ↦ Real.exp (σ y) * (h (y 0) * β (y 1) (y 2))) x / _) • _ = _
  rw [omegaOf_cp_mul hh hσ hβ]
  have hβx := hβ_ne (x 1) (x 2); have hexp := Real.exp_ne_zero (σ x)
  simp only [↓reduceIte, zero_ne_one, show (0 : Fin 3) ≠ 2 by decide, mul_zero, add_zero,
    omegaConformalWarped3DScaleOf_two, omegaConformalWarped3DScaleOf_zero, Real.exp_neg]
  congr 1; field_simp

/-- Levi-Civita connection component `∇̂_{ê₂} ê₁` for general `σ` (line 508). -/
theorem leviCivitaConnection_omegaConformalWarped3DFrameOf_21 (x : EuclideanSpace ℝ (Fin 3)) :
    (gHatOf).leviCivitaConnection (eHatOf 1) x (eHatOf 2 x) =
      (Real.exp (-σ x) *
          (coordPartial 1 σ x * β (x 1) (x 2) + deriv (fun t ↦ β t (x 2)) (x 1)) /
          (h (x 0) * α (x 1) (x 2) * β (x 1) (x 2))) • eHatOf 2 x := by
  rw [omegaOf_lc_ne hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne hσ (by decide)]
  change (coordPartial 1 (fun y ↦ Real.exp (σ y) * (h (y 0) * β (y 1) (y 2))) x / _) • _ = _
  rw [omegaOf_cp_mul hh hσ hβ]
  have hhx := hh_ne (x 0); have hexp := Real.exp_ne_zero (σ x)
  simp only [one_ne_zero, ↓reduceIte, zero_mul, zero_add, omegaConformalWarped3DScaleOf_two,
    omegaConformalWarped3DScaleOf_one, Real.exp_neg]
  congr 1; field_simp

/-- Levi-Civita connection component `∇̂_{ê₂} ê₂` for general `σ` (line 509). -/
theorem leviCivitaConnection_omegaConformalWarped3DFrameOf_22 (x : EuclideanSpace ℝ (Fin 3)) :
    (gHatOf).leviCivitaConnection (eHatOf 2) x (eHatOf 2 x) =
      -((Real.exp (-σ x) * (coordPartial 0 σ x * h (x 0) + deriv h (x 0)) /
            (h (x 0) * lam (x 0) * Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2))) • eHatOf 0 x) -
        (Real.exp (-σ x) *
            (coordPartial 1 σ x * β (x 1) (x 2) + deriv (fun t ↦ β t (x 2)) (x 1)) /
            (h (x 0) * α (x 1) (x 2) * β (x 1) (x 2))) • eHatOf 1 x := by
  rw [omegaOf_lc_frame hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne hσ,
    leviCivitaConnection_diagonalFrame_two_two
      (contMDiff_omegaConformalWarped3DScaleOf hlam hh hμ hα hβ hσ)
      (omegaConformalWarped3DScaleOf_ne_zero hlam_ne hh_ne hα_ne hβ_ne σ) x]
  change -((coordPartial 0 (fun y ↦ Real.exp (σ y) * (h (y 0) * β (y 1) (y 2))) x / _) • _) -
    (coordPartial 1 (fun y ↦ Real.exp (σ y) * (h (y 0) * β (y 1) (y 2))) x / _) • _ = _
  rw [omegaOf_cp_mul hh hσ hβ, omegaOf_cp_mul hh hσ hβ]
  have hhx := hh_ne (x 0); have hβx := hβ_ne (x 1) (x 2); have hexp := Real.exp_ne_zero (σ x)
  simp only [↓reduceIte, zero_ne_one, show (0 : Fin 3) ≠ 2 by decide, one_ne_zero, mul_zero,
    zero_mul, add_zero, zero_add, omegaConformalWarped3DScaleOf_zero,
    omegaConformalWarped3DScaleOf_one, omegaConformalWarped3DScaleOf_two, Real.exp_neg,
    omegaConformalWarped3DFrameOf_def]
  congr 1; · congr 2; field_simp
  · congr 1; field_simp

end GeneralOmegaConnection

end Papers.arxiv_2602_00112
