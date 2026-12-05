module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beldjilali Gherici, Bayour Benaoumeur,
   Bouzir Habib, "Torse-forming vector field with certain deformations", arXiv:2602.00112 (v1),
   https://arxiv.org/abs/2602.00112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00112.WarpedOmegaConformalGeneral

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.ContMDiff.Log

/-!
# Three-Dimensional $\omega$-Conformal Warped Diagonal Metric Example

Formalization of Example 2.8 (Section 2.3, lines 514–521) of Beldjilali Gherici, Bayour
Benaoumeur, and Bouzir Habib, *Torse-forming vector field with certain deformations*
(`arXiv:2602.00112v1`), building on `WarpedOmegaConformalGeneral` (lines 500–511).

## Main declarations

- Specialized metric (`σ = -log √(1 + μ² λ²)`, line 514): `omegaConformalFactor`,
  `omegaConformalWarped3DMetric`, `omegaConformalWarped3DFrame`, `omegaConformalWarped3D_grad_eq`.
- Torse-forming & L516 counterexample: `omegaConformalWarped3DScalar`,
  `omegaConformalWarped3DGeneratingForm`, `isTorseFormingWith_omegaConformalWarped3D`,
  `leviCivitaConnection_omegaConformalWarped3D_vectorField`,
  `exists_omegaConformalWarped3D_ne_literal`.
- Criteria & benchmarks (line 519): `isRecurrent_omegaConformalWarped3D_iff`,
  `isConcircular_omegaConformalWarped3D_iff`, `benchmarkHRecurrent`,
  `isRecurrent_omegaConformalWarped3D_benchmark`, `isConcurrent_omegaConformalWarped3D_benchmark`,
  `isConcircular_omegaConformalWarped3D_benchmark`.

## Formalization notes

- Line 516 prints `X` for `\hat{e}_i`, `u` for `\mu`, omits `1/\mu` on `\hat{f}` in
  `\hat{\theta}`, and omits `dx(\hat{e}_i)` in `\hat{\theta} V`;
  `exists_omegaConformalWarped3D_ne_literal` refutes this literal expression.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_00112

open Bundle ContMDiffRiemannianMetric Manifold TopologicalSpace VectorField
open scoped Bundle ContDiff Manifold Topology

/-! ### 1. Specific Conformal Factor `σ = -log √(1 + μ² λ²)` (Line 514) -/

/-- Conformal factor `σ(x) = -log √(1 + (μ(x₀) λ(x₀))²)` solving Eq. `\label{Eq450}` (line 514). -/
def omegaConformalFactor (lam μ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -Real.log (Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2))

/-- Functional unfolding identity for `omegaConformalFactor`. -/
theorem omegaConformalFactor_def (lam μ : ℝ → ℝ) :
    omegaConformalFactor lam μ =
      fun x ↦ -Real.log (Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2)) := by rfl

/-- Pointwise evaluation of `omegaConformalFactor`. -/
@[simp] theorem omegaConformalFactor_apply (lam μ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    omegaConformalFactor lam μ x =
      -Real.log (Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2)) := by rfl

/-- Smoothness of `omegaConformalFactor`. -/
theorem contMDiff_omegaConformalFactor {lam μ : ℝ → ℝ}
    (hlam : ContDiff ℝ ∞ lam) (hμ : ContDiff ℝ ∞ μ) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (omegaConformalFactor lam μ) :=
  ((warped3D_contMDiff_of_coord0
      ((contDiff_const.add ((hμ.mul hlam).pow 2)).sqrt fun _ ↦ by positivity)).log
    fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne').neg

/-- Specialized $\omega$-conformal metric `ĝ` with `σ = -log √(1 + μ² λ²)`. -/
def omegaConformalWarped3DMetric (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h) (hμ : ContDiff ℝ ∞ μ)
    (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
    (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0)
    (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0) :
    ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace (𝓡 3) x) :=
  omegaConformalWarped3DMetricOf lam h μ α β hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne
    (omegaConformalFactor lam μ) (contMDiff_omegaConformalFactor hlam hμ)

/-- Diagonal scales `(λ, h α / √(1 + μ² λ²), h β / √(1 + μ² λ²))` of `ĝ`. -/
def omegaConformalWarped3DScale (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ) :
    Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ
  | 0 => fun x ↦ lam (x 0)
  | 1 => fun x ↦ h (x 0) * α (x 1) (x 2) / Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2)
  | 2 => fun x ↦ h (x 0) * β (x 1) (x 2) / Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2)

section SpecificScalesAndFrames
variable (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3))

/-- Zeroth coordinate scale of `omegaConformalWarped3DScale`. -/
@[simp] theorem omegaConformalWarped3DScale_zero :
    omegaConformalWarped3DScale lam h μ α β 0 x = lam (x 0) := by rfl
/-- First coordinate scale of `omegaConformalWarped3DScale`. -/
@[simp] theorem omegaConformalWarped3DScale_one :
    omegaConformalWarped3DScale lam h μ α β 1 x =
      h (x 0) * α (x 1) (x 2) / Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2) := by rfl
/-- Second coordinate scale of `omegaConformalWarped3DScale`. -/
@[simp] theorem omegaConformalWarped3DScale_two :
    omegaConformalWarped3DScale lam h μ α β 2 x =
      h (x 0) * β (x 1) (x 2) / Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2) := by rfl

/-- Orthonormal frame `(ê₀, ê₁, ê₂)` of `omegaConformalWarped3DMetric`. -/
def omegaConformalWarped3DFrame (i : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace (𝓡 3) y :=
  diagonalFrame (omegaConformalWarped3DScale lam h μ α β) i y

/-- Unfolding identity for `omegaConformalWarped3DFrame`. -/
theorem omegaConformalWarped3DFrame_def (i : Fin 3) :
    omegaConformalWarped3DFrame lam h μ α β i x =
      diagonalFrame (omegaConformalWarped3DScale lam h μ α β) i x := by rfl

/-- Relation `ê₀ = e₀` for `σ = -log √(1 + μ² λ²)`. -/
theorem omegaConformalWarped3DFrame_zero :
    omegaConformalWarped3DFrame lam h μ α β 0 x = warped3DFrame lam h α β 0 x := by
  simp only [omegaConformalWarped3DFrame_def, warped3DFrame_def, diagonalFrame_def,
    omegaConformalWarped3DScale_zero, warped3DScale_zero]

/-- Relations `ê₁ = √(1 + μ² λ²) • e₁` and `ê₂ = √(1 + μ² λ²) • e₂` (line 514). -/
theorem omegaConformalWarped3DFrame_one_two :
    omegaConformalWarped3DFrame lam h μ α β 1 x =
        Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2) • warped3DFrame lam h α β 1 x ∧
      omegaConformalWarped3DFrame lam h μ α β 2 x =
        Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2) • warped3DFrame lam h α β 2 x := by
  constructor <;> simp only [omegaConformalWarped3DFrame_def, warped3DFrame_def, diagonalFrame_def,
    omegaConformalWarped3DScale_one, omegaConformalWarped3DScale_two, warped3DScale_one,
    warped3DScale_two, ← map_smul, smul_smul, div_eq_mul_inv, mul_inv_rev, inv_inv,
    mul_comm (Real.sqrt _)]

end SpecificScalesAndFrames

/-- Smoothness of `omegaConformalWarped3DScale`. -/
theorem contMDiff_omegaConformalWarped3DScale {lam h μ : ℝ → ℝ} {α β : ℝ → ℝ → ℝ}
    (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h) (hμ : ContDiff ℝ ∞ μ)
    (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
    (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (omegaConformalWarped3DScale lam h μ α β i) := by
  have hinv := (warped3D_contMDiff_of_coord0
    ((contDiff_const.add ((hμ.mul hlam).pow 2)).sqrt
      fun t ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg (μ t * lam t))).ne')).inv₀
    fun x ↦ (Real.sqrt_pos.mpr
      (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg (μ (x 0) * lam (x 0))))).ne'
  fin_cases i
  · exact warped3D_contMDiff_of_coord0 hlam
  · exact (((warped3D_contMDiff_of_coord0 hh).mul (warped3D_contMDiff_of_coord12 hα)).mul
      hinv).congr fun _ ↦ (div_eq_mul_inv _ _).symm
  · exact (((warped3D_contMDiff_of_coord0 hh).mul (warped3D_contMDiff_of_coord12 hβ)).mul
      hinv).congr fun _ ↦ (div_eq_mul_inv _ _).symm

/-- Nowhere-vanishing of `omegaConformalWarped3DScale`. -/
theorem omegaConformalWarped3DScale_ne_zero {lam h μ : ℝ → ℝ} {α β : ℝ → ℝ → ℝ}
    (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0)
    (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0)
    (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    omegaConformalWarped3DScale lam h μ α β i x ≠ 0 := by
  fin_cases i
  · exact hlam_ne _
  · exact div_ne_zero (mul_ne_zero (hh_ne _) (hα_ne _ _)) (Real.sqrt_pos.mpr (by positivity)).ne'
  · exact div_ne_zero (mul_ne_zero (hh_ne _) (hβ_ne _ _)) (Real.sqrt_pos.mpr (by positivity)).ne'

section SpecificOmegaProps

variable (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
  (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h) (hμ : ContDiff ℝ ∞ μ)
  (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
  (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0)
  (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0)
include hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne

/-- Unfolding identity for `omegaConformalWarped3DMetric`. -/
theorem omegaConformalWarped3DMetric_def :
    omegaConformalWarped3DMetric lam h μ α β hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne =
      omegaConformalWarped3DMetricOf lam h μ α β hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne
        (omegaConformalFactor lam μ) (contMDiff_omegaConformalFactor hlam hμ) := by rfl

/-- `omegaConformalWarped3DMetric` equals the diagonal metric of `omegaConformalWarped3DScale`. -/
theorem omegaConformalWarped3DMetric_eq_diagonalRiemannianMetric :
    omegaConformalWarped3DMetric lam h μ α β hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne =
      diagonalRiemannianMetric (omegaConformalWarped3DScale lam h μ α β)
        (contMDiff_omegaConformalWarped3DScale hlam hh hμ hα hβ)
        (omegaConformalWarped3DScale_ne_zero hlam_ne hh_ne hα_ne hβ_ne) := by
  apply ContMDiffRiemannianMetric.ext; intro x u w
  have hexp : Real.exp (2 * omegaConformalFactor lam μ x) =
      (1 + (μ (x 0) * lam (x 0)) ^ 2)⁻¹ := by
    rw [omegaConformalFactor_apply,
      show 2 * -Real.log (Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2)) =
        -(Real.log ((Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2)) ^ 2)) by
          rw [Real.log_pow]; ring,
      Real.sq_sqrt (by positivity), Real.exp_neg, Real.exp_log (by positivity)]
  rw [omegaConformalWarped3DMetric_def, omegaConformalWarped3DMetricOf_inner, hexp,
    diagonalRiemannianMetric_inner, Fin.sum_univ_three, omegaConformalWarped3DScale_zero,
    omegaConformalWarped3DScale_one, omegaConformalWarped3DScale_two]
  have hsq : Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2) ^ 2 = 1 + (μ (x 0) * lam (x 0)) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hpos : 1 + (μ (x 0) * lam (x 0)) ^ 2 ≠ 0 := by positivity
  simp only [div_pow, hsq]; field_simp; ring

/-- Explicit coordinate inner product of `omegaConformalWarped3DMetric`. -/
theorem omegaConformalWarped3DMetric_inner
    (x : EuclideanSpace ℝ (Fin 3)) (u w : TangentSpace (𝓡 3) x) :
    (omegaConformalWarped3DMetric lam h μ α β hlam hh hμ hα hβ
        hlam_ne hh_ne hα_ne hβ_ne).inner x u w =
      lam (x 0) ^ 2 *
          ((tangentSpaceCastModel (𝓡 3) x u) 0 * (tangentSpaceCastModel (𝓡 3) x w) 0) +
        (h (x 0) ^ 2 / (1 + (μ (x 0) * lam (x 0)) ^ 2)) *
          (α (x 1) (x 2) ^ 2 *
              ((tangentSpaceCastModel (𝓡 3) x u) 1 * (tangentSpaceCastModel (𝓡 3) x w) 1) +
            β (x 1) (x 2) ^ 2 *
              ((tangentSpaceCastModel (𝓡 3) x u) 2 * (tangentSpaceCastModel (𝓡 3) x w) 2)) := by
  rw [omegaConformalWarped3DMetric_eq_diagonalRiemannianMetric, diagonalRiemannianMetric_inner,
    Fin.sum_univ_three, omegaConformalWarped3DScale_zero, omegaConformalWarped3DScale_one,
    omegaConformalWarped3DScale_two, div_pow, div_pow, Real.sq_sqrt (by positivity)]; ring

/-- Orthonormality `ĝ(ê_i, ê_j) = δ_{ij}` of `omegaConformalWarped3DFrame`. -/
theorem omegaConformalWarped3DMetric_inner_frame
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    (omegaConformalWarped3DMetric lam h μ α β hlam hh hμ hα hβ
        hlam_ne hh_ne hα_ne hβ_ne).inner x
      (omegaConformalWarped3DFrame lam h μ α β i x)
      (omegaConformalWarped3DFrame lam h μ α β j x) = if i = j then 1 else 0 := by
  simp only [omegaConformalWarped3DMetric_eq_diagonalRiemannianMetric,
    omegaConformalWarped3DFrame_def, diagonalRiemannianMetric_inner_diagonalFrame]

end SpecificOmegaProps

private lemma warped3D_exp_two_mul_logNorm {lam h μ : ℝ → ℝ} {α β : ℝ → ℝ → ℝ}
    (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h)
    (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
    (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0) (hμ_ne : ∀ t, μ t ≠ 0)
    (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    Real.exp (2 * warped3DLogNorm lam μ x) = (μ (x 0) * lam (x 0)) ^ 2 := by
  rw [← flat_warped3DVectorField_self_eq_exp lam h μ α β hlam hh hα hβ hlam_ne hh_ne hμ_ne
      hα_ne hβ_ne x, flat_apply, warped3DMetric_inner_warped3DVectorField_self]

/-- Eq. `\label{Eq450}` (line 514): `grad_g σ = -(e^{2ρ} / (1 + e^{2ρ})) grad_g ρ`. -/
theorem omegaConformalWarped3D_grad_eq (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h) (hμ : ContDiff ℝ ∞ μ)
    (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
    (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0) (hμ_ne : ∀ t, μ t ≠ 0)
    (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    (warped3DMetric lam h α β hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne).mgradient
        (omegaConformalFactor lam μ) x =
      -(Real.exp (2 * warped3DLogNorm lam μ x) / (1 + Real.exp (2 * warped3DLogNorm lam μ x))) •
        (warped3DMetric lam h α β hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne).mgradient
          (warped3DLogNorm lam μ) x := by
  have hd_mul := ((hμ.mul hlam).differentiable (by simp) (x 0)).hasDerivAt
  have hd_in : HasDerivAt (fun t ↦ 1 + (μ t * lam t) ^ 2)
      (2 * (μ (x 0) * lam (x 0)) * deriv (fun t ↦ μ t * lam t) (x 0)) (x 0) := by
    convert (hd_mul.pow 2).const_add 1 using 1; ring
  have hd_σ : HasDerivAt (fun t ↦ -Real.log (Real.sqrt (1 + (μ t * lam t) ^ 2)))
      (-(μ (x 0) * lam (x 0) * deriv (fun t ↦ μ t * lam t) (x 0) /
        (1 + (μ (x 0) * lam (x 0)) ^ 2))) (x 0) := by
    have hsqrt_ne : Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2) ≠ 0 := by positivity
    have hsq : √(1 + μ (x 0) ^ 2 * lam (x 0) ^ 2) ^ 2 = 1 + μ (x 0) ^ 2 * lam (x 0) ^ 2 :=
      Real.sq_sqrt (by positivity)
    convert ((hd_in.sqrt (by positivity)).log hsqrt_ne).neg using 1
    field_simp
    rw [hsq]
  rw [warped3DMetric_mgradient, warped3DMetric_mgradient,
    warped3D_exp_two_mul_logNorm hlam hh hα hβ hlam_ne hh_ne hμ_ne hα_ne hβ_ne x, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [omegaConformalFactor_def, coordPartial_comp_coord_eq hd_σ.differentiableAt, hd_σ.deriv,
    coordPartial_warped3DLogNorm hlam hμ hlam_ne hμ_ne i x, smul_smul]
  have hμx := hμ_ne (x 0); have hlamx := hlam_ne (x 0)
  fin_cases i
  · simp only [Fin.zero_eta, ↓reduceIte, warped3DScale_zero]
    congr 1
    have hpos : 1 + (μ (x 0) * lam (x 0)) ^ 2 ≠ 0 := by positivity
    field_simp
  · simp
  · simp

/-! ### 2. Torse-Forming on `(ℝ³, ĝ)`, Criteria, and Line 516 Counterexample -/

/-- Conformal scalar `f̂(x) = μ(x₀) (h'/h - μ λ (μ λ)' / (1 + μ² λ²))` on `(ℝ³, ĝ)` (line 516). -/
def omegaConformalWarped3DScalar (lam h μ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  μ (x 0) * (deriv h (x 0) / h (x 0) -
    μ (x 0) * lam (x 0) * deriv (fun t ↦ μ t * lam t) (x 0) / (1 + (μ (x 0) * lam (x 0)) ^ 2))

/-- Functional unfolding identity for `omegaConformalWarped3DScalar`. -/
theorem omegaConformalWarped3DScalar_def (lam h μ : ℝ → ℝ) :
    omegaConformalWarped3DScalar lam h μ = fun x ↦ μ (x 0) * (deriv h (x 0) / h (x 0) -
      μ (x 0) * lam (x 0) * deriv (fun t ↦ μ t * lam t) (x 0) /
        (1 + (μ (x 0) * lam (x 0)) ^ 2)) := by rfl

/-- Pointwise evaluation of `omegaConformalWarped3DScalar`. -/
@[simp] theorem omegaConformalWarped3DScalar_apply (lam h μ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : omegaConformalWarped3DScalar lam h μ x =
      μ (x 0) * (deriv h (x 0) / h (x 0) - μ (x 0) * lam (x 0) *
        deriv (fun t ↦ μ t * lam t) (x 0) / (1 + (μ (x 0) * lam (x 0)) ^ 2)) := by rfl

/-- Generating one-form `θ̂_x = ((μ λ)' / (μ λ) - f̂ / μ) dx₀` on `(ℝ³, ĝ)` (line 516). -/
def omegaConformalWarped3DGeneratingForm (lam h μ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : TangentSpace (𝓡 3) x →L[ℝ] ℝ :=
  (deriv (fun t ↦ μ t * lam t) (x 0) / (μ (x 0) * lam (x 0)) -
    omegaConformalWarped3DScalar lam h μ x / μ (x 0)) •
      mvfderiv (𝓡 3) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x

/-- Unfolding identity for `omegaConformalWarped3DGeneratingForm`. -/
theorem omegaConformalWarped3DGeneratingForm_eq (lam h μ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    omegaConformalWarped3DGeneratingForm lam h μ x =
      (deriv (fun t ↦ μ t * lam t) (x 0) / (μ (x 0) * lam (x 0)) -
        omegaConformalWarped3DScalar lam h μ x / μ (x 0)) •
          mvfderiv (𝓡 3) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x := by rfl

/-- Evaluation of `omegaConformalWarped3DGeneratingForm` on any tangent vector. -/
@[simp] theorem omegaConformalWarped3DGeneratingForm_apply (lam h μ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (u : TangentSpace (𝓡 3) x) :
    omegaConformalWarped3DGeneratingForm lam h μ x u =
      (deriv (fun t ↦ μ t * lam t) (x 0) / (μ (x 0) * lam (x 0)) -
        omegaConformalWarped3DScalar lam h μ x / μ (x 0)) *
          mvfderiv (𝓡 3) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x u := by rfl

/-- Evaluation of `omegaConformalWarped3DGeneratingForm` on `omegaConformalWarped3DFrame`. -/
theorem omegaConformalWarped3DGeneratingForm_apply_frame (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    omegaConformalWarped3DGeneratingForm lam h μ x
        (omegaConformalWarped3DFrame lam h μ α β i x) =
      if i = 0 then (deriv (fun t ↦ μ t * lam t) (x 0) / (μ (x 0) * lam (x 0)) -
        omegaConformalWarped3DScalar lam h μ x / μ (x 0)) * (lam (x 0))⁻¹ else 0 := by
  rw [omegaConformalWarped3DGeneratingForm_apply, omegaConformalWarped3DFrame_def,
    mvfderiv_diagonalFrame, coordPartial_coord]; fin_cases i <;> simp

private lemma omegaConformal_vectorField_ne_zero {lam h μ : ℝ → ℝ} {α β : ℝ → ℝ → ℝ}
    (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h)
    (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
    (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0) (hμ_ne : ∀ t, μ t ≠ 0)
    (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    warped3DVectorField lam h μ α β x ≠ 0 :=
  (warped3DMetric lam h α β hlam hh hα hβ hlam_ne hh_ne hα_ne
    hβ_ne).ne_zero_of_flat_self_eq_exp_two_mul
    (flat_warped3DVectorField_self_eq_exp lam h μ α β hlam hh hα hβ
      hlam_ne hh_ne hμ_ne hα_ne hβ_ne) x

section OmegaConformalTorseForming

variable {lam h μ : ℝ → ℝ} {α β : ℝ → ℝ → ℝ}
  (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h) (hμ : ContDiff ℝ ∞ μ)
  (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
  (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0) (hμ_ne : ∀ t, μ t ≠ 0)
  (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0)
include hlam hh hμ hα hβ hlam_ne hh_ne hμ_ne hα_ne hβ_ne

local notation "gW" => warped3DMetric lam h α β hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne
local notation "gHat" =>
  omegaConformalWarped3DMetric lam h μ α β hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne
local notation "eHat" => omegaConformalWarped3DFrame lam h μ α β
local notation "VW" => warped3DVectorField lam h μ α β

omit hμ hμ_ne in
private lemma omegaWarped3D_flat_vectorField
    (x : EuclideanSpace ℝ (Fin 3)) (u : TangentSpace (𝓡 3) x) :
    (gW).flat VW x u = (μ (x 0) * lam (x 0) ^ 2) *
      mvfderiv (𝓡 3) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x u := by
  have hlamx := hlam_ne (x 0)
  have hm : mvfderiv (𝓡 3) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x u =
      (tangentSpaceCastModel (𝓡 3) x u) 0 := by
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    change fderiv ℝ (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x
      (tangentSpaceCastModel (𝓡 3) x u) = _
    rw [ContinuousLinearMap.fderiv]; rfl
  rw [flat_apply, warped3DMetric_inner, warped3DVectorField_apply, warped3DFrame_def,
    diagonalFrame_def, warped3DScale_zero, map_smul, ContinuousLinearEquiv.apply_symm_apply, hm]
  simp only [PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, one_ne_zero,
    show (2 : Fin 3) ≠ 0 by decide, smul_eq_mul, mul_one, mul_zero, zero_mul, add_zero]
  field_simp

/-- `warped3DVectorField` is torse-forming on `(ℝ³, ĝ)` (lines 515–517). -/
theorem isTorseFormingWith_omegaConformalWarped3D :
    (gHat).IsTorseFormingWith (omegaConformalWarped3DScalar lam h μ)
      (omegaConformalWarped3DGeneratingForm lam h μ) VW := by
  have htf := isTorseFormingWith_omegaConformalMetric_of_grad_eq gW
    (contMDiff_warped3DVectorField hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne)
    (isTorseFormingWith_warped3DVectorField hlam hh hμ hα hβ hlam_ne hh_ne hμ_ne hα_ne hβ_ne)
    (flat_warped3DVectorField_self_eq_exp lam h μ α β hlam hh hα hβ
      hlam_ne hh_ne hμ_ne hα_ne hβ_ne) (contMDiff_omegaConformalFactor hlam hμ)
    (omegaConformalWarped3D_grad_eq lam h μ α β hlam hh hμ hα hβ
      hlam_ne hh_ne hμ_ne hα_ne hβ_ne)
  rw [← omegaConformalWarped3DMetricOf_def (hμ := hμ), ← omegaConformalWarped3DMetric_def] at htf
  refine ((gHat).isTorseFormingWith_congr_scalar_form (fun x ↦ ?_) (fun x u ↦ ?_)).mp htf
  · have hexp := warped3D_exp_two_mul_logNorm hlam hh hα hβ hlam_ne hh_ne hμ_ne hα_ne hβ_ne x
    have hlamx := hlam_ne (x 0)
    rw [warped3DConformalScalar_apply, hexp,
      mvfderiv_warped3DLogNorm_vectorField lam h μ α β hlam hμ hlam_ne hμ_ne x,
      omegaConformalWarped3DScalar_apply]; field_simp
  · have hexp := warped3D_exp_two_mul_logNorm hlam hh hα hβ hlam_ne hh_ne hμ_ne hα_ne hβ_ne x
    have hexp_neg : Real.exp (-2 * warped3DLogNorm lam μ x) = ((μ (x 0) * lam (x 0)) ^ 2)⁻¹ := by
      rw [show -2 * warped3DLogNorm lam μ x = -(2 * warped3DLogNorm lam μ x) by ring,
        Real.exp_neg, hexp]
    have hmvf : mvfderiv (𝓡 3) (warped3DLogNorm lam μ) x u =
        (deriv (fun t ↦ μ t * lam t) (x 0) / (μ (x 0) * lam (x 0))) *
          mvfderiv (𝓡 3) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x u := by
      rw [← ContMDiffRiemannianMetric.inner_mgradient gW, warped3DMetric_mgradient,
        Fin.sum_univ_three]
      simp only [coordPartial_warped3DLogNorm hlam hμ hlam_ne hμ_ne, ↓reduceIte, one_ne_zero,
        show (2 : Fin 3) ≠ 0 by decide, zero_div, zero_smul, add_zero, map_smul, smul_apply,
        smul_eq_mul]
      have hlamx := hlam_ne (x 0); have hμx := hμ_ne (x 0)
      have hframe0 : warped3DFrame lam h α β 0 x = (μ (x 0) * lam (x 0))⁻¹ • VW x := by
        rw [warped3DVectorField_apply, smul_smul, inv_mul_cancel₀ (mul_ne_zero hμx hlamx), one_smul]
      rw [hframe0, map_smul, smul_apply, smul_eq_mul, ← flat_apply,
        omegaWarped3D_flat_vectorField hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne x u,
        warped3DScale_zero]
      field_simp
    have hlamx := hlam_ne (x 0); have hhx := hh_ne (x 0); have hμx := hμ_ne (x 0)
    simp only [add_apply, smul_apply, smul_eq_mul, hexp, hexp_neg,
      mvfderiv_warped3DLogNorm_vectorField lam h μ α β hlam hμ hlam_ne hμ_ne x,
      warped3DConformalScalar_apply, omegaWarped3D_flat_vectorField hlam hh hα hβ
        hlam_ne hh_ne hα_ne hβ_ne x u,
      hmvf, omegaConformalWarped3DGeneratingForm_apply, omegaConformalWarped3DScalar_apply]
    field_simp; ring

/-- Evaluation of `∇̂_{ê_i} V` in `omegaConformalWarped3DFrame` (line 516, corrected). -/
theorem leviCivitaConnection_omegaConformalWarped3D_vectorField
    (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    (gHat).leviCivitaConnection VW x (eHat i x) =
      omegaConformalWarped3DScalar lam h μ x • eHat i x +
        (if i = 0 then
          ((deriv (fun t ↦ μ t * lam t) (x 0) / (μ (x 0) * lam (x 0)) -
            omegaConformalWarped3DScalar lam h μ x / μ (x 0)) / lam (x 0)) • VW x
        else 0) := by
  rw [(isTorseFormingWith_omegaConformalWarped3D hlam hh hμ hα hβ
      hlam_ne hh_ne hμ_ne hα_ne hβ_ne).leviCivitaConnection_eq x (eHat i x),
    omegaConformalWarped3DGeneratingForm_apply_frame]; split_ifs <;> simp [div_eq_mul_inv]

/-- **Recurrence criterion (line 519).** -/
theorem isRecurrentWith_omegaConformalWarped3D_of_eq
    (heq : ∀ t : ℝ, deriv h t / h t =
      μ t * lam t * deriv (fun s ↦ μ s * lam s) t / (1 + (μ t * lam t) ^ 2))
    (hderiv : ∃ t₀ : ℝ, deriv (fun s ↦ μ s * lam s) t₀ ≠ 0) :
    (gHat).IsRecurrentWith (omegaConformalWarped3DGeneratingForm lam h μ) VW := by
  rw [(gHat).isRecurrentWith_def]
  refine ⟨((gHat).isTorseFormingWith_congr_scalar_form
    (fun x ↦ by simp [omegaConformalWarped3DScalar_apply, heq (x 0)]) (fun _ _ ↦ rfl)).mp
    (isTorseFormingWith_omegaConformalWarped3D hlam hh hμ hα hβ hlam_ne hh_ne hμ_ne hα_ne hβ_ne),
    fun hθ0 ↦ ?_⟩
  obtain ⟨t₀, ht₀⟩ := hderiv
  have hval := congrArg (fun θ : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) y →L[ℝ] ℝ ↦
    θ (EuclideanSpace.single 0 t₀) (eHat 0 (EuclideanSpace.single 0 t₀))) hθ0
  rw [omegaConformalWarped3DGeneratingForm_apply_frame] at hval
  simp only [↓reduceIte, omegaConformalWarped3DScalar_apply, PiLp.single_apply, heq t₀, sub_self,
    Pi.zero_apply, zero_apply, mul_eq_zero] at hval
  have h1 := hval.resolve_right (inv_ne_zero (hlam_ne t₀))
  have hμ0 := hμ_ne t₀
  have hlam0 := hlam_ne t₀
  have hpos : 1 + (μ t₀ * lam t₀) ^ 2 ≠ 0 := by positivity
  field_simp at h1
  exact ht₀ (by linear_combination h1)

private lemma omegaConformal_unique_sf {f' : EuclideanSpace ℝ (Fin 3) → ℝ}
    {θ' : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) y →L[ℝ] ℝ}
    (h' : (gHat).IsTorseFormingWith f' θ' VW) :
    omegaConformalWarped3DScalar lam h μ = f' ∧
      omegaConformalWarped3DGeneratingForm lam h μ = θ' := by
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  exact (isTorseFormingWith_omegaConformalWarped3D hlam hh hμ hα hβ
    hlam_ne hh_ne hμ_ne hα_ne hβ_ne).unique hdim
    (omegaConformal_vectorField_ne_zero hlam hh hα hβ hlam_ne hh_ne hμ_ne hα_ne hβ_ne) h'

/-- Recurrence characterization for `warped3DVectorField` on `(ℝ³, ĝ)` (line 519). -/
theorem isRecurrentWith_omegaConformalWarped3D_iff :
    (gHat).IsRecurrentWith (omegaConformalWarped3DGeneratingForm lam h μ) VW ↔
      (∀ t : ℝ, deriv h t / h t =
        μ t * lam t * deriv (fun s ↦ μ s * lam s) t / (1 + (μ t * lam t) ^ 2)) ∧
      ∃ t₀ : ℝ, deriv (fun s ↦ μ s * lam s) t₀ ≠ 0 := by
  refine ⟨fun hrec ↦ ?_, fun ⟨heq, hderiv⟩ ↦ isRecurrentWith_omegaConformalWarped3D_of_eq hlam hh hμ
    hα hβ hlam_ne hh_ne hμ_ne hα_ne hβ_ne heq hderiv⟩
  obtain ⟨hf0, -⟩ := omegaConformal_unique_sf hlam hh hμ hα hβ hlam_ne hh_ne hμ_ne hα_ne hβ_ne
    hrec.isTorseFormingWith
  have heq : ∀ t : ℝ, deriv h t / h t =
      μ t * lam t * deriv (fun s ↦ μ s * lam s) t / (1 + (μ t * lam t) ^ 2) := fun t ↦ by
    have hval := congrFun hf0 (EuclideanSpace.single 0 t)
    simp only [omegaConformalWarped3DScalar_apply, PiLp.single_apply, ↓reduceIte,
      Pi.zero_apply, mul_eq_zero] at hval
    exact sub_eq_zero.mp (hval.resolve_left (hμ_ne t))
  refine ⟨heq, ?_⟩
  by_contra hnone
  have hnone' : ∀ t₀ : ℝ, deriv (fun s ↦ μ s * lam s) t₀ = 0 := fun t₀ ↦ by
    by_contra ht₀
    exact hnone ⟨t₀, ht₀⟩
  apply hrec.form_ne_zero
  ext x u
  simp [omegaConformalWarped3DGeneratingForm_apply, omegaConformalWarped3DScalar_apply,
    heq (x 0), hnone' (x 0)]

/-- Characterization of `IsRecurrent` for `warped3DVectorField` on `(ℝ³, ĝ)` (line 519). -/
theorem isRecurrent_omegaConformalWarped3D_iff :
    (gHat).IsRecurrent VW ↔
      (∀ t : ℝ, deriv h t / h t =
        μ t * lam t * deriv (fun s ↦ μ s * lam s) t / (1 + (μ t * lam t) ^ 2)) ∧
      ∃ t₀ : ℝ, deriv (fun s ↦ μ s * lam s) t₀ ≠ 0 := by
  refine ⟨fun hrec ↦ ?_, fun ⟨heq, hderiv⟩ ↦ ((gHat).isRecurrent_iff VW).mpr
    ⟨_, isRecurrentWith_omegaConformalWarped3D_of_eq hlam hh hμ hα hβ
      hlam_ne hh_ne hμ_ne hα_ne hβ_ne heq hderiv⟩⟩
  rw [(gHat).isRecurrent_iff] at hrec; obtain ⟨θ', hθ'⟩ := hrec
  obtain ⟨-, hθ_eq⟩ := omegaConformal_unique_sf hlam hh hμ hα hβ hlam_ne hh_ne hμ_ne hα_ne hβ_ne
    hθ'.isTorseFormingWith
  rw [← hθ_eq] at hθ'
  exact (isRecurrentWith_omegaConformalWarped3D_iff hlam hh hμ hα hβ
    hlam_ne hh_ne hμ_ne hα_ne hβ_ne).mp hθ'

/-- **Concircularity criterion (line 519).** -/
theorem isConcircularWith_omegaConformalWarped3D_of_eq
    (heq : ∀ t : ℝ, deriv h t / h t =
      (1 + 2 * (μ t * lam t) ^ 2) / (1 + (μ t * lam t) ^ 2) *
        (deriv (fun s ↦ μ s * lam s) t / (μ t * lam t))) :
    (gHat).IsConcircularWith (omegaConformalWarped3DScalar lam h μ) VW := by
  rw [(gHat).isConcircularWith_def]
  refine ((gHat).isTorseFormingWith_congr_scalar_form (fun _ ↦ rfl) fun x u ↦ ?_).mp
    (isTorseFormingWith_omegaConformalWarped3D hlam hh hμ hα hβ hlam_ne hh_ne hμ_ne hα_ne hβ_ne)
  have hμx := hμ_ne (x 0); have hlamx := hlam_ne (x 0)
  have hpos : 1 + (μ (x 0) * lam (x 0)) ^ 2 ≠ 0 := by positivity
  simp only [omegaConformalWarped3DGeneratingForm_apply, omegaConformalWarped3DScalar_apply,
    heq (x 0), Pi.zero_apply, zero_apply]
  have hz : deriv (fun t ↦ μ t * lam t) (x 0) / (μ (x 0) * lam (x 0)) -
      μ (x 0) * ((1 + 2 * (μ (x 0) * lam (x 0)) ^ 2) / (1 + (μ (x 0) * lam (x 0)) ^ 2) *
          (deriv (fun s ↦ μ s * lam s) (x 0) / (μ (x 0) * lam (x 0))) -
        μ (x 0) * lam (x 0) * deriv (fun t ↦ μ t * lam t) (x 0) /
          (1 + (μ (x 0) * lam (x 0)) ^ 2)) / μ (x 0) = 0 := by field_simp; ring
  rw [hz, zero_mul]

/-- Concircularity characterization for `warped3DVectorField` on `(ℝ³, ĝ)` (line 519). -/
theorem isConcircularWith_omegaConformalWarped3D_iff :
    (gHat).IsConcircularWith (omegaConformalWarped3DScalar lam h μ) VW ↔
      ∀ t : ℝ, deriv h t / h t =
        (1 + 2 * (μ t * lam t) ^ 2) / (1 + (μ t * lam t) ^ 2) *
          (deriv (fun s ↦ μ s * lam s) t / (μ t * lam t)) := by
  refine ⟨fun hconc t ↦ ?_, isConcircularWith_omegaConformalWarped3D_of_eq hlam hh hμ hα hβ
    hlam_ne hh_ne hμ_ne hα_ne hβ_ne⟩
  obtain ⟨-, hθ⟩ := omegaConformal_unique_sf hlam hh hμ hα hβ hlam_ne hh_ne hμ_ne hα_ne hβ_ne
    ((gHat).isConcircularWith_def _ VW |>.mp hconc)
  have hval := congrArg (fun θ : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) y →L[ℝ] ℝ ↦
    θ (EuclideanSpace.single 0 t) (eHat 0 (EuclideanSpace.single 0 t))) hθ
  rw [omegaConformalWarped3DGeneratingForm_apply_frame] at hval
  simp only [↓reduceIte, PiLp.single_apply, omegaConformalWarped3DScalar_apply,
    Pi.zero_apply, zero_apply, mul_eq_zero] at hval
  have hsc := hval.resolve_right (inv_ne_zero (hlam_ne t))
  have hμt := hμ_ne t; have hlamt := hlam_ne t; have hht := hh_ne t
  have hpos : 1 + (μ t * lam t) ^ 2 ≠ 0 := by positivity
  field_simp at hsc ⊢
  linear_combination -hsc

/-- Characterization of `IsConcircular` for `warped3DVectorField` on `(ℝ³, ĝ)` (line 519). -/
theorem isConcircular_omegaConformalWarped3D_iff :
    (gHat).IsConcircular VW ↔
      ∀ t : ℝ, deriv h t / h t =
        (1 + 2 * (μ t * lam t) ^ 2) / (1 + (μ t * lam t) ^ 2) *
          (deriv (fun s ↦ μ s * lam s) t / (μ t * lam t)) := by
  refine ⟨fun hconc ↦ ?_, fun heq ↦ ((gHat).isConcircular_iff VW).mpr
    ⟨_, isConcircularWith_omegaConformalWarped3D_of_eq hlam hh hμ hα hβ
      hlam_ne hh_ne hμ_ne hα_ne hβ_ne heq⟩⟩
  rw [(gHat).isConcircular_iff] at hconc; obtain ⟨f', hf'⟩ := hconc
  obtain ⟨hf_eq, -⟩ := omegaConformal_unique_sf hlam hh hμ hα hβ hlam_ne hh_ne hμ_ne hα_ne hβ_ne
    ((gHat).isConcircularWith_def f' VW |>.mp hf')
  rw [← hf_eq] at hf'
  exact (isConcircularWith_omegaConformalWarped3D_iff hlam hh hμ hα hβ
    hlam_ne hh_ne hμ_ne hα_ne hβ_ne).mp hf'

end OmegaConformalTorseForming

/-- Counterexample refuting the literal line 516 formula (`TorseForming_Deformation.tex:516`)
`∇̂_{ê_i} V = f̂ ê_i + ((μ λ)' / (μ λ) - f̂) V` (even with `X = ê_i`, `u = μ`): both the `1 / μ`
factor on `f̂` in `θ̂` and `dx₀(ê_i)` on `V` are omitted (tested at `λ = 1, h = exp, μ = 2`). -/
theorem exists_omegaConformalWarped3D_ne_literal :
    ∃ (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
      (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h) (hμ : ContDiff ℝ ∞ μ)
      (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
      (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0) (_ : ∀ t, μ t ≠ 0)
      (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0)
      (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3),
      (omegaConformalWarped3DMetric lam h μ α β hlam hh hμ hα hβ
          hlam_ne hh_ne hα_ne hβ_ne).leviCivitaConnection
        (warped3DVectorField lam h μ α β) x (omegaConformalWarped3DFrame lam h μ α β i x) ≠
        omegaConformalWarped3DScalar lam h μ x •
            omegaConformalWarped3DFrame lam h μ α β i x +
          (deriv (fun t ↦ μ t * lam t) (x 0) / (μ (x 0) * lam (x 0)) -
            omegaConformalWarped3DScalar lam h μ x) •
            warped3DVectorField lam h μ α β x := by
  refine ⟨fun _ ↦ 1, Real.exp, fun _ ↦ 2, fun _ _ ↦ 1, fun _ _ ↦ 1,
    contDiff_const, Real.contDiff_exp, contDiff_const, contDiff_const, contDiff_const,
    fun _ ↦ one_ne_zero, Real.exp_ne_zero, fun _ ↦ two_ne_zero,
    fun _ _ ↦ one_ne_zero, fun _ _ ↦ one_ne_zero, 0, 0, fun heq ↦ ?_⟩
  rw [leviCivitaConnection_omegaConformalWarped3D_vectorField
    contDiff_const Real.contDiff_exp contDiff_const contDiff_const contDiff_const
    (fun _ ↦ one_ne_zero) Real.exp_ne_zero (fun _ ↦ two_ne_zero)
    (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero) 0 0] at heq
  have hsc := smul_left_injective ℝ
    (omegaConformal_vectorField_ne_zero contDiff_const Real.contDiff_exp contDiff_const
      contDiff_const (fun _ ↦ one_ne_zero) Real.exp_ne_zero (fun _ ↦ two_ne_zero)
      (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero) 0)
    (add_left_cancel heq)
  simp only [PiLp.zero_apply, omegaConformalWarped3DScalar_apply, mul_one,
    (Real.hasDerivAt_exp (0 : ℝ)).deriv, Real.exp_zero, div_one, deriv_const,
    zero_div] at hsc; norm_num at hsc

/-! ### 3. Concrete Global Benchmarks (Line 519) -/

/-- Warping function `h(t) = √(1 + e^{2t})` yielding a recurrent deformed field (line 519). -/
def benchmarkHRecurrent (t : ℝ) : ℝ := Real.sqrt (1 + Real.exp (2 * t))
/-- Functional unfolding identity for `benchmarkHRecurrent`. -/
theorem benchmarkHRecurrent_def :
    benchmarkHRecurrent = fun t ↦ Real.sqrt (1 + Real.exp (2 * t)) := by rfl
/-- Pointwise evaluation of `benchmarkHRecurrent`. -/
@[simp] theorem benchmarkHRecurrent_apply (t : ℝ) :
    benchmarkHRecurrent t = Real.sqrt (1 + Real.exp (2 * t)) := by rfl
/-- Nowhere-vanishing of `benchmarkHRecurrent`. -/
theorem benchmarkHRecurrent_ne_zero (t : ℝ) : benchmarkHRecurrent t ≠ 0 := by
  rw [benchmarkHRecurrent_apply]; positivity
/-- Smoothness of `benchmarkHRecurrent`. -/
theorem contDiff_benchmarkHRecurrent : ContDiff ℝ ∞ benchmarkHRecurrent :=
  ContDiff.sqrt (contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
    fun _ ↦ by positivity

private lemma hasDerivAt_benchmarkHRecurrent (t : ℝ) :
    HasDerivAt benchmarkHRecurrent
      (Real.exp (2 * t) / Real.sqrt (1 + Real.exp (2 * t))) t := by
  have hd : HasDerivAt (fun s ↦ 1 + Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul 2).exp).const_add 1
  have hsqrt := HasDerivAt.sqrt hd (by positivity)
  have hq : 2 * Real.exp (2 * t) / (2 * Real.sqrt (1 + Real.exp (2 * t))) =
      Real.exp (2 * t) / Real.sqrt (1 + Real.exp (2 * t)) := by
    have hrt : Real.sqrt (1 + Real.exp (2 * t)) ≠ 0 := by positivity
    field_simp
  exact hq ▸ hsqrt

private lemma hasDerivAt_benchmarkHConcircular (t : ℝ) :
    HasDerivAt benchmarkHConcircular
      (Real.exp t * Real.sqrt (1 + Real.exp (2 * t)) +
        Real.exp t * (Real.exp (2 * t) / Real.sqrt (1 + Real.exp (2 * t)))) t := by
  have hd : HasDerivAt (fun s ↦ 1 + Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul 2).exp).const_add 1
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (1 + Real.exp (2 * s)))
      (Real.exp (2 * t) / Real.sqrt (1 + Real.exp (2 * t))) t := by
    have hq : 2 * Real.exp (2 * t) / (2 * Real.sqrt (1 + Real.exp (2 * t))) =
        Real.exp (2 * t) / Real.sqrt (1 + Real.exp (2 * t)) := by
      have hrt : Real.sqrt (1 + Real.exp (2 * t)) ≠ 0 := by positivity
      field_simp
    exact hq ▸ HasDerivAt.sqrt hd (by positivity)
  convert (Real.hasDerivAt_exp t).mul hsqrt using 1
  exact benchmarkHConcircular_def

private lemma deriv_one_mul_exp (t : ℝ) :
    deriv (fun s : ℝ ↦ (1 : ℝ) * Real.exp s) t = Real.exp t := by
  simpa only [one_mul] using (Real.hasDerivAt_exp t).deriv

section Benchmarks

/-- Base-metric properness for the line 519 recurrent benchmark on `(ℝ³, g)`. -/
theorem isProperTorseFormingWith_warped3DVectorField_recurrentBenchmark :
    (warped3DMetric Real.exp benchmarkHRecurrent (fun _ _ ↦ 1) (fun _ _ ↦ 1)
      Real.contDiff_exp contDiff_benchmarkHRecurrent contDiff_const contDiff_const
      Real.exp_ne_zero benchmarkHRecurrent_ne_zero
      (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)).IsProperTorseFormingWith
      (warped3DConformalScalar benchmarkHRecurrent (fun _ ↦ 1))
      (warped3DGeneratingForm Real.exp benchmarkHRecurrent (fun _ ↦ 1))
      (warped3DVectorField Real.exp benchmarkHRecurrent (fun _ ↦ 1)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1)) := by
  refine isProperTorseFormingWith_warped3DVectorField
    Real.contDiff_exp contDiff_benchmarkHRecurrent (contDiff_const (c := (1 : ℝ)))
    contDiff_const contDiff_const Real.exp_ne_zero benchmarkHRecurrent_ne_zero
    (fun _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero) ?_ ?_
  · refine ⟨0, fun h0 ↦ ?_⟩
    rw [(hasDerivAt_benchmarkHRecurrent 0).deriv] at h0
    have : Real.exp 0 / Real.sqrt (1 + Real.exp 0) ≠ 0 := by positivity
    simp at h0
  · refine ⟨Set.univ, isOpen_univ, dense_univ, fun t _ ↦ ?_⟩
    have hfun : (fun s : ℝ ↦ 1 * Real.exp s / benchmarkHRecurrent s) =
        fun s ↦ Real.exp s / benchmarkHRecurrent s := by ext s; simp
    have hne := benchmarkHRecurrent_ne_zero t
    have hdiv : HasDerivAt (fun s : ℝ ↦ Real.exp s / benchmarkHRecurrent s)
        ((Real.exp t * benchmarkHRecurrent t -
            Real.exp t * (Real.exp (2 * t) / Real.sqrt (1 + Real.exp (2 * t)))) /
          benchmarkHRecurrent t ^ 2) t :=
      (Real.hasDerivAt_exp t).div (hasDerivAt_benchmarkHRecurrent t) hne
    rw [hfun, hdiv.deriv]
    have hsq : benchmarkHRecurrent t ^ 2 = 1 + Real.exp (2 * t) := by
      rw [benchmarkHRecurrent_apply]; exact Real.sq_sqrt (by positivity)
    have hnum : Real.exp t * benchmarkHRecurrent t -
        Real.exp t * (Real.exp (2 * t) / Real.sqrt (1 + Real.exp (2 * t))) =
        Real.exp t / benchmarkHRecurrent t := by
      have hrt : Real.sqrt (1 + Real.exp (2 * t)) = benchmarkHRecurrent t := rfl
      rw [hrt]; field_simp; rw [hsq]; ring
    rw [hnum]; exact div_ne_zero (div_ne_zero (Real.exp_ne_zero t) hne) (pow_ne_zero 2 hne)

/-- Concrete global recurrent benchmark (line 519): `V` is recurrent with `dx₀` on `(ℝ³, ĝ)`. -/
theorem isRecurrentWith_omegaConformalWarped3D_benchmark :
    (omegaConformalWarped3DMetric Real.exp benchmarkHRecurrent
      (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) Real.contDiff_exp contDiff_benchmarkHRecurrent
      contDiff_const contDiff_const contDiff_const Real.exp_ne_zero benchmarkHRecurrent_ne_zero
      (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)).IsRecurrentWith
      (fun x ↦ mvfderiv (𝓡 3) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x)
      (warped3DVectorField Real.exp benchmarkHRecurrent (fun _ ↦ 1)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1)) := by
  have hrec := isRecurrentWith_omegaConformalWarped3D_of_eq
    Real.contDiff_exp contDiff_benchmarkHRecurrent (contDiff_const (c := (1 : ℝ)))
    contDiff_const contDiff_const Real.exp_ne_zero benchmarkHRecurrent_ne_zero
    (fun _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)
    (fun t ↦ ?_) ⟨0, ?_⟩
  · have hθ : omegaConformalWarped3DGeneratingForm Real.exp benchmarkHRecurrent (fun _ ↦ 1) =
        fun x ↦ mvfderiv (𝓡 3) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x := by
      ext x u
      rw [omegaConformalWarped3DGeneratingForm_apply, omegaConformalWarped3DScalar_apply,
        (hasDerivAt_benchmarkHRecurrent (x 0)).deriv, benchmarkHRecurrent_apply,
        deriv_one_mul_exp (x 0)]
      have hsq : Real.sqrt (1 + Real.exp (2 * x 0)) ^ 2 = 1 + Real.exp (2 * x 0) :=
        Real.sq_sqrt (by positivity)
      have hexp2 : Real.exp (2 * x 0) = Real.exp (x 0) ^ 2 := by
        rw [sq, ← Real.exp_add, two_mul]
      have hrt_ne : Real.sqrt (1 + Real.exp (2 * x 0)) ≠ 0 := by positivity
      have hexp_ne := Real.exp_ne_zero (x 0); have hpos : 1 + Real.exp (2 * x 0) ≠ 0 := by
        positivity
      simp only [one_mul, div_one]
      have hsc : Real.exp (x 0) / Real.exp (x 0) -
          (Real.exp (2 * x 0) / Real.sqrt (1 + Real.exp (2 * x 0)) /
            Real.sqrt (1 + Real.exp (2 * x 0)) -
          Real.exp (x 0) * Real.exp (x 0) / (1 + Real.exp (x 0) ^ 2)) = 1 := by
        field_simp; rw [hsq, hexp2]; ring
      rw [hsc, one_mul]
    rwa [hθ] at hrec
  · rw [(hasDerivAt_benchmarkHRecurrent t).deriv, benchmarkHRecurrent_apply,
      deriv_one_mul_exp t]
    have hsq : Real.sqrt (1 + Real.exp (2 * t)) ^ 2 = 1 + Real.exp (2 * t) :=
      Real.sq_sqrt (by positivity)
    have hrt_ne : Real.sqrt (1 + Real.exp (2 * t)) ≠ 0 := by positivity
    have hexp2 : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [sq, ← Real.exp_add, two_mul]
    field_simp; rw [hsq, hexp2]; ring
  · simpa only [one_mul, (Real.hasDerivAt_exp (0 : ℝ)).deriv] using Real.exp_ne_zero 0

/-- Existential recurrence statement for the line 519 benchmark on `(ℝ³, ĝ)`. -/
theorem isRecurrent_omegaConformalWarped3D_benchmark :
    (omegaConformalWarped3DMetric Real.exp benchmarkHRecurrent
      (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) Real.contDiff_exp contDiff_benchmarkHRecurrent
      contDiff_const contDiff_const contDiff_const Real.exp_ne_zero benchmarkHRecurrent_ne_zero
      (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)).IsRecurrent
      (warped3DVectorField Real.exp benchmarkHRecurrent (fun _ ↦ 1)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1)) := by
  rw [isRecurrent_iff]
  exact ⟨_, isRecurrentWith_omegaConformalWarped3D_benchmark⟩

/-- Global concircular benchmark (line 519): `V` is concircular with factor `1` on `(ℝ³, ĝ)`. -/
theorem isConcircularWith_omegaConformalWarped3D_benchmark :
    (omegaConformalWarped3DMetric Real.exp benchmarkHConcircular
      (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) Real.contDiff_exp contDiff_benchmarkHConcircular
      contDiff_const contDiff_const contDiff_const Real.exp_ne_zero benchmarkHConcircular_ne_zero
      (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)).IsConcircularWith
      (fun _ ↦ 1)
      (warped3DVectorField Real.exp benchmarkHConcircular (fun _ ↦ 1)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1)) := by
  have hconc := isConcircularWith_omegaConformalWarped3D_of_eq
    Real.contDiff_exp contDiff_benchmarkHConcircular (contDiff_const (c := (1 : ℝ)))
    contDiff_const contDiff_const Real.exp_ne_zero benchmarkHConcircular_ne_zero
    (fun _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero) fun t ↦ ?_
  · have hf : omegaConformalWarped3DScalar Real.exp benchmarkHConcircular (fun _ ↦ 1) =
        fun _ ↦ 1 := by
      ext x
      rw [omegaConformalWarped3DScalar_apply, (hasDerivAt_benchmarkHConcircular (x 0)).deriv,
        benchmarkHConcircular_apply, deriv_one_mul_exp (x 0)]
      have hsq : Real.sqrt (1 + Real.exp (2 * x 0)) ^ 2 = 1 + Real.exp (2 * x 0) :=
        Real.sq_sqrt (by positivity)
      have hexp2 : Real.exp (2 * x 0) = Real.exp (x 0) ^ 2 := by
        rw [sq, ← Real.exp_add, two_mul]
      have hrt_ne : Real.sqrt (1 + Real.exp (2 * x 0)) ≠ 0 := by positivity
      have hexp_ne := Real.exp_ne_zero (x 0); have hpos : 1 + Real.exp (2 * x 0) ≠ 0 := by
        positivity
      simp only [one_mul]; field_simp; rw [hsq, hexp2]; ring
    rwa [hf] at hconc
  · rw [(hasDerivAt_benchmarkHConcircular t).deriv, benchmarkHConcircular_apply,
      deriv_one_mul_exp t]
    have hsq : Real.sqrt (1 + Real.exp (2 * t)) ^ 2 = 1 + Real.exp (2 * t) :=
      Real.sq_sqrt (by positivity)
    have hrt_ne : Real.sqrt (1 + Real.exp (2 * t)) ≠ 0 := by positivity
    have hexp_ne := Real.exp_ne_zero t
    have hexp2 : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [sq, ← Real.exp_add, two_mul]
    field_simp; rw [hsq, hexp2]; ring

/-- Concurrency statement for the line 519 concircular benchmark on `(ℝ³, ĝ)`. -/
theorem isConcurrent_omegaConformalWarped3D_benchmark :
    (omegaConformalWarped3DMetric Real.exp benchmarkHConcircular
      (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) Real.contDiff_exp contDiff_benchmarkHConcircular
      contDiff_const contDiff_const contDiff_const Real.exp_ne_zero benchmarkHConcircular_ne_zero
      (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)).IsConcurrent
      (warped3DVectorField Real.exp benchmarkHConcircular (fun _ ↦ 1)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1)) := by
  rw [isConcurrent_def]
  exact (isConcircularWith_def _ _ _).mp isConcircularWith_omegaConformalWarped3D_benchmark

/-- Existential concircularity statement for the line 519 benchmark on `(ℝ³, ĝ)`. -/
theorem isConcircular_omegaConformalWarped3D_benchmark :
    (omegaConformalWarped3DMetric Real.exp benchmarkHConcircular
      (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) Real.contDiff_exp contDiff_benchmarkHConcircular
      contDiff_const contDiff_const contDiff_const Real.exp_ne_zero benchmarkHConcircular_ne_zero
      (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)).IsConcircular
      (warped3DVectorField Real.exp benchmarkHConcircular (fun _ ↦ 1)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1)) := by
  rw [isConcircular_iff]
  exact ⟨_, isConcircularWith_omegaConformalWarped3D_benchmark⟩

end Benchmarks

end Papers.arxiv_2602_00112
