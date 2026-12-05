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

public import Papers.arxiv_2602_00112.DIsometricDeformation
public import Papers.arxiv_2602_00112.WarpedThreeDimExamples

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Three-Dimensional $\mathcal{D}$-Isometric Warped Diagonal Metric Example

This module formalizes the $\mathcal{D}$-isometric deformation part of Example 2.5 (`\label{EX1}`,
lines 396–417) of Beldjilali Gherici, Bayour Benaoumeur, and Bouzir Habib, *Torse-forming vector
field with certain deformations* (`arXiv:2602.00112v1`), under standard Lean axioms, building on
`Papers.arxiv_2602_00112.DIsometricDeformation` and
`Papers.arxiv_2602_00112.WarpedThreeDimExamples`.

Given smooth nowhere-vanishing `λ, h, μ : ℝ → ℝ` and `α, β : ℝ → ℝ → ℝ` on `ℝ³`, the
`\mathcal{D}`-isometric deformation `ḡ = g.addFlatSq V = g + ω ⊗ ω` of `warped3DMetric` along
`V = μ λ e₀` coincides with `λ² (1 + μ² λ²) dx₀² + h² (α² dx₁² + β² dx₂²)` in orthonormal frame
`(ē₀, ē₁, ē₂) = ((1 + μ² λ²)⁻¹/² e₀, e₁, e₂)`. Using `isTorseFormingWith_addFlatSq_of_grad_eq`
and `warped3D_grad_eq_zero`, we establish torse-forming behavior on `(ℝ³, ḡ)`, evaluate
`∇̄_{ē_i} V`, characterize concircularity, refute the literal line 410 formula, and verify
base-metric properness and deformed concircularity on the line 416 benchmark
`μ = 1`, `λ(x₀) = e^{x₀}`, `h(x₀) = e^{x₀} √(1 + e^{2 x₀})`, `α = β = 1`.

## Main declarations

- Metric, scales, and frame (lines 396–399): `dIsometricWarped3DMetric`,
  `dIsometricWarped3DMetric_def`, `dIsometricWarped3DScale` (`_zero`, `_one`, `_two`,
  `contMDiff_dIsometricWarped3DScale`, `dIsometricWarped3DScale_ne_zero`),
  `dIsometricWarped3DMetric_eq_diagonalRiemannianMetric`, `dIsometricWarped3DMetric_inner`,
  `dIsometricWarped3DFrame`, `dIsometricWarped3DFrame_def`,
  `dIsometricWarped3DMetric_inner_frame`, `dIsometricWarped3DFrame_zero`,
  `dIsometricWarped3DFrame_one_two`.
- Levi-Civita connection (lines 401–406):
  `leviCivitaConnection_dIsometricWarped3DFrame_00` .. `_22`.
- Torse-forming & concircular analysis (lines 408–414): `dIsometricWarped3DGeneratingForm`
  (`_eq`, `_apply`, `_apply_frame`), `isTorseFormingWith_dIsometricWarped3D`,
  `leviCivitaConnection_dIsometricWarped3D_vectorField`,
  `isConcircularWith_dIsometricWarped3D_of_eq`, `isConcircularWith_dIsometricWarped3D_iff`,
  `isConcircular_dIsometricWarped3D_iff`, `exists_dIsometricWarped3D_ne_literal`.
- Benchmark (line 416): `benchmarkHConcircular` (`_def`, `_apply`, `_ne_zero`,
  `contDiff_benchmarkHConcircular`),
  `isProperTorseFormingWith_warped3DVectorField_concircularBenchmark`,
  `isConcircularWith_dIsometricWarped3D_benchmark`, `isConcircular_dIsometricWarped3D_benchmark`.

## Formalization notes

- Line 402 prints `\overline{\nabla}_{e_2} \overline{e}_2` (with unbarred `e_2`);
  `leviCivitaConnection_dIsometricWarped3DFrame_11` uses the deformed frame vector `ē₁`.
- Line 410 omits `dx(\overline{e}_i)` (so the `V`-term vanishes for `i = 2, 3`) and writes
  coefficient `μ³ λ²` instead of `(λ √(1 + μ² λ²))⁻¹` for `i = 1`;
  `leviCivitaConnection_dIsometricWarped3D_vectorField` gives the exact formula and
  `exists_dIsometricWarped3D_ne_literal` refutes the literal line 410 expression.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_00112

open Bundle ContMDiffRiemannianMetric Manifold TopologicalSpace VectorField
open scoped Bundle ContDiff Manifold Topology

/-! ### 1. Deformed Metric, Diagonal Scales, and Orthonormal Frame (Lines 396–399) -/

private def warpFactor (lam μ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (1 + (μ t * lam t) ^ 2)

private lemma warpFactor_ne_zero (lam μ : ℝ → ℝ) (t : ℝ) : warpFactor lam μ t ≠ 0 :=
  (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma contDiff_warpFactor {lam μ : ℝ → ℝ}
    (hlam : ContDiff ℝ ∞ lam) (hμ : ContDiff ℝ ∞ μ) :
    ContDiff ℝ ∞ (warpFactor lam μ) :=
  (contDiff_const.add ((hμ.mul hlam).pow 2)).sqrt fun _ ↦ by positivity

/-- The `\mathcal{D}`-isometric deformation `ḡ = g.addFlatSq V = g + ω ⊗ ω` of `warped3DMetric`. -/
def dIsometricWarped3DMetric (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h) (hμ : ContDiff ℝ ∞ μ)
    (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
    (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0)
    (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0) :
    ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace (𝓡 3) x) :=
  (warped3DMetric lam h α β hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne).addFlatSq
    (warped3DVectorField lam h μ α β)
    (contMDiff_warped3DVectorField hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne)

/-- Unfolding identity for `dIsometricWarped3DMetric`. -/
theorem dIsometricWarped3DMetric_def (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h) (hμ : ContDiff ℝ ∞ μ)
    (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
    (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0)
    (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0) :
    dIsometricWarped3DMetric lam h μ α β hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne =
      (warped3DMetric lam h α β hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne).addFlatSq
        (warped3DVectorField lam h μ α β)
        (contMDiff_warped3DVectorField hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne) := by rfl

/-- Diagonal scales `(λ(x₀) √(1 + μ(x₀)² λ(x₀)²), h(x₀) α(x₁, x₂), h(x₀) β(x₁, x₂))` of `ḡ`. -/
def dIsometricWarped3DScale (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ) :
    Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ
  | 0 => fun x ↦ lam (x 0) * warpFactor lam μ (x 0)
  | 1 => fun x ↦ h (x 0) * α (x 1) (x 2)
  | 2 => fun x ↦ h (x 0) * β (x 1) (x 2)

/-- Zeroth coordinate scale of `dIsometricWarped3DScale`. -/
@[simp] theorem dIsometricWarped3DScale_zero (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    dIsometricWarped3DScale lam h μ α β 0 x =
      lam (x 0) * Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2) := by rfl

/-- First coordinate scale of `dIsometricWarped3DScale`. -/
@[simp] theorem dIsometricWarped3DScale_one (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    dIsometricWarped3DScale lam h μ α β 1 x = h (x 0) * α (x 1) (x 2) := by rfl

/-- Second coordinate scale of `dIsometricWarped3DScale`. -/
@[simp] theorem dIsometricWarped3DScale_two (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    dIsometricWarped3DScale lam h μ α β 2 x = h (x 0) * β (x 1) (x 2) := by rfl

/-- Smoothness of `dIsometricWarped3DScale`. -/
theorem contMDiff_dIsometricWarped3DScale {lam h μ : ℝ → ℝ} {α β : ℝ → ℝ → ℝ}
    (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h) (hμ : ContDiff ℝ ∞ μ)
    (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
    (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (dIsometricWarped3DScale lam h μ α β i) := by
  fin_cases i
  · exact warped3D_contMDiff_of_coord0 (hlam.mul (contDiff_warpFactor hlam hμ))
  · exact (warped3D_contMDiff_of_coord0 hh).mul (warped3D_contMDiff_of_coord12 hα)
  · exact (warped3D_contMDiff_of_coord0 hh).mul (warped3D_contMDiff_of_coord12 hβ)

/-- Nowhere-vanishing of `dIsometricWarped3DScale`. -/
theorem dIsometricWarped3DScale_ne_zero {lam h μ : ℝ → ℝ} {α β : ℝ → ℝ → ℝ}
    (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0)
    (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0)
    (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    dIsometricWarped3DScale lam h μ α β i x ≠ 0 := by
  fin_cases i
  · exact mul_ne_zero (hlam_ne _) (warpFactor_ne_zero lam μ _)
  · exact mul_ne_zero (hh_ne _) (hα_ne _ _)
  · exact mul_ne_zero (hh_ne _) (hβ_ne _ _)

/-- Orthonormal frame `(ē₀, ē₁, ē₂) = ((1 + μ² λ²)⁻¹/² e₀, e₁, e₂)` of `ḡ` (line 399). -/
def dIsometricWarped3DFrame (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : TangentSpace (𝓡 3) x :=
  diagonalFrame (dIsometricWarped3DScale lam h μ α β) i x

/-- Unfolding identity for `dIsometricWarped3DFrame`. -/
theorem dIsometricWarped3DFrame_def (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    dIsometricWarped3DFrame lam h μ α β i x =
      diagonalFrame (dIsometricWarped3DScale lam h μ α β) i x := by rfl

section DIsometricMetricProps

variable (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
  (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h) (hμ : ContDiff ℝ ∞ μ)
  (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
  (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0)
  (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0)
include hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne

/-- `dIsometricWarped3DMetric` coincides with the diagonal Riemannian metric of scales
`dIsometricWarped3DScale`. -/
theorem dIsometricWarped3DMetric_eq_diagonalRiemannianMetric :
    dIsometricWarped3DMetric lam h μ α β hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne =
      diagonalRiemannianMetric (dIsometricWarped3DScale lam h μ α β)
        (contMDiff_dIsometricWarped3DScale hlam hh hμ hα hβ)
        (dIsometricWarped3DScale_ne_zero hlam_ne hh_ne hα_ne hβ_ne) := by
  apply ContMDiffRiemannianMetric.ext
  intro x u w
  rw [dIsometricWarped3DMetric_def]
  refine (addFlatSq_inner _ _ _ x u w).trans ?_
  have hrhs : (diagonalRiemannianMetric (dIsometricWarped3DScale lam h μ α β)
        (contMDiff_dIsometricWarped3DScale hlam hh hμ hα hβ)
        (dIsometricWarped3DScale_ne_zero hlam_ne hh_ne hα_ne hβ_ne)).inner x u w =
      lam (x 0) ^ 2 * (1 + (μ (x 0) * lam (x 0)) ^ 2) *
          ((tangentSpaceCastModel (𝓡 3) x u) 0 * (tangentSpaceCastModel (𝓡 3) x w) 0) +
        (h (x 0) * α (x 1) (x 2)) ^ 2 *
          ((tangentSpaceCastModel (𝓡 3) x u) 1 * (tangentSpaceCastModel (𝓡 3) x w) 1) +
        (h (x 0) * β (x 1) (x 2)) ^ 2 *
          ((tangentSpaceCastModel (𝓡 3) x u) 2 * (tangentSpaceCastModel (𝓡 3) x w) 2) := by
    rw [diagonalRiemannianMetric_inner, Fin.sum_univ_three, dIsometricWarped3DScale_zero,
      dIsometricWarped3DScale_one, dIsometricWarped3DScale_two, mul_pow,
      Real.sq_sqrt (by positivity)]
  rw [hrhs]
  have hflat : ∀ v : TangentSpace (𝓡 3) x,
      (warped3DMetric lam h α β hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne).flat
        (warped3DVectorField lam h μ α β) x v =
      μ (x 0) * lam (x 0) ^ 2 * (tangentSpaceCastModel (𝓡 3) x v) 0 := by
    intro v
    have hlamx := hlam_ne (x 0)
    rw [flat_apply, warped3DMetric_inner, warped3DVectorField_apply, warped3DFrame_def,
      diagonalFrame_def, warped3DScale_zero, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    simp only [PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, one_ne_zero,
      show (2 : Fin 3) ≠ 0 by decide, smul_eq_mul, mul_one, mul_zero, zero_mul, add_zero]
    field_simp
  rw [hflat u, hflat w, warped3DMetric_inner]
  ring

/-- Explicit coordinate inner product
`ḡ = λ² (1 + μ² λ²) dx₀² + h² (α² dx₁² + β² dx₂²)` of `dIsometricWarped3DMetric` (line 397). -/
theorem dIsometricWarped3DMetric_inner
    (x : EuclideanSpace ℝ (Fin 3)) (u w : TangentSpace (𝓡 3) x) :
    (dIsometricWarped3DMetric lam h μ α β hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne).inner
        x u w =
      lam (x 0) ^ 2 * (1 + μ (x 0) ^ 2 * lam (x 0) ^ 2) *
          ((tangentSpaceCastModel (𝓡 3) x u) 0 * (tangentSpaceCastModel (𝓡 3) x w) 0) +
        h (x 0) ^ 2 *
          (α (x 1) (x 2) ^ 2 *
              ((tangentSpaceCastModel (𝓡 3) x u) 1 * (tangentSpaceCastModel (𝓡 3) x w) 1) +
            β (x 1) (x 2) ^ 2 *
              ((tangentSpaceCastModel (𝓡 3) x u) 2 * (tangentSpaceCastModel (𝓡 3) x w) 2)) := by
  rw [dIsometricWarped3DMetric_eq_diagonalRiemannianMetric, diagonalRiemannianMetric_inner,
    Fin.sum_univ_three, dIsometricWarped3DScale_zero, dIsometricWarped3DScale_one,
    dIsometricWarped3DScale_two, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- Orthonormality `ḡ(ē_i, ē_j) = δ_{ij}` of `dIsometricWarped3DFrame` (line 399). -/
theorem dIsometricWarped3DMetric_inner_frame (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    (dIsometricWarped3DMetric lam h μ α β hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne).inner x
      (dIsometricWarped3DFrame lam h μ α β i x) (dIsometricWarped3DFrame lam h μ α β j x) =
      if i = j then 1 else 0 := by
  simp only [dIsometricWarped3DMetric_eq_diagonalRiemannianMetric, dIsometricWarped3DFrame_def]
  exact diagonalRiemannianMetric_inner_diagonalFrame _ _ _ x i j

end DIsometricMetricProps

/-- Relation `ē₀ = (1 + μ² λ²)⁻¹/² • e₀` (line 399). -/
theorem dIsometricWarped3DFrame_zero (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    dIsometricWarped3DFrame lam h μ α β 0 x =
      (Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2))⁻¹ • warped3DFrame lam h α β 0 x := by
  rw [dIsometricWarped3DFrame_def, warped3DFrame_def, diagonalFrame_def, diagonalFrame_def,
    dIsometricWarped3DScale_zero, warped3DScale_zero, ← map_smul, smul_smul, mul_inv_rev]

/-- Relation `ē₁ = e₁` and `ē₂ = e₂` (line 399). -/
theorem dIsometricWarped3DFrame_one_two (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    dIsometricWarped3DFrame lam h μ α β 1 x = warped3DFrame lam h α β 1 x ∧
      dIsometricWarped3DFrame lam h μ α β 2 x = warped3DFrame lam h α β 2 x := by
  constructor <;>
    simp only [dIsometricWarped3DFrame_def, warped3DFrame_def, diagonalFrame_def,
      dIsometricWarped3DScale_one, dIsometricWarped3DScale_two,
      warped3DScale_one, warped3DScale_two]

/-! ### 2. Levi-Civita Connection of `ḡ` in `dIsometricWarped3DFrame` (Lines 401–406) -/

private lemma dIsometricWarped3DScale_eq0 (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ) :
    dIsometricWarped3DScale lam h μ α β 0 = fun y ↦ lam (y 0) * warpFactor lam μ (y 0) := rfl

private lemma dIsometricWarped3DScale_eq1 (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ) :
    dIsometricWarped3DScale lam h μ α β 1 = fun y ↦ h (y 0) * α (y 1) (y 2) := rfl

private lemma dIsometricWarped3DScale_eq2 (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ) :
    dIsometricWarped3DScale lam h μ α β 2 = fun y ↦ h (y 0) * β (y 1) (y 2) := rfl

section DIsometricConnection

variable {lam h μ : ℝ → ℝ} {α β : ℝ → ℝ → ℝ}
  (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h) (hμ : ContDiff ℝ ∞ μ)
  (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
  (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0)
  (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0)
include hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne

local notation "gBar" =>
  dIsometricWarped3DMetric lam h μ α β hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne
local notation "eBar" => dIsometricWarped3DFrame lam h μ α β

private lemma dIsometric_lc_frame (j i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    (gBar).leviCivitaConnection (eBar j) x (eBar i x) =
      (let _ : RiemannianBundle (fun y : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace (𝓡 3) y) :=
        ⟨(diagonalRiemannianMetric (dIsometricWarped3DScale lam h μ α β)
          (contMDiff_dIsometricWarped3DScale hlam hh hμ hα hβ)
          (dIsometricWarped3DScale_ne_zero hlam_ne hh_ne hα_ne hβ_ne)).toRiemannianMetric⟩;
       CovariantDerivative.leviCivitaConnection (𝓡 3) _
         (diagonalFrame (dIsometricWarped3DScale lam h μ α β) j) x
         (diagonalFrame (dIsometricWarped3DScale lam h μ α β) i x)) := by
  rw [dIsometricWarped3DMetric_eq_diagonalRiemannianMetric,
    ContMDiffRiemannianMetric.leviCivitaConnection_def]
  rfl

private lemma dIsometric_lc_ne {j i : Fin 3} (hij : i ≠ j) (x : EuclideanSpace ℝ (Fin 3)) :
    (gBar).leviCivitaConnection (eBar j) x (eBar i x) =
      (coordPartial j (dIsometricWarped3DScale lam h μ α β i) x /
        (dIsometricWarped3DScale lam h μ α β i x *
          dIsometricWarped3DScale lam h μ α β j x)) • eBar i x := by
  rw [dIsometric_lc_frame hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne,
    leviCivitaConnection_diagonalFrame_of_ne
      (contMDiff_dIsometricWarped3DScale hlam hh hμ hα hβ)
      (dIsometricWarped3DScale_ne_zero hlam_ne hh_ne hα_ne hβ_ne) hij x]
  rfl

/-- Covariant derivative `∇̄_{ē₀} ē₀ = 0` for `ḡ`. -/
theorem leviCivitaConnection_dIsometricWarped3DFrame_00 (x : EuclideanSpace ℝ (Fin 3)) :
    (gBar).leviCivitaConnection (eBar 0) x (eBar 0 x) = 0 := by
  rw [dIsometric_lc_frame hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne,
    leviCivitaConnection_diagonalFrame_zero_zero
      (contMDiff_dIsometricWarped3DScale hlam hh hμ hα hβ)
      (dIsometricWarped3DScale_ne_zero hlam_ne hh_ne hα_ne hβ_ne) x,
    dIsometricWarped3DScale_eq0]
  simp [warped3D_coordPartial_of_coord0 (hlam.mul (contDiff_warpFactor hlam hμ))]

/-- Covariant derivative `∇̄_{ē₀} ē₁ = 0` for `ḡ`. -/
theorem leviCivitaConnection_dIsometricWarped3DFrame_01 (x : EuclideanSpace ℝ (Fin 3)) :
    (gBar).leviCivitaConnection (eBar 1) x (eBar 0 x) = 0 := by
  rw [dIsometric_lc_ne hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne (by decide),
    dIsometricWarped3DScale_eq0]
  simp [warped3D_coordPartial_of_coord0 (hlam.mul (contDiff_warpFactor hlam hμ))]

/-- Covariant derivative `∇̄_{ē₀} ē₂ = 0` for `ḡ`. -/
theorem leviCivitaConnection_dIsometricWarped3DFrame_02 (x : EuclideanSpace ℝ (Fin 3)) :
    (gBar).leviCivitaConnection (eBar 2) x (eBar 0 x) = 0 := by
  rw [dIsometric_lc_ne hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne (by decide),
    dIsometricWarped3DScale_eq0]
  simp [warped3D_coordPartial_of_coord0 (hlam.mul (contDiff_warpFactor hlam hμ))]

/-- Nonzero Levi-Civita connection component `∇̄_{ē₁} ē₀` of `ḡ` (line 402). -/
theorem leviCivitaConnection_dIsometricWarped3DFrame_10 (x : EuclideanSpace ℝ (Fin 3)) :
    (gBar).leviCivitaConnection (eBar 0) x (eBar 1 x) =
      (deriv h (x 0) /
          (lam (x 0) * h (x 0) * Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2))) •
        eBar 1 x := by
  rw [dIsometric_lc_ne hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne (by decide),
    dIsometricWarped3DScale_eq0, dIsometricWarped3DScale_eq1,
    warped3D_coordPartial_mul_coord0_coord12 hh hα]
  have hαx := hα_ne (x 1) (x 2)
  simp only [↓reduceIte, zero_ne_one, show (0 : Fin 3) ≠ 2 by decide, mul_zero, add_zero,
    warpFactor]
  congr 1; field_simp

/-- Nonzero Levi-Civita connection component `∇̄_{ē₁} ē₁` of `ḡ` (line 402, correcting the
unbarred subscript typo `\overline{\nabla}_{e_2}`). -/
theorem leviCivitaConnection_dIsometricWarped3DFrame_11 (x : EuclideanSpace ℝ (Fin 3)) :
    (gBar).leviCivitaConnection (eBar 1) x (eBar 1 x) =
      -((deriv h (x 0) /
            (lam (x 0) * h (x 0) * Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2))) •
          eBar 0 x) -
        (deriv (fun s ↦ α (x 1) s) (x 2) /
          (α (x 1) (x 2) * β (x 1) (x 2) * h (x 0))) • eBar 2 x := by
  rw [dIsometric_lc_frame hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne,
    leviCivitaConnection_diagonalFrame_one_one
      (contMDiff_dIsometricWarped3DScale hlam hh hμ hα hβ)
      (dIsometricWarped3DScale_ne_zero hlam_ne hh_ne hα_ne hβ_ne) x,
    dIsometricWarped3DScale_eq0, dIsometricWarped3DScale_eq1, dIsometricWarped3DScale_eq2,
    warped3D_coordPartial_mul_coord0_coord12 hh hα,
    warped3D_coordPartial_mul_coord0_coord12 hh hα]
  have hhx := hh_ne (x 0); have hαx := hα_ne (x 1) (x 2)
  simp only [↓reduceIte, zero_ne_one, show (0 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    mul_zero, zero_mul, add_zero, zero_add, warpFactor, dIsometricWarped3DFrame_def]
  congr 1
  · congr 2; field_simp
  · congr 1; field_simp

/-- Nonzero Levi-Civita connection component `∇̄_{ē₁} ē₂` of `ḡ` (line 403). -/
theorem leviCivitaConnection_dIsometricWarped3DFrame_12 (x : EuclideanSpace ℝ (Fin 3)) :
    (gBar).leviCivitaConnection (eBar 2) x (eBar 1 x) =
      (deriv (fun s ↦ α (x 1) s) (x 2) /
        (α (x 1) (x 2) * β (x 1) (x 2) * h (x 0))) • eBar 1 x := by
  rw [dIsometric_lc_ne hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne (by decide),
    dIsometricWarped3DScale_eq1, dIsometricWarped3DScale_eq2,
    warped3D_coordPartial_mul_coord0_coord12 hh hα]
  have hhx := hh_ne (x 0)
  simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
    zero_mul, zero_add]
  congr 1; field_simp

/-- Nonzero Levi-Civita connection component `∇̄_{ē₂} ē₀` of `ḡ` (line 404). -/
theorem leviCivitaConnection_dIsometricWarped3DFrame_20 (x : EuclideanSpace ℝ (Fin 3)) :
    (gBar).leviCivitaConnection (eBar 0) x (eBar 2 x) =
      (deriv h (x 0) /
          (lam (x 0) * h (x 0) * Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2))) •
        eBar 2 x := by
  rw [dIsometric_lc_ne hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne (by decide),
    dIsometricWarped3DScale_eq0, dIsometricWarped3DScale_eq2,
    warped3D_coordPartial_mul_coord0_coord12 hh hβ]
  have hβx := hβ_ne (x 1) (x 2)
  simp only [↓reduceIte, zero_ne_one, show (0 : Fin 3) ≠ 2 by decide, mul_zero, add_zero,
    warpFactor]
  congr 1; field_simp

/-- Nonzero Levi-Civita connection component `∇̄_{ē₂} ē₁` of `ḡ` (line 405). -/
theorem leviCivitaConnection_dIsometricWarped3DFrame_21 (x : EuclideanSpace ℝ (Fin 3)) :
    (gBar).leviCivitaConnection (eBar 1) x (eBar 2 x) =
      (deriv (fun t ↦ β t (x 2)) (x 1) /
        (α (x 1) (x 2) * β (x 1) (x 2) * h (x 0))) • eBar 2 x := by
  rw [dIsometric_lc_ne hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne (by decide),
    dIsometricWarped3DScale_eq1, dIsometricWarped3DScale_eq2,
    warped3D_coordPartial_mul_coord0_coord12 hh hβ]
  have hhx := hh_ne (x 0)
  simp only [one_ne_zero, ↓reduceIte, zero_mul, zero_add]
  congr 1; field_simp

/-- Nonzero Levi-Civita connection component `∇̄_{ē₂} ē₂` of `ḡ` (line 405). -/
theorem leviCivitaConnection_dIsometricWarped3DFrame_22 (x : EuclideanSpace ℝ (Fin 3)) :
    (gBar).leviCivitaConnection (eBar 2) x (eBar 2 x) =
      -((deriv h (x 0) /
            (lam (x 0) * h (x 0) * Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2))) •
          eBar 0 x) -
        (deriv (fun t ↦ β t (x 2)) (x 1) /
          (α (x 1) (x 2) * β (x 1) (x 2) * h (x 0))) • eBar 1 x := by
  rw [dIsometric_lc_frame hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne,
    leviCivitaConnection_diagonalFrame_two_two
      (contMDiff_dIsometricWarped3DScale hlam hh hμ hα hβ)
      (dIsometricWarped3DScale_ne_zero hlam_ne hh_ne hα_ne hβ_ne) x,
    dIsometricWarped3DScale_eq0, dIsometricWarped3DScale_eq1, dIsometricWarped3DScale_eq2,
    warped3D_coordPartial_mul_coord0_coord12 hh hβ,
    warped3D_coordPartial_mul_coord0_coord12 hh hβ]
  have hhx := hh_ne (x 0); have hβx := hβ_ne (x 1) (x 2)
  simp only [↓reduceIte, zero_ne_one, show (0 : Fin 3) ≠ 2 by decide, one_ne_zero,
    mul_zero, zero_mul, add_zero, zero_add, warpFactor, dIsometricWarped3DFrame_def]
  congr 1
  · congr 2; field_simp
  · congr 1; field_simp

end DIsometricConnection

/-! ### 3. Torse-Forming and Concircular Characterization on `(ℝ³, ḡ)` (Lines 408–414) -/

/-- Generating one-form of `V = μ λ e₀` on `(ℝ³, ḡ)`:
`θ̄_x = (((1 + 2 μ² λ²) / (1 + μ² λ²)) ((μ λ)' / (μ λ)) - h' / h) dx₀`. -/
def dIsometricWarped3DGeneratingForm (lam h μ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : TangentSpace (𝓡 3) x →L[ℝ] ℝ :=
  ((1 + 2 * (μ (x 0) * lam (x 0)) ^ 2) / (1 + (μ (x 0) * lam (x 0)) ^ 2) *
      (deriv (fun t ↦ μ t * lam t) (x 0) / (μ (x 0) * lam (x 0))) -
    deriv h (x 0) / h (x 0)) • mvfderiv (𝓡 3) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x

/-- Pointwise unfolding identity for `dIsometricWarped3DGeneratingForm`. -/
theorem dIsometricWarped3DGeneratingForm_eq (lam h μ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    dIsometricWarped3DGeneratingForm lam h μ x =
      ((1 + 2 * (μ (x 0) * lam (x 0)) ^ 2) / (1 + (μ (x 0) * lam (x 0)) ^ 2) *
          (deriv (fun t ↦ μ t * lam t) (x 0) / (μ (x 0) * lam (x 0))) -
        deriv h (x 0) / h (x 0)) • mvfderiv (𝓡 3) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x :=
  by rfl

/-- Evaluation of `dIsometricWarped3DGeneratingForm` on any tangent vector. -/
@[simp] theorem dIsometricWarped3DGeneratingForm_apply (lam h μ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (u : TangentSpace (𝓡 3) x) :
    dIsometricWarped3DGeneratingForm lam h μ x u =
      ((1 + 2 * (μ (x 0) * lam (x 0)) ^ 2) / (1 + (μ (x 0) * lam (x 0)) ^ 2) *
          (deriv (fun t ↦ μ t * lam t) (x 0) / (μ (x 0) * lam (x 0))) -
        deriv h (x 0) / h (x 0)) *
        mvfderiv (𝓡 3) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x u := by rfl

/-- Evaluation of `dIsometricWarped3DGeneratingForm` on `dIsometricWarped3DFrame`. -/
theorem dIsometricWarped3DGeneratingForm_apply_frame (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    dIsometricWarped3DGeneratingForm lam h μ x (dIsometricWarped3DFrame lam h μ α β i x) =
      if i = 0 then
        ((1 + 2 * (μ (x 0) * lam (x 0)) ^ 2) / (1 + (μ (x 0) * lam (x 0)) ^ 2) *
            (deriv (fun t ↦ μ t * lam t) (x 0) / (μ (x 0) * lam (x 0))) -
          deriv h (x 0) / h (x 0)) *
          (lam (x 0) * Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2))⁻¹
      else 0 := by
  rw [dIsometricWarped3DGeneratingForm_apply, dIsometricWarped3DFrame_def,
    mvfderiv_diagonalFrame, coordPartial_coord]
  fin_cases i <;> simp

private lemma dIsometric_vectorField_ne_zero
    {lam h μ : ℝ → ℝ} {α β : ℝ → ℝ → ℝ}
    (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h)
    (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
    (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0) (hμ_ne : ∀ t, μ t ≠ 0)
    (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    warped3DVectorField lam h μ α β x ≠ 0 :=
  (warped3DMetric lam h α β hlam hh hα hβ hlam_ne hh_ne hα_ne
    hβ_ne).ne_zero_of_flat_self_eq_exp_two_mul
    (flat_warped3DVectorField_self_eq_exp lam h μ α β hlam hh hα hβ
      hlam_ne hh_ne hμ_ne hα_ne hβ_ne) x

section DIsometricTorseForming

variable {lam h μ : ℝ → ℝ} {α β : ℝ → ℝ → ℝ}
  (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h) (hμ : ContDiff ℝ ∞ μ)
  (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
  (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0) (hμ_ne : ∀ t, μ t ≠ 0)
  (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0)
include hlam hh hμ hα hβ hlam_ne hh_ne hμ_ne hα_ne hβ_ne

local notation "gW" => warped3DMetric lam h α β hlam hh hα hβ hlam_ne hh_ne hα_ne hβ_ne
local notation "gBar" =>
  dIsometricWarped3DMetric lam h μ α β hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne
local notation "eBar" => dIsometricWarped3DFrame lam h μ α β
local notation "VW" => warped3DVectorField lam h μ α β

omit hμ hμ_ne in
private lemma warped3DMetric_flat_vectorField
    (x : EuclideanSpace ℝ (Fin 3)) (u : TangentSpace (𝓡 3) x) :
    (gW).flat VW x u =
      (μ (x 0) * lam (x 0) ^ 2) * mvfderiv (𝓡 3) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x u := by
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

/-- `warped3DVectorField` is torse-forming on `(ℝ³, ḡ)` with conformal scalar `μ h' / h` and
generating one-form `dIsometricWarped3DGeneratingForm` (lines 408–410), deduced from
`isTorseFormingWith_addFlatSq_of_grad_eq` and `warped3D_grad_eq_zero`. -/
theorem isTorseFormingWith_dIsometricWarped3D :
    (gBar).IsTorseFormingWith (warped3DConformalScalar h μ)
      (dIsometricWarped3DGeneratingForm lam h μ) VW := by
  have htf := isTorseFormingWith_addFlatSq_of_grad_eq gW
    (contMDiff_warped3DVectorField hlam hh hμ hα hβ hlam_ne hh_ne hα_ne hβ_ne)
    (isTorseFormingWith_warped3DVectorField hlam hh hμ hα hβ hlam_ne hh_ne hμ_ne hα_ne hβ_ne)
    (flat_warped3DVectorField_self_eq_exp lam h μ α β hlam hh hα hβ
      hlam_ne hh_ne hμ_ne hα_ne hβ_ne)
    (warped3D_grad_eq_zero lam h μ α β hlam hh hμ hα hβ hlam_ne hh_ne hμ_ne hα_ne hβ_ne)
  rw [← dIsometricWarped3DMetric_def (hμ := hμ)] at htf
  refine ((gBar).isTorseFormingWith_congr_scalar_form (fun _ ↦ rfl) fun x u ↦ ?_).mp htf
  have hexp : Real.exp (2 * warped3DLogNorm lam μ x) = (μ (x 0) * lam (x 0)) ^ 2 := by
    rw [← flat_warped3DVectorField_self_eq_exp lam h μ α β hlam hh hα hβ
      hlam_ne hh_ne hμ_ne hα_ne hβ_ne x, flat_apply, warped3DMetric_inner_warped3DVectorField_self]
  have hexp_neg : Real.exp (-2 * warped3DLogNorm lam μ x) = ((μ (x 0) * lam (x 0)) ^ 2)⁻¹ := by
    rw [show -2 * warped3DLogNorm lam μ x = -(2 * warped3DLogNorm lam μ x) by ring,
      Real.exp_neg, hexp]
  have hlamx := hlam_ne (x 0); have hhx := hh_ne (x 0); have hμx := hμ_ne (x 0)
  simp only [smul_apply, smul_eq_mul, hexp, hexp_neg,
    mvfderiv_warped3DLogNorm_vectorField lam h μ α β hlam hμ hlam_ne hμ_ne x,
    warped3DConformalScalar_apply, warped3DMetric_flat_vectorField hlam hh hα hβ
      hlam_ne hh_ne hα_ne hβ_ne x u, dIsometricWarped3DGeneratingForm_apply]
  rw [← mul_assoc _ _ (mvfderiv (𝓡 3) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x u)]
  congr 1
  rw [show (1 + 2 * (μ (x 0) * lam (x 0)) ^ 2) / (1 + (μ (x 0) * lam (x 0)) ^ 2) *
      (deriv (fun x ↦ μ x * lam x) (x 0) / lam (x 0)) -
      μ (x 0) * deriv h (x 0) / h (x 0) =
    ((1 + 2 * (μ (x 0) * lam (x 0)) ^ 2) / (1 + (μ (x 0) * lam (x 0)) ^ 2) *
      (deriv (fun t ↦ μ t * lam t) (x 0) / (μ (x 0) * lam (x 0))) -
      deriv h (x 0) / h (x 0)) * μ (x 0) by
    have h1 : 1 + (μ (x 0) * lam (x 0)) ^ 2 ≠ 0 := by positivity
    field_simp]
  calc
    ((μ (x 0) * lam (x 0)) ^ 2)⁻¹ *
          ((((1 + 2 * (μ (x 0) * lam (x 0)) ^ 2) / (1 + (μ (x 0) * lam (x 0)) ^ 2) *
              (deriv (fun t ↦ μ t * lam t) (x 0) / (μ (x 0) * lam (x 0))) -
            deriv h (x 0) / h (x 0)) * μ (x 0))) *
        (μ (x 0) * lam (x 0) ^ 2)
      = ((1 + 2 * (μ (x 0) * lam (x 0)) ^ 2) / (1 + (μ (x 0) * lam (x 0)) ^ 2) *
            (deriv (fun t ↦ μ t * lam t) (x 0) / (μ (x 0) * lam (x 0))) -
          deriv h (x 0) / h (x 0)) *
        (((μ (x 0) * lam (x 0)) ^ 2)⁻¹ * (μ (x 0) * lam (x 0)) ^ 2) := by ring
    _ = (1 + 2 * (μ (x 0) * lam (x 0)) ^ 2) / (1 + (μ (x 0) * lam (x 0)) ^ 2) *
          (deriv (fun t ↦ μ t * lam t) (x 0) / (μ (x 0) * lam (x 0))) -
        deriv h (x 0) / h (x 0) := by
      rw [inv_mul_cancel₀ (pow_ne_zero 2 (mul_ne_zero hμx hlamx)), mul_one]

/-- Evaluation of `∇̄_{ē_i} V` in `dIsometricWarped3DFrame` (line 410, corrected). -/
theorem leviCivitaConnection_dIsometricWarped3D_vectorField
    (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    (gBar).leviCivitaConnection VW x (eBar i x) =
      (μ (x 0) * deriv h (x 0) / h (x 0)) • eBar i x +
        (if i = 0 then
          (((1 + 2 * (μ (x 0) * lam (x 0)) ^ 2) / (1 + (μ (x 0) * lam (x 0)) ^ 2) *
              (deriv (fun t ↦ μ t * lam t) (x 0) / (μ (x 0) * lam (x 0))) -
            deriv h (x 0) / h (x 0)) /
            (lam (x 0) * Real.sqrt (1 + (μ (x 0) * lam (x 0)) ^ 2))) • VW x
        else 0) := by
  rw [(isTorseFormingWith_dIsometricWarped3D hlam hh hμ hα hβ
      hlam_ne hh_ne hμ_ne hα_ne hβ_ne).leviCivitaConnection_eq x (eBar i x),
    warped3DConformalScalar_apply, dIsometricWarped3DGeneratingForm_apply_frame]
  split_ifs <;> simp [div_eq_mul_inv]

/-- **Concircularity criterion (lines 412–414).** If
`h' / h = ((1 + 2 μ² λ²) / (1 + μ² λ²)) ((μ λ)' / (μ λ))`, then `V` is concircular with
factor `warped3DConformalScalar h μ` on `(ℝ³, ḡ)`. -/
theorem isConcircularWith_dIsometricWarped3D_of_eq
    (heq : ∀ t : ℝ, deriv h t / h t =
      (1 + 2 * (μ t * lam t) ^ 2) / (1 + (μ t * lam t) ^ 2) *
        (deriv (fun s ↦ μ s * lam s) t / (μ t * lam t))) :
    (gBar).IsConcircularWith (warped3DConformalScalar h μ) VW := by
  rw [(gBar).isConcircularWith_def]
  have htf := isTorseFormingWith_dIsometricWarped3D hlam hh hμ hα hβ
    hlam_ne hh_ne hμ_ne hα_ne hβ_ne
  refine ((gBar).isTorseFormingWith_congr_scalar_form (fun _ ↦ rfl) fun x u ↦ ?_).mp htf
  rw [dIsometricWarped3DGeneratingForm_apply, heq (x 0)]; simp

/-- Full equivalence for `V` to be concircular with factor `warped3DConformalScalar h μ` on
`(ℝ³, ḡ)` (lines 412–414). -/
theorem isConcircularWith_dIsometricWarped3D_iff :
    (gBar).IsConcircularWith (warped3DConformalScalar h μ) VW ↔
      ∀ t : ℝ, deriv h t / h t =
        (1 + 2 * (μ t * lam t) ^ 2) / (1 + (μ t * lam t) ^ 2) *
          (deriv (fun s ↦ μ s * lam s) t / (μ t * lam t)) := by
  refine ⟨fun hconc t ↦ ?_,
    isConcircularWith_dIsometricWarped3D_of_eq hlam hh hμ hα hβ
      hlam_ne hh_ne hμ_ne hα_ne hβ_ne⟩
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have htf := isTorseFormingWith_dIsometricWarped3D hlam hh hμ hα hβ
    hlam_ne hh_ne hμ_ne hα_ne hβ_ne
  obtain ⟨-, hθ⟩ := htf.unique hdim
    (dIsometric_vectorField_ne_zero hlam hh hα hβ hlam_ne hh_ne hμ_ne hα_ne hβ_ne)
    ((gBar).isConcircularWith_def _ VW |>.mp hconc)
  let x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 t
  have hx0 : x 0 = t := by simp [x]
  have hval := congrArg (fun θ : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) y →L[ℝ] ℝ ↦
    θ x (eBar 0 x)) hθ
  rw [dIsometricWarped3DGeneratingForm_apply_frame] at hval
  simp only [↓reduceIte, Pi.zero_apply, zero_apply, hx0, mul_eq_zero] at hval
  have hsc_ne : (lam t * Real.sqrt (1 + (μ t * lam t) ^ 2))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (hlam_ne t) (warpFactor_ne_zero lam μ t))
  exact (sub_eq_zero.mp (hval.resolve_right hsc_ne)).symm

/-- Full equivalence for `V` to be concircular on `(ℝ³, ḡ)` (lines 412–414). -/
theorem isConcircular_dIsometricWarped3D_iff :
    (gBar).IsConcircular VW ↔
      ∀ t : ℝ, deriv h t / h t =
        (1 + 2 * (μ t * lam t) ^ 2) / (1 + (μ t * lam t) ^ 2) *
          (deriv (fun s ↦ μ s * lam s) t / (μ t * lam t)) := by
  refine ⟨fun hconc ↦ ?_, fun heq ↦ ((gBar).isConcircular_iff VW).mpr
    ⟨_, isConcircularWith_dIsometricWarped3D_of_eq hlam hh hμ hα hβ
      hlam_ne hh_ne hμ_ne hα_ne hβ_ne heq⟩⟩
  rw [(gBar).isConcircular_iff] at hconc
  obtain ⟨f', hf'⟩ := hconc
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have htf := isTorseFormingWith_dIsometricWarped3D hlam hh hμ hα hβ
    hlam_ne hh_ne hμ_ne hα_ne hβ_ne
  obtain ⟨hf_eq, -⟩ := htf.unique hdim
    (dIsometric_vectorField_ne_zero hlam hh hα hβ hlam_ne hh_ne hμ_ne hα_ne hβ_ne)
    ((gBar).isConcircularWith_def f' VW |>.mp hf')
  rw [← hf_eq] at hf'
  exact (isConcircularWith_dIsometricWarped3D_iff hlam hh hμ hα hβ
    hlam_ne hh_ne hμ_ne hα_ne hβ_ne).mp hf'

end DIsometricTorseForming

/-! ### 4. Counterexample to Literal Line 410 Formula -/

/-- Counterexample refuting the literal formula on line 410 of
`TorseForming_Deformation.tex` (`arXiv:2602.00112v1`): for
`λ = 1`, `h = Real.exp`, `μ = 1`, `α = β = 1` at `x = 0`, `i = 0`, the actual covariant derivative
is `∇̄_{ē₀} V = 0`, whereas the literal line 410 expression evaluates to
`ē₀ - V = (1 - √2) • ē₀ ≠ 0`. -/
theorem exists_dIsometricWarped3D_ne_literal :
    ∃ (lam h μ : ℝ → ℝ) (α β : ℝ → ℝ → ℝ)
      (hlam : ContDiff ℝ ∞ lam) (hh : ContDiff ℝ ∞ h) (hμ : ContDiff ℝ ∞ μ)
      (hα : ContDiff ℝ ∞ (Function.uncurry α)) (hβ : ContDiff ℝ ∞ (Function.uncurry β))
      (hlam_ne : ∀ t, lam t ≠ 0) (hh_ne : ∀ t, h t ≠ 0) (_ : ∀ t, μ t ≠ 0)
      (hα_ne : ∀ y z, α y z ≠ 0) (hβ_ne : ∀ y z, β y z ≠ 0)
      (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3),
      (dIsometricWarped3DMetric lam h μ α β hlam hh hμ hα hβ hlam_ne hh_ne hα_ne
          hβ_ne).leviCivitaConnection
        (warped3DVectorField lam h μ α β) x (dIsometricWarped3DFrame lam h μ α β i x) ≠
        (μ (x 0) * deriv h (x 0) / h (x 0)) • dIsometricWarped3DFrame lam h μ α β i x +
          ((μ (x 0)) ^ 3 * (lam (x 0)) ^ 2 *
            (((1 + 2 * (μ (x 0) * lam (x 0)) ^ 2) / (1 + (μ (x 0) * lam (x 0)) ^ 2)) *
              deriv (fun t ↦ (1 / 2 : ℝ) * Real.log ((μ t * lam t) ^ 2)) (x 0) -
              deriv h (x 0) / h (x 0))) •
            warped3DVectorField lam h μ α β x := by
  refine ⟨fun _ ↦ 1, Real.exp, fun _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1,
    contDiff_const, Real.contDiff_exp, contDiff_const, contDiff_const, contDiff_const,
    fun _ ↦ one_ne_zero, Real.exp_ne_zero, fun _ ↦ one_ne_zero,
    fun _ _ ↦ one_ne_zero, fun _ _ ↦ one_ne_zero, 0, 0, fun heq ↦ ?_⟩
  rw [leviCivitaConnection_dIsometricWarped3D_vectorField
    contDiff_const Real.contDiff_exp contDiff_const contDiff_const contDiff_const
    (fun _ ↦ one_ne_zero) Real.exp_ne_zero (fun _ ↦ one_ne_zero)
    (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero) 0 0] at heq
  have hsc := smul_left_injective ℝ
    (dIsometric_vectorField_ne_zero contDiff_const Real.contDiff_exp contDiff_const contDiff_const
      (fun _ ↦ one_ne_zero) Real.exp_ne_zero (fun _ ↦ one_ne_zero)
      (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero) 0)
    (add_left_cancel heq)
  simp only [PiLp.zero_apply, mul_one, one_mul, one_pow,
    (Real.hasDerivAt_exp (0 : ℝ)).deriv, Real.exp_zero, div_one, deriv_const] at hsc
  norm_num at hsc
  have hrt : Real.sqrt 2 = 1 := by
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)] at hsc
    linarith
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-! ### 5. Concrete Concircular Benchmark (Line 416) and Base-Metric Properness -/

/-- Warping function `h(t) = e^t √(1 + e^{2t})` yielding a concircular deformed field in
Example 2.5 (line 416) and Example 2.8 (line 519). -/
def benchmarkHConcircular (t : ℝ) : ℝ :=
  Real.exp t * Real.sqrt (1 + Real.exp (2 * t))

/-- Unapplied unfolding identity for `benchmarkHConcircular`. -/
theorem benchmarkHConcircular_def :
    benchmarkHConcircular = fun t ↦ Real.exp t * Real.sqrt (1 + Real.exp (2 * t)) := by rfl

/-- Pointwise evaluation of `benchmarkHConcircular`. -/
@[simp] theorem benchmarkHConcircular_apply (t : ℝ) :
    benchmarkHConcircular t = Real.exp t * Real.sqrt (1 + Real.exp (2 * t)) := by rfl

/-- Nonvanishing of `benchmarkHConcircular`. -/
theorem benchmarkHConcircular_ne_zero (t : ℝ) : benchmarkHConcircular t ≠ 0 := by
  rw [benchmarkHConcircular_apply]; positivity

/-- Smoothness of `benchmarkHConcircular`. -/
theorem contDiff_benchmarkHConcircular : ContDiff ℝ ∞ benchmarkHConcircular := by
  have hf : ContDiff ℝ ∞ (fun t : ℝ ↦ 1 + Real.exp (2 * t)) :=
    contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  exact Real.contDiff_exp.mul (ContDiff.sqrt hf fun _ ↦ by positivity)

private lemma hasDerivAt_sqrt_one_add_exp_two_mul (t : ℝ) :
    HasDerivAt (fun s ↦ Real.sqrt (1 + Real.exp (2 * s)))
      (Real.exp (2 * t) / Real.sqrt (1 + Real.exp (2 * t))) t := by
  have hd : HasDerivAt (fun s ↦ 1 + Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul 2).exp).const_add 1
  convert HasDerivAt.sqrt hd (by positivity) using 1
  field_simp

private lemma deriv_benchmarkHConcircular_div (t : ℝ) :
    deriv benchmarkHConcircular t / benchmarkHConcircular t =
      (1 + 2 * Real.exp (2 * t)) / (1 + Real.exp (2 * t)) := by
  have hprod : HasDerivAt benchmarkHConcircular
      (Real.exp t * Real.sqrt (1 + Real.exp (2 * t)) +
        Real.exp t * (Real.exp (2 * t) / Real.sqrt (1 + Real.exp (2 * t)))) t :=
    (Real.hasDerivAt_exp t).mul (hasDerivAt_sqrt_one_add_exp_two_mul t)
  rw [hprod.deriv, benchmarkHConcircular_apply]
  have hsq : Real.sqrt (1 + Real.exp (2 * t)) ^ 2 = 1 + Real.exp (2 * t) :=
    Real.sq_sqrt (by positivity)
  field_simp; rw [hsq]; ring

/-- Base-metric properness for the line 416 benchmark: for `μ = 1`, `λ(x₀) = e^{x₀}`,
`h(x₀) = e^{x₀} √(1 + e^{2x₀})`, and `α = β = 1`, `V = μ λ e₀` is genuinely
`IsProperTorseFormingWith` on `(ℝ³, warped3DMetric)`. -/
theorem isProperTorseFormingWith_warped3DVectorField_concircularBenchmark :
    (warped3DMetric Real.exp benchmarkHConcircular (fun _ _ ↦ 1) (fun _ _ ↦ 1)
      Real.contDiff_exp contDiff_benchmarkHConcircular contDiff_const contDiff_const
      Real.exp_ne_zero benchmarkHConcircular_ne_zero
      (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)).IsProperTorseFormingWith
      (warped3DConformalScalar benchmarkHConcircular (fun _ ↦ 1))
      (warped3DGeneratingForm Real.exp benchmarkHConcircular (fun _ ↦ 1))
      (warped3DVectorField Real.exp benchmarkHConcircular (fun _ ↦ 1)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1)) := by
  refine isProperTorseFormingWith_warped3DVectorField
    Real.contDiff_exp contDiff_benchmarkHConcircular (contDiff_const (c := (1 : ℝ)))
    contDiff_const contDiff_const Real.exp_ne_zero benchmarkHConcircular_ne_zero
    (fun _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero) ?_ ?_
  · refine ⟨0, fun h0 ↦ ?_⟩
    have hd := deriv_benchmarkHConcircular_div 0
    rw [h0, zero_div] at hd; norm_num at hd
  · refine ⟨Set.univ, isOpen_univ, dense_univ, fun t _ ↦ ?_⟩
    have hfun : (fun s : ℝ ↦ 1 * Real.exp s / benchmarkHConcircular s) =
        fun s ↦ (Real.sqrt (1 + Real.exp (2 * s)))⁻¹ := by
      ext s
      rw [benchmarkHConcircular_apply, one_mul, div_eq_mul_inv, mul_inv,
        ← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero s), one_mul]
    have hsqrt_ne : Real.sqrt (1 + Real.exp (2 * t)) ≠ 0 := by positivity
    have hdin : HasDerivAt (fun s : ℝ ↦ (Real.sqrt (1 + Real.exp (2 * s)))⁻¹)
        (-(Real.exp (2 * t) / Real.sqrt (1 + Real.exp (2 * t))) /
          Real.sqrt (1 + Real.exp (2 * t)) ^ 2) t :=
      (hasDerivAt_sqrt_one_add_exp_two_mul t).inv hsqrt_ne
    rw [hfun, hdin.deriv]
    exact div_ne_zero (neg_ne_zero.mpr (div_ne_zero (Real.exp_ne_zero _) hsqrt_ne))
      (pow_ne_zero 2 hsqrt_ne)

/-- Concrete global benchmark (Example 2.5, line 416): for `μ = 1`, `λ(x₀) = e^{x₀}`,
`h(x₀) = e^{x₀} √(1 + e^{2x₀})`, and `α = β = 1`, `V` is concircular with factor
`warped3DConformalScalar benchmarkHConcircular (fun _ ↦ 1)` on `(ℝ³, ḡ)`. -/
theorem isConcircularWith_dIsometricWarped3D_benchmark :
    (dIsometricWarped3DMetric Real.exp benchmarkHConcircular (fun _ ↦ 1) (fun _ _ ↦ 1)
      (fun _ _ ↦ 1) Real.contDiff_exp contDiff_benchmarkHConcircular contDiff_const
      contDiff_const contDiff_const Real.exp_ne_zero benchmarkHConcircular_ne_zero
      (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)).IsConcircularWith
      (warped3DConformalScalar benchmarkHConcircular (fun _ ↦ 1))
      (warped3DVectorField Real.exp benchmarkHConcircular (fun _ ↦ 1)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1)) := by
  refine isConcircularWith_dIsometricWarped3D_of_eq
    Real.contDiff_exp contDiff_benchmarkHConcircular (contDiff_const (c := (1 : ℝ)))
    contDiff_const contDiff_const Real.exp_ne_zero benchmarkHConcircular_ne_zero
    (fun _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero) fun t ↦ ?_
  rw [deriv_benchmarkHConcircular_div]
  have hd_mul : deriv (fun s : ℝ ↦ (1 : ℝ) * Real.exp s) t = Real.exp t := by
    simpa only [one_mul] using (Real.hasDerivAt_exp t).deriv
  rw [hd_mul, one_mul, div_self (Real.exp_ne_zero t), mul_one, sq, ← Real.exp_add, ← two_mul]

/-- Existential concircularity statement for the line 416 benchmark on `(ℝ³, ḡ)`. -/
theorem isConcircular_dIsometricWarped3D_benchmark :
    (dIsometricWarped3DMetric Real.exp benchmarkHConcircular (fun _ ↦ 1) (fun _ _ ↦ 1)
      (fun _ _ ↦ 1) Real.contDiff_exp contDiff_benchmarkHConcircular contDiff_const
      contDiff_const contDiff_const Real.exp_ne_zero benchmarkHConcircular_ne_zero
      (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)).IsConcircular
      (warped3DVectorField Real.exp benchmarkHConcircular (fun _ ↦ 1)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1)) := by
  rw [isConcircular_iff]
  exact ⟨_, isConcircularWith_dIsometricWarped3D_benchmark⟩

end Papers.arxiv_2602_00112
