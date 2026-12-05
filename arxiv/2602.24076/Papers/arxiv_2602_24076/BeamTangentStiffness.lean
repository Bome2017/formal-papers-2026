module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Borković, Michael H. Gfrerer,
   Roger A. Sauer, "A computational model for short-range van der Waals interactions between
   beams and shells", arXiv:2602.24076 (v1), https://arxiv.org/abs/2602.24076v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24076.BeamSecondVariation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Consistent Tangent Stiffness of Bernoulli–Euler Beam Internal Virtual Work

This module formalizes the full consistent tangent stiffness of the Bernoulli–Euler (BE) beam
internal virtual work from Section 3.2.3 and Appendix B (`beamshell03.tex`, lines `4263-4344`)
of Borković, Gfrerer, and Sauer (`arXiv:2602.24076v1`), proved under standard Lean axioms. All
definitions and theorems live inside `namespace Papers.arxiv_2602_24076`.

## Main declarations

* `Papers.arxiv_2602_24076.beamMaterialStiffnessIntegrand`,
  `Papers.arxiv_2602_24076.beamGeometricStiffnessIntegrand`,
  `Papers.arxiv_2602_24076.beamTangentStiffnessIntegrand`, and
  `Papers.arxiv_2602_24076.beamTangentStiffness`: material (constitutive), geometric
  (initial-stress), and combined consistent tangent stiffness integrands together with the
  1D Bochner length integral over `L_B ⊆ ℝ`.
* `Papers.arxiv_2602_24076.beamMaterialStiffnessIntegrand_symm`,
  `Papers.arxiv_2602_24076.beamGeometricStiffnessIntegrand_symm`,
  `Papers.arxiv_2602_24076.beamTangentStiffnessIntegrand_symm`,
  `Papers.arxiv_2602_24076.beamTangentStiffness_symm`,
  `Papers.arxiv_2602_24076.beamTangentStiffness_symm_of_regular`, and
  `Papers.arxiv_2602_24076.beamTangentStiffness_symm_of_contDiff`: exact symmetry of the
  material, geometric, and full tangent stiffness operators under exchanging `(δu_B, δφ)` and
  `(Δu_B, Δφ)`.
* `Papers.arxiv_2602_24076.hasDerivAt_beamVirtualWorkIntegrand` and
  `Papers.arxiv_2602_24076.setIntegral_deriv_beamVirtualWorkIntegrand_eq_beamTangentStiffness`:
  full product-rule directional derivative of `beamVirtualWorkIntegrand` along
  `(r_B + ε • Δu_B, φ + ε • Δφ)` at `ε = 0`, matching `beamTangentStiffness`.
* `Papers.arxiv_2602_24076.erratum_beamLinearization_appB`: smooth curved witness verifying
  that every second-variation curvature component `Δδκ_i` (`i = 1, 2, 3`) strictly differs from
  the printed Appendix B Eqs. (B2–B4) (`beamshell03.tex:4291-4324`).

## Source correspondence

* `beamshell03.tex`, Appendix B (`4263-4344`): consistent linearization of
  internal virtual work into material and geometric tangent stiffness operators.

## Formalization Notes

* `beamshell03.tex`, Appendix B (`4291-4324`, `arXiv:2602.24076v1`):
  1. Line `4291` prints `-1 / g` (undefined `g`; even setting `g := a` fails), `T_×` instead of
     `t_×`, and `K_2, K_3` instead of `k_2, k_3`; line `4295` omits `(t · T)_{,1}` on
     `-(2 / (a t_T^3)) (T × t) ⊗ (T · t_I)`; line `4297` prints `+(1 / a) T_×` instead of
     `+(1 / a) t_×`.
  2. Lines `4304-4310` (`C^2`) and `4318-4324` (`C^3`) print `K_2, K_3` instead of `k_2, k_3`;
     line `4308` misprints `c^2_{13} := c^3_{31}` for `c^2_{31}` and divides by `√a` instead of
     multiplying (likewise line `4322`); lines `4310` and `4324` omit `a` (`-K_α` vs `-a k_α`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Real InnerProductSpace Set WithLp
open scoped ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2602_24076

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local infixl:70 " ×₃ " => beamCross
local infixl:75 " ⊗₃ " => beamOuterProd

/-! ### Private vector and calculus helpers -/

private theorem ext_ofLp3 {u v : ℝ³} (h : ∀ i : Fin 3, u.ofLp i = v.ofLp i) : u = v := by
  ext i; exact h i

private theorem hasDerivAt_coord3 {f : ℝ → ℝ³} {f' : ℝ³} {ξ : ℝ}
    (hf : HasDerivAt f f' ξ) (i : Fin 3) : HasDerivAt (fun s ↦ (f s).ofLp i) (f'.ofLp i) ξ :=
  (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt ξ hf

private theorem hasDerivAt_toLp3 {f₀ f₁ f₂ : ℝ → ℝ} {f₀' f₁' f₂' ξ : ℝ}
    (h₀ : HasDerivAt f₀ f₀' ξ) (h₁ : HasDerivAt f₁ f₁' ξ) (h₂ : HasDerivAt f₂ f₂' ξ) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![f₀', f₁', f₂']) ξ := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![f₀', f₁', f₂'] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ (![f₀', f₁', f₂'] i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> simpa using ‹_›

private theorem hasDerivAt_beamCross {u v : ℝ → ℝ³} {u' v' : ℝ³} {ξ : ℝ}
    (hu : HasDerivAt u u' ξ) (hv : HasDerivAt v v' ξ) :
    HasDerivAt (fun s ↦ u s ×₃ v s) (u' ×₃ v ξ + u ξ ×₃ v') ξ := by
  have hc0 := ((hasDerivAt_coord3 hu 1).mul (hasDerivAt_coord3 hv 2)).sub
    ((hasDerivAt_coord3 hu 2).mul (hasDerivAt_coord3 hv 1))
  have hc1 := ((hasDerivAt_coord3 hu 2).mul (hasDerivAt_coord3 hv 0)).sub
    ((hasDerivAt_coord3 hu 0).mul (hasDerivAt_coord3 hv 2))
  have hc2 := ((hasDerivAt_coord3 hu 0).mul (hasDerivAt_coord3 hv 1)).sub
    ((hasDerivAt_coord3 hu 1).mul (hasDerivAt_coord3 hv 0))
  have heq : (fun s ↦ u s ×₃ v s) =
      fun s ↦ (toLp 2 ![(u s ×₃ v s).ofLp 0, (u s ×₃ v s).ofLp 1,
        (u s ×₃ v s).ofLp 2] : ℝ³) :=
    funext fun _ ↦ ext_ofLp3 fun i ↦ by fin_cases i <;> rfl
  rw [heq]; refine (hasDerivAt_toLp3 hc0 hc1 hc2).congr_deriv ?_
  exact ext_ofLp3 fun i ↦ by fin_cases i <;> simp [beamCross_apply, cross_apply] <;> ring

private theorem inner_toLp3 (a b c d e f : ℝ) :
    ⟪(toLp 2 ![a, b, c] : ℝ³), (toLp 2 ![d, e, f] : ℝ³)⟫ = a * d + b * e + c * f := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    RCLike.inner_apply, conj_trivial]
  ring

private theorem cross_toLp3 (a b c d e f : ℝ) :
    (toLp 2 ![a, b, c] : ℝ³) ×₃ (toLp 2 ![d, e, f] : ℝ³) =
      toLp 2 ![b * f - c * e, c * d - a * f, a * e - b * d] :=
  ext_ofLp3 fun i ↦ by fin_cases i <;> simp [beamCross_apply, cross_apply]

private theorem differentiableAt_beamTangentVec_of_contDiffAt {f : ℝ → ℝ³} {ξ : ℝ}
    (hf : ContDiffAt ℝ 2 f ξ) : DifferentiableAt ℝ (beamTangentVec f) ξ := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) ξ :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hder : DifferentiableAt ℝ (fun s ↦ fderiv ℝ f s 1) ξ :=
    hfd.clm_apply (differentiableAt_const (1 : ℝ))
  have hfn : beamTangentVec f = fun s ↦ fderiv ℝ f s 1 :=
    funext fun s ↦ by rw [beamTangentVec_def, fderiv_apply_one_eq_deriv]
  rw [hfn]
  exact hder

/-! ### Material, geometric, and full consistent beam tangent stiffness -/

/-- Material (constitutive) stiffness part of the linearized Bernoulli–Euler beam virtual work
integrand: `(ΔN δε_{11} + ΔM¹ δκ₁ + ΔM² δκ₂ + ΔM³ δκ₃) * J_B`. -/
def beamMaterialStiffnessIntegrand (E μ : ℝ) (A_B : Set ℝ²)
    (R_B A_2 A_3 r_B δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  let T := beamUnitTangent R_B
  let a₂ := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
  let a₃ := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
  beamVirtualWorkIntegrand E μ A_B (beamMetricScalar R_B ξ) (beamJacobian R_B ξ)
    (beamAxialStrainVariation r_B Δu_B ξ)
    (beamTorsionVariation T r_B a₂ a₃ Δu_B Δφ ξ)
    (beamBendingStrain2Variation (T ξ) r_B a₂ a₃ Δu_B (Δφ ξ) ξ)
    (beamBendingStrain3Variation (T ξ) r_B a₂ a₃ Δu_B (Δφ ξ) ξ)
    (beamAxialStrainVariation r_B δu_B ξ)
    (beamTorsionVariation T r_B a₂ a₃ δu_B δφ ξ)
    (beamBendingStrain2Variation (T ξ) r_B a₂ a₃ δu_B (δφ ξ) ξ)
    (beamBendingStrain3Variation (T ξ) r_B a₂ a₃ δu_B (δφ ξ) ξ)

theorem beamMaterialStiffnessIntegrand_def (E μ : ℝ) (A_B : Set ℝ²)
    (R_B A_2 A_3 r_B δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ) (ξ : ℝ) :
    beamMaterialStiffnessIntegrand E μ A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ ξ =
      let T := beamUnitTangent R_B
      let a₂ := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
      let a₃ := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
      beamVirtualWorkIntegrand E μ A_B (beamMetricScalar R_B ξ) (beamJacobian R_B ξ)
        (beamAxialStrainVariation r_B Δu_B ξ)
        (beamTorsionVariation T r_B a₂ a₃ Δu_B Δφ ξ)
        (beamBendingStrain2Variation (T ξ) r_B a₂ a₃ Δu_B (Δφ ξ) ξ)
        (beamBendingStrain3Variation (T ξ) r_B a₂ a₃ Δu_B (Δφ ξ) ξ)
        (beamAxialStrainVariation r_B δu_B ξ)
        (beamTorsionVariation T r_B a₂ a₃ δu_B δφ ξ)
        (beamBendingStrain2Variation (T ξ) r_B a₂ a₃ δu_B (δφ ξ) ξ)
        (beamBendingStrain3Variation (T ξ) r_B a₂ a₃ δu_B (δφ ξ) ξ) := by rfl

@[simp, grind =]
theorem beamMaterialStiffnessIntegrand_apply (E μ : ℝ) (A_B : Set ℝ²)
    (R_B A_2 A_3 r_B δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ) (ξ : ℝ) :
    beamMaterialStiffnessIntegrand E μ A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ ξ =
      let T := beamUnitTangent R_B
      let a₂ := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
      let a₃ := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
      (beamSectionForce E (beamCrossArea A_B) (beamMetricScalar R_B ξ)
          (beamAxialStrainVariation r_B Δu_B ξ) *
          beamAxialStrainVariation r_B δu_B ξ +
        beamSectionTorque μ (beamPolarMoment A_B) (beamMetricScalar R_B ξ)
          (beamTorsionVariation T r_B a₂ a₃ Δu_B Δφ ξ) *
          beamTorsionVariation T r_B a₂ a₃ δu_B δφ ξ +
        beamBendingMoment2 E (beamMomentIzz A_B) (beamMetricScalar R_B ξ)
          (beamBendingStrain2Variation (T ξ) r_B a₂ a₃ Δu_B (Δφ ξ) ξ) *
          beamBendingStrain2Variation (T ξ) r_B a₂ a₃ δu_B (δφ ξ) ξ +
        beamBendingMoment3 E (beamMomentIyy A_B) (beamMetricScalar R_B ξ)
          (beamBendingStrain3Variation (T ξ) r_B a₂ a₃ Δu_B (Δφ ξ) ξ) *
          beamBendingStrain3Variation (T ξ) r_B a₂ a₃ δu_B (δφ ξ) ξ) *
        beamJacobian R_B ξ := by
  rw [beamMaterialStiffnessIntegrand_def, beamVirtualWorkIntegrand_apply]

/-- Geometric (initial-stress) stiffness part of the linearized Bernoulli–Euler beam virtual work
integrand: `(N Δδε_{11} + M¹ Δδκ₁ + M² Δδκ₂ + M³ Δδκ₃) * J_B`. -/
def beamGeometricStiffnessIntegrand (E μ : ℝ) (A_B : Set ℝ²)
    (R_B A_2 A_3 r_B δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  let T := beamUnitTangent R_B
  let a₂ := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
  let a₃ := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
  beamVirtualWorkIntegrand E μ A_B (beamMetricScalar R_B ξ) (beamJacobian R_B ξ)
    (beamAxialStrain R_B r_B ξ)
    (beamTorsionalStrain (beamTorsion A_2 A_3 ξ) (beamTorsion a₂ a₃ ξ))
    (beamBendingStrain2 R_B A_3 r_B a₃ ξ)
    (beamBendingStrain3 R_B A_2 r_B a₂ ξ)
    (deltaBeamAxialStrain δu_B Δu_B ξ)
    (deltaBeamTorsion T r_B a₂ a₃ δu_B Δu_B ξ)
    (deltaBeamBendingStrain2 (T ξ) r_B a₂ a₃ δu_B Δu_B (δφ ξ) (Δφ ξ) ξ)
    (deltaBeamBendingStrain3 (T ξ) r_B a₂ a₃ δu_B Δu_B (δφ ξ) (Δφ ξ) ξ)

theorem beamGeometricStiffnessIntegrand_def (E μ : ℝ) (A_B : Set ℝ²)
    (R_B A_2 A_3 r_B δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ) (ξ : ℝ) :
    beamGeometricStiffnessIntegrand E μ A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ ξ =
      let T := beamUnitTangent R_B
      let a₂ := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
      let a₃ := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
      beamVirtualWorkIntegrand E μ A_B (beamMetricScalar R_B ξ) (beamJacobian R_B ξ)
        (beamAxialStrain R_B r_B ξ)
        (beamTorsionalStrain (beamTorsion A_2 A_3 ξ) (beamTorsion a₂ a₃ ξ))
        (beamBendingStrain2 R_B A_3 r_B a₃ ξ)
        (beamBendingStrain3 R_B A_2 r_B a₂ ξ)
        (deltaBeamAxialStrain δu_B Δu_B ξ)
        (deltaBeamTorsion T r_B a₂ a₃ δu_B Δu_B ξ)
        (deltaBeamBendingStrain2 (T ξ) r_B a₂ a₃ δu_B Δu_B (δφ ξ) (Δφ ξ) ξ)
        (deltaBeamBendingStrain3 (T ξ) r_B a₂ a₃ δu_B Δu_B (δφ ξ) (Δφ ξ) ξ) := by rfl

@[simp, grind =]
theorem beamGeometricStiffnessIntegrand_apply (E μ : ℝ) (A_B : Set ℝ²)
    (R_B A_2 A_3 r_B δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ) (ξ : ℝ) :
    beamGeometricStiffnessIntegrand E μ A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ ξ =
      let T := beamUnitTangent R_B
      let a₂ := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
      let a₃ := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
      (beamSectionForce E (beamCrossArea A_B) (beamMetricScalar R_B ξ)
          (beamAxialStrain R_B r_B ξ) *
          deltaBeamAxialStrain δu_B Δu_B ξ +
        beamSectionTorque μ (beamPolarMoment A_B) (beamMetricScalar R_B ξ)
          (beamTorsionalStrain (beamTorsion A_2 A_3 ξ) (beamTorsion a₂ a₃ ξ)) *
          deltaBeamTorsion T r_B a₂ a₃ δu_B Δu_B ξ +
        beamBendingMoment2 E (beamMomentIzz A_B) (beamMetricScalar R_B ξ)
          (beamBendingStrain2 R_B A_3 r_B a₃ ξ) *
          deltaBeamBendingStrain2 (T ξ) r_B a₂ a₃ δu_B Δu_B (δφ ξ) (Δφ ξ) ξ +
        beamBendingMoment3 E (beamMomentIyy A_B) (beamMetricScalar R_B ξ)
          (beamBendingStrain3 R_B A_2 r_B a₂ ξ) *
          deltaBeamBendingStrain3 (T ξ) r_B a₂ a₃ δu_B Δu_B (δφ ξ) (Δφ ξ) ξ) *
        beamJacobian R_B ξ := by
  rw [beamGeometricStiffnessIntegrand_def, beamVirtualWorkIntegrand_apply]

/-- Full consistent tangent stiffness integrand (sum of material and geometric parts). -/
def beamTangentStiffnessIntegrand (E μ : ℝ) (A_B : Set ℝ²)
    (R_B A_2 A_3 r_B δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  beamMaterialStiffnessIntegrand E μ A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ ξ +
    beamGeometricStiffnessIntegrand E μ A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ ξ

theorem beamTangentStiffnessIntegrand_def (E μ : ℝ) (A_B : Set ℝ²)
    (R_B A_2 A_3 r_B δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ) (ξ : ℝ) :
    beamTangentStiffnessIntegrand E μ A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ ξ =
      beamMaterialStiffnessIntegrand E μ A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ ξ +
        beamGeometricStiffnessIntegrand E μ A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ ξ := by rfl

@[simp, grind =]
theorem beamTangentStiffnessIntegrand_apply (E μ : ℝ) (A_B : Set ℝ²)
    (R_B A_2 A_3 r_B δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ) (ξ : ℝ) :
    beamTangentStiffnessIntegrand E μ A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ ξ =
      beamMaterialStiffnessIntegrand E μ A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ ξ +
        beamGeometricStiffnessIntegrand E μ A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ ξ := by rfl

/-- Integrated 1D full consistent tangent stiffness bilinear form over `L_B ⊆ ℝ`
for the Bernoulli–Euler beam internal virtual work. -/
def beamTangentStiffness (E μ : ℝ) (L_B : Set ℝ) (A_B : Set ℝ²)
    (R_B A_2 A_3 r_B δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ) : ℝ :=
  ∫ ξ in L_B, beamTangentStiffnessIntegrand E μ A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ ξ

theorem beamTangentStiffness_def (E μ : ℝ) (L_B : Set ℝ) (A_B : Set ℝ²)
    (R_B A_2 A_3 r_B δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ) :
    beamTangentStiffness E μ L_B A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ =
      ∫ ξ in L_B,
        beamTangentStiffnessIntegrand E μ A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ ξ := by rfl

@[simp, grind =]
theorem beamTangentStiffness_apply (E μ : ℝ) (L_B : Set ℝ) (A_B : Set ℝ²)
    (R_B A_2 A_3 r_B δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ) :
    beamTangentStiffness E μ L_B A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ =
      ∫ ξ in L_B,
        beamTangentStiffnessIntegrand E μ A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ ξ := by rfl

/-! ### Exact symmetry of material, geometric, and full beam tangent stiffness -/

/-- Unconditional exact symmetry of `beamMaterialStiffnessIntegrand` under exchanging
`(δu_B, δφ)` and `(Δu_B, Δφ)`. -/
theorem beamMaterialStiffnessIntegrand_symm (E μ : ℝ) (A_B : Set ℝ²)
    (R_B A_2 A_3 r_B δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ) (ξ : ℝ) :
    beamMaterialStiffnessIntegrand E μ A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ ξ =
      beamMaterialStiffnessIntegrand E μ A_B R_B A_2 A_3 r_B Δu_B δu_B φ Δφ δφ ξ := by
  simp only [beamMaterialStiffnessIntegrand_def, beamVirtualWorkIntegrand_def,
    beamSectionForce_def, beamSectionTorque_def, beamBendingMoment2_def, beamBendingMoment3_def]
  ring

/-- Exact symmetry of `beamGeometricStiffnessIntegrand` under exchanging `(δu_B, δφ)` and
`(Δu_B, Δφ)` at any regular point with positively oriented reference triad and `t_T ≠ 0`. -/
theorem beamGeometricStiffnessIntegrand_symm (E μ : ℝ) (A_B : Set ℝ²)
    {R_B A_2 A_3 r_B : ℝ → ℝ³} (δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ) {ξ : ℝ}
    (hT : ∀ᶠ s in 𝓝 ξ, ‖beamUnitTangent R_B s‖ = 1)
    (hT_d : DifferentiableAt ℝ (beamUnitTangent R_B) ξ)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0)
    (hd : srDenom (beamUnitTangent R_B ξ) (beamUnitTangent r_B ξ) ≠ 0)
    (htriad : IsPositivelyOrientedTriad (beamUnitTangent R_B ξ) (A_2 ξ) (A_3 ξ)) :
    beamGeometricStiffnessIntegrand E μ A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ ξ =
      beamGeometricStiffnessIntegrand E μ A_B R_B A_2 A_3 r_B Δu_B δu_B φ Δφ δφ ξ := by
  let T := beamUnitTangent R_B
  let a₂ := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
  let a₃ := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
  have hcur : IsPositivelyOrientedTriad (beamUnitTangent r_B ξ) (a₂ ξ) (a₃ ξ) :=
    isPositivelyOrientedTriad_beamDirector htriad (norm_beamUnitTangent hreg) hd (φ ξ)
  have h0 := deltaBeamAxialStrain_symm δu_B Δu_B ξ
  have h1 := deltaBeamTorsion_symm (T := T) (a_2 := a₂) (a_3 := a₃)
    hT hT_d ha1 hreg hd hcur δu_B Δu_B
  have h2 := deltaBeamBendingStrain2_symm (T₀ := T ξ) (a_2 := a₂) (a_3 := a₃)
    hT.self_of_nhds hcur hd δu_B Δu_B (δφ ξ) (Δφ ξ)
  have h3 := deltaBeamBendingStrain3_symm (T₀ := T ξ) (a_2 := a₂) (a_3 := a₃)
    hT.self_of_nhds hcur hd δu_B Δu_B (δφ ξ) (Δφ ξ)
  rw [beamGeometricStiffnessIntegrand_def, beamGeometricStiffnessIntegrand_def]
  dsimp only
  rw [h0, h1, h2, h3]

/-- Exact symmetry of the full tangent stiffness integrand `beamTangentStiffnessIntegrand`
under exchanging `(δu_B, δφ)` and `(Δu_B, Δφ)`. -/
theorem beamTangentStiffnessIntegrand_symm (E μ : ℝ) (A_B : Set ℝ²)
    {R_B A_2 A_3 r_B : ℝ → ℝ³} (δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ) {ξ : ℝ}
    (hT : ∀ᶠ s in 𝓝 ξ, ‖beamUnitTangent R_B s‖ = 1)
    (hT_d : DifferentiableAt ℝ (beamUnitTangent R_B) ξ)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0)
    (hd : srDenom (beamUnitTangent R_B ξ) (beamUnitTangent r_B ξ) ≠ 0)
    (htriad : IsPositivelyOrientedTriad (beamUnitTangent R_B ξ) (A_2 ξ) (A_3 ξ)) :
    beamTangentStiffnessIntegrand E μ A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ ξ =
      beamTangentStiffnessIntegrand E μ A_B R_B A_2 A_3 r_B Δu_B δu_B φ Δφ δφ ξ := by
  rw [beamTangentStiffnessIntegrand_def, beamTangentStiffnessIntegrand_def,
    beamMaterialStiffnessIntegrand_symm,
    beamGeometricStiffnessIntegrand_symm E μ A_B δu_B Δu_B φ δφ Δφ hT hT_d ha1 hreg hd htriad]

/-- Exact `(δu_B, δφ) ↔ (Δu_B, Δφ)` symmetry of the integrated beam tangent stiffness
bilinear form `beamTangentStiffness` over a measurable domain `L_B ⊆ ℝ`. -/
theorem beamTangentStiffness_symm (E μ : ℝ) {L_B : Set ℝ} (A_B : Set ℝ²)
    {R_B A_2 A_3 r_B : ℝ → ℝ³} (δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ)
    (hL : MeasurableSet L_B)
    (hT : ∀ ξ ∈ L_B, ∀ᶠ s in 𝓝 ξ, ‖beamUnitTangent R_B s‖ = 1)
    (hT_d : ∀ ξ ∈ L_B, DifferentiableAt ℝ (beamUnitTangent R_B) ξ)
    (ha1 : ∀ ξ ∈ L_B, DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hreg : ∀ ξ ∈ L_B, beamTangentVec r_B ξ ≠ 0)
    (hd : ∀ ξ ∈ L_B, srDenom (beamUnitTangent R_B ξ) (beamUnitTangent r_B ξ) ≠ 0)
    (htriad : ∀ ξ ∈ L_B, IsPositivelyOrientedTriad (beamUnitTangent R_B ξ) (A_2 ξ) (A_3 ξ)) :
    beamTangentStiffness E μ L_B A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ =
      beamTangentStiffness E μ L_B A_B R_B A_2 A_3 r_B Δu_B δu_B φ Δφ δφ := by
  rw [beamTangentStiffness_def, beamTangentStiffness_def]
  exact MeasureTheory.setIntegral_congr_fun hL fun ξ hξ ↦
    beamTangentStiffnessIntegrand_symm E μ A_B δu_B Δu_B φ δφ Δφ
      (hT ξ hξ) (hT_d ξ hξ) (ha1 ξ hξ) (hreg ξ hξ) (hd ξ hξ) (htriad ξ hξ)

/-- Ergonomic symmetry corollary for `beamTangentStiffness` directly from tangent
differentiability and nonvanishing tangents on `R_B` and `r_B`. -/
theorem beamTangentStiffness_symm_of_regular (E μ : ℝ) {L_B : Set ℝ} (A_B : Set ℝ²)
    {R_B A_2 A_3 r_B : ℝ → ℝ³} (δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ)
    (hL : MeasurableSet L_B)
    (hR1 : ∀ ξ ∈ L_B, DifferentiableAt ℝ (beamTangentVec R_B) ξ)
    (hregR : ∀ ξ ∈ L_B, beamTangentVec R_B ξ ≠ 0)
    (hr1 : ∀ ξ ∈ L_B, DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hregr : ∀ ξ ∈ L_B, beamTangentVec r_B ξ ≠ 0)
    (hd : ∀ ξ ∈ L_B, srDenom (beamUnitTangent R_B ξ) (beamUnitTangent r_B ξ) ≠ 0)
    (htriad : ∀ ξ ∈ L_B, IsPositivelyOrientedTriad (beamUnitTangent R_B ξ) (A_2 ξ) (A_3 ξ)) :
    beamTangentStiffness E μ L_B A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ =
      beamTangentStiffness E μ L_B A_B R_B A_2 A_3 r_B Δu_B δu_B φ Δφ δφ :=
  beamTangentStiffness_symm E μ A_B δu_B Δu_B φ δφ Δφ hL
    (fun ξ hξ ↦ ((hR1 ξ hξ).continuousAt.eventually_ne (hregR ξ hξ)).mono
      fun _ hs ↦ norm_beamUnitTangent hs)
    (fun ξ hξ ↦ (hasDerivAt_beamUnitTangent_space (hR1 ξ hξ) (hregR ξ hξ)).differentiableAt)
    hr1 hregr hd htriad

/-- Ergonomic symmetry corollary for `beamTangentStiffness` directly from pointwise `C²`
regularity of `R_B` and `r_B`. -/
theorem beamTangentStiffness_symm_of_contDiff (E μ : ℝ) {L_B : Set ℝ} (A_B : Set ℝ²)
    {R_B A_2 A_3 r_B : ℝ → ℝ³} (δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ)
    (hL : MeasurableSet L_B)
    (hR : ∀ ξ ∈ L_B, ContDiffAt ℝ 2 R_B ξ)
    (hregR : ∀ ξ ∈ L_B, beamTangentVec R_B ξ ≠ 0)
    (hr : ∀ ξ ∈ L_B, ContDiffAt ℝ 2 r_B ξ)
    (hregr : ∀ ξ ∈ L_B, beamTangentVec r_B ξ ≠ 0)
    (hd : ∀ ξ ∈ L_B, srDenom (beamUnitTangent R_B ξ) (beamUnitTangent r_B ξ) ≠ 0)
    (htriad : ∀ ξ ∈ L_B, IsPositivelyOrientedTriad (beamUnitTangent R_B ξ) (A_2 ξ) (A_3 ξ)) :
    beamTangentStiffness E μ L_B A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ =
      beamTangentStiffness E μ L_B A_B R_B A_2 A_3 r_B Δu_B δu_B φ Δφ δφ :=
  beamTangentStiffness_symm_of_regular E μ A_B δu_B Δu_B φ δφ Δφ hL
    (fun ξ hξ ↦ differentiableAt_beamTangentVec_of_contDiffAt (hR ξ hξ)) hregR
    (fun ξ hξ ↦ differentiableAt_beamTangentVec_of_contDiffAt (hr ξ hξ)) hregr hd htriad

/-! ### Full consistent linearization of beam virtual work -/

/-- **Consistent directional derivative of the Bernoulli–Euler beam internal virtual work
integrand** along `(r_B + ε • Δu_B, φ + ε • Δφ)` at `ε = 0`, equal to
`beamTangentStiffnessIntegrand` (`beamMaterialStiffnessIntegrand +
beamGeometricStiffnessIntegrand`). -/
theorem hasDerivAt_beamVirtualWorkIntegrand (E μ : ℝ) (A_B : Set ℝ²)
    {R_B A_2 A_3 r_B δu_B Δu_B : ℝ → ℝ³} {φ δφ Δφ : ℝ → ℝ} {ξ : ℝ}
    (hA2 : DifferentiableAt ℝ A_2 ξ) (hA3 : DifferentiableAt ℝ A_3 ξ)
    (hT : DifferentiableAt ℝ (beamUnitTangent R_B) ξ)
    (htriad : ∀ᶠ s in 𝓝 ξ, IsPositivelyOrientedTriad (beamUnitTangent R_B s) (A_2 s) (A_3 s))
    (hr_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B s)
    (hΔu_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ Δu_B s)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hΔu1 : DifferentiableAt ℝ (beamTangentVec Δu_B) ξ)
    (hφ : DifferentiableAt ℝ φ ξ) (hΔφ : DifferentiableAt ℝ Δφ ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0)
    (hd : srDenom (beamUnitTangent R_B ξ) (beamUnitTangent r_B ξ) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦
        beamVirtualWorkIntegrand E μ A_B (beamMetricScalar R_B ξ) (beamJacobian R_B ξ)
          (beamAxialStrain R_B (fun s ↦ r_B s + ε • Δu_B s) ξ)
          (beamTorsionalStrain (beamTorsion A_2 A_3 ξ) (beamTorsion
            (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
            (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s)) ξ))
          (beamBendingStrain2 R_B A_3 (fun s ↦ r_B s + ε • Δu_B s)
            (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s)) ξ)
          (beamBendingStrain3 R_B A_2 (fun s ↦ r_B s + ε • Δu_B s)
            (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s)) ξ)
          (beamAxialStrainVariation (fun s ↦ r_B s + ε • Δu_B s) δu_B ξ)
          (beamTorsionVariation (beamUnitTangent R_B) (fun s ↦ r_B s + ε • Δu_B s)
            (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
            (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
            δu_B δφ ξ)
          (beamBendingStrain2Variation (beamUnitTangent R_B ξ) (fun s ↦ r_B s + ε • Δu_B s)
            (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
            (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
            δu_B (δφ ξ) ξ)
          (beamBendingStrain3Variation (beamUnitTangent R_B ξ) (fun s ↦ r_B s + ε • Δu_B s)
            (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
            (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
            δu_B (δφ ξ) ξ))
      (beamTangentStiffnessIntegrand E μ A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ ξ) (0 : ℝ) := by
  have hε := hasDerivAt_beamAxialStrain (R_B := R_B)
    hr_ev.self_of_nhds hΔu_ev.self_of_nhds
  have hκ₁ := hasDerivAt_beamTorsion hA2 hA3 hT htriad hr_ev hΔu_ev ha1 hΔu1 hφ hΔφ hreg hd
  have hκ₂ := hasDerivAt_beamBendingStrain2 (R_B := R_B) (φ := φ) (δφ := Δφ)
    htriad.self_of_nhds hr_ev hΔu_ev ha1 hΔu1 hreg hd
  have hκ₃ := hasDerivAt_beamBendingStrain3 (R_B := R_B) (φ := φ) (δφ := Δφ)
    htriad.self_of_nhds hr_ev hΔu_ev ha1 hΔu1 hreg hd
  have hδε := hasDerivAt_beamAxialStrainVariation hr_ev.self_of_nhds hΔu_ev.self_of_nhds
    (δu_B := δu_B)
  have hδκ₁ := hasDerivAt_beamTorsionVariation (δφ := δφ) (Δφ := Δφ)
    htriad.self_of_nhds hT hr_ev hΔu_ev ha1 hΔu1 hreg hd (δu_B := δu_B) (φ := φ)
  have hδκ₂ := hasDerivAt_beamBendingStrain2Variation (δφ := δφ) (Δφ := Δφ)
    htriad.self_of_nhds hr_ev hΔu_ev ha1 hΔu1 hreg hd (δu_B := δu_B) (φ := φ)
  have hδκ₃ := hasDerivAt_beamBendingStrain3Variation (δφ := δφ) (Δφ := Δφ)
    htriad.self_of_nhds hr_ev hΔu_ev ha1 hΔu1 hreg hd (δu_B := δu_B) (φ := φ)
  let A := beamMetricScalar R_B ξ
  let c₀ := E * beamCrossArea A_B / A ^ 2
  let c₁ := μ * beamPolarMoment A_B / A
  let c₂ := E * beamMomentIzz A_B / A ^ 2
  let c₃ := E * beamMomentIyy A_B / A ^ 2
  have ht0 := (hε.const_mul c₀).fun_mul hδε
  have ht1 := (hκ₁.const_mul c₁).fun_mul hδκ₁
  have ht2 := (hκ₂.const_mul c₂).fun_mul hδκ₂
  have ht3 := (hκ₃.const_mul c₃).fun_mul hδκ₃
  have hfull := (((ht0.fun_add ht1).fun_add ht2).fun_add ht3).mul_const (beamJacobian R_B ξ)
  refine (hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_)).congr_deriv ?_
  · simp only [beamVirtualWorkIntegrand_def, beamSectionForce_def, beamSectionTorque_def,
      beamBendingMoment2_def, beamBendingMoment3_def, A, c₀, c₁, c₂, c₃]
  · simp only [zero_smul, add_zero, beamTangentStiffnessIntegrand_def,
      beamMaterialStiffnessIntegrand_def, beamGeometricStiffnessIntegrand_def,
      beamVirtualWorkIntegrand_def, beamSectionForce_def, beamSectionTorque_def,
      beamBendingMoment2_def, beamBendingMoment3_def, A, c₀, c₁, c₂, c₃]
    ring

/-- Integrating the `ε = 0` directional derivative of the perturbed beam internal virtual work
integrand along `(r_B + ε • Δu_B, φ + ε • Δφ)` over any measurable `L_B ⊆ ℝ` yields
`beamTangentStiffness`. -/
theorem setIntegral_deriv_beamVirtualWorkIntegrand_eq_beamTangentStiffness
    (E μ : ℝ) {L_B : Set ℝ} (A_B : Set ℝ²) {R_B A_2 A_3 r_B δu_B Δu_B : ℝ → ℝ³}
    {φ δφ Δφ : ℝ → ℝ}
    (hL : MeasurableSet L_B)
    (hA2 : ∀ ξ ∈ L_B, DifferentiableAt ℝ A_2 ξ) (hA3 : ∀ ξ ∈ L_B, DifferentiableAt ℝ A_3 ξ)
    (hT : ∀ ξ ∈ L_B, DifferentiableAt ℝ (beamUnitTangent R_B) ξ)
    (htriad : ∀ ξ ∈ L_B,
      ∀ᶠ s in 𝓝 ξ, IsPositivelyOrientedTriad (beamUnitTangent R_B s) (A_2 s) (A_3 s))
    (hr_ev : ∀ ξ ∈ L_B, ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B s)
    (hΔu_ev : ∀ ξ ∈ L_B, ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ Δu_B s)
    (ha1 : ∀ ξ ∈ L_B, DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hΔu1 : ∀ ξ ∈ L_B, DifferentiableAt ℝ (beamTangentVec Δu_B) ξ)
    (hφ : ∀ ξ ∈ L_B, DifferentiableAt ℝ φ ξ) (hΔφ : ∀ ξ ∈ L_B, DifferentiableAt ℝ Δφ ξ)
    (hreg : ∀ ξ ∈ L_B, beamTangentVec r_B ξ ≠ 0)
    (hd : ∀ ξ ∈ L_B, srDenom (beamUnitTangent R_B ξ) (beamUnitTangent r_B ξ) ≠ 0) :
    (∫ ξ in L_B, deriv (fun ε : ℝ ↦
        beamVirtualWorkIntegrand E μ A_B (beamMetricScalar R_B ξ) (beamJacobian R_B ξ)
          (beamAxialStrain R_B (fun s ↦ r_B s + ε • Δu_B s) ξ)
          (beamTorsionalStrain (beamTorsion A_2 A_3 ξ) (beamTorsion
            (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
            (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s)) ξ))
          (beamBendingStrain2 R_B A_3 (fun s ↦ r_B s + ε • Δu_B s)
            (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s)) ξ)
          (beamBendingStrain3 R_B A_2 (fun s ↦ r_B s + ε • Δu_B s)
            (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s)) ξ)
          (beamAxialStrainVariation (fun s ↦ r_B s + ε • Δu_B s) δu_B ξ)
          (beamTorsionVariation (beamUnitTangent R_B) (fun s ↦ r_B s + ε • Δu_B s)
            (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
            (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
            δu_B δφ ξ)
          (beamBendingStrain2Variation (beamUnitTangent R_B ξ) (fun s ↦ r_B s + ε • Δu_B s)
            (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
            (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
            δu_B (δφ ξ) ξ)
          (beamBendingStrain3Variation (beamUnitTangent R_B ξ) (fun s ↦ r_B s + ε • Δu_B s)
            (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
            (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
            δu_B (δφ ξ) ξ)) (0 : ℝ)) =
      beamTangentStiffness E μ L_B A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ := by
  rw [beamTangentStiffness_def]
  exact MeasureTheory.setIntegral_congr_fun hL fun ξ hξ ↦
    (hasDerivAt_beamVirtualWorkIntegrand E μ A_B (hA2 ξ hξ) (hA3 ξ hξ) (hT ξ hξ)
      (htriad ξ hξ) (hr_ev ξ hξ) (hΔu_ev ξ hξ) (ha1 ξ hξ) (hΔu1 ξ hξ) (hφ ξ hξ)
      (hΔφ ξ hξ) (hreg ξ hξ) (hd ξ hξ)).deriv

/-! ### Appendix B Eqs. (B2–B4) erratum witness on a smooth curved beam -/

/-- **Counterexample (printed Appendix B Eqs. B2–B4, `beamshell03.tex:4291-4324`)**:
on the curved reference curve `R_B(s) = (s, s² / 2, 0)` with positively oriented reference triad
`T(s) = (1, s, 0) / √(1 + s²)`, `A_2(s) = (-s, 1, 0) / √(1 + s²)`, `A_3(s) = (0, 0, 1)`
(`K_2 = 0`, `K_3 = 1` at `ξ = 0`), deformed curve `r_B(s) = (s², 2 s, s²)` (`a = 4`, `√a = 2`,
`k_2 = k_3 = -1 / 2` at `ξ = 0`), zero twist `φ = 0`, and perturbations
`δu_B(s) = Δu_B(s) = (s, s + s², s)`, `δφ = Δφ = 1` at `ξ = 0`, all standing regularity and
orientation hypotheses hold while every exact second variation component `(Δδκ₁, Δδκ₂, Δδκ₃) =
(-1, 2, 5)` strictly differs from the printed Eqs. (B2–B4) expressions (`(-3 / 2, 4, 0)`, even
after substituting `a` for the undefined scalar `g` in `c^1_{11}`). -/
theorem erratum_beamLinearization_appB :
    let R_B : ℝ → ℝ³ := fun s ↦ toLp 2 ![s, s ^ 2 / 2, 0]
    let A_2 : ℝ → ℝ³ := fun s ↦ toLp 2 ![-s / √(1 + s ^ 2), 1 / √(1 + s ^ 2), 0]
    let A_3 : ℝ → ℝ³ := fun _ ↦ toLp 2 ![0, 0, 1]
    let T : ℝ → ℝ³ := beamUnitTangent R_B
    let r_B : ℝ → ℝ³ := fun s ↦ toLp 2 ![s ^ 2, 2 * s, s ^ 2]
    let φ : ℝ → ℝ := fun _ ↦ 0
    let δu_B : ℝ → ℝ³ := fun s ↦ toLp 2 ![s, s + s ^ 2, s]
    let Δu_B : ℝ → ℝ³ := fun s ↦ toLp 2 ![s, s + s ^ 2, s]
    let δφ : ℝ → ℝ := fun _ ↦ 1
    let Δφ : ℝ → ℝ := fun _ ↦ 1
    let a_2 : ℝ → ℝ³ := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
    let a_3 : ℝ → ℝ³ := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
    let T₀ := T 0
    let T' := deriv T 0
    let t := beamUnitTangent r_B 0
    let t' := deriv (beamUnitTangent r_B) 0
    let a₁ := beamTangentVec r_B 0
    let a := beamMetricScalar r_B 0
    let sqa := √a
    let Γ := beamChristoffel r_B 0
    let t_T := srDenom T₀ t
    let t_I := beamNormalProj t
    let Tct := T₀ ×₃ t
    let Tct' := deriv (fun s ↦ T s ×₃ beamUnitTangent r_B s) 0
    let tdT' := deriv (fun s ↦ ⟪beamUnitTangent r_B s, T s⟫) 0
    let K₂ := beamCurvature2 R_B A_3 0
    let K₃ := beamCurvature3 R_B A_2 0
    let printed_c1_11 : ℝ³ →L[ℝ] ℝ³ :=
      -(1 / a) • (Γ • beamSkewOp T₀ +
          K₂ • ((a₁ ⊗₃ a_2 0) + 2 • (a_2 0 ⊗₃ a₁)) +
          K₃ • ((a₁ ⊗₃ a_3 0) + 2 • (a_3 0 ⊗₃ a₁))) +
        (1 / (a * t_T)) • (2 • Γ • beamSkewOp T₀ - beamSkewOp T' - 4 • Γ • (Tct ⊗₃ t)) +
        (1 / (a * t_T ^ 2)) • (tdT' • beamSkewOp T₀ +
          (Tct ⊗₃ (T' + (2 + ⟪T₀, t⟫) • t' - (3 * tdT') • t - (2 * Γ) • t_I T₀)) +
          (Tct' ⊗₃ ((2 + ⟪T₀, t⟫) • t + T₀))) -
        (2 / (a * t_T ^ 3)) • (Tct ⊗₃ t_I T₀)
    let printed_c1_21 := beamC1Block21 T₀ t a
    let printed_c1_12 := printed_c1_21 + (1 / a) • beamSkewOp T₀
    let printed_Δδκ₁ :=
      ⟪beamTangentVec δu_B 0, printed_c1_11 (beamTangentVec Δu_B 0)⟫ +
        ⟪deriv (beamTangentVec δu_B) 0, printed_c1_21 (beamTangentVec Δu_B 0)⟫ +
        ⟪beamTangentVec δu_B 0, printed_c1_12 (deriv (beamTangentVec Δu_B) 0)⟫
    let printed_c2_11 := beamC2Block11 T₀ (a_2 0) (a_3 0) t sqa Γ K₂ K₃
    let printed_c2_12 := beamC2Block12 T₀ (a_2 0) (a_3 0) t sqa
    let printed_c2_21 := beamC2Block21 T₀ (a_2 0) (a_3 0) t sqa
    let printed_c2_13 : ℝ³ := -(Γ • a_2 0) + (K₂ / (sqa * t_T)) • Tct
    let printed_c2_23 := beamC2Vec23 (a_2 0)
    let printed_c2_33 : ℝ := -K₂
    let printed_Δδκ₂ :=
      ⟪beamTangentVec δu_B 0, printed_c2_11 (beamTangentVec Δu_B 0)⟫ +
        ⟪beamTangentVec δu_B 0, printed_c2_12 (deriv (beamTangentVec Δu_B) 0)⟫ +
        ⟪deriv (beamTangentVec δu_B) 0, printed_c2_21 (beamTangentVec Δu_B 0)⟫ +
        ⟪beamTangentVec δu_B 0, printed_c2_13⟫ * Δφ 0 +
        δφ 0 * ⟪printed_c2_13, beamTangentVec Δu_B 0⟫ +
        ⟪deriv (beamTangentVec δu_B) 0, printed_c2_23⟫ * Δφ 0 +
        δφ 0 * ⟪printed_c2_23, deriv (beamTangentVec Δu_B) 0⟫ +
        δφ 0 * printed_c2_33 * Δφ 0
    let printed_c3_11 := beamC3Block11 T₀ (a_2 0) (a_3 0) t sqa Γ K₂ K₃
    let printed_c3_12 := beamC3Block12 T₀ (a_2 0) (a_3 0) t sqa
    let printed_c3_21 := beamC3Block21 T₀ (a_2 0) (a_3 0) t sqa
    let printed_c3_13 : ℝ³ := -(Γ • a_3 0) + (K₃ / (sqa * t_T)) • Tct
    let printed_c3_23 := beamC3Vec23 (a_3 0)
    let printed_c3_33 : ℝ := -K₃
    let printed_Δδκ₃ :=
      ⟪beamTangentVec δu_B 0, printed_c3_11 (beamTangentVec Δu_B 0)⟫ +
        ⟪beamTangentVec δu_B 0, printed_c3_12 (deriv (beamTangentVec Δu_B) 0)⟫ +
        ⟪deriv (beamTangentVec δu_B) 0, printed_c3_21 (beamTangentVec Δu_B 0)⟫ +
        ⟪beamTangentVec δu_B 0, printed_c3_13⟫ * Δφ 0 +
        δφ 0 * ⟪printed_c3_13, beamTangentVec Δu_B 0⟫ +
        ⟪deriv (beamTangentVec δu_B) 0, printed_c3_23⟫ * Δφ 0 +
        δφ 0 * ⟪printed_c3_23, deriv (beamTangentVec Δu_B) 0⟫ +
        δφ 0 * printed_c3_33 * Δφ 0
    0 < beamJacobian R_B 0 ∧ 0 < beamJacobian r_B 0 ∧
      srDenom (T 0) (beamUnitTangent r_B 0) ≠ 0 ∧
      (∀ᶠ s in 𝓝 0, IsPositivelyOrientedTriad (T s) (A_2 s) (A_3 s)) ∧
      HasDerivAt
        (fun ε : ℝ ↦ beamTorsionVariation T (fun s ↦ r_B s + ε • Δu_B s)
          (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s)
            (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
          (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s)
            (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
          δu_B δφ 0)
        (deltaBeamTorsion T r_B a_2 a_3 δu_B Δu_B 0) 0 ∧
      HasDerivAt
        (fun ε : ℝ ↦ beamBendingStrain2Variation (T 0) (fun s ↦ r_B s + ε • Δu_B s)
          (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s)
            (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
          (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s)
            (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
          δu_B (δφ 0) 0)
        (deltaBeamBendingStrain2 (T 0) r_B a_2 a_3 δu_B Δu_B (δφ 0) (Δφ 0) 0) 0 ∧
      HasDerivAt
        (fun ε : ℝ ↦ beamBendingStrain3Variation (T 0) (fun s ↦ r_B s + ε • Δu_B s)
          (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s)
            (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
          (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s)
            (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
          δu_B (δφ 0) 0)
        (deltaBeamBendingStrain3 (T 0) r_B a_2 a_3 δu_B Δu_B (δφ 0) (Δφ 0) 0) 0 ∧
      deltaBeamTorsion T r_B a_2 a_3 δu_B Δu_B 0 = -1 ∧ printed_Δδκ₁ = -3 / 2 ∧
      deltaBeamTorsion T r_B a_2 a_3 δu_B Δu_B 0 ≠ printed_Δδκ₁ ∧
      deltaBeamBendingStrain2 (T 0) r_B a_2 a_3 δu_B Δu_B (δφ 0) (Δφ 0) 0 = 2 ∧
      printed_Δδκ₂ = 4 ∧
      deltaBeamBendingStrain2 (T 0) r_B a_2 a_3 δu_B Δu_B (δφ 0) (Δφ 0) 0 ≠ printed_Δδκ₂ ∧
      deltaBeamBendingStrain3 (T 0) r_B a_2 a_3 δu_B Δu_B (δφ 0) (Δφ 0) 0 = 5 ∧
      printed_Δδκ₃ = 0 ∧
      deltaBeamBendingStrain3 (T 0) r_B a_2 a_3 δu_B Δu_B (δφ 0) (Δφ 0) 0 ≠ printed_Δδκ₃ := by
  intro R_B A_2 A_3 T r_B φ δu_B Δu_B δφ Δφ a_2 a_3 T₀ T' t t' a₁ a sqa Γ t_T t_I Tct
    Tct' tdT' K₂ K₃ printed_c1_11 printed_c1_21 printed_c1_12 printed_Δδκ₁ printed_c2_11
    printed_c2_12 printed_c2_21 printed_c2_13 printed_c2_23 printed_c2_33 printed_Δδκ₂
    printed_c3_11 printed_c3_12 printed_c3_21 printed_c3_13 printed_c3_23 printed_c3_33
    printed_Δδκ₃
  have hsq_pos : ∀ s : ℝ, 0 < 1 + s ^ 2 := fun s ↦ by positivity
  have hden_pos : ∀ s : ℝ, 0 < √(1 + s ^ 2) := fun s ↦ Real.sqrt_pos.mpr (hsq_pos s)
  have hden_sq : ∀ s : ℝ, √(1 + s ^ 2) ^ 2 = 1 + s ^ 2 :=
    fun s ↦ Real.sq_sqrt (hsq_pos s).le
  have hR_tan : beamTangentVec R_B = fun s ↦ (toLp 2 ![1, s, 0] : ℝ³) := funext fun s ↦ by
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
      simpa using (hasDerivAt_pow 2 s).div_const 2
    exact (hasDerivAt_toLp3 (hasDerivAt_id s) hp (hasDerivAt_const s 0)).deriv
  have hR_deriv : HasDerivAt (beamTangentVec R_B) (toLp 2 ![0, 1, 0]) 0 := by
    rw [hR_tan]
    exact hasDerivAt_toLp3 (hasDerivAt_const 0 1) (hasDerivAt_id 0) (hasDerivAt_const 0 0)
  have hR_m : ∀ s : ℝ, beamMetricScalar R_B s = 1 + s ^ 2 := fun s ↦ by
    rw [beamMetricScalar_def, hR_tan, inner_toLp3]; ring
  have hR_j : ∀ s : ℝ, beamJacobian R_B s = √(1 + s ^ 2) := fun s ↦ by
    rw [beamJacobian_eq_sqrt, hR_m]
  have hR_reg : ∀ s : ℝ, beamTangentVec R_B s ≠ 0 := fun s h ↦ by
    have h0 := congr_arg (fun v : ℝ³ ↦ v.ofLp 0) h
    rw [hR_tan] at h0
    simp at h0
  have hT_eq : ∀ s : ℝ, T s = toLp 2 ![1 / √(1 + s ^ 2), s / √(1 + s ^ 2), 0] := fun s ↦ by
    simp only [T, beamUnitTangent_def, hR_j, hR_tan]
    exact ext_ofLp3 fun i ↦ by fin_cases i <;> simp [div_eq_inv_mul]
  have htriad_all : ∀ s : ℝ, IsPositivelyOrientedTriad (T s) (A_2 s) (A_3 s) := fun s ↦ by
    have hdne : √(1 + s ^ 2) ≠ 0 := (hden_pos s).ne'
    have hdsq : √(1 + s ^ 2) ^ 2 = 1 + s ^ 2 := hden_sq s
    have norm_one_of_sq : ∀ x : ℝ³, ⟪x, x⟫ = 1 → ‖x‖ = 1 := fun x hx ↦ by
      have hsq : ‖x‖ ^ 2 = 1 ^ 2 := by rw [← real_inner_self_eq_norm_sq, hx, one_pow]
      exact (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp hsq
    refine ⟨norm_one_of_sq _ ?_, norm_one_of_sq _ ?_, norm_one_of_sq _ ?_, ?_, ?_, ?_, ?_⟩
    · rw [hT_eq, inner_toLp3]; field_simp [hdne]; linear_combination -hdsq
    · rw [inner_toLp3]; field_simp [hdne]; linear_combination -hdsq
    · rw [inner_toLp3]; norm_num
    · rw [hT_eq, inner_toLp3]; ring
    · rw [hT_eq, inner_toLp3]; ring
    · rw [inner_toLp3]; ring
    · rw [hT_eq, cross_toLp3]
      refine ext_ofLp3 fun i ↦ ?_
      dsimp only [A_3]
      fin_cases i
      · simp
      · simp
      · simp
        field_simp [hdne]
        linarith [hdsq]
  have hr_tan : beamTangentVec r_B = fun s ↦ (toLp 2 ![2 * s, 2, 2 * s] : ℝ³) := funext fun s ↦ by
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by
      simpa [mul_comm] using hasDerivAt_pow 2 s
    exact (hasDerivAt_toLp3 hp (by simpa using (hasDerivAt_id s).const_mul 2) hp).deriv
  have hr_diff : ∀ s : ℝ, DifferentiableAt ℝ r_B s := fun s ↦
    (hasDerivAt_toLp3 (by simpa [mul_comm] using hasDerivAt_pow 2 s)
      (by simpa using (hasDerivAt_id s).const_mul 2)
      (by simpa [mul_comm] using hasDerivAt_pow 2 s)).differentiableAt
  have hr_deriv : HasDerivAt (beamTangentVec r_B) (toLp 2 ![2, 0, 2]) 0 := by
    rw [hr_tan]
    exact hasDerivAt_toLp3 (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2)
      (hasDerivAt_const 0 2) (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2)
  have hδu_tan : beamTangentVec δu_B = fun s ↦ (toLp 2 ![1, 1 + 2 * s, 1] : ℝ³) :=
    funext fun s ↦ by
      have hp : HasDerivAt (fun u : ℝ ↦ u + u ^ 2) (1 + 2 * s) s := by
        simpa [mul_comm] using (hasDerivAt_id s).fun_add (hasDerivAt_pow 2 s)
      exact (hasDerivAt_toLp3 (hasDerivAt_id s) hp (hasDerivAt_id s)).deriv
  have hδu_diff : ∀ s : ℝ, DifferentiableAt ℝ δu_B s := fun s ↦
    (hasDerivAt_toLp3 (hasDerivAt_id s)
      (by simpa [mul_comm] using (hasDerivAt_id s).fun_add (hasDerivAt_pow 2 s))
      (hasDerivAt_id s)).differentiableAt
  have hδu_deriv : HasDerivAt (beamTangentVec δu_B) (toLp 2 ![0, 2, 0]) 0 := by
    rw [hδu_tan]
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s) 2 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) 1).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul 2)
    exact hasDerivAt_toLp3 (hasDerivAt_const 0 1) h1 (hasDerivAt_const 0 1)
  have hΔu_eq : Δu_B = δu_B := rfl
  have hR0_j : beamJacobian R_B 0 = 1 := by rw [hR_j]; norm_num
  have hR0_m : beamMetricScalar R_B 0 = 1 := by rw [hR_m]; norm_num
  have hR0_Γ : beamChristoffel R_B 0 = 0 := by
    rw [beamChristoffel_def, hR_deriv.deriv, hR_tan, hR0_m, inner_toLp3]; norm_num
  have hT0_eq : T₀ = toLp 2 ![1, 0, 0] := by
    dsimp only [T₀]; rw [hT_eq]; norm_num
  have hT_space := hasDerivAt_beamUnitTangent_space hR_deriv.differentiableAt (hR_reg 0)
  have hT'_eq : T' = toLp 2 ![0, 1, 0] := by
    dsimp only [T']
    rw [hT_space.deriv, hR0_m, hR0_Γ, hR_deriv.deriv, zero_smul, sub_zero, Real.sqrt_one,
      inv_one, one_smul]
  have ha1_eq : a₁ = toLp 2 ![0, 2, 0] := by simpa [a₁] using congrFun hr_tan 0
  have hr_reg : beamTangentVec r_B 0 ≠ 0 := by
    change a₁ ≠ 0; rw [ha1_eq]; intro h
    have h1 := congr_arg (fun v : ℝ³ ↦ v.ofLp 1) h; simp at h1
  have ha_eq : a = 4 := by
    dsimp only [a]; rw [beamMetricScalar_def]; change ⟪a₁, a₁⟫ = 4
    rw [ha1_eq, inner_toLp3]; norm_num
  have hsq4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqa_eq : sqa = 2 := by dsimp only [sqa]; rw [ha_eq, hsq4]
  have hr0_j : beamJacobian r_B 0 = 2 := by
    rw [beamJacobian_eq_sqrt]; change √a = 2; rw [ha_eq, hsq4]
  have ht_eq : t = toLp 2 ![0, 1, 0] := by
    dsimp only [t]; rw [beamUnitTangent_def, hr0_j]; change (2 : ℝ)⁻¹ • a₁ = _
    rw [ha1_eq]; exact ext_ofLp3 fun i ↦ by fin_cases i <;> simp
  have htT_eq : t_T = 1 := by
    dsimp only [t_T]; rw [srDenom_def, hT0_eq, ht_eq, inner_toLp3]; norm_num
  have ht_T_ne : srDenom (T 0) (beamUnitTangent r_B 0) ≠ 0 := by
    change t_T ≠ 0; rw [htT_eq]; norm_num
  have hA2_0 : A_2 0 = toLp 2 ![0, 1, 0] := by simp [A_2]
  have hA3_0 : A_3 0 = toLp 2 ![0, 0, 1] := rfl
  have ha2_eq : a_2 0 = toLp 2 ![-1, 0, 0] := by
    simp only [a_2, beamDirector2_def, srDirector_def, φ, Real.cos_zero, Real.sin_zero,
      one_smul, zero_smul, add_zero]
    change A_2 0 - (⟪A_2 0, t⟫ / t_T) • (t + T₀) = _
    rw [htT_eq, hA2_0, ht_eq, hT0_eq, inner_toLp3]
    exact ext_ofLp3 fun i ↦ by fin_cases i <;> simp
  have ha3_eq : a_3 0 = toLp 2 ![0, 0, 1] := by
    simp only [a_3, beamDirector3_def, srDirector_def, φ, Real.cos_zero, Real.sin_zero,
      neg_zero, zero_smul, zero_add, one_smul]
    change A_3 0 - (⟪A_3 0, t⟫ / t_T) • (t + T₀) = _
    rw [htT_eq, hA3_0, ht_eq, hT0_eq, inner_toLp3]
    exact ext_ofLp3 fun i ↦ by fin_cases i <;> simp
  have hΓ_eq : Γ = 0 := by
    dsimp only [Γ]; rw [beamChristoffel_def, hr_deriv.deriv]
    change ⟪toLp 2 ![2, 0, 2], a₁⟫ / a = 0
    rw [ha1_eq, ha_eq, inner_toLp3]; norm_num
  have ht_space := hasDerivAt_beamUnitTangent_space hr_deriv.differentiableAt hr_reg
  have ht'_eq : t' = toLp 2 ![1, 0, 1] := by
    dsimp only [t']
    rw [ht_space.deriv, ← beamJacobian_eq_sqrt, hr0_j, hr_deriv.deriv]
    change (2 : ℝ)⁻¹ • (toLp 2 ![2, 0, 2] - Γ • a₁) = _
    rw [hΓ_eq, zero_smul, sub_zero]
    exact ext_ofLp3 fun i ↦ by fin_cases i <;> simp
  have htdT'_eq : tdT' = 2 := by
    dsimp only [tdT']
    rw [(ht_space.differentiableAt.hasDerivAt.inner ℝ
      hT_space.differentiableAt.hasDerivAt).deriv]
    change ⟪t, T'⟫ + ⟪t', T₀⟫ = 2
    rw [ht_eq, hT'_eq, ht'_eq, hT0_eq, inner_toLp3, inner_toLp3]; norm_num
  have hTct'_eq : Tct' = toLp 2 ![0, -1, 0] := by
    dsimp only [Tct']
    rw [(hasDerivAt_beamCross hT_space.differentiableAt.hasDerivAt
      ht_space.differentiableAt.hasDerivAt).deriv]
    change T' ×₃ t + T₀ ×₃ t' = _
    rw [hT'_eq, ht_eq, hT0_eq, ht'_eq, cross_toLp3, cross_toLp3]
    exact ext_ofLp3 fun i ↦ by fin_cases i <;> simp
  have hK2_eq : K₂ = 0 := by
    dsimp only [K₂]; rw [beamCurvature2_def, hR_deriv.deriv, hA3_0, hR0_m, inner_toLp3]; norm_num
  have hK3_eq : K₃ = 1 := by
    dsimp only [K₃]; rw [beamCurvature3_def, hR_deriv.deriv, hA2_0, hR0_m, inner_toLp3]; norm_num
  have hk2_eq : beamCurvature2 r_B a_3 0 = -1 / 2 := by
    rw [beamCurvature2_def, hr_deriv.deriv, ha3_eq]
    change -⟪toLp 2 ![2, 0, 2], toLp 2 ![0, 0, 1]⟫ / a = -1 / 2
    rw [ha_eq, inner_toLp3]; norm_num
  have hk3_eq : beamCurvature3 r_B a_2 0 = -1 / 2 := by
    rw [beamCurvature3_def, hr_deriv.deriv, ha2_eq]
    change ⟪toLp 2 ![2, 0, 2], toLp 2 ![-1, 0, 0]⟫ / a = -1 / 2
    rw [ha_eq, inner_toLp3]; norm_num
  have hδu1 : beamTangentVec δu_B 0 = toLp 2 ![1, 1, 1] := by
    simpa using congrFun hδu_tan 0
  have hδu2 : deriv (beamTangentVec δu_B) 0 = toLp 2 ![0, 2, 0] := hδu_deriv.deriv
  have hd_κ₁ := hasDerivAt_beamTorsionVariation (φ := φ) (δφ := δφ) (Δφ := Δφ)
    (htriad_all 0) hT_space.differentiableAt (Filter.Eventually.of_forall hr_diff)
    (Filter.Eventually.of_forall hδu_diff) hr_deriv.differentiableAt hδu_deriv.differentiableAt
    hr_reg ht_T_ne (δu_B := δu_B)
  have hd_κ₂ := hasDerivAt_beamBendingStrain2Variation (φ := φ) (δφ := δφ) (Δφ := Δφ)
    (htriad_all 0) (Filter.Eventually.of_forall hr_diff)
    (Filter.Eventually.of_forall hδu_diff) hr_deriv.differentiableAt hδu_deriv.differentiableAt
    hr_reg ht_T_ne (δu_B := δu_B)
  have hd_κ₃ := hasDerivAt_beamBendingStrain3Variation (φ := φ) (δφ := δφ) (Δφ := Δφ)
    (htriad_all 0) (Filter.Eventually.of_forall hr_diff)
    (Filter.Eventually.of_forall hδu_diff) hr_deriv.differentiableAt hδu_deriv.differentiableAt
    hr_reg ht_T_ne (δu_B := δu_B)
  have hT0_val : T 0 = toLp 2 ![1, 0, 0] := hT0_eq
  have hT'_val : deriv T 0 = toLp 2 ![0, 1, 0] := hT'_eq
  have ht_val : beamUnitTangent r_B 0 = toLp 2 ![0, 1, 0] := ht_eq
  have ht'_val : deriv (beamUnitTangent r_B) 0 = toLp 2 ![1, 0, 1] := ht'_eq
  have ha1_val : beamTangentVec r_B 0 = toLp 2 ![0, 2, 0] := ha1_eq
  have ha_val : beamMetricScalar r_B 0 = 4 := ha_eq
  have hΓ_val : beamChristoffel r_B 0 = 0 := hΓ_eq
  have htdT'_val : deriv (fun s ↦ ⟪beamUnitTangent r_B s, T s⟫) 0 = 2 := htdT'_eq
  have hTct'_val : deriv (fun s ↦ T s ×₃ beamUnitTangent r_B s) 0 = toLp 2 ![0, -1, 0] :=
    hTct'_eq
  have hK2_val : beamCurvature2 R_B A_3 0 = 0 := hK2_eq
  have hK3_val : beamCurvature3 R_B A_2 0 = 1 := hK3_eq
  have hΔδκ₁ : deltaBeamTorsion T r_B a_2 a_3 δu_B Δu_B 0 = -1 := by
    simp only [deltaBeamTorsion_apply, hΔu_eq, hδu1, hδu2, beamC1Block11_apply,
      beamC1Block12_apply, beamC1Block21_apply]
    simp only [ha_val, hΓ_val, hk2_eq, hk3_eq, ha1_val, ha2_eq, ha3_eq, hT0_val, hT'_val,
      ht_val, ht'_val, htdT'_val, hTct'_val, srDenom_def, beamNormalProj_apply, add_apply,
      sub_apply, smul_apply, beamSkewOp_apply, beamOuterProd_apply, ← Nat.cast_smul_eq_nsmul ℝ,
      Nat.cast_ofNat, inner_add_right, inner_sub_right, inner_add_left, inner_sub_left,
      real_inner_smul_right, real_inner_smul_left, cross_toLp3, inner_toLp3]
    norm_num
  have hp_κ₁ : printed_Δδκ₁ = -3 / 2 := by
    dsimp only [printed_Δδκ₁, printed_c1_11, printed_c1_12, printed_c1_21, T₀, T', t, t', a₁, a,
      Γ, t_T, t_I, Tct, Tct', tdT', K₂, K₃]
    simp only [hΔu_eq, hδu1, hδu2, beamC1Block21_apply, ha_val, hΓ_val, hK2_val, hK3_val,
      ha1_val, ha2_eq, ha3_eq, hT0_val, hT'_val, ht_val, ht'_val, htdT'_val, hTct'_val,
      srDenom_def, beamNormalProj_apply, add_apply, sub_apply, smul_apply, beamSkewOp_apply,
      beamOuterProd_apply, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, inner_add_right,
      inner_sub_right, inner_add_left, inner_sub_left, real_inner_smul_right,
      real_inner_smul_left, cross_toLp3, inner_toLp3]
    norm_num
  have hΔδκ₂ : deltaBeamBendingStrain2 (T 0) r_B a_2 a_3 δu_B Δu_B (δφ 0) (Δφ 0) 0 = 2 := by
    simp only [deltaBeamBendingStrain2_apply, hΔu_eq, hδu1, hδu2, beamC2Block11_apply,
      beamC2Block12_apply, beamC2Block21_apply, beamC2Vec13_apply, beamC2Vec23_apply,
      beamC2Scalar33_apply]
    simp only [ha_val, hsq4, hΓ_val, hk2_eq, hk3_eq, ha2_eq, ha3_eq, hT0_val, ht_val,
      srDenom_def, beamNormalProj_apply, add_apply, sub_apply, smul_apply, beamSkewOp_apply,
      beamOuterProd_apply, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, inner_add_right,
      inner_sub_right, inner_add_left, inner_sub_left, real_inner_smul_right,
      real_inner_smul_left, cross_toLp3, inner_toLp3, δφ, Δφ]
    norm_num
  have hp_κ₂ : printed_Δδκ₂ = 4 := by
    dsimp only [printed_Δδκ₂, printed_c2_11, printed_c2_12, printed_c2_21, printed_c2_13,
      printed_c2_23, printed_c2_33, T₀, t, a, sqa, Γ, t_T, Tct, K₂, K₃]
    simp only [hΔu_eq, hδu1, hδu2, beamC2Block11_apply, beamC2Block12_apply, beamC2Block21_apply,
      beamC2Vec23_apply, ha_val, hsq4, hΓ_val, hK2_val, hK3_val, ha2_eq, ha3_eq, hT0_val,
      ht_val, srDenom_def, beamNormalProj_apply, add_apply, sub_apply, smul_apply,
      beamSkewOp_apply, beamOuterProd_apply, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat,
      inner_add_right, inner_sub_right, inner_add_left, inner_sub_left, real_inner_smul_right,
      real_inner_smul_left, cross_toLp3, inner_toLp3, δφ, Δφ]
    norm_num
  have hΔδκ₃ : deltaBeamBendingStrain3 (T 0) r_B a_2 a_3 δu_B Δu_B (δφ 0) (Δφ 0) 0 = 5 := by
    simp only [deltaBeamBendingStrain3_apply, hΔu_eq, hδu1, hδu2, beamC3Block11_apply,
      beamC3Block12_apply, beamC3Block21_apply, beamC3Vec13_apply, beamC3Vec23_apply,
      beamC3Scalar33_apply]
    simp only [ha_val, hsq4, hΓ_val, hk2_eq, hk3_eq, ha2_eq, ha3_eq, hT0_val, ht_val,
      tildeC3_11_apply, srDenom_def, beamNormalProj_apply, add_apply, sub_apply, smul_apply,
      beamOuterProd_apply, inner_add_right, inner_sub_right, inner_add_left, inner_sub_left,
      real_inner_smul_right, real_inner_smul_left, cross_toLp3, inner_toLp3, δφ, Δφ]
    norm_num
  have hp_κ₃ : printed_Δδκ₃ = 0 := by
    dsimp only [printed_Δδκ₃, printed_c3_11, printed_c3_12, printed_c3_21, printed_c3_13,
      printed_c3_23, printed_c3_33, T₀, t, a, sqa, Γ, t_T, Tct, K₂, K₃]
    simp only [hΔu_eq, hδu1, hδu2, beamC3Block11_apply, beamC3Block12_apply, beamC3Block21_apply,
      beamC3Vec23_apply, ha_val, hsq4, hΓ_val, hK2_val, hK3_val, ha2_eq, ha3_eq, hT0_val,
      ht_val, tildeC3_11_apply, srDenom_def, beamNormalProj_apply, add_apply, sub_apply,
      smul_apply, beamOuterProd_apply, inner_add_right, inner_sub_right, inner_add_left,
      inner_sub_left, real_inner_smul_right, real_inner_smul_left, cross_toLp3, inner_toLp3, δφ,
      Δφ]
    norm_num
  refine ⟨by rw [hR0_j]; norm_num, by rw [hr0_j]; norm_num, ht_T_ne,
    Filter.Eventually.of_forall htriad_all, hd_κ₁, hd_κ₂, hd_κ₃,
    hΔδκ₁, hp_κ₁, by rw [hΔδκ₁, hp_κ₁]; norm_num,
    hΔδκ₂, hp_κ₂, by rw [hΔδκ₂, hp_κ₂]; norm_num,
    hΔδκ₃, hp_κ₃, by rw [hΔδκ₃, hp_κ₃]; norm_num⟩

end Papers.arxiv_2602_24076
end
