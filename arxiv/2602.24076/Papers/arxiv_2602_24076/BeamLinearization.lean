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

public import Papers.arxiv_2602_24076.BeamVariation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Consistent Linearization of Bernoulli–Euler Beam Potential Energy

This module formalizes Appendix B (`beamshell03.tex`, lines `4263-4363`, Eqs.
B1–B7) of Borković, Gfrerer, and Sauer (`arXiv:2602.24076v1`) on smooth space curves
`ℝ → EuclideanSpace ℝ (Fin 3)` and twist fields `ℝ → ℝ`, proved under standard Lean axioms.
All definitions and theorems live inside `namespace Papers.arxiv_2602_24076`.

## Main declarations

* `Papers.arxiv_2602_24076.deltaBeamAxialStrain`,
  `Papers.arxiv_2602_24076.deltaBeamAxialStrain_symm`, and
  `Papers.arxiv_2602_24076.hasDerivAt_beamAxialStrainVariation`: Eq. (B1) consistent linearization
  `Δδε_{11} = ⟪δu_{B,1}, Δu_{B,1}⟫` and its exact symmetry.
* `Papers.arxiv_2602_24076.tildeC3_11` and
  `Papers.arxiv_2602_24076.tildeC3_11_symm`: Eq. (B6) analytic symmetry proof
  for the non-evidently symmetric core operator `\tilde{c}^3_{11}` under smallest-rotation
  director relations.
* `Papers.arxiv_2602_24076.beamC1Block11`, `Papers.arxiv_2602_24076.beamC1Block21`,
  `Papers.arxiv_2602_24076.beamC1Block12`, `Papers.arxiv_2602_24076.beamC2Block11`,
  `Papers.arxiv_2602_24076.beamC2Block12`, `Papers.arxiv_2602_24076.beamC2Block21`,
  `Papers.arxiv_2602_24076.beamC2Vec13`, `Papers.arxiv_2602_24076.beamC2Vec23`,
  `Papers.arxiv_2602_24076.beamC2Scalar33`, `Papers.arxiv_2602_24076.beamC3Block11`,
  `Papers.arxiv_2602_24076.beamC3Block12`, `Papers.arxiv_2602_24076.beamC3Block21`,
  `Papers.arxiv_2602_24076.beamC3Vec13`, `Papers.arxiv_2602_24076.beamC3Vec23`,
  `Papers.arxiv_2602_24076.beamC3Scalar33`, `Papers.arxiv_2602_24076.deltaBeamTorsion`,
  `Papers.arxiv_2602_24076.deltaBeamBendingStrain2`,
  `Papers.arxiv_2602_24076.deltaBeamBendingStrain3`,
* `Papers.arxiv_2602_24076.hasDerivAt_beamTangentVec_eps`,
  `Papers.arxiv_2602_24076.hasDerivAt_deriv_beamTangentVec_eps`,
  `Papers.arxiv_2602_24076.hasDerivAt_beamMetricScalar_eps`,
  `Papers.arxiv_2602_24076.hasDerivAt_beamJacobian_eps`,
  `Papers.arxiv_2602_24076.hasDerivAt_beamChristoffel_eps`,
  `Papers.arxiv_2602_24076.hasDerivAt_beamUnitTangent_space`,
  `Papers.arxiv_2602_24076.beamCurvature_combo_eq`,
  `Papers.arxiv_2602_24076.hasDerivAt_beamCurvature2_eps`, and
  `Papers.arxiv_2602_24076.hasDerivAt_beamCurvature3_eps`: curve derivatives along
  `(r_B + ε • Δu_B, φ + ε • Δφ)` with exact SR director transport.
* `Papers.arxiv_2602_24076.deltaBeamTorsion`,
  `Papers.arxiv_2602_24076.deltaBeamBendingStrain2`,
  `Papers.arxiv_2602_24076.deltaBeamBendingStrain3`,
  `Papers.arxiv_2602_24076.deltaBeamTorsion_symm`,
  `Papers.arxiv_2602_24076.deltaBeamBendingStrain2_symm`, and
  `Papers.arxiv_2602_24076.deltaBeamBendingStrain3_symm`: exact tangent operators `C¹, C², C³`
  and symmetry of every second variation `Δδκ_i` (`i = 1, 2, 3`). (Second-variation curve
  derivatives, material/geometric beam tangent stiffness, point-moment linearization, and the
  Appendix B erratum witness live in `Papers.arxiv_2602_24076.BeamTangentStiffness`.)

## Source correspondence

* `beamshell03.tex`, Appendix B (`4263-4344`):
  - `4274-4276`: axial strain second variation `Δδε_{11}`.
  - `4278-4328`: curvature tangent operator blocks `C^1, C^2, C^3` and `Δδκ_i`.
  - `4330-4343`: analytic symmetry of `\tilde{c}^3_{11}` and `C^3`.

## Formalization Notes

* `beamshell03.tex`, Appendix B (`4291-4324`, `arXiv:2602.24076v1`):
  1. Line `4291` prints `-1 / g` (undefined `g`, intended `-1 / a`), `T_×` instead of `t_×`, and
     reference curvatures `K_2, K_3` instead of current curvatures `k_2, k_3`; line `4295` omits
     `(t · T)_{,1}` on `-(2 / (a t_T^3)) (T × t) ⊗ (T · t_I)`; line `4297` prints `+(1 / a) T_×`
     instead of `+(1 / a) t_×`.
  2. Lines `4304-4310` (`C^2`) and `4318-4324` (`C^3`) print `K_2, K_3` instead of `k_2, k_3`; line
     `4308` misprints `c^2_{13} := c^3_{31}` (intended `c^2_{31}`); lines `4308` and `4322` divide
     by `√a` (`K_α (T × t) / (√a t_T)`) instead of multiplying (`√a k_α (T × t) / t_T`); lines
     `4310` and `4324` omit the metric scalar `a` (`-K_α` instead of `-a k_α`).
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

/-! ### Private vector, operator, and calculus helpers -/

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
      fun s ↦ (toLp 2 ![(u s ×₃ v s).ofLp 0, (u s ×₃ v s).ofLp 1, (u s ×₃ v s).ofLp 2] : ℝ³) :=
    funext fun _ ↦ ext_ofLp3 fun i ↦ by fin_cases i <;> rfl
  rw [heq]; refine (hasDerivAt_toLp3 hc0 hc1 hc2).congr_deriv ?_
  exact ext_ofLp3 fun i ↦ by fin_cases i <;> simp [beamCross_apply, cross_apply] <;> ring

theorem hasDerivAt_beamTangentVec_eps {r_B Δu_B : ℝ → ℝ³} {ξ : ℝ}
    (hr : DifferentiableAt ℝ r_B ξ) (hΔu : DifferentiableAt ℝ Δu_B ξ) :
    HasDerivAt (fun ε : ℝ ↦ beamTangentVec (fun s ↦ r_B s + ε • Δu_B s) ξ)
      (beamTangentVec Δu_B ξ) (0 : ℝ) := by
  rw [show (fun ε : ℝ ↦ beamTangentVec (fun s ↦ r_B s + ε • Δu_B s) ξ) =
      fun ε : ℝ ↦ beamTangentVec r_B ξ + ε • beamTangentVec Δu_B ξ from funext fun ε ↦ by
    rw [beamTangentVec_def, beamTangentVec_def, beamTangentVec_def]
    exact (hr.hasDerivAt.add (hΔu.hasDerivAt.const_smul ε)).deriv]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (beamTangentVec Δu_B ξ)).const_add
    (beamTangentVec r_B ξ)

theorem hasDerivAt_deriv_beamTangentVec_eps {r_B Δu_B : ℝ → ℝ³} {ξ : ℝ}
    (hr_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B s)
    (hΔu_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ Δu_B s)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hΔu1 : DifferentiableAt ℝ (beamTangentVec Δu_B) ξ) :
    HasDerivAt (fun ε : ℝ ↦ deriv (beamTangentVec (fun s ↦ r_B s + ε • Δu_B s)) ξ)
      (deriv (beamTangentVec Δu_B) ξ) (0 : ℝ) := by
  have heq : (fun ε : ℝ ↦ deriv (beamTangentVec (fun s ↦ r_B s + ε • Δu_B s)) ξ) =
      fun ε : ℝ ↦ deriv (beamTangentVec r_B) ξ + ε • deriv (beamTangentVec Δu_B) ξ := by
    funext ε
    have hev : (fun s ↦ beamTangentVec (fun u ↦ r_B u + ε • Δu_B u) s) =ᶠ[𝓝 ξ]
        fun s ↦ beamTangentVec r_B s + ε • beamTangentVec Δu_B s := by
      filter_upwards [hr_ev, hΔu_ev] with s hrs hΔus
      rw [beamTangentVec_def, beamTangentVec_def, beamTangentVec_def]
      exact (hrs.hasDerivAt.add (hΔus.hasDerivAt.const_smul ε)).deriv
    rw [hev.deriv_eq]; exact (ha1.hasDerivAt.add (hΔu1.hasDerivAt.const_smul ε)).deriv
  rw [heq]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (deriv (beamTangentVec Δu_B) ξ)).const_add
    (deriv (beamTangentVec r_B) ξ)

theorem hasDerivAt_beamMetricScalar_eps {r_B Δu_B : ℝ → ℝ³} {ξ : ℝ}
    (hr : DifferentiableAt ℝ r_B ξ) (hΔu : DifferentiableAt ℝ Δu_B ξ) :
    HasDerivAt (fun ε : ℝ ↦ beamMetricScalar (fun s ↦ r_B s + ε • Δu_B s) ξ)
      (2 * ⟪beamTangentVec r_B ξ, beamTangentVec Δu_B ξ⟫) (0 : ℝ) := by
  have hr0 : (fun s ↦ r_B s + (0 : ℝ) • Δu_B s) = r_B := by funext s; simp
  refine ((hasDerivAt_beamTangentVec_eps hr hΔu).inner ℝ
    (hasDerivAt_beamTangentVec_eps hr hΔu)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (beamMetricScalar_def _ _).symm) |>.congr_deriv ?_
  rw [hr0, real_inner_comm (beamTangentVec Δu_B ξ)]; ring

theorem hasDerivAt_beamJacobian_eps {r_B Δu_B : ℝ → ℝ³} {ξ : ℝ}
    (hr : DifferentiableAt ℝ r_B ξ) (hΔu : DifferentiableAt ℝ Δu_B ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) :
    HasDerivAt (fun ε : ℝ ↦ beamJacobian (fun s ↦ r_B s + ε • Δu_B s) ξ)
      (⟪beamUnitTangent r_B ξ, beamTangentVec Δu_B ξ⟫) (0 : ℝ) := by
  have hr0 : (fun s ↦ r_B s + (0 : ℝ) • Δu_B s) = r_B := by funext s; simp
  have hj_ne : beamJacobian r_B ξ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have ha_ne : beamMetricScalar r_B ξ ≠ 0 := by
    rw [← beamJacobian_sq]; exact pow_ne_zero 2 hj_ne
  refine ((hasDerivAt_beamMetricScalar_eps hr hΔu).sqrt
    (by rw [hr0]; exact ha_ne)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ beamJacobian_eq_sqrt _ _) |>.congr_deriv ?_
  rw [hr0, ← beamJacobian_eq_sqrt, beamUnitTangent_def, real_inner_smul_left]
  field_simp [hj_ne]

theorem hasDerivAt_beamChristoffel_eps {r_B Δu_B : ℝ → ℝ³} {ξ : ℝ}
    (hr_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B s)
    (hΔu_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ Δu_B s)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hΔu1 : DifferentiableAt ℝ (beamTangentVec Δu_B) ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) :
    HasDerivAt (fun ε : ℝ ↦ beamChristoffel (fun s ↦ r_B s + ε • Δu_B s) ξ)
      ((1 / beamMetricScalar r_B ξ) *
        (⟪deriv (beamTangentVec r_B) ξ, beamTangentVec Δu_B ξ⟫ +
          ⟪beamTangentVec r_B ξ, deriv (beamTangentVec Δu_B) ξ⟫ -
          2 * beamChristoffel r_B ξ *
            ⟪beamTangentVec r_B ξ, beamTangentVec Δu_B ξ⟫)) (0 : ℝ) := by
  have hr := hr_ev.self_of_nhds
  have hΔu := hΔu_ev.self_of_nhds
  have hr0 : (fun s ↦ r_B s + (0 : ℝ) • Δu_B s) = r_B := by funext s; simp
  have ha_ne : beamMetricScalar r_B ξ ≠ 0 := by
    rw [← beamJacobian_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hreg)
  have hnum := (hasDerivAt_deriv_beamTangentVec_eps hr_ev hΔu_ev ha1 hΔu1).inner ℝ
    (hasDerivAt_beamTangentVec_eps hr hΔu)
  have hden := hasDerivAt_beamMetricScalar_eps hr hΔu
  refine ((hnum.fun_div hden (by rw [hr0]; exact ha_ne)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ (beamChristoffel_def _ _).symm)).congr_deriv ?_
  rw [hr0, beamChristoffel_def,
    real_inner_comm (beamTangentVec r_B ξ) (deriv (beamTangentVec Δu_B) ξ)]
  field_simp [ha_ne]

private theorem eventually_beamTangentVec_eps_ne {r_B Δu_B : ℝ → ℝ³} {ξ : ℝ}
    (hr : DifferentiableAt ℝ r_B ξ) (hΔu : DifferentiableAt ℝ Δu_B ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), beamTangentVec (fun s ↦ r_B s + ε • Δu_B s) ξ ≠ 0 :=
  (hasDerivAt_beamTangentVec_eps hr hΔu).continuousAt.eventually_ne (by simpa using hreg)

private theorem beamMetricScalar_ne_zero {f : ℝ → ℝ³} {ξ : ℝ} (h : beamTangentVec f ξ ≠ 0) :
    beamMetricScalar f ξ ≠ 0 := by
  rw [beamMetricScalar_def]; exact (inner_self_ne_zero (𝕜 := ℝ)).mpr h

private theorem beamJacobian_ne_zero {f : ℝ → ℝ³} {ξ : ℝ} (h : beamTangentVec f ξ ≠ 0) :
    beamJacobian f ξ ≠ 0 :=
  norm_ne_zero_iff.mpr h

private theorem sqrt_beamMetricScalar_ne_zero {f : ℝ → ℝ³} {ξ : ℝ} (h : beamTangentVec f ξ ≠ 0) :
    √(beamMetricScalar f ξ) ≠ 0 := by
  rw [← beamJacobian_eq_sqrt]; exact beamJacobian_ne_zero h

theorem hasDerivAt_beamUnitTangent_space {r_B : ℝ → ℝ³} {ξ : ℝ}
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ) (hreg : beamTangentVec r_B ξ ≠ 0) :
    HasDerivAt (beamUnitTangent r_B)
      ((√(beamMetricScalar r_B ξ))⁻¹ •
        (deriv (beamTangentVec r_B) ξ - beamChristoffel r_B ξ • beamTangentVec r_B ξ)) ξ := by
  have hj_ne : beamJacobian r_B ξ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have ha_ne : beamMetricScalar r_B ξ ≠ 0 := beamMetricScalar_ne_zero hreg
  have ha_d : HasDerivAt (beamMetricScalar r_B)
      (2 * ⟪deriv (beamTangentVec r_B) ξ, beamTangentVec r_B ξ⟫) ξ := by
    refine (ha1.hasDerivAt.inner ℝ ha1.hasDerivAt).congr_deriv ?_
    rw [real_inner_comm (beamTangentVec r_B ξ), two_mul]
  have hj_d : HasDerivAt (beamJacobian r_B)
      (⟪beamUnitTangent r_B ξ, deriv (beamTangentVec r_B) ξ⟫) ξ := by
    refine ((ha_d.sqrt ha_ne).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (beamJacobian_eq_sqrt r_B))).congr_deriv ?_
    rw [← beamJacobian_eq_sqrt, beamUnitTangent_def, real_inner_smul_left,
      real_inner_comm (beamTangentVec r_B ξ)]
    field_simp [hj_ne]
  refine ((hj_d.fun_inv hj_ne).fun_smul ha1.hasDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (beamUnitTangent_def r_B s).symm) |>.congr_deriv ?_
  rw [← beamJacobian_eq_sqrt, beamUnitTangent_def, beamChristoffel_def, ← beamJacobian_sq,
    beamJacobian_eq_sqrt]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [real_inner_smul_left, real_inner_comm (beamTangentVec r_B ξ), ← beamJacobian_eq_sqrt]
  field_simp [hj_ne]; ring_nf

private theorem deriv_beamUnitTangent_eq_christoffel {r_B : ℝ → ℝ³} {ξ : ℝ}
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ) (hreg : beamTangentVec r_B ξ ≠ 0) :
    deriv (beamUnitTangent r_B) ξ =
      (√(beamMetricScalar r_B ξ))⁻¹ •
        (deriv (beamTangentVec r_B) ξ - beamChristoffel r_B ξ • beamTangentVec r_B ξ) :=
  (hasDerivAt_beamUnitTangent_space ha1 hreg).deriv

private theorem inner_deriv_self_zero {e : ℝ → ℝ³} {ξ : ℝ}
    (he : DifferentiableAt ℝ e ξ) (hunit : ∀ᶠ s in 𝓝 ξ, ‖e s‖ = 1) :
    ⟪e ξ, deriv e ξ⟫ = 0 := by
  have h1 : (fun s ↦ ⟪e s, e s⟫) =ᶠ[𝓝 ξ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hunit] with s hs; simp [hs]
  have hd := (he.hasDerivAt.inner ℝ he.hasDerivAt).unique
    ((hasDerivAt_const ξ (1 : ℝ)).congr_of_eventuallyEq h1)
  rw [real_inner_comm (e ξ) (deriv e ξ)] at hd; linarith

theorem beamCurvature_combo_eq {r_B a_2 a_3 : ℝ → ℝ³} {ξ : ℝ}
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ) (hreg : beamTangentVec r_B ξ ≠ 0)
    (htriad : IsPositivelyOrientedTriad (beamUnitTangent r_B ξ) (a_2 ξ) (a_3 ξ)) :
    beamCurvature2 r_B a_3 ξ • a_2 ξ + beamCurvature3 r_B a_2 ξ • a_3 ξ =
      (√(beamMetricScalar r_B ξ))⁻¹ •
        (beamUnitTangent r_B ξ ×₃ deriv (beamUnitTangent r_B) ξ) := by
  have hj_ne : beamJacobian r_B ξ ≠ 0 := norm_ne_zero_iff.mpr hreg
  rw [deriv_beamUnitTangent_eq ha1 hreg htriad, beamCross_sub_right, beamCross_smul_right,
    beamCross_smul_right, htriad.2.2.2.2.2.2, htriad.cross_one_three, ← beamJacobian_eq_sqrt]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  field_simp [hj_ne]; ring

private theorem beamCurvature_combo_eq_tangent {r_B a_2 a_3 : ℝ → ℝ³} {ξ : ℝ}
    (hreg : beamTangentVec r_B ξ ≠ 0)
    (htriad : IsPositivelyOrientedTriad (beamUnitTangent r_B ξ) (a_2 ξ) (a_3 ξ)) :
    beamCurvature2 r_B a_3 ξ • a_2 ξ + beamCurvature3 r_B a_2 ξ • a_3 ξ =
      (beamMetricScalar r_B ξ)⁻¹ •
        (beamUnitTangent r_B ξ ×₃ deriv (beamTangentVec r_B) ξ) := by
  have ha_ne : beamMetricScalar r_B ξ ≠ 0 := beamMetricScalar_ne_zero hreg
  have ha1' := deriv_beamTangentVec_eq hreg htriad
  rw [ha1', beamCross_sub_right, beamCross_add_right, beamCross_smul_right, beamCross_smul_right,
    beamCross_smul_right, ← beamTangentVec_eq_smul_beamUnitTangent, beamCross_smul_right,
    beamCross_self, smul_zero, smul_zero, zero_add, htriad.2.2.2.2.2.2, htriad.cross_one_three]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  field_simp [ha_ne]; ring

theorem hasDerivAt_beamCurvature2_eps {A_2 A_3 T r_B Δu_B : ℝ → ℝ³} {φ Δφ : ℝ → ℝ}
    {ξ : ℝ} (htriad : IsPositivelyOrientedTriad (T ξ) (A_2 ξ) (A_3 ξ))
    (hr_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B s)
    (hΔu_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ Δu_B s)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hΔu1 : DifferentiableAt ℝ (beamTangentVec Δu_B) ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) (hd : srDenom (T ξ) (beamUnitTangent r_B ξ) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦
        beamCurvature2 (fun s ↦ r_B s + ε • Δu_B s)
          (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s)
            (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s)) ξ)
      ((1 / beamMetricScalar r_B ξ) *
        (beamBendingStrain2Variation (T ξ) r_B
          (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
          (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
          Δu_B (Δφ ξ) ξ -
        2 * beamCurvature2 r_B
          (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)) ξ *
          ⟪beamTangentVec r_B ξ, beamTangentVec Δu_B ξ⟫)) (0 : ℝ) := by
  have ha_ne : beamMetricScalar r_B ξ ≠ 0 := beamMetricScalar_ne_zero hreg
  have ha1_ε := hasDerivAt_deriv_beamTangentVec_eps hr_ev hΔu_ev ha1 hΔu1
  have ha3_ε := hasDerivAt_beamDirector3_eq_var (φ₀ := φ ξ) (δφ := Δφ ξ) htriad
    hr_ev.self_of_nhds hΔu_ev.self_of_nhds hreg hd
  have hnum := (ha1_ε.inner ℝ ha3_ε).neg
  have hden := hasDerivAt_beamMetricScalar_eps hr_ev.self_of_nhds hΔu_ev.self_of_nhds
  have hr0 : (fun s ↦ r_B s + (0 : ℝ) • Δu_B s) = r_B := by funext s; simp
  have hfn : (fun ε : ℝ ↦
      beamCurvature2 (fun s ↦ r_B s + ε • Δu_B s)
        (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s)
          (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s)) ξ) =
      fun ε : ℝ ↦
        -(⟪deriv (beamTangentVec (fun s ↦ r_B s + ε • Δu_B s)) ξ,
            beamDirector3 (A_2 ξ) (A_3 ξ) (T ξ)
              (beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ) (φ ξ + ε • Δφ ξ)⟫) /
          beamMetricScalar (fun s ↦ r_B s + ε • Δu_B s) ξ := by
    funext ε; rw [beamCurvature2_def]
  rw [hfn]
  refine (hnum.fun_div hden (by rw [hr0]; exact ha_ne)).congr_deriv ?_
  have hvar := beamBendingStrain2Variation_eq_inner (T := T ξ) (r_B := r_B)
    (a_2 := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
    (a_3 := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
    (δu_B := Δu_B) (δφ := Δφ ξ) (ξ := ξ) hreg
    (isPositivelyOrientedTriad_beamDirector htriad (norm_beamUnitTangent hreg) hd (φ ξ))
  have hk2 : -⟪deriv (beamTangentVec r_B) ξ,
      beamDirector3 (A_2 ξ) (A_3 ξ) (T ξ) (beamUnitTangent r_B ξ) (φ ξ)⟫ =
      beamMetricScalar r_B ξ * beamCurvature2 r_B
        (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)) ξ := by
    rw [beamCurvature2_def]; field_simp [ha_ne]
  simp only [Pi.neg_apply, zero_smul, add_zero]
  have hr0_apply : (fun s ↦ r_B s) = r_B := rfl
  change (-(⟪deriv (beamTangentVec fun s ↦ r_B s) ξ, _⟫ +
      ⟪deriv (beamTangentVec Δu_B) ξ,
        beamDirector3 (A_2 ξ) (A_3 ξ) (T ξ) (beamUnitTangent (fun s ↦ r_B s) ξ) (φ ξ)⟫) *
      beamMetricScalar (fun s ↦ r_B s) ξ -
    -⟪deriv (beamTangentVec fun s ↦ r_B s) ξ,
        beamDirector3 (A_2 ξ) (A_3 ξ) (T ξ) (beamUnitTangent (fun s ↦ r_B s) ξ) (φ ξ)⟫ *
      (2 * ⟪beamTangentVec r_B ξ, beamTangentVec Δu_B ξ⟫)) /
      beamMetricScalar (fun s ↦ r_B s) ξ ^ 2 = _
  rw [hr0_apply, hk2,
    real_inner_comm (beamDirector3 _ _ _ _ _) (deriv (beamTangentVec Δu_B) ξ), hvar]
  field_simp [ha_ne]; ring

theorem hasDerivAt_beamCurvature3_eps {A_2 A_3 T r_B Δu_B : ℝ → ℝ³} {φ Δφ : ℝ → ℝ}
    {ξ : ℝ} (htriad : IsPositivelyOrientedTriad (T ξ) (A_2 ξ) (A_3 ξ))
    (hr_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B s)
    (hΔu_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ Δu_B s)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hΔu1 : DifferentiableAt ℝ (beamTangentVec Δu_B) ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) (hd : srDenom (T ξ) (beamUnitTangent r_B ξ) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦
        beamCurvature3 (fun s ↦ r_B s + ε • Δu_B s)
          (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s)
            (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s)) ξ)
      ((1 / beamMetricScalar r_B ξ) *
        (beamBendingStrain3Variation (T ξ) r_B
          (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
          (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
          Δu_B (Δφ ξ) ξ -
        2 * beamCurvature3 r_B
          (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)) ξ *
          ⟪beamTangentVec r_B ξ, beamTangentVec Δu_B ξ⟫)) (0 : ℝ) := by
  have ha_ne : beamMetricScalar r_B ξ ≠ 0 := beamMetricScalar_ne_zero hreg
  have ha1_ε := hasDerivAt_deriv_beamTangentVec_eps hr_ev hΔu_ev ha1 hΔu1
  have ha2_ε := hasDerivAt_beamDirector2_eq_var (φ₀ := φ ξ) (δφ := Δφ ξ) htriad
    hr_ev.self_of_nhds hΔu_ev.self_of_nhds hreg hd
  have hnum := ha1_ε.inner ℝ ha2_ε
  have hden := hasDerivAt_beamMetricScalar_eps hr_ev.self_of_nhds hΔu_ev.self_of_nhds
  have hr0 : (fun s ↦ r_B s + (0 : ℝ) • Δu_B s) = r_B := by funext s; simp
  have hfn : (fun ε : ℝ ↦
      beamCurvature3 (fun s ↦ r_B s + ε • Δu_B s)
        (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s)
          (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s)) ξ) =
      fun ε : ℝ ↦
        ⟪deriv (beamTangentVec (fun s ↦ r_B s + ε • Δu_B s)) ξ,
          beamDirector2 (A_2 ξ) (A_3 ξ) (T ξ)
            (beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ) (φ ξ + ε • Δφ ξ)⟫ /
          beamMetricScalar (fun s ↦ r_B s + ε • Δu_B s) ξ := by
    funext ε; rw [beamCurvature3_def]
  rw [hfn]
  refine (hnum.fun_div hden (by rw [hr0]; exact ha_ne)).congr_deriv ?_
  have hvar := beamBendingStrain3Variation_eq_inner (T := T ξ) (r_B := r_B)
    (a_2 := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
    (a_3 := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
    (δu_B := Δu_B) (δφ := Δφ ξ) (ξ := ξ) hreg
    (isPositivelyOrientedTriad_beamDirector htriad (norm_beamUnitTangent hreg) hd (φ ξ))
  have hk3 : ⟪deriv (beamTangentVec r_B) ξ,
      beamDirector2 (A_2 ξ) (A_3 ξ) (T ξ) (beamUnitTangent r_B ξ) (φ ξ)⟫ =
      beamMetricScalar r_B ξ * beamCurvature3 r_B
        (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)) ξ := by
    rw [beamCurvature3_def]; field_simp [ha_ne]
  simp only [zero_smul, add_zero]
  change ((⟪deriv (beamTangentVec fun s ↦ r_B s) ξ, _⟫ +
      ⟪deriv (beamTangentVec Δu_B) ξ,
        beamDirector2 (A_2 ξ) (A_3 ξ) (T ξ) (beamUnitTangent (fun s ↦ r_B s) ξ) (φ ξ)⟫) *
      beamMetricScalar (fun s ↦ r_B s) ξ -
    ⟪deriv (beamTangentVec fun s ↦ r_B s) ξ,
        beamDirector2 (A_2 ξ) (A_3 ξ) (T ξ) (beamUnitTangent (fun s ↦ r_B s) ξ) (φ ξ)⟫ *
      (2 * ⟪beamTangentVec r_B ξ, beamTangentVec Δu_B ξ⟫)) /
      beamMetricScalar (fun s ↦ r_B s) ξ ^ 2 = _
  rw [show (fun s ↦ r_B s) = r_B from rfl, hk3,
    real_inner_comm (beamDirector2 _ _ _ _ _) (deriv (beamTangentVec Δu_B) ξ), hvar]
  field_simp [ha_ne]; ring

/-! ### Eq. (B1): Linearization of axial strain variation -/

/-- Consistent linearization of the axial strain variation:
`Δδε_{11} = ⟪δu_{B,1}, Δu_{B,1}⟫` (Eq. B1, line `4275`). -/
def deltaBeamAxialStrain (δu_B Δu_B : ℝ → ℝ³) (ξ : ℝ) : ℝ :=
  ⟪beamTangentVec δu_B ξ, beamTangentVec Δu_B ξ⟫

theorem deltaBeamAxialStrain_def (δu_B Δu_B : ℝ → ℝ³) (ξ : ℝ) :
    deltaBeamAxialStrain δu_B Δu_B ξ =
      ⟪beamTangentVec δu_B ξ, beamTangentVec Δu_B ξ⟫ := by rfl

@[simp, grind =]
theorem deltaBeamAxialStrain_apply (δu_B Δu_B : ℝ → ℝ³) (ξ : ℝ) :
    deltaBeamAxialStrain δu_B Δu_B ξ =
      ⟪beamTangentVec δu_B ξ, beamTangentVec Δu_B ξ⟫ := by rfl

/-- Exact symmetry of `Δδε_{11}` under exchanging `(δu_B, Δu_B)`. -/
theorem deltaBeamAxialStrain_symm (δu_B Δu_B : ℝ → ℝ³) (ξ : ℝ) :
    deltaBeamAxialStrain δu_B Δu_B ξ = deltaBeamAxialStrain Δu_B δu_B ξ := by
  rw [deltaBeamAxialStrain_def, deltaBeamAxialStrain_def, real_inner_comm]

/-- Consistent directional derivative of `beamAxialStrainVariation` along `r_B + ε • Δu_B` at
`ε = 0`. -/
theorem hasDerivAt_beamAxialStrainVariation {r_B δu_B Δu_B : ℝ → ℝ³} {ξ : ℝ}
    (hr : DifferentiableAt ℝ r_B ξ) (hΔu : DifferentiableAt ℝ Δu_B ξ) :
    HasDerivAt
      (fun ε : ℝ ↦ beamAxialStrainVariation (fun s ↦ r_B s + ε • Δu_B s) δu_B ξ)
      (deltaBeamAxialStrain δu_B Δu_B ξ) (0 : ℝ) := by
  refine ((hasDerivAt_beamTangentVec_eps hr hΔu).inner ℝ
    (hasDerivAt_const (0 : ℝ) (beamTangentVec δu_B ξ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ beamAxialStrainVariation_def _ _ _) |>.congr_deriv ?_
  rw [deltaBeamAxialStrain_def, real_inner_comm (beamTangentVec δu_B ξ)]
  simp

/-! ### Eq. (B6): Non-evidently symmetric core operator `\tilde{c}^3_{11}` -/

/-- Core operator `\tilde{c}^3_{11} = a_2 ⊗ a_3 + (1 / t_T) (T_× - 2 (T × t) ⊗ t -
(1 / t_T) (T × t) ⊗ (t_I T))` appearing inside `c^3_{11}`, `-c^2_{11}`, and `c^1_{21}`
(Eq. B6, lines `4333-4340`). -/
def tildeC3_11 (T a_2 a_3 t : ℝ³) : ℝ³ →L[ℝ] ℝ³ :=
  (a_2 ⊗₃ a_3) + (1 / srDenom T t) • (beamSkewOp T - 2 • ((T ×₃ t) ⊗₃ t) -
    (1 / srDenom T t) • ((T ×₃ t) ⊗₃ (beamNormalProj t T)))

theorem tildeC3_11_def (T a_2 a_3 t : ℝ³) :
    tildeC3_11 T a_2 a_3 t =
      (a_2 ⊗₃ a_3) + (1 / srDenom T t) • (beamSkewOp T - 2 • ((T ×₃ t) ⊗₃ t) -
        (1 / srDenom T t) • ((T ×₃ t) ⊗₃ (beamNormalProj t T))) := by rfl

@[simp, grind =]
theorem tildeC3_11_apply (T a_2 a_3 t v : ℝ³) :
    tildeC3_11 T a_2 a_3 t v =
      ⟪a_3, v⟫ • a_2 + (1 / srDenom T t) • (T ×₃ v - (2 * ⟪t, v⟫) • (T ×₃ t) -
        (⟪beamNormalProj t T, v⟫ / srDenom T t) • (T ×₃ t)) := by
  rw [tildeC3_11_def]
  simp only [add_apply, sub_apply, smul_apply, beamOuterProd_apply, beamSkewOp_apply, smul_sub,
    smul_smul]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- **Eq. (B6) analytic symmetry of `\tilde{c}^3_{11}`**:
for any positively oriented orthonormal triad `(t, a_2, a_3)` and unit reference tangent `T` with
`srDenom T t ≠ 0`, `⟪p, \tilde{c}^3_{11} m⟫ = ⟪m, \tilde{c}^3_{11} p⟫` for all `p, m ∈ ℝ³`. -/
theorem tildeC3_11_symm {T a_2 a_3 t : ℝ³} (hT : ‖T‖ = 1)
    (htriad : IsPositivelyOrientedTriad t a_2 a_3) (hd : srDenom T t ≠ 0) (p m : ℝ³) :
    ⟪p, tildeC3_11 T a_2 a_3 t m⟫ = ⟪m, tildeC3_11 T a_2 a_3 t p⟫ := by
  have hT_sq : ⟪T, T⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hT, one_pow]
  have ht_sq : ⟪t, t⟫ = 1 := by rw [real_inner_self_eq_norm_sq, htriad.1, one_pow]
  have hskew : ⟪p, T ×₃ m⟫ - ⟪m, T ×₃ p⟫ = -(2 * ⟪T, p ×₃ m⟫) := by
    rw [real_inner_comm (T ×₃ m) p, inner_beamCross_left, beamCross_anticomm m p,
      inner_neg_right, real_inner_comm (T ×₃ p) m, inner_beamCross_left]
    ring
  have hbac1 : (T ×₃ t) ×₃ t = ⟪T, t⟫ • t - T := by
    rw [beamCross_beamCross_left, ht_sq, one_smul]
  have hbac2 : (T ×₃ t) ×₃ (beamNormalProj t T) = (1 - ⟪T, t⟫ ^ 2) • t := by
    rw [beamNormalProj_apply, beamCross_sub_right, beamCross_smul_right, hbac1,
      beamCross_beamCross_left, hT_sq, one_smul, real_inner_comm t T]
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have haxial : a_2 ×₃ a_3 + (1 / srDenom T t) • ((-2 : ℝ) • T - (2 : ℝ) • ((T ×₃ t) ×₃ t) -
      (1 / srDenom T t) • ((T ×₃ t) ×₃ (beamNormalProj t T))) = 0 := by
    rw [htriad.cross_two_three, hbac1, hbac2, srDenom_def]
    have hd' : 1 + ⟪T, t⟫ ≠ 0 := by simpa [srDenom_def] using hd
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    field_simp [hd']; ring
  have hsub : ⟪p, tildeC3_11 T a_2 a_3 t m⟫ - ⟪m, tildeC3_11 T a_2 a_3 t p⟫ =
      ⟪a_2 ×₃ a_3 + (1 / srDenom T t) • ((-2 : ℝ) • T - (2 : ℝ) • ((T ×₃ t) ×₃ t) -
        (1 / srDenom T t) • ((T ×₃ t) ×₃ (beamNormalProj t T))), p ×₃ m⟫ := by
    have hs1 := inner_beamOuterProd_skew a_2 a_3 p m
    have hs2 := inner_beamOuterProd_skew (T ×₃ t) t p m
    have hs3 := inner_beamOuterProd_skew (T ×₃ t) (beamNormalProj t T) p m
    have hlhs : ⟪p, tildeC3_11 T a_2 a_3 t m⟫ - ⟪m, tildeC3_11 T a_2 a_3 t p⟫ =
        (⟪p, (a_2 ⊗₃ a_3) m⟫ - ⟪m, (a_2 ⊗₃ a_3) p⟫) +
          (1 / srDenom T t) * (⟪p, T ×₃ m⟫ - ⟪m, T ×₃ p⟫) -
          (2 / srDenom T t) * (⟪p, ((T ×₃ t) ⊗₃ t) m⟫ - ⟪m, ((T ×₃ t) ⊗₃ t) p⟫) -
          (1 / srDenom T t ^ 2) * (⟪p, ((T ×₃ t) ⊗₃ beamNormalProj t T) m⟫ -
            ⟪m, ((T ×₃ t) ⊗₃ beamNormalProj t T) p⟫) := by
      rw [tildeC3_11_def]
      simp only [add_apply, sub_apply, smul_apply, beamSkewOp_apply, inner_add_right,
        inner_sub_right, real_inner_smul_right, two_nsmul]
      ring
    have hrhs : ⟪a_2 ×₃ a_3 + (1 / srDenom T t) • ((-2 : ℝ) • T - (2 : ℝ) • ((T ×₃ t) ×₃ t) -
        (1 / srDenom T t) • ((T ×₃ t) ×₃ (beamNormalProj t T))), p ×₃ m⟫ =
        ⟪a_2 ×₃ a_3, p ×₃ m⟫ + (1 / srDenom T t) * (-(2 * ⟪T, p ×₃ m⟫)) -
          (2 / srDenom T t) * ⟪(T ×₃ t) ×₃ t, p ×₃ m⟫ -
          (1 / srDenom T t ^ 2) * ⟪(T ×₃ t) ×₃ beamNormalProj t T, p ×₃ m⟫ := by
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
      ring
    rw [hlhs, hrhs, hs1, hskew, hs2, hs3]
  rw [haxial, inner_zero_left] at hsub; linarith

/-! ### Appendix B tangent operator blocks `C¹, C², C³` and second strain variations -/

/-- Diagonal `(1, 1)` block `c^1_{11}` of the torsional second variation operator `C^1`
(Eq. B2, lines `4291-4295`, corrected from `-1 / g`, `T_×`, `K_α`, and omitted `(t · T)_{,1}`). -/
def beamC1Block11 (T r_B a_2 a_3 : ℝ → ℝ³) (ξ : ℝ) : ℝ³ →L[ℝ] ℝ³ :=
  let t := beamUnitTangent r_B ξ
  let t' := deriv (beamUnitTangent r_B) ξ
  let T₀ := T ξ
  let T' := deriv T ξ
  let a₁ := beamTangentVec r_B ξ
  let a := beamMetricScalar r_B ξ
  let t_T := srDenom T₀ t
  let Γ := beamChristoffel r_B ξ
  let t_I := beamNormalProj t
  let Tct := T₀ ×₃ t
  let Tct' := deriv (fun s ↦ T s ×₃ beamUnitTangent r_B s) ξ
  let tdT' := deriv (fun s ↦ ⟪beamUnitTangent r_B s, T s⟫) ξ
  let k₂ := beamCurvature2 r_B a_3 ξ
  let k₃ := beamCurvature3 r_B a_2 ξ
  (-(1 / a) • (Γ • beamSkewOp t +
      k₂ • ((a₁ ⊗₃ a_2 ξ) + 2 • (a_2 ξ ⊗₃ a₁)) +
      k₃ • ((a₁ ⊗₃ a_3 ξ) + 2 • (a_3 ξ ⊗₃ a₁))) +
    (1 / (a * t_T)) • (2 • Γ • beamSkewOp T₀ - beamSkewOp T' - 4 • Γ • (Tct ⊗₃ t)) +
    (1 / (a * t_T ^ 2)) • (tdT' • beamSkewOp T₀ +
      (Tct ⊗₃ (T' + (2 + ⟪T₀, t⟫) • t' - (3 * tdT') • t - (2 * Γ) • t_I T₀)) +
      (Tct' ⊗₃ ((2 + ⟪T₀, t⟫) • t + T₀))) -
    ((2 * tdT') / (a * t_T ^ 3)) • (Tct ⊗₃ t_I T₀))

theorem beamC1Block11_def (T r_B a_2 a_3 : ℝ → ℝ³) (ξ : ℝ) :
    beamC1Block11 T r_B a_2 a_3 ξ =
      let t := beamUnitTangent r_B ξ
      let t' := deriv (beamUnitTangent r_B) ξ
      let T₀ := T ξ
      let T' := deriv T ξ
      let a₁ := beamTangentVec r_B ξ
      let a := beamMetricScalar r_B ξ
      let t_T := srDenom T₀ t
      let Γ := beamChristoffel r_B ξ
      let t_I := beamNormalProj t
      let Tct := T₀ ×₃ t
      let Tct' := deriv (fun s ↦ T s ×₃ beamUnitTangent r_B s) ξ
      let tdT' := deriv (fun s ↦ ⟪beamUnitTangent r_B s, T s⟫) ξ
      let k₂ := beamCurvature2 r_B a_3 ξ
      let k₃ := beamCurvature3 r_B a_2 ξ
      (-(1 / a) • (Γ • beamSkewOp t +
          k₂ • ((a₁ ⊗₃ a_2 ξ) + 2 • (a_2 ξ ⊗₃ a₁)) +
          k₃ • ((a₁ ⊗₃ a_3 ξ) + 2 • (a_3 ξ ⊗₃ a₁))) +
        (1 / (a * t_T)) • (2 • Γ • beamSkewOp T₀ - beamSkewOp T' - 4 • Γ • (Tct ⊗₃ t)) +
        (1 / (a * t_T ^ 2)) • (tdT' • beamSkewOp T₀ +
          (Tct ⊗₃ (T' + (2 + ⟪T₀, t⟫) • t' - (3 * tdT') • t - (2 * Γ) • t_I T₀)) +
          (Tct' ⊗₃ ((2 + ⟪T₀, t⟫) • t + T₀))) -
        ((2 * tdT') / (a * t_T ^ 3)) • (Tct ⊗₃ t_I T₀)) := by rfl

@[simp, grind =]
theorem beamC1Block11_apply (T r_B a_2 a_3 : ℝ → ℝ³) (ξ : ℝ) (v : ℝ³) :
    beamC1Block11 T r_B a_2 a_3 ξ v =
      (let t := beamUnitTangent r_B ξ
      let t' := deriv (beamUnitTangent r_B) ξ
      let T₀ := T ξ
      let T' := deriv T ξ
      let a₁ := beamTangentVec r_B ξ
      let a := beamMetricScalar r_B ξ
      let t_T := srDenom T₀ t
      let Γ := beamChristoffel r_B ξ
      let t_I := beamNormalProj t
      let Tct := T₀ ×₃ t
      let Tct' := deriv (fun s ↦ T s ×₃ beamUnitTangent r_B s) ξ
      let tdT' := deriv (fun s ↦ ⟪beamUnitTangent r_B s, T s⟫) ξ
      let k₂ := beamCurvature2 r_B a_3 ξ
      let k₃ := beamCurvature3 r_B a_2 ξ
      (-(1 / a) • (Γ • beamSkewOp t +
          k₂ • ((a₁ ⊗₃ a_2 ξ) + 2 • (a_2 ξ ⊗₃ a₁)) +
          k₃ • ((a₁ ⊗₃ a_3 ξ) + 2 • (a_3 ξ ⊗₃ a₁))) +
        (1 / (a * t_T)) • (2 • Γ • beamSkewOp T₀ - beamSkewOp T' - 4 • Γ • (Tct ⊗₃ t)) +
        (1 / (a * t_T ^ 2)) • (tdT' • beamSkewOp T₀ +
          (Tct ⊗₃ (T' + (2 + ⟪T₀, t⟫) • t' - (3 * tdT') • t - (2 * Γ) • t_I T₀)) +
          (Tct' ⊗₃ ((2 + ⟪T₀, t⟫) • t + T₀))) -
        ((2 * tdT') / (a * t_T ^ 3)) • (Tct ⊗₃ t_I T₀))) v := by rfl

/-- Off-diagonal `(2, 1)` block `c^1_{21}` of `C^1` (Eq. B2, line `4296`). -/
def beamC1Block21 (T₀ t : ℝ³) (a : ℝ) : ℝ³ →L[ℝ] ℝ³ :=
  let t_T := srDenom T₀ t
  (1 / (a * t_T ^ 2)) • ((T₀ ×₃ t) ⊗₃ beamNormalProj t T₀) +
    (1 / (a * t_T)) • (2 • ((T₀ ×₃ t) ⊗₃ t) - beamSkewOp T₀)

theorem beamC1Block21_def (T₀ t : ℝ³) (a : ℝ) :
    beamC1Block21 T₀ t a =
      let t_T := srDenom T₀ t
      (1 / (a * t_T ^ 2)) • ((T₀ ×₃ t) ⊗₃ beamNormalProj t T₀) +
        (1 / (a * t_T)) • (2 • ((T₀ ×₃ t) ⊗₃ t) - beamSkewOp T₀) := by rfl

@[simp, grind =]
theorem beamC1Block21_apply (T₀ t : ℝ³) (a : ℝ) (v : ℝ³) :
    beamC1Block21 T₀ t a v =
      ((1 / (a * srDenom T₀ t ^ 2)) * ⟪beamNormalProj t T₀, v⟫) • (T₀ ×₃ t) +
        (1 / (a * srDenom T₀ t)) • ((2 * ⟪t, v⟫) • (T₀ ×₃ t) - T₀ ×₃ v) := by
  rw [beamC1Block21_def]
  simp only [add_apply, sub_apply, smul_apply, beamOuterProd_apply, beamSkewOp_apply, smul_sub,
    smul_smul]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Off-diagonal `(1, 2)` block `c^1_{12} = c^1_{21} + (1 / a) t_×` of `C^1` (Eq. B2, line
`4297`, corrected from `+(1 / a) T_×`). -/
def beamC1Block12 (T₀ t : ℝ³) (a : ℝ) : ℝ³ →L[ℝ] ℝ³ :=
  beamC1Block21 T₀ t a + (1 / a) • beamSkewOp t

theorem beamC1Block12_def (T₀ t : ℝ³) (a : ℝ) :
    beamC1Block12 T₀ t a = beamC1Block21 T₀ t a + (1 / a) • beamSkewOp t := by rfl

@[simp, grind =]
theorem beamC1Block12_apply (T₀ t : ℝ³) (a : ℝ) (v : ℝ³) :
    beamC1Block12 T₀ t a v = beamC1Block21 T₀ t a v + (1 / a) • (t ×₃ v) := by rfl

/-- Consistent second variation of the torsional reference strain:
`Δδκ_1 = ⟪δu_{B,1}, c^1_{11} Δu_{B,1}⟫ + ⟪δu_{B,11}, c^1_{21} Δu_{B,1}⟫ +
⟪δu_{B,1}, c^1_{12} Δu_{B,11}⟫`. -/
def deltaBeamTorsion (T r_B a_2 a_3 δu_B Δu_B : ℝ → ℝ³) (ξ : ℝ) : ℝ :=
  ⟪beamTangentVec δu_B ξ, beamC1Block11 T r_B a_2 a_3 ξ (beamTangentVec Δu_B ξ)⟫ +
    ⟪deriv (beamTangentVec δu_B) ξ,
      beamC1Block21 (T ξ) (beamUnitTangent r_B ξ) (beamMetricScalar r_B ξ)
        (beamTangentVec Δu_B ξ)⟫ +
    ⟪beamTangentVec δu_B ξ,
      beamC1Block12 (T ξ) (beamUnitTangent r_B ξ) (beamMetricScalar r_B ξ)
        (deriv (beamTangentVec Δu_B) ξ)⟫

theorem deltaBeamTorsion_def (T r_B a_2 a_3 δu_B Δu_B : ℝ → ℝ³) (ξ : ℝ) :
    deltaBeamTorsion T r_B a_2 a_3 δu_B Δu_B ξ =
      ⟪beamTangentVec δu_B ξ, beamC1Block11 T r_B a_2 a_3 ξ (beamTangentVec Δu_B ξ)⟫ +
        ⟪deriv (beamTangentVec δu_B) ξ,
          beamC1Block21 (T ξ) (beamUnitTangent r_B ξ) (beamMetricScalar r_B ξ)
            (beamTangentVec Δu_B ξ)⟫ +
        ⟪beamTangentVec δu_B ξ,
          beamC1Block12 (T ξ) (beamUnitTangent r_B ξ) (beamMetricScalar r_B ξ)
            (deriv (beamTangentVec Δu_B) ξ)⟫ := by rfl

@[simp, grind =]
theorem deltaBeamTorsion_apply (T r_B a_2 a_3 δu_B Δu_B : ℝ → ℝ³) (ξ : ℝ) :
    deltaBeamTorsion T r_B a_2 a_3 δu_B Δu_B ξ =
      ⟪beamTangentVec δu_B ξ, beamC1Block11 T r_B a_2 a_3 ξ (beamTangentVec Δu_B ξ)⟫ +
        ⟪deriv (beamTangentVec δu_B) ξ,
          beamC1Block21 (T ξ) (beamUnitTangent r_B ξ) (beamMetricScalar r_B ξ)
            (beamTangentVec Δu_B ξ)⟫ +
        ⟪beamTangentVec δu_B ξ,
          beamC1Block12 (T ξ) (beamUnitTangent r_B ξ) (beamMetricScalar r_B ξ)
            (deriv (beamTangentVec Δu_B) ξ)⟫ := by rfl

/-- Diagonal `(1, 1)` block `c^2_{11}` of `C^2` (Eq. B3, lines `4303-4305`, corrected from
reference curvatures `K_2, K_3` to current curvatures `k_2, k_3`). -/
def beamC2Block11 (T₀ a₂ a₃ t : ℝ³) (sqa Γ k₂ k₃ : ℝ) : ℝ³ →L[ℝ] ℝ³ :=
  let t_T := srDenom T₀ t
  let Tct := T₀ ×₃ t
  (Γ / sqa) • ((1 / t_T) • ((a₂ ⊗₃ Tct) + (Tct ⊗₃ a₂)) - (a₃ ⊗₃ t) - (t ⊗₃ a₃)) -
    k₂ • ((a₃ ⊗₃ a₃) + (1 / t_T ^ 2) • (Tct ⊗₃ Tct)) +
    k₃ • ((a₃ ⊗₃ a₂) + (1 / t_T) • (2 • (Tct ⊗₃ t) - beamSkewOp T₀ +
      (1 / t_T) • (Tct ⊗₃ beamNormalProj t T₀)))

theorem beamC2Block11_def (T₀ a₂ a₃ t : ℝ³) (sqa Γ k₂ k₃ : ℝ) :
    beamC2Block11 T₀ a₂ a₃ t sqa Γ k₂ k₃ =
      let t_T := srDenom T₀ t
      let Tct := T₀ ×₃ t
      (Γ / sqa) • ((1 / t_T) • ((a₂ ⊗₃ Tct) + (Tct ⊗₃ a₂)) - (a₃ ⊗₃ t) - (t ⊗₃ a₃)) -
        k₂ • ((a₃ ⊗₃ a₃) + (1 / t_T ^ 2) • (Tct ⊗₃ Tct)) +
        k₃ • ((a₃ ⊗₃ a₂) + (1 / t_T) • (2 • (Tct ⊗₃ t) - beamSkewOp T₀ +
          (1 / t_T) • (Tct ⊗₃ beamNormalProj t T₀))) := by rfl

@[simp, grind =]
theorem beamC2Block11_apply (T₀ a₂ a₃ t : ℝ³) (sqa Γ k₂ k₃ : ℝ) (v : ℝ³) :
    beamC2Block11 T₀ a₂ a₃ t sqa Γ k₂ k₃ v =
      (let t_T := srDenom T₀ t
      let Tct := T₀ ×₃ t
      (Γ / sqa) • ((1 / t_T) • ((a₂ ⊗₃ Tct) + (Tct ⊗₃ a₂)) - (a₃ ⊗₃ t) - (t ⊗₃ a₃)) -
        k₂ • ((a₃ ⊗₃ a₃) + (1 / t_T ^ 2) • (Tct ⊗₃ Tct)) +
        k₃ • ((a₃ ⊗₃ a₂) + (1 / t_T) • (2 • (Tct ⊗₃ t) - beamSkewOp T₀ +
          (1 / t_T) • (Tct ⊗₃ beamNormalProj t T₀)))) v := by rfl

/-- Off-diagonal `(1, 2)` block `c^2_{12}` of `C^2` (Eq. B3, line `4306`). -/
def beamC2Block12 (T₀ a₂ a₃ t : ℝ³) (sqa : ℝ) : ℝ³ →L[ℝ] ℝ³ :=
  (1 / sqa) • ((a₃ ⊗₃ t) - (1 / srDenom T₀ t) • ((T₀ ×₃ t) ⊗₃ a₂))

theorem beamC2Block12_def (T₀ a₂ a₃ t : ℝ³) (sqa : ℝ) :
    beamC2Block12 T₀ a₂ a₃ t sqa =
      (1 / sqa) • ((a₃ ⊗₃ t) - (1 / srDenom T₀ t) • ((T₀ ×₃ t) ⊗₃ a₂)) := by rfl

@[simp, grind =]
theorem beamC2Block12_apply (T₀ a₂ a₃ t : ℝ³) (sqa : ℝ) (v : ℝ³) :
    beamC2Block12 T₀ a₂ a₃ t sqa v =
      (1 / sqa) • (⟪t, v⟫ • a₃ - (⟪a₂, v⟫ / srDenom T₀ t) • (T₀ ×₃ t)) := by
  rw [beamC2Block12_def]
  simp only [sub_apply, smul_apply, beamOuterProd_apply]
  ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Off-diagonal `(2, 1)` block `c^2_{21}` of `C^2` (Eq. B3, line `4307`). -/
def beamC2Block21 (T₀ a₂ a₃ t : ℝ³) (sqa : ℝ) : ℝ³ →L[ℝ] ℝ³ :=
  (1 / sqa) • ((t ⊗₃ a₃) - (1 / srDenom T₀ t) • (a₂ ⊗₃ (T₀ ×₃ t)))

theorem beamC2Block21_def (T₀ a₂ a₃ t : ℝ³) (sqa : ℝ) :
    beamC2Block21 T₀ a₂ a₃ t sqa =
      (1 / sqa) • ((t ⊗₃ a₃) - (1 / srDenom T₀ t) • (a₂ ⊗₃ (T₀ ×₃ t))) := by rfl

@[simp, grind =]
theorem beamC2Block21_apply (T₀ a₂ a₃ t : ℝ³) (sqa : ℝ) (v : ℝ³) :
    beamC2Block21 T₀ a₂ a₃ t sqa v =
      (1 / sqa) • (⟪a₃, v⟫ • t - (⟪T₀ ×₃ t, v⟫ / srDenom T₀ t) • a₂) := by
  rw [beamC2Block21_def]
  simp only [sub_apply, smul_apply, beamOuterProd_apply]
  ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Vector block `c^2_{13} = c^2_{31} = -Γ a_2 + (√a k_2 / t_T) (T × t)` (Eq. B3, line `4308`,
corrected from `c^3_{31}`, `K_2`, and `1 / √a`). -/
def beamC2Vec13 (T₀ a₂ t : ℝ³) (sqa Γ k₂ : ℝ) : ℝ³ :=
  -(Γ • a₂) + ((sqa * k₂) / srDenom T₀ t) • (T₀ ×₃ t)

theorem beamC2Vec13_def (T₀ a₂ t : ℝ³) (sqa Γ k₂ : ℝ) :
    beamC2Vec13 T₀ a₂ t sqa Γ k₂ =
      -(Γ • a₂) + ((sqa * k₂) / srDenom T₀ t) • (T₀ ×₃ t) := by rfl

@[simp, grind =]
theorem beamC2Vec13_apply (T₀ a₂ t : ℝ³) (sqa Γ k₂ : ℝ) :
    beamC2Vec13 T₀ a₂ t sqa Γ k₂ =
      -(Γ • a₂) + ((sqa * k₂) / srDenom T₀ t) • (T₀ ×₃ t) := by rfl

/-- Vector block `c^2_{23} = c^2_{32} = a_2` (Eq. B3, line `4309`). -/
def beamC2Vec23 (a₂ : ℝ³) : ℝ³ := a₂

theorem beamC2Vec23_def (a₂ : ℝ³) : beamC2Vec23 a₂ = a₂ := by rfl

@[simp, grind =]
theorem beamC2Vec23_apply (a₂ : ℝ³) : beamC2Vec23 a₂ = a₂ := by rfl

/-- Scalar block `c^2_{33} = -a k_2` (Eq. B3, line `4310`, corrected from `-K_2`). -/
def beamC2Scalar33 (a k₂ : ℝ) : ℝ := -(a * k₂)

theorem beamC2Scalar33_def (a k₂ : ℝ) : beamC2Scalar33 a k₂ = -(a * k₂) := by rfl

@[simp, grind =]
theorem beamC2Scalar33_apply (a k₂ : ℝ) : beamC2Scalar33 a k₂ = -(a * k₂) := by rfl

/-- Consistent second variation of the second bending reference strain `Δδκ_2`. -/
def deltaBeamBendingStrain2 (T₀ : ℝ³) (r_B a_2 a_3 δu_B Δu_B : ℝ → ℝ³)
    (δφ₀ Δφ₀ ξ : ℝ) : ℝ :=
  let t := beamUnitTangent r_B ξ
  let a := beamMetricScalar r_B ξ
  let sqa := √a
  let Γ := beamChristoffel r_B ξ
  let k₂ := beamCurvature2 r_B a_3 ξ
  let k₃ := beamCurvature3 r_B a_2 ξ
  let c₁₁ := beamC2Block11 T₀ (a_2 ξ) (a_3 ξ) t sqa Γ k₂ k₃
  let c₁₂ := beamC2Block12 T₀ (a_2 ξ) (a_3 ξ) t sqa
  let c₂₁ := beamC2Block21 T₀ (a_2 ξ) (a_3 ξ) t sqa
  let c₁₃ := beamC2Vec13 T₀ (a_2 ξ) t sqa Γ k₂
  let c₂₃ := beamC2Vec23 (a_2 ξ)
  let c₃₃ := beamC2Scalar33 a k₂
  ⟪beamTangentVec δu_B ξ, c₁₁ (beamTangentVec Δu_B ξ)⟫ +
    ⟪beamTangentVec δu_B ξ, c₁₂ (deriv (beamTangentVec Δu_B) ξ)⟫ +
    ⟪deriv (beamTangentVec δu_B) ξ, c₂₁ (beamTangentVec Δu_B ξ)⟫ +
    ⟪beamTangentVec δu_B ξ, c₁₃⟫ * Δφ₀ + δφ₀ * ⟪c₁₃, beamTangentVec Δu_B ξ⟫ +
    ⟪deriv (beamTangentVec δu_B) ξ, c₂₃⟫ * Δφ₀ + δφ₀ * ⟪c₂₃, deriv (beamTangentVec Δu_B) ξ⟫ +
    δφ₀ * c₃₃ * Δφ₀

theorem deltaBeamBendingStrain2_def (T₀ : ℝ³) (r_B a_2 a_3 δu_B Δu_B : ℝ → ℝ³)
    (δφ₀ Δφ₀ ξ : ℝ) :
    deltaBeamBendingStrain2 T₀ r_B a_2 a_3 δu_B Δu_B δφ₀ Δφ₀ ξ =
      let t := beamUnitTangent r_B ξ
      let a := beamMetricScalar r_B ξ
      let sqa := √a
      let Γ := beamChristoffel r_B ξ
      let k₂ := beamCurvature2 r_B a_3 ξ
      let k₃ := beamCurvature3 r_B a_2 ξ
      let c₁₁ := beamC2Block11 T₀ (a_2 ξ) (a_3 ξ) t sqa Γ k₂ k₃
      let c₁₂ := beamC2Block12 T₀ (a_2 ξ) (a_3 ξ) t sqa
      let c₂₁ := beamC2Block21 T₀ (a_2 ξ) (a_3 ξ) t sqa
      let c₁₃ := beamC2Vec13 T₀ (a_2 ξ) t sqa Γ k₂
      let c₂₃ := beamC2Vec23 (a_2 ξ)
      let c₃₃ := beamC2Scalar33 a k₂
      ⟪beamTangentVec δu_B ξ, c₁₁ (beamTangentVec Δu_B ξ)⟫ +
        ⟪beamTangentVec δu_B ξ, c₁₂ (deriv (beamTangentVec Δu_B) ξ)⟫ +
        ⟪deriv (beamTangentVec δu_B) ξ, c₂₁ (beamTangentVec Δu_B ξ)⟫ +
        ⟪beamTangentVec δu_B ξ, c₁₃⟫ * Δφ₀ + δφ₀ * ⟪c₁₃, beamTangentVec Δu_B ξ⟫ +
        ⟪deriv (beamTangentVec δu_B) ξ, c₂₃⟫ * Δφ₀ + δφ₀ * ⟪c₂₃, deriv (beamTangentVec Δu_B) ξ⟫ +
        δφ₀ * c₃₃ * Δφ₀ := by rfl

@[simp, grind =]
theorem deltaBeamBendingStrain2_apply (T₀ : ℝ³) (r_B a_2 a_3 δu_B Δu_B : ℝ → ℝ³)
    (δφ₀ Δφ₀ ξ : ℝ) :
    deltaBeamBendingStrain2 T₀ r_B a_2 a_3 δu_B Δu_B δφ₀ Δφ₀ ξ =
      ⟪beamTangentVec δu_B ξ,
          beamC2Block11 T₀ (a_2 ξ) (a_3 ξ) (beamUnitTangent r_B ξ) (√(beamMetricScalar r_B ξ))
            (beamChristoffel r_B ξ) (beamCurvature2 r_B a_3 ξ) (beamCurvature3 r_B a_2 ξ)
            (beamTangentVec Δu_B ξ)⟫ +
        ⟪beamTangentVec δu_B ξ,
          beamC2Block12 T₀ (a_2 ξ) (a_3 ξ) (beamUnitTangent r_B ξ) (√(beamMetricScalar r_B ξ))
            (deriv (beamTangentVec Δu_B) ξ)⟫ +
        ⟪deriv (beamTangentVec δu_B) ξ,
          beamC2Block21 T₀ (a_2 ξ) (a_3 ξ) (beamUnitTangent r_B ξ) (√(beamMetricScalar r_B ξ))
            (beamTangentVec Δu_B ξ)⟫ +
        ⟪beamTangentVec δu_B ξ,
          beamC2Vec13 T₀ (a_2 ξ) (beamUnitTangent r_B ξ) (√(beamMetricScalar r_B ξ))
            (beamChristoffel r_B ξ) (beamCurvature2 r_B a_3 ξ)⟫ * Δφ₀ +
        δφ₀ * ⟪beamC2Vec13 T₀ (a_2 ξ) (beamUnitTangent r_B ξ) (√(beamMetricScalar r_B ξ))
            (beamChristoffel r_B ξ) (beamCurvature2 r_B a_3 ξ), beamTangentVec Δu_B ξ⟫ +
        ⟪deriv (beamTangentVec δu_B) ξ, beamC2Vec23 (a_2 ξ)⟫ * Δφ₀ +
        δφ₀ * ⟪beamC2Vec23 (a_2 ξ), deriv (beamTangentVec Δu_B) ξ⟫ +
        δφ₀ * beamC2Scalar33 (beamMetricScalar r_B ξ) (beamCurvature2 r_B a_3 ξ) * Δφ₀ := by rfl

/-- Diagonal `(1, 1)` block `c^3_{11}` of `C^3` (Eq. B4, lines `4317-4319`, corrected from
`K_2, K_3` to `k_2, k_3`). -/
def beamC3Block11 (T₀ a₂ a₃ t : ℝ³) (sqa Γ k₂ k₃ : ℝ) : ℝ³ →L[ℝ] ℝ³ :=
  let t_T := srDenom T₀ t
  let Tct := T₀ ×₃ t
  (Γ / sqa) • ((a₂ ⊗₃ t) + (t ⊗₃ a₂) + (1 / t_T) • ((a₃ ⊗₃ Tct) + (Tct ⊗₃ a₃))) +
    k₂ • tildeC3_11 T₀ a₂ a₃ t -
    k₃ • ((a₂ ⊗₃ a₂) + (1 / t_T ^ 2) • (Tct ⊗₃ Tct))

theorem beamC3Block11_def (T₀ a₂ a₃ t : ℝ³) (sqa Γ k₂ k₃ : ℝ) :
    beamC3Block11 T₀ a₂ a₃ t sqa Γ k₂ k₃ =
      let t_T := srDenom T₀ t
      let Tct := T₀ ×₃ t
      (Γ / sqa) • ((a₂ ⊗₃ t) + (t ⊗₃ a₂) + (1 / t_T) • ((a₃ ⊗₃ Tct) + (Tct ⊗₃ a₃))) +
        k₂ • tildeC3_11 T₀ a₂ a₃ t -
        k₃ • ((a₂ ⊗₃ a₂) + (1 / t_T ^ 2) • (Tct ⊗₃ Tct)) := by rfl

@[simp, grind =]
theorem beamC3Block11_apply (T₀ a₂ a₃ t : ℝ³) (sqa Γ k₂ k₃ : ℝ) (v : ℝ³) :
    beamC3Block11 T₀ a₂ a₃ t sqa Γ k₂ k₃ v =
      (let t_T := srDenom T₀ t
      let Tct := T₀ ×₃ t
      (Γ / sqa) • ((a₂ ⊗₃ t) + (t ⊗₃ a₂) + (1 / t_T) • ((a₃ ⊗₃ Tct) + (Tct ⊗₃ a₃))) +
        k₂ • tildeC3_11 T₀ a₂ a₃ t -
        k₃ • ((a₂ ⊗₃ a₂) + (1 / t_T ^ 2) • (Tct ⊗₃ Tct))) v := by rfl

/-- Off-diagonal `(1, 2)` block `c^3_{12}` of `C^3` (Eq. B4, line `4320`). -/
def beamC3Block12 (T₀ a₂ a₃ t : ℝ³) (sqa : ℝ) : ℝ³ →L[ℝ] ℝ³ :=
  -(1 / sqa) • ((a₂ ⊗₃ t) + (1 / srDenom T₀ t) • ((T₀ ×₃ t) ⊗₃ a₃))

theorem beamC3Block12_def (T₀ a₂ a₃ t : ℝ³) (sqa : ℝ) :
    beamC3Block12 T₀ a₂ a₃ t sqa =
      -(1 / sqa) • ((a₂ ⊗₃ t) + (1 / srDenom T₀ t) • ((T₀ ×₃ t) ⊗₃ a₃)) := by rfl

@[simp, grind =]
theorem beamC3Block12_apply (T₀ a₂ a₃ t : ℝ³) (sqa : ℝ) (v : ℝ³) :
    beamC3Block12 T₀ a₂ a₃ t sqa v =
      -(1 / sqa) • (⟪t, v⟫ • a₂ + (⟪a₃, v⟫ / srDenom T₀ t) • (T₀ ×₃ t)) := by
  rw [beamC3Block12_def]
  simp only [add_apply, smul_apply, beamOuterProd_apply]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Off-diagonal `(2, 1)` block `c^3_{21}` of `C^3` (Eq. B4, line `4321`). -/
def beamC3Block21 (T₀ a₂ a₃ t : ℝ³) (sqa : ℝ) : ℝ³ →L[ℝ] ℝ³ :=
  -(1 / sqa) • ((t ⊗₃ a₂) + (1 / srDenom T₀ t) • (a₃ ⊗₃ (T₀ ×₃ t)))

theorem beamC3Block21_def (T₀ a₂ a₃ t : ℝ³) (sqa : ℝ) :
    beamC3Block21 T₀ a₂ a₃ t sqa =
      -(1 / sqa) • ((t ⊗₃ a₂) + (1 / srDenom T₀ t) • (a₃ ⊗₃ (T₀ ×₃ t))) := by rfl

@[simp, grind =]
theorem beamC3Block21_apply (T₀ a₂ a₃ t : ℝ³) (sqa : ℝ) (v : ℝ³) :
    beamC3Block21 T₀ a₂ a₃ t sqa v =
      -(1 / sqa) • (⟪a₂, v⟫ • t + (⟪T₀ ×₃ t, v⟫ / srDenom T₀ t) • a₃) := by
  rw [beamC3Block21_def]
  simp only [add_apply, smul_apply, beamOuterProd_apply]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Vector block `c^3_{13} = c^3_{31} = -Γ a_3 + (√a k_3 / t_T) (T × t)` (Eq. B4, line `4322`,
corrected from `K_3` and `1 / √a`). -/
def beamC3Vec13 (T₀ a₃ t : ℝ³) (sqa Γ k₃ : ℝ) : ℝ³ :=
  -(Γ • a₃) + ((sqa * k₃) / srDenom T₀ t) • (T₀ ×₃ t)

theorem beamC3Vec13_def (T₀ a₃ t : ℝ³) (sqa Γ k₃ : ℝ) :
    beamC3Vec13 T₀ a₃ t sqa Γ k₃ =
      -(Γ • a₃) + ((sqa * k₃) / srDenom T₀ t) • (T₀ ×₃ t) := by rfl

@[simp, grind =]
theorem beamC3Vec13_apply (T₀ a₃ t : ℝ³) (sqa Γ k₃ : ℝ) :
    beamC3Vec13 T₀ a₃ t sqa Γ k₃ =
      -(Γ • a₃) + ((sqa * k₃) / srDenom T₀ t) • (T₀ ×₃ t) := by rfl

/-- Vector block `c^3_{23} = c^3_{32} = a_3` (Eq. B4, line `4323`). -/
def beamC3Vec23 (a₃ : ℝ³) : ℝ³ := a₃

theorem beamC3Vec23_def (a₃ : ℝ³) : beamC3Vec23 a₃ = a₃ := by rfl

@[simp, grind =]
theorem beamC3Vec23_apply (a₃ : ℝ³) : beamC3Vec23 a₃ = a₃ := by rfl

/-- Scalar block `c^3_{33} = -a k_3` (Eq. B4, line `4324`, corrected from `-K_3`). -/
def beamC3Scalar33 (a k₃ : ℝ) : ℝ := -(a * k₃)

theorem beamC3Scalar33_def (a k₃ : ℝ) : beamC3Scalar33 a k₃ = -(a * k₃) := by rfl

@[simp, grind =]
theorem beamC3Scalar33_apply (a k₃ : ℝ) : beamC3Scalar33 a k₃ = -(a * k₃) := by rfl

/-- Consistent second variation of the third bending reference strain `Δδκ_3`. -/
def deltaBeamBendingStrain3 (T₀ : ℝ³) (r_B a_2 a_3 δu_B Δu_B : ℝ → ℝ³)
    (δφ₀ Δφ₀ ξ : ℝ) : ℝ :=
  let t := beamUnitTangent r_B ξ
  let a := beamMetricScalar r_B ξ
  let sqa := √a
  let Γ := beamChristoffel r_B ξ
  let k₂ := beamCurvature2 r_B a_3 ξ
  let k₃ := beamCurvature3 r_B a_2 ξ
  let c₁₁ := beamC3Block11 T₀ (a_2 ξ) (a_3 ξ) t sqa Γ k₂ k₃
  let c₁₂ := beamC3Block12 T₀ (a_2 ξ) (a_3 ξ) t sqa
  let c₂₁ := beamC3Block21 T₀ (a_2 ξ) (a_3 ξ) t sqa
  let c₁₃ := beamC3Vec13 T₀ (a_3 ξ) t sqa Γ k₃
  let c₂₃ := beamC3Vec23 (a_3 ξ)
  let c₃₃ := beamC3Scalar33 a k₃
  ⟪beamTangentVec δu_B ξ, c₁₁ (beamTangentVec Δu_B ξ)⟫ +
    ⟪beamTangentVec δu_B ξ, c₁₂ (deriv (beamTangentVec Δu_B) ξ)⟫ +
    ⟪deriv (beamTangentVec δu_B) ξ, c₂₁ (beamTangentVec Δu_B ξ)⟫ +
    ⟪beamTangentVec δu_B ξ, c₁₃⟫ * Δφ₀ + δφ₀ * ⟪c₁₃, beamTangentVec Δu_B ξ⟫ +
    ⟪deriv (beamTangentVec δu_B) ξ, c₂₃⟫ * Δφ₀ + δφ₀ * ⟪c₂₃, deriv (beamTangentVec Δu_B) ξ⟫ +
    δφ₀ * c₃₃ * Δφ₀

theorem deltaBeamBendingStrain3_def (T₀ : ℝ³) (r_B a_2 a_3 δu_B Δu_B : ℝ → ℝ³)
    (δφ₀ Δφ₀ ξ : ℝ) :
    deltaBeamBendingStrain3 T₀ r_B a_2 a_3 δu_B Δu_B δφ₀ Δφ₀ ξ =
      let t := beamUnitTangent r_B ξ
      let a := beamMetricScalar r_B ξ
      let sqa := √a
      let Γ := beamChristoffel r_B ξ
      let k₂ := beamCurvature2 r_B a_3 ξ
      let k₃ := beamCurvature3 r_B a_2 ξ
      let c₁₁ := beamC3Block11 T₀ (a_2 ξ) (a_3 ξ) t sqa Γ k₂ k₃
      let c₁₂ := beamC3Block12 T₀ (a_2 ξ) (a_3 ξ) t sqa
      let c₂₁ := beamC3Block21 T₀ (a_2 ξ) (a_3 ξ) t sqa
      let c₁₃ := beamC3Vec13 T₀ (a_3 ξ) t sqa Γ k₃
      let c₂₃ := beamC3Vec23 (a_3 ξ)
      let c₃₃ := beamC3Scalar33 a k₃
      ⟪beamTangentVec δu_B ξ, c₁₁ (beamTangentVec Δu_B ξ)⟫ +
        ⟪beamTangentVec δu_B ξ, c₁₂ (deriv (beamTangentVec Δu_B) ξ)⟫ +
        ⟪deriv (beamTangentVec δu_B) ξ, c₂₁ (beamTangentVec Δu_B ξ)⟫ +
        ⟪beamTangentVec δu_B ξ, c₁₃⟫ * Δφ₀ + δφ₀ * ⟪c₁₃, beamTangentVec Δu_B ξ⟫ +
        ⟪deriv (beamTangentVec δu_B) ξ, c₂₃⟫ * Δφ₀ + δφ₀ * ⟪c₂₃, deriv (beamTangentVec Δu_B) ξ⟫ +
        δφ₀ * c₃₃ * Δφ₀ := by rfl

@[simp, grind =]
theorem deltaBeamBendingStrain3_apply (T₀ : ℝ³) (r_B a_2 a_3 δu_B Δu_B : ℝ → ℝ³)
    (δφ₀ Δφ₀ ξ : ℝ) :
    deltaBeamBendingStrain3 T₀ r_B a_2 a_3 δu_B Δu_B δφ₀ Δφ₀ ξ =
      ⟪beamTangentVec δu_B ξ,
          beamC3Block11 T₀ (a_2 ξ) (a_3 ξ) (beamUnitTangent r_B ξ) (√(beamMetricScalar r_B ξ))
            (beamChristoffel r_B ξ) (beamCurvature2 r_B a_3 ξ) (beamCurvature3 r_B a_2 ξ)
            (beamTangentVec Δu_B ξ)⟫ +
        ⟪beamTangentVec δu_B ξ,
          beamC3Block12 T₀ (a_2 ξ) (a_3 ξ) (beamUnitTangent r_B ξ) (√(beamMetricScalar r_B ξ))
            (deriv (beamTangentVec Δu_B) ξ)⟫ +
        ⟪deriv (beamTangentVec δu_B) ξ,
          beamC3Block21 T₀ (a_2 ξ) (a_3 ξ) (beamUnitTangent r_B ξ) (√(beamMetricScalar r_B ξ))
            (beamTangentVec Δu_B ξ)⟫ +
        ⟪beamTangentVec δu_B ξ,
          beamC3Vec13 T₀ (a_3 ξ) (beamUnitTangent r_B ξ) (√(beamMetricScalar r_B ξ))
            (beamChristoffel r_B ξ) (beamCurvature3 r_B a_2 ξ)⟫ * Δφ₀ +
        δφ₀ * ⟪beamC3Vec13 T₀ (a_3 ξ) (beamUnitTangent r_B ξ) (√(beamMetricScalar r_B ξ))
            (beamChristoffel r_B ξ) (beamCurvature3 r_B a_2 ξ), beamTangentVec Δu_B ξ⟫ +
        ⟪deriv (beamTangentVec δu_B) ξ, beamC3Vec23 (a_3 ξ)⟫ * Δφ₀ +
        δφ₀ * ⟪beamC3Vec23 (a_3 ξ), deriv (beamTangentVec Δu_B) ξ⟫ +
        δφ₀ * beamC3Scalar33 (beamMetricScalar r_B ξ) (beamCurvature3 r_B a_2 ξ) * Δφ₀ := by rfl

/-! ### Symmetry of `C¹, C², C³` and second variations `Δδκ_i` -/

private theorem beamC2Block11_symm {T₀ a₂ a₃ t : ℝ³} (hT : ‖T₀‖ = 1)
    (htriad : IsPositivelyOrientedTriad t a₂ a₃) (hd : srDenom T₀ t ≠ 0)
    (sqa Γ k₂ k₃ : ℝ) (p m : ℝ³) :
    ⟪p, beamC2Block11 T₀ a₂ a₃ t sqa Γ k₂ k₃ m⟫ =
      ⟪m, beamC2Block11 T₀ a₂ a₃ t sqa Γ k₂ k₃ p⟫ := by
  have hsym3 := tildeC3_11_symm hT htriad hd p m
  have hc2 : ∀ u v : ℝ³, ⟪u, beamC2Block11 T₀ a₂ a₃ t sqa Γ k₂ k₃ v⟫ =
      (Γ / sqa) * ((1 / srDenom T₀ t) * (⟪u, a₂⟫ * ⟪T₀ ×₃ t, v⟫ + ⟪u, T₀ ×₃ t⟫ * ⟪a₂, v⟫) -
        ⟪u, a₃⟫ * ⟪t, v⟫ - ⟪u, t⟫ * ⟪a₃, v⟫) -
      k₂ * (⟪u, a₃⟫ * ⟪a₃, v⟫ + (1 / srDenom T₀ t ^ 2) * ⟪u, T₀ ×₃ t⟫ * ⟪T₀ ×₃ t, v⟫) +
      k₃ * (⟪u, a₃⟫ * ⟪a₂, v⟫ + ⟪u, a₂⟫ * ⟪a₃, v⟫ - ⟪u, tildeC3_11 T₀ a₂ a₃ t v⟫) := fun u v ↦ by
    simp only [beamC2Block11_def, tildeC3_11_def, add_apply, sub_apply, smul_apply,
      beamOuterProd_apply, beamSkewOp_apply, inner_add_right, inner_sub_right,
      real_inner_smul_right]
    ring
  rw [hc2 p m, hc2 m p, hsym3]
  simp only [real_inner_comm p, real_inner_comm m]
  ring

private theorem beamC2Block12_adj {T₀ a₂ a₃ t : ℝ³} (sqa : ℝ) (p m : ℝ³) :
    ⟪p, beamC2Block12 T₀ a₂ a₃ t sqa m⟫ = ⟪m, beamC2Block21 T₀ a₂ a₃ t sqa p⟫ := by
  simp only [beamC2Block12_apply, beamC2Block21_apply, real_inner_smul_right, inner_sub_right,
    real_inner_comm p, real_inner_comm m]
  ring

private theorem beamC3Block11_symm {T₀ a₂ a₃ t : ℝ³} (hT : ‖T₀‖ = 1)
    (htriad : IsPositivelyOrientedTriad t a₂ a₃) (hd : srDenom T₀ t ≠ 0)
    (sqa Γ k₂ k₃ : ℝ) (p m : ℝ³) :
    ⟪p, beamC3Block11 T₀ a₂ a₃ t sqa Γ k₂ k₃ m⟫ =
      ⟪m, beamC3Block11 T₀ a₂ a₃ t sqa Γ k₂ k₃ p⟫ := by
  have hsym3 := tildeC3_11_symm hT htriad hd p m
  have hc3 : ∀ u v : ℝ³, ⟪u, beamC3Block11 T₀ a₂ a₃ t sqa Γ k₂ k₃ v⟫ =
      (Γ / sqa) * (⟪u, a₂⟫ * ⟪t, v⟫ + ⟪u, t⟫ * ⟪a₂, v⟫ +
        (1 / srDenom T₀ t) * (⟪u, a₃⟫ * ⟪T₀ ×₃ t, v⟫ + ⟪u, T₀ ×₃ t⟫ * ⟪a₃, v⟫)) +
      k₂ * ⟪u, tildeC3_11 T₀ a₂ a₃ t v⟫ -
      k₃ * (⟪u, a₂⟫ * ⟪a₂, v⟫ +
        (1 / srDenom T₀ t ^ 2) * ⟪u, T₀ ×₃ t⟫ * ⟪T₀ ×₃ t, v⟫) := fun u v ↦ by
    simp only [beamC3Block11_def, tildeC3_11_def, add_apply, sub_apply, smul_apply,
      beamOuterProd_apply, inner_add_right, inner_sub_right, real_inner_smul_right]
    ring
  rw [hc3 p m, hc3 m p, hsym3]
  simp only [real_inner_comm p, real_inner_comm m]
  ring

private theorem beamC3Block12_adj {T₀ a₂ a₃ t : ℝ³} (sqa : ℝ) (p m : ℝ³) :
    ⟪p, beamC3Block12 T₀ a₂ a₃ t sqa m⟫ = ⟪m, beamC3Block21 T₀ a₂ a₃ t sqa p⟫ := by
  simp only [beamC3Block12_apply, beamC3Block21_apply, real_inner_smul_right, inner_add_right,
    real_inner_comm p, real_inner_comm m]
  ring

private theorem beamC1Block12_adj {T₀ a₂ a₃ t : ℝ³} (hT : ‖T₀‖ = 1)
    (htriad : IsPositivelyOrientedTriad t a₂ a₃) (hd : srDenom T₀ t ≠ 0) (a : ℝ) (p m : ℝ³) :
    ⟪p, beamC1Block12 T₀ t a m⟫ = ⟪m, beamC1Block21 T₀ t a p⟫ := by
  have hsym3 := tildeC3_11_symm hT htriad hd p m
  have h_id : ∀ v : ℝ³, beamC1Block21 T₀ t a v =
      (1 / a) • (⟪a₃, v⟫ • a₂ - tildeC3_11 T₀ a₂ a₃ t v) := fun v ↦ by
    rw [beamC1Block21_apply, tildeC3_11_apply]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h_t : ⟪p, t ×₃ m⟫ = ⟪a₃, p⟫ * ⟪m, a₂⟫ - ⟪a₃, m⟫ * ⟪p, a₂⟫ := by
    calc ⟪p, t ×₃ m⟫ = ⟪t ×₃ m, p⟫ := real_inner_comm _ _
      _ = ⟪t, m ×₃ p⟫ := inner_beamCross_left _ _ _
      _ = -⟪t, p ×₃ m⟫ := by rw [beamCross_anticomm m p, inner_neg_right]
      _ = -⟪a₂ ×₃ a₃, p ×₃ m⟫ := by rw [htriad.cross_two_three]
      _ = -(⟪a₂, p⟫ * ⟪a₃, m⟫ - ⟪a₂, m⟫ * ⟪a₃, p⟫) := by rw [inner_beamCross_beamCross]
      _ = ⟪a₃, p⟫ * ⟪m, a₂⟫ - ⟪a₃, m⟫ * ⟪p, a₂⟫ := by
        rw [real_inner_comm p a₂, real_inner_comm m a₂]; ring
  rw [beamC1Block12_apply, h_id m, h_id p, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, hsym3, h_t]
  ring

private theorem beamC1Block11_symm {T r_B a_2 a_3 : ℝ → ℝ³} {ξ : ℝ}
    (hT : ∀ᶠ s in 𝓝 ξ, ‖T s‖ = 1) (hT_d : DifferentiableAt ℝ T ξ)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) (hd : srDenom (T ξ) (beamUnitTangent r_B ξ) ≠ 0)
    (htriad : IsPositivelyOrientedTriad (beamUnitTangent r_B ξ) (a_2 ξ) (a_3 ξ)) (p m : ℝ³) :
    ⟪p, beamC1Block11 T r_B a_2 a_3 ξ m⟫ = ⟪m, beamC1Block11 T r_B a_2 a_3 ξ p⟫ := by
  let t := beamUnitTangent r_B ξ
  let t' := deriv (beamUnitTangent r_B) ξ
  let T₀ := T ξ
  let T' := deriv T ξ
  let a₁ := beamTangentVec r_B ξ
  let a := beamMetricScalar r_B ξ
  let sqa := √a
  let t_T := srDenom T₀ t
  let Γ := beamChristoffel r_B ξ
  let t_I := beamNormalProj t
  let Tct := T₀ ×₃ t
  let Tct' := deriv (fun s ↦ T s ×₃ beamUnitTangent r_B s) ξ
  let tdT' := deriv (fun s ↦ ⟪beamUnitTangent r_B s, T s⟫) ξ
  let k₂ := beamCurvature2 r_B a_3 ξ
  let k₃ := beamCurvature3 r_B a_2 ξ
  have ht_space := hasDerivAt_beamUnitTangent_space ha1 hreg
  have hT_sq : ⟪T₀, T₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hT.self_of_nhds, one_pow]
  have ht_sq : ⟪t, t⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_beamUnitTangent hreg, one_pow]
  have hTT' : ⟪T₀, T'⟫ = 0 := inner_deriv_self_zero hT_d hT
  have htt' : ⟪t, t'⟫ = 0 := by
    have ht'_eq := deriv_beamUnitTangent_eq ha1 hreg htriad
    dsimp only [t, t']
    rw [ht'_eq, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      htriad.2.2.2.1, htriad.2.2.2.2.1, mul_zero, mul_zero, sub_zero]
  have hTct' : Tct' = T' ×₃ t + T₀ ×₃ t' :=
    (hasDerivAt_beamCross hT_d.hasDerivAt ht_space.differentiableAt.hasDerivAt).deriv
  have htdT' : tdT' = ⟪t, T'⟫ + ⟪t', T₀⟫ :=
    (ht_space.differentiableAt.hasDerivAt.inner ℝ hT_d.hasDerivAt).deriv
  have hbac_t : Tct ×₃ t = ⟪T₀, t⟫ • t - T₀ := by
    rw [show Tct = T₀ ×₃ t from rfl, beamCross_beamCross_left, ht_sq, one_smul]
  have hbac_tIT : Tct ×₃ (t_I T₀) = (1 - ⟪T₀, t⟫ ^ 2) • t := by
    rw [show Tct = T₀ ×₃ t from rfl, show t_I T₀ = beamNormalProj t T₀ from rfl,
      beamNormalProj_apply, beamCross_sub_right, beamCross_smul_right, hbac_t,
      beamCross_beamCross_left, hT_sq, one_smul, real_inner_comm t T₀]
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hax_curv : k₂ • (a₁ ×₃ a_2 ξ + (2 : ℝ) • (a_2 ξ ×₃ a₁)) +
      k₃ • (a₁ ×₃ a_3 ξ + (2 : ℝ) • (a_3 ξ ×₃ a₁)) = t' := by
    have ha1_eq : a₁ = sqa • t := by
      dsimp only [a₁, sqa, a, t]
      rw [← beamJacobian_eq_sqrt, beamTangentVec_eq_smul_beamUnitTangent]
    have ht'_eq := deriv_beamUnitTangent_eq ha1 hreg htriad
    have h12 : a₁ ×₃ a_2 ξ = sqa • a_3 ξ := by
      rw [ha1_eq, beamCross_smul_left, htriad.2.2.2.2.2.2]
    have h21 : a_2 ξ ×₃ a₁ = -(sqa • a_3 ξ) := by rw [beamCross_anticomm, h12]
    have h13 : a₁ ×₃ a_3 ξ = -(sqa • a_2 ξ) := by
      rw [ha1_eq, beamCross_smul_left, htriad.cross_one_three, smul_neg]
    have h31 : a_3 ξ ×₃ a₁ = sqa • a_2 ξ := by rw [beamCross_anticomm, h13, neg_neg]
    rw [h12, h21, h13, h31]
    dsimp only [t', k₂, k₃, sqa, a]
    rw [ht'_eq, ← beamJacobian_eq_sqrt]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    ring
  have htd : t_T = 1 + ⟪T₀, t⟫ := srDenom_def T₀ t
  have hax_G : (2 : ℝ) • t + (1 / t_T) • ((-4 : ℝ) • T₀ - (4 : ℝ) • (Tct ×₃ t)) -
      (2 / t_T ^ 2) • (Tct ×₃ t_I T₀) = 0 := by
    rw [hbac_t, hbac_tIT]
    have hd' : t_T ≠ 0 := hd
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    rw [htd] at hd' ⊢; field_simp [hd']; ring
  have hv_tdT : (-2 : ℝ) • T₀ - (3 : ℝ) • (Tct ×₃ t) - (2 / t_T) • (Tct ×₃ t_I T₀) =
      T₀ - (2 + ⟪T₀, t⟫) • t := by
    rw [hbac_t, hbac_tIT]
    have hd' : t_T ≠ 0 := hd
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [htd] at hd' ⊢; field_simp [hd']; ring
  have hTT'_rev : ⟪T', T₀⟫ = 0 := by rw [real_inner_comm]; exact hTT'
  have htt'_rev : ⟪t', t⟫ = 0 := by rw [real_inner_comm]; exact htt'
  have hax_T' : (2 * t_T) • T' + Tct ×₃ T' + (T' ×₃ t) ×₃ ((2 + ⟪T₀, t⟫) • t + T₀) +
      ⟪t, T'⟫ • (T₀ - (2 + ⟪T₀, t⟫) • t) = 0 := by
    have hb1 : (T' ×₃ t) ×₃ t = ⟪T', t⟫ • t - T' := by
      rw [beamCross_beamCross_left, ht_sq, one_smul]
    have hb2 : (T' ×₃ t) ×₃ T₀ = ⟪T', T₀⟫ • t - ⟪t, T₀⟫ • T' := by
      rw [beamCross_beamCross_left]
    rw [show Tct = T₀ ×₃ t from rfl, beamCross_beamCross_left, beamCross_add_right,
      beamCross_smul_right, hb1, hb2, hTT', hTT'_rev, zero_smul, zero_sub,
      real_inner_comm T₀ t, real_inner_comm T' t, htd]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
      PiLp.zero_apply, smul_eq_mul]; ring
  have hax_t' : -(t_T ^ 2) • t' + (2 + ⟪T₀, t⟫) • (Tct ×₃ t') +
      (T₀ ×₃ t') ×₃ ((2 + ⟪T₀, t⟫) • t + T₀) + ⟪t', T₀⟫ • (T₀ - (2 + ⟪T₀, t⟫) • t) = 0 := by
    have hb1 : (T₀ ×₃ t') ×₃ t = ⟪T₀, t⟫ • t' - ⟪t', t⟫ • T₀ := by
      rw [beamCross_beamCross_left]
    have hb2 : (T₀ ×₃ t') ×₃ T₀ = ⟪T₀, T₀⟫ • t' - ⟪t', T₀⟫ • T₀ := by
      rw [beamCross_beamCross_left]
    rw [show Tct = T₀ ×₃ t from rfl, beamCross_beamCross_left, beamCross_add_right,
      beamCross_smul_right, hb1, hb2, hT_sq, one_smul, htt', htt'_rev, zero_smul,
      sub_zero, real_inner_comm T₀ t', htd]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.zero_apply, smul_eq_mul]; ring
  have ha_ne : a ≠ 0 := beamMetricScalar_ne_zero hreg
  have hd' : t_T ≠ 0 := hd
  have hC_A : Tct ×₃ (T' + (2 + ⟪T₀, t⟫) • t' - (3 * tdT') • t - (2 * Γ) • t_I T₀) =
      Tct ×₃ T' + (2 + ⟪T₀, t⟫) • (Tct ×₃ t') - (3 * tdT') • (Tct ×₃ t) -
        (2 * Γ) • (Tct ×₃ t_I T₀) := by
    simp only [beamCross_sub_right, beamCross_add_right, beamCross_smul_right]
  have hC_B : Tct' ×₃ ((2 + ⟪T₀, t⟫) • t + T₀) =
      (T' ×₃ t) ×₃ ((2 + ⟪T₀, t⟫) • t + T₀) + (T₀ ×₃ t') ×₃ ((2 + ⟪T₀, t⟫) • t + T₀) := by
    rw [hTct', beamCross_add_left]
  have hfull : (1 / a) • (Γ • ((2 : ℝ) • t) -
      (k₂ • (a₁ ×₃ a_2 ξ + (2 : ℝ) • (a_2 ξ ×₃ a₁)) +
        k₃ • (a₁ ×₃ a_3 ξ + (2 : ℝ) • (a_3 ξ ×₃ a₁)))) +
      (1 / (a * t_T)) • (2 • Γ • ((-2 : ℝ) • T₀) - ((-2 : ℝ) • T') -
        (4 * Γ) • (Tct ×₃ t)) +
      (1 / (a * t_T ^ 2)) • (tdT' • ((-2 : ℝ) • T₀) +
        Tct ×₃ (T' + (2 + ⟪T₀, t⟫) • t' - (3 * tdT') • t - (2 * Γ) • t_I T₀) +
        Tct' ×₃ ((2 + ⟪T₀, t⟫) • t + T₀)) -
      ((2 * tdT') / (a * t_T ^ 3)) • (Tct ×₃ t_I T₀) = 0 := by
    rw [hax_curv, hC_A, hC_B, htdT']
    refine ext_ofLp3 fun i ↦ ?_
    have hGi := congr_arg (fun v : ℝ³ ↦ v.ofLp i) hax_G
    have hvi := congr_arg (fun v : ℝ³ ↦ v.ofLp i) hv_tdT
    have hTpi := congr_arg (fun v : ℝ³ ↦ v.ofLp i) hax_T'
    have htpi := congr_arg (fun v : ℝ³ ↦ v.ofLp i) hax_t'
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at hGi hvi hTpi htpi ⊢
    field_simp [ha_ne, hd'] at hGi hvi hTpi htpi ⊢
    linear_combination (t_T * Γ) * hGi + (⟪t, T'⟫ + ⟪t', T₀⟫) * hvi + t_T * hTpi + t_T * htpi
  have hskew_op : ∀ (v : ℝ³), ⟪p, beamSkewOp v m⟫ - ⟪m, beamSkewOp v p⟫ =
      ⟪(-2 : ℝ) • v, p ×₃ m⟫ := fun v ↦ by
    simp only [beamSkewOp_apply, real_inner_smul_left]
    rw [real_inner_comm (v ×₃ m) p, inner_beamCross_left, beamCross_anticomm m p,
      inner_neg_right, real_inner_comm (v ×₃ p) m, inner_beamCross_left]
    ring
  have hop2 : ∀ (u w : ℝ³),
      ⟪p, (u ⊗₃ w + (2 : ℝ) • (w ⊗₃ u)) m⟫ - ⟪m, (u ⊗₃ w + (2 : ℝ) • (w ⊗₃ u)) p⟫ =
      ⟪u ×₃ w + (2 : ℝ) • (w ×₃ u), p ×₃ m⟫ := fun u w ↦ by
    have ha := inner_beamOuterProd_skew u w p m
    have hb := inner_beamOuterProd_skew w u p m
    simp only [add_apply, smul_apply, inner_add_right, real_inner_smul_right,
      inner_add_left, real_inner_smul_left] at ha hb ⊢
    linarith
  have hsub : ⟪p, beamC1Block11 T r_B a_2 a_3 ξ m⟫ -
      ⟪m, beamC1Block11 T r_B a_2 a_3 ξ p⟫ =
      ⟪(1 / a) • (Γ • ((2 : ℝ) • t) -
        (k₂ • (a₁ ×₃ a_2 ξ + (2 : ℝ) • (a_2 ξ ×₃ a₁)) +
          k₃ • (a₁ ×₃ a_3 ξ + (2 : ℝ) • (a_3 ξ ×₃ a₁)))) +
        (1 / (a * t_T)) • (2 • Γ • ((-2 : ℝ) • T₀) - ((-2 : ℝ) • T') -
          (4 * Γ) • (Tct ×₃ t)) +
        (1 / (a * t_T ^ 2)) • (tdT' • ((-2 : ℝ) • T₀) +
          Tct ×₃ (T' + (2 + ⟪T₀, t⟫) • t' - (3 * tdT') • t - (2 * Γ) • t_I T₀) +
          Tct' ×₃ ((2 + ⟪T₀, t⟫) • t + T₀)) -
        ((2 * tdT') / (a * t_T ^ 3)) • (Tct ×₃ t_I T₀), p ×₃ m⟫ := by
    have hsk_t := hskew_op t
    have hsk_T0 := hskew_op T₀
    have hsk_Tp := hskew_op T'
    have ho_2 := hop2 a₁ (a_2 ξ)
    have ho_3 := hop2 a₁ (a_3 ξ)
    have ho_Tct_t := inner_beamOuterProd_skew Tct t p m
    have ho_A := inner_beamOuterProd_skew Tct
      (T' + (2 + ⟪T₀, t⟫) • t' - (3 * tdT') • t - (2 * Γ) • t_I T₀) p m
    have ho_B := inner_beamOuterProd_skew Tct' ((2 + ⟪T₀, t⟫) • t + T₀) p m
    have ho_C := inner_beamOuterProd_skew Tct (t_I T₀) p m
    have h_l : ⟪p, beamC1Block11 T r_B a_2 a_3 ξ m⟫ -
        ⟪m, beamC1Block11 T r_B a_2 a_3 ξ p⟫ =
        -(1 / a) * (Γ * (⟪p, beamSkewOp t m⟫ - ⟪m, beamSkewOp t p⟫) +
          k₂ * (⟪p, (a₁ ⊗₃ a_2 ξ + (2 : ℝ) • (a_2 ξ ⊗₃ a₁)) m⟫ -
            ⟪m, (a₁ ⊗₃ a_2 ξ + (2 : ℝ) • (a_2 ξ ⊗₃ a₁)) p⟫) +
          k₃ * (⟪p, (a₁ ⊗₃ a_3 ξ + (2 : ℝ) • (a_3 ξ ⊗₃ a₁)) m⟫ -
            ⟪m, (a₁ ⊗₃ a_3 ξ + (2 : ℝ) • (a_3 ξ ⊗₃ a₁)) p⟫)) +
        (1 / (a * t_T)) * (2 * Γ * (⟪p, beamSkewOp T₀ m⟫ - ⟪m, beamSkewOp T₀ p⟫) -
          (⟪p, beamSkewOp T' m⟫ - ⟪m, beamSkewOp T' p⟫) -
          4 * Γ * (⟪p, (Tct ⊗₃ t) m⟫ - ⟪m, (Tct ⊗₃ t) p⟫)) +
        (1 / (a * t_T ^ 2)) * (tdT' * (⟪p, beamSkewOp T₀ m⟫ - ⟪m, beamSkewOp T₀ p⟫) +
          (⟪p, (Tct ⊗₃ (T' + (2 + ⟪T₀, t⟫) • t' - (3 * tdT') • t - (2 * Γ) • t_I T₀)) m⟫ -
            ⟪m, (Tct ⊗₃ (T' + (2 + ⟪T₀, t⟫) • t' - (3 * tdT') • t - (2 * Γ) • t_I T₀)) p⟫) +
          (⟪p, (Tct' ⊗₃ ((2 + ⟪T₀, t⟫) • t + T₀)) m⟫ -
            ⟪m, (Tct' ⊗₃ ((2 + ⟪T₀, t⟫) • t + T₀)) p⟫)) -
        ((2 * tdT') / (a * t_T ^ 3)) *
          (⟪p, (Tct ⊗₃ t_I T₀) m⟫ - ⟪m, (Tct ⊗₃ t_I T₀) p⟫) := by
      rw [beamC1Block11_def]
      dsimp only [t, t', T₀, T', a₁, a, t_T, Γ, t_I, Tct, Tct', tdT', k₂, k₃]
      simp only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, add_apply, sub_apply, smul_apply,
        inner_add_right, inner_sub_right, real_inner_smul_right]
      ring
    have h_r : ⟪(1 / a) • (Γ • ((2 : ℝ) • t) -
          (k₂ • (a₁ ×₃ a_2 ξ + (2 : ℝ) • (a_2 ξ ×₃ a₁)) +
            k₃ • (a₁ ×₃ a_3 ξ + (2 : ℝ) • (a_3 ξ ×₃ a₁)))) +
          (1 / (a * t_T)) • (2 • Γ • ((-2 : ℝ) • T₀) - ((-2 : ℝ) • T') -
            (4 * Γ) • (Tct ×₃ t)) +
          (1 / (a * t_T ^ 2)) • (tdT' • ((-2 : ℝ) • T₀) +
            Tct ×₃ (T' + (2 + ⟪T₀, t⟫) • t' - (3 * tdT') • t - (2 * Γ) • t_I T₀) +
            Tct' ×₃ ((2 + ⟪T₀, t⟫) • t + T₀)) -
          ((2 * tdT') / (a * t_T ^ 3)) • (Tct ×₃ t_I T₀), p ×₃ m⟫ =
        (1 / a) * (Γ * (2 * ⟪t, p ×₃ m⟫) -
          (k₂ * ⟪a₁ ×₃ a_2 ξ + (2 : ℝ) • (a_2 ξ ×₃ a₁), p ×₃ m⟫ +
            k₃ * ⟪a₁ ×₃ a_3 ξ + (2 : ℝ) • (a_3 ξ ×₃ a₁), p ×₃ m⟫)) +
        (1 / (a * t_T)) * (2 * Γ * ⟪(-2 : ℝ) • T₀, p ×₃ m⟫ - ⟪(-2 : ℝ) • T', p ×₃ m⟫ -
          4 * Γ * ⟪Tct ×₃ t, p ×₃ m⟫) +
        (1 / (a * t_T ^ 2)) * (tdT' * ⟪(-2 : ℝ) • T₀, p ×₃ m⟫ +
          ⟪Tct ×₃ (T' + (2 + ⟪T₀, t⟫) • t' - (3 * tdT') • t - (2 * Γ) • t_I T₀), p ×₃ m⟫ +
          ⟪Tct' ×₃ ((2 + ⟪T₀, t⟫) • t + T₀), p ×₃ m⟫) -
        ((2 * tdT') / (a * t_T ^ 3)) * ⟪Tct ×₃ t_I T₀, p ×₃ m⟫ := by
      simp only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, inner_add_left, inner_sub_left,
        real_inner_smul_left]
      ring
    rw [h_l, h_r, hsk_t, hsk_T0, hsk_Tp, ho_2, ho_3, ho_Tct_t, ho_A, ho_B, ho_C]
    simp only [real_inner_smul_left]
    ring
  rw [hfull, inner_zero_left] at hsub; linarith

/-- **Exact symmetry of `Δδκ_1`** under exchanging `(δu_B, Δu_B)` along a regular reference
curve `T` (`‖T‖ = 1`) and current curve `r_B`. -/
theorem deltaBeamTorsion_symm {T r_B a_2 a_3 : ℝ → ℝ³} {ξ : ℝ}
    (hT : ∀ᶠ s in 𝓝 ξ, ‖T s‖ = 1) (hT_d : DifferentiableAt ℝ T ξ)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) (hd : srDenom (T ξ) (beamUnitTangent r_B ξ) ≠ 0)
    (htriad : IsPositivelyOrientedTriad (beamUnitTangent r_B ξ) (a_2 ξ) (a_3 ξ))
    (δu_B Δu_B : ℝ → ℝ³) :
    deltaBeamTorsion T r_B a_2 a_3 δu_B Δu_B ξ =
      deltaBeamTorsion T r_B a_2 a_3 Δu_B δu_B ξ := by
  have h11 := beamC1Block11_symm hT hT_d ha1 hreg hd htriad
    (beamTangentVec δu_B ξ) (beamTangentVec Δu_B ξ)
  have h12 := beamC1Block12_adj hT.self_of_nhds htriad hd (beamMetricScalar r_B ξ)
    (beamTangentVec δu_B ξ) (deriv (beamTangentVec Δu_B) ξ)
  have h21 := beamC1Block12_adj hT.self_of_nhds htriad hd (beamMetricScalar r_B ξ)
    (beamTangentVec Δu_B ξ) (deriv (beamTangentVec δu_B) ξ)
  simp only [deltaBeamTorsion_def]
  linarith

/-- **Exact symmetry of `Δδκ_2`** under exchanging `(δu_B, δφ₀)` and `(Δu_B, Δφ₀)`. -/
theorem deltaBeamBendingStrain2_symm {T₀ : ℝ³} {r_B a_2 a_3 : ℝ → ℝ³} {ξ : ℝ}
    (hT : ‖T₀‖ = 1)
    (htriad : IsPositivelyOrientedTriad (beamUnitTangent r_B ξ) (a_2 ξ) (a_3 ξ))
    (hd : srDenom T₀ (beamUnitTangent r_B ξ) ≠ 0)
    (δu_B Δu_B : ℝ → ℝ³) (δφ₀ Δφ₀ : ℝ) :
    deltaBeamBendingStrain2 T₀ r_B a_2 a_3 δu_B Δu_B δφ₀ Δφ₀ ξ =
      deltaBeamBendingStrain2 T₀ r_B a_2 a_3 Δu_B δu_B Δφ₀ δφ₀ ξ := by
  have h11 := beamC2Block11_symm hT htriad hd (√(beamMetricScalar r_B ξ))
    (beamChristoffel r_B ξ) (beamCurvature2 r_B a_3 ξ) (beamCurvature3 r_B a_2 ξ)
    (beamTangentVec δu_B ξ) (beamTangentVec Δu_B ξ)
  have h12 := beamC2Block12_adj (T₀ := T₀) (a₂ := a_2 ξ) (a₃ := a_3 ξ)
    (t := beamUnitTangent r_B ξ) (√(beamMetricScalar r_B ξ))
    (beamTangentVec δu_B ξ) (deriv (beamTangentVec Δu_B) ξ)
  have h21 := beamC2Block12_adj (T₀ := T₀) (a₂ := a_2 ξ) (a₃ := a_3 ξ)
    (t := beamUnitTangent r_B ξ) (√(beamMetricScalar r_B ξ))
    (beamTangentVec Δu_B ξ) (deriv (beamTangentVec δu_B) ξ)
  simp only [deltaBeamBendingStrain2_def]
  rw [real_inner_comm (beamC2Vec13 _ _ _ _ _ _) (beamTangentVec Δu_B ξ),
    real_inner_comm (beamC2Vec13 _ _ _ _ _ _) (beamTangentVec δu_B ξ),
    real_inner_comm (beamC2Vec23 _) (deriv (beamTangentVec Δu_B) ξ),
    real_inner_comm (beamC2Vec23 _) (deriv (beamTangentVec δu_B) ξ)]
  linarith

/-- **Exact symmetry of `Δδκ_3`** under exchanging `(δu_B, δφ₀)` and `(Δu_B, Δφ₀)`. -/
theorem deltaBeamBendingStrain3_symm {T₀ : ℝ³} {r_B a_2 a_3 : ℝ → ℝ³} {ξ : ℝ}
    (hT : ‖T₀‖ = 1)
    (htriad : IsPositivelyOrientedTriad (beamUnitTangent r_B ξ) (a_2 ξ) (a_3 ξ))
    (hd : srDenom T₀ (beamUnitTangent r_B ξ) ≠ 0)
    (δu_B Δu_B : ℝ → ℝ³) (δφ₀ Δφ₀ : ℝ) :
    deltaBeamBendingStrain3 T₀ r_B a_2 a_3 δu_B Δu_B δφ₀ Δφ₀ ξ =
      deltaBeamBendingStrain3 T₀ r_B a_2 a_3 Δu_B δu_B Δφ₀ δφ₀ ξ := by
  have h11 := beamC3Block11_symm hT htriad hd (√(beamMetricScalar r_B ξ))
    (beamChristoffel r_B ξ) (beamCurvature2 r_B a_3 ξ) (beamCurvature3 r_B a_2 ξ)
    (beamTangentVec δu_B ξ) (beamTangentVec Δu_B ξ)
  have h12 := beamC3Block12_adj (T₀ := T₀) (a₂ := a_2 ξ) (a₃ := a_3 ξ)
    (t := beamUnitTangent r_B ξ) (√(beamMetricScalar r_B ξ))
    (beamTangentVec δu_B ξ) (deriv (beamTangentVec Δu_B) ξ)
  have h21 := beamC3Block12_adj (T₀ := T₀) (a₂ := a_2 ξ) (a₃ := a_3 ξ)
    (t := beamUnitTangent r_B ξ) (√(beamMetricScalar r_B ξ))
    (beamTangentVec Δu_B ξ) (deriv (beamTangentVec δu_B) ξ)
  simp only [deltaBeamBendingStrain3_def]
  rw [real_inner_comm (beamC3Vec13 _ _ _ _ _ _) (beamTangentVec Δu_B ξ),
    real_inner_comm (beamC3Vec13 _ _ _ _ _ _) (beamTangentVec δu_B ξ),
    real_inner_comm (beamC3Vec23 _) (deriv (beamTangentVec Δu_B) ξ),
    real_inner_comm (beamC3Vec23 _) (deriv (beamTangentVec δu_B) ξ)]
  linarith

end Papers.arxiv_2602_24076
end
