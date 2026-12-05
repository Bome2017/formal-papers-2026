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

public import Papers.arxiv_2602_24076.BeamLinearization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Directional Derivatives of Bernoulli–Euler Beam Strain Variations

This module proves that differentiating the exact first variations `δκ_1`, `δκ_2`, and `δκ_3`
from `Papers.arxiv_2602_24076.BeamVariation` along the curve perturbation
`(r_B + ε • Δu_B, φ + ε • Δφ)` at `ε = 0` with exact smallest-rotation (SR) director transport
yields the consistent second-variation tangent operators `deltaBeamTorsion`,
`deltaBeamBendingStrain2`, and `deltaBeamBendingStrain3` from Appendix B of Borković, Gfrerer,
and Sauer (`arXiv:2602.24076v1`, `Papers.arxiv_2602_24076.BeamLinearization`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_24076.hasDerivAt_beamBendingStrain2Variation`: exact `ε = 0` directional
  derivative of `beamBendingStrain2Variation` equal to `deltaBeamBendingStrain2`.
* `Papers.arxiv_2602_24076.hasDerivAt_beamBendingStrain3Variation`: exact `ε = 0` directional
  derivative of `beamBendingStrain3Variation` equal to `deltaBeamBendingStrain3`.
* `Papers.arxiv_2602_24076.hasDerivAt_beamTorsionVariation`: exact `ε = 0` directional
  derivative of `beamTorsionVariation` equal to `deltaBeamTorsion`.
-/

public section

noncomputable section

open Filter Function Real InnerProductSpace Set WithLp
open scoped ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2602_24076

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

private theorem beamJacobian_ne_zero {f : ℝ → ℝ³} {ξ : ℝ} (h : beamTangentVec f ξ ≠ 0) :
    beamJacobian f ξ ≠ 0 :=
  norm_ne_zero_iff.mpr h

private theorem beamMetricScalar_ne_zero {f : ℝ → ℝ³} {ξ : ℝ} (h : beamTangentVec f ξ ≠ 0) :
    beamMetricScalar f ξ ≠ 0 := by
  rw [← beamJacobian_sq]; exact pow_ne_zero 2 (beamJacobian_ne_zero h)

private theorem sqrt_beamMetricScalar_ne_zero {f : ℝ → ℝ³} {ξ : ℝ}
    (h : beamTangentVec f ξ ≠ 0) : √(beamMetricScalar f ξ) ≠ 0 := by
  rw [← beamJacobian_eq_sqrt]; exact beamJacobian_ne_zero h

private theorem eventually_beamTangentVec_eps_ne {r_B Δu_B : ℝ → ℝ³} {ξ : ℝ}
    (hr : DifferentiableAt ℝ r_B ξ) (hΔu : DifferentiableAt ℝ Δu_B ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), beamTangentVec (fun s ↦ r_B s + ε • Δu_B s) ξ ≠ 0 :=
  (hasDerivAt_beamTangentVec_eps hr hΔu).continuousAt.eventually_ne (by simpa using hreg)

private theorem hasDerivAt_srDenom_eps (T₀ : ℝ³) {t_fn : ℝ → ℝ³} {δt : ℝ³}
    (ht : HasDerivAt t_fn δt (0 : ℝ)) :
    HasDerivAt (fun ε : ℝ ↦ srDenom T₀ (t_fn ε)) ⟪T₀, δt⟫ (0 : ℝ) := by
  refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
    ((hasDerivAt_const (0 : ℝ) T₀).inner ℝ ht)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (srDenom_def _ _).symm) |>.congr_deriv ?_
  simp

private theorem beamTangentVec_zero_smul (r_B Δu_B : ℝ → ℝ³) :
    (fun s ↦ r_B s + (0 : ℝ) • Δu_B s) = r_B := by
  funext s; simp

private theorem beamTangentVec_eq_sqrt_smul (r_B : ℝ → ℝ³) (ξ : ℝ) :
    beamTangentVec r_B ξ = √(beamMetricScalar r_B ξ) • beamUnitTangent r_B ξ := by
  rw [← beamJacobian_eq_sqrt, beamTangentVec_eq_smul_beamUnitTangent]

private theorem deriv_beamTangentVec_eq_unit {r_B : ℝ → ℝ³} {ξ : ℝ}
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ) (hreg : beamTangentVec r_B ξ ≠ 0) :
    deriv (beamTangentVec r_B) ξ =
      beamChristoffel r_B ξ • beamTangentVec r_B ξ +
        √(beamMetricScalar r_B ξ) • deriv (beamUnitTangent r_B) ξ := by
  have hs_ne : √(beamMetricScalar r_B ξ) ≠ 0 := sqrt_beamMetricScalar_ne_zero hreg
  have ht'_eq := (hasDerivAt_beamUnitTangent_space ha1 hreg).deriv
  have hmul := congr_arg (fun v : ℝ³ ↦ √(beamMetricScalar r_B ξ) • v) ht'_eq
  rw [smul_smul, mul_inv_cancel₀ hs_ne, one_smul] at hmul
  ext i
  have hmi := congr_arg (fun v : ℝ³ ↦ v.ofLp i) hmul
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hmi ⊢
  linarith

private theorem inner_deriv_beamTangentVec_eps {r_B Δu_B : ℝ → ℝ³} {ξ : ℝ}
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ) (hreg : beamTangentVec r_B ξ ≠ 0) :
    ⟪deriv (beamTangentVec r_B) ξ, beamTangentVec Δu_B ξ⟫ =
      beamChristoffel r_B ξ * √(beamMetricScalar r_B ξ) *
          ⟪beamUnitTangent r_B ξ, beamTangentVec Δu_B ξ⟫ +
        √(beamMetricScalar r_B ξ) *
          ⟪deriv (beamUnitTangent r_B) ξ, beamTangentVec Δu_B ξ⟫ := by
  rw [deriv_beamTangentVec_eq_unit ha1 hreg, beamTangentVec_eq_sqrt_smul r_B ξ, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  ring

private theorem inner_beamTangentVec_eq (r_B : ℝ → ℝ³) (v : ℝ³) (ξ : ℝ) :
    ⟪beamTangentVec r_B ξ, v⟫ = √(beamMetricScalar r_B ξ) * ⟪beamUnitTangent r_B ξ, v⟫ := by
  rw [beamTangentVec_eq_sqrt_smul r_B ξ, real_inner_smul_left]

private theorem beamMetricScalar_eq_sq_sqrt (r_B : ℝ → ℝ³) (ξ : ℝ) :
    beamMetricScalar r_B ξ = √(beamMetricScalar r_B ξ) ^ 2 :=
  (Real.sq_sqrt (beamMetricScalar_nonneg r_B ξ)).symm

private theorem one_add_inner_unitTangent_ne_zero {T₀ t : ℝ³} (hd : srDenom T₀ t ≠ 0) :
    1 + ⟪t, T₀⟫ ≠ 0 := by
  simpa [srDenom_def, real_inner_comm] using hd

private theorem inner_deriv_beamTangentVec_triad {r_B a_2 a_3 Δu_B : ℝ → ℝ³} {ξ : ℝ}
    (hreg : beamTangentVec r_B ξ ≠ 0)
    (htriad : IsPositivelyOrientedTriad (beamUnitTangent r_B ξ) (a_2 ξ) (a_3 ξ)) :
    ⟪deriv (beamTangentVec r_B) ξ, beamTangentVec Δu_B ξ⟫ =
      beamChristoffel r_B ξ * √(beamMetricScalar r_B ξ) *
          ⟪beamUnitTangent r_B ξ, beamTangentVec Δu_B ξ⟫ +
        √(beamMetricScalar r_B ξ) ^ 2 * beamCurvature3 r_B a_2 ξ *
          ⟪a_2 ξ, beamTangentVec Δu_B ξ⟫ -
        √(beamMetricScalar r_B ξ) ^ 2 * beamCurvature2 r_B a_3 ξ *
          ⟪a_3 ξ, beamTangentVec Δu_B ξ⟫ := by
  rw [deriv_beamTangentVec_eq hreg htriad, beamTangentVec_eq_sqrt_smul r_B ξ,
    ← beamMetricScalar_eq_sq_sqrt r_B ξ,
    inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left]
  ring

private theorem differentiableAt_beamTangentVec_eps {r_B Δu_B : ℝ → ℝ³} {ξ ε : ℝ}
    (hr_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B s)
    (hΔu_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ Δu_B s)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hΔu1 : DifferentiableAt ℝ (beamTangentVec Δu_B) ξ) :
    DifferentiableAt ℝ (beamTangentVec (fun s ↦ r_B s + ε • Δu_B s)) ξ := by
  have htan_ev : (fun s ↦ beamTangentVec (fun u ↦ r_B u + ε • Δu_B u) s) =ᶠ[𝓝 ξ]
      fun s ↦ beamTangentVec r_B s + ε • beamTangentVec Δu_B s := by
    filter_upwards [hr_ev, hΔu_ev] with s hrs hΔus
    rw [beamTangentVec_def, beamTangentVec_def, beamTangentVec_def]
    exact (hrs.hasDerivAt.add (hΔus.hasDerivAt.const_smul ε)).deriv
  exact (ha1.add (hΔu1.const_smul ε)).congr_of_eventuallyEq htan_ev

private theorem hasDerivAt_beamJacobian_inv_eps {r_B Δu_B : ℝ → ℝ³} {ξ : ℝ}
    (hr : DifferentiableAt ℝ r_B ξ) (hΔu : DifferentiableAt ℝ Δu_B ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) :
    HasDerivAt (fun ε : ℝ ↦ (beamJacobian (fun s ↦ r_B s + ε • Δu_B s) ξ)⁻¹)
      (-⟪beamUnitTangent r_B ξ, beamTangentVec Δu_B ξ⟫ / beamJacobian r_B ξ ^ 2) (0 : ℝ) := by
  refine ((hasDerivAt_beamJacobian_eps hr hΔu hreg).fun_inv
    (by rw [beamTangentVec_zero_smul]; exact beamJacobian_ne_zero hreg)).congr_deriv ?_
  rw [beamTangentVec_zero_smul]

private theorem hasDerivAt_jac_srDenom_inv_eps (T₀ : ℝ³) {r_B Δu_B : ℝ → ℝ³} {ξ : ℝ}
    (hr : DifferentiableAt ℝ r_B ξ) (hΔu : DifferentiableAt ℝ Δu_B ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) (hd : srDenom T₀ (beamUnitTangent r_B ξ) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦ (beamJacobian (fun s ↦ r_B s + ε • Δu_B s) ξ *
        srDenom T₀ (beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ))⁻¹)
      (-(⟪beamUnitTangent r_B ξ, beamTangentVec Δu_B ξ⟫ * srDenom T₀ (beamUnitTangent r_B ξ) +
          beamJacobian r_B ξ *
            ⟪T₀, (1 / √(beamMetricScalar r_B ξ)) • (beamTangentVec Δu_B ξ -
              ⟪beamUnitTangent r_B ξ, beamTangentVec Δu_B ξ⟫ • beamUnitTangent r_B ξ)⟫) /
        (beamJacobian r_B ξ * srDenom T₀ (beamUnitTangent r_B ξ)) ^ 2) (0 : ℝ) := by
  have hj_ε := hasDerivAt_beamJacobian_eps hr hΔu hreg
  have hden_ε := hasDerivAt_srDenom_eps T₀ (hasDerivAt_beamUnitTangent_eps hr hΔu hreg)
  refine ((hj_ε.fun_mul hden_ε).fun_inv ?_).congr_deriv ?_
  · rw [beamTangentVec_zero_smul]
    exact mul_ne_zero (beamJacobian_ne_zero hreg) hd
  · rw [beamTangentVec_zero_smul]

private theorem hasDerivAt_deriv_beamUnitTangent_eps {r_B Δu_B : ℝ → ℝ³} {ξ : ℝ}
    (hr_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B s)
    (hΔu_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ Δu_B s)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hΔu1 : DifferentiableAt ℝ (beamTangentVec Δu_B) ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) :
    let sqa := √(beamMetricScalar r_B ξ)
    let t := beamUnitTangent r_B ξ
    let t' := deriv (beamUnitTangent r_B) ξ
    let Γ := beamChristoffel r_B ξ
    let v₁ := beamTangentVec Δu_B ξ
    let v₂ := deriv (beamTangentVec Δu_B) ξ
    HasDerivAt (fun ε : ℝ ↦ deriv (beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s)) ξ)
      ((1 / sqa) • (v₂ - ⟪t, v₂⟫ • t - Γ • (v₁ - ⟪t, v₁⟫ • t) -
        ⟪t, v₁⟫ • t' - ⟪t', v₁⟫ • t)) (0 : ℝ) := by
  have hr := hr_ev.self_of_nhds
  have hΔu := hΔu_ev.self_of_nhds
  have hs_ne : √(beamMetricScalar r_B ξ) ≠ 0 := sqrt_beamMetricScalar_ne_zero hreg
  have hj_inv := hasDerivAt_beamJacobian_inv_eps hr hΔu hreg
  have ha1'_eps := hasDerivAt_deriv_beamTangentVec_eps hr_ev hΔu_ev ha1 hΔu1
  have hΓ_eps := hasDerivAt_beamChristoffel_eps hr_ev hΔu_ev ha1 hΔu1 hreg
  have ha1_eps := hasDerivAt_beamTangentVec_eps hr hΔu
  refine (((hj_inv.fun_smul (ha1'_eps.fun_sub (hΓ_eps.fun_smul ha1_eps))).congr_deriv
      ?_).congr_of_eventuallyEq ?_)
  · rw [beamTangentVec_zero_smul, inner_deriv_beamTangentVec_eps ha1 hreg,
      inner_beamTangentVec_eq r_B, inner_beamTangentVec_eq r_B,
      deriv_beamTangentVec_eq_unit ha1 hreg, beamTangentVec_eq_sqrt_smul r_B ξ,
      beamJacobian_eq_sqrt]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [beamMetricScalar_eq_sq_sqrt r_B ξ, Real.sqrt_sq (Real.sqrt_nonneg _)]
    field_simp [hs_ne]
    ring
  · filter_upwards [eventually_beamTangentVec_eps_ne hr hΔu hreg] with ε hε
    have ha1_ε := differentiableAt_beamTangentVec_eps (ε := ε) hr_ev hΔu_ev ha1 hΔu1
    rw [(hasDerivAt_beamUnitTangent_space ha1_ε hε).deriv, beamJacobian_eq_sqrt]

/-! ### Consistent directional derivatives of `δκ_2` and `δκ_3` -/

/-- Consistent directional derivative of `beamBendingStrain2Variation` along
`(r_B + ε • Δu_B, φ + ε • Δφ)` at `ε = 0`, matching `deltaBeamBendingStrain2`. -/
theorem hasDerivAt_beamBendingStrain2Variation
    {A_2 A_3 T r_B δu_B Δu_B : ℝ → ℝ³} {φ δφ Δφ : ℝ → ℝ} {ξ : ℝ}
    (htriad : IsPositivelyOrientedTriad (T ξ) (A_2 ξ) (A_3 ξ))
    (hr_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B s)
    (hΔu_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ Δu_B s)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hΔu1 : DifferentiableAt ℝ (beamTangentVec Δu_B) ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) (hd : srDenom (T ξ) (beamUnitTangent r_B ξ) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦ beamBendingStrain2Variation (T ξ) (fun s ↦ r_B s + ε • Δu_B s)
        (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s)
          (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
        (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s)
          (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
        δu_B (δφ ξ) ξ)
      (deltaBeamBendingStrain2 (T ξ) r_B
        (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
        (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
        δu_B Δu_B (δφ ξ) (Δφ ξ) ξ) (0 : ℝ) := by
  have hr := hr_ev.self_of_nhds
  have hΔu := hΔu_ev.self_of_nhds
  have hs_ne : √(beamMetricScalar r_B ξ) ≠ 0 := sqrt_beamMetricScalar_ne_zero hreg
  have ht_ε := hasDerivAt_beamUnitTangent_eps hr hΔu hreg
  have hj_ε := hasDerivAt_beamJacobian_eps hr hΔu hreg
  have ha_ε := hasDerivAt_beamMetricScalar_eps hr hΔu
  have hΓ_ε := hasDerivAt_beamChristoffel_eps hr_ev hΔu_ev ha1 hΔu1 hreg
  have hk3_ε := hasDerivAt_beamCurvature3_eps (φ := φ) (Δφ := Δφ) htriad hr_ev hΔu_ev
    ha1 hΔu1 hreg hd
  have ha3_ε := hasDerivAt_beamDirector3_eq_var (φ₀ := φ ξ) (δφ := Δφ ξ) htriad hr hΔu hreg hd
  have hden_ε := hasDerivAt_srDenom_eps (T ξ) ht_ε
  have hcross_ε := hasDerivAt_beamCross (hasDerivAt_const (0 : ℝ) (T ξ)) ht_ε
  have hcoeff_ε := (hj_ε.fun_mul hk3_ε).fun_div hden_ε
    (by rw [beamTangentVec_zero_smul]; exact hd)
  have hpart1_ε := ((hΓ_ε.fun_smul ha3_ε).fun_sub (hcoeff_ε.fun_smul hcross_ε)).inner ℝ
    (hasDerivAt_const (0 : ℝ) (beamTangentVec δu_B ξ))
  have hpart2_ε := ha3_ε.inner ℝ (hasDerivAt_const (0 : ℝ) (deriv (beamTangentVec δu_B) ξ))
  have hpart3_ε := (ha_ε.fun_mul hk3_ε).mul_const (δφ ξ)
  refine ((hpart1_ε.fun_sub hpart2_ε).fun_add hpart3_ε).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ε ↦ ?_) |>.congr_deriv ?_
  · rw [beamBendingStrain2Variation_def]
    dsimp only
    rw [beamJacobian_eq_sqrt]
  · have hcur := isPositivelyOrientedTriad_beamDirector
      htriad (norm_beamUnitTangent hreg) hd (φ ξ)
    rw [beamTangentVec_zero_smul]
    simp only [zero_smul, add_zero, zero_add, beamCross_zero_left, inner_zero_right]
    rw [beamDirector3Variation_apply, beamBendingStrain3Variation_apply,
      deltaBeamBendingStrain2_apply,
      real_inner_comm (beamC2Block11 _ _ _ _ _ _ _ _ _) (beamTangentVec δu_B ξ),
      real_inner_comm (beamC2Block12 _ _ _ _ _ _) (beamTangentVec δu_B ξ),
      real_inner_comm (beamC2Block21 _ _ _ _ _ _) (deriv (beamTangentVec δu_B) ξ),
      real_inner_comm (beamC2Vec13 _ _ _ _ _ _) (beamTangentVec δu_B ξ),
      real_inner_comm (beamC2Vec23 _) (deriv (beamTangentVec δu_B) ξ),
      beamC2Block11_apply, beamC2Block12_apply, beamC2Block21_apply, beamC2Vec13_apply,
      beamC2Vec23_apply, beamC2Scalar33_apply]
    simp only [add_apply, sub_apply, smul_apply, beamOuterProd_apply, beamSkewOp_apply,
      beamNormalProj_apply, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat,
      beamCross_sub_right, beamCross_smul_right, inner_add_left,
      inner_sub_left, inner_neg_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, srDenom_def]
    rw [inner_deriv_beamTangentVec_triad (Δu_B := Δu_B)
        (a_2 := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
        (a_3 := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
        hreg hcur,
      inner_beamTangentVec_eq r_B, inner_beamTangentVec_eq r_B, beamJacobian_eq_sqrt,
      beamMetricScalar_eq_sq_sqrt r_B ξ, Real.sqrt_sq (Real.sqrt_nonneg _),
      real_inner_comm (beamUnitTangent r_B ξ) (T ξ)]
    have hd' := one_add_inner_unitTangent_ne_zero hd
    field_simp [hs_ne, hd']
    ring

/-- Consistent directional derivative of `beamBendingStrain3Variation` along
`(r_B + ε • Δu_B, φ + ε • Δφ)` at `ε = 0`, matching `deltaBeamBendingStrain3`. -/
theorem hasDerivAt_beamBendingStrain3Variation
    {A_2 A_3 T r_B δu_B Δu_B : ℝ → ℝ³} {φ δφ Δφ : ℝ → ℝ} {ξ : ℝ}
    (htriad : IsPositivelyOrientedTriad (T ξ) (A_2 ξ) (A_3 ξ))
    (hr_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B s)
    (hΔu_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ Δu_B s)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hΔu1 : DifferentiableAt ℝ (beamTangentVec Δu_B) ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) (hd : srDenom (T ξ) (beamUnitTangent r_B ξ) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦ beamBendingStrain3Variation (T ξ) (fun s ↦ r_B s + ε • Δu_B s)
        (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s)
          (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
        (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s)
          (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
        δu_B (δφ ξ) ξ)
      (deltaBeamBendingStrain3 (T ξ) r_B
        (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
        (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
        δu_B Δu_B (δφ ξ) (Δφ ξ) ξ) (0 : ℝ) := by
  have hr := hr_ev.self_of_nhds
  have hΔu := hΔu_ev.self_of_nhds
  have hs_ne : √(beamMetricScalar r_B ξ) ≠ 0 := sqrt_beamMetricScalar_ne_zero hreg
  have ht_ε := hasDerivAt_beamUnitTangent_eps hr hΔu hreg
  have hj_ε := hasDerivAt_beamJacobian_eps hr hΔu hreg
  have ha_ε := hasDerivAt_beamMetricScalar_eps hr hΔu
  have hΓ_ε := hasDerivAt_beamChristoffel_eps hr_ev hΔu_ev ha1 hΔu1 hreg
  have hk2_ε := hasDerivAt_beamCurvature2_eps (φ := φ) (Δφ := Δφ) htriad hr_ev hΔu_ev
    ha1 hΔu1 hreg hd
  have ha2_ε := hasDerivAt_beamDirector2_eq_var (φ₀ := φ ξ) (δφ := Δφ ξ) htriad hr hΔu hreg hd
  have hden_ε := hasDerivAt_srDenom_eps (T ξ) ht_ε
  have hcross_ε := hasDerivAt_beamCross (hasDerivAt_const (0 : ℝ) (T ξ)) ht_ε
  have hcoeff_ε := (hj_ε.fun_mul hk2_ε).fun_div hden_ε
    (by rw [beamTangentVec_zero_smul]; exact hd)
  have hpart1_ε := ((hΓ_ε.fun_smul ha2_ε).fun_neg.fun_add (hcoeff_ε.fun_smul hcross_ε)).inner ℝ
    (hasDerivAt_const (0 : ℝ) (beamTangentVec δu_B ξ))
  have hpart2_ε := ha2_ε.inner ℝ (hasDerivAt_const (0 : ℝ) (deriv (beamTangentVec δu_B) ξ))
  have hpart3_ε := (ha_ε.fun_mul hk2_ε).mul_const (δφ ξ)
  refine ((hpart1_ε.fun_add hpart2_ε).fun_sub hpart3_ε).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ε ↦ ?_) |>.congr_deriv ?_
  · rw [beamBendingStrain3Variation_def]
    dsimp only
    rw [beamJacobian_eq_sqrt]
  · have hcur := isPositivelyOrientedTriad_beamDirector
      htriad (norm_beamUnitTangent hreg) hd (φ ξ)
    rw [beamTangentVec_zero_smul]
    simp only [zero_smul, add_zero, zero_add, beamCross_zero_left, inner_zero_right]
    rw [beamDirector2Variation_apply, beamBendingStrain2Variation_apply,
      deltaBeamBendingStrain3_apply,
      real_inner_comm (beamC3Block11 _ _ _ _ _ _ _ _ _) (beamTangentVec δu_B ξ),
      real_inner_comm (beamC3Block12 _ _ _ _ _ _) (beamTangentVec δu_B ξ),
      real_inner_comm (beamC3Block21 _ _ _ _ _ _) (deriv (beamTangentVec δu_B) ξ),
      real_inner_comm (beamC3Vec13 _ _ _ _ _ _) (beamTangentVec δu_B ξ),
      real_inner_comm (beamC3Vec23 _) (deriv (beamTangentVec δu_B) ξ),
      beamC3Block11_apply, beamC3Block12_apply, beamC3Block21_apply, beamC3Vec13_apply,
      beamC3Vec23_apply, beamC3Scalar33_apply]
    simp only [add_apply, sub_apply, smul_apply, tildeC3_11_apply, beamOuterProd_apply,
      beamNormalProj_apply, beamCross_sub_right, beamCross_smul_right, inner_add_left,
      inner_sub_left, inner_neg_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, srDenom_def]
    rw [inner_deriv_beamTangentVec_triad (Δu_B := Δu_B)
        (a_2 := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
        (a_3 := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
        hreg hcur,
      inner_beamTangentVec_eq r_B, inner_beamTangentVec_eq r_B, beamJacobian_eq_sqrt,
      beamMetricScalar_eq_sq_sqrt r_B ξ, Real.sqrt_sq (Real.sqrt_nonneg _),
      real_inner_comm (beamUnitTangent r_B ξ) (T ξ)]
    have hd' := one_add_inner_unitTangent_ne_zero hd
    field_simp [hs_ne, hd']
    ring

/-! ### Consistent directional derivative of `δκ_1` -/

private theorem hasDerivAt_torsion_combo_eps {A_2 A_3 T r_B Δu_B : ℝ → ℝ³} {φ Δφ : ℝ → ℝ}
    {ξ : ℝ} (htriad : IsPositivelyOrientedTriad (T ξ) (A_2 ξ) (A_3 ξ))
    (hr_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B s)
    (hΔu_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ Δu_B s)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hΔu1 : DifferentiableAt ℝ (beamTangentVec Δu_B) ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) (hd : srDenom (T ξ) (beamUnitTangent r_B ξ) ≠ 0) :
    let a_2_0 : ℝ → ℝ³ := fun s ↦
      beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
    let a_3_0 : ℝ → ℝ³ := fun s ↦
      beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
    let a := beamMetricScalar r_B ξ
    let Γ := beamChristoffel r_B ξ
    let t := beamUnitTangent r_B ξ
    let a₁ := beamTangentVec r_B ξ
    let k₂ := beamCurvature2 r_B a_3_0 ξ
    let k₃ := beamCurvature3 r_B a_2_0 ξ
    let v₁ := beamTangentVec Δu_B ξ
    let v₂ := deriv (beamTangentVec Δu_B) ξ
    HasDerivAt
      (fun ε : ℝ ↦
        beamCurvature2 (fun s ↦ r_B s + ε • Δu_B s)
          (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s)
            (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s)) ξ •
          beamDirector2 (A_2 ξ) (A_3 ξ) (T ξ)
            (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) ξ) (φ ξ + ε • Δφ ξ) +
        beamCurvature3 (fun s ↦ r_B s + ε • Δu_B s)
          (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s)
            (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s)) ξ •
          beamDirector3 (A_2 ξ) (A_3 ξ) (T ξ)
            (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) ξ) (φ ξ + ε • Δφ ξ))
      (-(1 / a) • (Γ • (t ×₃ v₁) +
          k₂ • ((a₁ ⊗₃ a_2_0 ξ) + 2 • (a_2_0 ξ ⊗₃ a₁)) v₁ +
          k₃ • ((a₁ ⊗₃ a_3_0 ξ) + 2 • (a_3_0 ξ ⊗₃ a₁)) v₁) +
        (1 / a) • (t ×₃ v₂)) (0 : ℝ) := by
  have hr := hr_ev.self_of_nhds
  have hΔu := hΔu_ev.self_of_nhds
  have hs_ne : √(beamMetricScalar r_B ξ) ≠ 0 := sqrt_beamMetricScalar_ne_zero hreg
  have ht_ε := hasDerivAt_beamUnitTangent_eps hr hΔu hreg
  have htp_ε := hasDerivAt_deriv_beamUnitTangent_eps hr_ev hΔu_ev ha1 hΔu1 hreg
  have hj_inv := hasDerivAt_beamJacobian_inv_eps hr hΔu hreg
  have hden_ε := hasDerivAt_srDenom_eps (T ξ) ht_ε
  have hd_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      srDenom (T ξ) (beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ) ≠ 0 :=
    hden_ε.continuousAt.eventually_ne (by simpa using hd)
  refine ((hj_inv.fun_smul (hasDerivAt_beamCross ht_ε htp_ε)).congr_deriv
      ?_).congr_of_eventuallyEq ?_
  · let a_2_0 : ℝ → ℝ³ := fun s ↦
      beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
    let a_3_0 : ℝ → ℝ³ := fun s ↦
      beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)
    have hcur : IsPositivelyOrientedTriad (beamUnitTangent r_B ξ) (a_2_0 ξ) (a_3_0 ξ) :=
      isPositivelyOrientedTriad_beamDirector htriad (norm_beamUnitTangent hreg) hd (φ ξ)
    have hcombo0 := beamCurvature_combo_eq (a_2 := a_2_0) (a_3 := a_3_0) ha1 hreg hcur
    have ht_sq : ⟪beamUnitTangent r_B ξ, beamUnitTangent r_B ξ⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hcur.1, one_pow]
    have htt' : ⟪beamUnitTangent r_B ξ, deriv (beamUnitTangent r_B) ξ⟫ = 0 := by
      rw [deriv_beamUnitTangent_eq ha1 hreg hcur, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, hcur.2.2.2.1, hcur.2.2.2.2.1, mul_zero, mul_zero, sub_zero]
    have hbac_t' : (beamUnitTangent r_B ξ ×₃ deriv (beamUnitTangent r_B) ξ) ×₃
        beamUnitTangent r_B ξ = deriv (beamUnitTangent r_B) ξ := by
      rw [beamCross_beamCross_left, ht_sq, one_smul, real_inner_comm, htt', zero_smul, sub_zero]
    have hcross_v1_t' : beamTangentVec Δu_B ξ ×₃ deriv (beamUnitTangent r_B) ξ =
        ⟪beamUnitTangent r_B ξ, beamTangentVec Δu_B ξ⟫ •
            (beamUnitTangent r_B ξ ×₃ deriv (beamUnitTangent r_B) ξ) -
          ⟪beamUnitTangent r_B ξ ×₃ deriv (beamUnitTangent r_B) ξ, beamTangentVec Δu_B ξ⟫ •
            beamUnitTangent r_B ξ := by
      conv_lhs => rw [← hbac_t']
      rw [beamCross_beamCross_right,
        real_inner_comm (beamTangentVec Δu_B ξ) (beamUnitTangent r_B ξ),
        real_inner_comm (beamTangentVec Δu_B ξ)
          (beamUnitTangent r_B ξ ×₃ deriv (beamUnitTangent r_B) ξ)]
    have h1_rhs : beamCurvature2 r_B a_3_0 ξ • ((beamTangentVec r_B ξ ⊗₃ a_2_0 ξ) +
            2 • (a_2_0 ξ ⊗₃ beamTangentVec r_B ξ)) (beamTangentVec Δu_B ξ) +
          beamCurvature3 r_B a_2_0 ξ • ((beamTangentVec r_B ξ ⊗₃ a_3_0 ξ) +
            2 • (a_3_0 ξ ⊗₃ beamTangentVec r_B ξ)) (beamTangentVec Δu_B ξ) =
        ⟪(√(beamMetricScalar r_B ξ))⁻¹ •
            (beamUnitTangent r_B ξ ×₃ deriv (beamUnitTangent r_B) ξ), beamTangentVec Δu_B ξ⟫ •
            beamTangentVec r_B ξ +
          (2 * ⟪beamTangentVec r_B ξ, beamTangentVec Δu_B ξ⟫) •
            ((√(beamMetricScalar r_B ξ))⁻¹ •
              (beamUnitTangent r_B ξ ×₃ deriv (beamUnitTangent r_B) ξ)) := by
      rw [← hcombo0]
      simp only [add_apply, smul_apply, beamOuterProd_apply, inner_add_left, real_inner_smul_left]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [beamTangentVec_zero_smul,
      show (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)) =
        a_2_0 from rfl,
      show (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s)) =
        a_3_0 from rfl,
      add_assoc (beamChristoffel r_B ξ • _), h1_rhs, beamJacobian_eq_sqrt,
      beamTangentVec_eq_sqrt_smul r_B ξ]
    simp only [beamCross_smul_left, beamCross_sub_left, beamCross_smul_right,
      beamCross_sub_right, beamCross_self, smul_zero, sub_zero, hcross_v1_t']
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      real_inner_smul_left]
    rw [beamMetricScalar_eq_sq_sqrt r_B ξ, Real.sqrt_sq (Real.sqrt_nonneg _)]
    field_simp [hs_ne]
    ring
  · filter_upwards [eventually_beamTangentVec_eps_ne hr hΔu hreg, hd_ev] with ε hε hεd
    have ha1_ε := differentiableAt_beamTangentVec_eps (ε := ε) hr_ev hΔu_ev ha1 hΔu1
    have hcur_ε := isPositivelyOrientedTriad_beamDirector htriad (norm_beamUnitTangent hε)
      hεd (φ ξ + ε • Δφ ξ)
    have hcombo := beamCurvature_combo_eq
      (a_2 := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s)
        (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
      (a_3 := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s)
        (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
      ha1_ε hε hcur_ε
    rw [hcombo, ← beamJacobian_eq_sqrt]

private theorem hasDerivAt_torsion_sr_vec_eps {T r_B Δu_B : ℝ → ℝ³} {ξ : ℝ}
    (hT : DifferentiableAt ℝ T ξ)
    (hr_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B s)
    (hΔu_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ Δu_B s)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hΔu1 : DifferentiableAt ℝ (beamTangentVec Δu_B) ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) (hd : srDenom (T ξ) (beamUnitTangent r_B ξ) ≠ 0) :
    let t := beamUnitTangent r_B ξ
    let t' := deriv (beamUnitTangent r_B) ξ
    let T₀ := T ξ
    let T' := deriv T ξ
    let a := beamMetricScalar r_B ξ
    let t_T := srDenom T₀ t
    let Γ := beamChristoffel r_B ξ
    let t_I := beamNormalProj t
    let Tct := T₀ ×₃ t
    let Tct' := deriv (fun s ↦ T s ×₃ beamUnitTangent r_B s) ξ
    let tdT' := deriv (fun s ↦ ⟪beamUnitTangent r_B s, T s⟫) ξ
    let v₁ := beamTangentVec Δu_B ξ
    let v₂ := deriv (beamTangentVec Δu_B) ξ
    HasDerivAt
      (fun ε : ℝ ↦
        (1 / (√(beamMetricScalar (fun s ↦ r_B s + ε • Δu_B s) ξ) *
            srDenom (T ξ) (beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ))) •
          ((deriv (fun s ↦ ⟪beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s, T s⟫) ξ /
              srDenom (T ξ) (beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ)) •
              (T ξ ×₃ beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ) +
            beamChristoffel (fun s ↦ r_B s + ε • Δu_B s) ξ •
              (T ξ ×₃ beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ) -
            deriv (fun s ↦ T s ×₃ beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) ξ))
      (((1 / (a * t_T)) • (2 • Γ • beamSkewOp T₀ - beamSkewOp T' - 4 • Γ • (Tct ⊗₃ t)) +
          (1 / (a * t_T ^ 2)) • (tdT' • beamSkewOp T₀ +
            (Tct ⊗₃ (T' + (2 + ⟪T₀, t⟫) • t' - (3 * tdT') • t - (2 * Γ) • t_I T₀)) +
            (Tct' ⊗₃ ((2 + ⟪T₀, t⟫) • t + T₀))) -
          ((2 * tdT') / (a * t_T ^ 3)) • (Tct ⊗₃ t_I T₀)) v₁ +
        beamC1Block21 T₀ t a v₂) (0 : ℝ) := by
  have hr := hr_ev.self_of_nhds
  have hΔu := hΔu_ev.self_of_nhds
  have hs_ne : √(beamMetricScalar r_B ξ) ≠ 0 := sqrt_beamMetricScalar_ne_zero hreg
  have ht_ε := hasDerivAt_beamUnitTangent_eps hr hΔu hreg
  have htp_ε := hasDerivAt_deriv_beamUnitTangent_eps hr_ev hΔu_ev ha1 hΔu1 hreg
  have hden_ε := hasDerivAt_srDenom_eps (T ξ) ht_ε
  have hΓ_ε := hasDerivAt_beamChristoffel_eps hr_ev hΔu_ev ha1 hΔu1 hreg
  have hTct_ε := hasDerivAt_beamCross (hasDerivAt_const (0 : ℝ) (T ξ)) ht_ε
  have htdT'_ε := (ht_ε.inner ℝ (hasDerivAt_const (0 : ℝ) (deriv T ξ))).fun_add
    (htp_ε.inner ℝ (hasDerivAt_const (0 : ℝ) (T ξ)))
  have hTct'_ε := (hasDerivAt_beamCross (hasDerivAt_const (0 : ℝ) (deriv T ξ)) ht_ε).fun_add
    (hasDerivAt_beamCross (hasDerivAt_const (0 : ℝ) (T ξ)) htp_ε)
  have hc_ε := hasDerivAt_jac_srDenom_inv_eps (T ξ) hr hΔu hreg hd
  have hN_ε := (((htdT'_ε.fun_div hden_ε (by rw [beamTangentVec_zero_smul]; exact hd)).fun_add
    hΓ_ε).fun_smul hTct_ε).fun_sub hTct'_ε
  refine (hc_ε.fun_smul hN_ε).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · filter_upwards [eventually_beamTangentVec_eps_ne hr hΔu hreg] with ε hε
    let r_ε : ℝ → ℝ³ := fun s ↦ r_B s + ε • Δu_B s
    have ha1_ε : DifferentiableAt ℝ (beamTangentVec r_ε) ξ :=
      differentiableAt_beamTangentVec_eps hr_ev hΔu_ev ha1 hΔu1
    have ht_sp := hasDerivAt_beamUnitTangent_space ha1_ε hε
    have htdT_eq : deriv (fun s ↦ ⟪beamUnitTangent r_ε s, T s⟫) ξ =
        ⟪beamUnitTangent r_ε ξ, deriv T ξ⟫ + ⟪deriv (beamUnitTangent r_ε) ξ, T ξ⟫ :=
      (ht_sp.differentiableAt.hasDerivAt.inner ℝ hT.hasDerivAt).deriv
    have hTct_eq : deriv (fun s ↦ T s ×₃ beamUnitTangent r_ε s) ξ =
        deriv T ξ ×₃ beamUnitTangent r_ε ξ + T ξ ×₃ deriv (beamUnitTangent r_ε) ξ :=
      (hasDerivAt_beamCross hT.hasDerivAt ht_sp.differentiableAt.hasDerivAt).deriv
    dsimp only [r_ε] at htdT_eq hTct_eq
    rw [htdT_eq, hTct_eq, beamJacobian_eq_sqrt, one_div, add_smul]
  · have ht_sp0 := hasDerivAt_beamUnitTangent_space ha1 hreg
    have htdT_eq0 : deriv (fun s ↦ ⟪beamUnitTangent r_B s, T s⟫) ξ =
        ⟪beamUnitTangent r_B ξ, deriv T ξ⟫ + ⟪deriv (beamUnitTangent r_B) ξ, T ξ⟫ :=
      (ht_sp0.differentiableAt.hasDerivAt.inner ℝ hT.hasDerivAt).deriv
    have hTct_eq0 : deriv (fun s ↦ T s ×₃ beamUnitTangent r_B s) ξ =
        deriv T ξ ×₃ beamUnitTangent r_B ξ + T ξ ×₃ deriv (beamUnitTangent r_B) ξ :=
      (hasDerivAt_beamCross hT.hasDerivAt ht_sp0.differentiableAt.hasDerivAt).deriv
    rw [beamTangentVec_zero_smul]
    simp only [zero_add, beamCross_zero_left]
    rw [inner_deriv_beamTangentVec_eps ha1 hreg, inner_beamTangentVec_eq r_B,
      inner_beamTangentVec_eq r_B, beamJacobian_eq_sqrt, beamC1Block21_apply]
    simp only [add_apply, sub_apply, smul_apply, beamOuterProd_apply, beamSkewOp_apply,
      beamNormalProj_apply, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat,
      beamCross_sub_right, beamCross_smul_right,
      inner_add_left, inner_sub_left, inner_sub_right, inner_zero_right,
      real_inner_smul_left, real_inner_smul_right, srDenom_def]
    rw [htdT_eq0, hTct_eq0]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [beamMetricScalar_eq_sq_sqrt r_B ξ, Real.sqrt_sq (Real.sqrt_nonneg _),
      real_inner_comm (beamUnitTangent r_B ξ) (T ξ),
      real_inner_comm (beamTangentVec Δu_B ξ) (T ξ),
      real_inner_comm (deriv (beamTangentVec Δu_B) ξ) (T ξ),
      real_inner_comm (beamTangentVec Δu_B ξ) (deriv T ξ)]
    have hd' := one_add_inner_unitTangent_ne_zero hd
    field_simp [hs_ne, hd']
    ring

/-- Consistent directional derivative of `beamTorsionVariation` along
`(r_B + ε • Δu_B, φ + ε • Δφ)` at `ε = 0`, matching `deltaBeamTorsion`. -/
theorem hasDerivAt_beamTorsionVariation
    {A_2 A_3 T r_B δu_B Δu_B : ℝ → ℝ³} {φ δφ Δφ : ℝ → ℝ} {ξ : ℝ}
    (htriad : IsPositivelyOrientedTriad (T ξ) (A_2 ξ) (A_3 ξ))
    (hT_d : DifferentiableAt ℝ T ξ)
    (hr_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B s)
    (hΔu_ev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ Δu_B s)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B) ξ)
    (hΔu1 : DifferentiableAt ℝ (beamTangentVec Δu_B) ξ)
    (hreg : beamTangentVec r_B ξ ≠ 0) (hd : srDenom (T ξ) (beamUnitTangent r_B ξ) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦ beamTorsionVariation T (fun s ↦ r_B s + ε • Δu_B s)
        (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s)
          (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
        (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s)
          (beamUnitTangent (fun u ↦ r_B u + ε • Δu_B u) s) (φ s + ε • Δφ s))
        δu_B δφ ξ)
      (deltaBeamTorsion T r_B
        (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
        (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T s) (beamUnitTangent r_B s) (φ s))
        δu_B Δu_B ξ) (0 : ℝ) := by
  have hr := hr_ev.self_of_nhds
  have hΔu := hΔu_ev.self_of_nhds
  have hs_ne : √(beamMetricScalar r_B ξ) ≠ 0 := sqrt_beamMetricScalar_ne_zero hreg
  have ht_ε := hasDerivAt_beamUnitTangent_eps hr hΔu hreg
  have hTct_ε := hasDerivAt_beamCross (hasDerivAt_const (0 : ℝ) (T ξ)) ht_ε
  have hc_ε := hasDerivAt_jac_srDenom_inv_eps (T ξ) hr hΔu hreg hd
  have hsr_vec := hasDerivAt_torsion_sr_vec_eps hT_d hr_ev hΔu_ev ha1 hΔu1 hreg hd
  have hcombo_vec := hasDerivAt_torsion_combo_eps (φ := φ) (Δφ := Δφ) htriad hr_ev hΔu_ev
    ha1 hΔu1 hreg hd
  have h21_vec : HasDerivAt
      (fun ε : ℝ ↦ -((beamJacobian (fun s ↦ r_B s + ε • Δu_B s) ξ *
        srDenom (T ξ) (beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ))⁻¹ •
          (T ξ ×₃ beamUnitTangent (fun s ↦ r_B s + ε • Δu_B s) ξ)))
      (beamC1Block21 (T ξ) (beamUnitTangent r_B ξ) (beamMetricScalar r_B ξ)
        (beamTangentVec Δu_B ξ)) (0 : ℝ) := by
    refine ((hc_ε.fun_smul hTct_ε).fun_neg).congr_deriv ?_
    rw [beamTangentVec_zero_smul]
    simp only [zero_add, beamCross_zero_left]
    rw [beamC1Block21_apply, beamNormalProj_apply, beamJacobian_eq_sqrt]
    simp only [beamCross_sub_right, beamCross_smul_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, srDenom_def]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    rw [beamMetricScalar_eq_sq_sqrt r_B ξ, Real.sqrt_sq (Real.sqrt_nonneg _),
      real_inner_comm (beamUnitTangent r_B ξ) (T ξ),
      real_inner_comm (beamTangentVec Δu_B ξ) (T ξ)]
    field_simp [hs_ne, one_add_inner_unitTangent_ne_zero hd]
    ring
  have hpart1 := ((hsr_vec.fun_add hcombo_vec).inner ℝ
    (hasDerivAt_const (0 : ℝ) (beamTangentVec δu_B ξ)))
  have hpart2 := h21_vec.inner ℝ (hasDerivAt_const (0 : ℝ) (deriv (beamTangentVec δu_B) ξ))
  have hfull := (((hasDerivAt_const (0 : ℝ) (deriv δφ ξ)).fun_add hpart1).fun_add hpart2)
  refine hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_) |>.congr_deriv ?_
  · rw [beamTorsionVariation_def]
    dsimp only
    rw [beamJacobian_eq_sqrt, one_div]
    simp only [inner_add_left, inner_neg_left, real_inner_smul_left]
    ring
  · rw [beamTangentVec_zero_smul]
    simp only [zero_add, inner_zero_right]
    rw [deltaBeamTorsion_def,
      real_inner_comm (beamC1Block11 _ _ _ _ _ _) (beamTangentVec δu_B ξ),
      real_inner_comm (beamC1Block21 _ _ _ _) (deriv (beamTangentVec δu_B) ξ),
      real_inner_comm (beamC1Block12 _ _ _ _) (beamTangentVec δu_B ξ),
      beamC1Block11_apply, beamC1Block12_apply]
    simp only [add_apply, sub_apply, smul_apply, beamSkewOp_apply, inner_add_left, inner_sub_left]
    ring

end Papers.arxiv_2602_24076
end
