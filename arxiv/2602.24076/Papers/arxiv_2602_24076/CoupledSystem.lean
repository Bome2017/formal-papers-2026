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

public import Papers.arxiv_2602_24076.CoarseGraining
public import Papers.arxiv_2602_24076.SphericalPotentials
public import Papers.arxiv_2602_24076.ShellLinearization
public import Papers.arxiv_2602_24076.BeamTangentStiffness
public import Papers.arxiv_2602_24076.BeamPointMoment
public import Papers.arxiv_2602_24076.SBSLinearizationRF1

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coupled Beam–Shell Variational System, Linearization, and Curved Non-Vacuity Witness

This module assembles the full coupled Bernoulli–Euler beam, Kirchhoff–Love shell, external
point-moment, and surrogate beam-shell (SBS) van der Waals variational system from Borković,
Gfrerer, and Sauer (`arXiv:2602.24076v1`, Section 2.3 Eq. `\label{eq: poten}`, Section 5.2,
and Appendices A–E), proved under standard Lean axioms. All public definitions and theorems live
inside `namespace Papers.arxiv_2602_24076`.

## Main declarations

* `Papers.arxiv_2602_24076.shellStrainEnergy`,
  `Papers.arxiv_2602_24076.sbsInteractionEnergy`,
  `Papers.arxiv_2602_24076.sbsInteractionEnergy_RF2`,
  `Papers.arxiv_2602_24076.coupledTotalPotentialEnergy`, and
  `Papers.arxiv_2602_24076.coupledTotalPotentialEnergy_RF2`: total potential energy
  $\Pi_{\mathrm{tot}} = \Pi_{\mathrm{B,str}} + \Pi_{\mathrm{S,str}} - \Pi_{\mathrm{ext}} +
  \Pi_{\mathrm{B\text{-}S}}$ instantiating `totalPotentialEnergy` on concrete beam and shell
  configuration spaces.
* `Papers.arxiv_2602_24076.coupledVirtualWork_FF`,
  `Papers.arxiv_2602_24076.coupledVirtualWork_RF1`,
  `Papers.arxiv_2602_24076.coupledVirtualWork_RF2`,
  `Papers.arxiv_2602_24076.coupledVirtualWork_FF_eq_RF1_of_orthogonal`,
  `Papers.arxiv_2602_24076.coupledVirtualWork_RF1_eq_RF2_of_orthogonal`,
  `Papers.arxiv_2602_24076.hasDerivAt_coupledEnergyDensity_FF`, and
  `Papers.arxiv_2602_24076.hasDerivAt_coupledEnergyDensity_RF2`: integrated coupled virtual
  work functionals across FF/RF1/RF2, equivalence under perpendicular beam-normal alignment, and
  pointwise first-variation derivations.
* `Papers.arxiv_2602_24076.coupledTangentStiffnessIntegrand_RF2`,
  `Papers.arxiv_2602_24076.coupledTangentStiffnessIntegrand_RF1`,
  `Papers.arxiv_2602_24076.coupledTangentStiffness_RF2`,
  `Papers.arxiv_2602_24076.coupledTangentStiffness_RF1`,
  `Papers.arxiv_2602_24076.coupledTangentStiffness_RF2_symm_of_zeroMoment`,
  `Papers.arxiv_2602_24076.hasDerivAt_coupledVirtualWorkIntegrand_RF2`,
  `Papers.arxiv_2602_24076.hasDerivAt_coupledVirtualWorkIntegrand_RF1`,
  `Papers.arxiv_2602_24076.coupledTangentStiffness_RF2_eq_sum_derivs`,
  `Papers.arxiv_2602_24076.coupledTangentStiffness_RF1_eq_sum_derivs`, and
  `Papers.arxiv_2602_24076.coupledTangentStiffnessIntegrand_RF1_not_symm`: consistent
  linearization of the coupled RF2 and RF1 weak forms, exact `(δ, Δ)` symmetry of zero-moment
  RF2, and non-symmetry of zero-moment RF1 for the analytical `diskPlateLaw6` potential.
* `Papers.arxiv_2602_24076.coupledSystem_curvedShell_curvedBeam_nonvacuous`: joint `C^∞`
  non-degenerate witness featuring a curved Kirchhoff–Love shell, a curved 3D Bernoulli–Euler
  beam with nonzero axial/bending strain and twist rate, invertible shift tensor, strict tilt,
  and positive non-contact `diskPlateLaw6` interaction.

## Source correspondence

* `beamshell03.tex`, Section 2.3: `coupledTotalPotentialEnergy`,
  `coupledVirtualWork_FF`, `coupledVirtualWork_RF1`, `coupledVirtualWork_RF2`,
  `hasDerivAt_coupledEnergyDensity_FF`, `hasDerivAt_coupledEnergyDensity_RF2`.
* `beamshell03.tex`, Section 5.2 and Appendices A–E: `coupledTangentStiffness_RF2`,
  `coupledTangentStiffness_RF1`, `coupledTangentStiffness_RF2_symm_of_zeroMoment`,
  `coupledTangentStiffness_RF2_eq_sum_derivs`, `coupledTangentStiffness_RF1_eq_sum_derivs`,
  `coupledTangentStiffnessIntegrand_RF1_not_symm`.

## Formalization Notes

None in the coupled system assembly beyond the component-level errata documented in the upstream
modules.
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory ParametricSurface Real Set WithLp
open scoped ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2602_24076

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private vector, calculus, and zero-moment helpers -/

private theorem ext_ofLp3 {u v : ℝ³} (h : ∀ i : Fin 3, u.ofLp i = v.ofLp i) : u = v := by
  ext i; exact h i

private theorem inner_single3 (i j : Fin 3) :
    ⟪(EuclideanSpace.single i (1 : ℝ) : ℝ³), EuclideanSpace.single j (1 : ℝ)⟫ =
      if i = j then 1 else 0 := by
  rw [EuclideanSpace.inner_single_left]
  simp only [PiLp.single_apply, starRingEnd_apply, star_one, one_mul]

private theorem inner_single3_self (i : Fin 3) :
    ⟪(EuclideanSpace.single i (1 : ℝ) : ℝ³), EuclideanSpace.single i (1 : ℝ)⟫ = 1 := by
  rw [inner_single3, ite_eq_left_iff]; exact fun h ↦ absurd rfl h

private theorem inner_single3_ne {i j : Fin 3} (hij : i ≠ j) :
    ⟪(EuclideanSpace.single i (1 : ℝ) : ℝ³), EuclideanSpace.single j (1 : ℝ)⟫ = 0 := by
  rw [inner_single3, ite_eq_right_iff]; exact fun h ↦ absurd h hij

private theorem norm_single3 (i : Fin 3) :
    ‖(EuclideanSpace.single i (1 : ℝ) : ℝ³)‖ = 1 := by
  simp

private theorem deltaBeamPointMomentVirtualWork_zero_moment
    (T : ℝ³) (r_B δu_B Δu_B : ℝ → ℝ³) (δφ ξ_c : ℝ) :
    deltaBeamPointMomentVirtualWork 0 T r_B δu_B Δu_B δφ ξ_c = 0 := by
  simp only [deltaBeamPointMomentVirtualWork_apply, beamPointMomentL1_apply,
    beamPointMomentL2_apply, beamPointMomentL3_apply, beamCross_zero_left, inner_zero_left,
    zero_smul, sub_zero, smul_zero, inner_zero_right, mul_zero, add_zero]

private theorem hasFDerivAt_projSq2 (L : ℝ² →L[ℝ] ℝ) (θ : ℝ²) :
    HasFDerivAt (fun q : ℝ² ↦ L q ^ 2) ((2 * L θ) • L) θ := by
  refine ((hasFDerivAt_pow (x := L θ) 2).comp θ L.hasFDerivAt).congr_fderiv ?_
  ext v; simp

private theorem fderiv_const_add_smul_clm (c₀ v : ℝ³) (a : ℝ) (L : ℝ² →L[ℝ] ℝ) (q : ℝ²) :
    fderiv ℝ (fun x : ℝ² ↦ c₀ + (a * L x) • v) q = (a • L).smulRight v := by
  have hL : HasFDerivAt (fun x : ℝ² ↦ L x) L q := L.hasFDerivAt
  exact (((hL.const_mul a).smul_const v).const_add c₀).fderiv

private theorem hasDerivAt_coupledBeamDensity (E μ_B : ℝ) (A_B : Set ℝ²)
    {R_B A_2 A_3 r_B0 δu_B : ℝ → ℝ³} {φ δφ : ℝ → ℝ} {ξ : ℝ}
    (hA2 : DifferentiableAt ℝ A_2 ξ) (hA3 : DifferentiableAt ℝ A_3 ξ)
    (hT : DifferentiableAt ℝ (beamUnitTangent R_B) ξ)
    (htriad : ∀ᶠ s in 𝓝 ξ, IsPositivelyOrientedTriad (beamUnitTangent R_B s) (A_2 s) (A_3 s))
    (hr_Bev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B0 s)
    (hδu_Bev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ δu_B s)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B0) ξ)
    (hδu1 : DifferentiableAt ℝ (beamTangentVec δu_B) ξ)
    (hφ : DifferentiableAt ℝ φ ξ) (hδφ : DifferentiableAt ℝ δφ ξ)
    (hregB : beamTangentVec r_B0 ξ ≠ 0)
    (hd_sr : srDenom (beamUnitTangent R_B ξ) (beamUnitTangent r_B0 ξ) ≠ 0) :
    let d2 (r : ℝ → ℝ³) (ψ : ℝ → ℝ) (s : ℝ) :=
      beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s) (beamUnitTangent r s) (ψ s)
    let d3 (r : ℝ → ℝ³) (ψ : ℝ → ℝ) (s : ℝ) :=
      beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s) (beamUnitTangent r s) (ψ s)
    HasDerivAt
      (fun ε : ℝ ↦
        let r_Bε := fun s ↦ r_B0 s + ε • δu_B s
        let φε := fun s ↦ φ s + ε • δφ s
        beamStrainEnergyDensity E μ_B A_B (beamMetricScalar R_B ξ) (beamJacobian R_B ξ)
          (beamAxialStrain R_B r_Bε ξ)
          (beamTorsionalStrain (beamTorsion A_2 A_3 ξ)
            (beamTorsion (d2 r_Bε φε) (d3 r_Bε φε) ξ))
          (beamBendingStrain2 R_B A_3 r_Bε (d3 r_Bε φε) ξ)
          (beamBendingStrain3 R_B A_2 r_Bε (d2 r_Bε φε) ξ))
      (beamVirtualWorkIntegrand E μ_B A_B (beamMetricScalar R_B ξ) (beamJacobian R_B ξ)
        (beamAxialStrain R_B r_B0 ξ)
        (beamTorsionalStrain (beamTorsion A_2 A_3 ξ)
          (beamTorsion (d2 r_B0 φ) (d3 r_B0 φ) ξ))
        (beamBendingStrain2 R_B A_3 r_B0 (d3 r_B0 φ) ξ)
        (beamBendingStrain3 R_B A_2 r_B0 (d2 r_B0 φ) ξ)
        (beamAxialStrainVariation r_B0 δu_B ξ)
        (beamTorsionVariation (beamUnitTangent R_B) r_B0 (d2 r_B0 φ) (d3 r_B0 φ) δu_B δφ ξ)
        (beamBendingStrain2Variation (beamUnitTangent R_B ξ) r_B0
          (d2 r_B0 φ) (d3 r_B0 φ) δu_B (δφ ξ) ξ)
        (beamBendingStrain3Variation (beamUnitTangent R_B ξ) r_B0
          (d2 r_B0 φ) (d3 r_B0 φ) δu_B (δφ ξ) ξ)) (0 : ℝ) := by
  have hε := hasDerivAt_beamAxialStrain (R_B := R_B) hr_Bev.self_of_nhds hδu_Bev.self_of_nhds
  have hκ₁ := hasDerivAt_beamTorsion hA2 hA3 hT htriad hr_Bev hδu_Bev ha1 hδu1 hφ hδφ hregB hd_sr
  have hκ₂ := hasDerivAt_beamBendingStrain2 (R_B := R_B) (φ := φ) (δφ := δφ)
    htriad.self_of_nhds hr_Bev hδu_Bev ha1 hδu1 hregB hd_sr
  have hκ₃ := hasDerivAt_beamBendingStrain3 (R_B := R_B) (φ := φ) (δφ := δφ)
    htriad.self_of_nhds hr_Bev hδu_Bev ha1 hδu1 hregB hd_sr
  have hbeam_raw := hasDerivAt_beamStrainEnergyDensity E μ_B A_B
    (beamMetricScalar R_B ξ) (beamJacobian R_B ξ) hε hκ₁ hκ₂ hκ₃
  simpa only [zero_smul, add_zero] using hbeam_raw

/-! ### Section 1: Coupled total potential energy and first variation -/

/-- Integrated Kirchhoff–Love shell elastic strain energy over parametric midsurface domain
`A_S ⊆ ℝ²`: `Π_{S,str} = ∫_{A_S} W_S(E, K) J_S dA`. -/
def shellStrainEnergy (h μ ν : ℝ) (A_S : Set ℝ²) (R_S r_S : ℝ² → ℝ³) : ℝ :=
  ∫ θ in A_S,
    shellStrainEnergyDensity h (shellConstitutiveTensor μ ν (invFirstFundForm R_S θ)) R_S r_S θ

theorem shellStrainEnergy_def (h μ ν : ℝ) (A_S : Set ℝ²) (R_S r_S : ℝ² → ℝ³) :
    shellStrainEnergy h μ ν A_S R_S r_S =
      ∫ θ in A_S,
        shellStrainEnergyDensity h (shellConstitutiveTensor μ ν (invFirstFundForm R_S θ))
          R_S r_S θ := by rfl

@[simp, grind =]
theorem shellStrainEnergy_apply (h μ ν : ℝ) (A_S : Set ℝ²) (R_S r_S : ℝ² → ℝ³) :
    shellStrainEnergy h μ ν A_S R_S r_S =
      ∫ θ in A_S,
        shellStrainEnergyDensity h (shellConstitutiveTensor μ ν (invFirstFundForm R_S θ))
          R_S r_S θ := by rfl

/-- Integrated 1D surrogate beam-shell (SBS) interaction energy along `L_B ⊆ ℝ` for a two-argument
potential `φ(d, cos α)`: `Π_{B-S} = ∫_{L_B} φ(d(ξ), cos α(ξ)) J_B(ξ) dξ`. -/
def sbsInteractionEnergy (L_B : Set ℝ) (R_B : ℝ → ℝ³) (φ : ℝ × ℝ → ℝ)
    (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) : ℝ :=
  ∫ ξ in L_B,
    φ (sbsDistance r_B r_S ξ (θ_cp ξ),
      sbsCosAngle (beamUnitTangent r_B ξ) (sbsNormal r_B r_S ξ (θ_cp ξ))) *
      beamJacobian R_B ξ

theorem sbsInteractionEnergy_def (L_B : Set ℝ) (R_B : ℝ → ℝ³) (φ : ℝ × ℝ → ℝ)
    (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) :
    sbsInteractionEnergy L_B R_B φ r_B r_S θ_cp =
      ∫ ξ in L_B,
        φ (sbsDistance r_B r_S ξ (θ_cp ξ),
          sbsCosAngle (beamUnitTangent r_B ξ) (sbsNormal r_B r_S ξ (θ_cp ξ))) *
          beamJacobian R_B ξ := by rfl

/-- Integrated 1D SBS interaction energy for a distance-only RF2 potential `φ_RF2(d)`:
`Π_{B-S,RF2} = ∫_{L_B} φ_RF2(d(ξ)) J_B(ξ) dξ`. -/
def sbsInteractionEnergy_RF2 (L_B : Set ℝ) (R_B : ℝ → ℝ³) (φ_RF2 : ℝ → ℝ)
    (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) : ℝ :=
  ∫ ξ in L_B, φ_RF2 (sbsDistance r_B r_S ξ (θ_cp ξ)) * beamJacobian R_B ξ

theorem sbsInteractionEnergy_RF2_def (L_B : Set ℝ) (R_B : ℝ → ℝ³) (φ_RF2 : ℝ → ℝ)
    (r_B : ℝ → ℝ³) (r_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) :
    sbsInteractionEnergy_RF2 L_B R_B φ_RF2 r_B r_S θ_cp =
      ∫ ξ in L_B, φ_RF2 (sbsDistance r_B r_S ξ (θ_cp ξ)) * beamJacobian R_B ξ := by rfl

/-- Total potential energy `Π_tot = Π_{B,str} + Π_{S,str} - Π_ext + Π_{B-S}` assembling the
Bernoulli–Euler beam, Kirchhoff–Love shell, external potential, and SBS interaction energy via
`totalPotentialEnergy`. -/
def coupledTotalPotentialEnergy (E μ_B h_S μ_S ν_S : ℝ)
    (L_B : Set ℝ) (A_B : Set ℝ²) (A_S : Set ℝ²)
    (R_B A_2 A_3 : ℝ → ℝ³) (R_S : ℝ² → ℝ³) (φ_SBS : ℝ × ℝ → ℝ)
    (PiB_ext : (ℝ → ℝ³) × (ℝ → ℝ) → ℝ) (PiS_ext : (ℝ² → ℝ³) → ℝ)
    (r_B : ℝ → ℝ³) (φ : ℝ → ℝ) (r_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) : ℝ :=
  totalPotentialEnergy
    (fun qB : (ℝ → ℝ³) × (ℝ → ℝ) ↦
      beamStrainEnergy E μ_B L_B A_B R_B A_2 A_3 qB.1
        (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
          (beamUnitTangent qB.1 s) (qB.2 s))
        (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
          (beamUnitTangent qB.1 s) (qB.2 s)))
    (fun qS : ℝ² → ℝ³ ↦ shellStrainEnergy h_S μ_S ν_S A_S R_S qS)
    PiB_ext PiS_ext
    (fun q : ((ℝ → ℝ³) × (ℝ → ℝ)) × (ℝ² → ℝ³) ↦
      sbsInteractionEnergy L_B R_B φ_SBS q.1.1 q.2 θ_cp)
    ((r_B, φ), r_S)

theorem coupledTotalPotentialEnergy_def (E μ_B h_S μ_S ν_S : ℝ)
    (L_B : Set ℝ) (A_B : Set ℝ²) (A_S : Set ℝ²)
    (R_B A_2 A_3 : ℝ → ℝ³) (R_S : ℝ² → ℝ³) (φ_SBS : ℝ × ℝ → ℝ)
    (PiB_ext : (ℝ → ℝ³) × (ℝ → ℝ) → ℝ) (PiS_ext : (ℝ² → ℝ³) → ℝ)
    (r_B : ℝ → ℝ³) (φ : ℝ → ℝ) (r_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) :
    coupledTotalPotentialEnergy E μ_B h_S μ_S ν_S L_B A_B A_S R_B A_2 A_3 R_S φ_SBS
        PiB_ext PiS_ext r_B φ r_S θ_cp =
      totalPotentialEnergy
        (fun qB : (ℝ → ℝ³) × (ℝ → ℝ) ↦
          beamStrainEnergy E μ_B L_B A_B R_B A_2 A_3 qB.1
            (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent qB.1 s) (qB.2 s))
            (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent qB.1 s) (qB.2 s)))
        (fun qS : ℝ² → ℝ³ ↦ shellStrainEnergy h_S μ_S ν_S A_S R_S qS)
        PiB_ext PiS_ext
        (fun q : ((ℝ → ℝ³) × (ℝ → ℝ)) × (ℝ² → ℝ³) ↦
          sbsInteractionEnergy L_B R_B φ_SBS q.1.1 q.2 θ_cp)
        ((r_B, φ), r_S) := by rfl

@[simp, grind =]
theorem coupledTotalPotentialEnergy_apply (E μ_B h_S μ_S ν_S : ℝ)
    (L_B : Set ℝ) (A_B : Set ℝ²) (A_S : Set ℝ²)
    (R_B A_2 A_3 : ℝ → ℝ³) (R_S : ℝ² → ℝ³) (φ_SBS : ℝ × ℝ → ℝ)
    (PiB_ext : (ℝ → ℝ³) × (ℝ → ℝ) → ℝ) (PiS_ext : (ℝ² → ℝ³) → ℝ)
    (r_B : ℝ → ℝ³) (φ : ℝ → ℝ) (r_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) :
    coupledTotalPotentialEnergy E μ_B h_S μ_S ν_S L_B A_B A_S R_B A_2 A_3 R_S φ_SBS
        PiB_ext PiS_ext r_B φ r_S θ_cp =
      (beamStrainEnergy E μ_B L_B A_B R_B A_2 A_3 r_B
          (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
            (beamUnitTangent r_B s) (φ s))
          (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
            (beamUnitTangent r_B s) (φ s)) +
        shellStrainEnergy h_S μ_S ν_S A_S R_S r_S) -
      (PiB_ext (r_B, φ) + PiS_ext r_S) +
      sbsInteractionEnergy L_B R_B φ_SBS r_B r_S θ_cp := by
  rw [coupledTotalPotentialEnergy_def, totalPotentialEnergy_apply]

/-- Total potential energy for the reduced RF2 potential `φ_RF2(d)`. -/
def coupledTotalPotentialEnergy_RF2 (E μ_B h_S μ_S ν_S : ℝ)
    (L_B : Set ℝ) (A_B : Set ℝ²) (A_S : Set ℝ²)
    (R_B A_2 A_3 : ℝ → ℝ³) (R_S : ℝ² → ℝ³) (φ_RF2 : ℝ → ℝ)
    (PiB_ext : (ℝ → ℝ³) × (ℝ → ℝ) → ℝ) (PiS_ext : (ℝ² → ℝ³) → ℝ)
    (r_B : ℝ → ℝ³) (φ : ℝ → ℝ) (r_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) : ℝ :=
  totalPotentialEnergy
    (fun qB : (ℝ → ℝ³) × (ℝ → ℝ) ↦
      beamStrainEnergy E μ_B L_B A_B R_B A_2 A_3 qB.1
        (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
          (beamUnitTangent qB.1 s) (qB.2 s))
        (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
          (beamUnitTangent qB.1 s) (qB.2 s)))
    (fun qS : ℝ² → ℝ³ ↦ shellStrainEnergy h_S μ_S ν_S A_S R_S qS)
    PiB_ext PiS_ext
    (fun q : ((ℝ → ℝ³) × (ℝ → ℝ)) × (ℝ² → ℝ³) ↦
      sbsInteractionEnergy_RF2 L_B R_B φ_RF2 q.1.1 q.2 θ_cp)
    ((r_B, φ), r_S)

theorem coupledTotalPotentialEnergy_RF2_def (E μ_B h_S μ_S ν_S : ℝ)
    (L_B : Set ℝ) (A_B : Set ℝ²) (A_S : Set ℝ²)
    (R_B A_2 A_3 : ℝ → ℝ³) (R_S : ℝ² → ℝ³) (φ_RF2 : ℝ → ℝ)
    (PiB_ext : (ℝ → ℝ³) × (ℝ → ℝ) → ℝ) (PiS_ext : (ℝ² → ℝ³) → ℝ)
    (r_B : ℝ → ℝ³) (φ : ℝ → ℝ) (r_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) :
    coupledTotalPotentialEnergy_RF2 E μ_B h_S μ_S ν_S L_B A_B A_S R_B A_2 A_3 R_S φ_RF2
        PiB_ext PiS_ext r_B φ r_S θ_cp =
      totalPotentialEnergy
        (fun qB : (ℝ → ℝ³) × (ℝ → ℝ) ↦
          beamStrainEnergy E μ_B L_B A_B R_B A_2 A_3 qB.1
            (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent qB.1 s) (qB.2 s))
            (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
              (beamUnitTangent qB.1 s) (qB.2 s)))
        (fun qS : ℝ² → ℝ³ ↦ shellStrainEnergy h_S μ_S ν_S A_S R_S qS)
        PiB_ext PiS_ext
        (fun q : ((ℝ → ℝ³) × (ℝ → ℝ)) × (ℝ² → ℝ³) ↦
          sbsInteractionEnergy_RF2 L_B R_B φ_RF2 q.1.1 q.2 θ_cp)
        ((r_B, φ), r_S) := by rfl

@[simp, grind =]
theorem coupledTotalPotentialEnergy_RF2_apply (E μ_B h_S μ_S ν_S : ℝ)
    (L_B : Set ℝ) (A_B : Set ℝ²) (A_S : Set ℝ²)
    (R_B A_2 A_3 : ℝ → ℝ³) (R_S : ℝ² → ℝ³) (φ_RF2 : ℝ → ℝ)
    (PiB_ext : (ℝ → ℝ³) × (ℝ → ℝ) → ℝ) (PiS_ext : (ℝ² → ℝ³) → ℝ)
    (r_B : ℝ → ℝ³) (φ : ℝ → ℝ) (r_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) :
    coupledTotalPotentialEnergy_RF2 E μ_B h_S μ_S ν_S L_B A_B A_S R_B A_2 A_3 R_S φ_RF2
        PiB_ext PiS_ext r_B φ r_S θ_cp =
      (beamStrainEnergy E μ_B L_B A_B R_B A_2 A_3 r_B
          (fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
            (beamUnitTangent r_B s) (φ s))
          (fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
            (beamUnitTangent r_B s) (φ s)) +
        shellStrainEnergy h_S μ_S ν_S A_S R_S r_S) -
      (PiB_ext (r_B, φ) + PiS_ext r_S) +
      sbsInteractionEnergy_RF2 L_B R_B φ_RF2 r_B r_S θ_cp := by
  rw [coupledTotalPotentialEnergy_RF2_def, totalPotentialEnergy_apply]

/-- Integrated coupled weak-form virtual work for the full (FF) SBS formulation with external
point moment `M` applied at `ξ_c`: `δΠ_{B,str} + δΠ_{S,str} - δΠ_{ext,M} + δΠ_{B-S,FF}`. -/
def coupledVirtualWork_FF (E μ_B h_S μ_S ν_S : ℝ)
    (L_B : Set ℝ) (A_B : Set ℝ²) (A_S : Set ℝ²)
    (R_B A_2 A_3 : ℝ → ℝ³) (R_S : ℝ² → ℝ³)
    (M : ℝ³) (ξ_c : ℝ) (φ_SBS φ_c_red : ℝ × ℝ → ℝ)
    (r_B δu_B : ℝ → ℝ³) (φ δφ : ℝ → ℝ) (r_S δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) : ℝ :=
  beamVirtualWork E μ_B L_B A_B R_B A_2 A_3 r_B δu_B φ δφ +
    shellVirtualWork h_S μ_S ν_S A_S R_S r_S δu_S -
    beamPointMomentVirtualWork M (beamUnitTangent R_B ξ_c) r_B δu_B (δφ ξ_c) ξ_c +
    sbsVirtualWork_FF L_B R_B φ_SBS φ_c_red r_B δu_B r_S δu_S θ_cp

theorem coupledVirtualWork_FF_def (E μ_B h_S μ_S ν_S : ℝ)
    (L_B : Set ℝ) (A_B : Set ℝ²) (A_S : Set ℝ²)
    (R_B A_2 A_3 : ℝ → ℝ³) (R_S : ℝ² → ℝ³)
    (M : ℝ³) (ξ_c : ℝ) (φ_SBS φ_c_red : ℝ × ℝ → ℝ)
    (r_B δu_B : ℝ → ℝ³) (φ δφ : ℝ → ℝ) (r_S δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) :
    coupledVirtualWork_FF E μ_B h_S μ_S ν_S L_B A_B A_S R_B A_2 A_3 R_S M ξ_c φ_SBS φ_c_red
        r_B δu_B φ δφ r_S δu_S θ_cp =
      beamVirtualWork E μ_B L_B A_B R_B A_2 A_3 r_B δu_B φ δφ +
        shellVirtualWork h_S μ_S ν_S A_S R_S r_S δu_S -
        beamPointMomentVirtualWork M (beamUnitTangent R_B ξ_c) r_B δu_B (δφ ξ_c) ξ_c +
        sbsVirtualWork_FF L_B R_B φ_SBS φ_c_red r_B δu_B r_S δu_S θ_cp := by rfl

/-- Integrated coupled weak-form virtual work for the first reduced (RF1) SBS formulation. -/
def coupledVirtualWork_RF1 (E μ_B h_S μ_S ν_S : ℝ)
    (L_B : Set ℝ) (A_B : Set ℝ²) (A_S : Set ℝ²)
    (R_B A_2 A_3 : ℝ → ℝ³) (R_S : ℝ² → ℝ³)
    (M : ℝ³) (ξ_c : ℝ) (φ_SBS : ℝ × ℝ → ℝ)
    (r_B δu_B : ℝ → ℝ³) (φ δφ : ℝ → ℝ) (r_S δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) : ℝ :=
  beamVirtualWork E μ_B L_B A_B R_B A_2 A_3 r_B δu_B φ δφ +
    shellVirtualWork h_S μ_S ν_S A_S R_S r_S δu_S -
    beamPointMomentVirtualWork M (beamUnitTangent R_B ξ_c) r_B δu_B (δφ ξ_c) ξ_c +
    sbsVirtualWork_RF1 L_B R_B φ_SBS r_B δu_B r_S δu_S θ_cp

theorem coupledVirtualWork_RF1_def (E μ_B h_S μ_S ν_S : ℝ)
    (L_B : Set ℝ) (A_B : Set ℝ²) (A_S : Set ℝ²)
    (R_B A_2 A_3 : ℝ → ℝ³) (R_S : ℝ² → ℝ³)
    (M : ℝ³) (ξ_c : ℝ) (φ_SBS : ℝ × ℝ → ℝ)
    (r_B δu_B : ℝ → ℝ³) (φ δφ : ℝ → ℝ) (r_S δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) :
    coupledVirtualWork_RF1 E μ_B h_S μ_S ν_S L_B A_B A_S R_B A_2 A_3 R_S M ξ_c φ_SBS
        r_B δu_B φ δφ r_S δu_S θ_cp =
      beamVirtualWork E μ_B L_B A_B R_B A_2 A_3 r_B δu_B φ δφ +
        shellVirtualWork h_S μ_S ν_S A_S R_S r_S δu_S -
        beamPointMomentVirtualWork M (beamUnitTangent R_B ξ_c) r_B δu_B (δφ ξ_c) ξ_c +
        sbsVirtualWork_RF1 L_B R_B φ_SBS r_B δu_B r_S δu_S θ_cp := by rfl

/-- Integrated coupled weak-form virtual work for the second reduced (RF2) SBS formulation. -/
def coupledVirtualWork_RF2 (E μ_B h_S μ_S ν_S : ℝ)
    (L_B : Set ℝ) (A_B : Set ℝ²) (A_S : Set ℝ²)
    (R_B A_2 A_3 : ℝ → ℝ³) (R_S : ℝ² → ℝ³)
    (M : ℝ³) (ξ_c : ℝ) (φ_RF2 : ℝ → ℝ)
    (r_B δu_B : ℝ → ℝ³) (φ δφ : ℝ → ℝ) (r_S δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) : ℝ :=
  beamVirtualWork E μ_B L_B A_B R_B A_2 A_3 r_B δu_B φ δφ +
    shellVirtualWork h_S μ_S ν_S A_S R_S r_S δu_S -
    beamPointMomentVirtualWork M (beamUnitTangent R_B ξ_c) r_B δu_B (δφ ξ_c) ξ_c +
    sbsVirtualWork_RF2 L_B R_B φ_RF2 r_B δu_B r_S δu_S θ_cp

theorem coupledVirtualWork_RF2_def (E μ_B h_S μ_S ν_S : ℝ)
    (L_B : Set ℝ) (A_B : Set ℝ²) (A_S : Set ℝ²)
    (R_B A_2 A_3 : ℝ → ℝ³) (R_S : ℝ² → ℝ³)
    (M : ℝ³) (ξ_c : ℝ) (φ_RF2 : ℝ → ℝ)
    (r_B δu_B : ℝ → ℝ³) (φ δφ : ℝ → ℝ) (r_S δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) :
    coupledVirtualWork_RF2 E μ_B h_S μ_S ν_S L_B A_B A_S R_B A_2 A_3 R_S M ξ_c φ_RF2
        r_B δu_B φ δφ r_S δu_S θ_cp =
      beamVirtualWork E μ_B L_B A_B R_B A_2 A_3 r_B δu_B φ δφ +
        shellVirtualWork h_S μ_S ν_S A_S R_S r_S δu_S -
        beamPointMomentVirtualWork M (beamUnitTangent R_B ξ_c) r_B δu_B (δφ ξ_c) ξ_c +
        sbsVirtualWork_RF2 L_B R_B φ_RF2 r_B δu_B r_S δu_S θ_cp := by rfl

/-- Under perpendicular beam–normal alignment (`⟪t, n₀⟫ = 0` on `L_B`), the coupled FF and RF1
weak forms coincide identically. -/
theorem coupledVirtualWork_FF_eq_RF1_of_orthogonal (E μ_B h_S μ_S ν_S : ℝ)
    {L_B : Set ℝ} (hL : MeasurableSet L_B) (A_B : Set ℝ²) (A_S : Set ℝ²)
    (R_B A_2 A_3 : ℝ → ℝ³) (R_S : ℝ² → ℝ³)
    (M : ℝ³) (ξ_c : ℝ) (φ_SBS φ_c_red : ℝ × ℝ → ℝ)
    (r_B δu_B : ℝ → ℝ³) (φ δφ : ℝ → ℝ) (r_S δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²)
    (hperp : ∀ ξ ∈ L_B,
      ⟪‖deriv r_B ξ‖⁻¹ • deriv r_B ξ, sbsNormal r_B r_S ξ (θ_cp ξ)⟫ = 0) :
    coupledVirtualWork_FF E μ_B h_S μ_S ν_S L_B A_B A_S R_B A_2 A_3 R_S M ξ_c φ_SBS φ_c_red
        r_B δu_B φ δφ r_S δu_S θ_cp =
      coupledVirtualWork_RF1 E μ_B h_S μ_S ν_S L_B A_B A_S R_B A_2 A_3 R_S M ξ_c φ_SBS
        r_B δu_B φ δφ r_S δu_S θ_cp := by
  rw [coupledVirtualWork_FF_def, coupledVirtualWork_RF1_def,
    sbsVirtualWork_FF_eq_RF1_of_orthogonal hL R_B φ_SBS φ_c_red r_B δu_B r_S δu_S θ_cp hperp]

/-- Under perpendicular beam–normal alignment (`⟪t, n₀⟫ = 0`, so `cos α = 1` on `L_B`), the
coupled RF1 and RF2 weak forms coincide identically with `φ_RF2(d) = φ_SBS(d, 1)`. -/
theorem coupledVirtualWork_RF1_eq_RF2_of_orthogonal (E μ_B h_S μ_S ν_S : ℝ)
    {L_B : Set ℝ} (hL : MeasurableSet L_B) (A_B : Set ℝ²) (A_S : Set ℝ²)
    (R_B A_2 A_3 : ℝ → ℝ³) (R_S : ℝ² → ℝ³)
    (M : ℝ³) (ξ_c : ℝ) (φ_SBS : ℝ × ℝ → ℝ)
    (r_B δu_B : ℝ → ℝ³) (φ δφ : ℝ → ℝ) (r_S δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²)
    (hperp : ∀ ξ ∈ L_B,
      ⟪‖deriv r_B ξ‖⁻¹ • deriv r_B ξ, sbsNormal r_B r_S ξ (θ_cp ξ)⟫ = 0)
    (hφ : ∀ ξ ∈ L_B, DifferentiableAt ℝ φ_SBS (sbsDistance r_B r_S ξ (θ_cp ξ), 1)) :
    coupledVirtualWork_RF1 E μ_B h_S μ_S ν_S L_B A_B A_S R_B A_2 A_3 R_S M ξ_c φ_SBS
        r_B δu_B φ δφ r_S δu_S θ_cp =
      coupledVirtualWork_RF2 E μ_B h_S μ_S ν_S L_B A_B A_S R_B A_2 A_3 R_S M ξ_c
        (fun d ↦ φ_SBS (d, 1)) r_B δu_B φ δφ r_S δu_S θ_cp := by
  rw [coupledVirtualWork_RF1_def, coupledVirtualWork_RF2_def,
    sbsVirtualWork_RF1_eq_RF2_of_orthogonal hL R_B φ_SBS r_B δu_B r_S δu_S θ_cp hperp hφ]

/-- **Pointwise coupled first variation (full formulation FF):** differentiating the sum of beam
strain energy density at `ξ`, shell strain energy density at `θ₀`, and SBS interaction energy
density at `(ξ, θcp ε)` along `(r_B0 + ε • δu_B, φ + ε • δφ, r_S0 + ε • δu_S)` at `ε = 0`
yields the exact sum of the beam, shell, and FF SBS first-variation integrands. -/
theorem hasDerivAt_coupledEnergyDensity_FF (E μ_B h_S μ_S ν_S : ℝ) (A_B : Set ℝ²)
    {R_B A_2 A_3 r_B0 δu_B : ℝ → ℝ³} {φ δφ : ℝ → ℝ}
    {R_S r_S0 δu_S : ℝ² → ℝ³} {φ_SBS φ_c_red : ℝ × ℝ → ℝ} {ξ : ℝ} {θcp : ℝ → ℝ²} {θ₀ : ℝ²}
    (hA2 : DifferentiableAt ℝ A_2 ξ) (hA3 : DifferentiableAt ℝ A_3 ξ)
    (hT : DifferentiableAt ℝ (beamUnitTangent R_B) ξ)
    (htriad : ∀ᶠ s in 𝓝 ξ, IsPositivelyOrientedTriad (beamUnitTangent R_B s) (A_2 s) (A_3 s))
    (hr_Bev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B0 s)
    (hδu_Bev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ δu_B s)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B0) ξ)
    (hδu1 : DifferentiableAt ℝ (beamTangentVec δu_B) ξ)
    (hφ : DifferentiableAt ℝ φ ξ) (hδφ : DifferentiableAt ℝ δφ ξ)
    (hregB : beamTangentVec r_B0 ξ ≠ 0)
    (hd_sr : srDenom (beamUnitTangent R_B ξ) (beamUnitTangent r_B0 ξ) ≠ 0)
    (hr_S0 : ContDiffAt ℝ 2 r_S0 θ₀) (hδu_S : ContDiffAt ℝ 2 δu_S θ₀)
    (hncS : normalCross r_S0 θ₀ ≠ 0)
    (horth : ∀ᶠ ε in 𝓝 (0 : ℝ), IsClosestPointOrthogonal (fun s ↦ r_B0 s + ε • δu_B s)
      (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε))
    (hθ0 : θcp 0 = θ₀) (hθ : DifferentiableAt ℝ θcp (0 : ℝ))
    (hdet : IsUnit (sbsShiftTensor r_B0 r_S0 ξ θ₀).det)
    (hd_sbs : sbsDistance r_B0 r_S0 ξ θ₀ ≠ 0)
    (habs : |⟪‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ, sbsNormal r_B0 r_S0 ξ θ₀⟫| < 1)
    (hφ_SBS : DifferentiableAt ℝ φ_SBS (sbsDistance r_B0 r_S0 ξ θ₀,
      sbsCosAngle (‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ) (sbsNormal r_B0 r_S0 ξ θ₀)))
    (hφ_red : fderiv ℝ φ_SBS (sbsDistance r_B0 r_S0 ξ θ₀,
        sbsCosAngle (‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ) (sbsNormal r_B0 r_S0 ξ θ₀)) (0, 1) =
      φ_c_red (sbsDistance r_B0 r_S0 ξ θ₀,
        sbsCosAngle (‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ) (sbsNormal r_B0 r_S0 ξ θ₀)) *
        sbsCosAngle (‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ) (sbsNormal r_B0 r_S0 ξ θ₀)) :
    let T_B := beamUnitTangent R_B
    let a₂₀ := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T_B s) (beamUnitTangent r_B0 s) (φ s)
    let a₃₀ := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T_B s) (beamUnitTangent r_B0 s) (φ s)
    HasDerivAt
      (fun ε : ℝ ↦
        let r_Bε := fun s ↦ r_B0 s + ε • δu_B s
        let φε := fun s ↦ φ s + ε • δφ s
        let a₂ε := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T_B s) (beamUnitTangent r_Bε s) (φε s)
        let a₃ε := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T_B s) (beamUnitTangent r_Bε s) (φε s)
        let r_Sε := fun q ↦ r_S0 q + ε • δu_S q
        beamStrainEnergyDensity E μ_B A_B (beamMetricScalar R_B ξ) (beamJacobian R_B ξ)
          (beamAxialStrain R_B r_Bε ξ)
          (beamTorsionalStrain (beamTorsion A_2 A_3 ξ) (beamTorsion a₂ε a₃ε ξ))
          (beamBendingStrain2 R_B A_3 r_Bε a₃ε ξ)
          (beamBendingStrain3 R_B A_2 r_Bε a₂ε ξ) +
        shellStrainEnergyDensity h_S (shellConstitutiveTensor μ_S ν_S (invFirstFundForm R_S θ₀))
          R_S r_Sε θ₀ +
        φ_SBS (sbsDistance r_Bε r_Sε ξ (θcp ε),
          sbsCosAngle (beamUnitTangent r_Bε ξ) (sbsNormal r_Bε r_Sε ξ (θcp ε))) *
          beamJacobian R_B ξ)
      (beamVirtualWorkIntegrand E μ_B A_B (beamMetricScalar R_B ξ) (beamJacobian R_B ξ)
          (beamAxialStrain R_B r_B0 ξ)
          (beamTorsionalStrain (beamTorsion A_2 A_3 ξ) (beamTorsion a₂₀ a₃₀ ξ))
          (beamBendingStrain2 R_B A_3 r_B0 a₃₀ ξ)
          (beamBendingStrain3 R_B A_2 r_B0 a₂₀ ξ)
          (beamAxialStrainVariation r_B0 δu_B ξ)
          (beamTorsionVariation T_B r_B0 a₂₀ a₃₀ δu_B δφ ξ)
          (beamBendingStrain2Variation (T_B ξ) r_B0 a₂₀ a₃₀ δu_B (δφ ξ) ξ)
          (beamBendingStrain3Variation (T_B ξ) r_B0 a₂₀ a₃₀ δu_B (δφ ξ) ξ) +
        shellVirtualWorkIntegrand h_S (shellConstitutiveTensor μ_S ν_S (invFirstFundForm R_S θ₀))
          R_S r_S0 δu_S θ₀ +
        sbsVirtualWorkIntegrand_FF φ_SBS φ_c_red r_B0 δu_B r_S0 δu_S ξ θ₀ *
          ‖deriv R_B ξ‖) (0 : ℝ) := by
  have hbeam := hasDerivAt_coupledBeamDensity E μ_B A_B hA2 hA3 hT htriad hr_Bev hδu_Bev ha1
    hδu1 hφ hδφ hregB hd_sr
  have hshell := hasDerivAt_shellStrainEnergyDensity (h := h_S) (μ := μ_S) (ν := ν_S)
    (R_S := R_S) hr_S0 hδu_S hncS
  have hsbs0 := hasDerivAt_sbsPointwisePotential_FF (φ := φ_SBS)
    (φ_c_red := φ_c_red (sbsDistance r_B0 r_S0 ξ θ₀,
      sbsCosAngle (‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ) (sbsNormal r_B0 r_S0 ξ θ₀)))
    horth hθ0 hr_Bev.self_of_nhds hδu_Bev.self_of_nhds hregB hr_S0
    (hδu_S.of_le (by norm_num)) hθ hdet hd_sbs habs hφ_SBS hφ_red
  exact (hbeam.fun_add hshell).fun_add (hsbs0.mul_const ‖deriv R_B ξ‖)

/-- **Pointwise coupled first variation (reduced formulation RF2):** differentiating the sum of
beam strain energy density at `ξ`, shell strain energy density at `θ₀`, and distance-only RF2 SBS
energy density at `(ξ, θcp ε)` along `(r_B0 + ε • δu_B, φ + ε • δφ, r_S0 + ε • δu_S)` at
`ε = 0` yields the exact sum of the beam, shell, and RF2 SBS first-variation integrands. -/
theorem hasDerivAt_coupledEnergyDensity_RF2 (E μ_B h_S μ_S ν_S : ℝ) (A_B : Set ℝ²)
    {R_B A_2 A_3 r_B0 δu_B : ℝ → ℝ³} {φ δφ : ℝ → ℝ}
    {R_S r_S0 δu_S : ℝ² → ℝ³} {φ_RF2 : ℝ → ℝ} {ξ : ℝ} {θcp : ℝ → ℝ²} {θ₀ : ℝ²}
    (hA2 : DifferentiableAt ℝ A_2 ξ) (hA3 : DifferentiableAt ℝ A_3 ξ)
    (hT : DifferentiableAt ℝ (beamUnitTangent R_B) ξ)
    (htriad : ∀ᶠ s in 𝓝 ξ, IsPositivelyOrientedTriad (beamUnitTangent R_B s) (A_2 s) (A_3 s))
    (hr_Bev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B0 s)
    (hδu_Bev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ δu_B s)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B0) ξ)
    (hδu1 : DifferentiableAt ℝ (beamTangentVec δu_B) ξ)
    (hφ : DifferentiableAt ℝ φ ξ) (hδφ : DifferentiableAt ℝ δφ ξ)
    (hregB : beamTangentVec r_B0 ξ ≠ 0)
    (hd_sr : srDenom (beamUnitTangent R_B ξ) (beamUnitTangent r_B0 ξ) ≠ 0)
    (hr_S0 : ContDiffAt ℝ 2 r_S0 θ₀) (hδu_S : ContDiffAt ℝ 2 δu_S θ₀)
    (hncS : normalCross r_S0 θ₀ ≠ 0)
    (horth : IsClosestPointOrthogonal r_B0 r_S0 ξ θ₀)
    (hθ0 : θcp 0 = θ₀) (hθ : DifferentiableAt ℝ θcp (0 : ℝ))
    (hd_sbs : sbsDistance r_B0 r_S0 ξ θ₀ ≠ 0)
    (hφ_RF2 : DifferentiableAt ℝ φ_RF2 (sbsDistance r_B0 r_S0 ξ θ₀)) :
    let T_B := beamUnitTangent R_B
    let a₂₀ := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T_B s) (beamUnitTangent r_B0 s) (φ s)
    let a₃₀ := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T_B s) (beamUnitTangent r_B0 s) (φ s)
    HasDerivAt
      (fun ε : ℝ ↦
        let r_Bε := fun s ↦ r_B0 s + ε • δu_B s
        let φε := fun s ↦ φ s + ε • δφ s
        let a₂ε := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (T_B s) (beamUnitTangent r_Bε s) (φε s)
        let a₃ε := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (T_B s) (beamUnitTangent r_Bε s) (φε s)
        let r_Sε := fun q ↦ r_S0 q + ε • δu_S q
        beamStrainEnergyDensity E μ_B A_B (beamMetricScalar R_B ξ) (beamJacobian R_B ξ)
          (beamAxialStrain R_B r_Bε ξ)
          (beamTorsionalStrain (beamTorsion A_2 A_3 ξ) (beamTorsion a₂ε a₃ε ξ))
          (beamBendingStrain2 R_B A_3 r_Bε a₃ε ξ)
          (beamBendingStrain3 R_B A_2 r_Bε a₂ε ξ) +
        shellStrainEnergyDensity h_S (shellConstitutiveTensor μ_S ν_S (invFirstFundForm R_S θ₀))
          R_S r_Sε θ₀ +
        φ_RF2 (sbsDistance r_Bε r_Sε ξ (θcp ε)) * beamJacobian R_B ξ)
      (beamVirtualWorkIntegrand E μ_B A_B (beamMetricScalar R_B ξ) (beamJacobian R_B ξ)
          (beamAxialStrain R_B r_B0 ξ)
          (beamTorsionalStrain (beamTorsion A_2 A_3 ξ) (beamTorsion a₂₀ a₃₀ ξ))
          (beamBendingStrain2 R_B A_3 r_B0 a₃₀ ξ)
          (beamBendingStrain3 R_B A_2 r_B0 a₂₀ ξ)
          (beamAxialStrainVariation r_B0 δu_B ξ)
          (beamTorsionVariation T_B r_B0 a₂₀ a₃₀ δu_B δφ ξ)
          (beamBendingStrain2Variation (T_B ξ) r_B0 a₂₀ a₃₀ δu_B (δφ ξ) ξ)
          (beamBendingStrain3Variation (T_B ξ) r_B0 a₂₀ a₃₀ δu_B (δφ ξ) ξ) +
        shellVirtualWorkIntegrand h_S (shellConstitutiveTensor μ_S ν_S (invFirstFundForm R_S θ₀))
          R_S r_S0 δu_S θ₀ +
        sbsVirtualWorkIntegrand_RF2 φ_RF2 r_B0 δu_B r_S0 δu_S ξ θ₀ * ‖deriv R_B ξ‖) (0 : ℝ) := by
  have hbeam := hasDerivAt_coupledBeamDensity E μ_B A_B hA2 hA3 hT htriad hr_Bev hδu_Bev ha1
    hδu1 hφ hδφ hregB hd_sr
  have hshell := hasDerivAt_shellStrainEnergyDensity (h := h_S) (μ := μ_S) (ν := ν_S)
    (R_S := R_S) hr_S0 hδu_S hncS
  have hd_deriv := hasDerivAt_sbsDistance r_B0 δu_B ξ (hr_S0.differentiableAt (by norm_num))
    (hδu_S.differentiableAt (by norm_num)).continuousAt hθ hθ0 hd_sbs horth
  have hd0 : sbsDistance (fun s ↦ r_B0 s + (0 : ℝ) • δu_B s)
      (fun q ↦ r_S0 q + (0 : ℝ) • δu_S q) ξ (θcp 0) = sbsDistance r_B0 r_S0 ξ θ₀ := by
    simp [hθ0]
  have hsbs_pot : HasDerivAt
      (fun ε : ℝ ↦ φ_RF2 (sbsDistance (fun s ↦ r_B0 s + ε • δu_B s)
        (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε)))
      (deriv φ_RF2 (sbsDistance r_B0 r_S0 ξ θ₀) * ⟪sbsNormal r_B0 r_S0 ξ θ₀, δu_B ξ - δu_S θ₀⟫)
      (0 : ℝ) := by
    have hφ0 : HasDerivAt φ_RF2 (deriv φ_RF2 (sbsDistance r_B0 r_S0 ξ θ₀))
        (sbsDistance (fun s ↦ r_B0 s + (0 : ℝ) • δu_B s)
          (fun q ↦ r_S0 q + (0 : ℝ) • δu_S q) ξ (θcp 0)) := by
      rw [hd0]; exact hφ_RF2.hasDerivAt
    exact hφ0.comp (0 : ℝ) hd_deriv
  have hsbs : HasDerivAt
      (fun ε : ℝ ↦ φ_RF2 (sbsDistance (fun s ↦ r_B0 s + ε • δu_B s)
        (fun q ↦ r_S0 q + ε • δu_S q) ξ (θcp ε)) * beamJacobian R_B ξ)
      (sbsVirtualWorkIntegrand_RF2 φ_RF2 r_B0 δu_B r_S0 δu_S ξ θ₀ * ‖deriv R_B ξ‖)
      (0 : ℝ) := by
    refine (hsbs_pot.mul_const ‖deriv R_B ξ‖).congr_deriv ?_
    rw [sbsVirtualWorkIntegrand_RF2_def, sbsForce_apply, real_inner_smul_left]
  exact (hbeam.fun_add hshell).fun_add hsbs

/-! ### Section 2: Coupled consistent tangent stiffness operators (RF2 and RF1) -/

/-- Pointwise coupled tangent stiffness integrand at `(ξ, θ)` for the RF2 formulation
(combining the beam, shell, and RF2 SBS tangent integrands). -/
def coupledTangentStiffnessIntegrand_RF2 (E μ_B h_S μ_S ν_S : ℝ)
    (A_B : Set ℝ²) (R_B A_2 A_3 : ℝ → ℝ³) (R_S : ℝ² → ℝ³) (φ_d φ_dd : ℝ)
    (r_B δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ) (r_S δu_S Δu_S : ℝ² → ℝ³)
    (ξ : ℝ) (θ : ℝ²) : ℝ :=
  beamTangentStiffnessIntegrand E μ_B A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ ξ +
    shellTangentStiffnessIntegrand h_S (shellConstitutiveTensor μ_S ν_S (invFirstFundForm R_S θ))
      R_S r_S δu_S Δu_S θ +
    sbsTangentStiffnessIntegrand_RF2 φ_d φ_dd r_B δu_B Δu_B r_S δu_S Δu_S ξ θ *
      beamJacobian R_B ξ

theorem coupledTangentStiffnessIntegrand_RF2_def (E μ_B h_S μ_S ν_S : ℝ)
    (A_B : Set ℝ²) (R_B A_2 A_3 : ℝ → ℝ³) (R_S : ℝ² → ℝ³) (φ_d φ_dd : ℝ)
    (r_B δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ) (r_S δu_S Δu_S : ℝ² → ℝ³)
    (ξ : ℝ) (θ : ℝ²) :
    coupledTangentStiffnessIntegrand_RF2 E μ_B h_S μ_S ν_S A_B R_B A_2 A_3 R_S φ_d φ_dd
        r_B δu_B Δu_B φ δφ Δφ r_S δu_S Δu_S ξ θ =
      beamTangentStiffnessIntegrand E μ_B A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ ξ +
        shellTangentStiffnessIntegrand h_S
          (shellConstitutiveTensor μ_S ν_S (invFirstFundForm R_S θ)) R_S r_S δu_S Δu_S θ +
        sbsTangentStiffnessIntegrand_RF2 φ_d φ_dd r_B δu_B Δu_B r_S δu_S Δu_S ξ θ *
          beamJacobian R_B ξ := by rfl

/-- Pointwise coupled tangent stiffness integrand at `(ξ, θ)` for the RF1 formulation
(combining the beam, shell, and RF1 SBS tangent integrands). -/
def coupledTangentStiffnessIntegrand_RF1 (E μ_B h_S μ_S ν_S : ℝ)
    (A_B : Set ℝ²) (R_B A_2 A_3 : ℝ → ℝ³) (R_S : ℝ² → ℝ³) (φ_d φ_dd w_d : ℝ)
    (r_B δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ) (r_S δu_S Δu_S : ℝ² → ℝ³)
    (ξ : ℝ) (θ : ℝ²) : ℝ :=
  beamTangentStiffnessIntegrand E μ_B A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ ξ +
    shellTangentStiffnessIntegrand h_S (shellConstitutiveTensor μ_S ν_S (invFirstFundForm R_S θ))
      R_S r_S δu_S Δu_S θ +
    sbsTangentStiffnessIntegrand_RF1 φ_d φ_dd w_d r_B δu_B Δu_B r_S δu_S Δu_S ξ θ *
      beamJacobian R_B ξ

theorem coupledTangentStiffnessIntegrand_RF1_def (E μ_B h_S μ_S ν_S : ℝ)
    (A_B : Set ℝ²) (R_B A_2 A_3 : ℝ → ℝ³) (R_S : ℝ² → ℝ³) (φ_d φ_dd w_d : ℝ)
    (r_B δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ) (r_S δu_S Δu_S : ℝ² → ℝ³)
    (ξ : ℝ) (θ : ℝ²) :
    coupledTangentStiffnessIntegrand_RF1 E μ_B h_S μ_S ν_S A_B R_B A_2 A_3 R_S φ_d φ_dd w_d
        r_B δu_B Δu_B φ δφ Δφ r_S δu_S Δu_S ξ θ =
      beamTangentStiffnessIntegrand E μ_B A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ ξ +
        shellTangentStiffnessIntegrand h_S
          (shellConstitutiveTensor μ_S ν_S (invFirstFundForm R_S θ)) R_S r_S δu_S Δu_S θ +
        sbsTangentStiffnessIntegrand_RF1 φ_d φ_dd w_d r_B δu_B Δu_B r_S δu_S Δu_S ξ θ *
          beamJacobian R_B ξ := by rfl

/-- Integrated coupled consistent tangent stiffness bilinear form for the RF2 formulation:
`Δ(δΠ_tot,RF2) = Δ(δΠ_{B,str}) + Δ(δΠ_{S,str}) - Δ(δΠ_{ext,M}) + Δ(δΠ_{B-S,RF2})`. -/
def coupledTangentStiffness_RF2 (E μ_B h_S μ_S ν_S : ℝ)
    (L_B : Set ℝ) (A_B : Set ℝ²) (A_S : Set ℝ²)
    (R_B A_2 A_3 : ℝ → ℝ³) (R_S : ℝ² → ℝ³) (M : ℝ³) (ξ_c : ℝ) (φ_RF2 : ℝ → ℝ)
    (r_B δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ)
    (r_S δu_S Δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) : ℝ :=
  beamTangentStiffness E μ_B L_B A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ +
    shellTangentStiffness h_S μ_S ν_S A_S R_S r_S δu_S Δu_S -
    deltaBeamPointMomentVirtualWork M (beamUnitTangent R_B ξ_c) r_B δu_B Δu_B (δφ ξ_c) ξ_c +
    sbsTangentStiffness_RF2 L_B R_B φ_RF2 r_B δu_B Δu_B r_S δu_S Δu_S θ_cp

theorem coupledTangentStiffness_RF2_def (E μ_B h_S μ_S ν_S : ℝ)
    (L_B : Set ℝ) (A_B : Set ℝ²) (A_S : Set ℝ²)
    (R_B A_2 A_3 : ℝ → ℝ³) (R_S : ℝ² → ℝ³) (M : ℝ³) (ξ_c : ℝ) (φ_RF2 : ℝ → ℝ)
    (r_B δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ)
    (r_S δu_S Δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) :
    coupledTangentStiffness_RF2 E μ_B h_S μ_S ν_S L_B A_B A_S R_B A_2 A_3 R_S M ξ_c φ_RF2
        r_B δu_B Δu_B φ δφ Δφ r_S δu_S Δu_S θ_cp =
      beamTangentStiffness E μ_B L_B A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ +
        shellTangentStiffness h_S μ_S ν_S A_S R_S r_S δu_S Δu_S -
        deltaBeamPointMomentVirtualWork M (beamUnitTangent R_B ξ_c) r_B δu_B Δu_B (δφ ξ_c) ξ_c +
        sbsTangentStiffness_RF2 L_B R_B φ_RF2 r_B δu_B Δu_B r_S δu_S Δu_S θ_cp := by rfl

/-- Integrated coupled consistent tangent stiffness bilinear form for the RF1 formulation:
`Δ(δΠ_tot,RF1) = Δ(δΠ_{B,str}) + Δ(δΠ_{S,str}) - Δ(δΠ_{ext,M}) + Δ(δΠ_{B-S,RF1})`. -/
def coupledTangentStiffness_RF1 (E μ_B h_S μ_S ν_S : ℝ)
    (L_B : Set ℝ) (A_B : Set ℝ²) (A_S : Set ℝ²)
    (R_B A_2 A_3 : ℝ → ℝ³) (R_S : ℝ² → ℝ³)
    (M : ℝ³) (ξ_c : ℝ) (φ_d φ_dd φ_dc_red : ℝ × ℝ → ℝ)
    (r_B δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ)
    (r_S δu_S Δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) : ℝ :=
  beamTangentStiffness E μ_B L_B A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ +
    shellTangentStiffness h_S μ_S ν_S A_S R_S r_S δu_S Δu_S -
    deltaBeamPointMomentVirtualWork M (beamUnitTangent R_B ξ_c) r_B δu_B Δu_B (δφ ξ_c) ξ_c +
    sbsTangentStiffness_RF1 L_B R_B φ_d φ_dd φ_dc_red r_B δu_B Δu_B r_S δu_S Δu_S θ_cp

theorem coupledTangentStiffness_RF1_def (E μ_B h_S μ_S ν_S : ℝ)
    (L_B : Set ℝ) (A_B : Set ℝ²) (A_S : Set ℝ²)
    (R_B A_2 A_3 : ℝ → ℝ³) (R_S : ℝ² → ℝ³)
    (M : ℝ³) (ξ_c : ℝ) (φ_d φ_dd φ_dc_red : ℝ × ℝ → ℝ)
    (r_B δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ)
    (r_S δu_S Δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²) :
    coupledTangentStiffness_RF1 E μ_B h_S μ_S ν_S L_B A_B A_S R_B A_2 A_3 R_S M ξ_c
        φ_d φ_dd φ_dc_red r_B δu_B Δu_B φ δφ Δφ r_S δu_S Δu_S θ_cp =
      beamTangentStiffness E μ_B L_B A_B R_B A_2 A_3 r_B δu_B Δu_B φ δφ Δφ +
        shellTangentStiffness h_S μ_S ν_S A_S R_S r_S δu_S Δu_S -
        deltaBeamPointMomentVirtualWork M (beamUnitTangent R_B ξ_c) r_B δu_B Δu_B (δφ ξ_c) ξ_c +
        sbsTangentStiffness_RF1 L_B R_B φ_d φ_dd φ_dc_red r_B δu_B Δu_B r_S δu_S Δu_S θ_cp := by
  rfl

/-- **Exact `(δ, Δ)` symmetry of the conservative coupled RF2 tangent stiffness** at zero
external point moment (`M = 0`), combining `beamTangentStiffness_symm_of_contDiff`,
`shellTangentStiffness_symm`, and `sbsTangentStiffness_RF2_symm`. -/
theorem coupledTangentStiffness_RF2_symm_of_zeroMoment (E μ_B h_S μ_S ν_S : ℝ)
    {L_B : Set ℝ} (hL : MeasurableSet L_B) (A_B : Set ℝ²) (A_S : Set ℝ²)
    {R_B A_2 A_3 : ℝ → ℝ³} (R_S : ℝ² → ℝ³) (ξ_c : ℝ) (φ_RF2 : ℝ → ℝ)
    {r_B : ℝ → ℝ³} (δu_B Δu_B : ℝ → ℝ³) (φ δφ Δφ : ℝ → ℝ)
    {r_S : ℝ² → ℝ³} (δu_S Δu_S : ℝ² → ℝ³) (θ_cp : ℝ → ℝ²)
    (hR_B : ∀ ξ ∈ L_B, ContDiffAt ℝ 2 R_B ξ) (hregR : ∀ ξ ∈ L_B, beamTangentVec R_B ξ ≠ 0)
    (hr_B : ∀ ξ ∈ L_B, ContDiffAt ℝ 2 r_B ξ) (hregr : ∀ ξ ∈ L_B, beamTangentVec r_B ξ ≠ 0)
    (hd_sr : ∀ ξ ∈ L_B, srDenom (beamUnitTangent R_B ξ) (beamUnitTangent r_B ξ) ≠ 0)
    (htriad : ∀ ξ ∈ L_B, IsPositivelyOrientedTriad (beamUnitTangent R_B ξ) (A_2 ξ) (A_3 ξ))
    (hr_S : ∀ ξ ∈ L_B, ContDiffAt ℝ 2 r_S (θ_cp ξ)) :
    coupledTangentStiffness_RF2 E μ_B h_S μ_S ν_S L_B A_B A_S R_B A_2 A_3 R_S 0 ξ_c φ_RF2
        r_B δu_B Δu_B φ δφ Δφ r_S δu_S Δu_S θ_cp =
      coupledTangentStiffness_RF2 E μ_B h_S μ_S ν_S L_B A_B A_S R_B A_2 A_3 R_S 0 ξ_c φ_RF2
        r_B Δu_B δu_B φ Δφ δφ r_S Δu_S δu_S θ_cp := by
  rw [coupledTangentStiffness_RF2_def, coupledTangentStiffness_RF2_def,
    deltaBeamPointMomentVirtualWork_zero_moment, deltaBeamPointMomentVirtualWork_zero_moment,
    sub_zero, sub_zero,
    beamTangentStiffness_symm_of_contDiff E μ_B A_B δu_B Δu_B φ δφ Δφ hL hR_B hregR hr_B hregr
      hd_sr htriad,
    shellTangentStiffness_symm h_S μ_S ν_S A_S R_S r_S δu_S Δu_S,
    sbsTangentStiffness_RF2_symm hL R_B φ_RF2 r_B δu_B Δu_B δu_S Δu_S θ_cp hr_S]

/-- **Pointwise consistent linearization of the coupled RF2 virtual work integrand** at `(ξ, θ₀)`,
wiring together `hasDerivAt_beamVirtualWorkIntegrand`, `hasDerivAt_shellVirtualWorkIntegrand`,
and `hasDerivAt_sbsVirtualWorkIntegrand_RF2`. -/
theorem hasDerivAt_coupledVirtualWorkIntegrand_RF2 (E μ_B h_S μ_S ν_S : ℝ) (A_B : Set ℝ²)
    {R_B A_2 A_3 r_B0 δu_B Δu_B : ℝ → ℝ³} {φ δφ Δφ : ℝ → ℝ}
    {R_S r_S0 δu_S Δu_S : ℝ² → ℝ³} {φ_RF2 : ℝ → ℝ} {φ_dd : ℝ}
    {ξ : ℝ} {θcp : ℝ → ℝ²} {θ₀ : ℝ²}
    (hA2 : DifferentiableAt ℝ A_2 ξ) (hA3 : DifferentiableAt ℝ A_3 ξ)
    (hT : DifferentiableAt ℝ (beamUnitTangent R_B) ξ)
    (htriad : ∀ᶠ s in 𝓝 ξ, IsPositivelyOrientedTriad (beamUnitTangent R_B s) (A_2 s) (A_3 s))
    (hr_Bev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B0 s)
    (hΔu_Bev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ Δu_B s)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B0) ξ)
    (hΔu1 : DifferentiableAt ℝ (beamTangentVec Δu_B) ξ)
    (hφ : DifferentiableAt ℝ φ ξ) (hΔφ : DifferentiableAt ℝ Δφ ξ)
    (hregB : beamTangentVec r_B0 ξ ≠ 0)
    (hd_sr : srDenom (beamUnitTangent R_B ξ) (beamUnitTangent r_B0 ξ) ≠ 0)
    (hr_S0 : ContDiffAt ℝ 2 r_S0 θ₀) (hΔu_S : ContDiffAt ℝ 2 Δu_S θ₀)
    (hδu_S : DifferentiableAt ℝ δu_S θ₀) (hncS : normalCross r_S0 θ₀ ≠ 0)
    (horth : ∀ᶠ ε in 𝓝 (0 : ℝ), IsClosestPointOrthogonal (fun s ↦ r_B0 s + ε • Δu_B s)
      (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε))
    (hθ0 : θcp 0 = θ₀) (hθ : DifferentiableAt ℝ θcp (0 : ℝ))
    (hdet : IsUnit (sbsShiftTensor r_B0 r_S0 ξ θ₀).det)
    (hd_sbs : sbsDistance r_B0 r_S0 ξ θ₀ ≠ 0)
    (hφ_d : HasDerivAt (deriv φ_RF2) φ_dd (sbsDistance r_B0 r_S0 ξ θ₀)) :
    HasDerivAt
      (fun ε : ℝ ↦
        let r_Bε := fun s ↦ r_B0 s + ε • Δu_B s
        let φε := fun s ↦ φ s + ε • Δφ s
        let a₂ε := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
          (beamUnitTangent r_Bε s) (φε s)
        let a₃ε := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
          (beamUnitTangent r_Bε s) (φε s)
        let r_Sε := fun q ↦ r_S0 q + ε • Δu_S q
        beamVirtualWorkIntegrand E μ_B A_B (beamMetricScalar R_B ξ) (beamJacobian R_B ξ)
          (beamAxialStrain R_B r_Bε ξ)
          (beamTorsionalStrain (beamTorsion A_2 A_3 ξ) (beamTorsion a₂ε a₃ε ξ))
          (beamBendingStrain2 R_B A_3 r_Bε a₃ε ξ)
          (beamBendingStrain3 R_B A_2 r_Bε a₂ε ξ)
          (beamAxialStrainVariation r_Bε δu_B ξ)
          (beamTorsionVariation (beamUnitTangent R_B) r_Bε a₂ε a₃ε δu_B δφ ξ)
          (beamBendingStrain2Variation (beamUnitTangent R_B ξ) r_Bε a₂ε a₃ε δu_B (δφ ξ) ξ)
          (beamBendingStrain3Variation (beamUnitTangent R_B ξ) r_Bε a₂ε a₃ε δu_B (δφ ξ) ξ) +
        shellVirtualWorkIntegrand h_S (shellConstitutiveTensor μ_S ν_S (invFirstFundForm R_S θ₀))
          R_S r_Sε δu_S θ₀ +
        sbsVirtualWorkIntegrand_RF2 φ_RF2 r_Bε δu_B r_Sε δu_S ξ (θcp ε) * beamJacobian R_B ξ)
      (coupledTangentStiffnessIntegrand_RF2 E μ_B h_S μ_S ν_S A_B R_B A_2 A_3 R_S
        (deriv φ_RF2 (sbsDistance r_B0 r_S0 ξ θ₀)) φ_dd
        r_B0 δu_B Δu_B φ δφ Δφ r_S0 δu_S Δu_S ξ θ₀) (0 : ℝ) := by
  have hbeam := hasDerivAt_beamVirtualWorkIntegrand E μ_B A_B hA2 hA3 hT htriad hr_Bev hΔu_Bev
    ha1 hΔu1 hφ hΔφ hregB hd_sr (δu_B := δu_B) (δφ := δφ)
  have hshell := hasDerivAt_shellVirtualWorkIntegrand h_S
    (shellConstitutiveTensor μ_S ν_S (invFirstFundForm R_S θ₀)) R_S hr_S0 hΔu_S hncS (δu := δu_S)
  have hsbs := (hasDerivAt_sbsVirtualWorkIntegrand_RF2 r_B0 δu_B Δu_B ξ horth hθ0 hr_S0
    (hΔu_S.of_le (by norm_num)) hδu_S hθ hdet hd_sbs hφ_d).mul_const (beamJacobian R_B ξ)
  rw [coupledTangentStiffnessIntegrand_RF2_def]
  exact (hbeam.fun_add hshell).fun_add hsbs

/-- **Pointwise consistent linearization of the coupled RF1 virtual work integrand** at `(ξ, θ₀)`,
wiring together `hasDerivAt_beamVirtualWorkIntegrand`, `hasDerivAt_shellVirtualWorkIntegrand`,
and `hasDerivAt_sbsVirtualWorkIntegrand_RF1`. -/
theorem hasDerivAt_coupledVirtualWorkIntegrand_RF1 (E μ_B h_S μ_S ν_S : ℝ) (A_B : Set ℝ²)
    {R_B A_2 A_3 r_B0 δu_B Δu_B : ℝ → ℝ³} {φ δφ Δφ : ℝ → ℝ}
    {R_S r_S0 δu_S Δu_S : ℝ² → ℝ³} {φ_SBS : ℝ × ℝ → ℝ} {φ_dc_red : ℝ}
    {ξ : ℝ} {θcp : ℝ → ℝ²} {θ₀ : ℝ²}
    (hA2 : DifferentiableAt ℝ A_2 ξ) (hA3 : DifferentiableAt ℝ A_3 ξ)
    (hT : DifferentiableAt ℝ (beamUnitTangent R_B) ξ)
    (htriad : ∀ᶠ s in 𝓝 ξ, IsPositivelyOrientedTriad (beamUnitTangent R_B s) (A_2 s) (A_3 s))
    (hr_Bev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B0 s)
    (hΔu_Bev : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ Δu_B s)
    (ha1 : DifferentiableAt ℝ (beamTangentVec r_B0) ξ)
    (hΔu1 : DifferentiableAt ℝ (beamTangentVec Δu_B) ξ)
    (hφ : DifferentiableAt ℝ φ ξ) (hΔφ : DifferentiableAt ℝ Δφ ξ)
    (hregB : beamTangentVec r_B0 ξ ≠ 0)
    (hd_sr : srDenom (beamUnitTangent R_B ξ) (beamUnitTangent r_B0 ξ) ≠ 0)
    (hr_S0 : ContDiffAt ℝ 2 r_S0 θ₀) (hΔu_S : ContDiffAt ℝ 2 Δu_S θ₀)
    (hδu_S : DifferentiableAt ℝ δu_S θ₀) (hncS : normalCross r_S0 θ₀ ≠ 0)
    (horth : ∀ᶠ ε in 𝓝 (0 : ℝ), IsClosestPointOrthogonal (fun s ↦ r_B0 s + ε • Δu_B s)
      (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ε))
    (hθ0 : θcp 0 = θ₀) (hθ : DifferentiableAt ℝ θcp (0 : ℝ))
    (hdet : IsUnit (sbsShiftTensor r_B0 r_S0 ξ θ₀).det)
    (hd_sbs : sbsDistance r_B0 r_S0 ξ θ₀ ≠ 0)
    (habs : |⟪‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ, sbsNormal r_B0 r_S0 ξ θ₀⟫| < 1)
    (hφd_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ φ_SBS p (1, 0))
      (sbsDistance r_B0 r_S0 ξ θ₀,
        sbsCosAngle (‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ) (sbsNormal r_B0 r_S0 ξ θ₀)))
    (hφ_dc : fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ φ_SBS p (1, 0))
        (sbsDistance r_B0 r_S0 ξ θ₀,
          sbsCosAngle (‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ) (sbsNormal r_B0 r_S0 ξ θ₀)) (0, 1) =
      φ_dc_red *
        sbsCosAngle (‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ) (sbsNormal r_B0 r_S0 ξ θ₀)) :
    let d₀ := sbsDistance r_B0 r_S0 ξ θ₀
    let t₀ := ‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ
    let n₀ := sbsNormal r_B0 r_S0 ξ θ₀
    let c₀ := sbsCosAngle t₀ n₀
    let φ_d := fderiv ℝ φ_SBS (d₀, c₀) (1, 0)
    let φ_dd := fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ φ_SBS p (1, 0)) (d₀, c₀) (1, 0)
    let w_d := sbsWd φ_dc_red t₀ n₀
    HasDerivAt
      (fun ε : ℝ ↦
        let r_Bε := fun s ↦ r_B0 s + ε • Δu_B s
        let φε := fun s ↦ φ s + ε • Δφ s
        let a₂ε := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
          (beamUnitTangent r_Bε s) (φε s)
        let a₃ε := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
          (beamUnitTangent r_Bε s) (φε s)
        let r_Sε := fun q ↦ r_S0 q + ε • Δu_S q
        beamVirtualWorkIntegrand E μ_B A_B (beamMetricScalar R_B ξ) (beamJacobian R_B ξ)
          (beamAxialStrain R_B r_Bε ξ)
          (beamTorsionalStrain (beamTorsion A_2 A_3 ξ) (beamTorsion a₂ε a₃ε ξ))
          (beamBendingStrain2 R_B A_3 r_Bε a₃ε ξ)
          (beamBendingStrain3 R_B A_2 r_Bε a₂ε ξ)
          (beamAxialStrainVariation r_Bε δu_B ξ)
          (beamTorsionVariation (beamUnitTangent R_B) r_Bε a₂ε a₃ε δu_B δφ ξ)
          (beamBendingStrain2Variation (beamUnitTangent R_B ξ) r_Bε a₂ε a₃ε δu_B (δφ ξ) ξ)
          (beamBendingStrain3Variation (beamUnitTangent R_B ξ) r_Bε a₂ε a₃ε δu_B (δφ ξ) ξ) +
        shellVirtualWorkIntegrand h_S (shellConstitutiveTensor μ_S ν_S (invFirstFundForm R_S θ₀))
          R_S r_Sε δu_S θ₀ +
        sbsVirtualWorkIntegrand_RF1 φ_SBS r_Bε δu_B r_Sε δu_S ξ (θcp ε) * beamJacobian R_B ξ)
      (coupledTangentStiffnessIntegrand_RF1 E μ_B h_S μ_S ν_S A_B R_B A_2 A_3 R_S φ_d φ_dd w_d
        r_B0 δu_B Δu_B φ δφ Δφ r_S0 δu_S Δu_S ξ θ₀) (0 : ℝ) := by
  have hbeam := hasDerivAt_beamVirtualWorkIntegrand E μ_B A_B hA2 hA3 hT htriad hr_Bev hΔu_Bev
    ha1 hΔu1 hφ hΔφ hregB hd_sr (δu_B := δu_B) (δφ := δφ)
  have hshell := hasDerivAt_shellVirtualWorkIntegrand h_S
    (shellConstitutiveTensor μ_S ν_S (invFirstFundForm R_S θ₀)) R_S hr_S0 hΔu_S hncS (δu := δu_S)
  have hsbs := (hasDerivAt_sbsVirtualWorkIntegrand_RF1 r_B0 δu_B Δu_B ξ horth hθ0
    hr_Bev.self_of_nhds hΔu_Bev.self_of_nhds hregB hr_S0 (hΔu_S.of_le (by norm_num))
    hδu_S hθ hdet hd_sbs habs hφd_diff hφ_dc).mul_const (beamJacobian R_B ξ)
  dsimp only
  rw [coupledTangentStiffnessIntegrand_RF1_def]
  exact (hbeam.fun_add hshell).fun_add hsbs

/-- **Integrated consistent linearization of the coupled RF2 virtual work:** integrating the
`ε = 0` directional derivatives of the beam, shell, point-moment, and RF2 SBS virtual work terms
along `(r_B0 + ε • Δu_B, φ + ε • Δφ, r_S0 + ε • Δu_S)` with moving closest point `θcp ξ ε`
yields `coupledTangentStiffness_RF2`. -/
theorem coupledTangentStiffness_RF2_eq_sum_derivs (E μ_B h_S μ_S ν_S : ℝ)
    {L_B : Set ℝ} (hL : MeasurableSet L_B) (A_B : Set ℝ²) {A_S : Set ℝ²} (hA : MeasurableSet A_S)
    {R_B A_2 A_3 : ℝ → ℝ³} (R_S : ℝ² → ℝ³) (M : ℝ³) (ξ_c : ℝ) (φ_RF2 : ℝ → ℝ)
    {r_B0 δu_B Δu_B : ℝ → ℝ³} {φ δφ Δφ : ℝ → ℝ}
    {r_S0 δu_S Δu_S : ℝ² → ℝ³} {θcp : ℝ → ℝ → ℝ²} {θ_cp : ℝ → ℝ²}
    (hA2 : ∀ ξ ∈ L_B, DifferentiableAt ℝ A_2 ξ) (hA3 : ∀ ξ ∈ L_B, DifferentiableAt ℝ A_3 ξ)
    (hT : ∀ ξ ∈ L_B, DifferentiableAt ℝ (beamUnitTangent R_B) ξ)
    (htriad : ∀ ξ ∈ L_B,
      ∀ᶠ s in 𝓝 ξ, IsPositivelyOrientedTriad (beamUnitTangent R_B s) (A_2 s) (A_3 s))
    (hr_Bev : ∀ ξ ∈ L_B, ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B0 s)
    (hΔu_Bev : ∀ ξ ∈ L_B, ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ Δu_B s)
    (ha1 : ∀ ξ ∈ L_B, DifferentiableAt ℝ (beamTangentVec r_B0) ξ)
    (hΔu1 : ∀ ξ ∈ L_B, DifferentiableAt ℝ (beamTangentVec Δu_B) ξ)
    (hφ : ∀ ξ ∈ L_B, DifferentiableAt ℝ φ ξ) (hΔφ : ∀ ξ ∈ L_B, DifferentiableAt ℝ Δφ ξ)
    (hregB : ∀ ξ ∈ L_B, beamTangentVec r_B0 ξ ≠ 0)
    (hd_sr : ∀ ξ ∈ L_B, srDenom (beamUnitTangent R_B ξ) (beamUnitTangent r_B0 ξ) ≠ 0)
    (hr_S_dom : ∀ θ ∈ A_S, ContDiffAt ℝ 2 r_S0 θ)
    (hΔu_S_dom : ∀ θ ∈ A_S, ContDiffAt ℝ 2 Δu_S θ)
    (hncS_dom : ∀ θ ∈ A_S, normalCross r_S0 θ ≠ 0)
    (hr_c : DifferentiableAt ℝ r_B0 ξ_c) (hΔu_c : DifferentiableAt ℝ Δu_B ξ_c)
    (hreg_c : beamTangentVec r_B0 ξ_c ≠ 0)
    (hd_c : srDenom (beamUnitTangent R_B ξ_c) (beamUnitTangent r_B0 ξ_c) ≠ 0)
    (horth : ∀ ξ ∈ L_B, ∀ᶠ ε in 𝓝 (0 : ℝ),
      IsClosestPointOrthogonal (fun s ↦ r_B0 s + ε • Δu_B s)
        (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ξ ε))
    (hθ0 : ∀ ξ ∈ L_B, θcp ξ 0 = θ_cp ξ)
    (hr_Scp : ∀ ξ ∈ L_B, ContDiffAt ℝ 2 r_S0 (θ_cp ξ))
    (hΔu_Scp : ∀ ξ ∈ L_B, ContDiffAt ℝ 1 Δu_S (θ_cp ξ))
    (hδu_Scp : ∀ ξ ∈ L_B, DifferentiableAt ℝ δu_S (θ_cp ξ))
    (hθ : ∀ ξ ∈ L_B, DifferentiableAt ℝ (θcp ξ) (0 : ℝ))
    (hdet : ∀ ξ ∈ L_B, IsUnit (sbsShiftTensor r_B0 r_S0 ξ (θ_cp ξ)).det)
    (hd_sbs : ∀ ξ ∈ L_B, sbsDistance r_B0 r_S0 ξ (θ_cp ξ) ≠ 0)
    (hφ_d : ∀ ξ ∈ L_B, DifferentiableAt ℝ (deriv φ_RF2) (sbsDistance r_B0 r_S0 ξ (θ_cp ξ))) :
    (∫ ξ in L_B, deriv (fun ε : ℝ ↦
        let r_Bε := fun s ↦ r_B0 s + ε • Δu_B s
        let φε := fun s ↦ φ s + ε • Δφ s
        let a₂ε := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
          (beamUnitTangent r_Bε s) (φε s)
        let a₃ε := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
          (beamUnitTangent r_Bε s) (φε s)
        beamVirtualWorkIntegrand E μ_B A_B (beamMetricScalar R_B ξ) (beamJacobian R_B ξ)
          (beamAxialStrain R_B r_Bε ξ)
          (beamTorsionalStrain (beamTorsion A_2 A_3 ξ) (beamTorsion a₂ε a₃ε ξ))
          (beamBendingStrain2 R_B A_3 r_Bε a₃ε ξ)
          (beamBendingStrain3 R_B A_2 r_Bε a₂ε ξ)
          (beamAxialStrainVariation r_Bε δu_B ξ)
          (beamTorsionVariation (beamUnitTangent R_B) r_Bε a₂ε a₃ε δu_B δφ ξ)
          (beamBendingStrain2Variation (beamUnitTangent R_B ξ) r_Bε a₂ε a₃ε δu_B (δφ ξ) ξ)
          (beamBendingStrain3Variation (beamUnitTangent R_B ξ) r_Bε a₂ε a₃ε δu_B (δφ ξ) ξ)) 0) +
    (∫ θ in A_S, deriv (fun ε : ℝ ↦
        shellVirtualWorkIntegrand h_S (shellConstitutiveTensor μ_S ν_S (invFirstFundForm R_S θ))
          R_S (fun q ↦ r_S0 q + ε • Δu_S q) δu_S θ) 0) -
    deriv (fun ε : ℝ ↦
      beamPointMomentVirtualWork M (beamUnitTangent R_B ξ_c)
        (fun s ↦ r_B0 s + ε • Δu_B s) δu_B (δφ ξ_c) ξ_c) 0 +
    (∫ ξ in L_B, deriv (fun ε : ℝ ↦
        sbsVirtualWorkIntegrand_RF2 φ_RF2 (fun s ↦ r_B0 s + ε • Δu_B s) δu_B
          (fun q ↦ r_S0 q + ε • Δu_S q) δu_S ξ (θcp ξ ε) * ‖deriv R_B ξ‖) 0) =
      coupledTangentStiffness_RF2 E μ_B h_S μ_S ν_S L_B A_B A_S R_B A_2 A_3 R_S M ξ_c φ_RF2
        r_B0 δu_B Δu_B φ δφ Δφ r_S0 δu_S Δu_S θ_cp := by
  have hbeam := setIntegral_deriv_beamVirtualWorkIntegrand_eq_beamTangentStiffness E μ_B A_B hL
    hA2 hA3 hT htriad hr_Bev hΔu_Bev ha1 hΔu1 hφ hΔφ hregB hd_sr (δu_B := δu_B) (δφ := δφ)
  have hshell := setIntegral_deriv_shellVirtualWorkIntegrand_eq_shellTangentStiffness h_S μ_S ν_S
    hA R_S hr_S_dom hΔu_S_dom hncS_dom (δu := δu_S)
  have hmom := (hasDerivAt_beamPointMomentVirtualWork (M := M) (T := beamUnitTangent R_B ξ_c)
    hr_c hΔu_c hreg_c hd_c (δu_B := δu_B) (δφ := δφ ξ_c)).deriv
  have hsbs :
      (∫ ξ in L_B, deriv (fun ε : ℝ ↦
          sbsVirtualWorkIntegrand_RF2 φ_RF2 (fun s ↦ r_B0 s + ε • Δu_B s) δu_B
            (fun q ↦ r_S0 q + ε • Δu_S q) δu_S ξ (θcp ξ ε) * ‖deriv R_B ξ‖) 0) =
        sbsTangentStiffness_RF2 L_B R_B φ_RF2 r_B0 δu_B Δu_B r_S0 δu_S Δu_S θ_cp := by
    rw [sbsTangentStiffness_RF2_def]
    exact setIntegral_congr_fun hL fun ξ hξ ↦
      ((hasDerivAt_sbsVirtualWorkIntegrand_RF2 r_B0 δu_B Δu_B ξ (horth ξ hξ) (hθ0 ξ hξ)
        (hr_Scp ξ hξ) (hΔu_Scp ξ hξ) (hδu_Scp ξ hξ) (hθ ξ hξ) (hdet ξ hξ) (hd_sbs ξ hξ)
        (hφ_d ξ hξ).hasDerivAt).mul_const ‖deriv R_B ξ‖).deriv
  rw [coupledTangentStiffness_RF2_def, hbeam, hshell, hmom, hsbs]

/-- **Integrated consistent linearization of the coupled RF1 virtual work:** integrating the
`ε = 0` directional derivatives of the beam, shell, point-moment, and RF1 SBS virtual work terms
along `(r_B0 + ε • Δu_B, φ + ε • Δφ, r_S0 + ε • Δu_S)` with moving closest point `θcp ξ ε`
yields `coupledTangentStiffness_RF1`. -/
theorem coupledTangentStiffness_RF1_eq_sum_derivs (E μ_B h_S μ_S ν_S : ℝ)
    {L_B : Set ℝ} (hL : MeasurableSet L_B) (A_B : Set ℝ²) {A_S : Set ℝ²} (hA : MeasurableSet A_S)
    {R_B A_2 A_3 : ℝ → ℝ³} (R_S : ℝ² → ℝ³) (M : ℝ³) (ξ_c : ℝ)
    (φ_SBS φ_dc_red : ℝ × ℝ → ℝ)
    {r_B0 δu_B Δu_B : ℝ → ℝ³} {φ δφ Δφ : ℝ → ℝ}
    {r_S0 δu_S Δu_S : ℝ² → ℝ³} {θcp : ℝ → ℝ → ℝ²} {θ_cp : ℝ → ℝ²}
    (hA2 : ∀ ξ ∈ L_B, DifferentiableAt ℝ A_2 ξ) (hA3 : ∀ ξ ∈ L_B, DifferentiableAt ℝ A_3 ξ)
    (hT : ∀ ξ ∈ L_B, DifferentiableAt ℝ (beamUnitTangent R_B) ξ)
    (htriad : ∀ ξ ∈ L_B,
      ∀ᶠ s in 𝓝 ξ, IsPositivelyOrientedTriad (beamUnitTangent R_B s) (A_2 s) (A_3 s))
    (hr_Bev : ∀ ξ ∈ L_B, ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ r_B0 s)
    (hΔu_Bev : ∀ ξ ∈ L_B, ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ Δu_B s)
    (ha1 : ∀ ξ ∈ L_B, DifferentiableAt ℝ (beamTangentVec r_B0) ξ)
    (hΔu1 : ∀ ξ ∈ L_B, DifferentiableAt ℝ (beamTangentVec Δu_B) ξ)
    (hφ : ∀ ξ ∈ L_B, DifferentiableAt ℝ φ ξ) (hΔφ : ∀ ξ ∈ L_B, DifferentiableAt ℝ Δφ ξ)
    (hregB : ∀ ξ ∈ L_B, beamTangentVec r_B0 ξ ≠ 0)
    (hd_sr : ∀ ξ ∈ L_B, srDenom (beamUnitTangent R_B ξ) (beamUnitTangent r_B0 ξ) ≠ 0)
    (hr_S_dom : ∀ θ ∈ A_S, ContDiffAt ℝ 2 r_S0 θ)
    (hΔu_S_dom : ∀ θ ∈ A_S, ContDiffAt ℝ 2 Δu_S θ)
    (hncS_dom : ∀ θ ∈ A_S, normalCross r_S0 θ ≠ 0)
    (hr_c : DifferentiableAt ℝ r_B0 ξ_c) (hΔu_c : DifferentiableAt ℝ Δu_B ξ_c)
    (hreg_c : beamTangentVec r_B0 ξ_c ≠ 0)
    (hd_c : srDenom (beamUnitTangent R_B ξ_c) (beamUnitTangent r_B0 ξ_c) ≠ 0)
    (horth : ∀ ξ ∈ L_B, ∀ᶠ ε in 𝓝 (0 : ℝ),
      IsClosestPointOrthogonal (fun s ↦ r_B0 s + ε • Δu_B s)
        (fun q ↦ r_S0 q + ε • Δu_S q) ξ (θcp ξ ε))
    (hθ0 : ∀ ξ ∈ L_B, θcp ξ 0 = θ_cp ξ)
    (hr_Scp : ∀ ξ ∈ L_B, ContDiffAt ℝ 2 r_S0 (θ_cp ξ))
    (hΔu_Scp : ∀ ξ ∈ L_B, ContDiffAt ℝ 1 Δu_S (θ_cp ξ))
    (hδu_Scp : ∀ ξ ∈ L_B, DifferentiableAt ℝ δu_S (θ_cp ξ))
    (hθ : ∀ ξ ∈ L_B, DifferentiableAt ℝ (θcp ξ) (0 : ℝ))
    (hdet : ∀ ξ ∈ L_B, IsUnit (sbsShiftTensor r_B0 r_S0 ξ (θ_cp ξ)).det)
    (hd_sbs : ∀ ξ ∈ L_B, sbsDistance r_B0 r_S0 ξ (θ_cp ξ) ≠ 0)
    (habs : ∀ ξ ∈ L_B,
      |⟪‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ, sbsNormal r_B0 r_S0 ξ (θ_cp ξ)⟫| < 1)
    (hφd_diff : ∀ ξ ∈ L_B, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ φ_SBS p (1, 0))
      (sbsDistance r_B0 r_S0 ξ (θ_cp ξ),
        sbsCosAngle (‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ) (sbsNormal r_B0 r_S0 ξ (θ_cp ξ))))
    (hφ_dc : ∀ ξ ∈ L_B,
      let d := sbsDistance r_B0 r_S0 ξ (θ_cp ξ)
      let c := sbsCosAngle (‖deriv r_B0 ξ‖⁻¹ • deriv r_B0 ξ) (sbsNormal r_B0 r_S0 ξ (θ_cp ξ))
      fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ φ_SBS p (1, 0)) (d, c) (0, 1) =
        φ_dc_red (d, c) * c) :
    let φ_d : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ φ_SBS p (1, 0)
    let φ_dd : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ fderiv ℝ φ_SBS q (1, 0)) p (1, 0)
    (∫ ξ in L_B, deriv (fun ε : ℝ ↦
        let r_Bε := fun s ↦ r_B0 s + ε • Δu_B s
        let φε := fun s ↦ φ s + ε • Δφ s
        let a₂ε := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
          (beamUnitTangent r_Bε s) (φε s)
        let a₃ε := fun s ↦ beamDirector3 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
          (beamUnitTangent r_Bε s) (φε s)
        beamVirtualWorkIntegrand E μ_B A_B (beamMetricScalar R_B ξ) (beamJacobian R_B ξ)
          (beamAxialStrain R_B r_Bε ξ)
          (beamTorsionalStrain (beamTorsion A_2 A_3 ξ) (beamTorsion a₂ε a₃ε ξ))
          (beamBendingStrain2 R_B A_3 r_Bε a₃ε ξ)
          (beamBendingStrain3 R_B A_2 r_Bε a₂ε ξ)
          (beamAxialStrainVariation r_Bε δu_B ξ)
          (beamTorsionVariation (beamUnitTangent R_B) r_Bε a₂ε a₃ε δu_B δφ ξ)
          (beamBendingStrain2Variation (beamUnitTangent R_B ξ) r_Bε a₂ε a₃ε δu_B (δφ ξ) ξ)
          (beamBendingStrain3Variation (beamUnitTangent R_B ξ) r_Bε a₂ε a₃ε δu_B (δφ ξ) ξ)) 0) +
    (∫ θ in A_S, deriv (fun ε : ℝ ↦
        shellVirtualWorkIntegrand h_S (shellConstitutiveTensor μ_S ν_S (invFirstFundForm R_S θ))
          R_S (fun q ↦ r_S0 q + ε • Δu_S q) δu_S θ) 0) -
    deriv (fun ε : ℝ ↦
      beamPointMomentVirtualWork M (beamUnitTangent R_B ξ_c)
        (fun s ↦ r_B0 s + ε • Δu_B s) δu_B (δφ ξ_c) ξ_c) 0 +
    (∫ ξ in L_B, deriv (fun ε : ℝ ↦
        sbsVirtualWorkIntegrand_RF1 φ_SBS (fun s ↦ r_B0 s + ε • Δu_B s) δu_B
          (fun q ↦ r_S0 q + ε • Δu_S q) δu_S ξ (θcp ξ ε) * ‖deriv R_B ξ‖) 0) =
      coupledTangentStiffness_RF1 E μ_B h_S μ_S ν_S L_B A_B A_S R_B A_2 A_3 R_S M ξ_c
        φ_d φ_dd φ_dc_red r_B0 δu_B Δu_B φ δφ Δφ r_S0 δu_S Δu_S θ_cp := by
  have hbeam := setIntegral_deriv_beamVirtualWorkIntegrand_eq_beamTangentStiffness E μ_B A_B hL
    hA2 hA3 hT htriad hr_Bev hΔu_Bev ha1 hΔu1 hφ hΔφ hregB hd_sr (δu_B := δu_B) (δφ := δφ)
  have hshell := setIntegral_deriv_shellVirtualWorkIntegrand_eq_shellTangentStiffness h_S μ_S ν_S
    hA R_S hr_S_dom hΔu_S_dom hncS_dom (δu := δu_S)
  have hmom := (hasDerivAt_beamPointMomentVirtualWork (M := M) (T := beamUnitTangent R_B ξ_c)
    hr_c hΔu_c hreg_c hd_c (δu_B := δu_B) (δφ := δφ ξ_c)).deriv
  have hsbs :
      (∫ ξ in L_B, deriv (fun ε : ℝ ↦
          sbsVirtualWorkIntegrand_RF1 φ_SBS (fun s ↦ r_B0 s + ε • Δu_B s) δu_B
            (fun q ↦ r_S0 q + ε • Δu_S q) δu_S ξ (θcp ξ ε) * ‖deriv R_B ξ‖) 0) =
        sbsTangentStiffness_RF1 L_B R_B (fun p ↦ fderiv ℝ φ_SBS p (1, 0))
          (fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ fderiv ℝ φ_SBS q (1, 0)) p (1, 0))
          φ_dc_red r_B0 δu_B Δu_B r_S0 δu_S Δu_S θ_cp := by
    rw [sbsTangentStiffness_RF1_def]
    exact setIntegral_congr_fun hL fun ξ hξ ↦
      ((hasDerivAt_sbsVirtualWorkIntegrand_RF1 r_B0 δu_B Δu_B ξ (horth ξ hξ) (hθ0 ξ hξ)
        (hr_Bev ξ hξ).self_of_nhds (hΔu_Bev ξ hξ).self_of_nhds (hregB ξ hξ) (hr_Scp ξ hξ)
        (hΔu_Scp ξ hξ) (hδu_Scp ξ hξ) (hθ ξ hξ) (hdet ξ hξ) (hd_sbs ξ hξ) (habs ξ hξ)
        (hφd_diff ξ hξ) (hφ_dc ξ hξ)).mul_const ‖deriv R_B ξ‖).deriv
  dsimp only
  rw [coupledTangentStiffness_RF1_def, hbeam, hshell, hmom, hsbs]

/-- **Non-symmetry of the coupled RF1 tangent stiffness operator even at zero point moment.**
On the smooth regular straight reference beam `R_B(ξ) = (ξ, 0, d)` with deformed tilted beam
`r_B(ξ) = (ξ, 0, d + ξ)` above the flat shell `R_S = r_S = flatPlaneParam` interacting via the
analytical `m = 6` disk–infinite-plate law `diskPlateLaw6` (for any `0 < R_disk`, `0 < h_plate`,
`R_disk / √2 + h_plate / 2 < d`), the smooth perturbations `δu_B(ξ) = e₃, δφ = 0, δu_S = 0` and
`Δu_B(ξ) = ξ • e₃, Δφ = 0, Δu_S = 0` break `(δ, Δ)` symmetry of
`coupledTangentStiffnessIntegrand_RF1` at `(ξ, θ) = (0, 0)`. -/
theorem coupledTangentStiffnessIntegrand_RF1_not_symm (E μ_B h_S μ_S ν_S : ℝ)
    (A_B : Set ℝ²) {R_disk h_plate d : ℝ} (hR : 0 < R_disk) (hh : 0 < h_plate)
    (hgap : R_disk / √2 + h_plate / 2 < d) (φ_d φ_dd : ℝ) :
    let R_B : ℝ → ℝ³ := fun ξ ↦ toLp 2 ![ξ, 0, d]
    let A_2 : ℝ → ℝ³ := fun _ ↦ EuclideanSpace.single 1 1
    let A_3 : ℝ → ℝ³ := fun _ ↦ EuclideanSpace.single 2 1
    let r_B : ℝ → ℝ³ := fun ξ ↦ toLp 2 ![ξ, 0, d + ξ]
    let R_S : ℝ² → ℝ³ := flatPlaneParam
    let r_S : ℝ² → ℝ³ := flatPlaneParam
    let δu_B : ℝ → ℝ³ := fun _ ↦ EuclideanSpace.single 2 1
    let Δu_B : ℝ → ℝ³ := fun ξ ↦ ξ • (EuclideanSpace.single 2 1 : ℝ³)
    let φ : ℝ → ℝ := fun _ ↦ 0
    let δφ : ℝ → ℝ := fun _ ↦ 0
    let Δφ : ℝ → ℝ := fun _ ↦ 0
    let δu_S : ℝ² → ℝ³ := fun _ ↦ 0
    let Δu_S : ℝ² → ℝ³ := fun _ ↦ 0
    let t₀ := ‖deriv r_B 0‖⁻¹ • deriv r_B 0
    let n₀ := sbsNormal r_B r_S 0 0
    let c₀ := sbsCosAngle t₀ n₀
    let w_d := sbsWd (sbsDiskPlateReducedMixedDeriv R_disk (sbsDistance r_B r_S 0 0) c₀ h_plate)
      t₀ n₀
    ContDiff ℝ (⊤ : ℕ∞) R_B ∧ ContDiff ℝ (⊤ : ℕ∞) r_B ∧
      ContDiff ℝ (⊤ : ℕ∞) R_S ∧ ContDiff ℝ (⊤ : ℕ∞) r_S ∧
      IsPositivelyOrientedTriad (beamUnitTangent R_B 0) (A_2 0) (A_3 0) ∧
      srDenom (beamUnitTangent R_B 0) t₀ ≠ 0 ∧
      IsClosestPointOrthogonal r_B r_S 0 0 ∧
      0 < |⟪t₀, n₀⟫| ∧ |⟪t₀, n₀⟫| < 1 ∧
      R_disk ^ 2 * c₀ ^ 2 < (sbsDistance r_B r_S 0 0 - h_plate / 2) ^ 2 ∧
      coupledTangentStiffnessIntegrand_RF1 E μ_B h_S μ_S ν_S A_B R_B A_2 A_3 R_S φ_d φ_dd w_d
          r_B δu_B Δu_B φ δφ Δφ r_S δu_S Δu_S 0 0 ≠
        coupledTangentStiffnessIntegrand_RF1 E μ_B h_S μ_S ν_S A_B R_B A_2 A_3 R_S φ_d φ_dd w_d
          r_B Δu_B δu_B φ Δφ δφ r_S Δu_S δu_S 0 0 := by
  intro R_B A_2 A_3 r_B R_S r_S δu_B Δu_B φ δφ Δφ δu_S Δu_S t₀ n₀ c₀ w_d
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hRB_fun : R_B = fun ξ : ℝ ↦ d • e2 + ξ • e0 := by
    funext ξ; ext k; fin_cases k <;> simp [R_B, e0, e2]
  have hRB_smooth : ContDiff ℝ (⊤ : ℕ∞) R_B := by
    rw [hRB_fun]; exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hRB_tan : ∀ s : ℝ, beamTangentVec R_B s = e0 := fun s ↦ by
    rw [beamTangentVec_def, hRB_fun]
    simpa using (((hasDerivAt_id s).smul_const e0).const_add (d • e2)).deriv
  have hRB_j : ∀ s : ℝ, beamJacobian R_B s = 1 := fun s ↦ by
    rw [beamJacobian_def, hRB_tan s, norm_single3 0]
  have hRB_ut : beamUnitTangent R_B = fun _ ↦ e0 := by
    funext s; rw [beamUnitTangent_def, hRB_j s, hRB_tan s, inv_one, one_smul]
  have hT_norm : ∀ᶠ s in 𝓝 (0 : ℝ), ‖beamUnitTangent R_B s‖ = 1 :=
    Eventually.of_forall fun s ↦ by rw [hRB_ut, norm_single3 0]
  have hT_diff : DifferentiableAt ℝ (beamUnitTangent R_B) 0 := by
    rw [hRB_ut]; exact differentiableAt_const e0
  have htriad : IsPositivelyOrientedTriad (beamUnitTangent R_B 0) (A_2 0) (A_3 0) := by
    rw [hRB_ut]
    refine ⟨norm_single3 0, norm_single3 1, norm_single3 2,
      by simpa [e0, A_2] using inner_single3 0 1,
      by simpa [e0, A_3] using inner_single3 0 2,
      by simpa [A_2, A_3] using inner_single3 1 2, ?_⟩
    ext i; fin_cases i <;> simp [e0, A_2, A_3, beamCross_apply, cross_apply]
  have hrB_fun : r_B = fun ξ : ℝ ↦ d • e2 + ξ • (e0 + e2) := by
    funext ξ; ext k; fin_cases k <;> simp [r_B, e0, e2]
  have hrB_tan : beamTangentVec r_B = fun _ ↦ e0 + e2 := by
    funext ξ; rw [beamTangentVec_def, hrB_fun]
    simpa using (((hasDerivAt_id ξ).smul_const (e0 + e2)).const_add (d • e2)).deriv
  have ha1 : DifferentiableAt ℝ (beamTangentVec r_B) 0 := by
    rw [hrB_tan]; exact differentiableAt_const _
  have hreg_rB : beamTangentVec r_B 0 ≠ 0 := by
    intro h0
    have hz : (beamTangentVec r_B 0).ofLp 0 = 0 := congr_arg (fun v : ℝ³ ↦ v.ofLp 0) h0
    rw [hrB_tan] at hz; simp [e0, e2] at hz
  have hrB_norm0 : ‖deriv r_B 0‖ = √2 := by
    change ‖beamTangentVec r_B 0‖ = √2
    rw [hrB_tan, ← Real.sqrt_sq (norm_nonneg (e0 + e2))]
    congr 1
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [e0, e2]; norm_num
  have hsr : srDenom (beamUnitTangent R_B 0) t₀ ≠ 0 := by
    rw [srDenom_def, hRB_ut]
    change 1 + ⟪e0, ‖deriv r_B 0‖⁻¹ • beamTangentVec r_B 0⟫ ≠ 0
    rw [hrB_tan, hrB_norm0, real_inner_smul_right, inner_add_right, inner_single3_self 0,
      inner_single3_ne (by decide : (0 : Fin 3) ≠ 2), add_zero, mul_one]
    have hpos : 0 < (√2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    linarith
  obtain ⟨hrB_smooth, hrS_smooth, horth, htn_pos, htn_lt, hgap_sq, hsbs_ne⟩ :=
    sbsTangentStiffnessIntegrand_RF1_not_symm hR hh hgap φ_d φ_dd
  have hbeam_symm := beamTangentStiffnessIntegrand_symm E μ_B A_B δu_B Δu_B φ δφ Δφ
    hT_norm hT_diff ha1 hreg_rB hsr htriad
  have hshell_symm := shellTangentStiffnessIntegrand_symm h_S μ_S ν_S R_S r_S δu_S Δu_S 0
  refine ⟨hRB_smooth, hrB_smooth, hrS_smooth, hrS_smooth, htriad, hsr, horth, htn_pos, htn_lt,
    hgap_sq, ?_⟩
  intro heq
  rw [coupledTangentStiffnessIntegrand_RF1_def, coupledTangentStiffnessIntegrand_RF1_def,
    hRB_j 0, mul_one, mul_one, hbeam_symm, hshell_symm] at heq
  exact hsbs_ne (by linarith)

/-! ### Section 3: Joint non-degenerate curved-shell and curved-3D-beam witness -/

/-- **Joint non-vacuity witness on a curved Kirchhoff–Love shell and curved 3D Bernoulli–Euler
beam:** with `h_S = 1 / 5`, `μ_S = 1`, `ν_S = 1 / 4`, `R_disk = 1 / 2`, curved elliptic-paraboloid
shells `R_S(θ) = (θ₀, θ₁, -(θ₀² + θ₁²)/4)` and `r_S(θ) = (2 θ₀, θ₁, -(θ₀² + θ₁²)/2)`, straight
regular reference beam `R_B(ξ) = (ξ, 0, 3)` with positively oriented triad, curved twisted
deformed 3D beam `r_B(ξ) = (ξ, ξ²/2, 3 + ξ/2)` and `φ(ξ) = ξ`, all coupled variational,
constitutive, closest-point, shift-tensor, tilt, and `diskPlateLaw6` non-contact conditions hold
simultaneously at `(ξ, θ₀) = (0, 0)`. -/
theorem coupledSystem_curvedShell_curvedBeam_nonvacuous :
    let h_S : ℝ := 1 / 5
    let μ_S : ℝ := 1
    let ν_S : ℝ := 1 / 4
    let R_disk : ℝ := 1 / 2
    let R_S : ℝ² → ℝ³ := fun θ ↦ toLp 2 ![θ 0, θ 1, -(θ 0 ^ 2 + θ 1 ^ 2) / 4]
    let r_S : ℝ² → ℝ³ := fun θ ↦ toLp 2 ![2 * θ 0, θ 1, -(θ 0 ^ 2 + θ 1 ^ 2) / 2]
    let R_B : ℝ → ℝ³ := fun ξ ↦ toLp 2 ![ξ, 0, 3]
    let A_2 : ℝ → ℝ³ := fun _ ↦ EuclideanSpace.single 1 1
    let A_3 : ℝ → ℝ³ := fun _ ↦ EuclideanSpace.single 2 1
    let r_B : ℝ → ℝ³ := fun ξ ↦ toLp 2 ![ξ, ξ ^ 2 / 2, 3 + ξ / 2]
    let φ : ℝ → ℝ := fun ξ ↦ ξ
    let a₂ := fun s ↦ beamDirector2 (A_2 s) (A_3 s) (beamUnitTangent R_B s)
      (beamUnitTangent r_B s) (φ s)
    let t₀ := beamUnitTangent r_B 0
    let d₀ := sbsDistance r_B r_S 0 0
    let n₀ := sbsNormal r_B r_S 0 0
    let c₀ := sbsCosAngle t₀ n₀
    0 < h_S ∧ 0 < μ_S ∧ -1 < ν_S ∧ ν_S < 1 ∧ 0 < R_disk ∧
      ContDiff ℝ (⊤ : ℕ∞) R_S ∧ ContDiff ℝ (⊤ : ℕ∞) r_S ∧
      ContDiff ℝ (⊤ : ℕ∞) R_B ∧ ContDiff ℝ (⊤ : ℕ∞) r_B ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
      normalCross R_S 0 ≠ 0 ∧ normalCross r_S 0 ≠ 0 ∧
      secondFundFormMat R_S 0 ≠ 0 ∧ secondFundFormMat r_S 0 ≠ 0 ∧
      shellMembraneStrain R_S r_S 0 ≠ 0 ∧ shellBendingStrain R_S r_S 0 ≠ 0 ∧
      beamTangentVec R_B 0 ≠ 0 ∧ beamTangentVec r_B 0 ≠ 0 ∧
      deriv (beamTangentVec r_B) 0 ≠ 0 ∧
      beamAxialStrain R_B r_B 0 ≠ 0 ∧ beamBendingStrain3 R_B A_2 r_B a₂ 0 ≠ 0 ∧
      IsPositivelyOrientedTriad (beamUnitTangent R_B 0) (A_2 0) (A_3 0) ∧
      srDenom (beamUnitTangent R_B 0) t₀ ≠ 0 ∧
      IsClosestPointOrthogonal r_B r_S 0 0 ∧
      IsUnit (sbsShiftTensor r_B r_S 0 0).det ∧
      R_disk + h_S / 2 < d₀ ∧ 0 < |⟪t₀, n₀⟫| ∧ |⟪t₀, n₀⟫| < 1 ∧
      R_disk ^ 2 * c₀ ^ 2 < (d₀ - h_S / 2) ^ 2 ∧
      R_disk ^ 2 * c₀ ^ 2 < (d₀ + h_S / 2) ^ 2 ∧
      0 < diskPlateLaw6 R_disk d₀ c₀ h_S := by
  intro h_S μ_S ν_S R_disk R_S r_S R_B A_2 A_3 r_B φ a₂ t₀ d₀ n₀ c₀
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hRS_fun : R_S = fun θ : ℝ² ↦
      P0 θ • e0 + P1 θ • e1 + (-(1 / 4 : ℝ) * (P0 θ ^ 2 + P1 θ ^ 2)) • e2 := by
    funext θ; ext k; fin_cases k <;> simp [R_S, P0, P1, e0, e1, e2]; ring
  have hrS_fun : r_S = fun θ : ℝ² ↦
      (2 * P0 θ) • e0 + P1 θ • e1 + (-(1 / 2 : ℝ) * (P0 θ ^ 2 + P1 θ ^ 2)) • e2 := by
    funext θ; ext k; fin_cases k <;> simp [r_S, P0, P1, e0, e1, e2]; ring
  have hRS_smooth : ContDiff ℝ (⊤ : ℕ∞) R_S := by
    rw [hRS_fun]
    exact (P0.contDiff.smul contDiff_const).add (P1.contDiff.smul contDiff_const) |>.add
      ((contDiff_const.mul ((P0.contDiff.pow 2).add (P1.contDiff.pow 2))).smul contDiff_const)
  have hrS_smooth : ContDiff ℝ (⊤ : ℕ∞) r_S := by
    rw [hrS_fun]
    exact ((contDiff_const.mul P0.contDiff).smul contDiff_const).add
      (P1.contDiff.smul contDiff_const) |>.add
      ((contDiff_const.mul ((P0.contDiff.pow 2).add (P1.contDiff.pow 2))).smul contDiff_const)
  have hfd_RS : ∀ θ : ℝ², fderiv ℝ R_S θ =
      P0.smulRight e0 + P1.smulRight e1 +
        (-(1 / 2 : ℝ) • (P0 θ • P0 + P1 θ • P1)).smulRight e2 := fun θ ↦ by
    have hq : HasFDerivAt (fun q : ℝ² ↦ -(1 / 4 : ℝ) * (P0 q ^ 2 + P1 q ^ 2))
        (-(1 / 2 : ℝ) • (P0 θ • P0 + P1 θ • P1)) θ := by
      refine (((hasFDerivAt_projSq2 P0 θ).add (hasFDerivAt_projSq2 P1 θ)).const_mul
        (-(1 / 4 : ℝ))).congr_fderiv ?_
      ext v; simp; ring
    have hP0 : HasFDerivAt (fun q : ℝ² ↦ P0 q) P0 θ := P0.hasFDerivAt
    have hP1 : HasFDerivAt (fun q : ℝ² ↦ P1 q) P1 θ := P1.hasFDerivAt
    rw [hRS_fun]
    exact (((hP0.smul_const e0).add (hP1.smul_const e1)).add (hq.smul_const e2)).fderiv
  have hfd_rS : ∀ θ : ℝ², fderiv ℝ r_S θ =
      ((2 : ℝ) • P0).smulRight e0 + P1.smulRight e1 +
        (-(P0 θ • P0 + P1 θ • P1)).smulRight e2 := fun θ ↦ by
    have hq : HasFDerivAt (fun q : ℝ² ↦ -(1 / 2 : ℝ) * (P0 q ^ 2 + P1 q ^ 2))
        (-(P0 θ • P0 + P1 θ • P1)) θ := by
      refine (((hasFDerivAt_projSq2 P0 θ).add (hasFDerivAt_projSq2 P1 θ)).const_mul
        (-(1 / 2 : ℝ))).congr_fderiv ?_
      ext v; simp; ring
    have hP0 : HasFDerivAt (fun q : ℝ² ↦ P0 q) P0 θ := P0.hasFDerivAt
    have hP1 : HasFDerivAt (fun q : ℝ² ↦ P1 q) P1 θ := P1.hasFDerivAt
    rw [hrS_fun]
    exact ((((hP0.const_mul 2).smul_const e0).add (hP1.smul_const e1)).add
      (hq.smul_const e2)).fderiv
  have hRS_t0 : ∀ q : ℝ², paramTangent R_S q 0 = e0 + (-(1 / 2 : ℝ) * P0 q) • e2 := fun q ↦ by
    rw [paramTangent_def, hfd_RS q]; simp [P0, P1, e0, e1, e2]
  have hRS_t1 : ∀ q : ℝ², paramTangent R_S q 1 = e1 + (-(1 / 2 : ℝ) * P1 q) • e2 := fun q ↦ by
    rw [paramTangent_def, hfd_RS q]; simp [P0, P1, e0, e1, e2]
  have hrS_t0 : ∀ q : ℝ², paramTangent r_S q 0 = (2 : ℝ) • e0 + ((-1 : ℝ) * P0 q) • e2 :=
    fun q ↦ by rw [paramTangent_def, hfd_rS q]; simp [P0, P1, e0, e1, e2]
  have hrS_t1 : ∀ q : ℝ², paramTangent r_S q 1 = e1 + ((-1 : ℝ) * P1 q) • e2 := fun q ↦ by
    rw [paramTangent_def, hfd_rS q]; simp [P0, P1, e0, e1, e2]
  have hRS_t0_0 : paramTangent R_S 0 0 = e0 := by simp [hRS_t0, P0]
  have hRS_t1_0 : paramTangent R_S 0 1 = e1 := by simp [hRS_t1, P1]
  have hrS_t0_0 : paramTangent r_S 0 0 = (2 : ℝ) • e0 := by simp [hrS_t0, P0]
  have hrS_t1_0 : paramTangent r_S 0 1 = e1 := by simp [hrS_t1, P1]
  have hRS_nc : normalCross R_S 0 = e2 := by
    rw [normalCross_def, hRS_t0_0, hRS_t1_0]
    exact ext_ofLp3 fun i ↦ by fin_cases i <;> simp [cross_apply, e0, e1, e2]
  have hrS_nc : normalCross r_S 0 = (2 : ℝ) • e2 := by
    rw [normalCross_def, hrS_t0_0, hrS_t1_0]
    exact ext_ofLp3 fun i ↦ by fin_cases i <;> simp [cross_apply, e0, e1, e2]
  have hRS_nc_ne : normalCross R_S 0 ≠ 0 := by rw [hRS_nc]; simp [e2]
  have hrS_nc_ne : normalCross r_S 0 ≠ 0 := by
    intro h0
    have hz : (normalCross r_S 0).ofLp 2 = 0 := congr_arg (fun v : ℝ³ ↦ v.ofLp 2) h0
    rw [hrS_nc] at hz; simp [e2] at hz
  have hRS_un : unitNormal R_S 0 = e2 := by
    rw [unitNormal_def, hRS_nc, norm_single3 2, inv_one, one_smul]
  have hrS_un : unitNormal r_S 0 = e2 := by
    rw [unitNormal_def, hrS_nc, norm_smul, Real.norm_of_nonneg (by norm_num), norm_single3 2,
      mul_one, smul_smul]
    norm_num
  have hRS_d00 : paramSecondDeriv R_S 0 0 0 = (-(1 / 2 : ℝ)) • e2 := by
    rw [paramSecondDeriv_def, show (fun q ↦ paramTangent R_S q 0) = _ from funext hRS_t0,
      fderiv_const_add_smul_clm]
    simp [P0]
  have hrS_d00 : paramSecondDeriv r_S 0 0 0 = -e2 := by
    rw [paramSecondDeriv_def, show (fun q ↦ paramTangent r_S q 0) = _ from funext hrS_t0,
      fderiv_const_add_smul_clm]
    simp [P0]
  have hrS_d11 : paramSecondDeriv r_S 0 1 1 = -e2 := by
    rw [paramSecondDeriv_def, show (fun q ↦ paramTangent r_S q 1) = _ from funext hrS_t1,
      fderiv_const_add_smul_clm]
    simp [P1]
  have hrS_d01 : paramSecondDeriv r_S 0 0 1 = 0 := by
    rw [paramSecondDeriv_def, show (fun q ↦ paramTangent r_S q 1) = _ from funext hrS_t1,
      fderiv_const_add_smul_clm]
    simp [P1]
  have hrS_d10 : paramSecondDeriv r_S 0 1 0 = 0 := by
    rw [paramSecondDeriv_def, show (fun q ↦ paramTangent r_S q 0) = _ from funext hrS_t0,
      fderiv_const_add_smul_clm]
    simp [P0]
  have hRS_sff_ne : secondFundFormMat R_S 0 ≠ 0 := by
    intro h0
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    rw [secondFundFormMat_apply, hRS_d00, hRS_un, real_inner_smul_left, inner_single3_self 2] at h00
    norm_num at h00
  have hrS_sff_ne : secondFundFormMat r_S 0 ≠ 0 := by
    intro h0
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    rw [secondFundFormMat_apply, hrS_d00, hrS_un, inner_neg_left, inner_single3_self 2] at h00
    norm_num at h00
  have hS_mem_ne : shellMembraneStrain R_S r_S 0 ≠ 0 := by
    intro h0
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    rw [shellMembraneStrain_apply, firstFundForm_apply, firstFundForm_apply, hrS_t0_0, hRS_t0_0,
      real_inner_smul_left, real_inner_smul_right, inner_single3_self 0] at h00
    norm_num at h00
  have hS_bend_ne : shellBendingStrain R_S r_S 0 ≠ 0 := by
    intro h0
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    rw [shellBendingStrain_apply, secondFundFormMat_apply, secondFundFormMat_apply, hrS_d00,
      hRS_d00, hrS_un, hRS_un, inner_neg_left, real_inner_smul_left, inner_single3_self 2] at h00
    norm_num at h00
  -- Beam geometry and strains
  have hRB_fun : R_B = fun ξ : ℝ ↦ (3 : ℝ) • e2 + ξ • e0 := by
    funext ξ; ext k; fin_cases k <;> simp [R_B, e0, e2]
  have hrB_fun : r_B = fun ξ : ℝ ↦
      (3 : ℝ) • e2 + ξ • (e0 + (1 / 2 : ℝ) • e2) + (ξ ^ 2 / 2) • e1 := by
    funext ξ; ext k; fin_cases k <;> simp [r_B, e0, e1, e2]; ring
  have hRB_smooth : ContDiff ℝ (⊤ : ℕ∞) R_B := by
    rw [hRB_fun]; exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hrB_smooth : ContDiff ℝ (⊤ : ℕ∞) r_B := by
    rw [hrB_fun]
    exact (contDiff_const.add (contDiff_id.smul contDiff_const)).add
      (((contDiff_id.pow 2).div_const 2).smul contDiff_const)
  have hRB_tan : ∀ s : ℝ, beamTangentVec R_B s = e0 := fun s ↦ by
    rw [beamTangentVec_def, hRB_fun]
    simpa using (((hasDerivAt_id s).smul_const e0).const_add ((3 : ℝ) • e2)).deriv
  have hRB_tan_0 : beamTangentVec R_B 0 = e0 := hRB_tan 0
  have hRB_tan_ne : beamTangentVec R_B 0 ≠ 0 := by rw [hRB_tan_0]; simp [e0]
  have hRB_ut : beamUnitTangent R_B 0 = e0 := by
    rw [beamUnitTangent_def, beamJacobian_def, hRB_tan_0, norm_single3 0, inv_one, one_smul]
  have hrB_tan_all : ∀ ξ : ℝ, beamTangentVec r_B ξ = e0 + (1 / 2 : ℝ) • e2 + ξ • e1 := fun ξ ↦ by
    have h1 := ((hasDerivAt_id ξ).smul_const (e0 + (1 / 2 : ℝ) • e2)).const_add ((3 : ℝ) • e2)
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) ξ ξ := by
      simpa using (hasDerivAt_pow 2 ξ).div_const 2
    rw [beamTangentVec_def, hrB_fun]
    simpa only [Pi.add_def, id_eq, one_smul] using (h1.add (hp.smul_const e1)).deriv
  have hrB_tan_0 : beamTangentVec r_B 0 = e0 + (1 / 2 : ℝ) • e2 := by
    rw [hrB_tan_all 0]; simp
  have hrB_tan_ne : beamTangentVec r_B 0 ≠ 0 := by
    intro h0
    have hz : (beamTangentVec r_B 0).ofLp 0 = 0 := congr_arg (fun v : ℝ³ ↦ v.ofLp 0) h0
    rw [hrB_tan_0] at hz; simp [e0, e2] at hz
  have hrB_d2 : deriv (beamTangentVec r_B) 0 = e1 := by
    rw [show beamTangentVec r_B = fun ξ : ℝ ↦ e0 + (1 / 2 : ℝ) • e2 + ξ • e1 from
      funext hrB_tan_all]
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e1).const_add (e0 + (1 / 2 : ℝ) • e2)).deriv
  have hrB_d2_ne : deriv (beamTangentVec r_B) 0 ≠ 0 := by rw [hrB_d2]; simp [e1]
  have hrB_m0 : beamMetricScalar r_B 0 = 5 / 4 := by
    rw [beamMetricScalar_def, hrB_tan_0, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      inner_single3_self 0, inner_single3_ne (by decide : (0 : Fin 3) ≠ 2),
      inner_single3_ne (by decide : (2 : Fin 3) ≠ 0), inner_single3_self 2]
    norm_num
  have hRB_m0 : beamMetricScalar R_B 0 = 1 := by
    rw [beamMetricScalar_def, hRB_tan_0, inner_single3 0 0]; norm_num
  have hB_ax_ne : beamAxialStrain R_B r_B 0 ≠ 0 := by
    rw [beamAxialStrain_apply, hrB_m0, hRB_m0]; norm_num
  have hrB_j0 : beamJacobian r_B 0 = √(5 / 4) := by rw [beamJacobian_eq_sqrt, hrB_m0]
  have ht₀_eq : t₀ = (√(5 / 4))⁻¹ • (e0 + (1 / 2 : ℝ) • e2) := by
    dsimp only [t₀]; rw [beamUnitTangent_def, hrB_j0, hrB_tan_0]
  have hsqrt54_pos : 0 < √(5 / 4) := Real.sqrt_pos.mpr (by norm_num)
  have ht₀_dot_e0 : ⟪e0, t₀⟫ = (√(5 / 4))⁻¹ := by
    rw [ht₀_eq, real_inner_smul_right, inner_add_right, real_inner_smul_right, inner_single3 0 0,
      inner_single3 0 2]
    simp
  have ht₀_dot_e1 : ⟪e1, t₀⟫ = 0 := by
    rw [ht₀_eq, real_inner_smul_right, inner_add_right, real_inner_smul_right, inner_single3 1 0,
      inner_single3 1 2]
    simp
  have hsr : srDenom (beamUnitTangent R_B 0) t₀ ≠ 0 := by
    rw [srDenom_def, hRB_ut, ht₀_dot_e0]
    have hinv : 0 < (√(5 / 4))⁻¹ := inv_pos.mpr hsqrt54_pos
    linarith
  have ha2_0 : a₂ 0 = e1 := by
    dsimp only [a₂]
    rw [beamDirector2_def, show φ 0 = 0 from rfl, Real.cos_zero, Real.sin_zero, one_smul,
      zero_smul, add_zero, srDirector_def, hRB_ut]
    change e1 - (⟪e1, t₀⟫ / srDenom e0 t₀) • (t₀ + e0) = e1
    rw [ht₀_dot_e1, zero_div, zero_smul, sub_zero]
  have hRB_d2 : deriv (beamTangentVec R_B) 0 = 0 := by
    rw [show beamTangentVec R_B = fun _ : ℝ ↦ e0 from funext hRB_tan]
    exact deriv_const 0 e0
  have hB_bend3_ne : beamBendingStrain3 R_B A_2 r_B a₂ 0 ≠ 0 := by
    rw [beamBendingStrain3_apply, beamCurvature3_apply, beamCurvature3_apply, hrB_d2, hRB_d2,
      ha2_0, hrB_m0, hRB_m0, inner_single3 1 1]
    norm_num
  have htriad : IsPositivelyOrientedTriad (beamUnitTangent R_B 0) (A_2 0) (A_3 0) := by
    rw [hRB_ut]
    refine ⟨norm_single3 0, norm_single3 1, norm_single3 2,
      by simpa [e0, A_2] using inner_single3 0 1,
      by simpa [e0, A_3] using inner_single3 0 2,
      by simpa [A_2, A_3] using inner_single3 1 2, ?_⟩
    ext i; fin_cases i <;> simp [e0, A_2, A_3, beamCross_apply, cross_apply]
  -- Coupled SBS geometry at (0, 0)
  have hd_vec : sbsDistanceVec r_B r_S 0 0 = (3 : ℝ) • e2 := by
    ext k; fin_cases k <;> simp [sbsDistanceVec_apply, r_B, r_S, e2]
  have hd_val : d₀ = 3 := by
    dsimp only [d₀]
    rw [sbsDistance_def, hd_vec, norm_smul, Real.norm_of_nonneg (by norm_num), norm_single3 2,
      mul_one]
  have hn_val : n₀ = e2 := by
    dsimp only [n₀]
    rw [sbsNormal_def, show sbsDistance r_B r_S 0 0 = 3 from hd_val, hd_vec, smul_smul]
    norm_num
  have horth : IsClosestPointOrthogonal r_B r_S 0 0 := by
    intro α; rw [hd_vec]
    fin_cases α <;> dsimp
    · rw [hrS_t0_0, real_inner_smul_left, real_inner_smul_right, inner_single3 2 0]; simp
    · rw [hrS_t1_0, real_inner_smul_left, inner_single3 2 1]; simp
  have hshift_det : sbsShiftTensor r_B r_S 0 0 = !![(7 : ℝ), 0; 0, 4] := by
    ext α β
    rw [sbsShiftTensor_apply, hd_vec]
    fin_cases α <;> fin_cases β <;> dsimp
    · rw [hrS_t0_0, hrS_d00, real_inner_smul_left, real_inner_smul_right,
        inner_neg_right, real_inner_smul_left, inner_single3_self 0, inner_single3_self 2]
      norm_num
    · rw [hrS_t0_0, hrS_t1_0, hrS_d01, real_inner_smul_left, inner_zero_right,
        inner_single3_ne (by decide : (0 : Fin 3) ≠ 1)]
      norm_num
    · rw [hrS_t1_0, hrS_t0_0, hrS_d10, real_inner_smul_right, inner_zero_right,
        inner_single3_ne (by decide : (1 : Fin 3) ≠ 0)]
      norm_num
    · rw [hrS_t1_0, hrS_d11, inner_neg_right, real_inner_smul_left,
        inner_single3_self 1, inner_single3_self 2]
      norm_num
  have hunit_det : IsUnit (sbsShiftTensor r_B r_S 0 0).det := by
    rw [hshift_det, Matrix.det_fin_two]; norm_num
  have htn_val : ⟪t₀, n₀⟫ = (1 / 2 : ℝ) * (√(5 / 4))⁻¹ := by
    rw [ht₀_eq, hn_val, real_inner_smul_left, inner_add_left, real_inner_smul_left,
      inner_single3_ne (by decide : (0 : Fin 3) ≠ 2), inner_single3_self 2]
    ring
  have htn_pos : 0 < |⟪t₀, n₀⟫| := by
    rw [htn_val, abs_of_pos (mul_pos (by norm_num) (inv_pos.mpr hsqrt54_pos))]
    exact mul_pos (by norm_num) (inv_pos.mpr hsqrt54_pos)
  have hsqrt54_gt1 : 1 < √(5 / 4) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 4)]
  have htn_lt : |⟪t₀, n₀⟫| < 1 := by
    rw [htn_val, abs_of_pos (mul_pos (by norm_num) (inv_pos.mpr hsqrt54_pos))]
    have hinv : (√(5 / 4))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt54_gt1
    linarith
  have hc_sq : c₀ ^ 2 = 4 / 5 := by
    dsimp only [c₀]
    rw [sbsCosAngle_def, Real.sq_sqrt, htn_val, mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    · norm_num
    · have hsq1 : ⟪t₀, n₀⟫ ^ 2 < 1 := by rw [sq_lt_one_iff_abs_lt_one]; exact htn_lt
      linarith
  have hgap_minus : R_disk ^ 2 * c₀ ^ 2 < (d₀ - h_S / 2) ^ 2 := by
    rw [hc_sq, hd_val]; dsimp only [R_disk, h_S]; norm_num
  have hgap_plus : R_disk ^ 2 * c₀ ^ 2 < (d₀ + h_S / 2) ^ 2 := by
    rw [hc_sq, hd_val]; dsimp only [R_disk, h_S]; norm_num
  have hlaw_pos : 0 < diskPlateLaw6 R_disk d₀ c₀ h_S := by
    rw [diskPlateLaw6_def, diskHalfSpaceLaw6_def, diskHalfSpaceLaw6_def]
    have h1 : 0 < (d₀ - h_S / 2) ^ 2 - R_disk ^ 2 * c₀ ^ 2 := sub_pos.mpr hgap_minus
    have h2 : (d₀ - h_S / 2) ^ 2 - R_disk ^ 2 * c₀ ^ 2 <
        (d₀ + h_S / 2) ^ 2 - R_disk ^ 2 * c₀ ^ 2 := by
      rw [hd_val]; dsimp only [h_S]; linarith
    have hpow : ((d₀ - h_S / 2) ^ 2 - R_disk ^ 2 * c₀ ^ 2) ^ ((3 : ℝ) / 2) <
        ((d₀ + h_S / 2) ^ 2 - R_disk ^ 2 * c₀ ^ 2) ^ ((3 : ℝ) / 2) :=
      Real.rpow_lt_rpow h1.le h2 (by norm_num)
    have hden1 : 0 < 6 * ((d₀ - h_S / 2) ^ 2 - R_disk ^ 2 * c₀ ^ 2) ^ ((3 : ℝ) / 2) := by
      positivity
    have hfrac : (π ^ 2 * R_disk ^ 2) /
          (6 * ((d₀ + h_S / 2) ^ 2 - R_disk ^ 2 * c₀ ^ 2) ^ ((3 : ℝ) / 2)) <
        (π ^ 2 * R_disk ^ 2) /
          (6 * ((d₀ - h_S / 2) ^ 2 - R_disk ^ 2 * c₀ ^ 2) ^ ((3 : ℝ) / 2)) :=
      div_lt_div_of_pos_left (by positivity) hden1 (by linarith)
    linarith
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hRS_smooth, hrS_smooth, hRB_smooth, hrB_smooth, contDiff_id,
    hRS_nc_ne, hrS_nc_ne, hRS_sff_ne, hrS_sff_ne, hS_mem_ne, hS_bend_ne,
    hRB_tan_ne, hrB_tan_ne, hrB_d2_ne, hB_ax_ne, hB_bend3_ne, htriad, hsr,
    horth, hunit_det, by rw [hd_val]; dsimp only [R_disk, h_S]; norm_num,
    htn_pos, htn_lt, hgap_minus, hgap_plus, hlaw_pos⟩

end Papers.arxiv_2602_24076
end
