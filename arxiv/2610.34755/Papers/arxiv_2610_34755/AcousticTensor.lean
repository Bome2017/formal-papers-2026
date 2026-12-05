module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jielin Yang, "A High-Order
   Geometric-Compatible DGSEM with Subcell Limiting for the GPR System", arXiv:2610.34755,
   https://arxiv.org/abs/2610.34755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2610_34755.FV

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Mechanical Acoustic-Tensor Reduction, Appendix A Calculus, and LF Wave Speeds

This module formalizes Section 3.3.2 and Appendix A of `arXiv:2610.34755` in Lean under standard
Lean axioms:
* isentropic hydrodynamic pressures and longitudinal sound-speed derivatives for the stiffened-gas
  and Barton–Romenski constitutive closures (`stiffenedGasHydroPressure`,
  `hasDerivAt_stiffenedGasHydroPressure_density`, `bartonHydroPressure`,
  `hasDerivAt_bartonVolumetricEnergy_density`, `hasDerivAt_bartonHydroPressure_density`);
* hyperelastic shear-energy derivatives with respect to distortion
  (`hasDerivAt_shearEnergy_distortion`), shear-stress identity (`shearStress_hyperelastic_eq`), and
  density-dependent shear pressure laws (`hasDerivAt_shearEnergy_density`,
  `hasDerivAt_bartonShearSpeedSq_density`);
* linearized plane-wave directional variations (`acousticChi`, `acousticQ`, `acousticDeltaG`,
  `acousticDeltaD`, `acousticDeltaSigmaG`, `acousticDeltaPsi`, `hasDerivAt_planeWave_metric`,
  `hasDerivAt_planeWave_dev`, `hasDerivAt_planeWave_sigmaG`, `hasDerivAt_planeWave_psi`) and the
  normal mechanical traction linearization yielding `acousticAction`
  (`mechanicalTraction`, `hasDerivAt_planeWave_mechanicalTraction`,
  `hasDerivAt_mechanicalTraction_dir`);
* hyperelastic symmetry (`acousticAction_symm`, `isSymm_planarAcousticMatrix`), the frozen normal
  mechanical Jacobian block operator and unconditional Schur-complement characteristic polynomial
  factorization (`frozenMechJacobian`, `det_sub_frozenMechJacobian_eq`, `planarKinematicCoupling`,
  `planarTractionCoupling`, `planarMechCoupling_mul_eq`, `planarFrozenMechJacobian`,
  `det_sub_planarFrozenMechJacobian_eq`);
* closed-form largest planar eigenvalue (`acousticLargestEig`,
  `acousticLargestEig_is_root_and_ge_diag`, `le_acousticLargestEig_of_root`), undeformed and
  isotropic stiffened-gas and Barton–Romenski limits (`acousticAction_identity_matrix`,
  `acousticAction_smul_one`, `acousticLargestEig_isotropic`, `acousticLargestEig_SG_reference`,
  `acousticLargestEig_SG_isotropic`, `acousticLargestEig_BR_reference`,
  `acousticLargestEig_BR_isotropic`), and finite-deformation and active-`J` Lax–Friedrichs wave
  speeds (`finiteDeformationLFSpeed`, `activeJLFSpeed`, `activeJLFSpeed_ch_zero`).

## Main declarations

* `Papers.arxiv_2610_34755.hasDerivAt_stiffenedGasHydroPressure_density`,
  `Papers.arxiv_2610_34755.hasDerivAt_bartonHydroPressure_density`: isentropic density
  derivatives `\partial_\rho p_h|_s = c_0^2` for stiffened-gas and Barton–Romenski closures.
* `Papers.arxiv_2610_34755.hasDerivAt_shearEnergy_distortion`,
  `Papers.arxiv_2610_34755.shearStress_hyperelastic_eq`,
  `Papers.arxiv_2610_34755.hasDerivAt_shearEnergy_density`: hyperelastic shear-energy gradient,
  shear-stress formula `\sigma = \rho b^2 G D`, and shear pressure `p_s = \rho^2 \partial_\rho e_s`.
* `Papers.arxiv_2610_34755.acousticAction`,
  `Papers.arxiv_2610_34755.hasDerivAt_planeWave_mechanicalTraction`,
  `Papers.arxiv_2610_34755.acousticAction_symm`: mechanical acoustic-tensor operator derived as
  `\rho^{-1}` times the plane-wave directional derivative of normal mechanical traction, and its
  hyperelastic symmetry.
* `Papers.arxiv_2610_34755.det_sub_frozenMechJacobian_eq`,
  `Papers.arxiv_2610_34755.planarMechCoupling_mul_eq`,
  `Papers.arxiv_2610_34755.det_sub_planarFrozenMechJacobian_eq`: Schur-complement characteristic
  polynomial factorization `\det(\lambda I - A_n^{\mathrm{mech}}) =
  (\lambda - v_n)^r \det(W_n - (\lambda - v_n)^2 I_2)` instantiated on the linearized GPR
  continuity, distortion, and momentum PDE operators.
* `Papers.arxiv_2610_34755.acousticLargestEig_is_root_and_ge_diag`,
  `Papers.arxiv_2610_34755.le_acousticLargestEig_of_root`,
  `Papers.arxiv_2610_34755.acousticAction_smul_one`,
  `Papers.arxiv_2610_34755.acousticLargestEig_isotropic`,
  `Papers.arxiv_2610_34755.acousticLargestEig_SG_reference`,
  `Papers.arxiv_2610_34755.acousticLargestEig_SG_isotropic`,
  `Papers.arxiv_2610_34755.acousticLargestEig_BR_reference`,
  `Papers.arxiv_2610_34755.acousticLargestEig_BR_isotropic`,
  `Papers.arxiv_2610_34755.finiteDeformationLFSpeed`,
  `Papers.arxiv_2610_34755.activeJLFSpeed`: `2 × 2` planar acoustic eigenvalue formula and
  root-maximality bound, undeformed and isotropic reference wave-speed limits, and calibrated LF
  speeds.

## Source correspondence

* Section 3.3.2 (`\label{sec:GC-FV-wave-speed}`, `\label{eq:acoustic-largest-eigenvalue}`–
  `\label{eq:active-J-LF-speed}`): `stiffenedGasSoundSpeedSq`, `acousticActionSG`,
  `bartonSoundSpeedSq`, `acousticActionBR`, `planarAcousticMatrix`, `isSymm_planarAcousticMatrix`,
  `acousticLargestEig`, `acousticLargestEig_is_root_and_ge_diag`,
  `le_acousticLargestEig_of_root`, `acousticAction_identity_matrix`,
  `acousticAction_smul_one`, `acousticLargestEig_isotropic`, `acousticLargestEig_SG_reference`,
  `acousticLargestEig_SG_isotropic`, `acousticLargestEig_BR_reference`,
  `acousticLargestEig_BR_isotropic`, `finiteDeformationLFSpeed`, `activeJLFSpeed`,
  `activeJLFSpeed_ch_zero`.
* Appendix A (`\label{app:acoustic-tensor}`, `\label{eq:app-acoustic-energy-class}`–
  `\label{eq:app-acoustic-characteristic-factorization}`): `stiffenedGasHydroPressure`,
  `hasDerivAt_stiffenedGasHydroPressure_density`, `bartonHydroPressure`,
  `hasDerivAt_bartonVolumetricEnergy_density`, `hasDerivAt_bartonHydroPressure_density`,
  `hasDerivAt_shearEnergy_distortion`, `shearStress_hyperelastic_eq`,
  `hasDerivAt_shearEnergy_density`, `hasDerivAt_bartonShearSpeedSq_density`, `acousticChi`,
  `acousticQ`, `acousticDeltaG`, `acousticDeltaD`, `acousticDeltaSigmaG`, `acousticDeltaPsi`,
  `hasDerivAt_planeWave_metric`, `hasDerivAt_planeWave_dev`, `hasDerivAt_planeWave_sigmaG`,
  `hasDerivAt_planeWave_psi`, `mechanicalTraction`, `hasDerivAt_planeWave_mechanicalTraction`,
  `hasDerivAt_mechanicalTraction_dir`, `acousticAction`, `acousticAction_symm`,
  `frozenMechJacobian`, `det_sub_frozenMechJacobian_eq`, `planarKinematicCoupling`,
  `planarTractionCoupling`, `planarMechCoupling_mul_eq`, `planarFrozenMechJacobian`,
  `det_sub_planarFrozenMechJacobian_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_34755

open Matrix

/-! ### 1. Acoustic-Tensor Increments, Constitutive Sound-Speed & Shear Derivatives -/

section AcousticCalculus

/-- Directional velocity projection `χ = n ⬝ᵥ ξ` for plane perturbation `ξ` along `n`. -/
def acousticChi (n ξ : Fin 3 → ℝ) : ℝ := n ⬝ᵥ ξ

/-- Definitional equation for `acousticChi`. -/
theorem acousticChi_def (n ξ : Fin 3 → ℝ) : acousticChi n ξ = n ⬝ᵥ ξ := rfl

/-- Vector `q = G ξ` where `G = A^T A` is the distortion metric. -/
def acousticQ (A : Matrix (Fin 3) (Fin 3) ℝ) (ξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  distortionMetric A *ᵥ ξ

/-- Definitional equation for `acousticQ`. -/
theorem acousticQ_def (A : Matrix (Fin 3) (Fin 3) ℝ) (ξ : Fin 3 → ℝ) :
    acousticQ A ξ = distortionMetric A *ᵥ ξ := rfl

/-- Directional metric increment `\delta G = n ⊗ q + q ⊗ n`. -/
def acousticDeltaG (A : Matrix (Fin 3) (Fin 3) ℝ) (n ξ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  vecOuter n (acousticQ A ξ) + vecOuter (acousticQ A ξ) n

/-- Definitional equation for `acousticDeltaG`. -/
theorem acousticDeltaG_def (A : Matrix (Fin 3) (Fin 3) ℝ) (n ξ : Fin 3 → ℝ) :
    acousticDeltaG A n ξ = vecOuter n (acousticQ A ξ) + vecOuter (acousticQ A ξ) n := rfl

/-- Directional deviatoric increment `\delta D = \mathrm{dev}(\delta G)` built on canonical
`Elasticity.deviatoric`. -/
noncomputable def acousticDeltaD (A : Matrix (Fin 3) (Fin 3) ℝ) (n ξ : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Elasticity.deviatoric (acousticDeltaG A n ξ)

/-- Definitional equation for `acousticDeltaD`. -/
theorem acousticDeltaD_def (A : Matrix (Fin 3) (Fin 3) ℝ) (n ξ : Fin 3 → ℝ) :
    acousticDeltaD A n ξ = Elasticity.deviatoric (acousticDeltaG A n ξ) := rfl

/-- Directional stress-tensor variation `\delta \Sigma_G = \delta G D + G \delta D`. -/
noncomputable def acousticDeltaSigmaG (A : Matrix (Fin 3) (Fin 3) ℝ) (n ξ : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  acousticDeltaG A n ξ * distortionDev A + distortionMetric A * acousticDeltaD A n ξ

/-- Definitional equation for `acousticDeltaSigmaG`. -/
theorem acousticDeltaSigmaG_def (A : Matrix (Fin 3) (Fin 3) ℝ) (n ξ : Fin 3 → ℝ) :
    acousticDeltaSigmaG A n ξ =
      acousticDeltaG A n ξ * distortionDev A + distortionMetric A * acousticDeltaD A n ξ := rfl

/-- Directional shear-invariant variation `\delta \Psi = 2 D : \delta G`. -/
noncomputable def acousticDeltaPsi (A : Matrix (Fin 3) (Fin 3) ℝ) (n ξ : Fin 3 → ℝ) : ℝ :=
  2 * frobeniusInner (distortionDev A) (acousticDeltaG A n ξ)

/-- Definitional equation for `acousticDeltaPsi`. -/
theorem acousticDeltaPsi_def (A : Matrix (Fin 3) (Fin 3) ℝ) (n ξ : Fin 3 → ℝ) :
    acousticDeltaPsi A n ξ = 2 * frobeniusInner (distortionDev A) (acousticDeltaG A n ξ) := rfl

/-- General mechanical acoustic-tensor action:
`W_n ξ = \bigl[c_0^2 \chi + \frac{\zeta_b b^2}{4}((1 + \zeta_b)\chi \Psi + \delta\Psi)\bigr] n +
b^2 ((1 + \zeta_b)\chi \Sigma_G + \delta \Sigma_G) n`. -/
noncomputable def acousticAction (c₀Sq bSq zetaB : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n ξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let chi := acousticChi n ξ
  let psi := shearInvariant A
  let sigG := distortionMetric A * distortionDev A
  let dSigG := acousticDeltaSigmaG A n ξ
  let dPsi := acousticDeltaPsi A n ξ
  (c₀Sq * chi + (zetaB * bSq / 4 : ℝ) * ((1 + zetaB) * chi * psi + dPsi)) • n +
    (bSq • (((1 + zetaB) * chi) • sigG + dSigG)) *ᵥ n

/-- Definitional equation for `acousticAction`. -/
theorem acousticAction_def (c₀Sq bSq zetaB : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n ξ : Fin 3 → ℝ) :
    acousticAction c₀Sq bSq zetaB A n ξ =
      (c₀Sq * acousticChi n ξ +
          (zetaB * bSq / 4 : ℝ) *
            ((1 + zetaB) * acousticChi n ξ * shearInvariant A + acousticDeltaPsi A n ξ)) • n +
        (bSq • (((1 + zetaB) * acousticChi n ξ) • (distortionMetric A * distortionDev A) +
          acousticDeltaSigmaG A n ξ)) *ᵥ n := rfl

/-- **Hyperelastic symmetry of the mechanical acoustic-tensor operator**: for any `c₀Sq, bSq,
zetaB`, distortion matrix `A`, propagation vector `n`, and polarizations `ξ, η ∈ ℝ^3`,
`ξ ⬝ᵥ (W_n η) = η ⬝ᵥ (W_n ξ)`. -/
theorem acousticAction_symm (c₀Sq bSq zetaB : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n ξ η : Fin 3 → ℝ) :
    ξ ⬝ᵥ acousticAction c₀Sq bSq zetaB A n η =
      η ⬝ᵥ acousticAction c₀Sq bSq zetaB A n ξ := by
  simp only [acousticAction_def, acousticChi_def, shearInvariant_def, frobeniusNormSq_def,
    acousticDeltaPsi_def, acousticDeltaSigmaG_def, acousticDeltaD_def, acousticDeltaG_def,
    acousticQ_def, distortionDev_def, distortionMetric_def, Elasticity.deviatoric_apply,
    Fintype.card_fin, frobeniusInner_def, Matrix.trace, Matrix.diag_apply, vecOuter_apply,
    Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.one_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_three]
  norm_num
  ring

/-- Ideal/stiffened-gas sound speed squared `c_{0,\mathrm{SG}}^2 = \gamma (p + p_\infty) / \rho`.
-/
noncomputable def stiffenedGasSoundSpeedSq (γ p p_inf ρ : ℝ) : ℝ :=
  γ * (p + p_inf) / ρ

/-- Definitional equation for `stiffenedGasSoundSpeedSq`. -/
theorem stiffenedGasSoundSpeedSq_def (γ p p_inf ρ : ℝ) :
    stiffenedGasSoundSpeedSq γ p p_inf ρ = γ * (p + p_inf) / ρ := rfl

/-- Isentropic hydrodynamic pressure `p_h^{\mathrm{SG}}(\rho, s) =
(\gamma - 1) \rho e_h^{\mathrm{SG}}(\rho, s) - \gamma p_\infty` for the stiffened-gas potential. -/
noncomputable def stiffenedGasHydroPressure (ρ₀ T₀ c_v γ p_inf ρ s : ℝ) : ℝ :=
  (γ - 1) * ρ * stiffenedGasVolumetricEnergy ρ₀ T₀ c_v γ p_inf ρ s - γ * p_inf

/-- Definitional equation for `stiffenedGasHydroPressure`. -/
theorem stiffenedGasHydroPressure_def (ρ₀ T₀ c_v γ p_inf ρ s : ℝ) :
    stiffenedGasHydroPressure ρ₀ T₀ c_v γ p_inf ρ s =
      (γ - 1) * ρ * stiffenedGasVolumetricEnergy ρ₀ T₀ c_v γ p_inf ρ s - γ * p_inf := rfl

/-- Isentropic density derivative `\partial_\rho p_h^{\mathrm{SG}}|_s = c_{0,\mathrm{SG}}^2` for
the stiffened-gas hydrodynamic pressure (`0 < ρ₀`, `0 < ρ`). -/
theorem hasDerivAt_stiffenedGasHydroPressure_density {ρ₀ T₀ c_v γ p_inf ρ s : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ : 0 < ρ) :
    HasDerivAt (fun ρ' ↦ stiffenedGasHydroPressure ρ₀ T₀ c_v γ p_inf ρ' s)
      (stiffenedGasSoundSpeedSq γ
        (stiffenedGasHydroPressure ρ₀ T₀ c_v γ p_inf ρ s) p_inf ρ) ρ := by
  rcases hasDerivAt_stiffenedGasEnergy_density (T₀ := T₀) (c_v := c_v) (γ := γ) (p_inf := p_inf)
      (c_s := 0) (c_h := 0) (s := s) hρ₀ hρ 0 0 with ⟨de, hde_full, hde_eq⟩
  have hde : HasDerivAt (fun ρ' ↦ stiffenedGasVolumetricEnergy ρ₀ T₀ c_v γ p_inf ρ' s) de ρ := by
    simpa using hde_full
  have hlin : HasDerivAt (fun ρ' : ℝ ↦ (γ - 1) * ρ') ((γ - 1) * 1) ρ :=
    (hasDerivAt_id ρ).const_mul (γ - 1)
  have hmul := (hlin.mul hde).sub_const (γ * p_inf)
  refine (hmul.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ρ' ↦ rfl)).congr_deriv ?_
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  rw [stiffenedGasSoundSpeedSq_def, stiffenedGasHydroPressure_def]
  have hde_val : de = ((γ - 1) * ρ * stiffenedGasVolumetricEnergy ρ₀ T₀ c_v γ p_inf ρ s -
      γ * p_inf) / ρ ^ 2 := by
    rw [← hde_eq]
    field_simp
  rw [hde_val]
  field_simp
  ring

/-- Ideal/stiffened-gas mechanical acoustic-tensor action (`\zeta_b = 0`, `b^2 = c_s^2`). -/
noncomputable def acousticActionSG (c₀Sq c_s : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n ξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  acousticAction c₀Sq (c_s ^ 2) 0 A n ξ

/-- Definitional equation for `acousticActionSG`. -/
theorem acousticActionSG_def (c₀Sq c_s : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n ξ : Fin 3 → ℝ) :
    acousticActionSG c₀Sq c_s A n ξ = acousticAction c₀Sq (c_s ^ 2) 0 A n ξ := rfl

/-- Simplification of `acousticActionSG` at `\zeta_b = 0`. -/
@[simp]
theorem acousticActionSG_eq (c₀Sq c_s : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (n ξ : Fin 3 → ℝ) :
    acousticActionSG c₀Sq c_s A n ξ =
      (c₀Sq * acousticChi n ξ) • n +
        ((c_s ^ 2) • (acousticChi n ξ • (distortionMetric A * distortionDev A) +
          acousticDeltaSigmaG A n ξ)) *ᵥ n := by
  simp [acousticActionSG, acousticAction]

/-- Barton–Romenski longitudinal sound-speed squared `c_{0,\mathrm{BR}}^2`. -/
noncomputable def bartonSoundSpeedSq (K₀ α_B γ_B c_v T₀ ν s : ℝ) : ℝ :=
  K₀ / α_B * ((2 * α_B + 1) * ν ^ (2 * α_B) - (α_B + 1) * ν ^ α_B) +
    γ_B * (γ_B + 1) * c_v * T₀ * ν ^ γ_B * (Real.exp (s / c_v) - 1)

/-- Definitional equation for `bartonSoundSpeedSq`. -/
theorem bartonSoundSpeedSq_def (K₀ α_B γ_B c_v T₀ ν s : ℝ) :
    bartonSoundSpeedSq K₀ α_B γ_B c_v T₀ ν s =
      K₀ / α_B * ((2 * α_B + 1) * ν ^ (2 * α_B) - (α_B + 1) * ν ^ α_B) +
        γ_B * (γ_B + 1) * c_v * T₀ * ν ^ γ_B * (Real.exp (s / c_v) - 1) := rfl

/-- Barton–Romenski hydrodynamic pressure `p_h^{\mathrm{BR}}(\rho, s) =
\rho \bigl(\frac{K_0}{\alpha_B} \nu^{\alpha_B}(\nu^{\alpha_B} - 1) +
\gamma_B c_v T_0 \nu^{\gamma_B}(e^{s/c_v} - 1)\bigr)` with `\nu = \rho / \rho_0`. -/
noncomputable def bartonHydroPressure (ρ₀ K₀ α_B c_v T₀ γ_B ρ s : ℝ) : ℝ :=
  ρ * (K₀ / α_B * (ρ / ρ₀) ^ α_B * ((ρ / ρ₀) ^ α_B - 1) +
    γ_B * (c_v * T₀ * (ρ / ρ₀) ^ γ_B * (Real.exp (s / c_v) - 1)))

/-- Definitional equation for `bartonHydroPressure`. -/
theorem bartonHydroPressure_def (ρ₀ K₀ α_B c_v T₀ γ_B ρ s : ℝ) :
    bartonHydroPressure ρ₀ K₀ α_B c_v T₀ γ_B ρ s =
      ρ * (K₀ / α_B * (ρ / ρ₀) ^ α_B * ((ρ / ρ₀) ^ α_B - 1) +
        γ_B * (c_v * T₀ * (ρ / ρ₀) ^ γ_B * (Real.exp (s / c_v) - 1))) := rfl

/-- Thermodynamic relation `p_h^{\mathrm{BR}} = \rho^2 \partial_\rho e_h^{\mathrm{BR}}|_s`
connecting `bartonHydroPressure` to `bartonVolumetricEnergy` (`0 < ρ₀`, `0 < ρ`, `α_B ≠ 0`). -/
theorem hasDerivAt_bartonVolumetricEnergy_density {ρ₀ K₀ α_B c_v T₀ γ_B ρ s : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ : 0 < ρ) (hα : α_B ≠ 0) :
    HasDerivAt (fun ρ' ↦ bartonVolumetricEnergy ρ₀ K₀ α_B c_v T₀ γ_B ρ' s)
      (bartonHydroPressure ρ₀ K₀ α_B c_v T₀ γ_B ρ s / ρ ^ 2) ρ := by
  have hd := hasDerivAt_bartonEnergy_density (K₀ := K₀) (c_v := c_v) (T₀ := T₀) (γ_B := γ_B)
    (b₀ := 0) (β_B := 0) (c_h := 0) (s := s) hρ₀ hρ hα 0 0
  have hfn : (fun ρ' ↦ bartonVolumetricEnergy ρ₀ K₀ α_B c_v T₀ γ_B ρ' s) =
      fun ρ' ↦ bartonVolumetricEnergy ρ₀ K₀ α_B c_v T₀ γ_B ρ' s +
        bartonShearEnergy ρ₀ 0 0 ρ' 0 + (1 / 2 : ℝ) * (0 : ℝ) ^ 2 * ((0 : Fin 3 → ℝ) ⬝ᵥ 0) := by
    ext ρ'
    simp [bartonShearEnergy_def]
  rw [hfn]
  refine hd.congr_deriv ?_
  simp [bartonHydroPressure_def]

/-- Isentropic density derivative `\partial_\rho p_h^{\mathrm{BR}}|_s = c_{0,\mathrm{BR}}^2` for
the Barton–Romenski hydrodynamic pressure (`0 < ρ₀`, `0 < ρ`). -/
theorem hasDerivAt_bartonHydroPressure_density {ρ₀ K₀ α_B c_v T₀ γ_B ρ s : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ : 0 < ρ) :
    HasDerivAt (fun ρ' ↦ bartonHydroPressure ρ₀ K₀ α_B c_v T₀ γ_B ρ' s)
      (bartonSoundSpeedSq K₀ α_B γ_B c_v T₀ (ρ / ρ₀) s) ρ := by
  let ν := ρ / ρ₀
  have hν_pos : 0 < ν := div_pos hρ hρ₀
  have hν_d : HasDerivAt (fun ρ' ↦ ρ' / ρ₀) (1 / ρ₀) ρ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id ρ).div_const ρ₀
  have hr_α : HasDerivAt (fun ρ' ↦ (ρ' / ρ₀) ^ α_B) (α_B * ν ^ (α_B - 1) * (1 / ρ₀)) ρ :=
    (hν_d.rpow_const (Or.inl hν_pos.ne')).congr_deriv (by dsimp [ν]; ring)
  have hr_α_sub : HasDerivAt (fun ρ' ↦ (ρ' / ρ₀) ^ α_B - 1)
      (α_B * ν ^ (α_B - 1) * (1 / ρ₀)) ρ := by
    simpa using hr_α.sub_const 1
  have hcold_inner : HasDerivAt
      (fun ρ' ↦ K₀ / α_B * (ρ' / ρ₀) ^ α_B * ((ρ' / ρ₀) ^ α_B - 1))
      (K₀ / α_B * (α_B * ν ^ (α_B - 1) * (1 / ρ₀)) * (ν ^ α_B - 1) +
        K₀ / α_B * ν ^ α_B * (α_B * ν ^ (α_B - 1) * (1 / ρ₀))) ρ :=
    (hr_α.const_mul (K₀ / α_B)).mul hr_α_sub
  have hr_γ : HasDerivAt (fun ρ' ↦ (ρ' / ρ₀) ^ γ_B) (γ_B * ν ^ (γ_B - 1) * (1 / ρ₀)) ρ :=
    (hν_d.rpow_const (Or.inl hν_pos.ne')).congr_deriv (by dsimp [ν]; ring)
  have hth_inner : HasDerivAt
      (fun ρ' ↦ γ_B * (c_v * T₀ * (ρ' / ρ₀) ^ γ_B * (Real.exp (s / c_v) - 1)))
      (γ_B * (c_v * T₀ * (γ_B * ν ^ (γ_B - 1) * (1 / ρ₀)) * (Real.exp (s / c_v) - 1))) ρ :=
    ((hr_γ.const_mul (c_v * T₀)).mul_const (Real.exp (s / c_v) - 1)).const_mul γ_B
  have hprod := (hasDerivAt_id ρ).mul (hcold_inner.fun_add hth_inner)
  refine (hprod.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ρ' ↦ by simp [bartonHydroPressure_def])).congr_deriv ?_
  have hρ_div : ρ * (1 / ρ₀) = ν := by dsimp [ν]; ring
  have hp_α : ν ^ (α_B - 1) * ν = ν ^ α_B := by
    rw [← Real.rpow_add_one hν_pos.ne', sub_add_cancel]
  have hp_2α : ν ^ α_B * ν ^ α_B = ν ^ (2 * α_B) := by
    rw [← Real.rpow_add hν_pos, two_mul]
  have hp_γ : ν ^ (γ_B - 1) * ν = ν ^ γ_B := by
    rw [← Real.rpow_add_one hν_pos.ne', sub_add_cancel]
  rw [bartonSoundSpeedSq_def]
  change 1 * (K₀ / α_B * ν ^ α_B * (ν ^ α_B - 1) +
        γ_B * (c_v * T₀ * ν ^ γ_B * (Real.exp (s / c_v) - 1))) +
      ρ * ((K₀ / α_B * (α_B * ν ^ (α_B - 1) * (1 / ρ₀)) * (ν ^ α_B - 1) +
          K₀ / α_B * ν ^ α_B * (α_B * ν ^ (α_B - 1) * (1 / ρ₀))) +
        γ_B * (c_v * T₀ * (γ_B * ν ^ (γ_B - 1) * (1 / ρ₀)) * (Real.exp (s / c_v) - 1))) =
    K₀ / α_B * ((2 * α_B + 1) * ν ^ (2 * α_B) - (α_B + 1) * ν ^ α_B) +
      γ_B * (γ_B + 1) * c_v * T₀ * ν ^ γ_B * (Real.exp (s / c_v) - 1)
  calc
    1 * (K₀ / α_B * ν ^ α_B * (ν ^ α_B - 1) +
          γ_B * (c_v * T₀ * ν ^ γ_B * (Real.exp (s / c_v) - 1))) +
        ρ * ((K₀ / α_B * (α_B * ν ^ (α_B - 1) * (1 / ρ₀)) * (ν ^ α_B - 1) +
            K₀ / α_B * ν ^ α_B * (α_B * ν ^ (α_B - 1) * (1 / ρ₀))) +
          γ_B * (c_v * T₀ * (γ_B * ν ^ (γ_B - 1) * (1 / ρ₀)) * (Real.exp (s / c_v) - 1)))
      = K₀ / α_B * ((ν ^ α_B * ν ^ α_B - ν ^ α_B) +
            α_B * ((ν ^ (α_B - 1) * (ρ * (1 / ρ₀))) * (ν ^ α_B - 1) +
              ν ^ α_B * (ν ^ (α_B - 1) * (ρ * (1 / ρ₀))))) +
          (γ_B * c_v * T₀ * ν ^ γ_B +
            γ_B ^ 2 * c_v * T₀ * (ν ^ (γ_B - 1) * (ρ * (1 / ρ₀)))) *
            (Real.exp (s / c_v) - 1) := by ring
    _ = K₀ / α_B * ((2 * α_B + 1) * ν ^ (2 * α_B) - (α_B + 1) * ν ^ α_B) +
          γ_B * (γ_B + 1) * c_v * T₀ * ν ^ γ_B * (Real.exp (s / c_v) - 1) := by
      rw [hρ_div, hp_α, hp_γ, mul_sub, mul_one, hp_2α]
      ring

/-- Barton–Romenski mechanical acoustic-tensor action
(`\zeta_b = \beta_B`, `b^2 = b_0^2 \nu^{\beta_B}`). -/
noncomputable def acousticActionBR (c₀Sq b₀ betaB ν : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n ξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  acousticAction c₀Sq (b₀ ^ 2 * ν ^ betaB) betaB A n ξ

/-- Definitional equation for `acousticActionBR`. -/
theorem acousticActionBR_def (c₀Sq b₀ betaB ν : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n ξ : Fin 3 → ℝ) :
    acousticActionBR c₀Sq b₀ betaB ν A n ξ =
      acousticAction c₀Sq (b₀ ^ 2 * ν ^ betaB) betaB A n ξ := rfl

private theorem hasDerivAt_distortionMetric_dir (A H : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    HasDerivAt (fun ε : ℝ ↦ distortionMetric (A + ε • H) i j)
      ((Aᵀ * H + Hᵀ * A) i j) 0 := by
  have hfn : (fun ε : ℝ ↦ distortionMetric (A + ε • H) i j) =
      fun ε : ℝ ↦ ∑ k : Fin 3, (A k i + ε * H k i) * (A k j + ε * H k j) := by
    ext ε
    simp [distortionMetric_def, Matrix.mul_apply]
  rw [hfn]
  have hterm : ∀ k : Fin 3,
      HasDerivAt (fun ε : ℝ ↦ (A k i + ε * H k i) * (A k j + ε * H k j))
        (H k i * A k j + A k i * H k j) 0 := by
    intro k
    have h1 : HasDerivAt (fun ε : ℝ ↦ A k i + ε * H k i) (H k i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (H k i)).const_add (A k i)
    have h2 : HasDerivAt (fun ε : ℝ ↦ A k j + ε * H k j) (H k j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (H k j)).const_add (A k j)
    simpa using h1.fun_mul h2
  refine (HasDerivAt.fun_sum fun k _ ↦ hterm k).congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_add_distrib]
  ring

private theorem hasDerivAt_distortionDev_dir (A H : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    HasDerivAt (fun ε : ℝ ↦ distortionDev (A + ε • H) i j)
      (Elasticity.deviatoric (Aᵀ * H + Hᵀ * A) i j) 0 := by
  have hfn : (fun ε : ℝ ↦ distortionDev (A + ε • H) i j) =
      fun ε : ℝ ↦ distortionMetric (A + ε • H) i j -
        ((3 : ℝ)⁻¹ * ∑ k : Fin 3, distortionMetric (A + ε • H) k k) *
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    ext ε
    simp [distortionDev_def, Elasticity.deviatoric_apply, Matrix.trace]
  rw [hfn]
  have htr : HasDerivAt (fun ε : ℝ ↦ ∑ k : Fin 3, distortionMetric (A + ε • H) k k)
      (∑ k : Fin 3, (Aᵀ * H + Hᵀ * A) k k) 0 :=
    HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_distortionMetric_dir A H k k
  have hsub := (hasDerivAt_distortionMetric_dir A H i j).sub
    ((htr.const_mul (3 : ℝ)⁻¹).mul_const ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j))
  refine hsub.congr_deriv ?_
  simp [Elasticity.deviatoric_apply, Matrix.trace]

private theorem hasDerivAt_shearInvariant_dir (A H : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun ε : ℝ ↦ shearInvariant (A + ε • H))
      (2 * frobeniusInner (distortionDev A) (Aᵀ * H + Hᵀ * A)) 0 := by
  have hfn : (fun ε : ℝ ↦ shearInvariant (A + ε • H)) =
      fun ε : ℝ ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        distortionDev (A + ε • H) i j * distortionDev (A + ε • H) i j := by
    ext ε
    rfl
  rw [hfn]
  have hterm : ∀ i j : Fin 3,
      HasDerivAt (fun ε : ℝ ↦ distortionDev (A + ε • H) i j * distortionDev (A + ε • H) i j)
        (2 * distortionDev A i j * Elasticity.deviatoric (Aᵀ * H + Hᵀ * A) i j) 0 := by
    intro i j
    have hd := hasDerivAt_distortionDev_dir A H i j
    have hm := hd.mul hd
    refine (hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [zero_smul, add_zero]
    ring
  have hsum : HasDerivAt
      (fun ε : ℝ ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        distortionDev (A + ε • H) i j * distortionDev (A + ε • H) i j)
      (∑ i : Fin 3, ∑ j : Fin 3,
        2 * distortionDev A i j * Elasticity.deviatoric (Aᵀ * H + Hᵀ * A) i j) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hterm i j
  refine hsum.congr_deriv ?_
  have horth : frobeniusInner (distortionDev A) (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    rw [frobeniusInner_eq_trace_transpose_mul, Matrix.mul_one, Matrix.trace_transpose,
      trace_distortionDev]
  have hdev_orth : ∀ X : Matrix (Fin 3) (Fin 3) ℝ,
      frobeniusInner (distortionDev A) (Elasticity.deviatoric X) =
        frobeniusInner (distortionDev A) X := by
    intro X
    rw [Elasticity.deviatoric_def, frobeniusInner_sub_right, frobeniusInner_smul_right,
      frobeniusInner_smul_right, horth, mul_zero, mul_zero, sub_zero]
  have hrewrite_sum : (∑ i : Fin 3, ∑ j : Fin 3,
      2 * distortionDev A i j * Elasticity.deviatoric (Aᵀ * H + Hᵀ * A) i j) =
      2 * frobeniusInner (distortionDev A) (Elasticity.deviatoric (Aᵀ * H + Hᵀ * A)) := by
    rw [frobeniusInner_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrewrite_sum, hdev_orth]

/-- Directional derivative of specific shear energy `\frac{1}{4} b^2 \Psi(A)` along a distortion
perturbation `H`, proving `\partial_A(\frac{1}{4} b^2 \Psi) = b^2 A D`. -/
theorem hasDerivAt_shearEnergy_distortion (bSq : ℝ) (A H : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun ε : ℝ ↦ (1 / 4 : ℝ) * bSq * shearInvariant (A + ε • H))
      (frobeniusInner (bSq • (A * distortionDev A)) H) 0 := by
  have hpsi := (hasDerivAt_shearInvariant_dir A H).const_mul ((1 / 4 : ℝ) * bSq)
  refine (hpsi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hsym : (distortionDev A)ᵀ = distortionDev A := isSymm_distortionDev A
  have h1 : frobeniusInner (distortionDev A) (Aᵀ * H) =
      frobeniusInner (A * distortionDev A) H := by
    rw [frobeniusInner_eq_trace_transpose_mul, frobeniusInner_eq_trace_transpose_mul,
      Matrix.transpose_mul, hsym, Matrix.mul_assoc]
  have h2 : frobeniusInner (distortionDev A) (Hᵀ * A) =
      frobeniusInner (A * distortionDev A) H := by
    have ht := frobeniusInner_transpose (distortionDev A) (Hᵀ * A)
    rw [hsym, Matrix.transpose_mul, Matrix.transpose_transpose] at ht
    exact ht.symm.trans h1
  rw [frobeniusInner_add_right, h1, h2, frobeniusInner_smul_left]
  ring

/-- Hyperelastic shear-stress identity `\sigma = A^T (\rho b^2 A D) = \rho b^2 G D`. -/
theorem shearStress_hyperelastic_eq (ρ bSq : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    shearStress A ((ρ * bSq) • (A * distortionDev A)) =
      (ρ * bSq) • (distortionMetric A * distortionDev A) := by
  ext i k
  simp only [shearStress_apply, distortionMetric_def, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

/-- Shear-energy density derivative `p_s = \rho^2 \partial_\rho e_s = \frac{1}{4} \rho \zeta_b b^2
\Psi` for any density-dependent squared shear speed `b^2(\rho)` with logarithmic derivative
`\zeta_b = \rho (b^2)'(\rho) / b^2(\rho)` (`\rho ≠ 0`). -/
theorem hasDerivAt_shearEnergy_density {bSqFun : ℝ → ℝ} {zetaB ρ : ℝ}
    (hb : HasDerivAt bSqFun (zetaB * bSqFun ρ / ρ) ρ) (hρ : ρ ≠ 0)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun ρ' ↦ (1 / 4 : ℝ) * bSqFun ρ' * shearInvariant A)
      (((1 / 4 : ℝ) * ρ * zetaB * bSqFun ρ * shearInvariant A) / ρ ^ 2) ρ := by
  have hm := (hb.const_mul (1 / 4 : ℝ)).mul_const (shearInvariant A)
  refine (hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  field_simp

/-- Verification that the Barton–Romenski squared shear speed
`b^2(\rho) = b_0^2 (\rho / \rho_0)^{\beta_B}` satisfies the logarithmic derivative law
`(b^2)'(\rho) = \beta_B b^2(\rho) / \rho` (`0 < ρ₀`, `0 < ρ`). -/
theorem hasDerivAt_bartonShearSpeedSq_density {ρ₀ ρ : ℝ} (hρ₀ : 0 < ρ₀) (hρ : 0 < ρ)
    (b₀ β_B : ℝ) :
    HasDerivAt (fun ρ' ↦ b₀ ^ 2 * (ρ' / ρ₀) ^ β_B)
      (β_B * (b₀ ^ 2 * (ρ / ρ₀) ^ β_B) / ρ) ρ := by
  have hν_pos : 0 < ρ / ρ₀ := div_pos hρ hρ₀
  have hν_d : HasDerivAt (fun ρ' ↦ ρ' / ρ₀) (1 / ρ₀) ρ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id ρ).div_const ρ₀
  have hr : HasDerivAt (fun ρ' ↦ (ρ' / ρ₀) ^ β_B)
      (β_B * (ρ / ρ₀) ^ (β_B - 1) * (1 / ρ₀)) ρ :=
    (hν_d.rpow_const (Or.inl hν_pos.ne')).congr_deriv (by ring)
  refine (hr.const_mul (b₀ ^ 2)).congr_deriv ?_
  have hp_β : (ρ / ρ₀) ^ (β_B - 1) * (ρ / ρ₀) = (ρ / ρ₀) ^ β_B := by
    rw [← Real.rpow_add_one hν_pos.ne', sub_add_cancel]
  have hρ₀_ne : ρ₀ ≠ 0 := hρ₀.ne'
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  have hdiv : (1 / ρ₀ : ℝ) = (ρ / ρ₀) / ρ := by field_simp
  rw [hdiv]
  calc
    b₀ ^ 2 * (β_B * (ρ / ρ₀) ^ (β_B - 1) * ((ρ / ρ₀) / ρ))
      = β_B * (b₀ ^ 2 * ((ρ / ρ₀) ^ (β_B - 1) * (ρ / ρ₀))) / ρ := by ring
    _ = β_B * (b₀ ^ 2 * (ρ / ρ₀) ^ β_B) / ρ := by rw [hp_β]

private theorem planeWave_dirDeltaG_eq (A : Matrix (Fin 3) (Fin 3) ℝ) (n ξ : Fin 3 → ℝ) :
    Aᵀ * (A * vecOuter ξ n) + (A * vecOuter ξ n)ᵀ * A = acousticDeltaG A n ξ := by
  ext i j
  simp only [acousticDeltaG_def, acousticQ_def, distortionMetric_def, Matrix.add_apply,
    Matrix.mul_apply, Matrix.transpose_apply, vecOuter_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  ring

/-- Plane-wave directional derivative of the distortion metric
`G(A + \varepsilon A (\xi \otimes n))` at `\varepsilon = 0`, yielding `acousticDeltaG A n ξ`. -/
theorem hasDerivAt_planeWave_metric (A : Matrix (Fin 3) (Fin 3) ℝ) (n ξ : Fin 3 → ℝ)
    (i j : Fin 3) :
    HasDerivAt (fun ε : ℝ ↦ distortionMetric (A + ε • (A * vecOuter ξ n)) i j)
      (acousticDeltaG A n ξ i j) 0 := by
  rw [← planeWave_dirDeltaG_eq A n ξ]
  exact hasDerivAt_distortionMetric_dir A (A * vecOuter ξ n) i j

/-- Plane-wave directional derivative of the deviatoric distortion tensor
`D(A + \varepsilon A (\xi \otimes n))` at `\varepsilon = 0`, yielding `acousticDeltaD A n ξ`. -/
theorem hasDerivAt_planeWave_dev (A : Matrix (Fin 3) (Fin 3) ℝ) (n ξ : Fin 3 → ℝ)
    (i j : Fin 3) :
    HasDerivAt (fun ε : ℝ ↦ distortionDev (A + ε • (A * vecOuter ξ n)) i j)
      (acousticDeltaD A n ξ i j) 0 := by
  rw [acousticDeltaD_def, ← planeWave_dirDeltaG_eq A n ξ]
  exact hasDerivAt_distortionDev_dir A (A * vecOuter ξ n) i j

/-- Plane-wave directional derivative of `\Sigma_G = G D` along `A + \varepsilon A (\xi \otimes n)`
at `\varepsilon = 0`, yielding `acousticDeltaSigmaG A n ξ`. -/
theorem hasDerivAt_planeWave_sigmaG (A : Matrix (Fin 3) (Fin 3) ℝ) (n ξ : Fin 3 → ℝ)
    (i j : Fin 3) :
    HasDerivAt
      (fun ε : ℝ ↦
        (distortionMetric (A + ε • (A * vecOuter ξ n)) *
          distortionDev (A + ε • (A * vecOuter ξ n))) i j)
      (acousticDeltaSigmaG A n ξ i j) 0 := by
  have hfn : (fun ε : ℝ ↦
      (distortionMetric (A + ε • (A * vecOuter ξ n)) *
        distortionDev (A + ε • (A * vecOuter ξ n))) i j) =
      fun ε : ℝ ↦ ∑ k : Fin 3,
        distortionMetric (A + ε • (A * vecOuter ξ n)) i k *
          distortionDev (A + ε • (A * vecOuter ξ n)) k j := by
    ext ε
    rfl
  rw [hfn]
  have hterm : ∀ k : Fin 3,
      HasDerivAt
        (fun ε : ℝ ↦
          distortionMetric (A + ε • (A * vecOuter ξ n)) i k *
            distortionDev (A + ε • (A * vecOuter ξ n)) k j)
        (acousticDeltaG A n ξ i k * distortionDev A k j +
          distortionMetric A i k * acousticDeltaD A n ξ k j) 0 := by
    intro k
    have hG := hasDerivAt_planeWave_metric A n ξ i k
    have hD := hasDerivAt_planeWave_dev A n ξ k j
    simpa only [zero_smul, add_zero] using hG.fun_mul hD
  refine (HasDerivAt.fun_sum fun k _ ↦ hterm k).congr_deriv ?_
  simp [acousticDeltaSigmaG_def, Matrix.mul_apply, Finset.sum_add_distrib]

/-- Plane-wave directional derivative of the shear invariant `\Psi = D : D` along
`A + \varepsilon A (\xi \otimes n)` at `\varepsilon = 0`, yielding `acousticDeltaPsi A n ξ`. -/
theorem hasDerivAt_planeWave_psi (A : Matrix (Fin 3) (Fin 3) ℝ) (n ξ : Fin 3 → ℝ) :
    HasDerivAt (fun ε : ℝ ↦ shearInvariant (A + ε • (A * vecOuter ξ n)))
      (acousticDeltaPsi A n ξ) 0 := by
  rw [acousticDeltaPsi_def, ← planeWave_dirDeltaG_eq A n ξ]
  exact hasDerivAt_shearInvariant_dir A (A * vecOuter ξ n)

/-- Normal mechanical traction vector `(p_h(\rho) + \frac{1}{4}\rho \zeta_b b^2(\rho) \Psi(A)) n +
\rho b^2(\rho) (G(A) D(A)) n` in the GPR momentum flux for a hyperelastic closure. -/
noncomputable def mechanicalTraction (pHydro bSqFun : ℝ → ℝ) (zetaB ρ : ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (pHydro ρ + (1 / 4 : ℝ) * ρ * zetaB * bSqFun ρ * shearInvariant A) • n +
    ((ρ * bSqFun ρ) • (distortionMetric A * distortionDev A)) *ᵥ n

/-- Definitional equation for `mechanicalTraction`. -/
theorem mechanicalTraction_def (pHydro bSqFun : ℝ → ℝ) (zetaB ρ : ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ) :
    mechanicalTraction pHydro bSqFun zetaB ρ A n =
      (pHydro ρ + (1 / 4 : ℝ) * ρ * zetaB * bSqFun ρ * shearInvariant A) • n +
        ((ρ * bSqFun ρ) • (distortionMetric A * distortionDev A)) *ᵥ n := rfl

/-- Mass-normalized density derivative of `mechanicalTraction` along a scalar density increment
`\delta\rho`. -/
noncomputable def mechTractionDerivRho (ρ c₀Sq bSq zetaB : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n : Fin 3 → ℝ) (δρ : ℝ) : Fin 3 → ℝ :=
  ρ⁻¹ •
    (((c₀Sq + (zetaB * bSq / 4 : ℝ) * (1 + zetaB) * shearInvariant A) * δρ) • n +
      ((bSq * (1 + zetaB) * δρ) • (distortionMetric A * distortionDev A)) *ᵥ n)

/-- Definitional equation for `mechTractionDerivRho`. -/
theorem mechTractionDerivRho_def (ρ c₀Sq bSq zetaB : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n : Fin 3 → ℝ) (δρ : ℝ) :
    mechTractionDerivRho ρ c₀Sq bSq zetaB A n δρ =
      ρ⁻¹ •
        (((c₀Sq + (zetaB * bSq / 4 : ℝ) * (1 + zetaB) * shearInvariant A) * δρ) • n +
          ((bSq * (1 + zetaB) * δρ) • (distortionMetric A * distortionDev A)) *ᵥ n) := rfl

/-- Mass-normalized distortion derivative of `mechanicalTraction` along an arbitrary matrix
increment `H : Matrix (Fin 3) (Fin 3) ℝ`. -/
noncomputable def mechTractionDerivA (bSq zetaB : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  let dG := Aᵀ * H + Hᵀ * A
  let dD := Elasticity.deviatoric dG
  let dSigG := dG * distortionDev A + distortionMetric A * dD
  let dPsi := 2 * frobeniusInner (distortionDev A) dG
  ((zetaB * bSq / 4 : ℝ) * dPsi) • n + (bSq • dSigG) *ᵥ n

/-- Definitional equation for `mechTractionDerivA`. -/
theorem mechTractionDerivA_def (bSq zetaB : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    mechTractionDerivA bSq zetaB A n H =
      ((zetaB * bSq / 4 : ℝ) * (2 * frobeniusInner (distortionDev A) (Aᵀ * H + Hᵀ * A))) • n +
        (bSq • ((Aᵀ * H + Hᵀ * A) * distortionDev A +
          distortionMetric A * Elasticity.deviatoric (Aᵀ * H + Hᵀ * A))) *ᵥ n := rfl

/-- Joint directional derivative of `mechanicalTraction` along an arbitrary state increment
`(\delta\rho, H)` at `(\rho, A)` (`\rho ≠ 0`), showing that `\rho` times
`mechTractionDerivRho + mechTractionDerivA` is the exact Fréchet directional derivative of
`mechanicalTraction`. -/
theorem hasDerivAt_mechanicalTraction_dir {pHydro bSqFun : ℝ → ℝ} {c₀Sq zetaB ρ : ℝ}
    (hρ : ρ ≠ 0) (hp : HasDerivAt pHydro c₀Sq ρ)
    (hb : HasDerivAt bSqFun (zetaB * bSqFun ρ / ρ) ρ)
    (A H : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ) (δρ : ℝ) (k : Fin 3) :
    HasDerivAt
      (fun ε : ℝ ↦ mechanicalTraction pHydro bSqFun zetaB (ρ + ε * δρ) (A + ε • H) n k)
      (ρ * (mechTractionDerivRho ρ c₀Sq (bSqFun ρ) zetaB A n δρ k +
        mechTractionDerivA (bSqFun ρ) zetaB A n H k)) 0 := by
  let ρ_ε : ℝ → ℝ := fun ε ↦ ρ + ε * δρ
  have hρ_ε0 : ρ_ε 0 = ρ := by simp [ρ_ε]
  have hρ_ε : HasDerivAt ρ_ε δρ 0 := by
    simpa [ρ_ε] using ((hasDerivAt_id (0 : ℝ)).mul_const δρ).const_add ρ
  have hp_ε : HasDerivAt (fun ε ↦ pHydro (ρ_ε ε)) (c₀Sq * δρ) 0 := by
    have hp0 : HasDerivAt pHydro c₀Sq (ρ_ε 0) := hρ_ε0.symm ▸ hp
    exact hp0.comp 0 hρ_ε
  have hb_ε : HasDerivAt (fun ε ↦ bSqFun (ρ_ε ε)) ((zetaB * bSqFun ρ / ρ) * δρ) 0 := by
    have hb0 : HasDerivAt bSqFun (zetaB * bSqFun ρ / ρ) (ρ_ε 0) := hρ_ε0.symm ▸ hb
    exact hb0.comp 0 hρ_ε
  have hρb_ε : HasDerivAt (fun ε : ℝ ↦ ρ_ε ε * bSqFun (ρ_ε ε))
      (bSqFun ρ * (1 + zetaB) * δρ) 0 := by
    refine (hρ_ε.mul hb_ε).congr_deriv ?_
    rw [hρ_ε0]
    field_simp
  have hpsi_ε := hasDerivAt_shearInvariant_dir A H
  have hps_ε : HasDerivAt
      (fun ε : ℝ ↦ (1 / 4 : ℝ) * ρ_ε ε * zetaB * bSqFun (ρ_ε ε) * shearInvariant (A + ε • H))
      ((zetaB * bSqFun ρ / 4 : ℝ) *
        ((1 + zetaB) * δρ * shearInvariant A +
          ρ * (2 * frobeniusInner (distortionDev A) (Aᵀ * H + Hᵀ * A)))) 0 := by
    have hprod := (hρb_ε.mul hpsi_ε).const_mul ((1 / 4 : ℝ) * zetaB)
    refine (hprod.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun ε ↦ by dsimp [ρ_ε]; ring)).congr_deriv ?_
    rw [hρ_ε0, zero_smul, add_zero]
    ring
  have hsig_vec : HasDerivAt
      (fun ε : ℝ ↦ ∑ j : Fin 3,
        (distortionMetric (A + ε • H) * distortionDev (A + ε • H)) k j * n j)
      (∑ j : Fin 3,
        ((Aᵀ * H + Hᵀ * A) * distortionDev A +
          distortionMetric A * Elasticity.deviatoric (Aᵀ * H + Hᵀ * A)) k j * n j) 0 := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hprod_kj : HasDerivAt
        (fun ε : ℝ ↦
          ∑ l : Fin 3, distortionMetric (A + ε • H) k l * distortionDev (A + ε • H) l j)
        (∑ l : Fin 3, ((Aᵀ * H + Hᵀ * A) k l * distortionDev A l j +
          distortionMetric A k l * Elasticity.deviatoric (Aᵀ * H + Hᵀ * A) l j)) 0 := by
      refine HasDerivAt.fun_sum fun l _ ↦ ?_
      have hG := hasDerivAt_distortionMetric_dir A H k l
      have hD := hasDerivAt_distortionDev_dir A H l j
      simpa only [zero_smul, add_zero] using hG.fun_mul hD
    refine (hprod_kj.mul_const (n j)).congr_deriv ?_
    simp [Matrix.mul_apply, Finset.sum_add_distrib]
  have hshear_trac := hρb_ε.mul hsig_vec
  have htot := ((hp_ε.fun_add hps_ε).mul_const (n k)).fun_add hshear_trac
  have hfn : (fun ε : ℝ ↦ mechanicalTraction pHydro bSqFun zetaB (ρ_ε ε) (A + ε • H) n k) =
      fun ε : ℝ ↦ (pHydro (ρ_ε ε) +
          (1 / 4 : ℝ) * ρ_ε ε * zetaB * bSqFun (ρ_ε ε) * shearInvariant (A + ε • H)) * n k +
        (ρ_ε ε * bSqFun (ρ_ε ε)) *
          ∑ j : Fin 3, (distortionMetric (A + ε • H) * distortionDev (A + ε • H)) k j * n j := by
    ext ε
    simp only [mechanicalTraction_def, Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfn]
  refine htot.congr_deriv ?_
  rw [hρ_ε0, zero_smul, add_zero, mechTractionDerivRho_def, mechTractionDerivA_def]
  simp only [Pi.smul_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, Fin.sum_univ_three]
  field_simp
  ring

/-- **Linearized plane-wave mechanical traction derivation of `acousticAction`**: along the
kinematic plane-wave path `\rho_\varepsilon = \rho + \varepsilon \rho (n \cdot \xi)` and
`A_\varepsilon = A + \varepsilon A (\xi \otimes n)` (`\rho ≠ 0`), the `\varepsilon`-derivative of
`mechanicalTraction` at `\varepsilon = 0` equals `\rho` times `acousticAction`. -/
theorem hasDerivAt_planeWave_mechanicalTraction {pHydro bSqFun : ℝ → ℝ} {c₀Sq zetaB ρ : ℝ}
    (hρ : ρ ≠ 0) (hp : HasDerivAt pHydro c₀Sq ρ)
    (hb : HasDerivAt bSqFun (zetaB * bSqFun ρ / ρ) ρ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (n ξ : Fin 3 → ℝ) (k : Fin 3) :
    HasDerivAt
      (fun ε : ℝ ↦
        mechanicalTraction pHydro bSqFun zetaB
          (ρ + ε * (ρ * acousticChi n ξ)) (A + ε • (A * vecOuter ξ n)) n k)
      (ρ * acousticAction c₀Sq (bSqFun ρ) zetaB A n ξ k) 0 := by
  have hd := hasDerivAt_mechanicalTraction_dir hρ hp hb A (A * vecOuter ξ n) n
    (ρ * acousticChi n ξ) k
  refine hd.congr_deriv ?_
  rw [mechTractionDerivRho_def, mechTractionDerivA_def, planeWave_dirDeltaG_eq,
    ← acousticDeltaD_def, ← acousticDeltaSigmaG_def, ← acousticDeltaPsi_def, acousticAction_def]
  simp only [Pi.smul_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, Fin.sum_univ_three]
  field_simp
  ring

end AcousticCalculus

/-! ### 2. Frozen Mechanical Jacobian and Schur-Complement Characteristic Factorization -/

section JacobianFactorization

/-- Planar `2 × 2` acoustic matrix `W_n` in an orthonormal frame `(n, t)` of the computational
plane: `(W_n)_{11} = n \cdot (W_n n)`, `(W_n)_{12} = n \cdot (W_n t)`,
`(W_n)_{21} = t \cdot (W_n n)`, `(W_n)_{22} = t \cdot (W_n t)`. -/
def planarAcousticMatrix (Wn : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (n tvec : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![n ⬝ᵥ Wn n, n ⬝ᵥ Wn tvec], ![tvec ⬝ᵥ Wn n, tvec ⬝ᵥ Wn tvec]]

/-- Definitional equation for `planarAcousticMatrix`. -/
theorem planarAcousticMatrix_def (Wn : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (n tvec : Fin 3 → ℝ) :
    planarAcousticMatrix Wn n tvec =
      Matrix.of ![![n ⬝ᵥ Wn n, n ⬝ᵥ Wn tvec], ![tvec ⬝ᵥ Wn n, tvec ⬝ᵥ Wn tvec]] := rfl

/-- Symmetry `(planarAcousticMatrix ...).IsSymm` of the planar `2 × 2` acoustic matrix induced by
`acousticAction`. -/
theorem isSymm_planarAcousticMatrix (c₀Sq bSq zetaB : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n tvec : Fin 3 → ℝ) :
    (planarAcousticMatrix (acousticAction c₀Sq bSq zetaB A n) n tvec).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · simpa [planarAcousticMatrix] using acousticAction_symm c₀Sq bSq zetaB A n tvec n
  · simpa [planarAcousticMatrix] using acousticAction_symm c₀Sq bSq zetaB A n n tvec
  · rfl

/-- Block normal mechanical Jacobian `A_n^{\mathrm{mech}} = \begin{pmatrix} v_n I & B_{\mathrm{kin}}
\\ C_{\mathrm{trac}} & v_n I_2 \end{pmatrix}` coupling an advected mechanical variable block indexed
by `ι` with the `2`-component computational-plane velocity block `Fin 2`. -/
def frozenMechJacobian {ι : Type*} [DecidableEq ι] (vn : ℝ)
    (B_kin : Matrix ι (Fin 2) ℝ) (C_trac : Matrix (Fin 2) ι ℝ) :
    Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (vn • (1 : Matrix ι ι ℝ)) B_kin C_trac (vn • (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- Definitional equation for `frozenMechJacobian`. -/
theorem frozenMechJacobian_def {ι : Type*} [DecidableEq ι] (vn : ℝ)
    (B_kin : Matrix ι (Fin 2) ℝ) (C_trac : Matrix (Fin 2) ι ℝ) :
    frozenMechJacobian vn B_kin C_trac =
      Matrix.fromBlocks (vn • (1 : Matrix ι ι ℝ)) B_kin C_trac
        (vn • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := rfl

private theorem det_sub_frozenMechJacobian_eq_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hm : 2 ≤ Fintype.card ι) {vn lam : ℝ} (hμ : lam - vn ≠ 0)
    (B_kin : Matrix ι (Fin 2) ℝ) (C_trac : Matrix (Fin 2) ι ℝ) :
    (lam • (1 : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℝ) - frozenMechJacobian vn B_kin C_trac).det =
      (lam - vn) ^ (Fintype.card ι - 2) *
        (C_trac * B_kin -
          ((lam - vn) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
  let μ := lam - vn
  have hblk : lam • (1 : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℝ) - frozenMechJacobian vn B_kin C_trac =
      Matrix.fromBlocks (μ • (1 : Matrix ι ι ℝ)) (-B_kin) (-C_trac)
        (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    ext p q
    rcases p with p | p <;> rcases q with q | q <;>
      simp [frozenMechJacobian_def, Matrix.one_apply, sub_smul, μ]
  rw [hblk]
  let invA : Invertible (μ • (1 : Matrix ι ι ℝ)) :=
    ⟨μ⁻¹ • (1 : Matrix ι ι ℝ),
      by rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hμ, one_smul],
      by rw [smul_mul_smul_comm, one_mul, mul_inv_cancel₀ hμ, one_smul]⟩
  have hinv_eq : (⅟(μ • (1 : Matrix ι ι ℝ))) = μ⁻¹ • (1 : Matrix ι ι ℝ) := rfl
  rw [Matrix.det_fromBlocks₁₁, hinv_eq, Matrix.det_smul, Matrix.det_one, mul_one]
  have hμ' : μ ≠ 0 := hμ
  have hschur : μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      (-C_trac) * (μ⁻¹ • (1 : Matrix ι ι ℝ)) * (-B_kin) =
      (-μ⁻¹) • (C_trac * B_kin - (μ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [hschur, Matrix.det_smul, Fintype.card_fin]
  have hcard : Fintype.card ι = (Fintype.card ι - 2) + 2 := (Nat.sub_add_cancel hm).symm
  rw [hcard, pow_add]
  have hcancel : μ ^ 2 * (-μ⁻¹) ^ 2 = 1 := by
    rw [neg_sq, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hμ')]
  calc
    (μ ^ (Fintype.card ι - 2) * μ ^ 2) * ((-μ⁻¹) ^ 2 *
        (C_trac * B_kin - (μ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det)
      = μ ^ (Fintype.card ι - 2) * (μ ^ 2 * (-μ⁻¹) ^ 2) *
          (C_trac * B_kin - (μ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by ring
    _ = μ ^ (Fintype.card ι - 2) *
          (C_trac * B_kin - (μ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
      rw [hcancel, mul_one]

/-- **Unconditional Schur-complement characteristic polynomial factorization**: for any finite index
type `ι` with `2 ≤ Fintype.card ι`, advective speed `vn`, kinematic coupling `B_kin`, and traction
coupling `C_trac`, and for **every** `lam : ℝ` (including `lam = vn`),
`\det(\lambda I - A_n^{\mathrm{mech}}) = (\lambda - v_n)^{|\iota| - 2} \det(C_{\mathrm{trac}}
B_{\mathrm{kin}} - (\lambda - v_n)^2 I_2)`. -/
theorem det_sub_frozenMechJacobian_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hm : 2 ≤ Fintype.card ι) (vn : ℝ)
    (B_kin : Matrix ι (Fin 2) ℝ) (C_trac : Matrix (Fin 2) ι ℝ) (lam : ℝ) :
    (lam • (1 : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℝ) - frozenMechJacobian vn B_kin C_trac).det =
      (lam - vn) ^ (Fintype.card ι - 2) *
        (C_trac * B_kin -
          ((lam - vn) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
  by_cases hlam : lam = vn
  · rw [hlam]
    let M : ℝ → Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℝ :=
      fun t ↦ t • (1 : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℝ) - frozenMechJacobian vn B_kin C_trac
    have hM_deriv : HasDerivAt (fun t ↦ (M t).det)
        (frobeniusInner (M vn).cofactor (1 : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℝ)) vn := by
      refine hasDerivAt_det fun p q ↦ ?_
      dsimp only [M]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      simpa using
        (((hasDerivAt_id vn).mul_const ((1 : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℝ) p q)).sub_const
          (frozenMechJacobian vn B_kin C_trac p q))
    let S : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t ↦ C_trac * B_kin - ((t - vn) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hS_deriv : HasDerivAt (fun t ↦ (S t).det) (frobeniusInner (S vn).cofactor 0) vn := by
      refine hasDerivAt_det fun a b ↦ ?_
      dsimp only [S]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      have hsq : HasDerivAt (fun t : ℝ ↦ (t - vn) ^ 2) 0 vn := by
        simpa using ((hasDerivAt_id vn).sub_const vn).fun_pow 2
      have hmul := (hsq.mul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) a b)).const_sub
        ((C_trac * B_kin) a b)
      simpa using hmul
    have hpow_cont : ContinuousAt (fun t : ℝ ↦ (t - vn) ^ (Fintype.card ι - 2)) vn :=
      ((continuous_id.sub continuous_const).pow (Fintype.card ι - 2)).continuousAt
    have hdiff_cont : ContinuousAt
        (fun t : ℝ ↦ (M t).det - (t - vn) ^ (Fintype.card ι - 2) * (S t).det) vn :=
      hM_deriv.continuousAt.sub (hpow_cont.mul hS_deriv.continuousAt)
    let seq : ℕ → ℝ := fun k ↦ vn + (1 / 2 : ℝ) ^ k
    have hhalf_tendsto : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds vn) := by
      simpa [seq] using tendsto_const_nhds.add hhalf_tendsto
    have hcomp := hdiff_cont.tendsto.comp hseq_tendsto
    have hseq_zero : (fun k : ℕ ↦
        (M (seq k)).det - (seq k - vn) ^ (Fintype.card ι - 2) * (S (seq k)).det) =
        fun _ ↦ 0 := by
      ext k
      have hne : seq k - vn ≠ 0 := by
        dsimp [seq]
        rw [add_sub_cancel_left]
        positivity
      exact sub_eq_zero.mpr (det_sub_frozenMechJacobian_eq_of_ne hm hne B_kin C_trac)
    rw [Function.comp_def, hseq_zero] at hcomp
    have hzero := tendsto_nhds_unique hcomp tendsto_const_nhds
    exact sub_eq_zero.mp hzero
  · exact det_sub_frozenMechJacobian_eq_of_ne hm (sub_ne_zero.mpr hlam) B_kin C_trac

/-- Index type `Unit ⊕ (Fin 3 × Fin 3)` (`1 + 9 = 10` components) for the advected mechanical GPR
variables `(\delta\rho, \delta A)`: `Sum.inl ()` indexes the mass-density perturbation `\delta\rho`
and `Sum.inr (i, j)` indexes the distortion entry `\delta A_{ij}`. -/
abbrev MechAdvIndex : Type := Unit ⊕ (Fin 3 × Fin 3)

/-- Packing of a scalar density perturbation `\delta\rho` and matrix distortion perturbation
`\delta A` into a vector on `MechAdvIndex`. -/
def packMechAdv (δρ : ℝ) (δA : Matrix (Fin 3) (Fin 3) ℝ) : MechAdvIndex → ℝ
  | Sum.inl () => δρ
  | Sum.inr (i, j) => δA i j

/-- Evaluation of `packMechAdv` on the density component `Sum.inl ()`. -/
@[simp]
theorem packMechAdv_inl (δρ : ℝ) (δA : Matrix (Fin 3) (Fin 3) ℝ) :
    packMechAdv δρ δA (Sum.inl ()) = δρ := rfl

/-- Evaluation of `packMechAdv` on the distortion component `Sum.inr (i, j)`. -/
@[simp]
theorem packMechAdv_inr (δρ : ℝ) (δA : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    packMechAdv δρ δA (Sum.inr (i, j)) = δA i j := rfl

/-- Linearized normal kinematic spatial operator `B_{\mathrm{kin}} : \mathbb{R}^2 \to
\mathbb{R}^{10}` of the continuity equation `\partial_t \rho + v_n \partial_n \rho +
\rho (n \cdot \partial_n v) = 0` and homogeneous GPR distortion equation `\partial_t A + v_n
\partial_n A + A (\partial_n v \otimes n) = 0` in computational-plane basis `(n, tvec)`. -/
def planarKinematicCoupling (ρ : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (n tvec : Fin 3 → ℝ) :
    Matrix MechAdvIndex (Fin 2) ℝ :=
  Matrix.of fun idx b ↦
    let eb := ![n, tvec] b
    match idx with
    | Sum.inl () => ρ * (n ⬝ᵥ eb)
    | Sum.inr (i, j) => (A * vecOuter eb n) i j

/-- Definitional equation for `planarKinematicCoupling`. -/
theorem planarKinematicCoupling_def (ρ : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (n tvec : Fin 3 → ℝ) :
    planarKinematicCoupling ρ A n tvec =
      Matrix.of fun idx b ↦
        match idx with
        | Sum.inl () => ρ * (n ⬝ᵥ (![n, tvec] b))
        | Sum.inr (i, j) => (A * vecOuter (![n, tvec] b) n) i j := rfl

/-- Action of `planarKinematicCoupling` on an in-plane velocity gradient `vPar`: with
`\xi = vPar_0 n + vPar_1 tvec`, it produces the exact linearized continuity and distortion PDE
spatial terms `(\rho (n \cdot \xi), A (\xi \otimes n))`. -/
theorem planarKinematicCoupling_mulVec (ρ : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n tvec : Fin 3 → ℝ) (vPar : Fin 2 → ℝ) :
    planarKinematicCoupling ρ A n tvec *ᵥ vPar =
      packMechAdv (ρ * (n ⬝ᵥ (vPar 0 • n + vPar 1 • tvec)))
        (A * vecOuter (vPar 0 • n + vPar 1 • tvec) n) := by
  ext idx
  rcases idx with ⟨⟨⟩⟩ | ⟨i, j⟩
  · simp only [planarKinematicCoupling_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      packMechAdv_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [planarKinematicCoupling_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, packMechAdv_inr,
      Matrix.mul_apply, vecOuter_apply, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

/-- Linearized normal momentum traction spatial operator `C_{\mathrm{trac}} : \mathbb{R}^{10} \to
\mathbb{R}^2` of `\partial_t v + v_n \partial_n v + \rho^{-1} \partial_n T_{\mathrm{mech}}(\rho, A)
= 0`, projecting `mechTractionDerivRho` and `mechTractionDerivA` onto `(n, tvec)`. -/
noncomputable def planarTractionCoupling (ρ c₀Sq bSq zetaB : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n tvec : Fin 3 → ℝ) : Matrix (Fin 2) MechAdvIndex ℝ :=
  Matrix.of fun a idx ↦
    let ea := ![n, tvec] a
    match idx with
    | Sum.inl () => ea ⬝ᵥ mechTractionDerivRho ρ c₀Sq bSq zetaB A n 1
    | Sum.inr (i, j) =>
        ea ⬝ᵥ mechTractionDerivA bSq zetaB A n
          (Matrix.of fun r s ↦ if r = i ∧ s = j then 1 else 0)

/-- Definitional equation for `planarTractionCoupling`. -/
theorem planarTractionCoupling_def (ρ c₀Sq bSq zetaB : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n tvec : Fin 3 → ℝ) :
    planarTractionCoupling ρ c₀Sq bSq zetaB A n tvec =
      Matrix.of fun a idx ↦
        match idx with
        | Sum.inl () => (![n, tvec] a) ⬝ᵥ mechTractionDerivRho ρ c₀Sq bSq zetaB A n 1
        | Sum.inr (i, j) =>
            (![n, tvec] a) ⬝ᵥ mechTractionDerivA bSq zetaB A n
              (Matrix.of fun r s ↦ if r = i ∧ s = j then 1 else 0) := rfl

/-- Action of `planarTractionCoupling` on a packed mechanical state perturbation `(\delta\rho,
\delta A)`, recovering the `(n, tvec)` projections of
`mechTractionDerivRho + mechTractionDerivA`. -/
theorem planarTractionCoupling_mulVec (ρ c₀Sq bSq zetaB : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n tvec : Fin 3 → ℝ) (a : Fin 2) (δρ : ℝ) (δA : Matrix (Fin 3) (Fin 3) ℝ) :
    (planarTractionCoupling ρ c₀Sq bSq zetaB A n tvec *ᵥ packMechAdv δρ δA) a =
      (![n, tvec] a) ⬝ᵥ
        (mechTractionDerivRho ρ c₀Sq bSq zetaB A n δρ +
          mechTractionDerivA bSq zetaB A n δA) := by
  have hlin_rho : ((![n, tvec] a) ⬝ᵥ mechTractionDerivRho ρ c₀Sq bSq zetaB A n 1) * δρ =
      (![n, tvec] a) ⬝ᵥ mechTractionDerivRho ρ c₀Sq bSq zetaB A n δρ := by
    simp only [mechTractionDerivRho_def, dotProduct, Fin.sum_univ_three, Pi.smul_apply,
      Pi.add_apply, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul]
    ring
  have hlin_A : (∑ p : Fin 3 × Fin 3,
      ((![n, tvec] a) ⬝ᵥ mechTractionDerivA bSq zetaB A n
        (Matrix.of fun r s ↦ if r = p.1 ∧ s = p.2 then 1 else 0)) *
        δA p.1 p.2) =
      (![n, tvec] a) ⬝ᵥ mechTractionDerivA bSq zetaB A n δA := by
    rw [Fintype.sum_prod_type]
    simp only [mechTractionDerivA_def, frobeniusInner_def, Elasticity.deviatoric_apply,
      Fintype.card_fin, Matrix.trace, Matrix.diag_apply, Matrix.mulVec, dotProduct,
      Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_three]
    norm_num
    ring
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  dsimp only [planarTractionCoupling, Matrix.of_apply, packMechAdv]
  rw [hlin_rho, hlin_A, dotProduct_add]

/-- **Exact operator factorization `C_{\mathrm{trac}} B_{\mathrm{kin}} = W_n`**: for `\rho ≠ 0`,
the product of the linearized normal traction operator and kinematic continuity-distortion operator
equals the `2 × 2` planar acoustic matrix `planarAcousticMatrix (acousticAction ...) n tvec`. -/
theorem planarMechCoupling_mul_eq {ρ : ℝ} (hρ : ρ ≠ 0) (c₀Sq bSq zetaB : ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (n tvec : Fin 3 → ℝ) :
    planarTractionCoupling ρ c₀Sq bSq zetaB A n tvec *
        planarKinematicCoupling ρ A n tvec =
      planarAcousticMatrix (acousticAction c₀Sq bSq zetaB A n) n tvec := by
  ext a b
  have hcol : (planarTractionCoupling ρ c₀Sq bSq zetaB A n tvec *
      planarKinematicCoupling ρ A n tvec) a b =
      (planarTractionCoupling ρ c₀Sq bSq zetaB A n tvec *ᵥ
        packMechAdv (ρ * (n ⬝ᵥ (![n, tvec] b))) (A * vecOuter (![n, tvec] b) n)) a := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    refine Fintype.sum_congr _ _ fun idx ↦ ?_
    rcases idx with ⟨⟨⟩⟩ | ⟨i, j⟩ <;> rfl
  rw [hcol, planarTractionCoupling_mulVec]
  have hvec : mechTractionDerivRho ρ c₀Sq bSq zetaB A n (ρ * (n ⬝ᵥ (![n, tvec] b))) +
      mechTractionDerivA bSq zetaB A n (A * vecOuter (![n, tvec] b) n) =
      acousticAction c₀Sq bSq zetaB A n (![n, tvec] b) := by
    ext k
    rw [Pi.add_apply, mechTractionDerivRho_def, mechTractionDerivA_def, planeWave_dirDeltaG_eq,
      ← acousticDeltaD_def, ← acousticDeltaSigmaG_def, ← acousticDeltaPsi_def, acousticAction_def,
      acousticChi_def]
    simp only [Pi.smul_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul, Fin.sum_univ_three]
    field_simp
    ring
  rw [hvec]
  fin_cases a <;> fin_cases b <;> rfl

/-- Concrete `12 × 12` frozen normal mechanical GPR Jacobian in
`(\delta\rho, \delta A, \delta v_\parallel)` coordinates on `MechAdvIndex ⊕ Fin 2`. -/
noncomputable def planarFrozenMechJacobian (vn ρ c₀Sq bSq zetaB : ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (n tvec : Fin 3 → ℝ) :
    Matrix (MechAdvIndex ⊕ Fin 2) (MechAdvIndex ⊕ Fin 2) ℝ :=
  frozenMechJacobian vn (planarKinematicCoupling ρ A n tvec)
    (planarTractionCoupling ρ c₀Sq bSq zetaB A n tvec)

/-- Definitional equation for `planarFrozenMechJacobian`. -/
theorem planarFrozenMechJacobian_def (vn ρ c₀Sq bSq zetaB : ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (n tvec : Fin 3 → ℝ) :
    planarFrozenMechJacobian vn ρ c₀Sq bSq zetaB A n tvec =
      frozenMechJacobian vn (planarKinematicCoupling ρ A n tvec)
        (planarTractionCoupling ρ c₀Sq bSq zetaB A n tvec) := rfl

/-- **Exact GPR mechanical characteristic polynomial factorization**: for `\rho ≠ 0` and all
`\lambda : ℝ`, `\det(\lambda I - A_n^{\mathrm{mech}}) = (\lambda - v_n)^8 \det(W_n -
(\lambda - v_n)^2 I_2)`, proving that the non-advective eigenvalues of the frozen mechanical
Jacobian are precisely `v_n \pm \sqrt{\mu}` for the eigenvalues `\mu` of the `2 × 2` planar
acoustic matrix `W_n`. -/
theorem det_sub_planarFrozenMechJacobian_eq {ρ : ℝ} (hρ : ρ ≠ 0)
    (vn c₀Sq bSq zetaB : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (n tvec : Fin 3 → ℝ) (lam : ℝ) :
    (lam • (1 : Matrix (MechAdvIndex ⊕ Fin 2) (MechAdvIndex ⊕ Fin 2) ℝ) -
        planarFrozenMechJacobian vn ρ c₀Sq bSq zetaB A n tvec).det =
      (lam - vn) ^ 8 *
        (planarAcousticMatrix (acousticAction c₀Sq bSq zetaB A n) n tvec -
          ((lam - vn) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
  have hm : 2 ≤ Fintype.card MechAdvIndex := by decide
  have hcard : Fintype.card MechAdvIndex - 2 = 8 := by decide
  rw [planarFrozenMechJacobian_def, det_sub_frozenMechJacobian_eq hm, hcard,
    planarMechCoupling_mul_eq hρ]

end JacobianFactorization

/-! ### 3. Planar Acoustic Eigenvalues, Reference Limits, and LF Wave Speeds -/

section PlanarEigenvaluesAndWaveSpeeds

/-- Largest eigenvalue formula for the symmetric `2 × 2` planar acoustic tensor:
`\mu_n(W_n) = \frac{1}{2}((W_n)_{11} + (W_n)_{22} +
  \sqrt{((W_n)_{11} - (W_n)_{22})^2 + 4 (W_n)_{12}^2})`. -/
noncomputable def acousticLargestEig (W : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (W 0 0 + W 1 1 + Real.sqrt ((W 0 0 - W 1 1) ^ 2 + 4 * W 0 1 ^ 2))

/-- Definitional equation for `acousticLargestEig`. -/
theorem acousticLargestEig_def (W : Matrix (Fin 2) (Fin 2) ℝ) :
    acousticLargestEig W =
      (1 / 2 : ℝ) * (W 0 0 + W 1 1 + Real.sqrt ((W 0 0 - W 1 1) ^ 2 + 4 * W 0 1 ^ 2)) := rfl

/-- For any symmetric `2 × 2` matrix `W` (`W_{10} = W_{01}`), `\mu_n(W)` is a root of its
characteristic polynomial `\lambda^2 - \mathrm{tr}(W)\lambda + \det(W) = 0` and dominates both
diagonal entries `W_{00}` and `W_{11}`. -/
theorem acousticLargestEig_is_root_and_ge_diag {W : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : W 1 0 = W 0 1) :
    acousticLargestEig W ^ 2 - W.trace * acousticLargestEig W + W.det = 0 ∧
    W 0 0 ≤ acousticLargestEig W ∧ W 1 1 ≤ acousticLargestEig W := by
  have hdisc_nn : 0 ≤ (W 0 0 - W 1 1) ^ 2 + 4 * W 0 1 ^ 2 := by positivity
  have hsqrt_sq : Real.sqrt ((W 0 0 - W 1 1) ^ 2 + 4 * W 0 1 ^ 2) ^ 2 =
      (W 0 0 - W 1 1) ^ 2 + 4 * W 0 1 ^ 2 := Real.sq_sqrt hdisc_nn
  have htr : W.trace = W 0 0 + W 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
  have hdet : W.det = W 0 0 * W 1 1 - W 0 1 * W 1 0 := Matrix.det_fin_two W
  refine ⟨?_, ?_, ?_⟩
  · rw [acousticLargestEig, htr, hdet, hsym]
    calc
      ((1 / 2 : ℝ) * (W 0 0 + W 1 1 + Real.sqrt ((W 0 0 - W 1 1) ^ 2 + 4 * W 0 1 ^ 2))) ^ 2 -
          (W 0 0 + W 1 1) *
            ((1 / 2 : ℝ) * (W 0 0 + W 1 1 + Real.sqrt ((W 0 0 - W 1 1) ^ 2 + 4 * W 0 1 ^ 2))) +
          (W 0 0 * W 1 1 - W 0 1 * W 0 1)
        = (1 / 4 : ℝ) * (Real.sqrt ((W 0 0 - W 1 1) ^ 2 + 4 * W 0 1 ^ 2) ^ 2 -
            ((W 0 0 - W 1 1) ^ 2 + 4 * W 0 1 ^ 2)) := by ring
      _ = 0 := by rw [hsqrt_sq, sub_self, mul_zero]
  · have h1 : W 0 0 - W 1 1 ≤ Real.sqrt ((W 0 0 - W 1 1) ^ 2 + 4 * W 0 1 ^ 2) := by
      have hsq : (W 0 0 - W 1 1) ^ 2 ≤ (W 0 0 - W 1 1) ^ 2 + 4 * W 0 1 ^ 2 := by
        linarith [sq_nonneg (W 0 1)]
      calc
        W 0 0 - W 1 1 ≤ |W 0 0 - W 1 1| := le_abs_self _
        _ = Real.sqrt ((W 0 0 - W 1 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((W 0 0 - W 1 1) ^ 2 + 4 * W 0 1 ^ 2) := Real.sqrt_le_sqrt hsq
    rw [acousticLargestEig]; linarith
  · have h1 : W 1 1 - W 0 0 ≤ Real.sqrt ((W 0 0 - W 1 1) ^ 2 + 4 * W 0 1 ^ 2) := by
      have hsq : (W 1 1 - W 0 0) ^ 2 ≤ (W 0 0 - W 1 1) ^ 2 + 4 * W 0 1 ^ 2 := by
        have : (W 1 1 - W 0 0) ^ 2 = (W 0 0 - W 1 1) ^ 2 := by ring
        linarith [sq_nonneg (W 0 1)]
      calc
        W 1 1 - W 0 0 ≤ |W 1 1 - W 0 0| := le_abs_self _
        _ = Real.sqrt ((W 1 1 - W 0 0) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((W 0 0 - W 1 1) ^ 2 + 4 * W 0 1 ^ 2) := Real.sqrt_le_sqrt hsq
    rw [acousticLargestEig]; linarith

/-- For any symmetric `2 × 2` matrix `W` (`W_{10} = W_{01}`), `\mu_n(W)` is the largest real root of
its characteristic polynomial: every root `\lambda` of `\lambda^2 - \mathrm{tr}(W)\lambda +
\det(W) = 0` satisfies `\lambda \le \mu_n(W)`. -/
theorem le_acousticLargestEig_of_root {W : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : W 1 0 = W 0 1) {lam : ℝ} (hroot : lam ^ 2 - W.trace * lam + W.det = 0) :
    lam ≤ acousticLargestEig W := by
  have htr : W.trace = W 0 0 + W 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
  have hdet : W.det = W 0 0 * W 1 1 - W 0 1 * W 1 0 := Matrix.det_fin_two W
  have hsq : (2 * lam - (W 0 0 + W 1 1)) ^ 2 = (W 0 0 - W 1 1) ^ 2 + 4 * W 0 1 ^ 2 := by
    rw [htr, hdet, hsym] at hroot
    linear_combination 4 * hroot
  have hle_abs : 2 * lam - (W 0 0 + W 1 1) ≤
      Real.sqrt ((W 0 0 - W 1 1) ^ 2 + 4 * W 0 1 ^ 2) := by
    calc
      2 * lam - (W 0 0 + W 1 1) ≤ |2 * lam - (W 0 0 + W 1 1)| := le_abs_self _
      _ = Real.sqrt ((2 * lam - (W 0 0 + W 1 1)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ = Real.sqrt ((W 0 0 - W 1 1) ^ 2 + 4 * W 0 1 ^ 2) := by rw [hsq]
  rw [acousticLargestEig]
  linarith

/-- Reference-state check (`A = I_3`, `n` and `tvec` orthonormal): for any `c₀Sq, bSq, zetaB`,
`acousticAction` on `A = I_3` gives `W_n n = (c₀Sq + \frac{4}{3} bSq) n` and
`W_n tvec = bSq tvec`, so `\mu_n = \max(c₀Sq + \frac{4}{3} bSq, bSq)`. -/
theorem acousticAction_identity_matrix {c₀Sq bSq zetaB : ℝ} {n tvec : Fin 3 → ℝ}
    (hnn : n ⬝ᵥ n = 1) (hnt : n ⬝ᵥ tvec = 0) :
    acousticAction c₀Sq bSq zetaB 1 n n = (c₀Sq + (4 / 3 : ℝ) * bSq) • n ∧
    acousticAction c₀Sq bSq zetaB 1 n tvec = bSq • tvec := by
  have hdev1 : distortionDev (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    change Elasticity.deviatoric ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1) = 0
    rw [Matrix.transpose_one, Matrix.mul_one, Elasticity.deviatoric_one]
  have hpsi1 : shearInvariant (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    simp [shearInvariant_def, hdev1]
  have hG1 : distortionMetric (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    simp [distortionMetric_def]
  have hvec_n : ∀ u : Fin 3 → ℝ,
      ((vecOuter n u + vecOuter u n) *ᵥ n) = (u ⬝ᵥ n) • n + u := by
    intro u
    ext i
    simp only [Matrix.mulVec, Matrix.add_apply, vecOuter_apply, dotProduct, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    have hnn' : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using hnn
    calc
      (n i * u 0 + u i * n 0) * n 0 + (n i * u 1 + u i * n 1) * n 1 +
          (n i * u 2 + u i * n 2) * n 2
        = n i * (u 0 * n 0 + u 1 * n 1 + u 2 * n 2) +
            u i * (n 0 * n 0 + n 1 * n 1 + n 2 * n 2) := by ring
      _ = (u 0 * n 0 + u 1 * n 1 + u 2 * n 2) * n i + u i := by rw [hnn']; ring
  have htr_outer : ∀ u : Fin 3 → ℝ, (vecOuter n u + vecOuter u n).trace = 2 * (n ⬝ᵥ u) := by
    intro u
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.add_apply, vecOuter_apply, dotProduct,
      Fin.sum_univ_three]
    ring
  constructor
  · have hq : acousticQ 1 n = n := by simp [acousticQ, hG1]
    have hchi : acousticChi n n = 1 := hnn
    have hdSig : acousticDeltaSigmaG 1 n n *ᵥ n = (4 / 3 : ℝ) • n := by
      rw [acousticDeltaSigmaG, hdev1, Matrix.mul_zero, zero_add, hG1, Matrix.one_mul,
        acousticDeltaD, Elasticity.deviatoric_def, Fintype.card_fin, acousticDeltaG, hq,
        htr_outer, hnn]
      ext i
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat]
      have hn := congrFun (hvec_n n) i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hnn, one_mul] at hn
      rw [hn]
      ring
    rw [acousticAction]
    simp only [hchi, hpsi1, hdev1, mul_zero, smul_zero, zero_add, add_zero,
      acousticDeltaPsi, frobeniusInner_zero_left]
    rw [Matrix.smul_mulVec, hdSig]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · have hq : acousticQ 1 tvec = tvec := by simp [acousticQ, hG1]
    have hchi : acousticChi n tvec = 0 := hnt
    have hdSig : acousticDeltaSigmaG 1 n tvec *ᵥ n = tvec := by
      rw [acousticDeltaSigmaG, hdev1, Matrix.mul_zero, zero_add, hG1, Matrix.one_mul,
        acousticDeltaD, Elasticity.deviatoric_def, Fintype.card_fin, acousticDeltaG, hq,
        htr_outer, hnt]
      simp only [mul_zero, zero_smul, smul_zero, sub_zero]
      have hn := hvec_n tvec
      have htn : tvec ⬝ᵥ n = 0 := by rw [dotProduct_comm, hnt]
      simpa [htn] using hn
    rw [acousticAction]
    simp only [hchi, hpsi1, hdev1, mul_zero, smul_zero, zero_add, add_zero,
      acousticDeltaPsi, frobeniusInner_zero_left]
    rw [Matrix.smul_mulVec, hdSig]
    simp

/-- **Stiffened-gas undeformed reference limit**: at `A = I_3` for any orthonormal basis
`(n, tvec)` and `0 ≤ c₀Sq`, the largest eigenvalue of `W_n^{\mathrm{SG}}` is
`\mu_n = c_{0,\mathrm{SG}}^2 + \frac{4}{3} c_s^2`. -/
theorem acousticLargestEig_SG_reference {c₀Sq c_s : ℝ} (hc₀ : 0 ≤ c₀Sq)
    {n tvec : Fin 3 → ℝ} (hnn : n ⬝ᵥ n = 1) (htt : tvec ⬝ᵥ tvec = 1) (hnt : n ⬝ᵥ tvec = 0) :
    acousticLargestEig (planarAcousticMatrix (acousticActionSG c₀Sq c_s 1 n) n tvec) =
      c₀Sq + (4 / 3 : ℝ) * c_s ^ 2 := by
  rcases acousticAction_identity_matrix (c₀Sq := c₀Sq) (bSq := c_s ^ 2) (zetaB := 0) hnn hnt with
    ⟨hWn, hWt⟩
  have hdiff_nn : 0 ≤ c₀Sq + (4 / 3 : ℝ) * c_s ^ 2 - c_s ^ 2 := by nlinarith [sq_nonneg c_s]
  simp only [acousticLargestEig, planarAcousticMatrix, acousticActionSG, hWn, hWt,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct_smul, smul_eq_mul,
    hnn, htt, hnt, mul_one, mul_zero]
  rw [show (4 : ℝ) * 0 ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hdiff_nn]
  ring

/-- **Barton–Romenski undeformed reference limit**: at the thermodynamic reference state
`(A, \nu, s) = (I_3, 1, 0)` with `K₀ = c_{L,0}^2 - \frac{4}{3} b_0^2`, `α_B ≠ 0`, and
`b_0^2 ≤ c_{L,0}^2`, `c_{0,\mathrm{BR}}^2 = K₀` and `\mu_n(W_n^{\mathrm{BR}}) = c_{L,0}^2`. -/
theorem acousticLargestEig_BR_reference {K₀ cL0Sq α_B γ_B c_v T₀ b₀ betaB : ℝ}
    (hK₀ : K₀ = cL0Sq - (4 / 3 : ℝ) * b₀ ^ 2) (hα : α_B ≠ 0) (hb : b₀ ^ 2 ≤ cL0Sq)
    {n tvec : Fin 3 → ℝ} (hnn : n ⬝ᵥ n = 1) (htt : tvec ⬝ᵥ tvec = 1) (hnt : n ⬝ᵥ tvec = 0) :
    bartonSoundSpeedSq K₀ α_B γ_B c_v T₀ 1 0 = K₀ ∧
    acousticLargestEig
        (planarAcousticMatrix
          (acousticActionBR (bartonSoundSpeedSq K₀ α_B γ_B c_v T₀ 1 0) b₀ betaB 1 1 n) n tvec) =
      cL0Sq := by
  have hc0 : bartonSoundSpeedSq K₀ α_B γ_B c_v T₀ 1 0 = K₀ := by
    simp only [bartonSoundSpeedSq, Real.one_rpow, mul_one, zero_div, Real.exp_zero, sub_self,
      mul_zero, add_zero]
    have hsub : 2 * α_B + 1 - (α_B + 1) = α_B := by ring
    rw [hsub, div_mul_cancel₀ K₀ hα]
  refine ⟨hc0, ?_⟩
  rw [hc0]
  have hb1 : b₀ ^ 2 * (1 : ℝ) ^ betaB = b₀ ^ 2 := by simp
  rcases acousticAction_identity_matrix (c₀Sq := K₀) (bSq := b₀ ^ 2) (zetaB := betaB) hnn hnt with
    ⟨hWn, hWt⟩
  have hdiff_nn : 0 ≤ K₀ + (4 / 3 : ℝ) * b₀ ^ 2 - b₀ ^ 2 := by linarith
  simp only [acousticLargestEig, planarAcousticMatrix, acousticActionBR, hb1, hWn, hWt,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct_smul, smul_eq_mul,
    hnn, htt, hnt, mul_one, mul_zero]
  rw [show (4 : ℝ) * 0 ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hdiff_nn, hK₀]
  ring

/-- **Isotropic compressed/expanded state check (`A = s I_3`)**: for any scalar `s : ℝ` and
orthonormal `(n, tvec)`, `acousticAction` on `A = s • 1` gives
`W_n n = (c₀Sq + \frac{4}{3} bSq s^4) n` and `W_n tvec = (bSq s^4) tvec`. -/
theorem acousticAction_smul_one {c₀Sq bSq zetaB s : ℝ} {n tvec : Fin 3 → ℝ}
    (hnn : n ⬝ᵥ n = 1) (hnt : n ⬝ᵥ tvec = 0) :
    acousticAction c₀Sq bSq zetaB (s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) n n =
      (c₀Sq + (4 / 3 : ℝ) * bSq * s ^ 4) • n ∧
    acousticAction c₀Sq bSq zetaB (s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) n tvec =
      (bSq * s ^ 4) • tvec := by
  have hG : distortionMetric (s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      (s ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [distortionMetric_def, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, sq]
  have hdev : distortionDev (s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
    rw [distortionDev_def, hG, Elasticity.deviatoric_smul, Elasticity.deviatoric_one, smul_zero]
  have hpsi : shearInvariant (s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
    simp [shearInvariant_def, hdev]
  have hq : ∀ ξ : Fin 3 → ℝ,
      acousticQ (s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ξ = (s ^ 2) • ξ := fun ξ ↦ by
    rw [acousticQ_def, hG, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hdG : ∀ ξ : Fin 3 → ℝ,
      acousticDeltaG (s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) n ξ =
        (s ^ 2) • acousticDeltaG 1 n ξ := fun ξ ↦ by
    rw [acousticDeltaG_def, hq, acousticDeltaG_def]
    simp only [acousticQ_def, distortionMetric_def, Matrix.transpose_one, Matrix.mul_one,
      Matrix.one_mulVec]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, vecOuter_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdSig : ∀ ξ : Fin 3 → ℝ,
      acousticDeltaSigmaG (s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) n ξ =
        (s ^ 4) • acousticDeltaSigmaG 1 n ξ := fun ξ ↦ by
    have hdev1 : distortionDev (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
      rw [distortionDev_def, distortionMetric_def, Matrix.transpose_one, Matrix.mul_one,
        Elasticity.deviatoric_one]
    have hG1 : distortionMetric (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
      simp [distortionMetric_def]
    rw [acousticDeltaSigmaG_def, hdev, Matrix.mul_zero, zero_add, hG, acousticDeltaD_def, hdG,
      Elasticity.deviatoric_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      acousticDeltaSigmaG_def, hdev1, Matrix.mul_zero, zero_add, hG1, Matrix.one_mul,
      acousticDeltaD_def]
    ring_nf
  have hact : ∀ ξ : Fin 3 → ℝ,
      acousticAction c₀Sq bSq zetaB (s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) n ξ =
        acousticAction c₀Sq (bSq * s ^ 4) zetaB 1 n ξ := fun ξ ↦ by
    have hdev1 : distortionDev (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
      rw [distortionDev_def, distortionMetric_def, Matrix.transpose_one, Matrix.mul_one,
        Elasticity.deviatoric_one]
    have hpsi1 : shearInvariant (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
      simp [shearInvariant_def, hdev1]
    rw [acousticAction_def, hpsi, hdev, hdSig, acousticDeltaPsi_def, hdev, frobeniusInner_zero_left,
      acousticAction_def, hpsi1, hdev1, acousticDeltaPsi_def, hdev1, frobeniusInner_zero_left]
    simp only [mul_zero, smul_zero, zero_add, add_zero, Matrix.smul_mulVec]
    rw [smul_smul]
  rcases acousticAction_identity_matrix (c₀Sq := c₀Sq) (bSq := bSq * s ^ 4) (zetaB := zetaB)
      hnn hnt with ⟨hWn, hWt⟩
  refine ⟨?_, ?_⟩
  · rw [hact n, hWn, mul_assoc]
  · rw [hact tvec, hWt]

/-- **General isotropic planar largest eigenvalue**: at `A = s • 1` for an orthonormal frame
`(n, tvec)`, when `0 ≤ c₀Sq + (1 / 3 : ℝ) * bSq * s ^ 4` (for instance `0 ≤ c₀Sq` and `0 ≤ bSq`),
`\mu_n = c_0^2 + \frac{4}{3} b^2 s^4`. -/
theorem acousticLargestEig_isotropic {c₀Sq bSq zetaB s : ℝ}
    (hdiff : 0 ≤ c₀Sq + (1 / 3 : ℝ) * bSq * s ^ 4)
    {n tvec : Fin 3 → ℝ} (hnn : n ⬝ᵥ n = 1) (htt : tvec ⬝ᵥ tvec = 1) (hnt : n ⬝ᵥ tvec = 0) :
    acousticLargestEig
        (planarAcousticMatrix
          (acousticAction c₀Sq bSq zetaB (s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) n) n tvec) =
      c₀Sq + (4 / 3 : ℝ) * bSq * s ^ 4 := by
  rcases acousticAction_smul_one (c₀Sq := c₀Sq) (bSq := bSq) (zetaB := zetaB) (s := s)
      hnn hnt with ⟨hWn, hWt⟩
  have hdiff' : 0 ≤ c₀Sq + (4 / 3 : ℝ) * bSq * s ^ 4 - bSq * s ^ 4 := by linarith
  simp only [acousticLargestEig, planarAcousticMatrix, hWn, hWt, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct_smul, smul_eq_mul, hnn, htt, hnt,
    mul_one, mul_zero]
  rw [show (4 : ℝ) * 0 ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hdiff']
  ring

/-- **Stiffened-gas isotropic planar largest eigenvalue**: at `A = s • 1` for an orthonormal frame
`(n, tvec)` and `0 ≤ c₀Sq + (1 / 3 : ℝ) * c_s ^ 2 * s ^ 4` (in particular whenever `0 ≤ c₀Sq`),
`\mu_n(W_n^{\mathrm{SG}}) = c_{0,\mathrm{SG}}^2 + \frac{4}{3} c_s^2 s^4`. -/
theorem acousticLargestEig_SG_isotropic {c₀Sq c_s s : ℝ}
    (hdiff : 0 ≤ c₀Sq + (1 / 3 : ℝ) * c_s ^ 2 * s ^ 4)
    {n tvec : Fin 3 → ℝ} (hnn : n ⬝ᵥ n = 1) (htt : tvec ⬝ᵥ tvec = 1) (hnt : n ⬝ᵥ tvec = 0) :
    acousticLargestEig
        (planarAcousticMatrix
          (acousticActionSG c₀Sq c_s (s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) n) n tvec) =
      c₀Sq + (4 / 3 : ℝ) * c_s ^ 2 * s ^ 4 :=
  acousticLargestEig_isotropic (c₀Sq := c₀Sq) (bSq := c_s ^ 2) (zetaB := 0) (s := s)
    hdiff hnn htt hnt

/-- **Barton–Romenski isotropic planar largest eigenvalue**: at `A = s • 1` for an orthonormal
frame `(n, tvec)`, when `0 ≤ c₀Sq + (1 / 3 : ℝ) * (b₀ ^ 2 * ν ^ betaB) * s ^ 4` (for instance
`0 ≤ c₀Sq` and `0 ≤ ν`),
`\mu_n(W_n^{\mathrm{BR}}) = c_{0,\mathrm{BR}}^2 + \frac{4}{3} b_0^2 \nu^{\beta_B} s^4`. -/
theorem acousticLargestEig_BR_isotropic {c₀Sq b₀ betaB ν s : ℝ}
    (hdiff : 0 ≤ c₀Sq + (1 / 3 : ℝ) * (b₀ ^ 2 * ν ^ betaB) * s ^ 4)
    {n tvec : Fin 3 → ℝ} (hnn : n ⬝ᵥ n = 1) (htt : tvec ⬝ᵥ tvec = 1) (hnt : n ⬝ᵥ tvec = 0) :
    acousticLargestEig
        (planarAcousticMatrix
          (acousticActionBR c₀Sq b₀ betaB ν (s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) n) n tvec) =
      c₀Sq + (4 / 3 : ℝ) * (b₀ ^ 2 * ν ^ betaB) * s ^ 4 :=
  acousticLargestEig_isotropic (c₀Sq := c₀Sq) (bSq := b₀ ^ 2 * ν ^ betaB) (zetaB := betaB)
    (s := s) hdiff hnn htt hnt

/-- Finite-deformation mechanical LF wave speed
`a_f[W_n] = C_{\mathrm{LF}} \max(|v_{n,L}| + \sqrt{\mu_{n,L}}, |v_{n,R}| + \sqrt{\mu_{n,R}})`. -/
noncomputable def finiteDeformationLFSpeed (cLF vnL vnR muL muR : ℝ) : ℝ :=
  cLF * max (|vnL| + Real.sqrt muL) (|vnR| + Real.sqrt muR)

/-- Definitional equation for `finiteDeformationLFSpeed`. -/
theorem finiteDeformationLFSpeed_def (cLF vnL vnR muL muR : ℝ) :
    finiteDeformationLFSpeed cLF vnL vnR muL muR =
      cLF * max (|vnL| + Real.sqrt muL) (|vnR| + Real.sqrt muR) := rfl

/-- Active-`J` calibrated LF wave speed
`a_f^J = C_{\mathrm{LF}} \max_{a}(|v_{n,a}| +
  \sqrt{\mu_{n,a} + c_h^2 T_a / c_v + \kappa_J c_h^2 |J_a|_2^2})`. -/
noncomputable def activeJLFSpeed (cLF c_h c_v kappaJ : ℝ) (vnL vnR muL muR TL TR : ℝ)
    (JL JR : Fin 3 → ℝ) : ℝ :=
  cLF * max
    (|vnL| + Real.sqrt (muL + c_h ^ 2 * (TL / c_v) + kappaJ * c_h ^ 2 * (JL ⬝ᵥ JL)))
    (|vnR| + Real.sqrt (muR + c_h ^ 2 * (TR / c_v) + kappaJ * c_h ^ 2 * (JR ⬝ᵥ JR)))

/-- Definitional equation for `activeJLFSpeed`. -/
theorem activeJLFSpeed_def (cLF c_h c_v kappaJ : ℝ) (vnL vnR muL muR TL TR : ℝ)
    (JL JR : Fin 3 → ℝ) :
    activeJLFSpeed cLF c_h c_v kappaJ vnL vnR muL muR TL TR JL JR =
      cLF * max
        (|vnL| + Real.sqrt (muL + c_h ^ 2 * (TL / c_v) + kappaJ * c_h ^ 2 * (JL ⬝ᵥ JL)))
        (|vnR| + Real.sqrt (muR + c_h ^ 2 * (TR / c_v) + kappaJ * c_h ^ 2 * (JR ⬝ᵥ JR))) := rfl

/-- Setting `c_h = 0` in `activeJLFSpeed` recovers `finiteDeformationLFSpeed`. -/
@[simp]
theorem activeJLFSpeed_ch_zero (cLF c_v kappaJ vnL vnR muL muR TL TR : ℝ)
    (JL JR : Fin 3 → ℝ) :
    activeJLFSpeed cLF 0 c_v kappaJ vnL vnR muL muR TL TR JL JR =
      finiteDeformationLFSpeed cLF vnL vnR muL muR := by
  simp [activeJLFSpeed, finiteDeformationLFSpeed]

end PlanarEigenvaluesAndWaveSpeeds

end Papers.arxiv_2610_34755
