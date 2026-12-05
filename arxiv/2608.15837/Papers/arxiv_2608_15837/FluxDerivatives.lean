module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zefeng Chen, Riccardo Demattè, Walter
   Boscheri, Stephen Millmore, "A Structure- and Pressure-Positivity-Preserving Semi-implicit
   IMEX Finite Volume Scheme for Ideal MHD at All Acoustic Mach and Alfvén Mach Numbers with
   Generic Equation of State", arXiv:2608.15837, https://arxiv.org/abs/2608.15837. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15837.FluxSplitting
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic

/-!
# Exact Fréchet Derivatives of Conserved Ideal MHD Fluxes (§2.3)

Formalization of the exact conserved-variable Fréchet derivative formulas relating the fluxes
`fluxAdvectiveConserved`, `fluxPressureConserved`, `fluxMagneticConserved`, and `flux1DConserved`
to the explicit `8 × 8` Jacobian matrices `jacobianAdvective`, `jacobianPressure`, and
`jacobianMagnetic` (`arXiv:2608.15837`, Section 2.3):

1. `hasFDerivAt_fluxAdvectiveConserved`: `D(F^c)(U) = J^c(u, v, w)` for `U 0 ≠ 0`.
2. `hasFDerivAt_fluxPressureConserved`:
   `D(F^p)(U) = J^p(ρ, u, v, w, p, e, Bx, By, Bz, ∂p/∂ρ, ∂p/∂e)`
   for `U 0 ≠ 0` and differentiable EOS `pEOS`.
3. `hasFDerivAt_fluxMagneticConserved`: `D(F^B)(U) = J^B(ρ, u, v, w, Bx, By, Bz)` for `U 0 ≠ 0`.
4. `hasFDerivAt_flux1DConserved`: `D(F_1D)(U) = J^c + J^p + J^B` for `U 0 ≠ 0`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2608_15837`.
-/

public section

namespace Papers.arxiv_2608_15837

open Matrix

/-! ## 1. Exact Fréchet Differentiability of the Three Conserved Fluxes (§2.3) -/

section FluxFrechetDerivatives

private theorem hasFDerivAt_proj (k : Fin 8) (U : Fin 8 → ℝ) :
    HasFDerivAt (fun x : Fin 8 → ℝ ↦ x k) (ContinuousLinearMap.proj (R := ℝ) k) U :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) k).hasFDerivAt

private theorem hasFDerivAt_div_fn {f g : (Fin 8 → ℝ) → ℝ}
    {f' g' : (Fin 8 → ℝ) →L[ℝ] ℝ} {U : Fin 8 → ℝ}
    (hf : HasFDerivAt f f' U) (hg : HasFDerivAt g g' U) (hg0 : g U ≠ 0) :
    HasFDerivAt (fun x ↦ f x / g x)
      ((1 / g U) • f' - (f U / g U ^ 2) • g') U := by
  have hinv := (hasFDerivAt_inv hg0).comp U hg
  have hmul := hf.mul hinv
  have hdiv : (fun x ↦ f x / g x) = (fun x ↦ f x * (g x)⁻¹) := by
    ext x
    exact div_eq_mul_inv (f x) (g x)
  rw [hdiv]
  refine hmul.congr_fderiv ?_
  ext v
  simp [smul_eq_mul]
  ring

private theorem hasFDerivAt_sq_fn {f : (Fin 8 → ℝ) → ℝ}
    {f' : (Fin 8 → ℝ) →L[ℝ] ℝ} {U : Fin 8 → ℝ} (hf : HasFDerivAt f f' U) :
    HasFDerivAt (fun x ↦ f x ^ 2) ((2 * f U) • f') U := by
  have hmul := hf.mul hf
  have hsq : (fun x ↦ f x ^ 2) = (fun x ↦ f x * f x) := by
    ext x
    ring
  rw [hsq]
  refine hmul.congr_fderiv ?_
  ext v
  simp [smul_eq_mul]
  ring

private theorem clm_comp_mulVecLin_eq_row (M : Matrix (Fin 8) (Fin 8) ℝ) (i : Fin 8)
    (φ : (Fin 8 → ℝ) →L[ℝ] ℝ)
    (hrow : ∀ v : Fin 8 → ℝ, φ v = ∑ j : Fin 8, M i j * v j) :
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (LinearMap.toContinuousLinearMap M.mulVecLin) = φ := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  exact (hrow v).symm

/-- Exact Fréchet derivative of `fluxAdvectiveConserved` equals `jacobianAdvective`
when `U 0 ≠ 0`. -/
theorem hasFDerivAt_fluxAdvectiveConserved {U : Fin 8 → ℝ} (hρ : U 0 ≠ 0) :
    HasFDerivAt fluxAdvectiveConserved
      (LinearMap.toContinuousLinearMap
        (jacobianAdvective (U 1 / U 0) (U 2 / U 0) (U 3 / U 0)).mulVecLin) U := by
  rw [fluxAdvectiveConserved_def, hasFDerivAt_pi']
  intro i
  have hp0 := hasFDerivAt_proj 0 U
  have hp1 := hasFDerivAt_proj 1 U
  have hp2 := hasFDerivAt_proj 2 U
  have hp3 := hasFDerivAt_proj 3 U
  have h0_sq : U 0 ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  have h20_sq : 2 * U 0 ^ 2 ≠ 0 := mul_ne_zero two_ne_zero h0_sq
  fin_cases i
  · refine hp1.congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianAdvective_apply, Fin.sum_univ_eight]
  · have h := hasFDerivAt_div_fn (hasFDerivAt_sq_fn hp1) hp0 hρ
    refine h.congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianAdvective_apply, Fin.sum_univ_eight]
    field_simp
    ring
  · have h := hasFDerivAt_div_fn (hp1.mul hp2) hp0 hρ
    refine h.congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianAdvective_apply, Fin.sum_univ_eight]
    field_simp
    ring
  · have h := hasFDerivAt_div_fn (hp1.mul hp3) hp0 hρ
    refine h.congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianAdvective_apply, Fin.sum_univ_eight]
    field_simp
    ring
  · have hnum : HasFDerivAt (fun x : Fin 8 → ℝ ↦ x 1 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))
        ((U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2) • ContinuousLinearMap.proj (R := ℝ) 1 +
          U 1 • ((2 * U 1) • ContinuousLinearMap.proj (R := ℝ) 1 +
            (2 * U 2) • ContinuousLinearMap.proj (R := ℝ) 2 +
            (2 * U 3) • ContinuousLinearMap.proj (R := ℝ) 3)) U := by
      have hsum := ((hasFDerivAt_sq_fn hp1).add (hasFDerivAt_sq_fn hp2)).add
        (hasFDerivAt_sq_fn hp3)
      refine (hp1.mul hsum).congr_fderiv ?_
      ext v
      simp [smul_eq_mul]
      ring
    have hden : HasFDerivAt (fun x : Fin 8 → ℝ ↦ 2 * x 0 ^ 2)
        ((4 * U 0) • ContinuousLinearMap.proj (R := ℝ) 0) U := by
      refine ((hasFDerivAt_sq_fn hp0).const_mul (2 : ℝ)).congr_fderiv ?_
      ext v
      simp [smul_eq_mul]
      ring
    have h := hasFDerivAt_div_fn hnum hden h20_sq
    refine h.congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianAdvective_apply, Fin.sum_univ_eight]
    field_simp
    ring
  · refine (hasFDerivAt_const (0 : ℝ) U).congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianAdvective_apply, Fin.sum_univ_eight]
  · refine (hasFDerivAt_const (0 : ℝ) U).congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianAdvective_apply, Fin.sum_univ_eight]
  · refine (hasFDerivAt_const (0 : ℝ) U).congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianAdvective_apply, Fin.sum_univ_eight]

private theorem hasFDerivAt_conservedKineticEnergy {U : Fin 8 → ℝ} (hρ : U 0 ≠ 0) :
    HasFDerivAt conservedKineticEnergy
      (((U 1 / U 0) • ContinuousLinearMap.proj (R := ℝ) 1 +
        (U 2 / U 0) • ContinuousLinearMap.proj (R := ℝ) 2 +
        (U 3 / U 0) • ContinuousLinearMap.proj (R := ℝ) 3) -
        (((1 / 2 : ℝ) * ((U 1 / U 0) ^ 2 + (U 2 / U 0) ^ 2 + (U 3 / U 0) ^ 2)) •
          ContinuousLinearMap.proj (R := ℝ) 0)) U := by
  have hp0 := hasFDerivAt_proj 0 U
  have hp1 := hasFDerivAt_proj 1 U
  have hp2 := hasFDerivAt_proj 2 U
  have hp3 := hasFDerivAt_proj 3 U
  have hnum := ((hasFDerivAt_sq_fn hp1).add (hasFDerivAt_sq_fn hp2)).add (hasFDerivAt_sq_fn hp3)
  have hden := hp0.const_mul (2 : ℝ)
  have h2ρ : 2 * U 0 ≠ 0 := mul_ne_zero two_ne_zero hρ
  have h := hasFDerivAt_div_fn hnum hden h2ρ
  rw [conservedKineticEnergy_def]
  refine h.congr_fderiv ?_
  ext v
  simp [smul_eq_mul]
  field_simp

private theorem hasFDerivAt_conservedMagneticEnergy (U : Fin 8 → ℝ) :
    HasFDerivAt conservedMagneticEnergy
      (U 5 • ContinuousLinearMap.proj (R := ℝ) 5 +
        U 6 • ContinuousLinearMap.proj (R := ℝ) 6 +
        U 7 • ContinuousLinearMap.proj (R := ℝ) 7) U := by
  have hp5 := hasFDerivAt_proj 5 U
  have hp6 := hasFDerivAt_proj 6 U
  have hp7 := hasFDerivAt_proj 7 U
  have hsum := ((hasFDerivAt_sq_fn hp5).add (hasFDerivAt_sq_fn hp6)).add (hasFDerivAt_sq_fn hp7)
  have h := hsum.const_mul (1 / 2 : ℝ)
  rw [conservedMagneticEnergy_def]
  refine h.congr_fderiv ?_
  ext v
  simp [smul_eq_mul]
  ring

private theorem hasFDerivAt_conservedInternalEnergy {U : Fin 8 → ℝ} (hρ : U 0 ≠ 0) :
    HasFDerivAt conservedInternalEnergy
      (((1 / U 0) • ContinuousLinearMap.proj (R := ℝ) 4) -
        ((U 1 / U 0 ^ 2) • ContinuousLinearMap.proj (R := ℝ) 1 +
         (U 2 / U 0 ^ 2) • ContinuousLinearMap.proj (R := ℝ) 2 +
         (U 3 / U 0 ^ 2) • ContinuousLinearMap.proj (R := ℝ) 3 +
         (U 5 / U 0) • ContinuousLinearMap.proj (R := ℝ) 5 +
         (U 6 / U 0) • ContinuousLinearMap.proj (R := ℝ) 6 +
         (U 7 / U 0) • ContinuousLinearMap.proj (R := ℝ) 7) +
        ((((1 / 2 : ℝ) * ((U 1 / U 0) ^ 2 + (U 2 / U 0) ^ 2 + (U 3 / U 0) ^ 2) -
          conservedInternalEnergy U) / U 0) • ContinuousLinearMap.proj (R := ℝ) 0)) U := by
  have hp0 := hasFDerivAt_proj 0 U
  have hp4 := hasFDerivAt_proj 4 U
  have hk := hasFDerivAt_conservedKineticEnergy hρ
  have hm := hasFDerivAt_conservedMagneticEnergy U
  have hnum := (hp4.sub hk).sub hm
  have h := hasFDerivAt_div_fn hnum hp0 hρ
  rw [conservedInternalEnergy_def]
  refine h.congr_fderiv ?_
  ext v
  simp [smul_eq_mul, conservedKineticEnergy_apply, conservedMagneticEnergy_apply]
  field_simp
  ring

/-- Exact Fréchet derivative of `fluxPressureConserved pEOS` equals `jacobianPressure` when
`U 0 ≠ 0` and `pEOS` is differentiable at `(U 0, conservedInternalEnergy U)`. -/
theorem hasFDerivAt_fluxPressureConserved (pEOS : ℝ → ℝ → ℝ) {U : Fin 8 → ℝ} (hρ : U 0 ≠ 0)
    {dp_dρ dp_de : ℝ}
    (hpEOS : HasFDerivAt (fun x : ℝ × ℝ ↦ pEOS x.1 x.2)
      ((dp_dρ • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (dp_de • ContinuousLinearMap.snd ℝ ℝ ℝ)) (U 0, conservedInternalEnergy U)) :
    HasFDerivAt (fluxPressureConserved pEOS)
      (LinearMap.toContinuousLinearMap
        (jacobianPressure (U 0) (U 1 / U 0) (U 2 / U 0) (U 3 / U 0)
          (pEOS (U 0) (conservedInternalEnergy U)) (conservedInternalEnergy U)
          (U 5) (U 6) (U 7) dp_dρ dp_de).mulVecLin) U := by
  have hp0 := hasFDerivAt_proj 0 U
  have hp1 := hasFDerivAt_proj 1 U
  have he := hasFDerivAt_conservedInternalEnergy hρ
  have hpair := hp0.prodMk he
  have hp := hpEOS.comp U hpair
  have hu := hasFDerivAt_div_fn hp1 hp0 hρ
  have h0e_p := (hp0.mul he).add hp
  have h4 := h0e_p.mul hu
  rw [fluxPressureConserved_def, hasFDerivAt_pi']
  intro i
  fin_cases i
  · refine (hasFDerivAt_const (0 : ℝ) U).congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianPressure_apply, Fin.sum_univ_eight]
  · refine hp.congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianPressure_apply, Fin.sum_univ_eight, smul_eq_mul]
    field_simp
    ring
  · refine (hasFDerivAt_const (0 : ℝ) U).congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianPressure_apply, Fin.sum_univ_eight]
  · refine (hasFDerivAt_const (0 : ℝ) U).congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianPressure_apply, Fin.sum_univ_eight]
  · refine h4.congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianPressure_apply, Fin.sum_univ_eight, smul_eq_mul]
    field_simp
    ring
  · refine (hasFDerivAt_const (0 : ℝ) U).congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianPressure_apply, Fin.sum_univ_eight]
  · refine (hasFDerivAt_const (0 : ℝ) U).congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianPressure_apply, Fin.sum_univ_eight]
  · refine (hasFDerivAt_const (0 : ℝ) U).congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianPressure_apply, Fin.sum_univ_eight]

/-- Exact Fréchet derivative of `fluxMagneticConserved` equals `jacobianMagnetic` when `U 0 ≠ 0`. -/
theorem hasFDerivAt_fluxMagneticConserved {U : Fin 8 → ℝ} (hρ : U 0 ≠ 0) :
    HasFDerivAt fluxMagneticConserved
      (LinearMap.toContinuousLinearMap
        (jacobianMagnetic (U 0) (U 1 / U 0) (U 2 / U 0) (U 3 / U 0)
          (U 5) (U 6) (U 7)).mulVecLin) U := by
  rw [fluxMagneticConserved_def, hasFDerivAt_pi']
  intro i
  have hp0 := hasFDerivAt_proj 0 U
  have hp1 := hasFDerivAt_proj 1 U
  have hp2 := hasFDerivAt_proj 2 U
  have hp3 := hasFDerivAt_proj 3 U
  have hp5 := hasFDerivAt_proj 5 U
  have hp6 := hasFDerivAt_proj 6 U
  have hp7 := hasFDerivAt_proj 7 U
  fin_cases i
  · refine (hasFDerivAt_const (0 : ℝ) U).congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianMagnetic_apply, Fin.sum_univ_eight]
  · have h := (((hasFDerivAt_sq_fn hp5).add (hasFDerivAt_sq_fn hp6)).add
        (hasFDerivAt_sq_fn hp7)).const_mul (1 / 2 : ℝ) |>.sub (hasFDerivAt_sq_fn hp5)
    refine h.congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianMagnetic_apply, Fin.sum_univ_eight, smul_eq_mul]
    ring
  · have h := (hp5.mul hp6).neg
    refine h.congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianMagnetic_apply, Fin.sum_univ_eight, smul_eq_mul]
  · have h := (hp5.mul hp7).neg
    refine h.congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianMagnetic_apply, Fin.sum_univ_eight, smul_eq_mul]
  · have h1 := ((hasFDerivAt_sq_fn hp6).add (hasFDerivAt_sq_fn hp7)).mul
        (hasFDerivAt_div_fn hp1 hp0 hρ)
    have h2 := ((hp5.mul hp6).mul (hasFDerivAt_div_fn hp2 hp0 hρ))
    have h3 := ((hp5.mul hp7).mul (hasFDerivAt_div_fn hp3 hp0 hρ))
    have h := (h1.sub h2).sub h3
    refine h.congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianMagnetic_apply, Fin.sum_univ_eight, smul_eq_mul]
    field_simp
    ring
  · refine (hasFDerivAt_const (0 : ℝ) U).congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianMagnetic_apply, Fin.sum_univ_eight]
  · have h := hasFDerivAt_div_fn ((hp1.mul hp6).sub (hp2.mul hp5)) hp0 hρ
    refine h.congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianMagnetic_apply, Fin.sum_univ_eight, smul_eq_mul]
    field_simp
    ring
  · have h := hasFDerivAt_div_fn ((hp1.mul hp7).sub (hp3.mul hp5)) hp0 hρ
    refine h.congr_fderiv ?_
    symm
    apply clm_comp_mulVecLin_eq_row
    intro v
    simp [jacobianMagnetic_apply, Fin.sum_univ_eight, smul_eq_mul]
    field_simp
    ring

/-- Exact Fréchet derivative of the full 1D ideal MHD flux `flux1DConserved pEOS` equals
`J^c + J^p + J^B` when `U 0 ≠ 0` and `pEOS` is differentiable. -/
theorem hasFDerivAt_flux1DConserved (pEOS : ℝ → ℝ → ℝ) {U : Fin 8 → ℝ} (hρ : U 0 ≠ 0)
    {dp_dρ dp_de : ℝ}
    (hpEOS : HasFDerivAt (fun x : ℝ × ℝ ↦ pEOS x.1 x.2)
      ((dp_dρ • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (dp_de • ContinuousLinearMap.snd ℝ ℝ ℝ)) (U 0, conservedInternalEnergy U)) :
    HasFDerivAt (flux1DConserved pEOS)
      (LinearMap.toContinuousLinearMap
        (jacobianAdvective (U 1 / U 0) (U 2 / U 0) (U 3 / U 0) +
         jacobianPressure (U 0) (U 1 / U 0) (U 2 / U 0) (U 3 / U 0)
           (pEOS (U 0) (conservedInternalEnergy U)) (conservedInternalEnergy U)
           (U 5) (U 6) (U 7) dp_dρ dp_de +
         jacobianMagnetic (U 0) (U 1 / U 0) (U 2 / U 0) (U 3 / U 0)
           (U 5) (U 6) (U 7)).mulVecLin) U := by
  have hsum := ((hasFDerivAt_fluxAdvectiveConserved hρ).add
    (hasFDerivAt_fluxPressureConserved pEOS hρ hpEOS)).add
    (hasFDerivAt_fluxMagneticConserved hρ)
  have heq : (fun x : Fin 8 → ℝ ↦
      fluxAdvectiveConserved x + fluxPressureConserved pEOS x + fluxMagneticConserved x) =ᶠ[nhds U]
      flux1DConserved pEOS := by
    have hopen : IsOpen {x : Fin 8 → ℝ | x 0 ≠ 0} :=
      isOpen_ne.preimage (continuous_apply 0)
    filter_upwards [hopen.mem_nhds hρ] with x hx
    exact fluxAdvectiveConserved_add_fluxPressureConserved_add_fluxMagneticConserved pEOS hx
  have hflux := hsum.congr_of_eventuallyEq heq.symm
  refine hflux.congr_fderiv ?_
  simp only [map_add]

end FluxFrechetDerivatives

end Papers.arxiv_2608_15837
