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

public import Papers.arxiv_2608_15837.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic

/-!
# 1D Ideal MHD Flux, Fambri Three-Way Splitting, and Conserved-Variable Jacobians (§2.3)

Formalization of the one-dimensional ideal MHD flux `F_1D`, Fambri's three-way flux vector
splitting `F^c + F^p + F^B = F_1D`, conserved-variable realizations `fluxAdvectiveConserved`,
`fluxPressureConserved`, `fluxMagneticConserved`, `flux1DConserved`, primitive-conserved
coincidence theorems, and the exact conserved-variable Jacobian matrices `jacobianAdvective`,
`jacobianPressure`, and `jacobianMagnetic` (`arXiv:2608.15837`, Section 2.3).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2608_15837`.
-/

public section

namespace Papers.arxiv_2608_15837

open Matrix

/-! ## 1. Primitive 1D Ideal MHD Flux and Three-Way Fambri Splitting (§2.3) -/

section PrimitiveFluxes

/-- Exact 1D ideal MHD flux vector `F_1D(U)` (`equ:1DMHD`, lines 410–419). -/
noncomputable def flux1D (ρ u v w p e Bx By Bz : ℝ) : Fin 8 → ℝ :=
  let E := totalEnergy ρ u v w e Bx By Bz
  let bsq := Bx ^ 2 + By ^ 2 + Bz ^ 2
  let udotB := u * Bx + v * By + w * Bz
  ![ρ * u,
    ρ * u ^ 2 + p + (1 / 2 : ℝ) * bsq - Bx ^ 2,
    ρ * u * v - Bx * By,
    ρ * u * w - Bx * Bz,
    u * (E + p + (1 / 2 : ℝ) * bsq) - Bx * udotB,
    0,
    u * By - v * Bx,
    u * Bz - w * Bx]

/-- Definitional unfolding of `flux1D`. -/
theorem flux1D_def :
    flux1D = fun ρ u v w p e Bx By Bz ↦
      let E := totalEnergy ρ u v w e Bx By Bz
      let bsq := Bx ^ 2 + By ^ 2 + Bz ^ 2
      let udotB := u * Bx + v * By + w * Bz
      ![ρ * u,
        ρ * u ^ 2 + p + (1 / 2 : ℝ) * bsq - Bx ^ 2,
        ρ * u * v - Bx * By,
        ρ * u * w - Bx * Bz,
        u * (E + p + (1 / 2 : ℝ) * bsq) - Bx * udotB,
        0,
        u * By - v * Bx,
        u * Bz - w * Bx] :=
  (rfl)

/-- Evaluation formula for `flux1D`. -/
@[simp, grind =]
theorem flux1D_apply (ρ u v w p e Bx By Bz : ℝ) :
    flux1D ρ u v w p e Bx By Bz =
      let E := totalEnergy ρ u v w e Bx By Bz
      let bsq := Bx ^ 2 + By ^ 2 + Bz ^ 2
      let udotB := u * Bx + v * By + w * Bz
      ![ρ * u,
        ρ * u ^ 2 + p + (1 / 2 : ℝ) * bsq - Bx ^ 2,
        ρ * u * v - Bx * By,
        ρ * u * w - Bx * Bz,
        u * (E + p + (1 / 2 : ℝ) * bsq) - Bx * udotB,
        0,
        u * By - v * Bx,
        u * Bz - w * Bx] :=
  (rfl)

/-- Advective flux `F^c` in Fambri's three-way splitting (`equ:3_split`, lines 554–564). -/
noncomputable def fluxAdvective (ρ u v w : ℝ) : Fin 8 → ℝ :=
  ![ρ * u, ρ * u ^ 2, ρ * u * v, ρ * u * w, kineticEnergy ρ u v w * u, 0, 0, 0]

/-- Definitional unfolding of `fluxAdvective`. -/
theorem fluxAdvective_def :
    fluxAdvective = fun ρ u v w ↦
      ![ρ * u, ρ * u ^ 2, ρ * u * v, ρ * u * w, kineticEnergy ρ u v w * u, 0, 0, 0] :=
  (rfl)

/-- Evaluation formula for `fluxAdvective`. -/
@[simp, grind =]
theorem fluxAdvective_apply (ρ u v w : ℝ) :
    fluxAdvective ρ u v w =
      ![ρ * u, ρ * u ^ 2, ρ * u * v, ρ * u * w, kineticEnergy ρ u v w * u, 0, 0, 0] :=
  (rfl)

/-- Pressure flux `F^p` in Fambri's three-way splitting (`equ:3_split`, lines 567–577). -/
noncomputable def fluxPressure (ρ u p e : ℝ) : Fin 8 → ℝ :=
  ![0, p, 0, 0, ρ * specificEnthalpy ρ e p * u, 0, 0, 0]

/-- Definitional unfolding of `fluxPressure`. -/
theorem fluxPressure_def :
    fluxPressure = fun ρ u p e ↦
      ![0, p, 0, 0, ρ * specificEnthalpy ρ e p * u, 0, 0, 0] :=
  (rfl)

/-- Evaluation formula for `fluxPressure`. -/
@[simp, grind =]
theorem fluxPressure_apply (ρ u p e : ℝ) :
    fluxPressure ρ u p e =
      ![0, p, 0, 0, ρ * specificEnthalpy ρ e p * u, 0, 0, 0] :=
  (rfl)

/-- Magnetic flux `F^B` in Fambri's three-way splitting (`equ:3_split`, lines 579–589). -/
noncomputable def fluxMagnetic (u v w Bx By Bz : ℝ) : Fin 8 → ℝ :=
  let bsq := Bx ^ 2 + By ^ 2 + Bz ^ 2
  let udotB := u * Bx + v * By + w * Bz
  ![0,
    (1 / 2 : ℝ) * bsq - Bx ^ 2,
    -(Bx * By),
    -(Bx * Bz),
    bsq * u - Bx * udotB,
    0,
    u * By - v * Bx,
    u * Bz - w * Bx]

/-- Definitional unfolding of `fluxMagnetic`. -/
theorem fluxMagnetic_def :
    fluxMagnetic = fun u v w Bx By Bz ↦
      let bsq := Bx ^ 2 + By ^ 2 + Bz ^ 2
      let udotB := u * Bx + v * By + w * Bz
      ![0, (1 / 2 : ℝ) * bsq - Bx ^ 2, -(Bx * By), -(Bx * Bz),
        bsq * u - Bx * udotB, 0, u * By - v * Bx, u * Bz - w * Bx] :=
  (rfl)

/-- Evaluation formula for `fluxMagnetic`. -/
@[simp, grind =]
theorem fluxMagnetic_apply (u v w Bx By Bz : ℝ) :
    fluxMagnetic u v w Bx By Bz =
      let bsq := Bx ^ 2 + By ^ 2 + Bz ^ 2
      let udotB := u * Bx + v * By + w * Bz
      ![0, (1 / 2 : ℝ) * bsq - Bx ^ 2, -(Bx * By), -(Bx * Bz),
        bsq * u - Bx * udotB, 0, u * By - v * Bx, u * Bz - w * Bx] :=
  (rfl)

/-- Consistency of Fambri's three-way flux splitting (`equ:3_split`, line 606):
`F^c + F^p + F^B = F_1D` whenever `ρ ≠ 0`. -/
theorem fluxAdvective_add_fluxPressure_add_fluxMagnetic_eq_flux1D
    {ρ : ℝ} (hρ : ρ ≠ 0) (u v w p e Bx By Bz : ℝ) :
    fluxAdvective ρ u v w + fluxPressure ρ u p e + fluxMagnetic u v w Bx By Bz =
      flux1D ρ u v w p e Bx By Bz := by
  ext i
  fin_cases i <;> simp [totalEnergy_apply, specificEnthalpy_apply, kineticEnergy_apply,
    magneticEnergy_apply]
  · ring
  · ring
  · ring
  · field_simp
    ring

end PrimitiveFluxes

/-! ## 2. Conserved-Variable Fluxes (§2.3) -/

section ConservedFluxes

/-- Kinetic energy directly from conserved vector `U : Fin 8 → ℝ`. -/
noncomputable def conservedKineticEnergy (U : Fin 8 → ℝ) : ℝ :=
  (U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2) / (2 * U 0)

/-- Definitional unfolding of `conservedKineticEnergy`. -/
theorem conservedKineticEnergy_def :
    conservedKineticEnergy = fun U ↦ (U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2) / (2 * U 0) :=
  (rfl)

/-- Evaluation formula for `conservedKineticEnergy`. -/
@[simp, grind =]
theorem conservedKineticEnergy_apply (U : Fin 8 → ℝ) :
    conservedKineticEnergy U = (U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2) / (2 * U 0) :=
  (rfl)

/-- Magnetic energy directly from conserved vector `U : Fin 8 → ℝ`. -/
noncomputable def conservedMagneticEnergy (U : Fin 8 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (U 5 ^ 2 + U 6 ^ 2 + U 7 ^ 2)

/-- Definitional unfolding of `conservedMagneticEnergy`. -/
theorem conservedMagneticEnergy_def :
    conservedMagneticEnergy = fun U ↦ (1 / 2 : ℝ) * (U 5 ^ 2 + U 6 ^ 2 + U 7 ^ 2) :=
  (rfl)

/-- Evaluation formula for `conservedMagneticEnergy`. -/
@[simp, grind =]
theorem conservedMagneticEnergy_apply (U : Fin 8 → ℝ) :
    conservedMagneticEnergy U = (1 / 2 : ℝ) * (U 5 ^ 2 + U 6 ^ 2 + U 7 ^ 2) :=
  (rfl)

/-- Specific internal energy directly from conserved vector `U : Fin 8 → ℝ`. -/
noncomputable def conservedInternalEnergy (U : Fin 8 → ℝ) : ℝ :=
  (U 4 - conservedKineticEnergy U - conservedMagneticEnergy U) / U 0

/-- Definitional unfolding of `conservedInternalEnergy`. -/
theorem conservedInternalEnergy_def :
    conservedInternalEnergy = fun U ↦
      (U 4 - conservedKineticEnergy U - conservedMagneticEnergy U) / U 0 :=
  (rfl)

/-- Evaluation formula for `conservedInternalEnergy`. -/
@[simp, grind =]
theorem conservedInternalEnergy_apply (U : Fin 8 → ℝ) :
    conservedInternalEnergy U =
      (U 4 - conservedKineticEnergy U - conservedMagneticEnergy U) / U 0 :=
  (rfl)

/-- Advective flux `F^c(U)` as a function of conserved vector `U : Fin 8 → ℝ`. -/
noncomputable def fluxAdvectiveConserved (U : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![U 1,
    U 1 ^ 2 / U 0,
    U 1 * U 2 / U 0,
    U 1 * U 3 / U 0,
    U 1 * (U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2) / (2 * U 0 ^ 2),
    0,
    0,
    0]

/-- Definitional unfolding of `fluxAdvectiveConserved`. -/
theorem fluxAdvectiveConserved_def :
    fluxAdvectiveConserved = fun U ↦
      ![U 1, U 1 ^ 2 / U 0, U 1 * U 2 / U 0, U 1 * U 3 / U 0,
        U 1 * (U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2) / (2 * U 0 ^ 2), 0, 0, 0] :=
  (rfl)

/-- Evaluation formula for `fluxAdvectiveConserved`. -/
@[simp, grind =]
theorem fluxAdvectiveConserved_apply (U : Fin 8 → ℝ) :
    fluxAdvectiveConserved U =
      ![U 1, U 1 ^ 2 / U 0, U 1 * U 2 / U 0, U 1 * U 3 / U 0,
        U 1 * (U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2) / (2 * U 0 ^ 2), 0, 0, 0] :=
  (rfl)

/-- Pressure flux `F^p(U)` in conserved variables and EOS `p = pEOS ρ e`. -/
noncomputable def fluxPressureConserved (pEOS : ℝ → ℝ → ℝ) (U : Fin 8 → ℝ) : Fin 8 → ℝ :=
  let e := conservedInternalEnergy U
  let p := pEOS (U 0) e
  ![0, p, 0, 0, (U 0 * e + p) * (U 1 / U 0), 0, 0, 0]

/-- Definitional unfolding of `fluxPressureConserved`. -/
theorem fluxPressureConserved_def :
    fluxPressureConserved = fun pEOS U ↦
      let e := conservedInternalEnergy U
      let p := pEOS (U 0) e
      ![0, p, 0, 0, (U 0 * e + p) * (U 1 / U 0), 0, 0, 0] :=
  (rfl)

/-- Evaluation formula for `fluxPressureConserved`. -/
@[simp, grind =]
theorem fluxPressureConserved_apply (pEOS : ℝ → ℝ → ℝ) (U : Fin 8 → ℝ) :
    fluxPressureConserved pEOS U =
      let e := conservedInternalEnergy U
      let p := pEOS (U 0) e
      ![0, p, 0, 0, (U 0 * e + p) * (U 1 / U 0), 0, 0, 0] :=
  (rfl)

/-- Magnetic flux `F^B(U)` as a function of conserved vector `U : Fin 8 → ℝ`. -/
noncomputable def fluxMagneticConserved (U : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![0,
    (1 / 2 : ℝ) * (U 5 ^ 2 + U 6 ^ 2 + U 7 ^ 2) - U 5 ^ 2,
    -(U 5 * U 6),
    -(U 5 * U 7),
    (U 6 ^ 2 + U 7 ^ 2) * (U 1 / U 0) - U 5 * U 6 * (U 2 / U 0) - U 5 * U 7 * (U 3 / U 0),
    0,
    (U 1 * U 6 - U 2 * U 5) / U 0,
    (U 1 * U 7 - U 3 * U 5) / U 0]

/-- Definitional unfolding of `fluxMagneticConserved`. -/
theorem fluxMagneticConserved_def :
    fluxMagneticConserved = fun U ↦
      ![0, (1 / 2 : ℝ) * (U 5 ^ 2 + U 6 ^ 2 + U 7 ^ 2) - U 5 ^ 2, -(U 5 * U 6), -(U 5 * U 7),
        (U 6 ^ 2 + U 7 ^ 2) * (U 1 / U 0) - U 5 * U 6 * (U 2 / U 0) - U 5 * U 7 * (U 3 / U 0),
        0, (U 1 * U 6 - U 2 * U 5) / U 0, (U 1 * U 7 - U 3 * U 5) / U 0] :=
  (rfl)

/-- Evaluation formula for `fluxMagneticConserved`. -/
@[simp, grind =]
theorem fluxMagneticConserved_apply (U : Fin 8 → ℝ) :
    fluxMagneticConserved U =
      ![0, (1 / 2 : ℝ) * (U 5 ^ 2 + U 6 ^ 2 + U 7 ^ 2) - U 5 ^ 2, -(U 5 * U 6), -(U 5 * U 7),
        (U 6 ^ 2 + U 7 ^ 2) * (U 1 / U 0) - U 5 * U 6 * (U 2 / U 0) - U 5 * U 7 * (U 3 / U 0),
        0, (U 1 * U 6 - U 2 * U 5) / U 0, (U 1 * U 7 - U 3 * U 5) / U 0] :=
  (rfl)

/-- Full 1D ideal MHD flux `F_1D(U)` expressed in conserved variables `U : Fin 8 → ℝ`. -/
noncomputable def flux1DConserved (pEOS : ℝ → ℝ → ℝ) (U : Fin 8 → ℝ) : Fin 8 → ℝ :=
  let e := conservedInternalEnergy U
  let p := pEOS (U 0) e
  let bsq := U 5 ^ 2 + U 6 ^ 2 + U 7 ^ 2
  let udotB := (U 1 / U 0) * U 5 + (U 2 / U 0) * U 6 + (U 3 / U 0) * U 7
  ![U 1,
    U 1 ^ 2 / U 0 + p + (1 / 2 : ℝ) * bsq - U 5 ^ 2,
    U 1 * U 2 / U 0 - U 5 * U 6,
    U 1 * U 3 / U 0 - U 5 * U 7,
    (U 1 / U 0) * (U 4 + p + (1 / 2 : ℝ) * bsq) - U 5 * udotB,
    0,
    (U 1 * U 6 - U 2 * U 5) / U 0,
    (U 1 * U 7 - U 3 * U 5) / U 0]

/-- Definitional unfolding of `flux1DConserved`. -/
theorem flux1DConserved_def :
    flux1DConserved = fun pEOS U ↦
      let e := conservedInternalEnergy U
      let p := pEOS (U 0) e
      let bsq := U 5 ^ 2 + U 6 ^ 2 + U 7 ^ 2
      let udotB := (U 1 / U 0) * U 5 + (U 2 / U 0) * U 6 + (U 3 / U 0) * U 7
      ![U 1, U 1 ^ 2 / U 0 + p + (1 / 2 : ℝ) * bsq - U 5 ^ 2,
        U 1 * U 2 / U 0 - U 5 * U 6, U 1 * U 3 / U 0 - U 5 * U 7,
        (U 1 / U 0) * (U 4 + p + (1 / 2 : ℝ) * bsq) - U 5 * udotB, 0,
        (U 1 * U 6 - U 2 * U 5) / U 0, (U 1 * U 7 - U 3 * U 5) / U 0] :=
  (rfl)

/-- Evaluation formula for `flux1DConserved`. -/
@[simp, grind =]
theorem flux1DConserved_apply (pEOS : ℝ → ℝ → ℝ) (U : Fin 8 → ℝ) :
    flux1DConserved pEOS U =
      let e := conservedInternalEnergy U
      let p := pEOS (U 0) e
      let bsq := U 5 ^ 2 + U 6 ^ 2 + U 7 ^ 2
      let udotB := (U 1 / U 0) * U 5 + (U 2 / U 0) * U 6 + (U 3 / U 0) * U 7
      ![U 1, U 1 ^ 2 / U 0 + p + (1 / 2 : ℝ) * bsq - U 5 ^ 2,
        U 1 * U 2 / U 0 - U 5 * U 6, U 1 * U 3 / U 0 - U 5 * U 7,
        (U 1 / U 0) * (U 4 + p + (1 / 2 : ℝ) * bsq) - U 5 * udotB, 0,
        (U 1 * U 6 - U 2 * U 5) / U 0, (U 1 * U 7 - U 3 * U 5) / U 0] :=
  (rfl)

/-- Three-way splitting identity in conserved variables whenever `U 0 ≠ 0`. -/
theorem fluxAdvectiveConserved_add_fluxPressureConserved_add_fluxMagneticConserved
    (pEOS : ℝ → ℝ → ℝ) {U : Fin 8 → ℝ} (hρ : U 0 ≠ 0) :
    fluxAdvectiveConserved U + fluxPressureConserved pEOS U + fluxMagneticConserved U =
      flux1DConserved pEOS U := by
  ext i
  fin_cases i <;> simp [conservedInternalEnergy_apply, conservedKineticEnergy_apply,
    conservedMagneticEnergy_apply]
  · ring
  · ring
  · ring
  · field_simp
    ring

/-- Coincidence between `fluxAdvectiveConserved` and `fluxAdvective` on `W.toConservedVec`. -/
theorem fluxAdvectiveConserved_eq_fluxAdvective (W : MHDPrim) (hρ : W.ρ ≠ 0) :
    fluxAdvectiveConserved W.toConservedVec = fluxAdvective W.ρ W.u W.v W.w := by
  ext i
  fin_cases i <;> simp [kineticEnergy_apply] <;> field_simp

/-- Coincidence between `fluxPressureConserved` and `fluxPressure` on `W.toConservedVec`. -/
theorem fluxPressureConserved_eq_fluxPressure (pEOS : ℝ → ℝ → ℝ) (W : MHDPrim)
    (hρ : W.ρ ≠ 0) (hp : pEOS W.ρ W.e = W.p) :
    fluxPressureConserved pEOS W.toConservedVec = fluxPressure W.ρ W.u W.p W.e := by
  have he : conservedInternalEnergy W.toConservedVec = W.e := by
    simp only [conservedInternalEnergy_apply, conservedKineticEnergy_apply,
      conservedMagneticEnergy_apply, MHDPrim.toConservedVec_apply, MHDConserved.toVec_apply,
      MHDPrim.toConserved_ρ, MHDPrim.toConserved_mx, MHDPrim.toConserved_my,
      MHDPrim.toConserved_mz, MHDPrim.toConserved_E, MHDPrim.toConserved_Bx,
      MHDPrim.toConserved_By, MHDPrim.toConserved_Bz, totalEnergy_apply, kineticEnergy_apply,
      magneticEnergy_apply]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    field_simp
    ring
  have h0 : W.toConservedVec 0 = W.ρ := by simp
  have h1 : W.toConservedVec 1 = W.ρ * W.u := by simp
  ext i
  rw [fluxPressureConserved_apply]
  dsimp only
  rw [he, h0, hp, h1, fluxPressure_apply]
  fin_cases i <;> simp only [specificEnthalpy_apply] <;> first | rfl | field_simp

/-- Coincidence between `fluxMagneticConserved` and `fluxMagnetic` on `W.toConservedVec`. -/
theorem fluxMagneticConserved_eq_fluxMagnetic (W : MHDPrim) (hρ : W.ρ ≠ 0) :
    fluxMagneticConserved W.toConservedVec = fluxMagnetic W.u W.v W.w W.Bx W.By W.Bz := by
  have h0 : W.toConservedVec 0 = W.ρ := by simp
  have h1 : W.toConservedVec 1 = W.ρ * W.u := by simp
  have h2 : W.toConservedVec 2 = W.ρ * W.v := by simp
  have h3 : W.toConservedVec 3 = W.ρ * W.w := by simp
  have h5 : W.toConservedVec 5 = W.Bx := by
    simp only [MHDPrim.toConservedVec_apply, MHDConserved.toVec_apply, MHDPrim.toConserved_Bx]
    rfl
  have h6 : W.toConservedVec 6 = W.By := by
    simp only [MHDPrim.toConservedVec_apply, MHDConserved.toVec_apply, MHDPrim.toConserved_By]
    rfl
  have h7 : W.toConservedVec 7 = W.Bz := by
    simp only [MHDPrim.toConservedVec_apply, MHDConserved.toVec_apply, MHDPrim.toConserved_Bz]
    rfl
  ext i
  rw [fluxMagneticConserved_apply, h0, h1, h2, h3, h5, h6, h7, fluxMagnetic_apply]
  fin_cases i <;> dsimp
  · simp only [mul_div_cancel_left₀ _ hρ]
    ring
  · field_simp
  · field_simp

/-- Coincidence between `flux1DConserved` and `flux1D` on `W.toConservedVec`. -/
theorem flux1DConserved_eq_flux1D (pEOS : ℝ → ℝ → ℝ) (W : MHDPrim)
    (hρ : W.ρ ≠ 0) (hp : pEOS W.ρ W.e = W.p) :
    flux1DConserved pEOS W.toConservedVec =
      flux1D W.ρ W.u W.v W.w W.p W.e W.Bx W.By W.Bz := by
  have h0 : W.toConservedVec 0 ≠ 0 := by simpa using hρ
  rw [← fluxAdvectiveConserved_add_fluxPressureConserved_add_fluxMagneticConserved pEOS h0,
    fluxAdvectiveConserved_eq_fluxAdvective W hρ,
    fluxPressureConserved_eq_fluxPressure pEOS W hρ hp,
    fluxMagneticConserved_eq_fluxMagnetic W hρ,
    fluxAdvective_add_fluxPressure_add_fluxMagnetic_eq_flux1D hρ]

end ConservedFluxes

/-! ## 3. Conserved-Variable Sub-System Jacobians (§2.3) -/

section SubSystemJacobians

/-- Conserved-variable Jacobian `J^c = ∂F^c/∂U` of the advective sub-system. -/
noncomputable def jacobianAdvective (u v w : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  !![0, 1, 0, 0, 0, 0, 0, 0;
     -(u ^ 2), 2 * u, 0, 0, 0, 0, 0, 0;
     -(u * v), v, u, 0, 0, 0, 0, 0;
     -(u * w), w, 0, u, 0, 0, 0, 0;
     -(u * (u ^ 2 + v ^ 2 + w ^ 2)),
       u ^ 2 + (1 / 2 : ℝ) * (u ^ 2 + v ^ 2 + w ^ 2), u * v, u * w, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0]

/-- Definitional unfolding of `jacobianAdvective`. -/
theorem jacobianAdvective_def :
    jacobianAdvective = fun u v w ↦
      !![0, 1, 0, 0, 0, 0, 0, 0;
         -(u ^ 2), 2 * u, 0, 0, 0, 0, 0, 0;
         -(u * v), v, u, 0, 0, 0, 0, 0;
         -(u * w), w, 0, u, 0, 0, 0, 0;
         -(u * (u ^ 2 + v ^ 2 + w ^ 2)),
           u ^ 2 + (1 / 2 : ℝ) * (u ^ 2 + v ^ 2 + w ^ 2), u * v, u * w, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0] :=
  (rfl)

/-- Entrywise evaluation of `jacobianAdvective`. -/
@[simp, grind =]
theorem jacobianAdvective_apply (u v w : ℝ) (i j : Fin 8) :
    jacobianAdvective u v w i j =
      (!![0, 1, 0, 0, 0, 0, 0, 0;
          -(u ^ 2), 2 * u, 0, 0, 0, 0, 0, 0;
          -(u * v), v, u, 0, 0, 0, 0, 0;
          -(u * w), w, 0, u, 0, 0, 0, 0;
          -(u * (u ^ 2 + v ^ 2 + w ^ 2)),
            u ^ 2 + (1 / 2 : ℝ) * (u ^ 2 + v ^ 2 + w ^ 2), u * v, u * w, 0, 0, 0, 0;
          0, 0, 0, 0, 0, 0, 0, 0;
          0, 0, 0, 0, 0, 0, 0, 0;
          0, 0, 0, 0, 0, 0, 0, 0] : Matrix (Fin 8) (Fin 8) ℝ) i j :=
  (rfl)

/-- Conserved-variable Jacobian `J^p = ∂F^p/∂U` of the pressure sub-system. -/
noncomputable def jacobianPressure (ρ u v w p e Bx By Bz dp_dρ dp_de : ℝ) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  let κ := (1 / 2 : ℝ) * (u ^ 2 + v ^ 2 + w ^ 2)
  let dpU0 := dp_dρ + dp_de * (κ - e) / ρ
  let h := e + p / ρ
  let c := 1 + dp_de / ρ
  !![0, 0, 0, 0, 0, 0, 0, 0;
     dpU0, -(dp_de * u / ρ), -(dp_de * v / ρ), -(dp_de * w / ρ),
       dp_de / ρ, -(dp_de * Bx / ρ), -(dp_de * By / ρ), -(dp_de * Bz / ρ);
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     u * (κ - h + dpU0), h - u ^ 2 * c, -(u * v * c), -(u * w * c),
       u * c, -(u * Bx * c), -(u * By * c), -(u * Bz * c);
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0]

/-- Definitional unfolding of `jacobianPressure`. -/
theorem jacobianPressure_def :
    jacobianPressure = fun ρ u v w p e Bx By Bz dp_dρ dp_de ↦
      let κ := (1 / 2 : ℝ) * (u ^ 2 + v ^ 2 + w ^ 2)
      let dpU0 := dp_dρ + dp_de * (κ - e) / ρ
      let h := e + p / ρ
      let c := 1 + dp_de / ρ
      !![0, 0, 0, 0, 0, 0, 0, 0;
         dpU0, -(dp_de * u / ρ), -(dp_de * v / ρ), -(dp_de * w / ρ),
           dp_de / ρ, -(dp_de * Bx / ρ), -(dp_de * By / ρ), -(dp_de * Bz / ρ);
         0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0;
         u * (κ - h + dpU0), h - u ^ 2 * c, -(u * v * c), -(u * w * c),
           u * c, -(u * Bx * c), -(u * By * c), -(u * Bz * c);
         0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0, 0, 0] :=
  (rfl)

/-- Entrywise evaluation of `jacobianPressure`. -/
@[simp, grind =]
theorem jacobianPressure_apply (ρ u v w p e Bx By Bz dp_dρ dp_de : ℝ) (i j : Fin 8) :
    jacobianPressure ρ u v w p e Bx By Bz dp_dρ dp_de i j =
      (let κ := (1 / 2 : ℝ) * (u ^ 2 + v ^ 2 + w ^ 2)
       let dpU0 := dp_dρ + dp_de * (κ - e) / ρ
       let h := e + p / ρ
       let c := 1 + dp_de / ρ
       (!![0, 0, 0, 0, 0, 0, 0, 0;
           dpU0, -(dp_de * u / ρ), -(dp_de * v / ρ), -(dp_de * w / ρ),
             dp_de / ρ, -(dp_de * Bx / ρ), -(dp_de * By / ρ), -(dp_de * Bz / ρ);
           0, 0, 0, 0, 0, 0, 0, 0;
           0, 0, 0, 0, 0, 0, 0, 0;
           u * (κ - h + dpU0), h - u ^ 2 * c, -(u * v * c), -(u * w * c),
             u * c, -(u * Bx * c), -(u * By * c), -(u * Bz * c);
           0, 0, 0, 0, 0, 0, 0, 0;
           0, 0, 0, 0, 0, 0, 0, 0;
           0, 0, 0, 0, 0, 0, 0, 0] : Matrix (Fin 8) (Fin 8) ℝ)) i j :=
  (rfl)

/-- Conserved-variable Jacobian `J^B = ∂F^B/∂U` of the magnetic sub-system. -/
noncomputable def jacobianMagnetic (ρ u v w Bx By Bz : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -Bx, By, Bz;
     0, 0, 0, 0, 0, -By, -Bx, 0;
     0, 0, 0, 0, 0, -Bz, 0, -Bx;
     -(((By ^ 2 + Bz ^ 2) * u - Bx * By * v - Bx * Bz * w) / ρ),
       (By ^ 2 + Bz ^ 2) / ρ, -(Bx * By / ρ), -(Bx * Bz / ρ), 0,
       -(By * v + Bz * w), 2 * By * u - Bx * v, 2 * Bz * u - Bx * w;
     0, 0, 0, 0, 0, 0, 0, 0;
     -((u * By - v * Bx) / ρ), By / ρ, -(Bx / ρ), 0, 0, -v, u, 0;
     -((u * Bz - w * Bx) / ρ), Bz / ρ, 0, -(Bx / ρ), 0, -w, 0, u]

/-- Definitional unfolding of `jacobianMagnetic`. -/
theorem jacobianMagnetic_def :
    jacobianMagnetic = fun ρ u v w Bx By Bz ↦
      !![0, 0, 0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, -Bx, By, Bz;
         0, 0, 0, 0, 0, -By, -Bx, 0;
         0, 0, 0, 0, 0, -Bz, 0, -Bx;
         -(((By ^ 2 + Bz ^ 2) * u - Bx * By * v - Bx * Bz * w) / ρ),
           (By ^ 2 + Bz ^ 2) / ρ, -(Bx * By / ρ), -(Bx * Bz / ρ), 0,
           -(By * v + Bz * w), 2 * By * u - Bx * v, 2 * Bz * u - Bx * w;
         0, 0, 0, 0, 0, 0, 0, 0;
         -((u * By - v * Bx) / ρ), By / ρ, -(Bx / ρ), 0, 0, -v, u, 0;
         -((u * Bz - w * Bx) / ρ), Bz / ρ, 0, -(Bx / ρ), 0, -w, 0, u] :=
  (rfl)

/-- Entrywise evaluation of `jacobianMagnetic`. -/
@[simp, grind =]
theorem jacobianMagnetic_apply (ρ u v w Bx By Bz : ℝ) (i j : Fin 8) :
    jacobianMagnetic ρ u v w Bx By Bz i j =
      (!![0, 0, 0, 0, 0, 0, 0, 0;
          0, 0, 0, 0, 0, -Bx, By, Bz;
          0, 0, 0, 0, 0, -By, -Bx, 0;
          0, 0, 0, 0, 0, -Bz, 0, -Bx;
          -(((By ^ 2 + Bz ^ 2) * u - Bx * By * v - Bx * Bz * w) / ρ),
            (By ^ 2 + Bz ^ 2) / ρ, -(Bx * By / ρ), -(Bx * Bz / ρ), 0,
            -(By * v + Bz * w), 2 * By * u - Bx * v, 2 * Bz * u - Bx * w;
          0, 0, 0, 0, 0, 0, 0, 0;
          -((u * By - v * Bx) / ρ), By / ρ, -(Bx / ρ), 0, 0, -v, u, 0;
          -((u * Bz - w * Bx) / ρ), Bz / ρ, 0, -(Bx / ρ), 0, -w, 0, u] :
        Matrix (Fin 8) (Fin 8) ℝ) i j :=
  (rfl)

end SubSystemJacobians

end Papers.arxiv_2608_15837
