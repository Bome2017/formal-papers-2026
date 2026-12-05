module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Moujaes, Dmitri Kuzmin, and
   Christian Bäumer, "Realizability-preserving finite element discretizations of the M_1 model
   for dose calculation in proton therapy", arXiv:2603.10632,
   https://arxiv.org/abs/2603.10632. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Physical Parameterizations for Proton Therapy Transport

Bragg--Kleeman range and stopping-power parameterizations, Rossi projected scattering power,
Bragg additivity rule for composite materials, benchmark tissue parameters (water, muscle, lung,
and bone), and piecewise-constant multi-material slab media.

## Main declarations

* Physical constants & functions: `protonRestEnergyMeV`, `highlandEnergyMeV`, `braggKleemanRange`,
  `braggKleemanStoppingPower`, `protonMomentumVelocity`, `rossiScatteringPower`,
  `elementalInverseRhoXS`, `braggCompositeInverseRhoXS`.
* Material parameterization & Table 1 data: `MaterialParams`, `waterMaterial`, `muscleMaterial`,
  `lungMaterial`, `boneMaterial`, `patientSlabMaterial`, `slabStoppingPower`,
  `slabScatteringPower`, `slabDensity`.
* Analytical properties: `braggKleemanRange_pos`, `braggKleemanStoppingPower_pos`,
  `hasDerivAt_braggKleemanRange`, `protonMomentumVelocity_pos`, `rossiScatteringPower_pos`,
  `slabStoppingPower_pos`, `slabScatteringPower_pos`, `slabDensity_pos`.

## Source correspondence

* `M1Dose_MCL.tex` (`\label{sec:physmodel}`, and Section 4.2 multi-material slab geometry,
  lines 197–250 and 857–869 of `arXiv:2603.10632`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Real Set
open scoped BigOperators

namespace Papers.arxiv_2603_10632

/-! ### 1. Bragg--Kleeman Range and Stopping Power -/

/-- Proton rest mass energy `m c^2 = 938.272 MeV`. -/
def protonRestEnergyMeV : ℝ := 938.272

theorem protonRestEnergyMeV_def : protonRestEnergyMeV = 938.272 := by rfl

theorem protonRestEnergyMeV_pos : 0 < protonRestEnergyMeV := by
  rw [protonRestEnergyMeV_def]; norm_num

/-- Highland / Rossi characteristic scattering energy `E_s = 15.0 MeV`. -/
def highlandEnergyMeV : ℝ := 15.0

theorem highlandEnergyMeV_def : highlandEnergyMeV = 15.0 := by rfl

theorem highlandEnergyMeV_pos : 0 < highlandEnergyMeV := by
  rw [highlandEnergyMeV_def]; norm_num

/-- Continuous slowing-down proton range `R(E) = β E^p` under the Bragg--Kleeman rule. -/
def braggKleemanRange (β p E : ℝ) : ℝ := β * E ^ p

theorem braggKleemanRange_def (β p E : ℝ) : braggKleemanRange β p E = β * E ^ p := by rfl

/-- Bragg--Kleeman stopping power `S(E) = (1 / (β p)) E^(1 - p)` representing `-dE / dx`. -/
def braggKleemanStoppingPower (β p E : ℝ) : ℝ := (1 / (β * p)) * E ^ (1 - p)

theorem braggKleemanStoppingPower_def (β p E : ℝ) :
    braggKleemanStoppingPower β p E = (1 / (β * p)) * E ^ (1 - p) := by rfl

/-- Strict positivity of the Bragg--Kleeman range `R(E) > 0` for `β > 0` and `E > 0`. -/
theorem braggKleemanRange_pos {β p E : ℝ} (hβ : 0 < β) (hE : 0 < E) :
    0 < braggKleemanRange β p E := by
  rw [braggKleemanRange_def]
  exact mul_pos hβ (rpow_pos_of_pos hE p)

/-- Strict positivity of the Bragg--Kleeman stopping power `S(E) > 0` for `β > 0`, `p > 0`,
and `E > 0`. -/
theorem braggKleemanStoppingPower_pos {β p E : ℝ} (hβ : 0 < β) (hp : 0 < p) (hE : 0 < E) :
    0 < braggKleemanStoppingPower β p E := by
  rw [braggKleemanStoppingPower_def]
  exact mul_pos (one_div_pos.mpr (mul_pos hβ hp)) (rpow_pos_of_pos hE (1 - p))

/-- Reciprocal derivative identity `dR/dE (E) = 1 / S(E)` for `E > 0`. -/
theorem hasDerivAt_braggKleemanRange (β p : ℝ) {E : ℝ} (hE : 0 < E) :
    HasDerivAt (braggKleemanRange β p) (1 / braggKleemanStoppingPower β p E) E := by
  have hd : HasDerivAt (fun x : ℝ ↦ β * x ^ p) (β * (p * E ^ (p - 1))) E :=
    ((Real.hasDerivAt_rpow_const (Or.inl hE.ne')).const_mul β)
  refine hd.congr_deriv ?_
  rw [braggKleemanStoppingPower_def, one_div_mul_eq_div, div_div_eq_mul_div, one_mul,
    eq_div_iff (rpow_pos_of_pos hE (1 - p)).ne', ← mul_assoc, mul_assoc (β * p), ← rpow_add hE]
  have hexp : p - 1 + (1 - p) = 0 := by ring
  rw [hexp, rpow_zero, mul_one]

/-! ### 2. Rossi Projected Scattering Power and Bragg Rule -/

/-- Relativistic proton kinematic product `p v = ((τ + 2) / (τ + 1)) E` where `τ = E / (m c^2)`. -/
def protonMomentumVelocity (E : ℝ) : ℝ :=
  let τ := E / protonRestEnergyMeV
  ((τ + 2) / (τ + 1)) * E

theorem protonMomentumVelocity_def (E : ℝ) :
    protonMomentumVelocity E =
      ((E / protonRestEnergyMeV + 2) / (E / protonRestEnergyMeV + 1)) * E := by rfl

/-- Strict positivity of `p v` for any positive kinetic energy `E > 0`. -/
theorem protonMomentumVelocity_pos {E : ℝ} (hE : 0 < E) : 0 < protonMomentumVelocity E := by
  rw [protonMomentumVelocity_def]
  have hτ : 0 < E / protonRestEnergyMeV := div_pos hE protonRestEnergyMeV_pos
  exact mul_pos (div_pos (by linarith) (by linarith)) hE

/-- Rossi projected scattering power `T(E) = (E_s / (p v))^2 / X_S`. -/
def rossiScatteringPower (X_S E : ℝ) : ℝ :=
  (highlandEnergyMeV / protonMomentumVelocity E) ^ 2 * (1 / X_S)

theorem rossiScatteringPower_def (X_S E : ℝ) :
    rossiScatteringPower X_S E =
      (highlandEnergyMeV / protonMomentumVelocity E) ^ 2 * (1 / X_S) := by rfl

/-- Strict positivity of Rossi scattering power `T(E) > 0` for `X_S > 0` and `E > 0`. -/
theorem rossiScatteringPower_pos {X_S E : ℝ} (hX : 0 < X_S) (hE : 0 < E) :
    0 < rossiScatteringPower X_S E := by
  rw [rossiScatteringPower_def]
  have hpv : 0 < protonMomentumVelocity E := protonMomentumVelocity_pos hE
  have hq : 0 < highlandEnergyMeV / protonMomentumVelocity E := div_pos highlandEnergyMeV_pos hpv
  exact mul_pos (sq_pos_of_pos hq) (one_div_pos.mpr hX)

/-- Elemental inverse mass scattering length `1 / (ρ X_S)` from atomic number `Z` and atomic
weight `A`. -/
def elementalInverseRhoXS (α N_A r_e Z A : ℝ) : ℝ :=
  α * N_A * r_e ^ 2 * (Z ^ 2 / A) * (2 * Real.log (33219 * (A * Z) ^ (-(1 : ℝ) / 3)) - 1)

theorem elementalInverseRhoXS_def (α N_A r_e Z A : ℝ) :
    elementalInverseRhoXS α N_A r_e Z A =
      α * N_A * r_e ^ 2 * (Z ^ 2 / A) *
        (2 * Real.log (33219 * (A * Z) ^ (-(1 : ℝ) / 3)) - 1) := by rfl

/-- Bragg additivity rule for the inverse mass scattering length `1 / (ρ X_S)` of a compound
material with constituent weight fractions `w_m` and constituent inverse mass scattering
lengths `invRhoXS_m`. -/
def braggCompositeInverseRhoXS {ι : Type*} (s : Finset ι) (w invRhoXS : ι → ℝ) : ℝ :=
  ∑ m ∈ s, w m * invRhoXS m

theorem braggCompositeInverseRhoXS_def {ι : Type*} (s : Finset ι) (w invRhoXS : ι → ℝ) :
    braggCompositeInverseRhoXS s w invRhoXS = ∑ m ∈ s, w m * invRhoXS m := by rfl

/-- Positivity of the Bragg composite inverse mass scattering length when weight fractions are
nonnegative, constituent inverse scattering lengths are strictly positive, and at least one
weight is strictly positive. -/
theorem braggCompositeInverseRhoXS_pos {ι : Type*} {s : Finset ι} {w invRhoXS : ι → ℝ}
    (hw_nonneg : ∀ m ∈ s, 0 ≤ w m) (hinv_pos : ∀ m ∈ s, 0 < invRhoXS m)
    (hw_exists : ∃ m ∈ s, 0 < w m) : 0 < braggCompositeInverseRhoXS s w invRhoXS := by
  rw [braggCompositeInverseRhoXS_def]
  obtain ⟨m₀, hm₀, hwm₀⟩ := hw_exists
  exact Finset.sum_pos' (fun m hm ↦ mul_nonneg (hw_nonneg m hm) (hinv_pos m hm).le)
    ⟨m₀, hm₀, mul_pos hwm₀ (hinv_pos m₀ hm₀)⟩

/-! ### 3. Material Parameters and Multi-Material Slab Geometry -/

/-- Physical material parameters `(β, p, X_S, ρ)` for Bragg--Kleeman stopping power and Rossi
scattering power. -/
@[ext]
structure MaterialParams where
  /-- Bragg--Kleeman range prefactor `β > 0`. -/
  beta : ℝ
  /-- Bragg--Kleeman range exponent `p ∈ [1, 2]`. -/
  exponent : ℝ
  /-- Radiation / scattering length `X_S > 0`. -/
  scatteringLength : ℝ
  /-- Mass density `ρ > 0`. -/
  density : ℝ
  /-- Positivity of `β`. -/
  beta_pos : 0 < beta
  /-- Physical range exponent bounds `1 ≤ p ∧ p ≤ 2`. -/
  exponent_mem : 1 ≤ exponent ∧ exponent ≤ 2
  /-- Positivity of `X_S`. -/
  scatteringLength_pos : 0 < scatteringLength
  /-- Positivity of `ρ`. -/
  density_pos : 0 < density

/-- Water material parameters (`β = 0.0022`, `p = 1.77`, `X_S = 46.88`, `ρ = 1`). -/
def waterMaterial : MaterialParams where
  beta := 0.0022
  exponent := 1.77
  scatteringLength := 46.88
  density := 1
  beta_pos := by norm_num
  exponent_mem := by constructor <;> norm_num
  scatteringLength_pos := by norm_num
  density_pos := by norm_num

theorem waterMaterial_exponent : waterMaterial.exponent = 1.77 := by rfl

/-- Muscle material parameters (`β = 0.0021`, `p = 1.75`, `X_S = 45.88`, `ρ = 1.04`). -/
def muscleMaterial : MaterialParams where
  beta := 0.0021
  exponent := 1.75
  scatteringLength := 45.88
  density := 1.04
  beta_pos := by norm_num
  exponent_mem := by constructor <;> norm_num
  scatteringLength_pos := by norm_num
  density_pos := by norm_num

/-- Lung material parameters (`β = 0.0033`, `p = 1.74`, `X_S = 175.58`, `ρ = 0.3`). -/
def lungMaterial : MaterialParams where
  beta := 0.0033
  exponent := 1.74
  scatteringLength := 175.58
  density := 0.3
  beta_pos := by norm_num
  exponent_mem := by constructor <;> norm_num
  scatteringLength_pos := by norm_num
  density_pos := by norm_num

/-- Bone material parameters (`β = 0.0011`, `p = 1.77`, `X_S = 17.93`, `ρ = 1.85`). -/
def boneMaterial : MaterialParams where
  beta := 0.0011
  exponent := 1.77
  scatteringLength := 17.93
  density := 1.85
  beta_pos := by norm_num
  exponent_mem := by constructor <;> norm_num
  scatteringLength_pos := by norm_num
  density_pos := by norm_num

/-- Heterogeneous four-slab patient phantom assignment on `[0, 4] × [0, 1.5] × [0, 1.5]`:
muscle on `[0, 1)`, bone on `[1, 1.25)`, lung on `[1.25, 3)`, and water on `[3, 4]`. -/
def patientSlabMaterial (x : EuclideanSpace ℝ (Fin 3)) : MaterialParams :=
  if x 0 < 1 then muscleMaterial
  else if x 0 < 1.25 then boneMaterial
  else if x 0 < 3 then lungMaterial
  else waterMaterial

theorem patientSlabMaterial_def (x : EuclideanSpace ℝ (Fin 3)) :
    patientSlabMaterial x =
      if x 0 < 1 then muscleMaterial
      else if x 0 < 1.25 then boneMaterial
      else if x 0 < 3 then lungMaterial
      else waterMaterial := by rfl

/-- Spatially dependent stopping power `S(x, E)` induced by a material assignment `mat`. -/
def slabStoppingPower {d : ℕ} (mat : EuclideanSpace ℝ (Fin d) → MaterialParams)
    (x : EuclideanSpace ℝ (Fin d)) (E : ℝ) : ℝ :=
  braggKleemanStoppingPower (mat x).beta (mat x).exponent E

theorem slabStoppingPower_def {d : ℕ} (mat : EuclideanSpace ℝ (Fin d) → MaterialParams)
    (x : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    slabStoppingPower mat x E = braggKleemanStoppingPower (mat x).beta (mat x).exponent E := by rfl

/-- Spatially dependent scattering power `T(x, E)` induced by a material assignment `mat`. -/
def slabScatteringPower {d : ℕ} (mat : EuclideanSpace ℝ (Fin d) → MaterialParams)
    (x : EuclideanSpace ℝ (Fin d)) (E : ℝ) : ℝ :=
  rossiScatteringPower (mat x).scatteringLength E

theorem slabScatteringPower_def {d : ℕ} (mat : EuclideanSpace ℝ (Fin d) → MaterialParams)
    (x : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    slabScatteringPower mat x E = rossiScatteringPower (mat x).scatteringLength E := by rfl

/-- Spatially dependent density `ρ(x)` induced by a material assignment `mat`. -/
def slabDensity {d : ℕ} (mat : EuclideanSpace ℝ (Fin d) → MaterialParams)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (mat x).density

theorem slabDensity_def {d : ℕ} (mat : EuclideanSpace ℝ (Fin d) → MaterialParams)
    (x : EuclideanSpace ℝ (Fin d)) : slabDensity mat x = (mat x).density := by rfl

/-- Positivity of `slabStoppingPower` for every point `x` and every positive energy `E > 0`. -/
theorem slabStoppingPower_pos {d : ℕ} (mat : EuclideanSpace ℝ (Fin d) → MaterialParams)
    (x : EuclideanSpace ℝ (Fin d)) {E : ℝ} (hE : 0 < E) :
    0 < slabStoppingPower mat x E :=
  braggKleemanStoppingPower_pos (mat x).beta_pos (by linarith [(mat x).exponent_mem.1]) hE

/-- Positivity of `slabScatteringPower` for every point `x` and every positive energy `E > 0`. -/
theorem slabScatteringPower_pos {d : ℕ} (mat : EuclideanSpace ℝ (Fin d) → MaterialParams)
    (x : EuclideanSpace ℝ (Fin d)) {E : ℝ} (hE : 0 < E) :
    0 < slabScatteringPower mat x E :=
  rossiScatteringPower_pos (mat x).scatteringLength_pos hE

/-- Positivity of `slabDensity` for every point `x`. -/
theorem slabDensity_pos {d : ℕ} (mat : EuclideanSpace ℝ (Fin d) → MaterialParams)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < slabDensity mat x :=
  (mat x).density_pos

end Papers.arxiv_2603_10632
