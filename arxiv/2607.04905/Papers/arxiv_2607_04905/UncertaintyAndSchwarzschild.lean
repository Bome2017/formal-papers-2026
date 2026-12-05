/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Akshat Pandey, Parmest Roy,
   Sauvik Sen, "Entropy bounds, Geroch process, and the sign of deformation parameter",
   arXiv:2607.04905 (v1), https://arxiv.org/abs/2607.04905v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_04905/README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Generalized Uncertainty Principle and `(3+1)`-Dimensional Schwarzschild Geroch Entropy Bounds

Formalization of Sections I and II of Bijan Bagchi, Akshat Pandey, Parmest Roy, and Sauvik Sen,
*Entropy bounds, Geroch process, and the sign of deformation parameter* (`arXiv:2607.04905v1`,
*Phys. Lett. B* 880 (2026) 140868; `main.tex`).

## Main declarations

* **Section I — Classical entropy bounds and GUP relations (`main.tex:64–113`, Eqs. (1)–(3))**:
  - `bekensteinGeneralBound`, `bekensteinBound`, `holographicAreaBound`, `verlindeHubbleBound`.
  - `gupBound4D`, `gupBound4D_zero_beta`, `gupBound4D_gt_half_of_pos`, `gupBound4D_lt_half_of_neg`,
    `min_position_uncertainty_4D`, `isLeast_position_uncertainty_4D` (`Eq. (1)`).
  - `gupBound3D`, `gupBound3D_zero_gamma`, `gupBound3D_gt_half_of_pos`, `gupBound3D_lt_half_of_neg`
    (`Eq. (2)`).
  - `gupComptonLowerBound3D`, `gup3D_compton_iff`, `gupComptonLowerBound3D_zero_gamma` (`Eq. (3)`).
* **Section II — `(3+1)`-dimensional Schwarzschild geometry and GUP bounds (`main.tex:116–277`,
  Eqs. (4)–(15))**:
  - `schwarzschildRadius`, `schwarzschildStaticLapse`, `schwarzschildExteriorOpens`,
    `schwarzschildStaticMatrix`, `schwarzschildBilin`, `schwarzschildLorentzianMetric`,
    `isLorentzianMetric_schwarzschild`, `schwarzschildTimeOrientation`,
    `schwarzschildHorizonArea_integral`, `schwarzschildProperDistExact`,
    `schwarzschildProperDistExact_bounds`, `tendsto_schwarzschildProperDistExact_ratio`,
    `tendsto_schwarzschildKillingRedshift_nearHorizon`.
  - `admMassGeneral`, `admMassLinear`, `admMassLinear_pos_iff` (`Eq. (4)`).
  - `deltaMMin4D`, `deltaMMin4D_eq_adm`, `deltaMMin4D_eq_rational` (`Eq. (5)`).
  - `schwarzschildEntropyExact`, `schwarzschildEntropyLinear`,
    `schwarzschildEntropyExact_sub_linear`, `isBigO_schwarzschildEntropyExact_sub_linear`,
    `hasDerivAt_schwarzschildEntropyLinear`, `deriv_schwarzschildEntropyLinear_invariant`
    (`Eqs. (6)–(7)`).
  - `gupPrefactor4D`, `deltaSSchMin4D`, `deltaSSchMin4D_eq`, `gup4D_mass_bound_of_gsl`,
    `gupPrefactor4D_lt_one_of_pos`, `one_lt_gupPrefactor4D_of_neg` (`Eq. (8)`).
  - `horizonMinMass4D`, `le_schwarzschildRadius_iff`, `gupPrefactor4D_horizonMinMass4D`,
    `strictAntiOn_gupPrefactor4D_of_neg`, `gup4D_universal_bound_of_neg`,
    `strictMonoOn_gupPrefactor4D_of_pos`, `isLeast_gup4D_bound_of_pos`,
    `sInf_gup4D_bound_of_pos`, `gup4D_universal_bound_of_pos` (`Eqs. (9), (10), (12), (13)`).
  - `gupUniversalBound4D`, `gupLinearizedBound4D`, `hasDerivAt_gupUniversalBound4D_zero`,
    `gupUniversalBound4D_sub_linearized`, `isBigO_gupUniversalBound4D_sub_linearized`,
    `buoninfanteBound`, `gupLinearizedBound4D_deviation_eq_buoninfante_mul`
    (`Eqs. (11), (14), (15)`).

## Source correspondence

* `main.tex` (`arXiv:2607.04905v1`):
  - `main.tex:66`: `bekensteinGeneralBound`, `bekensteinBound`, `holographicAreaBound`,
    `verlindeHubbleBound`.
  - `main.tex:73–75` (`Eq. (1)`): `gupBound4D`, `min_position_uncertainty_4D`,
    `isLeast_position_uncertainty_4D`.
  - `main.tex:83–85` (`Eq. (2)`): `gupBound3D`, `gupBound3D_gt_half_of_pos`,
    `gupBound3D_lt_half_of_neg`.
  - `main.tex:90–93` (`Eq. (3)`): `gupComptonLowerBound3D`, `gup3D_compton_iff`,
    `gupComptonLowerBound3D_zero_gamma`.
  - `main.tex:122–125` (`\label{eq:madm}`, `Eq. (4)`): `admMassGeneral`, `admMassLinear`,
    `admMassGeneral_linear_eq`.
  - `main.tex:132–140`: `schwarzschildLorentzianMetric`, `isLorentzianMetric_schwarzschild`,
    `tendsto_schwarzschildProperDistExact_ratio`,
    `tendsto_schwarzschildKillingRedshift_nearHorizon`.
  - `main.tex:144–152` (`\label{eq:linear_deltaM}`, `Eq. (5)`): `deltaMMin4D`,
    `deltaMMin4D_eq_adm`, `deltaMMin4D_eq_rational`.
  - `main.tex:155–166` (`\label{14}`, `Eqs. (6)–(7)`):
    `schwarzschildEntropyExact`, `schwarzschildEntropyLinear`,
    `schwarzschildEntropyExact_sub_linear`, `hasDerivAt_schwarzschildEntropyLinear`.
  - `main.tex:168–194` (`\label{eq:linear_mass_bound}`, `Eq. (8)`): `gupPrefactor4D`,
    `deltaSSchMin4D_eq`, `gup4D_mass_bound_of_gsl`, `gupPrefactor4D_lt_one_of_pos`,
    `one_lt_gupPrefactor4D_of_neg`.
  - `main.tex:195–230` (`Eqs. (9)–(10)`): `horizonMinMass4D`, `le_schwarzschildRadius_iff`,
    `strictAntiOn_gupPrefactor4D_of_neg`, `gup4D_universal_bound_of_neg`.
  - `main.tex:232–237, 260–265` (`Eqs. (11), (14)`): `gupLinearizedBound4D`,
    `hasDerivAt_gupUniversalBound4D_zero`, `gupUniversalBound4D_sub_linearized`,
    `isBigO_gupUniversalBound4D_sub_linearized`.
  - `main.tex:239–259` (`Eqs. (12)–(13)`): `strictMonoOn_gupPrefactor4D_of_pos`,
    `isLeast_gup4D_bound_of_pos`, `sInf_gup4D_bound_of_pos`, `gup4D_universal_bound_of_pos`.
  - `main.tex:267–277` (`\label{15}`, `Eq. (15)`): `buoninfanteBound`,
    `gupLinearizedBound4D_deviation_eq_buoninfante_mul`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Bundle Filter MeasureTheory Set Topology
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2607_04905

/-! ### 1. Classical Entropy Bounds and Generalized Uncertainty Principles (`§1`, Eqs. (1)–(3)) -/

/-- General Bekenstein upper bound `λ * R * E` for a matter system of energy `E` in a spatial
region of size `R` with dimensionless `O(1)` constant `λ`. -/
def bekensteinGeneralBound (lam R E : ℝ) : ℝ := lam * R * E

/-- Unfolding identity for `bekensteinGeneralBound`. -/
theorem bekensteinGeneralBound_def (lam R E : ℝ) :
    bekensteinGeneralBound lam R E = lam * R * E := by rfl

/-- Standard Bekenstein upper bound `2 * π * E * R` in Planck units (`c = ħ = k = 1`). -/
def bekensteinBound (E R : ℝ) : ℝ := 2 * Real.pi * E * R

/-- Unfolding identity for `bekensteinBound`. -/
theorem bekensteinBound_def (E R : ℝ) : bekensteinBound E R = 2 * Real.pi * E * R := by rfl

/-- `bekensteinBound` is the specialization of `bekensteinGeneralBound` at `λ = 2π`. -/
theorem bekensteinBound_eq_general (E R : ℝ) :
    bekensteinBound E R = bekensteinGeneralBound (2 * Real.pi) R E := by
  rw [bekensteinBound_def, bekensteinGeneralBound_def]; ring

/-- Holographic Bekenstein--Hawking area bound `A / (4 * G)` for surface area `A` and gravitational
constant `G`. -/
def holographicAreaBound (G A : ℝ) : ℝ := A / (4 * G)

/-- Unfolding identity for `holographicAreaBound`. -/
theorem holographicAreaBound_def (G A : ℝ) : holographicAreaBound G A = A / (4 * G) := by rfl

/-- Verlinde's local cosmological entropy bound `(n - 1) * H * V / (4 * G)` in `n` spatial
dimensions with Hubble parameter `H` and volume `V`. -/
def verlindeHubbleBound (n : ℕ) (G H V : ℝ) : ℝ := ((n : ℝ) - 1) * H * V / (4 * G)

/-- Unfolding identity for `verlindeHubbleBound`. -/
theorem verlindeHubbleBound_def (n : ℕ) (G H V : ℝ) :
    verlindeHubbleBound n G H V = ((n : ℝ) - 1) * H * V / (4 * G) := by rfl

/-- Right-hand side `(1 / 2) * (1 + 4 * β * (Δp / M_Pl4) ^ 2)` of the `(3+1)`-dimensional
generalized uncertainty principle in Planck units (`Eq. (1)`). -/
def gupBound4D (β M_Pl4 Δp : ℝ) : ℝ := (1 / 2 : ℝ) * (1 + 4 * β * (Δp / M_Pl4) ^ 2)

/-- Unfolding identity for `gupBound4D`. -/
theorem gupBound4D_def (β M_Pl4 Δp : ℝ) :
    gupBound4D β M_Pl4 Δp = (1 / 2 : ℝ) * (1 + 4 * β * (Δp / M_Pl4) ^ 2) := by rfl

/-- Turning off the deformation parameter (`β = 0`) recovers the standard Heisenberg lower bound
`1 / 2` in `(3+1)` dimensions. -/
@[simp, grind =]
theorem gupBound4D_zero_beta (M_Pl4 Δp : ℝ) : gupBound4D 0 M_Pl4 Δp = 1 / 2 := by
  simp [gupBound4D]

/-- For positive GUP deformation `β > 0`, nonzero momentum spread `Δp ≠ 0`, and `M_Pl4 ≠ 0`, the
`(3+1)`-dimensional GUP bound strictly exceeds the Heisenberg value `1 / 2`. -/
theorem gupBound4D_gt_half_of_pos {β M_Pl4 Δp : ℝ} (hβ : 0 < β) (hM : M_Pl4 ≠ 0) (hp : Δp ≠ 0) :
    (1 / 2 : ℝ) < gupBound4D β M_Pl4 Δp := by
  rw [gupBound4D_def]
  have hsq : 0 < (Δp / M_Pl4) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hp hM)
  linarith [mul_pos hβ hsq]

/-- For negative GUP deformation `β < 0`, nonzero momentum spread `Δp ≠ 0`, and `M_Pl4 ≠ 0`, the
`(3+1)`-dimensional GUP bound is strictly smaller than the Heisenberg value `1 / 2`. -/
theorem gupBound4D_lt_half_of_neg {β M_Pl4 Δp : ℝ} (hβ : β < 0) (hM : M_Pl4 ≠ 0) (hp : Δp ≠ 0) :
    gupBound4D β M_Pl4 Δp < 1 / 2 := by
  rw [gupBound4D_def]
  have hsq : 0 < (Δp / M_Pl4) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hp hM)
  linarith [mul_neg_of_neg_of_pos hβ hsq]

/-- Positive deformation `β > 0` in `(3+1)` dimensions enforces a nonzero minimal position
uncertainty `Δx ≥ 2 * √β / M_Pl4` uniformly over all `Δp > 0`. -/
theorem min_position_uncertainty_4D {β M_Pl4 Δx Δp : ℝ} (hβ : 0 < β) (hM : 0 < M_Pl4)
    (hp : 0 < Δp) (hgup : gupBound4D β M_Pl4 Δp ≤ Δx * Δp) :
    2 * Real.sqrt β / M_Pl4 ≤ Δx := by
  rw [gupBound4D_def] at hgup
  have hsq_nonneg : 0 ≤ (1 - 2 * Real.sqrt β * (Δp / M_Pl4)) ^ 2 := sq_nonneg _
  have hexp : (2 * Real.sqrt β * (Δp / M_Pl4)) ^ 2 = 4 * β * (Δp / M_Pl4) ^ 2 := by
    calc (2 * Real.sqrt β * (Δp / M_Pl4)) ^ 2
        = 4 * (Real.sqrt β) ^ 2 * (Δp / M_Pl4) ^ 2 := by ring
      _ = 4 * β * (Δp / M_Pl4) ^ 2 := by rw [Real.sq_sqrt hβ.le]
  have hkey : 4 * Real.sqrt β * (Δp / M_Pl4) ≤ 1 + 4 * β * (Δp / M_Pl4) ^ 2 := by
    nlinarith [hsq_nonneg, hexp]
  have hmul : 2 * Real.sqrt β * (Δp / M_Pl4) ≤ Δx * Δp := by linarith
  rw [div_le_iff₀ hM]
  have hmul' : (2 * Real.sqrt β) * Δp ≤ (Δx * M_Pl4) * Δp := by
    have := mul_le_mul_of_nonneg_right hmul hM.le
    calc 2 * Real.sqrt β * Δp
        = 2 * Real.sqrt β * (Δp / M_Pl4) * M_Pl4 := by field_simp [hM.ne']
      _ ≤ Δx * Δp * M_Pl4 := this
      _ = Δx * M_Pl4 * Δp := by ring
  exact le_of_mul_le_mul_right hmul' hp

/-- The minimal position uncertainty `2 * √β / M_Pl4` is the sharp least value of `Δx` compatible
with the `(3+1)`-dimensional GUP (`Eq. (1)`) for `β > 0` and `M_Pl4 > 0`. -/
theorem isLeast_position_uncertainty_4D {β M_Pl4 : ℝ} (hβ : 0 < β) (hM : 0 < M_Pl4) :
    IsLeast {Δx : ℝ | ∃ Δp > 0, gupBound4D β M_Pl4 Δp ≤ Δx * Δp}
      (2 * Real.sqrt β / M_Pl4) := by
  refine ⟨⟨M_Pl4 / (2 * Real.sqrt β), by positivity, ?_⟩, ?_⟩
  · rw [gupBound4D_def]
    have hsb : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    have hquot : M_Pl4 / (2 * Real.sqrt β) / M_Pl4 = 1 / (2 * Real.sqrt β) := by
      field_simp [hM.ne', hsb]
    rw [hquot]
    have h1 : 4 * β * (1 / (2 * Real.sqrt β)) ^ 2 = 1 := by
      calc 4 * β * (1 / (2 * Real.sqrt β)) ^ 2
          = β / (Real.sqrt β) ^ 2 := by ring
        _ = β / β := by rw [Real.sq_sqrt hβ.le]
        _ = 1 := div_self hβ.ne'
    have h2 : 2 * Real.sqrt β / M_Pl4 * (M_Pl4 / (2 * Real.sqrt β)) = 1 := by
      field_simp [hM.ne', hsb]
    linarith
  · rintro Δx ⟨Δp, hp, hgup⟩
    exact min_position_uncertainty_4D hβ hM hp hgup

/-- Right-hand side `(1 / 2) * (1 + 4 * γ * (Δp / M_Pl3) ^ (3 / 2))` of the `(2+1)`-dimensional
generalized uncertainty principle (`Eq. (2)`). -/
def gupBound3D (γ M_Pl3 Δp : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + 4 * γ * (Δp / M_Pl3) ^ (3 / 2 : ℝ))

/-- Unfolding identity for `gupBound3D`. -/
theorem gupBound3D_def (γ M_Pl3 Δp : ℝ) :
    gupBound3D γ M_Pl3 Δp = (1 / 2 : ℝ) * (1 + 4 * γ * (Δp / M_Pl3) ^ (3 / 2 : ℝ)) := by rfl

/-- Turning off the `(2+1)`-dimensional deformation (`γ = 0`) recovers the standard Heisenberg
bound `1 / 2`. -/
@[simp, grind =]
theorem gupBound3D_zero_gamma (M_Pl3 Δp : ℝ) : gupBound3D 0 M_Pl3 Δp = 1 / 2 := by
  simp [gupBound3D]

/-- For `γ > 0`, `M_Pl3 > 0`, and `Δp > 0`, the `(2+1)`-dimensional GUP lower bound strictly
exceeds `1 / 2`. -/
theorem gupBound3D_gt_half_of_pos {γ M_Pl3 Δp : ℝ} (hγ : 0 < γ) (hM : 0 < M_Pl3) (hp : 0 < Δp) :
    (1 / 2 : ℝ) < gupBound3D γ M_Pl3 Δp := by
  rw [gupBound3D_def]
  have hrp : 0 < (Δp / M_Pl3) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (div_pos hp hM) _
  linarith [mul_pos hγ hrp]

/-- For `γ < 0`, `M_Pl3 > 0`, and `Δp > 0`, the `(2+1)`-dimensional GUP lower bound is strictly
less than `1 / 2`. -/
theorem gupBound3D_lt_half_of_neg {γ M_Pl3 Δp : ℝ} (hγ : γ < 0) (hM : 0 < M_Pl3) (hp : 0 < Δp) :
    gupBound3D γ M_Pl3 Δp < 1 / 2 := by
  rw [gupBound3D_def]
  have hrp : 0 < (Δp / M_Pl3) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (div_pos hp hM) _
  linarith [mul_neg_of_neg_of_pos hγ hrp]

/-- Compton-wavelength position-uncertainty lower bound
`(1 / 2) * (λ_c + 4 * γ * (1 / λ_c ^ (1 / 2)) * (1 / M_Pl3) ^ (3 / 2))` in `(2+1)` dimensions
(`Eq. (3)`). -/
def gupComptonLowerBound3D (γ M_Pl3 lam_c : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (lam_c + 4 * γ * (1 / lam_c ^ (1 / 2 : ℝ)) * (1 / M_Pl3) ^ (3 / 2 : ℝ))

/-- Unfolding identity for `gupComptonLowerBound3D`. -/
theorem gupComptonLowerBound3D_def (γ M_Pl3 lam_c : ℝ) :
    gupComptonLowerBound3D γ M_Pl3 lam_c =
      (1 / 2 : ℝ) * (lam_c + 4 * γ * (1 / lam_c ^ (1 / 2 : ℝ)) * (1 / M_Pl3) ^ (3 / 2 : ℝ)) := by
  rfl

/-- At `γ = 0`, the `(2+1)`-dimensional Compton-wavelength constraint reduces to `λ_c / 2`
(`main.tex:93`). -/
@[simp, grind =]
theorem gupComptonLowerBound3D_zero_gamma (M_Pl3 lam_c : ℝ) :
    gupComptonLowerBound3D 0 M_Pl3 lam_c = lam_c / 2 := by
  rw [gupComptonLowerBound3D_def]; ring

/-- Equivalence between the `(2+1)`-dimensional GUP (`Eq. (2)`) evaluated at momentum scale
`Δp = 1 / λ_c` and the Compton-wavelength position constraint (`Eq. (3)`). -/
theorem gup3D_compton_iff {γ M_Pl3 lam_c Δx : ℝ} (hM : 0 < M_Pl3) (hlam : 0 < lam_c) :
    gupBound3D γ M_Pl3 (1 / lam_c) ≤ Δx * (1 / lam_c) ↔
      gupComptonLowerBound3D γ M_Pl3 lam_c ≤ Δx := by
  have hinv_pos : 0 < 1 / lam_c := one_div_pos.mpr hlam
  have key : lam_c * gupBound3D γ M_Pl3 (1 / lam_c) = gupComptonLowerBound3D γ M_Pl3 lam_c := by
    rw [gupBound3D_def, gupComptonLowerBound3D_def]
    have hdiv : (1 / lam_c) / M_Pl3 = (1 / lam_c) * (1 / M_Pl3) := div_eq_mul_one_div _ _
    rw [hdiv, Real.mul_rpow hinv_pos.le (one_div_pos.mpr hM).le]
    have hpow : lam_c * (1 / lam_c) ^ (3 / 2 : ℝ) = 1 / lam_c ^ (1 / 2 : ℝ) := by
      rw [one_div, Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le,
        ← Real.rpow_one_add' hlam.le (by norm_num)]
      rw [show (1 : ℝ) + -(3 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hlam.le]
      exact inv_eq_one_div _
    calc lam_c * ((1 / 2 : ℝ) * (1 + 4 * γ * ((1 / lam_c) ^ (3 / 2 : ℝ) *
            (1 / M_Pl3) ^ (3 / 2 : ℝ))))
        = (1 / 2 : ℝ) * (lam_c + 4 * γ * (lam_c * (1 / lam_c) ^ (3 / 2 : ℝ)) *
            (1 / M_Pl3) ^ (3 / 2 : ℝ)) := by ring
      _ = (1 / 2 : ℝ) * (lam_c + 4 * γ * (1 / lam_c ^ (1 / 2 : ℝ)) *
            (1 / M_Pl3) ^ (3 / 2 : ℝ)) := by rw [hpow]
  constructor
  · intro h
    have hm := mul_le_mul_of_nonneg_left h hlam.le
    rw [key] at hm
    have hrhs : lam_c * (Δx * (1 / lam_c)) = Δx := by field_simp [hlam.ne']
    rwa [hrhs] at hm
  · intro h
    have hm := mul_le_mul_of_nonneg_right h hinv_pos.le
    have hlhs : gupComptonLowerBound3D γ M_Pl3 lam_c * (1 / lam_c) =
        gupBound3D γ M_Pl3 (1 / lam_c) := by
      rw [← key]; field_simp [hlam.ne']
    rwa [hlhs] at hm

/-! ### 2. `(3+1)`-Dimensional Static Schwarzschild Geometry (`§2`, `main.tex:129–157`) -/

/-- Canonical continuous linear isomorphism `TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] E` for a point `x : U`
of an open submanifold `U : TopologicalSpace.Opens E` of a real normed space `E`. -/
def openTangentEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : TopologicalSpace.Opens E} (x : U) : TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] E :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).trans
    (NormedSpace.fromTangentSpace x.1)

private def ambientBilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) (y : E) :
    TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ :=
  let e := NormedSpace.fromTangentSpace y
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (B y)

private theorem contMDiffAt_ambientBilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {y₀ : E} (hB : ContDiffAt ℝ ∞ B y₀) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y : E ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (ambientBilin B y)) y₀ := by
  rw [contMDiffAt_section_iff]
  refine hB.contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply, ambientBilin]
  have hsymm (z : E) :
      NormedSpace.fromTangentSpace y
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀).symm y z) = z := by
    have hs := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀).symm_apply_apply_mk
      (by simp : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀).baseSet)
      ((NormedSpace.fromTangentSpace y).symm z)
    rw [trivializationAt_model_space_apply] at hs
    exact congrArg (NormedSpace.fromTangentSpace y) hs
  change B y (NormedSpace.fromTangentSpace y
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀).symm y v))
    (NormedSpace.fromTangentSpace y
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀).symm y w)) = B y v w
  rw [hsymm v, hsymm w]

/-- Helper building a smooth tangent-bundle bilinear-form section on any open subset
`U : TopologicalSpace.Opens E` of a normed space `E` from a smooth map `B : E → E →L[ℝ] E →L[ℝ] ℝ`
on `U`. -/
def openBilinSection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : TopologicalSpace.Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ) (hB : ContDiffOn ℝ ∞ B U) :
    Cₛ^∞⟮𝓘(ℝ, E); E →L[ℝ] E →L[ℝ] ℝ,
      fun x : U ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ⟯ where
  toFun := TauCeti.Manifold.restrictOpenTangentSpaceBilinear (ambientBilin B) U
  contMDiff_toFun x₀ :=
    TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear
      (contMDiffAt_ambientBilin (hB.contDiffAt (U.isOpen.mem_nhds x₀.2)))

/-- Pointwise evaluation of `openBilinSection` via `openTangentEquiv`. -/
@[simp]
theorem openBilinSection_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : TopologicalSpace.Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ) (hB : ContDiffOn ℝ ∞ B U)
    (x : U) (v w : TangentSpace 𝓘(ℝ, E) x) :
    openBilinSection U B hB x v w = B x.1 (openTangentEquiv x v) (openTangentEquiv x w) := by
  change TauCeti.Manifold.restrictOpenTangentSpaceBilinear (ambientBilin B) U x v w =
    B x.1 (openTangentEquiv x v) (openTangentEquiv x w)
  rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
  simp only [ambientBilin, ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.symm_symm,
    ContinuousLinearEquiv.refl_apply, openTangentEquiv, ContinuousLinearEquiv.trans_apply]

/-- Helper building a smooth vector field on `U : TopologicalSpace.Opens E` from a smooth map
`V : E → E` on `U`. -/
def openVecSection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : TopologicalSpace.Opens E) (V : E → E) (hV : ContDiffOn ℝ ∞ V U) :
    Cₛ^∞⟮𝓘(ℝ, E); E, fun x : U ↦ TangentSpace 𝓘(ℝ, E) x⟯ where
  toFun x := (openTangentEquiv x).symm (V x.1)
  contMDiff_toFun x₀ := by
    rw [contMDiffAt_section_iff]
    have hsmooth : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : U ↦ V x.1) x₀ := by
      rw [contMDiffAt_subtype_iff]
      exact (hV.contDiffAt (U.isOpen.mem_nhds x₀.2)).contMDiffAt
    refine hsmooth.congr_of_eventuallyEq ?_
    filter_upwards [
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀),
      TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
        (I := 𝓘(ℝ, E)) x₀] with x hxU hsymm
    set z : E := ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀)
      ⟨x, (openTangentEquiv x).symm (V x.1)⟩).2
    have hleft : NormedSpace.fromTangentSpace x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀).symmL ℝ x z)) = V x.1 := by
      rw [Trivialization.symmL_apply _ hxU,
        (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀).symm_apply_apply_mk hxU]
      exact (openTangentEquiv x).apply_symm_apply (V x.1)
    have hright : NormedSpace.fromTangentSpace x.1
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type _) x₀.1).symmL ℝ x.1 z) = z := by
      rw [Trivialization.symmL_apply _ (by simp)]
      have hs := (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type _) x₀.1).symm_apply_apply_mk
        (by simp : x.1 ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type _) x₀.1).baseSet)
        ((NormedSpace.fromTangentSpace x.1).symm z)
      rw [trivializationAt_model_space_apply] at hs
      exact congrArg (NormedSpace.fromTangentSpace x.1) hs
    exact (hright.symm.trans (congrArg (NormedSpace.fromTangentSpace x.1) (hsymm z)).symm).trans
      hleft

/-- Pointwise evaluation of `openVecSection` under `openTangentEquiv`. -/
@[simp]
theorem openTangentEquiv_openVecSection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : TopologicalSpace.Opens E) (V : E → E) (hV : ContDiffOn ℝ ∞ V U) (x : U) :
    openTangentEquiv x (openVecSection U V hV x) = V x.1 := by
  change openTangentEquiv x ((openTangentEquiv x).symm (V x.1)) = V x.1
  exact (openTangentEquiv x).apply_symm_apply (V x.1)

/-- Schwarzschild radius `R_s = 2 * M / M_Pl4 ^ 2` in `(3+1)`-dimensional Planck units
(`main.tex:135, 197`). -/
def schwarzschildRadius (M M_Pl4 : ℝ) : ℝ := 2 * M / M_Pl4 ^ 2

/-- Unfolding identity for `schwarzschildRadius`. -/
theorem schwarzschildRadius_def (M M_Pl4 : ℝ) :
    schwarzschildRadius M M_Pl4 = 2 * M / M_Pl4 ^ 2 := by rfl

/-- Static `(3+1)`-dimensional Schwarzschild lapse function `1 - R_s / r`. -/
def schwarzschildStaticLapse (R_s r : ℝ) : ℝ := 1 - R_s / r

/-- Unfolding identity for `schwarzschildStaticLapse`. -/
theorem schwarzschildStaticLapse_def (R_s r : ℝ) :
    schwarzschildStaticLapse R_s r = 1 - R_s / r := by rfl

/-- Exterior open coordinate chart `{(t, r, θ, φ) ∈ ℝ⁴ | R_s < r ∧ θ ∈ (0, π)}` of the
`(3+1)`-dimensional Schwarzschild spacetime. -/
def schwarzschildExteriorOpens (R_s : ℝ) : TopologicalSpace.Opens (Fin 4 → ℝ) where
  carrier := {x : Fin 4 → ℝ | R_s < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi}
  is_open' := (isOpen_lt continuous_const (continuous_apply 1)).inter
    (isOpen_Ioo.preimage (continuous_apply 2))

@[simp, grind =]
theorem mem_schwarzschildExteriorOpens_iff {R_s : ℝ} {x : Fin 4 → ℝ} :
    x ∈ schwarzschildExteriorOpens R_s ↔ R_s < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi := Iff.rfl

/-- Coordinate matrix `diag(-(1 - R_s / r), (1 - R_s / r)⁻¹, r², r² sin² θ)` of the static
`(3+1)`-dimensional Schwarzschild metric at `x = (t, r, θ, φ)`. -/
def schwarzschildStaticMatrix (R_s : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal
    ![-schwarzschildStaticLapse R_s (x 1), (schwarzschildStaticLapse R_s (x 1))⁻¹,
      (x 1) ^ 2, (x 1) ^ 2 * Real.sin (x 2) ^ 2]

/-- Continuous bilinear form on `Fin 4 → ℝ` representing the static `(3+1)`-dimensional
Schwarzschild metric at `x = (t, r, θ, φ)`. -/
def schwarzschildBilin (R_s : ℝ) (x : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  let π0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0
  let π1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1
  let π2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2
  let π3 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3
  (-schwarzschildStaticLapse R_s (x 1)) • π0.smulRight π0 +
    (schwarzschildStaticLapse R_s (x 1))⁻¹ • π1.smulRight π1 +
    (x 1 ^ 2) • π2.smulRight π2 +
    (x 1 ^ 2 * Real.sin (x 2) ^ 2) • π3.smulRight π3

/-- Explicit coordinate formula for `schwarzschildBilin`. -/
@[simp, grind =]
theorem schwarzschildBilin_apply (R_s : ℝ) (x v w : Fin 4 → ℝ) :
    schwarzschildBilin R_s x v w =
      -schwarzschildStaticLapse R_s (x 1) * (v 0 * w 0) +
        (schwarzschildStaticLapse R_s (x 1))⁻¹ * (v 1 * w 1) +
        (x 1) ^ 2 * (v 2 * w 2) +
        (x 1) ^ 2 * Real.sin (x 2) ^ 2 * (v 3 * w 3) := by
  simp only [schwarzschildBilin, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- `schwarzschildBilin` agrees with the matrix bilinear pairing of `schwarzschildStaticMatrix`. -/
theorem schwarzschildBilin_eq_matrix (R_s : ℝ) (x v w : Fin 4 → ℝ) :
    schwarzschildBilin R_s x v w = v ⬝ᵥ (schwarzschildStaticMatrix R_s x *ᵥ w) := by
  rw [schwarzschildBilin_apply]
  simp [schwarzschildStaticMatrix, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four]
  ring

private theorem schwarzschildStaticLapse_pos {R_s r : ℝ} (hRs : 0 ≤ R_s) (hr : R_s < r) :
    0 < schwarzschildStaticLapse R_s r := by
  have hrpos : 0 < r := hRs.trans_lt hr
  rw [schwarzschildStaticLapse_def, sub_pos]
  exact (div_lt_one hrpos).mpr hr

private theorem contDiffOn_schwarzschildBilin {R_s : ℝ} (hRs : 0 ≤ R_s) :
    ContDiffOn ℝ ∞ (schwarzschildBilin R_s) (schwarzschildExteriorOpens R_s) := by
  intro x hx
  have hrpos : 0 < x 1 := hRs.trans_lt hx.1
  have hlap_pos : 0 < schwarzschildStaticLapse R_s (x 1) := schwarzschildStaticLapse_pos hRs hx.1
  let π0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0
  let π1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1
  let π2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2
  let π3 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3
  have cx1 : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ y 1) x := π1.contDiff.contDiffAt
  have cx2 : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ y 2) x := π2.contDiff.contDiffAt
  have clap : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ schwarzschildStaticLapse R_s (y 1)) x :=
    contDiffAt_const.sub (contDiffAt_const.div cx1 hrpos.ne')
  have csin2 : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ Real.sin (y 2) ^ 2) x :=
    (Real.contDiff_sin.contDiffAt.comp x cx2).pow 2
  have t0 := clap.neg.smul (contDiffAt_const (c := π0.smulRight π0))
  have t1 := (clap.inv hlap_pos.ne').smul (contDiffAt_const (c := π1.smulRight π1))
  have t2 := (cx1.pow 2).smul (contDiffAt_const (c := π2.smulRight π2))
  have t3 := ((cx1.pow 2).mul csin2).smul (contDiffAt_const (c := π3.smulRight π3))
  exact (((t0.add t1).add t2).add t3).contDiffWithinAt

private theorem vec4_two (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 2 = c := rfl
private theorem vec4_three (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 3 = d := rfl

/-- Smooth `(3+1)`-dimensional static Schwarzschild Lorentzian metric on the exterior manifold
`schwarzschildExteriorOpens R_s`. -/
def schwarzschildLorentzianMetric (R_s : ℝ) (hRs : 0 ≤ R_s) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := schwarzschildExteriorOpens R_s) where
  toContMDiffSection :=
    openBilinSection (schwarzschildExteriorOpens R_s) (schwarzschildBilin R_s)
      (contDiffOn_schwarzschildBilin hRs)
  symm x := ⟨fun v w ↦ by
    change openBilinSection (schwarzschildExteriorOpens R_s) (schwarzschildBilin R_s)
        (contDiffOn_schwarzschildBilin hRs) x v w =
      openBilinSection (schwarzschildExteriorOpens R_s) (schwarzschildBilin R_s)
        (contDiffOn_schwarzschildBilin hRs) x w v
    rw [openBilinSection_apply, openBilinSection_apply, schwarzschildBilin_apply,
      schwarzschildBilin_apply]; ring⟩
  nondegenerate x := by
    have hlap : 0 < schwarzschildStaticLapse R_s (x.1 1) := schwarzschildStaticLapse_pos hRs x.2.1
    have hr : 0 < x.1 1 := hRs.trans_lt x.2.1
    have hsin : 0 < Real.sin (x.1 2) := Real.sin_pos_of_pos_of_lt_pi x.2.2.1 x.2.2.2
    have hsep : ∀ u : Fin 4 → ℝ, (∀ w : Fin 4 → ℝ, schwarzschildBilin R_s x.1 u w = 0) → u = 0 := by
      intro u hu
      have h0 := hu ![1, 0, 0, 0]
      have h1 := hu ![0, 1, 0, 0]
      have h2 := hu ![0, 0, 1, 0]
      have h3 := hu ![0, 0, 0, 1]
      simp only [schwarzschildBilin_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        vec4_two, vec4_three, mul_one, mul_zero, add_zero, zero_add] at h0 h1 h2 h3
      have hu0 : u 0 = 0 := by nlinarith [hlap]
      have hu1 : u 1 = 0 := by nlinarith [inv_pos.mpr hlap]
      have hu2 : u 2 = 0 := by nlinarith [sq_pos_of_pos hr]
      have hu3 : u 3 = 0 := by nlinarith [mul_pos (sq_pos_of_pos hr) (sq_pos_of_pos hsin)]
      ext i; fin_cases i <;> assumption
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · apply (openTangentEquiv x).injective
      rw [map_zero]
      refine hsep (openTangentEquiv x v) fun w ↦ ?_
      have h := hv ((openTangentEquiv x).symm w)
      change openBilinSection (schwarzschildExteriorOpens R_s) (schwarzschildBilin R_s)
        (contDiffOn_schwarzschildBilin hRs) x v ((openTangentEquiv x).symm w) = 0 at h
      rwa [openBilinSection_apply, (openTangentEquiv x).apply_symm_apply] at h
    · apply (openTangentEquiv x).injective
      rw [map_zero]
      refine hsep (openTangentEquiv x v) fun w ↦ ?_
      have h := hv ((openTangentEquiv x).symm w)
      change openBilinSection (schwarzschildExteriorOpens R_s) (schwarzschildBilin R_s)
        (contDiffOn_schwarzschildBilin hRs) x ((openTangentEquiv x).symm w) v = 0 at h
      rw [openBilinSection_apply, (openTangentEquiv x).apply_symm_apply] at h
      rwa [schwarzschildBilin_apply, mul_comm (openTangentEquiv x v 0),
        mul_comm (openTangentEquiv x v 1), mul_comm (openTangentEquiv x v 2),
        mul_comm (openTangentEquiv x v 3), ← schwarzschildBilin_apply]

@[simp]
theorem schwarzschildLorentzianMetric_apply {R_s : ℝ} (hRs : 0 ≤ R_s)
    (x : schwarzschildExteriorOpens R_s)
    (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    schwarzschildLorentzianMetric R_s hRs x v w =
      schwarzschildBilin R_s x.1 (openTangentEquiv x v) (openTangentEquiv x w) :=
  openBilinSection_apply (schwarzschildExteriorOpens R_s) (schwarzschildBilin R_s)
    (contDiffOn_schwarzschildBilin hRs) x v w

/-- The static exterior Schwarzschild metric has Lorentzian signature `(3, 1)` everywhere on
`schwarzschildExteriorOpens R_s`. -/
theorem isLorentzianMetric_schwarzschild {R_s : ℝ} (hRs : 0 ≤ R_s) :
    TauCeti.Manifold.IsLorentzianMetric 3 (schwarzschildLorentzianMetric R_s hRs) := by
  rw [TauCeti.Manifold.isLorentzianMetric_iff]
  intro x
  have hlap : 0 < schwarzschildStaticLapse R_s (x.1 1) := schwarzschildStaticLapse_pos hRs x.2.1
  have hr : 0 < x.1 1 := hRs.trans_lt x.2.1
  have hsin : 0 < Real.sin (x.1 2) := Real.sin_pos_of_pos_of_lt_pi x.2.2.1 x.2.2.2
  set a0 := Real.sqrt (schwarzschildStaticLapse R_s (x.1 1))
  set a1 := (Real.sqrt (schwarzschildStaticLapse R_s (x.1 1)))⁻¹
  set a2 := x.1 1
  set a3 := x.1 1 * Real.sin (x.1 2)
  have ha0 : a0 ≠ 0 := (Real.sqrt_pos.mpr hlap).ne'
  have ha1 : a1 ≠ 0 := inv_ne_zero ha0
  have ha2 : a2 ≠ 0 := hr.ne'
  have ha3 : a3 ≠ 0 := (mul_pos hr hsin).ne'
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  let Qstd : QuadraticForm ℝ ((ℝ × ℝ × ℝ) × ℝ) :=
    (Qsq.prod (Qsq.prod Qsq)).prod (-Qsq)
  let Lcoord : (Fin 4 → ℝ) ≃ₗ[ℝ] ((ℝ × ℝ × ℝ) × ℝ) :=
    { toFun := fun v ↦ ((a1 * v 1, a2 * v 2, a3 * v 3), a0 * v 0)
      invFun := fun p ↦ ![p.2 / a0, p.1.1 / a1, p.1.2.1 / a2, p.1.2.2 / a3]
      map_add' := fun u v ↦ by simp [mul_add]
      map_smul' := fun c v ↦ by simp [mul_left_comm]
      left_inv := fun v ↦ by
        ext i; fin_cases i <;>
          simp [vec4_two, vec4_three, mul_div_cancel_left₀, ha0, ha1, ha2, ha3]
      right_inv := fun p ↦ by
        rcases p with ⟨⟨p1, p2, p3⟩, p0⟩
        simp [vec4_two, vec4_three, mul_div_cancel₀, ha0, ha1, ha2, ha3] }
  let L : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x ≃ₗ[ℝ] ((ℝ × ℝ × ℝ) × ℝ) :=
    (openTangentEquiv x).toLinearEquiv.trans Lcoord
  have heq : QuadraticMap.Equivalent
      (schwarzschildLorentzianMetric R_s hRs x).toBilinForm.toQuadraticMap Qstd := by
    refine ⟨{ toLinearEquiv := L, map_app' := fun v ↦ ?_ }⟩
    set v' : Fin 4 → ℝ := openTangentEquiv x v
    change (a1 * v' 1) * (a1 * v' 1) + ((a2 * v' 2) * (a2 * v' 2) + (a3 * v' 3) * (a3 * v' 3)) +
        -((a0 * v' 0) * (a0 * v' 0)) =
      schwarzschildLorentzianMetric R_s hRs x v v
    rw [schwarzschildLorentzianMetric_apply, schwarzschildBilin_apply]
    have hsq0 : a0 * a0 = schwarzschildStaticLapse R_s (x.1 1) := Real.mul_self_sqrt hlap.le
    have hsq1 : a1 * a1 = (schwarzschildStaticLapse R_s (x.1 1))⁻¹ := by
      dsimp only [a1]; rw [← mul_inv, Real.mul_self_sqrt hlap.le]
    dsimp only [a2, a3, v']
    linear_combination
      (openTangentEquiv x v 1 * openTangentEquiv x v 1) * hsq1 -
        (openTangentEquiv x v 0 * openTangentEquiv x v 0) * hsq0
  have hpd : Qsq.PosDef := fun u hu ↦ mul_self_pos.mpr hu
  have hneg1 : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).1
  have hpos1 : sigPos Qsq = 1 := by
    have hnd : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd
    rw [hneg1, Module.finrank_self] at hsum; omega
  refine Prod.ext ?_ ?_
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst, heq.sigPos_eq,
      QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod,
      sigPos_neg, hpos1, hneg1]
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd, heq.sigNeg_eq,
      QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod,
      sigNeg_neg, hpos1, hneg1]

/-- Canonical future time orientation `∂_t = (1, 0, 0, 0)` on the exterior Schwarzschild spacetime
`schwarzschildExteriorOpens R_s`. -/
def schwarzschildTimeOrientation (R_s : ℝ) (hRs : 0 ≤ R_s) :
    TauCeti.Manifold.TimeOrientation (schwarzschildLorentzianMetric R_s hRs) where
  timeField := openVecSection (schwarzschildExteriorOpens R_s) (fun _ ↦ ![1, 0, 0, 0])
    contDiffOn_const
  timelike x := by
    change schwarzschildLorentzianMetric R_s hRs x
      (openVecSection (schwarzschildExteriorOpens R_s) (fun _ ↦ ![1, 0, 0, 0]) contDiffOn_const x)
      (openVecSection (schwarzschildExteriorOpens R_s) (fun _ ↦ ![1, 0, 0, 0]) contDiffOn_const x) <
      0
    rw [schwarzschildLorentzianMetric_apply, openTangentEquiv_openVecSection]
    simp only [schwarzschildBilin_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      vec4_two, vec4_three, mul_one, mul_zero, add_zero]
    linarith [schwarzschildStaticLapse_pos hRs x.2.1]

/-- Surface-area integral of the induced round `2`-sphere metric density `R_s ^ 2 * sin θ` over
`(θ, φ) ∈ [0, π] × [0, 2π]` equals `4 * π * R_s ^ 2`. -/
theorem schwarzschildHorizonArea_integral (R_s : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi), R_s ^ 2 * Real.sin θ) =
      4 * Real.pi * R_s ^ 2 := by
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hmul : (fun θ : ℝ ↦ 2 * Real.pi * (R_s ^ 2 * Real.sin θ)) =
      fun θ : ℝ ↦ (2 * Real.pi * R_s ^ 2) * Real.sin θ := by ext θ; ring
  rw [hmul, intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
  ring

/-- Exact Killing redshift factor `√(1 - R_s / r) = √(-g(∂_t, ∂_t))` of the static Schwarzschild
metric. -/
def schwarzschildKillingRedshift (R_s r : ℝ) : ℝ := Real.sqrt (schwarzschildStaticLapse R_s r)

/-- Exact radial proper distance `∫_{R_s}^{R_s + ε} dr / √(1 - R_s / r)` from the Schwarzschild
horizon `r = R_s` to `r = R_s + ε`. -/
def schwarzschildProperDistExact (R_s ε : ℝ) : ℝ :=
  ∫ r in R_s..(R_s + ε), 1 / Real.sqrt (schwarzschildStaticLapse R_s r)

/-- Exact two-sided near-horizon sandwich bounds
`2 * √(R_s * ε) ≤ schwarzschildProperDistExact R_s ε ≤ 2 * √((R_s + ε) * ε)` for `R_s > 0` and
`ε ≥ 0`. -/
theorem schwarzschildProperDistExact_bounds {R_s ε : ℝ} (hRs : 0 < R_s) (hε : 0 ≤ ε) :
    2 * Real.sqrt (R_s * ε) ≤ schwarzschildProperDistExact R_s ε ∧
      schwarzschildProperDistExact R_s ε ≤ 2 * Real.sqrt ((R_s + ε) * ε) := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · simp [schwarzschildProperDistExact]
  have hshift : schwarzschildProperDistExact R_s ε =
      ∫ u in (0 : ℝ)..ε, 1 / Real.sqrt (schwarzschildStaticLapse R_s (u + R_s)) := by
    rw [schwarzschildProperDistExact]
    simpa [add_comm] using
      (intervalIntegral.integral_comp_add_right
        (fun r ↦ 1 / Real.sqrt (schwarzschildStaticLapse R_s r)) R_s (a := 0) (b := ε)).symm
  rw [hshift]
  have hrpow_int : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 ε :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hrpow_val : (∫ u in (0 : ℝ)..ε, u ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt ε := by
    rw [integral_rpow (Or.inl (by norm_num))]
    rw [Real.zero_rpow (by norm_num), sub_zero,
      show (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
    ring
  have hcongr_u : ∀ u > (0 : ℝ),
      1 / Real.sqrt (schwarzschildStaticLapse R_s (u + R_s)) =
        Real.sqrt (u + R_s) * u ^ (-(1 / 2 : ℝ)) := by
    intro u hu_pos
    have hur_pos : 0 < u + R_s := by linarith
    have hlap_eq : schwarzschildStaticLapse R_s (u + R_s) = u / (u + R_s) := by
      rw [schwarzschildStaticLapse_def]; field_simp [hur_pos.ne']; ring
    rw [hlap_eq, Real.sqrt_div hu_pos.le, one_div_div, Real.rpow_neg hu_pos.le,
      ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hint_prod : IntervalIntegrable
      (fun u : ℝ ↦ Real.sqrt (u + R_s) * u ^ (-(1 / 2 : ℝ))) volume 0 ε :=
    hrpow_int.continuousOn_mul
      ((Real.continuous_sqrt.comp (continuous_id.add continuous_const)).continuousOn)
  have hint_eq : (∫ u in (0 : ℝ)..ε, 1 / Real.sqrt (schwarzschildStaticLapse R_s (u + R_s))) =
      ∫ u in (0 : ℝ)..ε, Real.sqrt (u + R_s) * u ^ (-(1 / 2 : ℝ)) := by
    rw [intervalIntegral.integral_of_le hε_pos.le, intervalIntegral.integral_of_le hε_pos.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ hcongr_u u hu.1
  rw [hint_eq]
  have hlo : (∫ u in (0 : ℝ)..ε, Real.sqrt R_s * u ^ (-(1 / 2 : ℝ))) ≤
      ∫ u in (0 : ℝ)..ε, Real.sqrt (u + R_s) * u ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_mono_on hε_pos.le (hrpow_int.const_mul _) hint_prod
      fun u hu ↦ ?_
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [hu.1]))
      (Real.rpow_nonneg hu.1 _)
  have hhi : (∫ u in (0 : ℝ)..ε, Real.sqrt (u + R_s) * u ^ (-(1 / 2 : ℝ))) ≤
      ∫ u in (0 : ℝ)..ε, Real.sqrt (R_s + ε) * u ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_mono_on hε_pos.le hint_prod (hrpow_int.const_mul _)
      fun u hu ↦ ?_
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [hu.2]))
      (Real.rpow_nonneg hu.1 _)
  rw [intervalIntegral.integral_const_mul, hrpow_val] at hlo hhi
  constructor
  · calc 2 * Real.sqrt (R_s * ε) = Real.sqrt R_s * (2 * Real.sqrt ε) := by
          rw [Real.sqrt_mul hRs.le]; ring
      _ ≤ ∫ u in (0 : ℝ)..ε, Real.sqrt (u + R_s) * u ^ (-(1 / 2 : ℝ)) := hlo
  · calc (∫ u in (0 : ℝ)..ε, Real.sqrt (u + R_s) * u ^ (-(1 / 2 : ℝ)))
        ≤ Real.sqrt (R_s + ε) * (2 * Real.sqrt ε) := hhi
      _ = 2 * Real.sqrt ((R_s + ε) * ε) := by
          rw [Real.sqrt_mul (by positivity)]; ring

/-- Near-horizon asymptotic equivalence `schwarzschildProperDistExact R_s ε / (2 * √(R_s * ε)) → 1`
as `ε → 0⁺`. -/
theorem tendsto_schwarzschildProperDistExact_ratio {R_s : ℝ} (hRs : 0 < R_s) :
    Tendsto (fun ε ↦ schwarzschildProperDistExact R_s ε / (2 * Real.sqrt (R_s * ε)))
      (𝓝[>] 0) (𝓝 1) := by
  have htop : Tendsto (fun ε : ℝ ↦ Real.sqrt (1 + ε / R_s)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ Real.sqrt (1 + ε / R_s)) 0 :=
      Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.add (continuousAt_id.div_const R_s))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hden : 0 < 2 * Real.sqrt (R_s * ε) := by positivity
    exact (one_le_div hden).mpr (schwarzschildProperDistExact_bounds hRs hε.le).1
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hden : 0 < 2 * Real.sqrt (R_s * ε) := by positivity
    rw [div_le_iff₀ hden]
    calc schwarzschildProperDistExact R_s ε
        ≤ 2 * Real.sqrt ((R_s + ε) * ε) := (schwarzschildProperDistExact_bounds hRs hε.le).2
      _ = 2 * Real.sqrt ((1 + ε / R_s) * (R_s * ε)) := by
          congr 2; field_simp [hRs.ne']
      _ = Real.sqrt (1 + ε / R_s) * (2 * Real.sqrt (R_s * ε)) := by
          rw [Real.sqrt_mul (by positivity)]; ring

/-- First-principles derivation of the near-horizon Schwarzschild redshift formula
`χ(R) ≃ R / (2 * R_s)` (`main.tex:132–135`): the ratio of the exact Killing redshift
`schwarzschildKillingRedshift R_s (R_s + ε)` to `schwarzschildProperDistExact R_s ε / (2 * R_s)`
converges to `1` as `ε → 0⁺`. -/
theorem tendsto_schwarzschildKillingRedshift_nearHorizon {R_s : ℝ} (hRs : 0 < R_s) :
    Tendsto
      (fun ε ↦ schwarzschildKillingRedshift R_s (R_s + ε) /
        (schwarzschildProperDistExact R_s ε / (2 * R_s)))
      (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun ε : ℝ ↦ Real.sqrt (R_s / (R_s + ε))) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ Real.sqrt (R_s / (R_s + ε))) 0 :=
      Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by positivity))
    simpa [div_self hRs.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 := (tendsto_schwarzschildProperDistExact_ratio hRs).inv₀ one_ne_zero
  have hprod : Tendsto
      (fun ε : ℝ ↦ Real.sqrt (R_s / (R_s + ε)) *
        (schwarzschildProperDistExact R_s ε / (2 * Real.sqrt (R_s * ε)))⁻¹)
      (𝓝[>] 0) (𝓝 1) := by
    simpa using h1.mul h2
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hrpos : 0 < R_s + ε := by linarith
  have hlap : schwarzschildStaticLapse R_s (R_s + ε) = ε / (R_s + ε) := by
    rw [schwarzschildStaticLapse_def]; field_simp [hrpos.ne']; ring
  have hred : schwarzschildKillingRedshift R_s (R_s + ε) =
      Real.sqrt (R_s / (R_s + ε)) * (2 * Real.sqrt (R_s * ε) / (2 * R_s)) := by
    rw [schwarzschildKillingRedshift, hlap]
    have hmul_sq : R_s / (R_s + ε) * (R_s * ε) = R_s ^ 2 * (ε / (R_s + ε)) := by
      field_simp [hrpos.ne']
    calc Real.sqrt (ε / (R_s + ε))
        = Real.sqrt (R_s ^ 2 * (ε / (R_s + ε))) / R_s := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hRs.le, mul_div_cancel_left₀ _ hRs.ne']
      _ = Real.sqrt (R_s / (R_s + ε) * (R_s * ε)) / R_s := by rw [hmul_sq]
      _ = Real.sqrt (R_s / (R_s + ε)) * (2 * Real.sqrt (R_s * ε) / (2 * R_s)) := by
            rw [Real.sqrt_mul (by positivity)]; field_simp [hRs.ne']
  rw [hred]
  have hp_pos : 0 < schwarzschildProperDistExact R_s ε :=
    lt_of_lt_of_le (by positivity) (schwarzschildProperDistExact_bounds hRs hε.le).1
  field_simp [hRs.ne', hp_pos.ne']

/-! ### 3. GUP-Deformed ADM Mass, Entropy Derivative Invariance & Bounds (`§2`, Eqs. (4)–(15)) -/

/-- General GUP-deformed ADM mass `M + (β / 2) * f (M_Pl4 / M)` (`\label{eq:madm}`, `Eq. (4)`). -/
def admMassGeneral (M M_Pl4 β : ℝ) (f : ℝ → ℝ) : ℝ := M + (β / 2) * f (M_Pl4 / M)

/-- Unfolding identity for `admMassGeneral`. -/
theorem admMassGeneral_def (M M_Pl4 β : ℝ) (f : ℝ → ℝ) :
    admMassGeneral M M_Pl4 β f = M + (β / 2) * f (M_Pl4 / M) := by rfl

/-- Linear GUP-deformed ADM mass `M + β * M_Pl4 ^ 3 / (2 * M)` corresponding to the linear
representation `f(u) = M_Pl4 ^ 2 * u` (`main.tex:128–129, 146`). -/
def admMassLinear (M M_Pl4 β : ℝ) : ℝ := M + β * M_Pl4 ^ 3 / (2 * M)

/-- Unfolding identity for `admMassLinear`. -/
theorem admMassLinear_def (M M_Pl4 β : ℝ) :
    admMassLinear M M_Pl4 β = M + β * M_Pl4 ^ 3 / (2 * M) := by rfl

/-- `admMassLinear` is the specialization of `admMassGeneral` to the linear response
`f(u) = M_Pl4 ^ 2 * u`. -/
theorem admMassGeneral_linear_eq (M M_Pl4 β : ℝ) :
    admMassGeneral M M_Pl4 β (fun u ↦ M_Pl4 ^ 2 * u) = admMassLinear M M_Pl4 β := by
  rw [admMassGeneral_def, admMassLinear_def]; ring

/-- For `M > 0`, the GUP-corrected ADM mass `admMassLinear M M_Pl4 β` is strictly positive if and
only if `M ^ 2 + β * M_Pl4 ^ 3 / 2 > 0` (`main.tex:150, 190–192`). -/
theorem admMassLinear_pos_iff {M M_Pl4 β : ℝ} (hM : 0 < M) :
    0 < admMassLinear M M_Pl4 β ↔ 0 < M ^ 2 + β * M_Pl4 ^ 3 / 2 := by
  rw [admMassLinear_def, show M + β * M_Pl4 ^ 3 / (2 * M) = (M ^ 2 + β * M_Pl4 ^ 3 / 2) / M by
    field_simp [hM.ne']]
  exact div_pos_iff_of_pos_right hM

/-- Near-horizon Schwarzschild redshift factor `χ(R) = R / (2 * R_s)` (`main.tex:133`). -/
def schwarzschildNearHorizonRedshift (R R_s : ℝ) : ℝ := R / (2 * R_s)

/-- Minimum delivered energy `δM_min = E * χ(R_{s,ADM})` obtained by replacing `M ↦ M_ADM` in the
Schwarzschild radius (`\label{eq:linear_deltaM}`, `Eq. (5)`). -/
def deltaMMin4D (E R M M_Pl4 β : ℝ) : ℝ :=
  E * schwarzschildNearHorizonRedshift R (schwarzschildRadius (admMassLinear M M_Pl4 β) M_Pl4)

/-- First equality in `Eq. (5)`:
`δM_min = E * R * M_Pl4 ^ 2 / (4 * (M + β * M_Pl4 ^ 3 / (2 * M)))`. -/
theorem deltaMMin4D_eq_adm {E R M M_Pl4 β : ℝ} (hMPl : M_Pl4 ≠ 0) :
    deltaMMin4D E R M M_Pl4 β =
      E * R * M_Pl4 ^ 2 / (4 * (M + β * M_Pl4 ^ 3 / (2 * M))) := by
  rw [deltaMMin4D, schwarzschildNearHorizonRedshift, schwarzschildRadius_def, admMassLinear_def]
  field_simp [hMPl]; ring

/-- Rationalized form in `Eq. (5)`: for `M ≠ 0` and `M_Pl4 ≠ 0`,
`δM_min = (E * R * M_Pl4 ^ 2 / 4) * (M / (M ^ 2 + β * M_Pl4 ^ 3 / 2))`. -/
theorem deltaMMin4D_eq_rational {E R M M_Pl4 β : ℝ} (hM : M ≠ 0) (hMPl : M_Pl4 ≠ 0) :
    deltaMMin4D E R M M_Pl4 β =
      (E * R * M_Pl4 ^ 2 / 4) * (M / (M ^ 2 + β * M_Pl4 ^ 3 / 2)) := by
  rw [deltaMMin4D_eq_adm hMPl]
  have hden : 4 * (M + β * M_Pl4 ^ 3 / (2 * M)) = (4 * (M ^ 2 + β * M_Pl4 ^ 3 / 2)) / M := by
    field_simp [hM]
  rw [hden]; field_simp [hM]

/-- Exact GUP-modified Schwarzschild Bekenstein--Hawking entropy
`A / (4 * G_4) = (4 * π / M_Pl4 ^ 2) * M_ADM ^ 2` (`\label{14}`, `Eq. (6)`). -/
def schwarzschildEntropyExact (M M_Pl4 β : ℝ) : ℝ :=
  (4 * Real.pi / M_Pl4 ^ 2) * (admMassLinear M M_Pl4 β) ^ 2

/-- `schwarzschildEntropyExact` equals the holographic area formula `A / (4 * G_4)` applied to the
horizon area `4 * π * R_{s,ADM} ^ 2` with `G_4 = 1 / M_Pl4 ^ 2`. -/
theorem schwarzschildEntropyExact_eq_area {M M_Pl4 β : ℝ} (hMPl : M_Pl4 ≠ 0) :
    holographicAreaBound (1 / M_Pl4 ^ 2)
        (4 * Real.pi * (schwarzschildRadius (admMassLinear M M_Pl4 β) M_Pl4) ^ 2) =
      schwarzschildEntropyExact M M_Pl4 β := by
  rw [holographicAreaBound_def, schwarzschildRadius_def, schwarzschildEntropyExact]
  field_simp [hMPl]; ring

/-- First-order `O(β)` GUP Schwarzschild entropy `4 * π * M ^ 2 / M_Pl4 ^ 2 + 4 * π * β * M_Pl4`
in `Eq. (6)`. -/
def schwarzschildEntropyLinear (M M_Pl4 β : ℝ) : ℝ :=
  4 * Real.pi * M ^ 2 / M_Pl4 ^ 2 + 4 * Real.pi * β * M_Pl4

/-- Exact `O(β²)` remainder identity for `Eq. (6)`:
`S_SCH_exact - S_SCH_linear = π * β ^ 2 * M_Pl4 ^ 4 / M ^ 2`. -/
theorem schwarzschildEntropyExact_sub_linear {M M_Pl4 β : ℝ} (hM : M ≠ 0) (hMPl : M_Pl4 ≠ 0) :
    schwarzschildEntropyExact M M_Pl4 β - schwarzschildEntropyLinear M M_Pl4 β =
      Real.pi * β ^ 2 * M_Pl4 ^ 4 / M ^ 2 := by
  rw [schwarzschildEntropyExact, admMassLinear_def, schwarzschildEntropyLinear]
  field_simp [hM, hMPl]; ring

/-- The truncation remainder in `Eq. (6)` is `O(β²)` as `β → 0`. -/
theorem isBigO_schwarzschildEntropyExact_sub_linear {M M_Pl4 : ℝ} (hM : M ≠ 0) (hMPl : M_Pl4 ≠ 0) :
    (fun β ↦ schwarzschildEntropyExact M M_Pl4 β - schwarzschildEntropyLinear M M_Pl4 β) =O[𝓝 0]
      (fun β ↦ β ^ 2) := by
  have heq : (fun β ↦ schwarzschildEntropyExact M M_Pl4 β - schwarzschildEntropyLinear M M_Pl4 β) =
      fun β ↦ (Real.pi * M_Pl4 ^ 4 / M ^ 2) * β ^ 2 := by
    ext β; rw [schwarzschildEntropyExact_sub_linear hM hMPl]; ring
  rw [heq]
  exact (isBigO_refl (fun β : ℝ ↦ β ^ 2) (𝓝 0)).const_mul_left _

/-- Exact mass derivative `dS_SCH / dM = 8 * π * M / M_Pl4 ^ 2` of the `O(β)` Schwarzschild entropy
(`\label{eq:linear_entropy_derivative}`, `Eq. (7)`). -/
theorem hasDerivAt_schwarzschildEntropyLinear (M M_Pl4 β : ℝ) :
    HasDerivAt (fun M' ↦ schwarzschildEntropyLinear M' M_Pl4 β)
      (8 * Real.pi * M / M_Pl4 ^ 2) M := by
  unfold schwarzschildEntropyLinear
  have h1 : HasDerivAt (fun M' : ℝ ↦ 4 * Real.pi * M' ^ 2 / M_Pl4 ^ 2)
      (8 * Real.pi * M / M_Pl4 ^ 2) M := by
    convert (((hasDerivAt_pow 2 M).const_mul (4 * Real.pi)).div_const (M_Pl4 ^ 2)) using 1
    ring
  simpa using h1.add_const (4 * Real.pi * β * M_Pl4)

/-- Invariance of `dS_SCH / dM` with respect to the GUP parameter `β`: the derivative equals the
unmodified (`β = 0`) Schwarzschild value `8 * π * M / M_Pl4 ^ 2` (`main.tex:161–167`). -/
theorem deriv_schwarzschildEntropyLinear_invariant (M M_Pl4 β : ℝ) :
    deriv (fun M' ↦ schwarzschildEntropyLinear M' M_Pl4 β) M =
      deriv (fun M' ↦ schwarzschildEntropyLinear M' M_Pl4 0) M := by
  rw [(hasDerivAt_schwarzschildEntropyLinear M M_Pl4 β).deriv,
    (hasDerivAt_schwarzschildEntropyLinear M M_Pl4 0).deriv]

/-- Dimensionless GUP mass prefactor `h(M, β) = M ^ 2 / (M ^ 2 + β * M_Pl4 ^ 3 / 2)`
(`main.tex:207`). -/
def gupPrefactor4D (M M_Pl4 β : ℝ) : ℝ := M ^ 2 / (M ^ 2 + β * M_Pl4 ^ 3 / 2)

/-- Unfolding identity for `gupPrefactor4D`. -/
theorem gupPrefactor4D_def (M M_Pl4 β : ℝ) :
    gupPrefactor4D M M_Pl4 β = M ^ 2 / (M ^ 2 + β * M_Pl4 ^ 3 / 2) := by rfl

/-- At `β = 0` and `M ≠ 0`, the GUP prefactor `h(M, 0)` equals `1`. -/
@[simp]
theorem gupPrefactor4D_zero_beta {M : ℝ} (hM : M ≠ 0) (M_Pl4 : ℝ) :
    gupPrefactor4D M M_Pl4 0 = 1 := by
  rw [gupPrefactor4D_def]; simp [div_self (pow_ne_zero 2 hM)]

/-- Minimum Schwarzschild entropy increase `ΔS_SCH_min = (dS_SCH / dM) * δM_min`
(`main.tex:168–172`). -/
def deltaSSchMin4D (E R M M_Pl4 β : ℝ) : ℝ :=
  deriv (fun M' ↦ schwarzschildEntropyLinear M' M_Pl4 β) M * deltaMMin4D E R M M_Pl4 β

/-- Exact evaluation `ΔS_SCH_min = 2 * π * E * R * h(M, β)` (`main.tex:174–185`). -/
theorem deltaSSchMin4D_eq {E R M M_Pl4 β : ℝ} (hM : M ≠ 0) (hMPl : M_Pl4 ≠ 0) :
    deltaSSchMin4D E R M M_Pl4 β = 2 * Real.pi * E * R * gupPrefactor4D M M_Pl4 β := by
  rw [deltaSSchMin4D, (hasDerivAt_schwarzschildEntropyLinear M M_Pl4 β).deriv,
    deltaMMin4D_eq_rational hM hMPl, gupPrefactor4D_def]
  field_simp [hMPl]; ring

/-- Generalized Second Law entropy bound for fixed black-hole mass `M`
(`\label{eq:linear_mass_bound}`, `Eq. (8)`). -/
theorem gup4D_mass_bound_of_gsl {S_GUP E R M M_Pl4 β : ℝ} (hM : M ≠ 0) (hMPl : M_Pl4 ≠ 0)
    (hgsl : S_GUP ≤ deltaSSchMin4D E R M M_Pl4 β) :
    S_GUP ≤ 2 * Real.pi * E * R * gupPrefactor4D M M_Pl4 β := by
  rwa [deltaSSchMin4D_eq hM hMPl] at hgsl

/-- For `β > 0`, `M > 0`, and `M_Pl4 > 0`, the prefactor satisfies `0 < h(M, β) < 1`, tightening
the classical Bekenstein bound (`main.tex:193, 239`). -/
theorem gupPrefactor4D_lt_one_of_pos {M M_Pl4 β : ℝ} (hM : 0 < M) (hMPl : 0 < M_Pl4)
    (hβ : 0 < β) :
    0 < gupPrefactor4D M M_Pl4 β ∧ gupPrefactor4D M M_Pl4 β < 1 := by
  rw [gupPrefactor4D_def]
  have hterm : 0 < β * M_Pl4 ^ 3 / 2 := by positivity
  have hden : 0 < M ^ 2 + β * M_Pl4 ^ 3 / 2 := by positivity
  exact ⟨div_pos (sq_pos_of_pos hM) hden, (div_lt_one hden).mpr (by linarith)⟩

/-- For `β < 0`, `M_Pl4 > 0`, and positive effective ADM denominator
`M ^ 2 + β * M_Pl4 ^ 3 / 2 > 0`, the prefactor satisfies `1 < h(M, β)`, relaxing the classical
Bekenstein bound (`main.tex:194, 209`). -/
theorem one_lt_gupPrefactor4D_of_neg {M M_Pl4 β : ℝ} (hMPl : 0 < M_Pl4) (hβ : β < 0)
    (hden : 0 < M ^ 2 + β * M_Pl4 ^ 3 / 2) :
    1 < gupPrefactor4D M M_Pl4 β := by
  rw [gupPrefactor4D_def, one_lt_div hden]
  have hterm : β * M_Pl4 ^ 3 / 2 < 0 := by
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hβ (pow_pos hMPl 3)) two_pos
  linarith

/-! ### 4. Elimination and Infimum Optimization over Black-Hole Mass (`§2`, Eqs. (9)–(15)) -/

/-- Minimal auxiliary black-hole mass `M_R = R * M_Pl4 ^ 2 / 2` corresponding to the horizon-size
condition `R ≤ R_s` (`main.tex:201`). -/
def horizonMinMass4D (R M_Pl4 : ℝ) : ℝ := R * M_Pl4 ^ 2 / 2

/-- Unfolding identity for `horizonMinMass4D`. -/
theorem horizonMinMass4D_def (R M_Pl4 : ℝ) :
    horizonMinMass4D R M_Pl4 = R * M_Pl4 ^ 2 / 2 := by rfl

/-- Equivalence between `R ≤ R_s = 2 * M / M_Pl4 ^ 2` and `M_R ≤ M` (`main.tex:197–202`). -/
theorem le_schwarzschildRadius_iff {R M M_Pl4 : ℝ} (hMPl : 0 < M_Pl4) :
    R ≤ schwarzschildRadius M M_Pl4 ↔ horizonMinMass4D R M_Pl4 ≤ M := by
  rw [schwarzschildRadius_def, horizonMinMass4D_def, le_div_iff₀ (pow_pos hMPl 2)]
  constructor <;> intro h <;> linarith

/-- Evaluating `h(M_R, β)` yields `1 / (1 + 2 * β / (R ^ 2 * M_Pl4))` (`Eq. (10)`). -/
theorem gupPrefactor4D_horizonMinMass4D {R M_Pl4 β : ℝ} (hR : R ≠ 0) (hMPl : M_Pl4 ≠ 0) :
    gupPrefactor4D (horizonMinMass4D R M_Pl4) M_Pl4 β =
      1 / (1 + 2 * β / (R ^ 2 * M_Pl4)) := by
  rw [gupPrefactor4D_def, horizonMinMass4D_def]
  field_simp [hR, hMPl]

/-- Positivity equivalence at `M = M_R`: for `R > 0` and `M_Pl4 > 0`,
`0 < M_R ^ 2 + β * M_Pl4 ^ 3 / 2 ↔ 0 < 1 + 2 * β / (R ^ 2 * M_Pl4)`. -/
theorem horizonMinMass4D_denom_pos_iff {R M_Pl4 β : ℝ} (hR : 0 < R) (hMPl : 0 < M_Pl4) :
    0 < (horizonMinMass4D R M_Pl4) ^ 2 + β * M_Pl4 ^ 3 / 2 ↔
      0 < 1 + 2 * β / (R ^ 2 * M_Pl4) := by
  have hfac : (horizonMinMass4D R M_Pl4) ^ 2 + β * M_Pl4 ^ 3 / 2 =
      (R ^ 2 * M_Pl4 ^ 4 / 4) * (1 + 2 * β / (R ^ 2 * M_Pl4)) := by
    rw [horizonMinMass4D_def]; field_simp [hR.ne', hMPl.ne']; ring
  rw [hfac]
  exact mul_pos_iff_of_pos_left (by positivity)

/-- Universal `(3+1)`-dimensional GUP entropy bound `2 * π * E * R / (1 + 2 * β / (R ^ 2 * M_Pl4))`
after eliminating `M` via `M ≥ M_R` (`Eqs. (10), (13)`). -/
def gupUniversalBound4D (E R M_Pl4 β : ℝ) : ℝ :=
  2 * Real.pi * E * R * (1 / (1 + 2 * β / (R ^ 2 * M_Pl4)))

/-- Unfolding identity for `gupUniversalBound4D`. -/
theorem gupUniversalBound4D_def (E R M_Pl4 β : ℝ) :
    gupUniversalBound4D E R M_Pl4 β =
      2 * Real.pi * E * R * (1 / (1 + 2 * β / (R ^ 2 * M_Pl4))) := by rfl

/-- For `β < 0` and `M_Pl4 > 0`, `M ↦ h(M, β)` is strictly decreasing on the ADM-positive domain
`{M | 0 ≤ M ∧ 0 < M ^ 2 + β * M_Pl4 ^ 3 / 2}` (`main.tex:209–212`). -/
theorem strictAntiOn_gupPrefactor4D_of_neg {M_Pl4 β : ℝ} (hMPl : 0 < M_Pl4) (hβ : β < 0) :
    StrictAntiOn (fun M ↦ gupPrefactor4D M M_Pl4 β)
      {M : ℝ | 0 ≤ M ∧ 0 < M ^ 2 + β * M_Pl4 ^ 3 / 2} := by
  intro M₁ hM₁ M₂ hM₂ hlt
  dsimp only
  rw [gupPrefactor4D_def, gupPrefactor4D_def, div_lt_div_iff₀ hM₂.2 hM₁.2]
  have hsq : M₁ ^ 2 < M₂ ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg hM₁.1, abs_of_nonneg hM₂.1]; exact hlt)
  have hterm : β * M_Pl4 ^ 3 / 2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hβ (pow_pos hMPl 3)) two_pos
  nlinarith

/-- Universal `(3+1)`-dimensional GUP bound for `β < 0` (`Eqs. (9)–(10)`): any matter entropy
bounded by `2 * π * E * R * h(M, β)` at a black-hole mass `M ≥ M_R` (with positive ADM mass at
`M_R`) satisfies `S_matter ≤ gupUniversalBound4D E R M_Pl4 β`. -/
theorem gup4D_universal_bound_of_neg {S_matter E R M M_Pl4 β : ℝ}
    (hE : 0 ≤ E) (hR : 0 < R) (hMPl : 0 < M_Pl4) (hβ : β < 0)
    (hpos : 0 < 1 + 2 * β / (R ^ 2 * M_Pl4))
    (hMR : horizonMinMass4D R M_Pl4 ≤ M)
    (hbound : S_matter ≤ 2 * Real.pi * E * R * gupPrefactor4D M M_Pl4 β) :
    S_matter ≤ gupUniversalBound4D E R M_Pl4 β := by
  have hMR_pos : 0 < horizonMinMass4D R M_Pl4 := by rw [horizonMinMass4D_def]; positivity
  have hden_MR : 0 < (horizonMinMass4D R M_Pl4) ^ 2 + β * M_Pl4 ^ 3 / 2 :=
    (horizonMinMass4D_denom_pos_iff hR hMPl).mpr hpos
  have hsq_le : (horizonMinMass4D R M_Pl4) ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ hMR_pos.le hMR 2
  have hden_M : 0 < M ^ 2 + β * M_Pl4 ^ 3 / 2 := by linarith
  have hle_h : gupPrefactor4D M M_Pl4 β ≤ gupPrefactor4D (horizonMinMass4D R M_Pl4) M_Pl4 β :=
    (strictAntiOn_gupPrefactor4D_of_neg hMPl hβ).antitoneOn
      ⟨hMR_pos.le, hden_MR⟩ ⟨hMR_pos.le.trans hMR, hden_M⟩ hMR
  calc S_matter
      ≤ 2 * Real.pi * E * R * gupPrefactor4D M M_Pl4 β := hbound
    _ ≤ 2 * Real.pi * E * R * gupPrefactor4D (horizonMinMass4D R M_Pl4) M_Pl4 β :=
        mul_le_mul_of_nonneg_left hle_h (by positivity)
    _ = gupUniversalBound4D E R M_Pl4 β := by
        rw [gupPrefactor4D_horizonMinMass4D hR.ne' hMPl.ne', gupUniversalBound4D_def]

/-- For `β > 0` and `M_Pl4 > 0`, `M ↦ h(M, β)` is strictly increasing on `[0, ∞)`
(`main.tex:239, 253`). -/
theorem strictMonoOn_gupPrefactor4D_of_pos {M_Pl4 β : ℝ} (hMPl : 0 < M_Pl4) (hβ : 0 < β) :
    StrictMonoOn (fun M ↦ gupPrefactor4D M M_Pl4 β) (Set.Ici 0) := by
  intro M₁ hM₁ M₂ hM₂ hlt
  dsimp only
  have hterm : 0 < β * M_Pl4 ^ 3 / 2 := by positivity
  have hden₁ : 0 < M₁ ^ 2 + β * M_Pl4 ^ 3 / 2 := by nlinarith [sq_nonneg M₁]
  have hden₂ : 0 < M₂ ^ 2 + β * M_Pl4 ^ 3 / 2 := by nlinarith [sq_nonneg M₂]
  rw [gupPrefactor4D_def, gupPrefactor4D_def, div_lt_div_iff₀ hden₁ hden₂]
  have hsq : M₁ ^ 2 < M₂ ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg hM₁, abs_of_nonneg hM₂]; exact hlt)
  nlinarith

/-- For `β > 0`, the infimum in `Eq. (12)` over `M ≥ M_R` is attained at `M = M_R` and equals
`gupUniversalBound4D E R M_Pl4 β` (`Eqs. (12)–(13)`). -/
theorem isLeast_gup4D_bound_of_pos {E R M_Pl4 β : ℝ} (hE : 0 ≤ E) (hR : 0 < R)
    (hMPl : 0 < M_Pl4) (hβ : 0 < β) :
    IsLeast ((fun M ↦ 2 * Real.pi * E * R * gupPrefactor4D M M_Pl4 β) ''
      Set.Ici (horizonMinMass4D R M_Pl4))
      (gupUniversalBound4D E R M_Pl4 β) := by
  have hMR_pos : 0 < horizonMinMass4D R M_Pl4 := by rw [horizonMinMass4D_def]; positivity
  refine ⟨⟨horizonMinMass4D R M_Pl4, Set.mem_Ici.mpr le_rfl, ?_⟩, ?_⟩
  · dsimp only
    rw [gupPrefactor4D_horizonMinMass4D hR.ne' hMPl.ne', gupUniversalBound4D_def]
  · rintro _ ⟨M, hM, rfl⟩
    dsimp only
    have hle_h : gupPrefactor4D (horizonMinMass4D R M_Pl4) M_Pl4 β ≤ gupPrefactor4D M M_Pl4 β :=
      (strictMonoOn_gupPrefactor4D_of_pos hMPl hβ).monotoneOn
        hMR_pos.le (hMR_pos.le.trans hM) hM
    rw [gupUniversalBound4D_def, ← gupPrefactor4D_horizonMinMass4D hR.ne' hMPl.ne']
    exact mul_le_mul_of_nonneg_left hle_h (by positivity)

/-- `sInf` evaluation of the infimum in `Eqs. (12)–(13)` for `β > 0`. -/
theorem sInf_gup4D_bound_of_pos {E R M_Pl4 β : ℝ} (hE : 0 ≤ E) (hR : 0 < R)
    (hMPl : 0 < M_Pl4) (hβ : 0 < β) :
    sInf ((fun M ↦ 2 * Real.pi * E * R * gupPrefactor4D M M_Pl4 β) ''
      Set.Ici (horizonMinMass4D R M_Pl4)) =
      gupUniversalBound4D E R M_Pl4 β :=
  (isLeast_gup4D_bound_of_pos hE hR hMPl hβ).csInf_eq

/-- Universal `(3+1)`-dimensional GUP bound for `β > 0` (`Eqs. (12)–(13)`): if
`S_matter ≤ 2 * π * E * R * h(M, β)` holds for every admissible black-hole mass `M ≥ M_R`, then
`S_matter` is bounded by the infimum `sInf` and hence by `gupUniversalBound4D E R M_Pl4 β`. -/
theorem gup4D_universal_bound_of_pos {S_matter E R M_Pl4 β : ℝ}
    (hE : 0 ≤ E) (hR : 0 < R) (hMPl : 0 < M_Pl4) (hβ : 0 < β)
    (hforall : ∀ M ≥ horizonMinMass4D R M_Pl4,
      S_matter ≤ 2 * Real.pi * E * R * gupPrefactor4D M M_Pl4 β) :
    S_matter ≤ sInf ((fun M ↦ 2 * Real.pi * E * R * gupPrefactor4D M M_Pl4 β) ''
        Set.Ici (horizonMinMass4D R M_Pl4)) ∧
      S_matter ≤ gupUniversalBound4D E R M_Pl4 β := by
  have hleast := isLeast_gup4D_bound_of_pos hE hR hMPl hβ
  have hle_inf : S_matter ≤ sInf ((fun M ↦ 2 * Real.pi * E * R * gupPrefactor4D M M_Pl4 β) ''
      Set.Ici (horizonMinMass4D R M_Pl4)) := by
    refine le_csInf ⟨_, ⟨horizonMinMass4D R M_Pl4, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨M, hM, rfl⟩
    exact hforall M hM
  exact ⟨hle_inf, hleast.csInf_eq ▸ hle_inf⟩

/-- First-order perturbative Taylor form `2 * π * E * R * (1 - 2 * β / (R ^ 2 * M_Pl4))` of the
universal `(3+1)`-dimensional GUP bound (`Eqs. (11), (14)`). -/
def gupLinearizedBound4D (E R M_Pl4 β : ℝ) : ℝ :=
  2 * Real.pi * E * R * (1 - 2 * β / (R ^ 2 * M_Pl4))

/-- Unfolding identity for `gupLinearizedBound4D`. -/
theorem gupLinearizedBound4D_def (E R M_Pl4 β : ℝ) :
    gupLinearizedBound4D E R M_Pl4 β =
      2 * Real.pi * E * R * (1 - 2 * β / (R ^ 2 * M_Pl4)) := by rfl

/-- Exact first derivative of `β ↦ gupUniversalBound4D E R M_Pl4 β` at `β = 0`, matching the
linearized Taylor bound `gupLinearizedBound4D` (`Eqs. (11), (14)`). -/
theorem hasDerivAt_gupUniversalBound4D_zero {E R M_Pl4 : ℝ} (hR : R ≠ 0) (hMPl : M_Pl4 ≠ 0) :
    HasDerivAt (fun β ↦ gupUniversalBound4D E R M_Pl4 β)
      (-4 * Real.pi * E / (R * M_Pl4)) 0 ∧
      ∀ β : ℝ, gupUniversalBound4D E R M_Pl4 0 + (-4 * Real.pi * E / (R * M_Pl4)) * β =
        gupLinearizedBound4D E R M_Pl4 β := by
  constructor
  · unfold gupUniversalBound4D
    have hinner : HasDerivAt (fun β : ℝ ↦ 1 + 2 * β / (R ^ 2 * M_Pl4))
        (2 / (R ^ 2 * M_Pl4)) 0 := by
      have h1 : HasDerivAt (fun β : ℝ ↦ 2 * β / (R ^ 2 * M_Pl4)) (2 / (R ^ 2 * M_Pl4)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).div_const (R ^ 2 * M_Pl4)
      simpa using h1.const_add 1
    have hdiv : HasDerivAt (fun β : ℝ ↦ (1 : ℝ) / (1 + 2 * β / (R ^ 2 * M_Pl4)))
        (-(2 / (R ^ 2 * M_Pl4))) 0 := by
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hinner (by norm_num) using 1
      ring
    convert hdiv.const_mul (2 * Real.pi * E * R) using 1
    field_simp [hR, hMPl]; ring
  · intro β
    rw [gupUniversalBound4D_def, gupLinearizedBound4D_def]
    simp only [mul_zero, zero_div, add_zero, div_one, mul_one]
    field_simp [hR, hMPl]; ring

/-- Exact quadratic remainder identity between `gupUniversalBound4D` and `gupLinearizedBound4D`. -/
theorem gupUniversalBound4D_sub_linearized {E R M_Pl4 β : ℝ}
    (hden : 1 + 2 * β / (R ^ 2 * M_Pl4) ≠ 0) :
    gupUniversalBound4D E R M_Pl4 β - gupLinearizedBound4D E R M_Pl4 β =
      2 * Real.pi * E * R * ((2 * β / (R ^ 2 * M_Pl4)) ^ 2 / (1 + 2 * β / (R ^ 2 * M_Pl4))) := by
  rw [gupUniversalBound4D_def, gupLinearizedBound4D_def]
  set x := 2 * β / (R ^ 2 * M_Pl4)
  field_simp [hden]; ring

/-- The difference `gupUniversalBound4D - gupLinearizedBound4D` is `O(β²)` as `β → 0`. -/
theorem isBigO_gupUniversalBound4D_sub_linearized {E R M_Pl4 : ℝ}
    (hR : 0 < R) (hMPl : 0 < M_Pl4) :
    (fun β ↦ gupUniversalBound4D E R M_Pl4 β - gupLinearizedBound4D E R M_Pl4 β) =O[𝓝 0]
      (fun β ↦ β ^ 2) := by
  set c : ℝ := 2 / (R ^ 2 * M_Pl4)
  set K : ℝ := 2 * Real.pi * E * R
  have hc_pos : 0 < c := by positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨|K| * (2 * c ^ 2), ?_⟩
  have hmem : Set.Ioo (-(1 / (2 * c))) (1 / (2 * c)) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by linarith [one_div_pos.mpr (mul_pos two_pos hc_pos)])
      (one_div_pos.mpr (mul_pos two_pos hc_pos))
  filter_upwards [hmem] with β hβ
  have hβ_abs : |β| < 1 / (2 * c) := abs_lt.mpr hβ
  have hx_lt : |c * β| < 1 / 2 := by
    rw [abs_mul, abs_of_pos hc_pos]
    calc c * |β| < c * (1 / (2 * c)) := mul_lt_mul_of_pos_left hβ_abs hc_pos
      _ = 1 / 2 := by field_simp [hc_pos.ne']
  have hden_ge : 1 / 2 ≤ 1 + 2 * β / (R ^ 2 * M_Pl4) := by
    have hcx : c * β = 2 * β / (R ^ 2 * M_Pl4) := by dsimp [c]; ring
    linarith [(abs_lt.mp hx_lt).1]
  have hden_pos : 0 < 1 + 2 * β / (R ^ 2 * M_Pl4) := by linarith
  rw [gupUniversalBound4D_sub_linearized hden_pos.ne']
  have hcx : 2 * β / (R ^ 2 * M_Pl4) = c * β := by dsimp [c]; ring
  change ‖K * ((2 * β / (R ^ 2 * M_Pl4)) ^ 2 / (1 + 2 * β / (R ^ 2 * M_Pl4)))‖ ≤
    |K| * (2 * c ^ 2) * ‖β ^ 2‖
  rw [hcx] at hden_pos ⊢
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_nonneg (sq_nonneg (c * β)), abs_of_pos hden_pos, abs_of_nonneg (sq_nonneg β), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg K)
  rw [div_le_iff₀ hden_pos]
  nlinarith [sq_nonneg β, sq_nonneg c]

/-- Sign dichotomy for `gupLinearizedBound4D` (`main.tex:234–237, 261–265`): for `E > 0`, `R > 0`,
and `M_Pl4 > 0`, negative `β < 0` yields a positive correction exceeding `bekensteinBound E R`,
while positive `β > 0` yields a negative correction strictly below `bekensteinBound E R`. -/
theorem gupLinearizedBound4D_sign_dichotomy {E R M_Pl4 β : ℝ}
    (hE : 0 < E) (hR : 0 < R) (hMPl : 0 < M_Pl4) :
    (β < 0 → bekensteinBound E R < gupLinearizedBound4D E R M_Pl4 β) ∧
      (0 < β → gupLinearizedBound4D E R M_Pl4 β < bekensteinBound E R) := by
  have hER : 0 < 2 * Real.pi * E * R := by positivity
  have hden : 0 < R ^ 2 * M_Pl4 := by positivity
  constructor
  · intro hβ
    rw [bekensteinBound_def, gupLinearizedBound4D_def]
    have hq : 2 * β / (R ^ 2 * M_Pl4) < 0 := div_neg_of_neg_of_pos (by linarith) hden
    nlinarith
  · intro hβ
    rw [bekensteinBound_def, gupLinearizedBound4D_def]
    have hq : 0 < 2 * β / (R ^ 2 * M_Pl4) := div_pos (by linarith) hden
    nlinarith

/-- Buoninfante et al.'s de-Broglie/thermodynamic generalized Bekenstein bound
`2 * π * E * R * (1 + l_P ^ 2 * |β| / (8 * R ^ 2))` (`\label{15}`, `Eq. (15)`). -/
def buoninfanteBound (E R l_P β : ℝ) : ℝ :=
  2 * Real.pi * E * R * (1 + l_P ^ 2 * |β| / (8 * R ^ 2))

/-- For `β < 0`, `R ≠ 0`, `l_P ≠ 0`, and `M_Pl4 ≠ 0`, the GUP entropy deviation
`gupLinearizedBound4D E R M_Pl4 β - bekensteinBound E R` shares the exact `R ^ (-2)` relative
scaling of Buoninfante et al.'s bound (`Eq. (15)`) with constant ratio `16 / (l_P ^ 2 * M_Pl4)`
(`main.tex:275–277`). -/
theorem gupLinearizedBound4D_deviation_eq_buoninfante_mul {E R M_Pl4 l_P β : ℝ}
    (hR : R ≠ 0) (hMPl : M_Pl4 ≠ 0) (hl : l_P ≠ 0) (hβ : β < 0) :
    gupLinearizedBound4D E R M_Pl4 β - bekensteinBound E R =
      (16 / (l_P ^ 2 * M_Pl4)) * (buoninfanteBound E R l_P β - bekensteinBound E R) := by
  rw [gupLinearizedBound4D_def, buoninfanteBound, bekensteinBound_def, abs_of_neg hβ]
  field_simp [hR, hMPl, hl]; ring

end Papers.arxiv_2607_04905

end
