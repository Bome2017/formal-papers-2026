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
public import Papers.arxiv_2608_15837.SchemeDefs
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic

/-!
# Semi-Implicit Sub-system Steps, Derivations, and Flux-Form Conservation (§3.2, §3.8)

Algebraic sub-system derivations and fully discrete 2D step updates for the semi-implicit IMEX
finite-volume ideal MHD scheme (`arXiv:2608.15837`):

1. **Magnetic sub-system algebraic substitution** (`§3.2.1`, `equ:discreteofB` → `equ:mag-sub`,
   lines 1158–1215): `MagneticMomentumCoupling`, provisional magnetic predictors `magStarX`,
   `magStarY`, `magStarZ`, repaired substitution theorems `magneticSub_Bx_eq`,
   `magneticSub_By_eq`, `magneticSub_Bz_eq`, and concrete Case-1 counterexamples
   `equ_mag_sub_sign_counterexample` (lines 1197, 1199 inner minus sign),
   `equ_mag_sub_line1194_counterexample` (line 1194 swapped time-level superscripts), and
   `equ_mag_sub_line1198_counterexample` (line 1198 sign error).
2. **Pressure wave equation derivation and two-stage solve** (`§3.2.2`, lines 1234–1339):
   `auxiliaryPressureEnergy` (`eq:pstar`), `IsPressureEnergyBalance` (`eq:energy_discrete`),
   `IsMomentumPressureUpdate` (`equ:finalrhou`, `eq:momentum2`), `IsPressureWaveEq` (`eq:wave`,
   `eq:pressurefirst`, `eq:pressuresecond`), `pressure_intermediate_of_energy_discrete`,
   `pressure_wave_of_intermediate`, `pressure_wave_of_energy_discrete`, and
   `twoStage_energy_balance_of_pressureSecond`.
3. **Fully discrete 2D Steps 1–7 and flux-form energy conservation** (`§3.8`, `§3.5`, lines
   2385–2573, 1785–1813): conservative interface flux divergences `divFluxX` and `divFluxY` with
   periodic and reflective boundary telescoping (`sum_divFluxX_eq_zero`, `sum_divFluxY_eq_zero`),
   impermeable-wall vanishing of physical MHD energy fluxes, Steps 1–7 definitions (`magKappaX`,
   `magKappaY`, `advectiveDensityStep`, `advectiveMomentumStep`, `advectiveEnergyStep`,
   `magneticMomentumStep`, `magneticEnergyStep`, `pressureRHS`, `IsAugmentedPressureEq`,
   `discreteGradX`, `discreteGradY`, `discreteMomentumUpdateX`, `discreteMomentumUpdateY`,
   `stepInternalEnergy`, `stepTotalEnergy`), flux-form energy equivalence
   `stepTotalEnergy_fluxForm` (`eq:fluxform`), and global discrete energy conservation
   `sum_stepTotalEnergy_eq_sum_initial` (`eq:energy_conservation`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2608_15837`.
-/

public section

namespace Papers.arxiv_2608_15837

/-! ## 1. Magnetic Sub-system Algebraic Substitution (§3.2.1) -/

section MagneticSubsystem

/-- Coupled semi-implicit momentum and magnetic induction equations (`equ:discreteofB`). -/
def MagneticMomentumCoupling {A : Type*} [CommRing A] [Algebra ℝ A]
    (Dx Dy : A →ₗ[ℝ] A) (dt : ℝ) (invRho p0 Bx0 By0 Bz0 muStar mvStar mwStar
      mu1 mv1 mw1 Bx1 By1 Bz1 : A) : Prop :=
  mu1 = muStar -
      dt • Dx (p0 + (1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - Bx0 * Bx1) -
      dt • Dy (-(By0 * Bx1)) ∧
  mv1 = mvStar -
      dt • Dx (-(Bx0 * By1)) -
      dt • Dy (p0 + (1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - By0 * By1) ∧
  mw1 = mwStar - dt • Dx (-(Bx0 * Bz1)) - dt • Dy (-(By0 * Bz1)) ∧
  Bx1 = Bx0 - dt • Dy ((invRho * mv1) * Bx0 - (invRho * mu1) * By0) ∧
  By1 = By0 - dt • Dx ((invRho * mu1) * By0 - (invRho * mv1) * Bx0) ∧
  Bz1 = Bz0 - dt • Dx ((invRho * mu1) * Bz0 - (invRho * mw1) * Bx0) -
      dt • Dy ((invRho * mv1) * Bz0 - (invRho * mw1) * By0)

/-- Definitional unfolding of `MagneticMomentumCoupling`. -/
theorem magneticMomentumCoupling_def {A : Type*} [CommRing A] [Algebra ℝ A]
    (Dx Dy : A →ₗ[ℝ] A) (dt : ℝ) (invRho p0 Bx0 By0 Bz0 muStar mvStar mwStar
      mu1 mv1 mw1 Bx1 By1 Bz1 : A) :
    MagneticMomentumCoupling Dx Dy dt invRho p0 Bx0 By0 Bz0 muStar mvStar mwStar
        mu1 mv1 mw1 Bx1 By1 Bz1 =
      (mu1 = muStar -
          dt • Dx (p0 + (1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - Bx0 * Bx1) -
          dt • Dy (-(By0 * Bx1)) ∧
      mv1 = mvStar -
          dt • Dx (-(Bx0 * By1)) -
          dt • Dy (p0 + (1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - By0 * By1) ∧
      mw1 = mwStar - dt • Dx (-(Bx0 * Bz1)) - dt • Dy (-(By0 * Bz1)) ∧
      Bx1 = Bx0 - dt • Dy ((invRho * mv1) * Bx0 - (invRho * mu1) * By0) ∧
      By1 = By0 - dt • Dx ((invRho * mu1) * By0 - (invRho * mv1) * Bx0) ∧
      Bz1 = Bz0 - dt • Dx ((invRho * mu1) * Bz0 - (invRho * mw1) * Bx0) -
          dt • Dy ((invRho * mv1) * Bz0 - (invRho * mw1) * By0)) := (rfl)

/-- Characterization of `MagneticMomentumCoupling`. -/
@[simp, grind =] theorem magneticMomentumCoupling_iff {A : Type*} [CommRing A] [Algebra ℝ A]
    (Dx Dy : A →ₗ[ℝ] A) (dt : ℝ) (invRho p0 Bx0 By0 Bz0 muStar mvStar mwStar
      mu1 mv1 mw1 Bx1 By1 Bz1 : A) :
    MagneticMomentumCoupling Dx Dy dt invRho p0 Bx0 By0 Bz0 muStar mvStar mwStar
        mu1 mv1 mw1 Bx1 By1 Bz1 ↔
      (mu1 = muStar -
          dt • Dx (p0 + (1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - Bx0 * Bx1) -
          dt • Dy (-(By0 * Bx1)) ∧
      mv1 = mvStar -
          dt • Dx (-(Bx0 * By1)) -
          dt • Dy (p0 + (1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - By0 * By1) ∧
      mw1 = mwStar - dt • Dx (-(Bx0 * Bz1)) - dt • Dy (-(By0 * Bz1)) ∧
      Bx1 = Bx0 - dt • Dy ((invRho * mv1) * Bx0 - (invRho * mu1) * By0) ∧
      By1 = By0 - dt • Dx ((invRho * mu1) * By0 - (invRho * mv1) * Bx0) ∧
      Bz1 = Bz0 - dt • Dx ((invRho * mu1) * Bz0 - (invRho * mw1) * Bx0) -
          dt • Dy ((invRho * mv1) * Bz0 - (invRho * mw1) * By0)) := Iff.rfl

/-- Explicit predictor `B_x^*` entering the linear magnetic sub-system (`equ:mag-sub`). -/
def magStarX {A : Type*} [CommRing A] [Algebra ℝ A] (Dx Dy : A →ₗ[ℝ] A)
    (dt : ℝ) (invRho p0 Bx0 By0 muStar mvStar : A) : A :=
  Bx0 - dt • Dy ((Bx0 * invRho) * (mvStar - dt • Dy p0) -
    (By0 * invRho) * (muStar - dt • Dx p0))

/-- Definitional unfolding of `magStarX`. -/
theorem magStarX_def {A : Type*} [CommRing A] [Algebra ℝ A] (Dx Dy : A →ₗ[ℝ] A)
    (dt : ℝ) (invRho p0 Bx0 By0 muStar mvStar : A) :
    magStarX Dx Dy dt invRho p0 Bx0 By0 muStar mvStar =
      Bx0 - dt • Dy ((Bx0 * invRho) * (mvStar - dt • Dy p0) -
        (By0 * invRho) * (muStar - dt • Dx p0)) := (rfl)

/-- Evaluation formula for `magStarX`. -/
@[simp, grind =] theorem magStarX_apply {A : Type*} [CommRing A] [Algebra ℝ A]
    (Dx Dy : A →ₗ[ℝ] A) (dt : ℝ) (invRho p0 Bx0 By0 muStar mvStar : A) :
    magStarX Dx Dy dt invRho p0 Bx0 By0 muStar mvStar =
      Bx0 - dt • Dy ((Bx0 * invRho) * (mvStar - dt • Dy p0) -
        (By0 * invRho) * (muStar - dt • Dx p0)) := (rfl)

/-- Explicit predictor `B_y^*` entering the linear magnetic sub-system (`equ:mag-sub`). -/
def magStarY {A : Type*} [CommRing A] [Algebra ℝ A] (Dx Dy : A →ₗ[ℝ] A)
    (dt : ℝ) (invRho p0 Bx0 By0 muStar mvStar : A) : A :=
  By0 - dt • Dx ((By0 * invRho) * (muStar - dt • Dx p0) -
    (Bx0 * invRho) * (mvStar - dt • Dy p0))

/-- Definitional unfolding of `magStarY`. -/
theorem magStarY_def {A : Type*} [CommRing A] [Algebra ℝ A] (Dx Dy : A →ₗ[ℝ] A)
    (dt : ℝ) (invRho p0 Bx0 By0 muStar mvStar : A) :
    magStarY Dx Dy dt invRho p0 Bx0 By0 muStar mvStar =
      By0 - dt • Dx ((By0 * invRho) * (muStar - dt • Dx p0) -
        (Bx0 * invRho) * (mvStar - dt • Dy p0)) := (rfl)

/-- Evaluation formula for `magStarY`. -/
@[simp, grind =] theorem magStarY_apply {A : Type*} [CommRing A] [Algebra ℝ A]
    (Dx Dy : A →ₗ[ℝ] A) (dt : ℝ) (invRho p0 Bx0 By0 muStar mvStar : A) :
    magStarY Dx Dy dt invRho p0 Bx0 By0 muStar mvStar =
      By0 - dt • Dx ((By0 * invRho) * (muStar - dt • Dx p0) -
        (Bx0 * invRho) * (mvStar - dt • Dy p0)) := (rfl)

/-- Explicit predictor `B_z^*` entering the linear magnetic sub-system (`equ:mag-sub`). -/
def magStarZ {A : Type*} [CommRing A] [Algebra ℝ A] (Dx Dy : A →ₗ[ℝ] A)
    (dt : ℝ) (invRho p0 Bx0 By0 Bz0 muStar mvStar mwStar : A) : A :=
  Bz0 - dt • Dx ((Bz0 * invRho) * (muStar - dt • Dx p0) - (Bx0 * invRho) * mwStar) -
    dt • Dy ((Bz0 * invRho) * (mvStar - dt • Dy p0) - (By0 * invRho) * mwStar)

/-- Definitional unfolding of `magStarZ`. -/
theorem magStarZ_def {A : Type*} [CommRing A] [Algebra ℝ A] (Dx Dy : A →ₗ[ℝ] A)
    (dt : ℝ) (invRho p0 Bx0 By0 Bz0 muStar mvStar mwStar : A) :
    magStarZ Dx Dy dt invRho p0 Bx0 By0 Bz0 muStar mvStar mwStar =
      Bz0 - dt • Dx ((Bz0 * invRho) * (muStar - dt • Dx p0) - (Bx0 * invRho) * mwStar) -
        dt • Dy ((Bz0 * invRho) * (mvStar - dt • Dy p0) - (By0 * invRho) * mwStar) := (rfl)

/-- Evaluation formula for `magStarZ`. -/
@[simp, grind =] theorem magStarZ_apply {A : Type*} [CommRing A] [Algebra ℝ A]
    (Dx Dy : A →ₗ[ℝ] A) (dt : ℝ) (invRho p0 Bx0 By0 Bz0 muStar mvStar mwStar : A) :
    magStarZ Dx Dy dt invRho p0 Bx0 By0 Bz0 muStar mvStar mwStar =
      Bz0 - dt • Dx ((Bz0 * invRho) * (muStar - dt • Dx p0) - (Bx0 * invRho) * mwStar) -
        dt • Dy ((Bz0 * invRho) * (mvStar - dt • Dy p0) - (By0 * invRho) * mwStar) := (rfl)

private lemma mu1_split {A : Type*} [CommRing A] [Algebra ℝ A] (Dx Dy : A →ₗ[ℝ] A)
    {dt : ℝ} {p0 Bx0 By0 Bz0 muStar mu1 Bx1 By1 Bz1 : A}
    (h : mu1 = muStar -
      dt • Dx (p0 + (1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - Bx0 * Bx1) -
      dt • Dy (-(By0 * Bx1))) :
    mu1 = (muStar - dt • Dx p0) -
      dt • (Dx ((1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - Bx0 * Bx1) -
        Dy (Bx1 * By0)) := by
  have hlin : Dx (p0 + (1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - Bx0 * Bx1) =
      Dx p0 + Dx ((1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - Bx0 * Bx1) := by
    rw [add_sub_assoc, map_add]
  have hy : Dy (-(By0 * Bx1)) = -Dy (Bx1 * By0) := by rw [map_neg, mul_comm By0 Bx1]
  rw [h, hlin, hy, smul_add, smul_neg, smul_sub]
  abel

private lemma mv1_split {A : Type*} [CommRing A] [Algebra ℝ A] (Dx Dy : A →ₗ[ℝ] A)
    {dt : ℝ} {p0 Bx0 By0 Bz0 mvStar mv1 Bx1 By1 Bz1 : A}
    (h : mv1 = mvStar - dt • Dx (-(Bx0 * By1)) -
      dt • Dy (p0 + (1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - By0 * By1)) :
    mv1 = (mvStar - dt • Dy p0) +
      dt • (Dx (Bx0 * By1) -
        Dy ((1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - By0 * By1)) := by
  have hlin : Dy (p0 + (1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - By0 * By1) =
      Dy p0 + Dy ((1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - By0 * By1) := by
    rw [add_sub_assoc, map_add]
  rw [h, map_neg, hlin, smul_neg, smul_add, smul_sub]
  abel

private lemma mw1_split {A : Type*} [CommRing A] [Algebra ℝ A] (Dx Dy : A →ₗ[ℝ] A)
    {dt : ℝ} {Bx0 By0 mwStar mw1 Bz1 : A}
    (h : mw1 = mwStar - dt • Dx (-(Bx0 * Bz1)) - dt • Dy (-(By0 * Bz1))) :
    mw1 = mwStar - dt • (-Dx (Bx0 * Bz1) - Dy (By0 * Bz1)) := by
  rw [h, map_neg, map_neg, smul_sub, smul_neg, smul_neg]
  abel

/-- Repaired `x`-component magnetic sub-system equation (`equ:discreteofB` → `equ:mag-sub`). -/
theorem magneticSub_Bx_eq {A : Type*} [CommRing A] [Algebra ℝ A]
    {Dx Dy : A →ₗ[ℝ] A} {dt : ℝ} {invRho p0 Bx0 By0 Bz0 muStar mvStar mwStar
      mu1 mv1 mw1 Bx1 By1 Bz1 : A}
    (h : MagneticMomentumCoupling Dx Dy dt invRho p0 Bx0 By0 Bz0 muStar mvStar mwStar
      mu1 mv1 mw1 Bx1 By1 Bz1) :
    Bx1 = magStarX Dx Dy dt invRho p0 Bx0 By0 muStar mvStar -
      dt ^ 2 • Dy ((Bx0 * invRho) *
        (Dx (Bx0 * By1) - Dy ((1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - By0 * By1)) +
        (By0 * invRho) *
        (Dx ((1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - Bx0 * Bx1) -
          Dy (Bx1 * By0))) := by
  rcases h with ⟨hmu, hmv, _, hBx, _, _⟩
  rw [mu1_split Dx Dy hmu, mv1_split Dx Dy hmv] at hBx
  set u0 := muStar - dt • Dx p0
  set v0 := mvStar - dt • Dy p0
  set qx := Dx ((1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - Bx0 * Bx1) - Dy (Bx1 * By0)
  set qy := Dx (Bx0 * By1) - Dy ((1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - By0 * By1)
  have hinner : (invRho * (v0 + dt • qy)) * Bx0 - (invRho * (u0 - dt • qx)) * By0 =
      ((Bx0 * invRho) * v0 - (By0 * invRho) * u0) +
        dt • ((Bx0 * invRho) * qy + (By0 * invRho) * qx) := by
    simp only [Algebra.smul_def]
    ring
  rw [hBx, hinner, map_add, map_smul, smul_add, smul_smul, ← sq, magStarX_apply]
  abel

/-- Repaired `y`-component magnetic sub-system equation (`equ:discreteofB` → `equ:mag-sub`),
correcting `B_x^n B_y^{n+1}` to `B_x^{n+1} B_y^n` in the first bracket (`main.tex:1194`). -/
theorem magneticSub_By_eq {A : Type*} [CommRing A] [Algebra ℝ A]
    {Dx Dy : A →ₗ[ℝ] A} {dt : ℝ} {invRho p0 Bx0 By0 Bz0 muStar mvStar mwStar
      mu1 mv1 mw1 Bx1 By1 Bz1 : A}
    (h : MagneticMomentumCoupling Dx Dy dt invRho p0 Bx0 By0 Bz0 muStar mvStar mwStar
      mu1 mv1 mw1 Bx1 By1 Bz1) :
    By1 = magStarY Dx Dy dt invRho p0 Bx0 By0 muStar mvStar -
      dt ^ 2 • Dx ((By0 * invRho) *
        (-Dx ((1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - Bx0 * Bx1) +
          Dy (Bx1 * By0)) +
        (Bx0 * invRho) *
        (-Dx (Bx0 * By1) + Dy ((1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) -
          By0 * By1))) := by
  rcases h with ⟨hmu, hmv, _, _, hBy, _⟩
  rw [mu1_split Dx Dy hmu, mv1_split Dx Dy hmv] at hBy
  set u0 := muStar - dt • Dx p0
  set v0 := mvStar - dt • Dy p0
  set qx := Dx ((1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - Bx0 * Bx1) - Dy (Bx1 * By0)
  set qy := Dx (Bx0 * By1) - Dy ((1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - By0 * By1)
  have hinner : (invRho * (u0 - dt • qx)) * By0 - (invRho * (v0 + dt • qy)) * Bx0 =
      ((By0 * invRho) * u0 - (Bx0 * invRho) * v0) +
        dt • ((By0 * invRho) * (-qx) + (Bx0 * invRho) * (-qy)) := by
    simp only [Algebra.smul_def]
    ring
  have hqx : -qx = -Dx ((1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - Bx0 * Bx1) +
      Dy (Bx1 * By0) := by
    dsimp [qx]; ring
  have hqy : -qy = -Dx (Bx0 * By1) +
      Dy ((1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - By0 * By1) := by
    dsimp [qy]; ring
  nth_rw 1 [hBy]
  rw [hinner, hqx, hqy, map_add, map_smul, smul_add, smul_smul, ← sq, magStarY_apply]
  abel

/-- Repaired `z`-component magnetic sub-system equation (`equ:discreteofB` → `equ:mag-sub`),
correcting `- Dx (- (Bx0 * Bz1))` to `- Dx (Bx0 * Bz1)` (`main.tex:1197, 1199`) and
`- Dx (Bx0 * By1)` to `+ Dx (Bx0 * By1)` (`main.tex:1198`). -/
theorem magneticSub_Bz_eq {A : Type*} [CommRing A] [Algebra ℝ A]
    {Dx Dy : A →ₗ[ℝ] A} {dt : ℝ} {invRho p0 Bx0 By0 Bz0 muStar mvStar mwStar
      mu1 mv1 mw1 Bx1 By1 Bz1 : A}
    (h : MagneticMomentumCoupling Dx Dy dt invRho p0 Bx0 By0 Bz0 muStar mvStar mwStar
      mu1 mv1 mw1 Bx1 By1 Bz1) :
    Bz1 = magStarZ Dx Dy dt invRho p0 Bx0 By0 Bz0 muStar mvStar mwStar -
      dt ^ 2 • Dx ((Bz0 * invRho) *
        (-Dx ((1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - Bx0 * Bx1) +
          Dy (Bx1 * By0)) +
        (Bx0 * invRho) * (-Dx (Bx0 * Bz1) - Dy (By0 * Bz1))) -
      dt ^ 2 • Dy ((Bz0 * invRho) *
        (Dx (Bx0 * By1) - Dy ((1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - By0 * By1)) +
        (By0 * invRho) * (-Dx (Bx0 * Bz1) - Dy (By0 * Bz1))) := by
  rcases h with ⟨hmu, hmv, hmw, _, _, hBz⟩
  rw [mu1_split Dx Dy hmu, mv1_split Dx Dy hmv, mw1_split Dx Dy hmw] at hBz
  set u0 := muStar - dt • Dx p0
  set v0 := mvStar - dt • Dy p0
  set qx := Dx ((1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - Bx0 * Bx1) - Dy (Bx1 * By0)
  set qy := Dx (Bx0 * By1) - Dy ((1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - By0 * By1)
  set qz := -Dx (Bx0 * Bz1) - Dy (By0 * Bz1)
  have hinnerX : (invRho * (u0 - dt • qx)) * Bz0 - (invRho * (mwStar - dt • qz)) * Bx0 =
      ((Bz0 * invRho) * u0 - (Bx0 * invRho) * mwStar) +
        dt • ((Bz0 * invRho) * (-qx) + (Bx0 * invRho) * qz) := by
    simp only [Algebra.smul_def]
    ring
  have hinnerY : (invRho * (v0 + dt • qy)) * Bz0 - (invRho * (mwStar - dt • qz)) * By0 =
      ((Bz0 * invRho) * v0 - (By0 * invRho) * mwStar) +
        dt • ((Bz0 * invRho) * qy + (By0 * invRho) * qz) := by
    simp only [Algebra.smul_def]
    ring
  have hqx : -qx = -Dx ((1 / 2 : ℝ) • (Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1) - Bx0 * Bx1) +
      Dy (Bx1 * By0) := by
    dsimp [qx]; ring
  have hDx : Dx ((Bz0 * invRho) * u0 - (Bx0 * invRho) * mwStar +
      dt • ((Bz0 * invRho) * (-qx) + (Bx0 * invRho) * qz)) =
      Dx ((Bz0 * invRho) * u0 - (Bx0 * invRho) * mwStar) +
      dt • Dx ((Bz0 * invRho) * (-qx) + (Bx0 * invRho) * qz) := by
    rw [map_add, map_smul]
  have hDy : Dy ((Bz0 * invRho) * v0 - (By0 * invRho) * mwStar +
      dt • ((Bz0 * invRho) * qy + (By0 * invRho) * qz)) =
      Dy ((Bz0 * invRho) * v0 - (By0 * invRho) * mwStar) +
      dt • Dy ((Bz0 * invRho) * qy + (By0 * invRho) * qz) := by
    rw [map_add, map_smul]
  nth_rw 1 [hBz]
  rw [hinnerX, hinnerY, hDx, hDy, smul_add, smul_add, smul_smul, smul_smul, ← sq, hqx,
    magStarZ_apply]
  dsimp only [u0, v0, qz]
  abel

/-- Concrete 2D unit-step forward finite-difference operator in `x` on `ℝ × ℝ → ℝ`. -/
def fwdDiffX : (ℝ × ℝ → ℝ) →ₗ[ℝ] (ℝ × ℝ → ℝ) where
  toFun f p := f (p.1 + 1, p.2) - f p
  map_add' f g := by ext p; simp; ring
  map_smul' c f := by ext p; simp; ring

/-- Definitional unfolding of `fwdDiffX`. -/
theorem fwdDiffX_def (f : ℝ × ℝ → ℝ) :
    fwdDiffX f = fun p ↦ f (p.1 + 1, p.2) - f p := (rfl)

/-- Pointwise evaluation of `fwdDiffX`. -/
@[simp, grind =] theorem fwdDiffX_apply (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    fwdDiffX f p = f (p.1 + 1, p.2) - f p := (rfl)

/-- Concrete 2D unit-step forward finite-difference operator in `y` on `ℝ × ℝ → ℝ`. -/
def fwdDiffY : (ℝ × ℝ → ℝ) →ₗ[ℝ] (ℝ × ℝ → ℝ) where
  toFun f p := f (p.1, p.2 + 1) - f p
  map_add' f g := by ext p; simp; ring
  map_smul' c f := by ext p; simp; ring

/-- Definitional unfolding of `fwdDiffY`. -/
theorem fwdDiffY_def (f : ℝ × ℝ → ℝ) :
    fwdDiffY f = fun p ↦ f (p.1, p.2 + 1) - f p := (rfl)

/-- Pointwise evaluation of `fwdDiffY`. -/
@[simp, grind =] theorem fwdDiffY_apply (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    fwdDiffY f p = f (p.1, p.2 + 1) - f p := (rfl)

/-- Case-1 counterexample: on a valid positive-pressure solution to `equ:discreteofB` with
`B_y^{n+1} = 0` (isolating lines 1197 and 1199), the literal `equ:mag-sub` expression
(`main.tex:1196-1199`) for `B_z^{n+1}` fails to equal `Bz1`. -/
theorem equ_mag_sub_sign_counterexample :
    ∃ (p0 Bx0 By0 Bz0 muStar mvStar mwStar mu1 mv1 mw1 Bx1 By1 Bz1 : ℝ × ℝ → ℝ),
      (∀ xy, 0 < p0 xy) ∧
      MagneticMomentumCoupling fwdDiffX fwdDiffY 1 1 p0 Bx0 By0 Bz0
        muStar mvStar mwStar mu1 mv1 mw1 Bx1 By1 Bz1 ∧
      let bDot := Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1
      let litBz := magStarZ fwdDiffX fwdDiffY 1 1 p0 Bx0 By0 Bz0 muStar mvStar mwStar -
        (1 : ℝ) ^ 2 • fwdDiffX ((Bz0 * 1) *
          (-fwdDiffX ((1 / 2 : ℝ) • bDot - Bx0 * Bx1) + fwdDiffY (Bx1 * By0)) +
          (Bx0 * 1) * (-fwdDiffX (-(Bx0 * Bz1)) - fwdDiffY (By0 * Bz1))) -
        (1 : ℝ) ^ 2 • fwdDiffY ((Bz0 * 1) *
          (-fwdDiffX (Bx0 * By1) - fwdDiffY ((1 / 2 : ℝ) • bDot - By0 * By1)) +
          (By0 * 1) * (-fwdDiffX (-(Bx0 * Bz1)) - fwdDiffY (By0 * Bz1)))
      Bz1 ≠ litBz := by
  let mw1 : ℝ × ℝ → ℝ := fun p ↦ p.1 * (p.1 - 1) * (p.1 - 2) / 3
  let Bz1 : ℝ × ℝ → ℝ := fun p ↦ p.1 * (p.1 - 1)
  let mwStar : ℝ × ℝ → ℝ := fun p ↦ mw1 p - 2 * p.1
  refine ⟨1, 1, 0, 0, 0, 0, mwStar, 0, 0, mw1, 1, 0, Bz1, fun _ ↦ one_pos, ?_, ?_⟩
  · simp only [magneticMomentumCoupling_iff, one_smul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext p <;>
      simp only [Pi.zero_apply, Pi.one_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
        Pi.neg_apply, Pi.smul_apply, smul_eq_mul, fwdDiffX_apply, fwdDiffY_apply,
        mwStar, mw1, Bz1] <;> ring
  · dsimp only
    intro heq
    have h0 := congrFun heq (0, 0)
    simp only [one_pow, one_smul, mul_one, zero_mul, Pi.zero_apply, Pi.one_apply, Pi.sub_apply,
      Pi.add_apply, Pi.mul_apply, Pi.neg_apply, magStarZ_apply,
      fwdDiffX_apply, fwdDiffY_apply, mwStar, mw1, Bz1] at h0
    norm_num at h0

/-- Case-1 counterexample showing the swapped time-level superscripts `B_x^n B_y^{n+1}` in
`equ:mag-sub` (`B_y^{n+1}` equation, `main.tex:1194-1195`) fail to match `equ:discreteofB`. -/
theorem equ_mag_sub_line1194_counterexample :
    ∃ (p0 Bx0 By0 Bz0 muStar mvStar mwStar mu1 mv1 mw1 Bx1 By1 Bz1 : ℝ × ℝ → ℝ),
      (∀ xy, 0 < p0 xy) ∧
      MagneticMomentumCoupling fwdDiffX fwdDiffY 1 1 p0 Bx0 By0 Bz0
        muStar mvStar mwStar mu1 mv1 mw1 Bx1 By1 Bz1 ∧
      let bDot := Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1
      let litBy := magStarY fwdDiffX fwdDiffY 1 1 p0 Bx0 By0 muStar mvStar -
        (1 : ℝ) ^ 2 • fwdDiffX ((By0 * 1) *
          (-fwdDiffX ((1 / 2 : ℝ) • bDot - Bx0 * Bx1) + fwdDiffY (Bx0 * By1)) +
          (Bx0 * 1) * (-fwdDiffX (Bx0 * By1) + fwdDiffY ((1 / 2 : ℝ) • bDot - By0 * By1)))
      By1 ≠ litBy := by
  let Bx1 : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2
  let By1 : ℝ × ℝ → ℝ := fun p ↦ 1 - p.2 * (p.2 - 1) / 2
  let mu1 : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2 * (p.2 - 1) / 2
  let muStar : ℝ × ℝ → ℝ := fun p ↦ mu1 p - p.1
  let mvStar : ℝ × ℝ → ℝ := fwdDiffY (fun p ↦ (1 / 2 : ℝ) * (1 * By1 p) - 1 * By1 p)
  refine ⟨1, 0, 1, 0, muStar, mvStar, 0, mu1, 0, 0, Bx1, By1, 0, fun _ ↦ one_pos, ?_, ?_⟩
  · simp only [magneticMomentumCoupling_iff, one_smul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext p <;>
      simp only [Pi.zero_apply, Pi.one_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
        Pi.neg_apply, Pi.smul_apply, smul_eq_mul, fwdDiffX_apply, fwdDiffY_apply,
        Bx1, By1, mu1, muStar, mvStar] <;> ring
  · dsimp only
    intro heq
    have h0 := congrFun heq (0, 0)
    simp only [one_pow, one_smul, mul_one, zero_mul, Pi.zero_apply, Pi.one_apply, Pi.sub_apply,
      Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, magStarY_apply,
      fwdDiffX_apply, fwdDiffY_apply, Bx1, By1, mu1, muStar, mvStar] at h0
    norm_num at h0

/-- Case-1 counterexample with active `B_y^{n+1}` and `B_z^{n+1}` (`main.tex:1196-1199`) showing
the exact simultaneous literal `equ:mag-sub` RHS for `B_z^{n+1}` fails to match
`equ:discreteofB`. -/
theorem equ_mag_sub_line1198_counterexample :
    ∃ (p0 Bx0 By0 Bz0 muStar mvStar mwStar mu1 mv1 mw1 Bx1 By1 Bz1 : ℝ × ℝ → ℝ),
      (∀ xy, 0 < p0 xy) ∧
      MagneticMomentumCoupling fwdDiffX fwdDiffY 1 1 p0 Bx0 By0 Bz0
        muStar mvStar mwStar mu1 mv1 mw1 Bx1 By1 Bz1 ∧
      let bDot := Bx0 * Bx1 + By0 * By1 + Bz0 * Bz1
      let litBz := magStarZ fwdDiffX fwdDiffY 1 1 p0 Bx0 By0 Bz0 muStar mvStar mwStar -
        (1 : ℝ) ^ 2 • fwdDiffX ((Bz0 * 1) *
          (-fwdDiffX ((1 / 2 : ℝ) • bDot - Bx0 * Bx1) + fwdDiffY (Bx1 * By0)) +
          (Bx0 * 1) * (-fwdDiffX (-(Bx0 * Bz1)) - fwdDiffY (By0 * Bz1))) -
        (1 : ℝ) ^ 2 • fwdDiffY ((Bz0 * 1) *
          (-fwdDiffX (Bx0 * By1) - fwdDiffY ((1 / 2 : ℝ) • bDot - By0 * By1)) +
          (By0 * 1) * (-fwdDiffX (-(Bx0 * Bz1)) - fwdDiffY (By0 * Bz1)))
      Bz1 ≠ litBz := by
  let Bx1 : ℝ × ℝ → ℝ := fun p ↦ 1 - p.1 * (p.1 - 1)
  let By1 : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 * p.2
  let Bz1 : ℝ × ℝ → ℝ := fun p ↦ 1 - p.1 * (p.1 - 1)
  let mv1 : ℝ × ℝ → ℝ := fun p ↦ p.1 * (p.1 - 1) * p.2
  let mvStar : ℝ × ℝ → ℝ := fun p ↦ mv1 p - 2 * p.2
  let mwStar : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1
  refine ⟨1, 1, 0, 1, 0, mvStar, mwStar, 0, mv1, 0, Bx1, By1, Bz1, fun _ ↦ one_pos, ?_, ?_⟩
  · simp only [magneticMomentumCoupling_iff, one_smul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext p <;>
      simp only [Pi.zero_apply, Pi.one_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
        Pi.neg_apply, Pi.smul_apply, smul_eq_mul, fwdDiffX_apply, fwdDiffY_apply,
        Bx1, By1, Bz1, mv1, mvStar, mwStar] <;> ring
  · dsimp only
    intro heq
    have h0 := congrFun heq (0, 0)
    simp only [one_pow, one_smul, mul_one, zero_mul, Pi.zero_apply, Pi.one_apply, Pi.sub_apply,
      Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, magStarZ_apply,
      fwdDiffX_apply, fwdDiffY_apply, Bx1, By1, Bz1, mv1, mvStar, mwStar] at h0
    norm_num at h0

end MagneticSubsystem

/-! ## 2. Semi-Discrete Pressure Wave Equation and Two-Stage Solve (§3.2.2) -/

section PressureSubsystem

/-- Auxiliary pressure energy `E^** - (1/2) ||B^{n+1}||^2` absorbing magnetic energy
(`eq:pstar`). -/
noncomputable def auxiliaryPressureEnergy {A : Type*} [CommRing A] [Algebra ℝ A]
    (E2 Bx1 By1 Bz1 : A) : A :=
  E2 - (1 / 2 : ℝ) • (Bx1 ^ 2 + By1 ^ 2 + Bz1 ^ 2)

/-- Definitional unfolding of `auxiliaryPressureEnergy`. -/
theorem auxiliaryPressureEnergy_def {A : Type*} [CommRing A] [Algebra ℝ A]
    (E2 Bx1 By1 Bz1 : A) :
    auxiliaryPressureEnergy E2 Bx1 By1 Bz1 =
      E2 - (1 / 2 : ℝ) • (Bx1 ^ 2 + By1 ^ 2 + Bz1 ^ 2) := (rfl)

/-- Evaluation formula for `auxiliaryPressureEnergy`. -/
@[simp, grind =] theorem auxiliaryPressureEnergy_apply {A : Type*} [CommRing A] [Algebra ℝ A]
    (E2 Bx1 By1 Bz1 : A) :
    auxiliaryPressureEnergy E2 Bx1 By1 Bz1 =
      E2 - (1 / 2 : ℝ) • (Bx1 ^ 2 + By1 ^ 2 + Bz1 ^ 2) := (rfl)

/-- Semi-discrete pressure-subsystem energy equation (`eq:energy_discrete`). -/
def IsPressureEnergyBalance {A : Type*} [CommRing A] [Algebra ℝ A]
    (Dx Dy : A →ₗ[ℝ] A) (dt : ℝ) (E1 E2 h0 mu1 mv1 : A) : Prop :=
  dt⁻¹ • (E1 - E2) + (Dx (h0 * mu1) + Dy (h0 * mv1)) = 0

/-- Definitional unfolding of `IsPressureEnergyBalance`. -/
theorem isPressureEnergyBalance_def {A : Type*} [CommRing A] [Algebra ℝ A]
    (Dx Dy : A →ₗ[ℝ] A) (dt : ℝ) (E1 E2 h0 mu1 mv1 : A) :
    IsPressureEnergyBalance Dx Dy dt E1 E2 h0 mu1 mv1 =
      (dt⁻¹ • (E1 - E2) + (Dx (h0 * mu1) + Dy (h0 * mv1)) = 0) := (rfl)

/-- Characterization of `IsPressureEnergyBalance`. -/
@[simp, grind =] theorem isPressureEnergyBalance_iff {A : Type*} [CommRing A] [Algebra ℝ A]
    (Dx Dy : A →ₗ[ℝ] A) (dt : ℝ) (E1 E2 h0 mu1 mv1 : A) :
    IsPressureEnergyBalance Dx Dy dt E1 E2 h0 mu1 mv1 ↔
      dt⁻¹ • (E1 - E2) + (Dx (h0 * mu1) + Dy (h0 * mv1)) = 0 := Iff.rfl

/-- Semi-discrete momentum update `(ρu)^{n+1} = (ρu)^** - Δt ∇p` (`equ:finalrhou`,
`eq:momentum2`). -/
def IsMomentumPressureUpdate {A : Type*} [CommRing A] [Algebra ℝ A]
    (Dx Dy : A →ₗ[ℝ] A) (dt : ℝ) (mu2 mv2 p mu1 mv1 : A) : Prop :=
  mu1 = mu2 - dt • Dx p ∧ mv1 = mv2 - dt • Dy p

/-- Definitional unfolding of `IsMomentumPressureUpdate`. -/
theorem isMomentumPressureUpdate_def {A : Type*} [CommRing A] [Algebra ℝ A]
    (Dx Dy : A →ₗ[ℝ] A) (dt : ℝ) (mu2 mv2 p mu1 mv1 : A) :
    IsMomentumPressureUpdate Dx Dy dt mu2 mv2 p mu1 mv1 =
      (mu1 = mu2 - dt • Dx p ∧ mv1 = mv2 - dt • Dy p) := (rfl)

/-- Characterization of `IsMomentumPressureUpdate`. -/
@[simp, grind =] theorem isMomentumPressureUpdate_iff {A : Type*} [CommRing A] [Algebra ℝ A]
    (Dx Dy : A →ₗ[ℝ] A) (dt : ℝ) (mu2 mv2 p mu1 mv1 : A) :
    IsMomentumPressureUpdate Dx Dy dt mu2 mv2 p mu1 mv1 ↔
      mu1 = mu2 - dt • Dx p ∧ mv1 = mv2 - dt • Dy p := Iff.rfl

/-- Semi-discrete pressure wave equation (`eq:wave`, `eq:pressurefirst`, `eq:pressuresecond`). -/
def IsPressureWaveEq {A : Type*} [CommRing A] [Algebra ℝ A]
    (Dx Dy : A →ₗ[ℝ] A) (dt : ℝ) (estar2 h0 mu2 mv2 Vp kin p : A) : Prop :=
  Vp - dt ^ 2 • (Dx (h0 * Dx p) + Dy (h0 * Dy p)) =
    estar2 - kin - dt • (Dx (h0 * mu2) + Dy (h0 * mv2))

/-- Definitional unfolding of `IsPressureWaveEq`. -/
theorem isPressureWaveEq_def {A : Type*} [CommRing A] [Algebra ℝ A]
    (Dx Dy : A →ₗ[ℝ] A) (dt : ℝ) (estar2 h0 mu2 mv2 Vp kin p : A) :
    IsPressureWaveEq Dx Dy dt estar2 h0 mu2 mv2 Vp kin p =
      (Vp - dt ^ 2 • (Dx (h0 * Dx p) + Dy (h0 * Dy p)) =
        estar2 - kin - dt • (Dx (h0 * mu2) + Dy (h0 * mv2))) := (rfl)

/-- Characterization of `IsPressureWaveEq`. -/
@[simp, grind =] theorem isPressureWaveEq_iff {A : Type*} [CommRing A] [Algebra ℝ A]
    (Dx Dy : A →ₗ[ℝ] A) (dt : ℝ) (estar2 h0 mu2 mv2 Vp kin p : A) :
    IsPressureWaveEq Dx Dy dt estar2 h0 mu2 mv2 Vp kin p ↔
      Vp - dt ^ 2 • (Dx (h0 * Dx p) + Dy (h0 * Dy p)) =
        estar2 - kin - dt • (Dx (h0 * mu2) + Dy (h0 * mv2)) := Iff.rfl

/-- Substituting `eq:Udef`, `eq:eos_V`, and `eq:pstar` into `eq:energy_discrete` yields
`eq:intermediate`. -/
theorem pressure_intermediate_of_energy_discrete {A : Type*} [CommRing A] [Algebra ℝ A]
    {Dx Dy : A →ₗ[ℝ] A} {dt : ℝ} (hdt : dt ≠ 0)
    {E1 E2 h0 mu1 mv1 Vp1 kin1 Bx1 By1 Bz1 : A}
    (hbal : IsPressureEnergyBalance Dx Dy dt E1 E2 h0 mu1 mv1)
    (hU : E1 = Vp1 + kin1 + (1 / 2 : ℝ) • (Bx1 ^ 2 + By1 ^ 2 + Bz1 ^ 2)) :
    Vp1 + kin1 + dt • (Dx (h0 * mu1) + Dy (h0 * mv1)) =
      auxiliaryPressureEnergy E2 Bx1 By1 Bz1 := by
  have hbal' := (isPressureEnergyBalance_iff Dx Dy dt E1 E2 h0 mu1 mv1).mp hbal
  have hmul : dt • (dt⁻¹ • (E1 - E2) + (Dx (h0 * mu1) + Dy (h0 * mv1))) = 0 := by
    rw [hbal', smul_zero]
  rw [smul_add, smul_smul, mul_inv_cancel₀ hdt, one_smul] at hmul
  have heq : E1 + dt • (Dx (h0 * mu1) + Dy (h0 * mv1)) = E2 := by linear_combination hmul
  rw [hU] at heq
  rw [auxiliaryPressureEnergy_apply]
  linear_combination heq

/-- Substituting `equ:finalrhou` into `eq:intermediate` produces the elliptic pressure wave
equation `eq:wave`. -/
theorem pressure_wave_of_intermediate {A : Type*} [CommRing A] [Algebra ℝ A]
    {Dx Dy : A →ₗ[ℝ] A} {dt : ℝ} {estar2 h0 mu1 mv1 mu2 mv2 Vp1 kin1 p1 : A}
    (hint : Vp1 + kin1 + dt • (Dx (h0 * mu1) + Dy (h0 * mv1)) = estar2)
    (hmom : IsMomentumPressureUpdate Dx Dy dt mu2 mv2 p1 mu1 mv1) :
    IsPressureWaveEq Dx Dy dt estar2 h0 mu2 mv2 Vp1 kin1 p1 := by
  rcases (isMomentumPressureUpdate_iff Dx Dy dt mu2 mv2 p1 mu1 mv1).mp hmom with ⟨hx, hy⟩
  rw [isPressureWaveEq_iff]
  have hdiv : Dx (h0 * mu1) + Dy (h0 * mv1) =
      (Dx (h0 * mu2) + Dy (h0 * mv2)) - dt • (Dx (h0 * Dx p1) + Dy (h0 * Dy p1)) := by
    rw [hx, hy, mul_sub, mul_sub, Algebra.mul_smul_comm, Algebra.mul_smul_comm, map_sub, map_sub,
      map_smul, map_smul, smul_add]
    abel
  rw [hdiv, smul_sub, smul_smul, ← sq] at hint
  linear_combination hint

/-- Combined derivation from `eq:energy_discrete` + `eq:Udef` + `equ:finalrhou` to `eq:wave`. -/
theorem pressure_wave_of_energy_discrete {A : Type*} [CommRing A] [Algebra ℝ A]
    {Dx Dy : A →ₗ[ℝ] A} {dt : ℝ} (hdt : dt ≠ 0)
    {E1 E2 h0 mu1 mv1 mu2 mv2 Vp1 kin1 p1 Bx1 By1 Bz1 : A}
    (hbal : IsPressureEnergyBalance Dx Dy dt E1 E2 h0 mu1 mv1)
    (hU : E1 = Vp1 + kin1 + (1 / 2 : ℝ) • (Bx1 ^ 2 + By1 ^ 2 + Bz1 ^ 2))
    (hmom : IsMomentumPressureUpdate Dx Dy dt mu2 mv2 p1 mu1 mv1) :
    IsPressureWaveEq Dx Dy dt (auxiliaryPressureEnergy E2 Bx1 By1 Bz1)
      h0 mu2 mv2 Vp1 kin1 p1 :=
  pressure_wave_of_intermediate (pressure_intermediate_of_energy_discrete hdt hbal hU) hmom

/-- Exact flux-form total energy balance implied by the second pressure solve (`eq:pressuresecond`)
and total energy definition (`eq:Udef`). -/
theorem twoStage_energy_balance_of_pressureSecond {A : Type*} [CommRing A] [Algebra ℝ A]
    {Dx Dy : A →ₗ[ℝ] A} {dt : ℝ} {E1 E2 h0 mu2 mv2 Vp1 kin1 p1 Bx1 By1 Bz1 : A}
    (hsec : IsPressureWaveEq Dx Dy dt (auxiliaryPressureEnergy E2 Bx1 By1 Bz1)
      h0 mu2 mv2 Vp1 kin1 p1)
    (hU : E1 = Vp1 + kin1 + (1 / 2 : ℝ) • (Bx1 ^ 2 + By1 ^ 2 + Bz1 ^ 2)) :
    E1 = E2 - dt • (Dx (h0 * (mu2 - dt • Dx p1)) + Dy (h0 * (mv2 - dt • Dy p1))) := by
  rw [isPressureWaveEq_iff, auxiliaryPressureEnergy_apply] at hsec
  have hflux : Dx (h0 * (mu2 - dt • Dx p1)) + Dy (h0 * (mv2 - dt • Dy p1)) =
      (Dx (h0 * mu2) + Dy (h0 * mv2)) - dt • (Dx (h0 * Dx p1) + Dy (h0 * Dy p1)) := by
    rw [mul_sub, mul_sub, Algebra.mul_smul_comm, Algebra.mul_smul_comm, map_sub, map_sub,
      map_smul, map_smul, smul_add]
    abel
  rw [hflux, smul_sub, smul_smul, ← sq, hU]
  linear_combination hsec

end PressureSubsystem

/-! ## 3. Fully Discrete 2D Steps 1–7 and Flux-Form Conservation (§3.5, §3.8) -/

section FullyDiscreteScheme

/-- Left `x`-face flux entering cell `c` from single-valued interface flux `fxFace` and left
boundary wall flux `fxLeftWall`. -/
noncomputable def xLeftFlux (G : Grid2D) (fxFace : G.CellIdx → ℝ)
    (fxLeftWall : Fin G.Ny → ℝ) (c : G.CellIdx) : ℝ :=
  match G.bc with
  | .periodic => fxFace (shiftPred G.nx_pos c.1, c.2)
  | .reflective => if 0 < c.1.1 then fxFace (shiftPred G.nx_pos c.1, c.2) else fxLeftWall c.2

/-- Definitional unfolding of `xLeftFlux`. -/
theorem xLeftFlux_def (G : Grid2D) (fxFace : G.CellIdx → ℝ) (fxLeftWall : Fin G.Ny → ℝ) :
    xLeftFlux G fxFace fxLeftWall = fun c ↦ match G.bc with
      | .periodic => fxFace (shiftPred G.nx_pos c.1, c.2)
      | .reflective =>
          if 0 < c.1.1 then fxFace (shiftPred G.nx_pos c.1, c.2) else fxLeftWall c.2 := (rfl)

/-- Evaluation formula for `xLeftFlux`. -/
@[simp, grind =] theorem xLeftFlux_apply (G : Grid2D) (fxFace : G.CellIdx → ℝ)
    (fxLeftWall : Fin G.Ny → ℝ) (c : G.CellIdx) :
    xLeftFlux G fxFace fxLeftWall c = match G.bc with
      | .periodic => fxFace (shiftPred G.nx_pos c.1, c.2)
      | .reflective =>
          if 0 < c.1.1 then fxFace (shiftPred G.nx_pos c.1, c.2) else fxLeftWall c.2 := (rfl)

/-- Bottom `y`-face flux entering cell `c` from single-valued interface flux `fyFace` and bottom
boundary wall flux `fyBottomWall`. -/
noncomputable def yBottomFlux (G : Grid2D) (fyFace : G.CellIdx → ℝ)
    (fyBottomWall : Fin G.Nx → ℝ) (c : G.CellIdx) : ℝ :=
  match G.bc with
  | .periodic => fyFace (c.1, shiftPred G.ny_pos c.2)
  | .reflective => if 0 < c.2.1 then fyFace (c.1, shiftPred G.ny_pos c.2) else fyBottomWall c.1

/-- Definitional unfolding of `yBottomFlux`. -/
theorem yBottomFlux_def (G : Grid2D) (fyFace : G.CellIdx → ℝ) (fyBottomWall : Fin G.Nx → ℝ) :
    yBottomFlux G fyFace fyBottomWall = fun c ↦ match G.bc with
      | .periodic => fyFace (c.1, shiftPred G.ny_pos c.2)
      | .reflective =>
          if 0 < c.2.1 then fyFace (c.1, shiftPred G.ny_pos c.2) else fyBottomWall c.1 := (rfl)

/-- Evaluation formula for `yBottomFlux`. -/
@[simp, grind =] theorem yBottomFlux_apply (G : Grid2D) (fyFace : G.CellIdx → ℝ)
    (fyBottomWall : Fin G.Nx → ℝ) (c : G.CellIdx) :
    yBottomFlux G fyFace fyBottomWall c = match G.bc with
      | .periodic => fyFace (c.1, shiftPred G.ny_pos c.2)
      | .reflective =>
          if 0 < c.2.1 then fyFace (c.1, shiftPred G.ny_pos c.2) else fyBottomWall c.1 := (rfl)

/-- Conservative finite-volume `x`-flux divergence `(F_{i+1/2,j} - F_{i-1/2,j}) / Δx`
(`eq:fluxform`). -/
noncomputable def divFluxX (G : Grid2D) (fxFace : G.CellIdx → ℝ)
    (fxLeftWall : Fin G.Ny → ℝ) (c : G.CellIdx) : ℝ :=
  (fxFace c - xLeftFlux G fxFace fxLeftWall c) / G.dx

/-- Definitional unfolding of `divFluxX`. -/
theorem divFluxX_def (G : Grid2D) (fxFace : G.CellIdx → ℝ) (fxLeftWall : Fin G.Ny → ℝ) :
    divFluxX G fxFace fxLeftWall =
      fun c ↦ (fxFace c - xLeftFlux G fxFace fxLeftWall c) / G.dx := (rfl)

/-- Evaluation formula for `divFluxX`. -/
@[simp, grind =] theorem divFluxX_apply (G : Grid2D) (fxFace : G.CellIdx → ℝ)
    (fxLeftWall : Fin G.Ny → ℝ) (c : G.CellIdx) :
    divFluxX G fxFace fxLeftWall c = (fxFace c - xLeftFlux G fxFace fxLeftWall c) / G.dx := (rfl)

/-- Conservative finite-volume `y`-flux divergence `(G_{i,j+1/2} - G_{i,j-1/2}) / Δy`
(`eq:fluxform`). -/
noncomputable def divFluxY (G : Grid2D) (fyFace : G.CellIdx → ℝ)
    (fyBottomWall : Fin G.Nx → ℝ) (c : G.CellIdx) : ℝ :=
  (fyFace c - yBottomFlux G fyFace fyBottomWall c) / G.dy

/-- Definitional unfolding of `divFluxY`. -/
theorem divFluxY_def (G : Grid2D) (fyFace : G.CellIdx → ℝ) (fyBottomWall : Fin G.Nx → ℝ) :
    divFluxY G fyFace fyBottomWall =
      fun c ↦ (fyFace c - yBottomFlux G fyFace fyBottomWall c) / G.dy := (rfl)

/-- Evaluation formula for `divFluxY`. -/
@[simp, grind =] theorem divFluxY_apply (G : Grid2D) (fyFace : G.CellIdx → ℝ)
    (fyBottomWall : Fin G.Nx → ℝ) (c : G.CellIdx) :
    divFluxY G fyFace fyBottomWall c =
      (fyFace c - yBottomFlux G fyFace fyBottomWall c) / G.dy := (rfl)

/-- Additivity of `divFluxX` in the face and wall fluxes. -/
theorem divFluxX_add (G : Grid2D) (fx1 fx2 : G.CellIdx → ℝ) (w1 w2 : Fin G.Ny → ℝ)
    (c : G.CellIdx) :
    divFluxX G (fx1 + fx2) (w1 + w2) c = divFluxX G fx1 w1 c + divFluxX G fx2 w2 c := by
  cases hbc : G.bc <;>
    simp only [divFluxX_apply, xLeftFlux_apply, hbc, Pi.add_apply, div_eq_mul_inv] <;>
    (try split_ifs) <;> ring

/-- Additivity of `divFluxY` in the face and wall fluxes. -/
theorem divFluxY_add (G : Grid2D) (fy1 fy2 : G.CellIdx → ℝ) (w1 w2 : Fin G.Nx → ℝ)
    (c : G.CellIdx) :
    divFluxY G (fy1 + fy2) (w1 + w2) c = divFluxY G fy1 w1 c + divFluxY G fy2 w2 c := by
  cases hbc : G.bc <;>
    simp only [divFluxY_apply, yBottomFlux_apply, hbc, Pi.add_apply, div_eq_mul_inv] <;>
    (try split_ifs) <;> ring

/-- Scalar homogeneity of `divFluxX` in the face and wall fluxes. -/
theorem divFluxX_smul (G : Grid2D) (a : ℝ) (fx : G.CellIdx → ℝ) (w : Fin G.Ny → ℝ)
    (c : G.CellIdx) :
    divFluxX G (a • fx) (a • w) c = a * divFluxX G fx w c := by
  cases hbc : G.bc <;>
    simp only [divFluxX_apply, xLeftFlux_apply, hbc, Pi.smul_apply, smul_eq_mul,
      div_eq_mul_inv] <;>
    (try split_ifs) <;> ring

/-- Scalar homogeneity of `divFluxY` in the face and wall fluxes. -/
theorem divFluxY_smul (G : Grid2D) (a : ℝ) (fy : G.CellIdx → ℝ) (w : Fin G.Nx → ℝ)
    (c : G.CellIdx) :
    divFluxY G (a • fy) (a • w) c = a * divFluxY G fy w c := by
  cases hbc : G.bc <;>
    simp only [divFluxY_apply, yBottomFlux_apply, hbc, Pi.smul_apply, smul_eq_mul,
      div_eq_mul_inv] <;>
    (try split_ifs) <;> ring

/-- Expressing `discreteLaplacian` as a sum of `divFluxX` and `divFluxY` with zero boundary
wall fluxes. -/
theorem discreteLaplacian_eq_divFlux (G : Grid2D) (kxFace kyFace q : G.CellIdx → ℝ)
    (c : G.CellIdx) :
    discreteLaplacian G kxFace kyFace q c =
      divFluxX G (fun c' ↦ xFaceDiffFlux G kxFace q c' / G.dx) (fun _ ↦ 0) c +
      divFluxY G (fun c' ↦ yFaceDiffFlux G kyFace q c' / G.dy) (fun _ ↦ 0) c := by
  cases hbc : G.bc
  · simp only [discreteLaplacian_apply, divFluxX_apply, divFluxY_apply, xLeftFlux_apply,
      yBottomFlux_apply, hbc]
    ring
  · simp only [discreteLaplacian_apply, divFluxX_apply, divFluxY_apply, xLeftFlux_apply,
      yBottomFlux_apply, hbc]
    split_ifs with hx hy
    · ring
    · have hy0 : (shiftPred G.ny_pos c.2).1 + 1 = G.Ny := by
        have := shiftPred_val_succ_lt_iff G.ny_pos c.2; omega
      simp only [xFaceDiffFlux_apply, yFaceDiffFlux_apply, hbc, hy0, lt_self_iff_false,
        ↓reduceIte]
      ring
    · have hx0 : (shiftPred G.nx_pos c.1).1 + 1 = G.Nx := by
        have := shiftPred_val_succ_lt_iff G.nx_pos c.1; omega
      simp only [xFaceDiffFlux_apply, yFaceDiffFlux_apply, hbc, hx0, lt_self_iff_false,
        ↓reduceIte]
      ring
    · have hx0 : (shiftPred G.nx_pos c.1).1 + 1 = G.Nx := by
        have := shiftPred_val_succ_lt_iff G.nx_pos c.1; omega
      have hy0 : (shiftPred G.ny_pos c.2).1 + 1 = G.Ny := by
        have := shiftPred_val_succ_lt_iff G.ny_pos c.2; omega
      simp only [xFaceDiffFlux_apply, yFaceDiffFlux_apply, hbc, hx0, hy0, lt_self_iff_false,
        ↓reduceIte]
      ring

private lemma sum_fin_flux_diff {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) (w0 : ℝ) :
    ∑ i : Fin n, (f i - if 0 < i.1 then f (shiftPred hn i) else w0) =
      f ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ - w0 := by
  let iLast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  let iZero : Fin n := ⟨0, hn⟩
  let fInt (i : Fin n) : ℝ := if i.1 + 1 < n then f i else 0
  have hsplit (i : Fin n) :
      (f i - if 0 < i.1 then f (shiftPred hn i) else w0) =
        (fInt i - fInt (shiftPred hn i)) +
          ((if i = iLast then f i else 0) - (if i = iZero then w0 else 0)) := by
    have hi1 : i = iLast ↔ ¬ (i.1 + 1 < n) := by
      rw [Fin.ext_iff]
      change i.1 = n - 1 ↔ ¬ (i.1 + 1 < n)
      have := i.2
      omega
    have hi0 : i = iZero ↔ ¬ (0 < i.1) := by
      rw [Fin.ext_iff]
      change i.1 = 0 ↔ ¬ (0 < i.1)
      omega
    have hpred : (shiftPred hn i).1 + 1 < n ↔ 0 < i.1 := shiftPred_val_succ_lt_iff hn i
    simp only [fInt, hpred, hi1, hi0]
    split_ifs <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have htel : ∑ i : Fin n, (fInt i - fInt (shiftPred hn i)) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    symm
    exact Fintype.sum_bijective (shiftPred hn) (shiftPred_bijective hn) _ _ (fun _ ↦ rfl)
  rw [htel, zero_add, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [Finset.mem_univ, iLast]

/-- Periodic telescoping of `divFluxX` over all grid cells. -/
theorem sum_divFluxX_periodic (G : Grid2D) (hbc : G.bc = .periodic) (fxFace : G.CellIdx → ℝ)
    (fxLeftWall : Fin G.Ny → ℝ) :
    ∑ c : G.CellIdx, divFluxX G fxFace fxLeftWall c = 0 := by
  have hsum : ∑ c : G.CellIdx, (fxFace c - xLeftFlux G fxFace fxLeftWall c) = 0 := by
    simp only [xLeftFlux_apply, hbc, Finset.sum_sub_distrib, sub_eq_zero]
    symm
    refine Fintype.sum_bijective (fun c : G.CellIdx ↦ (shiftPred G.nx_pos c.1, c.2)) ?_ _ _
      (fun _ ↦ rfl)
    exact (shiftPred_bijective G.nx_pos).prodMap Function.bijective_id
  simp only [divFluxX_apply, ← Finset.sum_div, hsum, zero_div]

/-- Reflective telescoping of `divFluxX` reduces the volume sum to the boundary-face flux
balance (`thm:conservation`). -/
theorem sum_divFluxX_reflective (G : Grid2D) (hbc : G.bc = .reflective) (fxFace : G.CellIdx → ℝ)
    (fxLeftWall : Fin G.Ny → ℝ) :
    ∑ c : G.CellIdx, divFluxX G fxFace fxLeftWall c =
      (∑ j : Fin G.Ny,
        (fxFace (⟨G.Nx - 1, Nat.sub_lt G.nx_pos Nat.one_pos⟩, j) - fxLeftWall j)) / G.dx := by
  simp only [divFluxX_apply]
  rw [← Finset.sum_div]
  congr 1
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa only [xLeftFlux_apply, hbc] using
    sum_fin_flux_diff G.nx_pos (fun i ↦ fxFace (i, j)) (fxLeftWall j)

/-- Global conservation of `divFluxX` under periodic boundaries or zero normal wall fluxes. -/
theorem sum_divFluxX_eq_zero (G : Grid2D) (fxFace : G.CellIdx → ℝ) (fxLeftWall : Fin G.Ny → ℝ)
    (hwall : G.bc = .periodic ∨
      ∀ j : Fin G.Ny, fxLeftWall j = 0 ∧
        fxFace (⟨G.Nx - 1, Nat.sub_lt G.nx_pos Nat.one_pos⟩, j) = 0) :
    ∑ c : G.CellIdx, divFluxX G fxFace fxLeftWall c = 0 := by
  cases hbc : G.bc
  · exact sum_divFluxX_periodic G hbc fxFace fxLeftWall
  · rcases hwall with hper | hzero
    · cases hbc.symm.trans hper
    · rw [sum_divFluxX_reflective G hbc fxFace fxLeftWall]
      have hs : ∑ j : Fin G.Ny,
          (fxFace (⟨G.Nx - 1, Nat.sub_lt G.nx_pos Nat.one_pos⟩, j) - fxLeftWall j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [(hzero j).1, (hzero j).2, sub_self]
      rw [hs, zero_div]

/-- Periodic telescoping of `divFluxY` over all grid cells. -/
theorem sum_divFluxY_periodic (G : Grid2D) (hbc : G.bc = .periodic) (fyFace : G.CellIdx → ℝ)
    (fyBottomWall : Fin G.Nx → ℝ) :
    ∑ c : G.CellIdx, divFluxY G fyFace fyBottomWall c = 0 := by
  have hsum : ∑ c : G.CellIdx, (fyFace c - yBottomFlux G fyFace fyBottomWall c) = 0 := by
    simp only [yBottomFlux_apply, hbc, Finset.sum_sub_distrib, sub_eq_zero]
    symm
    refine Fintype.sum_bijective (fun c : G.CellIdx ↦ (c.1, shiftPred G.ny_pos c.2)) ?_ _ _
      (fun _ ↦ rfl)
    exact Function.bijective_id.prodMap (shiftPred_bijective G.ny_pos)
  simp only [divFluxY_apply, ← Finset.sum_div, hsum, zero_div]

/-- Reflective telescoping of `divFluxY` reduces the volume sum to the boundary-face flux
balance (`thm:conservation`). -/
theorem sum_divFluxY_reflective (G : Grid2D) (hbc : G.bc = .reflective) (fyFace : G.CellIdx → ℝ)
    (fyBottomWall : Fin G.Nx → ℝ) :
    ∑ c : G.CellIdx, divFluxY G fyFace fyBottomWall c =
      (∑ i : Fin G.Nx,
        (fyFace (i, ⟨G.Ny - 1, Nat.sub_lt G.ny_pos Nat.one_pos⟩) - fyBottomWall i)) / G.dy := by
  simp only [divFluxY_apply]
  rw [← Finset.sum_div]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [yBottomFlux_apply, hbc] using
    sum_fin_flux_diff G.ny_pos (fun j ↦ fyFace (i, j)) (fyBottomWall i)

/-- Global conservation of `divFluxY` under periodic boundaries or zero normal wall fluxes. -/
theorem sum_divFluxY_eq_zero (G : Grid2D) (fyFace : G.CellIdx → ℝ) (fyBottomWall : Fin G.Nx → ℝ)
    (hwall : G.bc = .periodic ∨
      ∀ i : Fin G.Nx, fyBottomWall i = 0 ∧
        fyFace (i, ⟨G.Ny - 1, Nat.sub_lt G.ny_pos Nat.one_pos⟩) = 0) :
    ∑ c : G.CellIdx, divFluxY G fyFace fyBottomWall c = 0 := by
  cases hbc : G.bc
  · exact sum_divFluxY_periodic G hbc fyFace fyBottomWall
  · rcases hwall with hper | hzero
    · cases hbc.symm.trans hper
    · rw [sum_divFluxY_reflective G hbc fyFace fyBottomWall]
      have hs : ∑ i : Fin G.Nx,
          (fyFace (i, ⟨G.Ny - 1, Nat.sub_lt G.ny_pos Nat.one_pos⟩) - fyBottomWall i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [(hzero i).1, (hzero i).2, sub_self]
      rw [hs, zero_div]

/-- Advective normal energy flux `k * u_n` (`equ:3_split`). -/
def advectiveEnergyFlux (energyCoeff un : ℝ) : ℝ := energyCoeff * un

/-- Definitional unfolding of `advectiveEnergyFlux`. -/
theorem advectiveEnergyFlux_def :
    advectiveEnergyFlux = fun energyCoeff un ↦ energyCoeff * un := (rfl)

/-- Evaluation formula for `advectiveEnergyFlux`. -/
@[simp, grind =] theorem advectiveEnergyFlux_apply (energyCoeff un : ℝ) :
    advectiveEnergyFlux energyCoeff un = energyCoeff * un := (rfl)

/-- Pressure normal energy flux `h * (ρ * u_n)` (`equ:3_split`, `eq:fd_pressurefirst`). -/
def pressureEnergyFlux (h rho un : ℝ) : ℝ := h * (rho * un)

/-- Definitional unfolding of `pressureEnergyFlux`. -/
theorem pressureEnergyFlux_def :
    pressureEnergyFlux = fun h rho un ↦ h * (rho * un) := (rfl)

/-- Evaluation formula for `pressureEnergyFlux`. -/
@[simp, grind =] theorem pressureEnergyFlux_apply (h rho un : ℝ) :
    pressureEnergyFlux h rho un = h * (rho * un) := (rfl)

/-- Magnetic normal energy flux `(Bx^2 + By^2 + Bz^2) * u_n - Bn * (u * Bx + v * By + w * Bz)`
(`equ:3_split`, Step 3). -/
def magneticEnergyFlux (u v w Bx By Bz un Bn : ℝ) : ℝ :=
  (Bx ^ 2 + By ^ 2 + Bz ^ 2) * un - Bn * (u * Bx + v * By + w * Bz)

/-- Definitional unfolding of `magneticEnergyFlux`. -/
theorem magneticEnergyFlux_def :
    magneticEnergyFlux = fun u v w Bx By Bz un Bn ↦
      (Bx ^ 2 + By ^ 2 + Bz ^ 2) * un - Bn * (u * Bx + v * By + w * Bz) := (rfl)

/-- Evaluation formula for `magneticEnergyFlux`. -/
@[simp, grind =] theorem magneticEnergyFlux_apply (u v w Bx By Bz un Bn : ℝ) :
    magneticEnergyFlux u v w Bx By Bz un Bn =
      (Bx ^ 2 + By ^ 2 + Bz ^ 2) * un - Bn * (u * Bx + v * By + w * Bz) := (rfl)

/-- Physical advective, pressure, and magnetic boundary fluxes vanish when `u · n = 0` and
`B · n = 0` (`thm:conservation`). -/
theorem physicalEnergyFluxes_eq_zero_of_impermeable
    (energyCoeff h rho u v w Bx By Bz : ℝ) {un Bn : ℝ} (hun : un = 0) (hBn : Bn = 0) :
    advectiveEnergyFlux energyCoeff un = 0 ∧
    pressureEnergyFlux h rho un = 0 ∧
    magneticEnergyFlux u v w Bx By Bz un Bn = 0 := by
  simp [hun, hBn]

/-- Step 1 explicit advective density update `ρ^*` (`sec:fully_discrete`). -/
noncomputable def advectiveDensityStep (G : Grid2D) (rho0 fxFace : G.CellIdx → ℝ)
    (fxLeftWall : Fin G.Ny → ℝ) (fyFace : G.CellIdx → ℝ) (fyBottomWall : Fin G.Nx → ℝ)
    (c : G.CellIdx) : ℝ :=
  rho0 c - G.dt * (divFluxX G fxFace fxLeftWall c + divFluxY G fyFace fyBottomWall c)

/-- Definitional unfolding of `advectiveDensityStep`. -/
theorem advectiveDensityStep_def (G : Grid2D) (rho0 fxFace : G.CellIdx → ℝ)
    (fxLeftWall : Fin G.Ny → ℝ) (fyFace : G.CellIdx → ℝ) (fyBottomWall : Fin G.Nx → ℝ) :
    advectiveDensityStep G rho0 fxFace fxLeftWall fyFace fyBottomWall =
      fun c ↦ rho0 c - G.dt *
        (divFluxX G fxFace fxLeftWall c + divFluxY G fyFace fyBottomWall c) := (rfl)

/-- Evaluation formula for `advectiveDensityStep`. -/
@[simp, grind =] theorem advectiveDensityStep_apply (G : Grid2D) (rho0 fxFace : G.CellIdx → ℝ)
    (fxLeftWall : Fin G.Ny → ℝ) (fyFace : G.CellIdx → ℝ) (fyBottomWall : Fin G.Nx → ℝ)
    (c : G.CellIdx) :
    advectiveDensityStep G rho0 fxFace fxLeftWall fyFace fyBottomWall c =
      rho0 c - G.dt * (divFluxX G fxFace fxLeftWall c + divFluxY G fyFace fyBottomWall c) := (rfl)

/-- Step 1 explicit advective momentum component update `(ρu)^*` (`sec:fully_discrete`). -/
noncomputable def advectiveMomentumStep (G : Grid2D) (m0 fxFace : G.CellIdx → ℝ)
    (fxLeftWall : Fin G.Ny → ℝ) (fyFace : G.CellIdx → ℝ) (fyBottomWall : Fin G.Nx → ℝ)
    (c : G.CellIdx) : ℝ :=
  m0 c - G.dt * (divFluxX G fxFace fxLeftWall c + divFluxY G fyFace fyBottomWall c)

/-- Definitional unfolding of `advectiveMomentumStep`. -/
theorem advectiveMomentumStep_def (G : Grid2D) (m0 fxFace : G.CellIdx → ℝ)
    (fxLeftWall : Fin G.Ny → ℝ) (fyFace : G.CellIdx → ℝ) (fyBottomWall : Fin G.Nx → ℝ) :
    advectiveMomentumStep G m0 fxFace fxLeftWall fyFace fyBottomWall =
      fun c ↦ m0 c - G.dt *
        (divFluxX G fxFace fxLeftWall c + divFluxY G fyFace fyBottomWall c) := (rfl)

/-- Evaluation formula for `advectiveMomentumStep`. -/
@[simp, grind =] theorem advectiveMomentumStep_apply (G : Grid2D) (m0 fxFace : G.CellIdx → ℝ)
    (fxLeftWall : Fin G.Ny → ℝ) (fyFace : G.CellIdx → ℝ) (fyBottomWall : Fin G.Nx → ℝ)
    (c : G.CellIdx) :
    advectiveMomentumStep G m0 fxFace fxLeftWall fyFace fyBottomWall c =
      m0 c - G.dt * (divFluxX G fxFace fxLeftWall c + divFluxY G fyFace fyBottomWall c) := (rfl)

/-- Step 1 explicit advective energy update `E^*` (`sec:fully_discrete`). -/
noncomputable def advectiveEnergyStep (G : Grid2D) (E0 fxFace : G.CellIdx → ℝ)
    (fxLeftWall : Fin G.Ny → ℝ) (fyFace : G.CellIdx → ℝ) (fyBottomWall : Fin G.Nx → ℝ)
    (c : G.CellIdx) : ℝ :=
  E0 c - G.dt * (divFluxX G fxFace fxLeftWall c + divFluxY G fyFace fyBottomWall c)

/-- Definitional unfolding of `advectiveEnergyStep`. -/
theorem advectiveEnergyStep_def (G : Grid2D) (E0 fxFace : G.CellIdx → ℝ)
    (fxLeftWall : Fin G.Ny → ℝ) (fyFace : G.CellIdx → ℝ) (fyBottomWall : Fin G.Nx → ℝ) :
    advectiveEnergyStep G E0 fxFace fxLeftWall fyFace fyBottomWall =
      fun c ↦ E0 c - G.dt *
        (divFluxX G fxFace fxLeftWall c + divFluxY G fyFace fyBottomWall c) := (rfl)

/-- Evaluation formula for `advectiveEnergyStep`. -/
@[simp, grind =] theorem advectiveEnergyStep_apply (G : Grid2D) (E0 fxFace : G.CellIdx → ℝ)
    (fxLeftWall : Fin G.Ny → ℝ) (fyFace : G.CellIdx → ℝ) (fyBottomWall : Fin G.Nx → ℝ)
    (c : G.CellIdx) :
    advectiveEnergyStep G E0 fxFace fxLeftWall fyFace fyBottomWall c =
      E0 c - G.dt * (divFluxX G fxFace fxLeftWall c + divFluxY G fyFace fyBottomWall c) := (rfl)

/-- Step 2 implicit magnetic dissipation coefficient `κ_B^x = |λ^B| Δx` (`eq:kappa_B`). -/
noncomputable def magKappaX (lambdaB dx : ℝ) : ℝ := |lambdaB| * dx

/-- Definitional unfolding of `magKappaX`. -/
theorem magKappaX_def : magKappaX = fun lambdaB dx ↦ |lambdaB| * dx := (rfl)

/-- Evaluation formula for `magKappaX`. -/
@[simp, grind =] theorem magKappaX_apply (lambdaB dx : ℝ) :
    magKappaX lambdaB dx = |lambdaB| * dx := (rfl)

/-- Nonnegativity of `magKappaX` when `0 ≤ dx`. -/
theorem magKappaX_nonneg (lambdaB : ℝ) {dx : ℝ} (hdx : 0 ≤ dx) :
    0 ≤ magKappaX lambdaB dx := by rw [magKappaX_apply]; positivity

/-- Step 2 implicit magnetic dissipation coefficient `κ_B^y = |λ^B| Δy` (`eq:kappa_B`). -/
noncomputable def magKappaY (lambdaB dy : ℝ) : ℝ := |lambdaB| * dy

/-- Definitional unfolding of `magKappaY`. -/
theorem magKappaY_def : magKappaY = fun lambdaB dy ↦ |lambdaB| * dy := (rfl)

/-- Evaluation formula for `magKappaY`. -/
@[simp, grind =] theorem magKappaY_apply (lambdaB dy : ℝ) :
    magKappaY lambdaB dy = |lambdaB| * dy := (rfl)

/-- Nonnegativity of `magKappaY` when `0 ≤ dy`. -/
theorem magKappaY_nonneg (lambdaB : ℝ) {dy : ℝ} (hdy : 0 ≤ dy) :
    0 ≤ magKappaY lambdaB dy := by rw [magKappaY_apply]; positivity

/-- Step 3 magnetic sub-system momentum update `(ρu)^**` (`sec:fully_discrete`). -/
noncomputable def magneticMomentumStep (G : Grid2D) (mStar fxFace : G.CellIdx → ℝ)
    (fxLeftWall : Fin G.Ny → ℝ) (fyFace : G.CellIdx → ℝ) (fyBottomWall : Fin G.Nx → ℝ)
    (c : G.CellIdx) : ℝ :=
  mStar c - G.dt * (divFluxX G fxFace fxLeftWall c + divFluxY G fyFace fyBottomWall c)

/-- Definitional unfolding of `magneticMomentumStep`. -/
theorem magneticMomentumStep_def (G : Grid2D) (mStar fxFace : G.CellIdx → ℝ)
    (fxLeftWall : Fin G.Ny → ℝ) (fyFace : G.CellIdx → ℝ) (fyBottomWall : Fin G.Nx → ℝ) :
    magneticMomentumStep G mStar fxFace fxLeftWall fyFace fyBottomWall =
      fun c ↦ mStar c - G.dt *
        (divFluxX G fxFace fxLeftWall c + divFluxY G fyFace fyBottomWall c) := (rfl)

/-- Evaluation formula for `magneticMomentumStep`. -/
@[simp, grind =] theorem magneticMomentumStep_apply (G : Grid2D) (mStar fxFace : G.CellIdx → ℝ)
    (fxLeftWall : Fin G.Ny → ℝ) (fyFace : G.CellIdx → ℝ) (fyBottomWall : Fin G.Nx → ℝ)
    (c : G.CellIdx) :
    magneticMomentumStep G mStar fxFace fxLeftWall fyFace fyBottomWall c =
      mStar c - G.dt * (divFluxX G fxFace fxLeftWall c + divFluxY G fyFace fyBottomWall c) := (rfl)

/-- Step 3 magnetic sub-system energy update `E^**` (`sec:fully_discrete`). -/
noncomputable def magneticEnergyStep (G : Grid2D) (EStar fxFace : G.CellIdx → ℝ)
    (fxLeftWall : Fin G.Ny → ℝ) (fyFace : G.CellIdx → ℝ) (fyBottomWall : Fin G.Nx → ℝ)
    (c : G.CellIdx) : ℝ :=
  EStar c - G.dt * (divFluxX G fxFace fxLeftWall c + divFluxY G fyFace fyBottomWall c)

/-- Definitional unfolding of `magneticEnergyStep`. -/
theorem magneticEnergyStep_def (G : Grid2D) (EStar fxFace : G.CellIdx → ℝ)
    (fxLeftWall : Fin G.Ny → ℝ) (fyFace : G.CellIdx → ℝ) (fyBottomWall : Fin G.Nx → ℝ) :
    magneticEnergyStep G EStar fxFace fxLeftWall fyFace fyBottomWall =
      fun c ↦ EStar c - G.dt *
        (divFluxX G fxFace fxLeftWall c + divFluxY G fyFace fyBottomWall c) := (rfl)

/-- Evaluation formula for `magneticEnergyStep`. -/
@[simp, grind =] theorem magneticEnergyStep_apply (G : Grid2D) (EStar fxFace : G.CellIdx → ℝ)
    (fxLeftWall : Fin G.Ny → ℝ) (fyFace : G.CellIdx → ℝ) (fyBottomWall : Fin G.Nx → ℝ)
    (c : G.CellIdx) :
    magneticEnergyStep G EStar fxFace fxLeftWall fyFace fyBottomWall c =
      EStar c - G.dt * (divFluxX G fxFace fxLeftWall c + divFluxY G fyFace fyBottomWall c) := (rfl)

/-- Pressure wave equation right-hand side `b_{ij}` for Step 4 and Step 6
(`sec:fully_discrete`). -/
noncomputable def pressureRHS (G : Grid2D) (E2 rho1 mx my mz Bx1 By1 Bz1 : G.CellIdx → ℝ)
    (fxHFace : G.CellIdx → ℝ) (fxHLeftWall : Fin G.Ny → ℝ)
    (fyHFace : G.CellIdx → ℝ) (fyHBottomWall : Fin G.Nx → ℝ) (c : G.CellIdx) : ℝ :=
  E2 c - magneticEnergy (Bx1 c) (By1 c) (Bz1 c) -
    kineticEnergy_of_momentum (rho1 c) (mx c) (my c) (mz c) -
    G.dt * (divFluxX G fxHFace fxHLeftWall c + divFluxY G fyHFace fyHBottomWall c)

/-- Definitional unfolding of `pressureRHS`. -/
theorem pressureRHS_def (G : Grid2D) (E2 rho1 mx my mz Bx1 By1 Bz1 : G.CellIdx → ℝ)
    (fxHFace : G.CellIdx → ℝ) (fxHLeftWall : Fin G.Ny → ℝ)
    (fyHFace : G.CellIdx → ℝ) (fyHBottomWall : Fin G.Nx → ℝ) :
    pressureRHS G E2 rho1 mx my mz Bx1 By1 Bz1 fxHFace fxHLeftWall fyHFace fyHBottomWall =
      fun c ↦ E2 c - magneticEnergy (Bx1 c) (By1 c) (Bz1 c) -
        kineticEnergy_of_momentum (rho1 c) (mx c) (my c) (mz c) -
        G.dt * (divFluxX G fxHFace fxHLeftWall c + divFluxY G fyHFace fyHBottomWall c) := (rfl)

/-- Evaluation formula for `pressureRHS`. -/
@[simp, grind =] theorem pressureRHS_apply (G : Grid2D)
    (E2 rho1 mx my mz Bx1 By1 Bz1 : G.CellIdx → ℝ)
    (fxHFace : G.CellIdx → ℝ) (fxHLeftWall : Fin G.Ny → ℝ)
    (fyHFace : G.CellIdx → ℝ) (fyHBottomWall : Fin G.Nx → ℝ) (c : G.CellIdx) :
    pressureRHS G E2 rho1 mx my mz Bx1 By1 Bz1 fxHFace fxHLeftWall fyHFace fyHBottomWall c =
      E2 c - magneticEnergy (Bx1 c) (By1 c) (Bz1 c) -
        kineticEnergy_of_momentum (rho1 c) (mx c) (my c) (mz c) -
        G.dt * (divFluxX G fxHFace fxHLeftWall c + divFluxY G fyHFace fyHBottomWall c) := (rfl)

/-- Fully discrete augmented pressure wave system (`eq:fd_pressurefirst`,
`eq:fd_pressuresecond`). -/
def IsAugmentedPressureEq (G : Grid2D) (V : G.CellIdx → ℝ → ℝ) (pEps M : ℝ)
    (hFaceX hFaceY kFaceX kFaceY rhs p : G.CellIdx → ℝ) : Prop :=
  ∀ c : G.CellIdx,
    vMod (V c) pEps M (p c) -
      G.dt ^ 2 * discreteLaplacian G hFaceX hFaceY p c -
      G.dt * discreteLaplacian G kFaceX kFaceY p c = rhs c

/-- Definitional unfolding of `IsAugmentedPressureEq`. -/
theorem isAugmentedPressureEq_def (G : Grid2D) (V : G.CellIdx → ℝ → ℝ) (pEps M : ℝ)
    (hFaceX hFaceY kFaceX kFaceY rhs p : G.CellIdx → ℝ) :
    IsAugmentedPressureEq G V pEps M hFaceX hFaceY kFaceX kFaceY rhs p =
      (∀ c : G.CellIdx,
        vMod (V c) pEps M (p c) -
          G.dt ^ 2 * discreteLaplacian G hFaceX hFaceY p c -
          G.dt * discreteLaplacian G kFaceX kFaceY p c = rhs c) := (rfl)

/-- Characterization of `IsAugmentedPressureEq`. -/
@[simp, grind =] theorem isAugmentedPressureEq_iff (G : Grid2D) (V : G.CellIdx → ℝ → ℝ)
    (pEps M : ℝ) (hFaceX hFaceY kFaceX kFaceY rhs p : G.CellIdx → ℝ) :
    IsAugmentedPressureEq G V pEps M hFaceX hFaceY kFaceX kFaceY rhs p ↔
      ∀ c : G.CellIdx,
        vMod (V c) pEps M (p c) -
          G.dt ^ 2 * discreteLaplacian G hFaceX hFaceY p c -
          G.dt * discreteLaplacian G kFaceX kFaceY p c = rhs c := Iff.rfl

/-- Central discrete `x`-gradient operator `G^x(q)` honoring periodic and reflective boundary
conditions (`sec:fully_discrete`, Step 5). -/
noncomputable def discreteGradX (G : Grid2D) (q : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  (q (neighborXSucc G c.1, c.2) - q (neighborXPred G c.1, c.2)) / (2 * G.dx)

/-- Definitional unfolding of `discreteGradX`. -/
theorem discreteGradX_def (G : Grid2D) (q : G.CellIdx → ℝ) :
    discreteGradX G q =
      fun c ↦ (q (neighborXSucc G c.1, c.2) - q (neighborXPred G c.1, c.2)) / (2 * G.dx) := (rfl)

/-- Evaluation formula for `discreteGradX`. -/
@[simp, grind =] theorem discreteGradX_apply (G : Grid2D) (q : G.CellIdx → ℝ) (c : G.CellIdx) :
    discreteGradX G q c =
      (q (neighborXSucc G c.1, c.2) - q (neighborXPred G c.1, c.2)) / (2 * G.dx) := (rfl)

/-- Central discrete `y`-gradient operator `G^y(q)` honoring periodic and reflective boundary
conditions (`sec:fully_discrete`, Step 5). -/
noncomputable def discreteGradY (G : Grid2D) (q : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  (q (c.1, neighborYSucc G c.2) - q (c.1, neighborYPred G c.2)) / (2 * G.dy)

/-- Definitional unfolding of `discreteGradY`. -/
theorem discreteGradY_def (G : Grid2D) (q : G.CellIdx → ℝ) :
    discreteGradY G q =
      fun c ↦ (q (c.1, neighborYSucc G c.2) - q (c.1, neighborYPred G c.2)) / (2 * G.dy) := (rfl)

/-- Evaluation formula for `discreteGradY`. -/
@[simp, grind =] theorem discreteGradY_apply (G : Grid2D) (q : G.CellIdx → ℝ) (c : G.CellIdx) :
    discreteGradY G q c =
      (q (c.1, neighborYSucc G c.2) - q (c.1, neighborYPred G c.2)) / (2 * G.dy) := (rfl)

/-- `discreteGradX` vanishes on spatially constant scalar fields. -/
theorem discreteGradX_const (G : Grid2D) (a : ℝ) (c : G.CellIdx) :
    discreteGradX G (fun _ ↦ a) c = 0 := by simp [discreteGradX_apply]

/-- `discreteGradY` vanishes on spatially constant scalar fields. -/
theorem discreteGradY_const (G : Grid2D) (a : ℝ) (c : G.CellIdx) :
    discreteGradY G (fun _ ↦ a) c = 0 := by simp [discreteGradY_apply]

/-- Step 5 fully discrete `x`-momentum update `(ρu)^{n+1}` (`sec:fully_discrete`). -/
noncomputable def discreteMomentumUpdateX (G : Grid2D) (mu2 pTilde : G.CellIdx → ℝ)
    (c : G.CellIdx) : ℝ :=
  mu2 c - G.dt * discreteGradX G pTilde c

/-- Definitional unfolding of `discreteMomentumUpdateX`. -/
theorem discreteMomentumUpdateX_def (G : Grid2D) (mu2 pTilde : G.CellIdx → ℝ) :
    discreteMomentumUpdateX G mu2 pTilde =
      fun c ↦ mu2 c - G.dt * discreteGradX G pTilde c := (rfl)

/-- Evaluation formula for `discreteMomentumUpdateX`. -/
@[simp, grind =] theorem discreteMomentumUpdateX_apply (G : Grid2D)
    (mu2 pTilde : G.CellIdx → ℝ) (c : G.CellIdx) :
    discreteMomentumUpdateX G mu2 pTilde c = mu2 c - G.dt * discreteGradX G pTilde c := (rfl)

/-- Step 5 fully discrete `y`-momentum update `(ρv)^{n+1}` (`sec:fully_discrete`). -/
noncomputable def discreteMomentumUpdateY (G : Grid2D) (mv2 pTilde : G.CellIdx → ℝ)
    (c : G.CellIdx) : ℝ :=
  mv2 c - G.dt * discreteGradY G pTilde c

/-- Definitional unfolding of `discreteMomentumUpdateY`. -/
theorem discreteMomentumUpdateY_def (G : Grid2D) (mv2 pTilde : G.CellIdx → ℝ) :
    discreteMomentumUpdateY G mv2 pTilde =
      fun c ↦ mv2 c - G.dt * discreteGradY G pTilde c := (rfl)

/-- Evaluation formula for `discreteMomentumUpdateY`. -/
@[simp, grind =] theorem discreteMomentumUpdateY_apply (G : Grid2D)
    (mv2 pTilde : G.CellIdx → ℝ) (c : G.CellIdx) :
    discreteMomentumUpdateY G mv2 pTilde c = mv2 c - G.dt * discreteGradY G pTilde c := (rfl)

/-- Step 7 internal energy update `(ρe)^{n+1} = V_mod(p^{n+1})` (`eq:fd_internal_energy`). -/
noncomputable def stepInternalEnergy {G : Grid2D} (V : G.CellIdx → ℝ → ℝ) (pEps M : ℝ)
    (p1 : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  vMod (V c) pEps M (p1 c)

/-- Definitional unfolding of `stepInternalEnergy`. -/
theorem stepInternalEnergy_def {G : Grid2D} (V : G.CellIdx → ℝ → ℝ) (pEps M : ℝ)
    (p1 : G.CellIdx → ℝ) :
    stepInternalEnergy V pEps M p1 = fun c ↦ vMod (V c) pEps M (p1 c) := (rfl)

/-- Evaluation formula for `stepInternalEnergy`. -/
@[simp, grind =] theorem stepInternalEnergy_apply {G : Grid2D} (V : G.CellIdx → ℝ → ℝ)
    (pEps M : ℝ) (p1 : G.CellIdx → ℝ) (c : G.CellIdx) :
    stepInternalEnergy V pEps M p1 c = vMod (V c) pEps M (p1 c) := (rfl)

/-- Step 7 total energy update `E^{n+1}` (`eq:fd_energy_def`, `eq:Udef_VP`). -/
noncomputable def stepTotalEnergy {G : Grid2D} (V : G.CellIdx → ℝ → ℝ) (pEps M : ℝ)
    (rho1 mu1 mv1 mw1 p1 Bx1 By1 Bz1 : G.CellIdx → ℝ) (c : G.CellIdx) : ℝ :=
  stepInternalEnergy V pEps M p1 c +
    kineticEnergy_of_momentum (rho1 c) (mu1 c) (mv1 c) (mw1 c) +
    magneticEnergy (Bx1 c) (By1 c) (Bz1 c)

/-- Definitional unfolding of `stepTotalEnergy`. -/
theorem stepTotalEnergy_def {G : Grid2D} (V : G.CellIdx → ℝ → ℝ) (pEps M : ℝ)
    (rho1 mu1 mv1 mw1 p1 Bx1 By1 Bz1 : G.CellIdx → ℝ) :
    stepTotalEnergy V pEps M rho1 mu1 mv1 mw1 p1 Bx1 By1 Bz1 =
      fun c ↦ stepInternalEnergy V pEps M p1 c +
        kineticEnergy_of_momentum (rho1 c) (mu1 c) (mv1 c) (mw1 c) +
        magneticEnergy (Bx1 c) (By1 c) (Bz1 c) := (rfl)

/-- Evaluation formula for `stepTotalEnergy`. -/
@[simp, grind =] theorem stepTotalEnergy_apply {G : Grid2D} (V : G.CellIdx → ℝ → ℝ)
    (pEps M : ℝ) (rho1 mu1 mv1 mw1 p1 Bx1 By1 Bz1 : G.CellIdx → ℝ) (c : G.CellIdx) :
    stepTotalEnergy V pEps M rho1 mu1 mv1 mw1 p1 Bx1 By1 Bz1 c =
      stepInternalEnergy V pEps M p1 c +
        kineticEnergy_of_momentum (rho1 c) (mu1 c) (mv1 c) (mw1 c) +
        magneticEnergy (Bx1 c) (By1 c) (Bz1 c) := (rfl)

/-- Flux-form equivalence (`eq:fluxform`): combining Steps 1, 3, 6, and 7 expresses `E^{n+1}` as
`E^n` minus the conservative divergence of single-valued total energy interface fluxes. -/
theorem stepTotalEnergy_fluxForm (G : Grid2D) (V : G.CellIdx → ℝ → ℝ) (pEps M : ℝ)
    (E0 EStar E2 rho1 mu1 mv1 mw1 p1 Bx1 By1 Bz1 : G.CellIdx → ℝ)
    (fxAdvFace : G.CellIdx → ℝ) (fxAdvWall : Fin G.Ny → ℝ)
    (fyAdvFace : G.CellIdx → ℝ) (fyAdvWall : Fin G.Nx → ℝ)
    (fxMagFace : G.CellIdx → ℝ) (fxMagWall : Fin G.Ny → ℝ)
    (fyMagFace : G.CellIdx → ℝ) (fyMagWall : Fin G.Nx → ℝ)
    (fxPressFace : G.CellIdx → ℝ) (fxPressWall : Fin G.Ny → ℝ)
    (fyPressFace : G.CellIdx → ℝ) (fyPressWall : Fin G.Nx → ℝ)
    (hFaceX hFaceY kFaceX kFaceY : G.CellIdx → ℝ)
    (h1 : ∀ c, EStar c = advectiveEnergyStep G E0 fxAdvFace fxAdvWall fyAdvFace fyAdvWall c)
    (h3 : ∀ c, E2 c = magneticEnergyStep G EStar fxMagFace fxMagWall fyMagFace fyMagWall c)
    (h6 : IsAugmentedPressureEq G V pEps M hFaceX hFaceY kFaceX kFaceY
      (pressureRHS G E2 rho1 mu1 mv1 mw1 Bx1 By1 Bz1
        fxPressFace fxPressWall fyPressFace fyPressWall) p1) :
    let fxTotFace : G.CellIdx → ℝ := fun c ↦
      fxAdvFace c + fxMagFace c + fxPressFace c -
        G.dt * (xFaceDiffFlux G hFaceX p1 c / G.dx) -
        xFaceDiffFlux G kFaceX p1 c / G.dx
    let fyTotFace : G.CellIdx → ℝ := fun c ↦
      fyAdvFace c + fyMagFace c + fyPressFace c -
        G.dt * (yFaceDiffFlux G hFaceY p1 c / G.dy) -
        yFaceDiffFlux G kFaceY p1 c / G.dy
    let fxTotWall : Fin G.Ny → ℝ := fun j ↦ fxAdvWall j + fxMagWall j + fxPressWall j
    let fyTotWall : Fin G.Nx → ℝ := fun i ↦ fyAdvWall i + fyMagWall i + fyPressWall i
    ∀ c : G.CellIdx,
      stepTotalEnergy V pEps M rho1 mu1 mv1 mw1 p1 Bx1 By1 Bz1 c =
        E0 c - G.dt * (divFluxX G fxTotFace fxTotWall c + divFluxY G fyTotFace fyTotWall c) := by
  intro fxTotFace fyTotFace fxTotWall fyTotWall c
  have h6c := (isAugmentedPressureEq_iff G V pEps M hFaceX hFaceY kFaceX kFaceY _ p1).mp h6 c
  rw [pressureRHS_apply] at h6c
  have hL := discreteLaplacian_eq_divFlux G hFaceX hFaceY p1 c
  have hK := discreteLaplacian_eq_divFlux G kFaceX kFaceY p1 c
  have hxTot :
      divFluxX G fxTotFace fxTotWall c =
        divFluxX G fxAdvFace fxAdvWall c + divFluxX G fxMagFace fxMagWall c +
        divFluxX G fxPressFace fxPressWall c -
        G.dt * divFluxX G (fun c' ↦ xFaceDiffFlux G hFaceX p1 c' / G.dx) (fun _ ↦ 0) c -
        divFluxX G (fun c' ↦ xFaceDiffFlux G kFaceX p1 c' / G.dx) (fun _ ↦ 0) c := by
    have h12 : fxTotFace = ((fxAdvFace + fxMagFace + fxPressFace) +
        (-G.dt) • (fun c' ↦ xFaceDiffFlux G hFaceX p1 c' / G.dx)) +
        (-1 : ℝ) • (fun c' ↦ xFaceDiffFlux G kFaceX p1 c' / G.dx) := by
      ext c'; simp only [fxTotFace, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hw : fxTotWall = ((fxAdvWall + fxMagWall + fxPressWall) +
        (-G.dt) • (fun _ ↦ (0 : ℝ))) + (-1 : ℝ) • (fun _ ↦ (0 : ℝ)) := by
      ext j; simp only [fxTotWall, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h12, hw, divFluxX_add, divFluxX_add, divFluxX_add, divFluxX_add,
      divFluxX_smul, divFluxX_smul]
    ring
  have hyTot :
      divFluxY G fyTotFace fyTotWall c =
        divFluxY G fyAdvFace fyAdvWall c + divFluxY G fyMagFace fyMagWall c +
        divFluxY G fyPressFace fyPressWall c -
        G.dt * divFluxY G (fun c' ↦ yFaceDiffFlux G hFaceY p1 c' / G.dy) (fun _ ↦ 0) c -
        divFluxY G (fun c' ↦ yFaceDiffFlux G kFaceY p1 c' / G.dy) (fun _ ↦ 0) c := by
    have h12 : fyTotFace = ((fyAdvFace + fyMagFace + fyPressFace) +
        (-G.dt) • (fun c' ↦ yFaceDiffFlux G hFaceY p1 c' / G.dy)) +
        (-1 : ℝ) • (fun c' ↦ yFaceDiffFlux G kFaceY p1 c' / G.dy) := by
      ext c'; simp only [fyTotFace, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hw : fyTotWall = ((fyAdvWall + fyMagWall + fyPressWall) +
        (-G.dt) • (fun _ ↦ (0 : ℝ))) + (-1 : ℝ) • (fun _ ↦ (0 : ℝ)) := by
      ext i; simp only [fyTotWall, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h12, hw, divFluxY_add, divFluxY_add, divFluxY_add, divFluxY_add,
      divFluxY_smul, divFluxY_smul]
    ring
  have h1c := h1 c
  have h3c := h3 c
  simp only [advectiveEnergyStep_apply, magneticEnergyStep_apply] at h1c h3c
  simp only [stepTotalEnergy_apply, stepInternalEnergy_apply]
  rw [hxTot, hyTot]
  rw [hL, hK] at h6c
  linear_combination h6c + h3c + h1c

/-- Global discrete total energy conservation across Steps 1, 3, 6, and 7 under periodic
boundaries or impermeable walls (`thm:conservation`, `eq:energy_conservation`). -/
theorem sum_stepTotalEnergy_eq_sum_initial (G : Grid2D) (V : G.CellIdx → ℝ → ℝ) (pEps M : ℝ)
    (E0 EStar E2 rho1 mu1 mv1 mw1 p1 Bx1 By1 Bz1 : G.CellIdx → ℝ)
    (fxAdvFace : G.CellIdx → ℝ) (fxAdvWall : Fin G.Ny → ℝ)
    (fyAdvFace : G.CellIdx → ℝ) (fyAdvWall : Fin G.Nx → ℝ)
    (fxMagFace : G.CellIdx → ℝ) (fxMagWall : Fin G.Ny → ℝ)
    (fyMagFace : G.CellIdx → ℝ) (fyMagWall : Fin G.Nx → ℝ)
    (fxPressFace : G.CellIdx → ℝ) (fxPressWall : Fin G.Ny → ℝ)
    (fyPressFace : G.CellIdx → ℝ) (fyPressWall : Fin G.Nx → ℝ)
    (hFaceX hFaceY kFaceX kFaceY : G.CellIdx → ℝ)
    (h1 : ∀ c, EStar c = advectiveEnergyStep G E0 fxAdvFace fxAdvWall fyAdvFace fyAdvWall c)
    (h3 : ∀ c, E2 c = magneticEnergyStep G EStar fxMagFace fxMagWall fyMagFace fyMagWall c)
    (h6 : IsAugmentedPressureEq G V pEps M hFaceX hFaceY kFaceX kFaceY
      (pressureRHS G E2 rho1 mu1 mv1 mw1 Bx1 By1 Bz1
        fxPressFace fxPressWall fyPressFace fyPressWall) p1)
    (hbcWall : G.bc = .periodic ∨
      (∀ j : Fin G.Ny,
        fxAdvWall j = 0 ∧ fxAdvFace (⟨G.Nx - 1, Nat.sub_lt G.nx_pos Nat.one_pos⟩, j) = 0 ∧
        fxMagWall j = 0 ∧ fxMagFace (⟨G.Nx - 1, Nat.sub_lt G.nx_pos Nat.one_pos⟩, j) = 0 ∧
        fxPressWall j = 0 ∧ fxPressFace (⟨G.Nx - 1, Nat.sub_lt G.nx_pos Nat.one_pos⟩, j) = 0) ∧
      (∀ i : Fin G.Nx,
        fyAdvWall i = 0 ∧ fyAdvFace (i, ⟨G.Ny - 1, Nat.sub_lt G.ny_pos Nat.one_pos⟩) = 0 ∧
        fyMagWall i = 0 ∧ fyMagFace (i, ⟨G.Ny - 1, Nat.sub_lt G.ny_pos Nat.one_pos⟩) = 0 ∧
        fyPressWall i = 0 ∧ fyPressFace (i, ⟨G.Ny - 1, Nat.sub_lt G.ny_pos Nat.one_pos⟩) = 0)) :
    ∑ c : G.CellIdx, stepTotalEnergy V pEps M rho1 mu1 mv1 mw1 p1 Bx1 By1 Bz1 c * (G.dx * G.dy) =
      ∑ c : G.CellIdx, E0 c * (G.dx * G.dy) := by
  have hflux := stepTotalEnergy_fluxForm G V pEps M E0 EStar E2 rho1 mu1 mv1 mw1 p1 Bx1 By1 Bz1
    fxAdvFace fxAdvWall fyAdvFace fyAdvWall fxMagFace fxMagWall fyMagFace fyMagWall
    fxPressFace fxPressWall fyPressFace fyPressWall hFaceX hFaceY kFaceX kFaceY h1 h3 h6
  let fxTotFace : G.CellIdx → ℝ := fun c ↦
    fxAdvFace c + fxMagFace c + fxPressFace c -
      G.dt * (xFaceDiffFlux G hFaceX p1 c / G.dx) -
      xFaceDiffFlux G kFaceX p1 c / G.dx
  let fyTotFace : G.CellIdx → ℝ := fun c ↦
    fyAdvFace c + fyMagFace c + fyPressFace c -
      G.dt * (yFaceDiffFlux G hFaceY p1 c / G.dy) -
      yFaceDiffFlux G kFaceY p1 c / G.dy
  let fxTotWall : Fin G.Ny → ℝ := fun j ↦ fxAdvWall j + fxMagWall j + fxPressWall j
  let fyTotWall : Fin G.Nx → ℝ := fun i ↦ fyAdvWall i + fyMagWall i + fyPressWall i
  have hsumX : ∑ c : G.CellIdx, divFluxX G fxTotFace fxTotWall c = 0 := by
    cases hbc : G.bc
    · exact sum_divFluxX_periodic G hbc fxTotFace fxTotWall
    · rcases hbcWall with hper | ⟨hxw, _⟩
      · cases hbc.symm.trans hper
      · rw [sum_divFluxX_reflective G hbc fxTotFace fxTotWall]
        have hnot : ¬ ((G.Nx - 1 : ℕ) + 1 < G.Nx) := by have := G.nx_pos; omega
        have hs : ∑ j : Fin G.Ny,
            (fxTotFace (⟨G.Nx - 1, Nat.sub_lt G.nx_pos Nat.one_pos⟩, j) - fxTotWall j) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            rcases hxw j with ⟨hAw, hAf, hMw, hMf, hPw, hPf⟩
            simp only [fxTotFace, fxTotWall, hAw, hAf, hMw, hMf, hPw, hPf,
              xFaceDiffFlux_apply, hbc, hnot, ↓reduceIte, zero_div]
            ring
        rw [hs, zero_div]
  have hsumY : ∑ c : G.CellIdx, divFluxY G fyTotFace fyTotWall c = 0 := by
    cases hbc : G.bc
    · exact sum_divFluxY_periodic G hbc fyTotFace fyTotWall
    · rcases hbcWall with hper | ⟨_, hyw⟩
      · cases hbc.symm.trans hper
      · rw [sum_divFluxY_reflective G hbc fyTotFace fyTotWall]
        have hnot : ¬ ((G.Ny - 1 : ℕ) + 1 < G.Ny) := by have := G.ny_pos; omega
        have hs : ∑ i : Fin G.Nx,
            (fyTotFace (i, ⟨G.Ny - 1, Nat.sub_lt G.ny_pos Nat.one_pos⟩) - fyTotWall i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rcases hyw i with ⟨hAw, hAf, hMw, hMf, hPw, hPf⟩
            simp only [fyTotFace, fyTotWall, hAw, hAf, hMw, hMf, hPw, hPf,
              yFaceDiffFlux_apply, hbc, hnot, ↓reduceIte, zero_div]
            ring
        rw [hs, zero_div]
  have hpt :
      ∑ c : G.CellIdx, stepTotalEnergy V pEps M rho1 mu1 mv1 mw1 p1 Bx1 By1 Bz1 c =
        ∑ c : G.CellIdx, E0 c := by
    calc
      ∑ c : G.CellIdx, stepTotalEnergy V pEps M rho1 mu1 mv1 mw1 p1 Bx1 By1 Bz1 c
          = ∑ c : G.CellIdx,
              (E0 c - G.dt * (divFluxX G fxTotFace fxTotWall c +
                divFluxY G fyTotFace fyTotWall c)) :=
            Finset.sum_congr rfl fun c _ ↦ hflux c
      _ = ∑ c : G.CellIdx, E0 c -
            G.dt * (∑ c : G.CellIdx, divFluxX G fxTotFace fxTotWall c +
              ∑ c : G.CellIdx, divFluxY G fyTotFace fyTotWall c) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = ∑ c : G.CellIdx, E0 c := by rw [hsumX, hsumY]; ring
  rw [← Finset.sum_mul, hpt, Finset.sum_mul]

end FullyDiscreteScheme

end Papers.arxiv_2608_15837
