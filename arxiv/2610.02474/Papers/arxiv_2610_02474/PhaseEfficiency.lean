module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minyoung Kim, "Linear stability of
   electroconvection in a viscoelastic electrolyte: polymeric-work pathways and eigenmode
   selection", arXiv:2610.02474 (v1), https://arxiv.org/abs/2610.02474. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02474.Defs
public import Papers.arxiv_2610_02474.ConstitutivePathways
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Pathway Work Rates, Phase Representation, and Integrated Phase Efficiencies

This module formalizes the regional normal- and shear-pathway mechanical work rates, their exact
additivity with respect to the combined normal and shear polymer work functionals, the complex
phase-angle representation of the local work densities, and the magnitude capacities and
integrated phase efficiencies bounded in `[-1, 1]`, together with a joint non-vacuity witness on
the Poiseuille/Oldroyd-B base state under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.02474».normalPathwayWork`,
  `Papers.«arxiv-2610.02474».shearPathwayWork`: Regional pathway work rates.
* `Papers.«arxiv-2610.02474».normalPathwayWork_sum`,
  `Papers.«arxiv-2610.02474».shearPathwayWork_sum`: Exact work additivity.
* `Papers.«arxiv-2610.02474».complex_re_conj_mul_eq_norm_mul_cos_arg`,
  `Papers.«arxiv-2610.02474».normalWorkDensity_eq_phase`,
  `Papers.«arxiv-2610.02474».shearWorkDensity_eq_phase`: Phase representation of work densities.
* `Papers.«arxiv-2610.02474».normalMagCapacity`,
  `Papers.«arxiv-2610.02474».shearMagCapacity`,
  `Papers.«arxiv-2610.02474».totalNormalMagCapacity`,
  `Papers.«arxiv-2610.02474».totalShearMagCapacity`,
  `Papers.«arxiv-2610.02474».normalPhaseEff`,
  `Papers.«arxiv-2610.02474».shearPhaseEff`,
  `Papers.«arxiv-2610.02474».totalNormalPhaseEff`,
  `Papers.«arxiv-2610.02474».totalShearPhaseEff`: Magnitude capacities and phase efficiencies.
* `Papers.«arxiv-2610.02474».poiseuille_phaseEfficiency_witness`: Joint non-vacuity witness.

## Source correspondence

Formalizes Section 3.4.2 (`eq:pathway_work_rates`--`eq:pathway_work_sums`) and Section 3.4.4
(`eq:complex_phase_identity`--`eq:pathway_phase_efficiency`) of
`FLMguide.tex` (`arXiv:2610.02474v1`).
-/

public section
noncomputable section
namespace Papers.arxiv_2610_02474

open MeasureTheory Set

/-! ### 1. Regional Pathway Work Rates and Additivity -/

/-- Regional normal-pathway work rate
$W_{Nj} = \mathrm{Re} \int_{y_1}^{y_2} i k \hat{u}^* \hat{\tau}_N^{(j)}\,\mathrm{d}y$. -/
def normalPathwayWork (y₁ y₂ β Wi k : ℝ) (σ : ℂ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
    (uHat vHat AxyHat : ℝ → ℂ) (j : Fin 4) : ℝ :=
  ∫ y in y₁..y₂,
    (Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) *
      pathwayNormalStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y).re

/-- Definitional unfolding of `normalPathwayWork`. -/
theorem normalPathwayWork_def :
    normalPathwayWork = fun (y₁ y₂ β Wi k : ℝ) σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j ↦
      ∫ y in y₁..y₂, (Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) *
        pathwayNormalStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y).re := (rfl)

/-- Evaluation of `normalPathwayWork`. -/
@[simp] theorem normalPathwayWork_apply (y₁ y₂ β Wi k : ℝ) (σ : ℂ)
    (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ) (uHat vHat AxyHat : ℝ → ℂ) (j : Fin 4) :
    normalPathwayWork y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j =
      ∫ y in y₁..y₂, (Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) *
        pathwayNormalStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y).re := (rfl)

/-- Regional shear-pathway work rate
$W_{Sj} = -\mathrm{Re} \int_{y_1}^{y_2} \hat{\gamma}^* \hat{\tau}_S^{(j)}\,\mathrm{d}y$. -/
def shearPathwayWork (y₁ y₂ β Wi k : ℝ) (σ : ℂ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
    (uHat vHat AyyHat : ℝ → ℂ) (j : Fin 4) : ℝ :=
  -∫ y in y₁..y₂, (starRingEnd ℂ (shearRate k uHat vHat y) *
    pathwayShearStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y).re

/-- Definitional unfolding of `shearPathwayWork`. -/
theorem shearPathwayWork_def :
    shearPathwayWork = fun (y₁ y₂ β Wi k : ℝ) σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j ↦
      -∫ y in y₁..y₂, (starRingEnd ℂ (shearRate k uHat vHat y) *
        pathwayShearStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y).re := (rfl)

/-- Evaluation of `shearPathwayWork`. -/
@[simp] theorem shearPathwayWork_apply (y₁ y₂ β Wi k : ℝ) (σ : ℂ)
    (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ) (uHat vHat AyyHat : ℝ → ℂ) (j : Fin 4) :
    shearPathwayWork y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j =
      -∫ y in y₁..y₂, (starRingEnd ℂ (shearRate k uHat vHat y) *
        pathwayShearStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y).re := (rfl)

/-- Normal pathway work equals the interval integral of `normalWorkDensity`. -/
theorem normalPathwayWork_eq_integral_density (y₁ y₂ β Wi k : ℝ) (σ : ℂ)
    (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ) (uHat vHat AxyHat : ℝ → ℂ) (j : Fin 4) :
    normalPathwayWork y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j =
      ∫ y in y₁..y₂,
        normalWorkDensity β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y := by
  simp only [normalPathwayWork_apply, normalWorkDensity_apply, star_effectiveDeformN_eq]

/-- Shear pathway work equals the interval integral of `shearWorkDensity`. -/
theorem shearPathwayWork_eq_integral_density (y₁ y₂ β Wi k : ℝ) (σ : ℂ)
    (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ) (uHat vHat AyyHat : ℝ → ℂ) (j : Fin 4) :
    shearPathwayWork y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j =
      ∫ y in y₁..y₂,
        shearWorkDensity β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y := by
  rw [shearPathwayWork_apply, ← intervalIntegral.integral_neg]
  simp only [shearWorkDensity_apply, star_effectiveDeformS_mul_re]

/-- Exact additivity of the regional normal-pathway work rates $W_N = \sum_{j=1}^4 W_{Nj}$. -/
theorem normalPathwayWork_sum {y₁ y₂ β Wi k : ℝ} {σ : ℂ}
    {Ubar AxxBar AxyBar AyyBar : ℝ → ℝ} {uHat vHat AxxHat AxyHat AyyHat : ℝ → ℂ}
    (hy : y₁ ≤ y₂)
    (hconf : SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ Ubar AxxBar AxyBar AyyBar
      uHat vHat AxxHat AxyHat AyyHat)
    (hlam : ∀ y ∈ Icc y₁ y₂, responseFactor Wi k σ Ubar y ≠ 0)
    (hint : ∀ j : Fin 4, IntervalIntegrable
      (normalWorkDensity β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j) volume y₁ y₂) :
    normalPolymerWork y₁ y₂ β Wi k uHat AxxHat AyyHat =
      ∑ j : Fin 4,
        normalPathwayWork y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j := by
  have hcongr :
      ∫ y in y₁..y₂, (Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) *
        (polymerStressComp β Wi (AxxHat y) - polymerStressComp β Wi (AyyHat y))).re =
      ∫ y in y₁..y₂, ∑ j : Fin 4,
        normalWorkDensity β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y := by
    refine intervalIntegral.integral_congr fun y hy_uIcc ↦ ?_
    have hy_mem : y ∈ Icc y₁ y₂ := by rwa [uIcc_of_le hy] at hy_uIcc
    rw [pathwayNormalStress_sum hconf hy_mem (hlam y hy_mem)]
    simp only [normalWorkDensity_apply, star_effectiveDeformN_eq, Finset.mul_sum, Complex.re_sum]
  rw [normalPolymerWork_apply, hcongr, intervalIntegral.integral_finsetSum fun j _ ↦ hint j]
  exact Finset.sum_congr rfl fun j _ ↦ (normalPathwayWork_eq_integral_density
    y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j).symm

/-- Exact additivity of the regional shear-pathway work rates $W_S = \sum_{j=1}^4 W_{Sj}$. -/
theorem shearPathwayWork_sum {y₁ y₂ β Wi k : ℝ} {σ : ℂ}
    {Ubar AxxBar AxyBar AyyBar : ℝ → ℝ} {uHat vHat AxxHat AxyHat AyyHat : ℝ → ℂ}
    (hy : y₁ ≤ y₂)
    (hconf : SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ Ubar AxxBar AxyBar AyyBar
      uHat vHat AxxHat AxyHat AyyHat)
    (hlam : ∀ y ∈ Icc y₁ y₂, responseFactor Wi k σ Ubar y ≠ 0)
    (hint : ∀ j : Fin 4, IntervalIntegrable
      (shearWorkDensity β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j) volume y₁ y₂) :
    shearPolymerWork y₁ y₂ β Wi k uHat vHat AxyHat =
      ∑ j : Fin 4,
        shearPathwayWork y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j := by
  have hcongr :
      -∫ y in y₁..y₂,
          (starRingEnd ℂ (shearRate k uHat vHat y) * polymerStressComp β Wi (AxyHat y)).re =
      ∫ y in y₁..y₂, ∑ j : Fin 4,
        shearWorkDensity β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y hy_uIcc ↦ ?_
    have hy_mem : y ∈ Icc y₁ y₂ := by rwa [uIcc_of_le hy] at hy_uIcc
    rw [pathwayShearStress_sum hconf hy_mem (hlam y hy_mem)]
    simp only [shearWorkDensity_apply, star_effectiveDeformS_mul_re, Finset.mul_sum,
      Complex.re_sum, Finset.sum_neg_distrib]
  rw [shearPolymerWork_apply, hcongr, intervalIntegral.integral_finsetSum fun j _ ↦ hint j]
  exact Finset.sum_congr rfl fun j _ ↦ (shearPathwayWork_eq_integral_density
    y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j).symm

/-! ### 2. Local Complex Phase Representation -/

/-- Complex stress--deformation phase identity
$\mathrm{Re}(a^* b) = \|a\| \|b\| \cos(\arg b - \arg a)$. -/
theorem complex_re_conj_mul_eq_norm_mul_cos_arg (a b : ℂ) :
    (starRingEnd ℂ a * b).re = ‖a‖ * ‖b‖ * Real.cos (b.arg - a.arg) := by
  rw [Real.cos_sub]
  have hcos :
      ‖a‖ * ‖b‖ * (Real.cos b.arg * Real.cos a.arg + Real.sin b.arg * Real.sin a.arg) =
        (‖a‖ * Real.cos a.arg) * (‖b‖ * Real.cos b.arg) +
          (‖a‖ * Real.sin a.arg) * (‖b‖ * Real.sin b.arg) := by ring
  rw [hcos, Complex.norm_mul_cos_arg, Complex.norm_mul_cos_arg,
    Complex.norm_mul_sin_arg, Complex.norm_mul_sin_arg]
  simp [Complex.mul_re]

/-- Phase form of the local normal-pathway work density
$w_{Nj} = \|\hat{d}_N\| \|\hat{\tau}_N^{(j)}\| \cos(\arg \hat{\tau}_N^{(j)} - \arg \hat{d}_N)$. -/
theorem normalWorkDensity_eq_phase (β Wi k : ℝ) (σ : ℂ)
    (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ) (uHat vHat AxyHat : ℝ → ℂ) (j : Fin 4) (y : ℝ) :
    normalWorkDensity β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y =
      ‖effectiveDeformN k uHat y‖ *
        ‖pathwayNormalStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y‖ *
        Real.cos
          ((pathwayNormalStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y).arg -
            (effectiveDeformN k uHat y).arg) := by
  rw [normalWorkDensity_apply, complex_re_conj_mul_eq_norm_mul_cos_arg]

/-- Phase form of the local shear-pathway work density
$w_{Sj} = \|\hat{d}_S\| \|\hat{\tau}_S^{(j)}\| \cos(\arg \hat{\tau}_S^{(j)} - \arg \hat{d}_S)$. -/
theorem shearWorkDensity_eq_phase (β Wi k : ℝ) (σ : ℂ)
    (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ) (uHat vHat AyyHat : ℝ → ℂ) (j : Fin 4) (y : ℝ) :
    shearWorkDensity β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y =
      ‖effectiveDeformS k uHat vHat y‖ *
        ‖pathwayShearStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y‖ *
        Real.cos
          ((pathwayShearStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y).arg -
            (effectiveDeformS k uHat vHat y).arg) := by
  rw [shearWorkDensity_apply, complex_re_conj_mul_eq_norm_mul_cos_arg]

/-! ### 3. Magnitude Capacities and Integrated Phase Efficiencies -/

/-- Normal-pathway magnitude capacity $\mathcal{M}_{Nj} = \int_{y_1}^{y_2} \|\hat{d}_N\|
\|\hat{\tau}_N^{(j)}\|\,\mathrm{d}y$. -/
def normalMagCapacity (y₁ y₂ β Wi k : ℝ) (σ : ℂ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
    (uHat vHat AxyHat : ℝ → ℂ) (j : Fin 4) : ℝ :=
  ∫ y in y₁..y₂, ‖effectiveDeformN k uHat y‖ *
    ‖pathwayNormalStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y‖

/-- Definitional unfolding of `normalMagCapacity`. -/
theorem normalMagCapacity_def :
    normalMagCapacity = fun (y₁ y₂ β Wi k : ℝ) σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j ↦
      ∫ y in y₁..y₂, ‖effectiveDeformN k uHat y‖ *
        ‖pathwayNormalStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y‖ := (rfl)

/-- Evaluation of `normalMagCapacity`. -/
@[simp] theorem normalMagCapacity_apply (y₁ y₂ β Wi k : ℝ) (σ : ℂ)
    (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ) (uHat vHat AxyHat : ℝ → ℂ) (j : Fin 4) :
    normalMagCapacity y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j =
      ∫ y in y₁..y₂, ‖effectiveDeformN k uHat y‖ *
        ‖pathwayNormalStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y‖ := (rfl)

/-- Shear-pathway magnitude capacity $\mathcal{M}_{Sj} = \int_{y_1}^{y_2} \|\hat{d}_S\|
\|\hat{\tau}_S^{(j)}\|\,\mathrm{d}y$. -/
def shearMagCapacity (y₁ y₂ β Wi k : ℝ) (σ : ℂ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
    (uHat vHat AyyHat : ℝ → ℂ) (j : Fin 4) : ℝ :=
  ∫ y in y₁..y₂, ‖effectiveDeformS k uHat vHat y‖ *
    ‖pathwayShearStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y‖

/-- Definitional unfolding of `shearMagCapacity`. -/
theorem shearMagCapacity_def :
    shearMagCapacity = fun (y₁ y₂ β Wi k : ℝ) σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j ↦
      ∫ y in y₁..y₂, ‖effectiveDeformS k uHat vHat y‖ *
        ‖pathwayShearStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y‖ := (rfl)

/-- Evaluation of `shearMagCapacity`. -/
@[simp] theorem shearMagCapacity_apply (y₁ y₂ β Wi k : ℝ) (σ : ℂ)
    (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ) (uHat vHat AyyHat : ℝ → ℂ) (j : Fin 4) :
    shearMagCapacity y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j =
      ∫ y in y₁..y₂, ‖effectiveDeformS k uHat vHat y‖ *
        ‖pathwayShearStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y‖ := (rfl)

/-- Combined normal-stress magnitude capacity $\mathcal{M}_N = \int_{y_1}^{y_2} \|\hat{d}_N\|
\|\hat{\tau}_{p,xx} - \hat{\tau}_{p,yy}\|\,\mathrm{d}y$. -/
def totalNormalMagCapacity (y₁ y₂ β Wi k : ℝ) (uHat AxxHat AyyHat : ℝ → ℂ) : ℝ :=
  ∫ y in y₁..y₂, ‖effectiveDeformN k uHat y‖ *
    ‖polymerStressComp β Wi (AxxHat y) - polymerStressComp β Wi (AyyHat y)‖

/-- Definitional unfolding of `totalNormalMagCapacity`. -/
theorem totalNormalMagCapacity_def :
    totalNormalMagCapacity = fun (y₁ y₂ β Wi k : ℝ) uHat AxxHat AyyHat ↦
      ∫ y in y₁..y₂, ‖effectiveDeformN k uHat y‖ *
        ‖polymerStressComp β Wi (AxxHat y) - polymerStressComp β Wi (AyyHat y)‖ := (rfl)

/-- Evaluation of `totalNormalMagCapacity`. -/
@[simp] theorem totalNormalMagCapacity_apply (y₁ y₂ β Wi k : ℝ) (uHat AxxHat AyyHat : ℝ → ℂ) :
    totalNormalMagCapacity y₁ y₂ β Wi k uHat AxxHat AyyHat =
      ∫ y in y₁..y₂, ‖effectiveDeformN k uHat y‖ *
        ‖polymerStressComp β Wi (AxxHat y) - polymerStressComp β Wi (AyyHat y)‖ := (rfl)

/-- Combined shear-stress magnitude capacity $\mathcal{M}_S = \int_{y_1}^{y_2} \|\hat{d}_S\|
\|\hat{\tau}_{p,xy}\|\,\mathrm{d}y$. -/
def totalShearMagCapacity (y₁ y₂ β Wi k : ℝ) (uHat vHat AxyHat : ℝ → ℂ) : ℝ :=
  ∫ y in y₁..y₂, ‖effectiveDeformS k uHat vHat y‖ * ‖polymerStressComp β Wi (AxyHat y)‖

/-- Definitional unfolding of `totalShearMagCapacity`. -/
theorem totalShearMagCapacity_def :
    totalShearMagCapacity = fun (y₁ y₂ β Wi k : ℝ) uHat vHat AxyHat ↦
      ∫ y in y₁..y₂, ‖effectiveDeformS k uHat vHat y‖ *
        ‖polymerStressComp β Wi (AxyHat y)‖ := (rfl)

/-- Evaluation of `totalShearMagCapacity`. -/
@[simp] theorem totalShearMagCapacity_apply (y₁ y₂ β Wi k : ℝ) (uHat vHat AxyHat : ℝ → ℂ) :
    totalShearMagCapacity y₁ y₂ β Wi k uHat vHat AxyHat =
      ∫ y in y₁..y₂, ‖effectiveDeformS k uHat vHat y‖ *
        ‖polymerStressComp β Wi (AxyHat y)‖ := (rfl)

/-- Integrated normal-pathway phase efficiency $C_{Nj} = W_{Nj} / \mathcal{M}_{Nj}$. -/
def normalPhaseEff (y₁ y₂ β Wi k : ℝ) (σ : ℂ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
    (uHat vHat AxyHat : ℝ → ℂ) (j : Fin 4) : ℝ :=
  normalPathwayWork y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j /
    normalMagCapacity y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j

/-- Definitional unfolding of `normalPhaseEff`. -/
theorem normalPhaseEff_def :
    normalPhaseEff = fun (y₁ y₂ β Wi k : ℝ) σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j ↦
      normalPathwayWork y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j /
        normalMagCapacity y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j := (rfl)

/-- Evaluation of `normalPhaseEff`. -/
@[simp] theorem normalPhaseEff_apply (y₁ y₂ β Wi k : ℝ) (σ : ℂ)
    (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ) (uHat vHat AxyHat : ℝ → ℂ) (j : Fin 4) :
    normalPhaseEff y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j =
      normalPathwayWork y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j /
        normalMagCapacity y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j := (rfl)

/-- Integrated shear-pathway phase efficiency $C_{Sj} = W_{Sj} / \mathcal{M}_{Sj}$. -/
def shearPhaseEff (y₁ y₂ β Wi k : ℝ) (σ : ℂ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
    (uHat vHat AyyHat : ℝ → ℂ) (j : Fin 4) : ℝ :=
  shearPathwayWork y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j /
    shearMagCapacity y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j

/-- Definitional unfolding of `shearPhaseEff`. -/
theorem shearPhaseEff_def :
    shearPhaseEff = fun (y₁ y₂ β Wi k : ℝ) σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j ↦
      shearPathwayWork y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j /
        shearMagCapacity y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j := (rfl)

/-- Evaluation of `shearPhaseEff`. -/
@[simp] theorem shearPhaseEff_apply (y₁ y₂ β Wi k : ℝ) (σ : ℂ)
    (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ) (uHat vHat AyyHat : ℝ → ℂ) (j : Fin 4) :
    shearPhaseEff y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j =
      shearPathwayWork y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j /
        shearMagCapacity y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j := (rfl)

/-- Integrated combined normal phase efficiency $C_N = W_N / \mathcal{M}_N$. -/
def totalNormalPhaseEff (y₁ y₂ β Wi k : ℝ) (uHat AxxHat AyyHat : ℝ → ℂ) : ℝ :=
  normalPolymerWork y₁ y₂ β Wi k uHat AxxHat AyyHat /
    totalNormalMagCapacity y₁ y₂ β Wi k uHat AxxHat AyyHat

/-- Definitional unfolding of `totalNormalPhaseEff`. -/
theorem totalNormalPhaseEff_def :
    totalNormalPhaseEff = fun (y₁ y₂ β Wi k : ℝ) uHat AxxHat AyyHat ↦
      normalPolymerWork y₁ y₂ β Wi k uHat AxxHat AyyHat /
        totalNormalMagCapacity y₁ y₂ β Wi k uHat AxxHat AyyHat := (rfl)

/-- Evaluation of `totalNormalPhaseEff`. -/
@[simp] theorem totalNormalPhaseEff_apply (y₁ y₂ β Wi k : ℝ) (uHat AxxHat AyyHat : ℝ → ℂ) :
    totalNormalPhaseEff y₁ y₂ β Wi k uHat AxxHat AyyHat =
      normalPolymerWork y₁ y₂ β Wi k uHat AxxHat AyyHat /
        totalNormalMagCapacity y₁ y₂ β Wi k uHat AxxHat AyyHat := (rfl)

/-- Integrated combined shear phase efficiency $C_S = W_S / \mathcal{M}_S$. -/
def totalShearPhaseEff (y₁ y₂ β Wi k : ℝ) (uHat vHat AxyHat : ℝ → ℂ) : ℝ :=
  shearPolymerWork y₁ y₂ β Wi k uHat vHat AxyHat /
    totalShearMagCapacity y₁ y₂ β Wi k uHat vHat AxyHat

/-- Definitional unfolding of `totalShearPhaseEff`. -/
theorem totalShearPhaseEff_def :
    totalShearPhaseEff = fun (y₁ y₂ β Wi k : ℝ) uHat vHat AxyHat ↦
      shearPolymerWork y₁ y₂ β Wi k uHat vHat AxyHat /
        totalShearMagCapacity y₁ y₂ β Wi k uHat vHat AxyHat := (rfl)

/-- Evaluation of `totalShearPhaseEff`. -/
@[simp] theorem totalShearPhaseEff_apply (y₁ y₂ β Wi k : ℝ) (uHat vHat AxyHat : ℝ → ℂ) :
    totalShearPhaseEff y₁ y₂ β Wi k uHat vHat AxyHat =
      shearPolymerWork y₁ y₂ β Wi k uHat vHat AxyHat /
        totalShearMagCapacity y₁ y₂ β Wi k uHat vHat AxyHat := (rfl)

private lemma abs_re_conj_mul_le (a b : ℂ) :
    |(starRingEnd ℂ a * b).re| ≤ ‖a‖ * ‖b‖ := by
  rw [complex_re_conj_mul_eq_norm_mul_cos_arg, abs_mul,
    abs_of_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg b))]
  exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg a) (norm_nonneg b))
    (Real.abs_cos_le_one _)

private lemma abs_integral_re_conj_mul_le {f g : ℝ → ℂ} {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂)
    (hw : IntervalIntegrable (fun y ↦ (starRingEnd ℂ (f y) * g y).re) volume y₁ y₂)
    (hm : IntervalIntegrable (fun y ↦ ‖f y‖ * ‖g y‖) volume y₁ y₂) :
    |∫ y in y₁..y₂, (starRingEnd ℂ (f y) * g y).re| ≤ ∫ y in y₁..y₂, ‖f y‖ * ‖g y‖ := by
  have h1 := intervalIntegral.abs_integral_le_integral_abs
    (f := fun y ↦ (starRingEnd ℂ (f y) * g y).re) (μ := volume) hy
  have h2 : (∫ y in y₁..y₂, |(starRingEnd ℂ (f y) * g y).re|) ≤
      ∫ y in y₁..y₂, ‖f y‖ * ‖g y‖ :=
    intervalIntegral.integral_mono_on hy hw.abs hm fun y _ ↦ abs_re_conj_mul_le (f y) (g y)
  exact h1.trans h2

private lemma integral_norm_mul_nonneg {f g : ℝ → ℂ} {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    0 ≤ ∫ y in y₁..y₂, ‖f y‖ * ‖g y‖ :=
  intervalIntegral.integral_nonneg hy fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)

private lemma integral_norm_mul_pos {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0) : 0 < ∫ y in (0 : ℝ)..2, ‖f y‖ * ‖g y‖ :=
  intervalIntegral.integral_pos (by norm_num)
    ((continuous_norm.comp hf).mul (continuous_norm.comp hg)).continuousOn
    (fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    ⟨0, ⟨le_rfl, by norm_num⟩, mul_pos (norm_pos_iff.mpr hf0) (norm_pos_iff.mpr hg0)⟩

private lemma div_mem_Icc_neg_one_one {w m : ℝ} (hm : 0 ≤ m) (hle : |w| ≤ m) :
    w / m ∈ Icc (-1 : ℝ) 1 := by
  rcases eq_or_lt_of_le hm with rfl | hmpos
  · simp [abs_nonpos_iff.mp hle]
  · rw [mem_Icc, le_div_iff₀ hmpos, div_le_iff₀ hmpos]
    have habs := abs_le.mp hle
    exact ⟨by linarith, by linarith⟩

/-- Magnitude bound $|W_{Nj}| \le \mathcal{M}_{Nj}$ for $y_1 \le y_2$. -/
theorem abs_normalPathwayWork_le_normalMagCapacity {y₁ y₂ β Wi k : ℝ} {σ : ℂ}
    {Ubar AxxBar AxyBar AyyBar : ℝ → ℝ} {uHat vHat AxyHat : ℝ → ℂ} {j : Fin 4}
    (hy : y₁ ≤ y₂)
    (hw : IntervalIntegrable
      (normalWorkDensity β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j) volume y₁ y₂)
    (hm : IntervalIntegrable (fun y ↦ ‖effectiveDeformN k uHat y‖ *
      ‖pathwayNormalStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y‖)
      volume y₁ y₂) :
    |normalPathwayWork y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j| ≤
      normalMagCapacity y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j := by
  rw [normalPathwayWork_eq_integral_density, normalMagCapacity_apply]
  simp only [normalWorkDensity_apply]
  rw [normalWorkDensity_def] at hw
  exact abs_integral_re_conj_mul_le hy hw hm

/-- Vanishing magnitude capacity $\mathcal{M}_{Nj} = 0$ forces $W_{Nj} = 0$. -/
theorem normalPathwayWork_eq_zero_of_normalMagCapacity_eq_zero {y₁ y₂ β Wi k : ℝ} {σ : ℂ}
    {Ubar AxxBar AxyBar AyyBar : ℝ → ℝ} {uHat vHat AxyHat : ℝ → ℂ} {j : Fin 4}
    (hy : y₁ ≤ y₂)
    (hw : IntervalIntegrable
      (normalWorkDensity β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j) volume y₁ y₂)
    (hm : IntervalIntegrable (fun y ↦ ‖effectiveDeformN k uHat y‖ *
      ‖pathwayNormalStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y‖)
      volume y₁ y₂)
    (h0 : normalMagCapacity y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j = 0) :
    normalPathwayWork y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j = 0 :=
  abs_nonpos_iff.mp (h0 ▸ abs_normalPathwayWork_le_normalMagCapacity hy hw hm)

/-- Unit-interval bound $-1 \le C_{Nj} \le 1$ on the normal-pathway phase efficiency. -/
theorem normalPhaseEff_mem_Icc {y₁ y₂ β Wi k : ℝ} {σ : ℂ}
    {Ubar AxxBar AxyBar AyyBar : ℝ → ℝ} {uHat vHat AxyHat : ℝ → ℂ} {j : Fin 4}
    (hy : y₁ ≤ y₂)
    (hw : IntervalIntegrable
      (normalWorkDensity β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j) volume y₁ y₂)
    (hm : IntervalIntegrable (fun y ↦ ‖effectiveDeformN k uHat y‖ *
      ‖pathwayNormalStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y‖)
      volume y₁ y₂) :
    normalPhaseEff y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j ∈
      Icc (-1 : ℝ) 1 :=
  normalPhaseEff_apply y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j ▸
    div_mem_Icc_neg_one_one (integral_norm_mul_nonneg hy)
      (abs_normalPathwayWork_le_normalMagCapacity hy hw hm)

/-- Magnitude bound $|W_{Sj}| \le \mathcal{M}_{Sj}$ for $y_1 \le y_2$. -/
theorem abs_shearPathwayWork_le_shearMagCapacity {y₁ y₂ β Wi k : ℝ} {σ : ℂ}
    {Ubar AxxBar AxyBar AyyBar : ℝ → ℝ} {uHat vHat AyyHat : ℝ → ℂ} {j : Fin 4}
    (hy : y₁ ≤ y₂)
    (hw : IntervalIntegrable
      (shearWorkDensity β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j) volume y₁ y₂)
    (hm : IntervalIntegrable (fun y ↦ ‖effectiveDeformS k uHat vHat y‖ *
      ‖pathwayShearStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y‖)
      volume y₁ y₂) :
    |shearPathwayWork y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j| ≤
      shearMagCapacity y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j := by
  rw [shearPathwayWork_eq_integral_density, shearMagCapacity_apply]
  simp only [shearWorkDensity_apply]
  rw [shearWorkDensity_def] at hw
  exact abs_integral_re_conj_mul_le hy hw hm

/-- Vanishing magnitude capacity $\mathcal{M}_{Sj} = 0$ forces $W_{Sj} = 0$. -/
theorem shearPathwayWork_eq_zero_of_shearMagCapacity_eq_zero {y₁ y₂ β Wi k : ℝ} {σ : ℂ}
    {Ubar AxxBar AxyBar AyyBar : ℝ → ℝ} {uHat vHat AyyHat : ℝ → ℂ} {j : Fin 4}
    (hy : y₁ ≤ y₂)
    (hw : IntervalIntegrable
      (shearWorkDensity β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j) volume y₁ y₂)
    (hm : IntervalIntegrable (fun y ↦ ‖effectiveDeformS k uHat vHat y‖ *
      ‖pathwayShearStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y‖)
      volume y₁ y₂)
    (h0 : shearMagCapacity y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j = 0) :
    shearPathwayWork y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j = 0 :=
  abs_nonpos_iff.mp (h0 ▸ abs_shearPathwayWork_le_shearMagCapacity hy hw hm)

/-- Unit-interval bound $-1 \le C_{Sj} \le 1$ on the shear-pathway phase efficiency. -/
theorem shearPhaseEff_mem_Icc {y₁ y₂ β Wi k : ℝ} {σ : ℂ}
    {Ubar AxxBar AxyBar AyyBar : ℝ → ℝ} {uHat vHat AyyHat : ℝ → ℂ} {j : Fin 4}
    (hy : y₁ ≤ y₂)
    (hw : IntervalIntegrable
      (shearWorkDensity β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j) volume y₁ y₂)
    (hm : IntervalIntegrable (fun y ↦ ‖effectiveDeformS k uHat vHat y‖ *
      ‖pathwayShearStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y‖)
      volume y₁ y₂) :
    shearPhaseEff y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j ∈
      Icc (-1 : ℝ) 1 :=
  shearPhaseEff_apply y₁ y₂ β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j ▸
    div_mem_Icc_neg_one_one (integral_norm_mul_nonneg hy)
      (abs_shearPathwayWork_le_shearMagCapacity hy hw hm)

/-- Magnitude bound $|W_N| \le \mathcal{M}_N$ on the combined normal polymer work. -/
theorem abs_normalPolymerWork_le_totalNormalMagCapacity {y₁ y₂ β Wi k : ℝ}
    {uHat AxxHat AyyHat : ℝ → ℂ} (hy : y₁ ≤ y₂)
    (hw : IntervalIntegrable (fun y ↦ (Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) *
      (polymerStressComp β Wi (AxxHat y) - polymerStressComp β Wi (AyyHat y))).re) volume y₁ y₂)
    (hm : IntervalIntegrable (fun y ↦ ‖effectiveDeformN k uHat y‖ *
      ‖polymerStressComp β Wi (AxxHat y) - polymerStressComp β Wi (AyyHat y)‖) volume y₁ y₂) :
    |normalPolymerWork y₁ y₂ β Wi k uHat AxxHat AyyHat| ≤
      totalNormalMagCapacity y₁ y₂ β Wi k uHat AxxHat AyyHat := by
  have hcongr :
      (fun y ↦ (starRingEnd ℂ (effectiveDeformN k uHat y) *
        (polymerStressComp β Wi (AxxHat y) - polymerStressComp β Wi (AyyHat y))).re) =
      (fun y ↦ (Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) *
        (polymerStressComp β Wi (AxxHat y) - polymerStressComp β Wi (AyyHat y))).re) :=
    funext fun y ↦ by rw [star_effectiveDeformN_eq]
  rw [normalPolymerWork_apply, totalNormalMagCapacity_apply, ← hcongr]
  exact abs_integral_re_conj_mul_le hy (hcongr ▸ hw) hm

/-- Vanishing combined normal capacity $\mathcal{M}_N = 0$ forces $W_N = 0$. -/
theorem normalPolymerWork_eq_zero_of_totalNormalMagCapacity_eq_zero {y₁ y₂ β Wi k : ℝ}
    {uHat AxxHat AyyHat : ℝ → ℂ} (hy : y₁ ≤ y₂)
    (hw : IntervalIntegrable (fun y ↦ (Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) *
      (polymerStressComp β Wi (AxxHat y) - polymerStressComp β Wi (AyyHat y))).re) volume y₁ y₂)
    (hm : IntervalIntegrable (fun y ↦ ‖effectiveDeformN k uHat y‖ *
      ‖polymerStressComp β Wi (AxxHat y) - polymerStressComp β Wi (AyyHat y)‖) volume y₁ y₂)
    (h0 : totalNormalMagCapacity y₁ y₂ β Wi k uHat AxxHat AyyHat = 0) :
    normalPolymerWork y₁ y₂ β Wi k uHat AxxHat AyyHat = 0 :=
  abs_nonpos_iff.mp (h0 ▸ abs_normalPolymerWork_le_totalNormalMagCapacity hy hw hm)

/-- Unit-interval bound $-1 \le C_N \le 1$ on the combined normal phase efficiency. -/
theorem totalNormalPhaseEff_mem_Icc {y₁ y₂ β Wi k : ℝ} {uHat AxxHat AyyHat : ℝ → ℂ}
    (hy : y₁ ≤ y₂)
    (hw : IntervalIntegrable (fun y ↦ (Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) *
      (polymerStressComp β Wi (AxxHat y) - polymerStressComp β Wi (AyyHat y))).re) volume y₁ y₂)
    (hm : IntervalIntegrable (fun y ↦ ‖effectiveDeformN k uHat y‖ *
      ‖polymerStressComp β Wi (AxxHat y) - polymerStressComp β Wi (AyyHat y)‖) volume y₁ y₂) :
    totalNormalPhaseEff y₁ y₂ β Wi k uHat AxxHat AyyHat ∈ Icc (-1 : ℝ) 1 :=
  totalNormalPhaseEff_apply y₁ y₂ β Wi k uHat AxxHat AyyHat ▸
    div_mem_Icc_neg_one_one (integral_norm_mul_nonneg hy)
      (abs_normalPolymerWork_le_totalNormalMagCapacity hy hw hm)

/-- Magnitude bound $|W_S| \le \mathcal{M}_S$ on the combined shear polymer work. -/
theorem abs_shearPolymerWork_le_totalShearMagCapacity {y₁ y₂ β Wi k : ℝ}
    {uHat vHat AxyHat : ℝ → ℂ} (hy : y₁ ≤ y₂)
    (hw : IntervalIntegrable (fun y ↦ (starRingEnd ℂ (shearRate k uHat vHat y) *
      polymerStressComp β Wi (AxyHat y)).re) volume y₁ y₂)
    (hm : IntervalIntegrable (fun y ↦ ‖effectiveDeformS k uHat vHat y‖ *
      ‖polymerStressComp β Wi (AxyHat y)‖) volume y₁ y₂) :
    |shearPolymerWork y₁ y₂ β Wi k uHat vHat AxyHat| ≤
      totalShearMagCapacity y₁ y₂ β Wi k uHat vHat AxyHat := by
  have hcongr :
      (fun y ↦ (starRingEnd ℂ (effectiveDeformS k uHat vHat y) *
        polymerStressComp β Wi (AxyHat y)).re) =
      (fun y ↦ -(starRingEnd ℂ (shearRate k uHat vHat y) *
        polymerStressComp β Wi (AxyHat y)).re) :=
    funext fun y ↦ by rw [star_effectiveDeformS_mul_re]
  rw [shearPolymerWork_apply, ← intervalIntegral.integral_neg, totalShearMagCapacity_apply,
    ← hcongr]
  exact abs_integral_re_conj_mul_le hy (hcongr ▸ hw.neg) hm

/-- Vanishing combined shear capacity $\mathcal{M}_S = 0$ forces $W_S = 0$. -/
theorem shearPolymerWork_eq_zero_of_totalShearMagCapacity_eq_zero {y₁ y₂ β Wi k : ℝ}
    {uHat vHat AxyHat : ℝ → ℂ} (hy : y₁ ≤ y₂)
    (hw : IntervalIntegrable (fun y ↦ (starRingEnd ℂ (shearRate k uHat vHat y) *
      polymerStressComp β Wi (AxyHat y)).re) volume y₁ y₂)
    (hm : IntervalIntegrable (fun y ↦ ‖effectiveDeformS k uHat vHat y‖ *
      ‖polymerStressComp β Wi (AxyHat y)‖) volume y₁ y₂)
    (h0 : totalShearMagCapacity y₁ y₂ β Wi k uHat vHat AxyHat = 0) :
    shearPolymerWork y₁ y₂ β Wi k uHat vHat AxyHat = 0 :=
  abs_nonpos_iff.mp (h0 ▸ abs_shearPolymerWork_le_totalShearMagCapacity hy hw hm)

/-- Unit-interval bound $-1 \le C_S \le 1$ on the combined shear phase efficiency. -/
theorem totalShearPhaseEff_mem_Icc {y₁ y₂ β Wi k : ℝ} {uHat vHat AxyHat : ℝ → ℂ}
    (hy : y₁ ≤ y₂)
    (hw : IntervalIntegrable (fun y ↦ (starRingEnd ℂ (shearRate k uHat vHat y) *
      polymerStressComp β Wi (AxyHat y)).re) volume y₁ y₂)
    (hm : IntervalIntegrable (fun y ↦ ‖effectiveDeformS k uHat vHat y‖ *
      ‖polymerStressComp β Wi (AxyHat y)‖) volume y₁ y₂) :
    totalShearPhaseEff y₁ y₂ β Wi k uHat vHat AxyHat ∈ Icc (-1 : ℝ) 1 :=
  totalShearPhaseEff_apply y₁ y₂ β Wi k uHat vHat AxyHat ▸
    div_mem_Icc_neg_one_one (integral_norm_mul_nonneg hy)
      (abs_shearPolymerWork_le_totalShearMagCapacity hy hw hm)

/-! ### 4. Joint Non-Vacuity Witness -/

private lemma ii_re_conj_mul {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    IntervalIntegrable (fun y ↦ (starRingEnd ℂ (f y) * g y).re) volume 0 2 :=
  (Complex.continuous_re.comp ((Complex.continuous_conj.comp hf).mul hg)).intervalIntegrable 0 2

private lemma ii_norm_mul {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    IntervalIntegrable (fun y ↦ ‖f y‖ * ‖g y‖) volume 0 2 :=
  ((continuous_norm.comp hf).mul (continuous_norm.comp hg)).intervalIntegrable 0 2

/-- Joint non-vacuity of the regional pathway work rates, magnitude capacities, and phase
efficiencies on `[0, 2]` for the Poiseuille/Oldroyd-B base state (`Wi = 1`, $\beta = 1/2$,
$k = 1$, $\sigma = 0$), with strictly positive magnitude capacities for all pathways and totals
and all phase efficiencies in `[-1, 1]`. -/
theorem poiseuille_phaseEfficiency_witness :
    ∃ (uHat vHat AxxHat AxyHat AyyHat : ℝ → ℂ),
      uHat 0 ≠ 0 ∧ vHat 0 ≠ 0 ∧ IsDivergenceFreeModeOn 0 2 1 uHat vHat ∧
      SatisfiesLinearizedConformationOn 0 2 1 1 0
        poiseuilleBaseVel (baseAxx 1) (baseAxy 1) (baseAyy 1)
        uHat vHat AxxHat AxyHat AyyHat ∧
      normalPolymerWork 0 2 (1 / 2) 1 1 uHat AxxHat AyyHat =
        ∑ j : Fin 4, normalPathwayWork 0 2 (1 / 2) 1 1 0
          poiseuilleBaseVel (baseAxx 1) (baseAxy 1) (baseAyy 1) uHat vHat AxyHat j ∧
      shearPolymerWork 0 2 (1 / 2) 1 1 uHat vHat AxyHat =
        ∑ j : Fin 4, shearPathwayWork 0 2 (1 / 2) 1 1 0
          poiseuilleBaseVel (baseAxx 1) (baseAxy 1) (baseAyy 1) uHat vHat AyyHat j ∧
      (∀ j : Fin 4, 0 < normalMagCapacity 0 2 (1 / 2) 1 1 0
        poiseuilleBaseVel (baseAxx 1) (baseAxy 1) (baseAyy 1) uHat vHat AxyHat j) ∧
      (∀ j : Fin 4, 0 < shearMagCapacity 0 2 (1 / 2) 1 1 0
        poiseuilleBaseVel (baseAxx 1) (baseAxy 1) (baseAyy 1) uHat vHat AyyHat j) ∧
      0 < totalNormalMagCapacity 0 2 (1 / 2) 1 1 uHat AxxHat AyyHat ∧
      0 < totalShearMagCapacity 0 2 (1 / 2) 1 1 uHat vHat AxyHat ∧
      (∀ j : Fin 4, normalPhaseEff 0 2 (1 / 2) 1 1 0 poiseuilleBaseVel (baseAxx 1) (baseAxy 1)
        (baseAyy 1) uHat vHat AxyHat j ∈ Icc (-1 : ℝ) 1) ∧
      (∀ j : Fin 4, shearPhaseEff 0 2 (1 / 2) 1 1 0 poiseuilleBaseVel (baseAxx 1) (baseAxy 1)
        (baseAyy 1) uHat vHat AyyHat j ∈ Icc (-1 : ℝ) 1) ∧
      totalNormalPhaseEff 0 2 (1 / 2) 1 1 uHat AxxHat AyyHat ∈ Icc (-1 : ℝ) 1 ∧
      totalShearPhaseEff 0 2 (1 / 2) 1 1 uHat vHat AxyHat ∈ Icc (-1 : ℝ) 1 := by
  let uHat : ℝ → ℂ := fun y ↦ (y : ℂ) + 1
  let vHat : ℝ → ℂ := fun y ↦ 1 - Complex.I * ((y : ℂ) ^ 2 / 2 + (y : ℂ))
  let lam : ℝ → ℂ := fun y ↦ responseFactor 1 1 0 poiseuilleBaseVel y
  have hlam_ne : ∀ y : ℝ, lam y ≠ 0 := fun y hy ↦ by
    have hre : (lam y).re = 0 := by rw [hy, Complex.zero_re]
    simp [lam, responseFactor_apply, convectiveRate_apply] at hre
  let AyyHat : ℝ → ℂ := fun y ↦ (2 * (baseAxy 1 y : ℂ) * (Complex.I * (1 : ℝ) * vHat y) +
    2 * (baseAyy 1 y : ℂ) * deriv vHat y) / lam y
  let AxyHat : ℝ → ℂ := fun y ↦ (((deriv poiseuilleBaseVel y : ℝ) : ℂ) * AyyHat y +
    (baseAyy 1 y : ℂ) * deriv uHat y - vHat y * ((deriv (baseAxy 1) y : ℝ) : ℂ) +
    (baseAxx 1 y : ℂ) * (Complex.I * (1 : ℝ) * vHat y)) / lam y
  let AxxHat : ℝ → ℂ := fun y ↦ (2 * ((deriv poiseuilleBaseVel y : ℝ) : ℂ) * AxyHat y +
    2 * (baseAxy 1 y : ℂ) * deriv uHat y - 2 * (baseAxx 1 y : ℂ) * deriv vHat y -
    vHat y * ((deriv (baseAxx 1) y : ℝ) : ℂ)) / lam y
  have hdu : deriv uHat = fun _ : ℝ ↦ (1 : ℂ) := funext fun y ↦
    ((hasDerivAt_id y).ofReal_comp.add_const (1 : ℂ)).deriv
  have hdv : deriv vHat = fun y : ℝ ↦ -Complex.I * ((y : ℂ) + 1) := funext fun y ↦ by
    have hid := (hasDerivAt_id y).ofReal_comp
    have h : HasDerivAt vHat (-Complex.I * ((y : ℂ) + 1)) y := by
      convert ((((hid.pow 2).div_const (2 : ℂ)).add hid).const_mul Complex.I).const_sub 1
        using 1
      · ext s; simp [vHat]
      · simp
    exact h.deriv
  have hU' : deriv poiseuilleBaseVel = fun y : ℝ ↦ 2 - 2 * y := funext fun y ↦ by
    have h : HasDerivAt poiseuilleBaseVel (2 - 2 * y) y := by
      convert (hasDerivAt_id y).mul ((hasDerivAt_const y (2 : ℝ)).sub (hasDerivAt_id y)) using 1
      · ext s; simp [poiseuilleBaseVel_apply]
      · simp; ring
    exact h.deriv
  have hAxy' : deriv (baseAxy 1) = fun _ : ℝ ↦ (-2 : ℝ) := funext fun y ↦ by
    have h : HasDerivAt (baseAxy 1) (-2) y := by
      convert ((hasDerivAt_const y (2 : ℝ)).sub ((hasDerivAt_id y).const_mul 2)).mul_const 1
        using 1
      · ext s; simp [baseAxy_apply]
      · simp
    exact h.deriv
  have hAxx' : deriv (baseAxx 1) = fun y : ℝ ↦ -8 * (2 - 2 * y) := funext fun y ↦ by
    have hg : HasDerivAt (fun s : ℝ ↦ (2 - 2 * s) * 1) (-2) y := by
      convert ((hasDerivAt_const y (2 : ℝ)).sub ((hasDerivAt_id y).const_mul 2)).mul_const 1
        using 1 <;> simp
    have h : HasDerivAt (baseAxx 1) (-8 * (2 - 2 * y)) y := by
      convert ((hg.pow 2).const_mul 2).add_const (1 : ℝ) using 1
      · ext s; simp [baseAxx_apply]
      · simp; ring
    exact h.deriv
  have hlam_cont : Continuous lam := by
    simp only [lam, responseFactor_apply, convectiveRate_apply, poiseuilleBaseVel_apply]; fun_prop
  have hAyy_cont : Continuous AyyHat := Continuous.div
    (by simp only [baseAxy_apply, baseAyy_apply, hdv, vHat]; fun_prop) hlam_cont hlam_ne
  have hAxy_cont : Continuous AxyHat := Continuous.div
    (by simp only [hU', baseAyy_apply, hdu, hAxy', baseAxx_apply, vHat]; fun_prop)
    hlam_cont hlam_ne
  have hAxx_cont : Continuous AxxHat := Continuous.div
    (by simp only [hU', baseAxy_apply, hdu, baseAxx_apply, hdv, hAxx', vHat]; fun_prop)
    hlam_cont hlam_ne
  have hdeformN_cont : Continuous (effectiveDeformN 1 uHat) := by
    change Continuous fun y ↦ _; simp only [effectiveDeformN_apply, uHat]; fun_prop
  have hdeformS_cont : Continuous (effectiveDeformS 1 uHat vHat) := by
    change Continuous fun y ↦ _
    simp only [effectiveDeformS_apply, shearRate_apply, hdu, vHat]; fun_prop
  have htauN_cont : ∀ j : Fin 4, Continuous (pathwayNormalStress (1 / 2) 1 1 0
      poiseuilleBaseVel (baseAxx 1) (baseAxy 1) (baseAyy 1) uHat vHat AxyHat j) := fun j ↦ by
    change Continuous fun y ↦ _
    simp only [pathwayNormalStress_apply, normalSource_apply, hU', baseAxy_apply, hdu,
      baseAxx_apply, baseAyy_apply, hdv, hAxx']
    fin_cases j <;> · refine Continuous.const_mul (Continuous.div ?_ hlam_cont hlam_ne) _
                      simp only [vHat]; fun_prop
  have htauS_cont : ∀ j : Fin 4, Continuous (pathwayShearStress (1 / 2) 1 1 0
      poiseuilleBaseVel (baseAxx 1) (baseAxy 1) (baseAyy 1) uHat vHat AyyHat j) := fun j ↦ by
    change Continuous fun y ↦ _
    simp only [pathwayShearStress_apply, shearSource_apply, hU', baseAyy_apply, hdu,
      hAxy', baseAxx_apply]
    fin_cases j <;> · refine Continuous.const_mul (Continuous.div ?_ hlam_cont hlam_ne) _
                      simp only [vHat]; fun_prop
  have hdiv : IsDivergenceFreeModeOn 0 2 1 uHat vHat := by
    rw [isDivergenceFreeModeOn_iff]; intro y _
    simp only [uHat, hdv, Complex.ofReal_one, mul_one]; ring
  have hconf : SatisfiesLinearizedConformationOn 0 2 1 1 0 poiseuilleBaseVel
      (baseAxx 1) (baseAxy 1) (baseAyy 1) uHat vHat AxxHat AxyHat AyyHat := by
    rw [satisfiesLinearizedConformationOn_iff]; intro y _
    rw [show (0 : ℂ) + Complex.I * ((1 : ℝ) : ℂ) * (poiseuilleBaseVel y : ℂ) +
      (((1 : ℝ)⁻¹ : ℝ) : ℂ) = lam y by simp [lam, responseFactor_apply, convectiveRate_apply]]
    exact ⟨mul_div_cancel₀ _ (hlam_ne y), mul_div_cancel₀ _ (hlam_ne y),
      mul_div_cancel₀ _ (hlam_ne y)⟩
  have hwN_int : ∀ j : Fin 4, IntervalIntegrable (normalWorkDensity (1 / 2) 1 1 0
      poiseuilleBaseVel (baseAxx 1) (baseAxy 1) (baseAyy 1) uHat vHat AxyHat j) volume 0 2 :=
    fun j ↦ by rw [normalWorkDensity_def]; exact ii_re_conj_mul hdeformN_cont (htauN_cont j)
  have hwS_int : ∀ j : Fin 4, IntervalIntegrable (shearWorkDensity (1 / 2) 1 1 0
      poiseuilleBaseVel (baseAxx 1) (baseAxy 1) (baseAyy 1) uHat vHat AyyHat j) volume 0 2 :=
    fun j ↦ by rw [shearWorkDensity_def]; exact ii_re_conj_mul hdeformS_cont (htauS_cont j)
  have hlam0 : lam 0 = 1 := by simp [lam, responseFactor_apply, poiseuilleBaseVel_apply]
  have hAyy0 : AyyHat 0 = 2 * Complex.I := by
    dsimp only [AyyHat]; rw [hlam0, hdv]; simp [vHat, baseAxy_apply, baseAyy_apply]; ring
  have hAxy0 : AxyHat 0 = 3 + 13 * Complex.I := by
    dsimp only [AxyHat]; rw [hlam0, hU', hdu, hAxy', hAyy0]; simp [vHat, baseAxx_apply]; ring
  have hAxx0 : AxxHat 0 = 32 + 70 * Complex.I := by
    dsimp only [AxxHat]; rw [hlam0, hU', hdu, hdv, hAxx', hAxy0]; simp [vHat, baseAxx_apply]; ring
  have hcN : Continuous (fun y ↦ polymerStressComp (1 / 2) 1 (AxxHat y) -
      polymerStressComp (1 / 2) 1 (AyyHat y)) := by simp only [polymerStressComp_apply]; fun_prop
  have hcS : Continuous (fun y ↦ polymerStressComp (1 / 2) 1 (AxyHat y)) := by
    simp only [polymerStressComp_apply]; fun_prop
  have hdeN0 : effectiveDeformN 1 uHat 0 ≠ 0 := by simp [effectiveDeformN_apply, uHat]
  have hdeS0 : effectiveDeformS 1 uHat vHat 0 ≠ 0 := by
    simp only [effectiveDeformS_apply, shearRate_apply, hdu, vHat]
    intro h; rw [Complex.ext_iff] at h; norm_num at h
  refine ⟨uHat, vHat, AxxHat, AxyHat, AyyHat, by simp [uHat], by simp [vHat], hdiv, hconf,
    normalPathwayWork_sum (by norm_num) hconf (fun y _ ↦ hlam_ne y) hwN_int,
    shearPathwayWork_sum (by norm_num) hconf (fun y _ ↦ hlam_ne y) hwS_int, ?_, ?_, ?_, ?_,
    fun j ↦ normalPhaseEff_mem_Icc (by norm_num) (hwN_int j)
      (ii_norm_mul hdeformN_cont (htauN_cont j)),
    fun j ↦ shearPhaseEff_mem_Icc (by norm_num) (hwS_int j)
      (ii_norm_mul hdeformS_cont (htauS_cont j)),
    totalNormalPhaseEff_mem_Icc (by norm_num)
      (by convert ii_re_conj_mul hdeformN_cont hcN using 2; rw [star_effectiveDeformN_eq])
      (ii_norm_mul hdeformN_cont hcN),
    totalShearPhaseEff_mem_Icc (by norm_num)
      (by convert (ii_re_conj_mul hdeformS_cont hcS).neg using 1
          ext y; rw [Pi.neg_apply, star_effectiveDeformS_mul_re, neg_neg])
      (ii_norm_mul hdeformS_cont hcS)⟩
  · intro j; refine integral_norm_mul_pos hdeformN_cont (htauN_cont j) hdeN0 ?_
    rw [pathwayNormalStress_apply, show responseFactor 1 1 0 poiseuilleBaseVel 0 = 1 from hlam0,
      div_one, normalSource_apply, hU', baseAxy_apply, hdu, baseAxx_apply, baseAyy_apply, hdv,
      hAxx', hAxy0]
    fin_cases j <;> · simp only [vHat]; intro h; rw [Complex.ext_iff] at h; norm_num at h
  · intro j; refine integral_norm_mul_pos hdeformS_cont (htauS_cont j) hdeS0 ?_
    rw [pathwayShearStress_apply, show responseFactor 1 1 0 poiseuilleBaseVel 0 = 1 from hlam0,
      div_one, shearSource_apply, hU', baseAyy_apply, hdu, hAxy', baseAxx_apply, hAyy0]
    fin_cases j <;> · simp only [vHat]; intro h; rw [Complex.ext_iff] at h; norm_num at h
  · refine integral_norm_mul_pos hdeformN_cont hcN hdeN0 ?_
    rw [hAxx0, hAyy0, polymerStressComp_apply, polymerStressComp_apply]
    intro h; rw [Complex.ext_iff] at h; norm_num at h
  · refine integral_norm_mul_pos hdeformS_cont hcS hdeS0 ?_
    rw [hAxy0, polymerStressComp_apply]
    intro h; rw [Complex.ext_iff] at h; norm_num at h

end Papers.arxiv_2610_02474
