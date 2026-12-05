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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Constitutive Pathways and Local Work Densities

This module decomposes the linearized Oldroyd-B conformation equations into individual normal-
and shear-stress constitutive pathways ($N_1$--$N_4$ and $S_1$--$S_4$), defines the convective
rate $\Sigma$, response factor $\Lambda$, and phase speed $c = -\sigma_i / k$, proves exact
pathway balance and additive stress decomposition identities, defines effective deformations and
local pathway work densities, and constructs a joint non-vacuity witness on the Poiseuille base
state.

## Main declarations

* `Papers.«arxiv-2610.02474».convectiveRate`, `Papers.«arxiv-2610.02474».responseFactor`,
  `Papers.«arxiv-2610.02474».phaseSpeed`: Convective rate $\Sigma$, response factor $\Lambda$,
  and phase speed $c = -\sigma_i / k$.
* `Papers.«arxiv-2610.02474».normalSource`, `Papers.«arxiv-2610.02474».shearSource`,
  `Papers.«arxiv-2610.02474».pathwayNormalStress`,
  `Papers.«arxiv-2610.02474».pathwayShearStress`: Constitutive pathway sources and stress
  contributions.
* `Papers.«arxiv-2610.02474».conformation_normal_pathway_balance`,
  `Papers.«arxiv-2610.02474».conformation_shear_pathway_balance`,
  `Papers.«arxiv-2610.02474».eliminatedConformation_normal_pathway_balance`,
  `Papers.«arxiv-2610.02474».eliminatedConformation_shear_pathway_balance`,
  `Papers.«arxiv-2610.02474».pathwayNormalStress_sum`,
  `Papers.«arxiv-2610.02474».pathwayShearStress_sum`: Pathway balance and stress additivity
  theorems.
* `Papers.«arxiv-2610.02474».effectiveDeformN`, `Papers.«arxiv-2610.02474».effectiveDeformS`,
  `Papers.«arxiv-2610.02474».normalWorkDensity`,
  `Papers.«arxiv-2610.02474».shearWorkDensity`,
  `Papers.«arxiv-2610.02474».star_effectiveDeformN_eq`,
  `Papers.«arxiv-2610.02474».star_effectiveDeformS_mul_re`: Effective deformations, local work
  densities, and conjugation identities.
* `Papers.«arxiv-2610.02474».poiseuille_conformation_pathway_sum_witness`: Joint non-vacuity
  witness for the linearized conformation system and pathway stress sums.

## Source correspondence

Formalizes Sections 3.4.2 (`sec:constitutive_pathways`,
`eq:sigma_lambda`--`eq:pathway_stress_sums`), 3.4.3 (`eq:convective_response`), 3.4.4
(`eq:effective_deformations`, `eq:local_phase_work`), and Appendix B.4
(`eq:app_conformation_components`) of `FLMguide.tex`
(`arXiv:2610.02474v1`).
-/

public section
noncomputable section
namespace Papers.arxiv_2610_02474

open Set

/-! ### 1. Convective Rate, Response Factor, and Phase Speed -/

/-- Convective frequency--advection rate $\Sigma(y) = \sigma + i k \bar{U}(y)$. -/
def convectiveRate (k : ℝ) (σ : ℂ) (Ubar : ℝ → ℝ) (y : ℝ) : ℂ :=
  σ + Complex.I * (k : ℂ) * (Ubar y : ℂ)

/-- Definitional unfolding of `convectiveRate`. -/
theorem convectiveRate_def :
    convectiveRate = fun (k : ℝ) (σ : ℂ) Ubar y ↦ σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) :=
  (rfl)

/-- Evaluation of `convectiveRate`. -/
@[simp] theorem convectiveRate_apply (k : ℝ) (σ : ℂ) (Ubar : ℝ → ℝ) (y : ℝ) :
    convectiveRate k σ Ubar y = σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) := (rfl)

/-- Constitutive response factor $\Lambda(y) = \Sigma(y) + Wi^{-1}$. -/
def responseFactor (Wi k : ℝ) (σ : ℂ) (Ubar : ℝ → ℝ) (y : ℝ) : ℂ :=
  convectiveRate k σ Ubar y + ((Wi⁻¹ : ℝ) : ℂ)

/-- Definitional unfolding of `responseFactor`. -/
theorem responseFactor_def :
    responseFactor = fun Wi k σ Ubar y ↦ convectiveRate k σ Ubar y + ((Wi⁻¹ : ℝ) : ℂ) :=
  (rfl)

/-- Evaluation of `responseFactor`. -/
@[simp] theorem responseFactor_apply (Wi k : ℝ) (σ : ℂ) (Ubar : ℝ → ℝ) (y : ℝ) :
    responseFactor Wi k σ Ubar y = convectiveRate k σ Ubar y + ((Wi⁻¹ : ℝ) : ℂ) := (rfl)

/-- Mode phase speed $c = -\sigma_i / k$. -/
def phaseSpeed (k : ℝ) (σ : ℂ) : ℝ := -σ.im / k

/-- Definitional unfolding of `phaseSpeed`. -/
theorem phaseSpeed_def : phaseSpeed = fun k σ ↦ -σ.im / k := (rfl)

/-- Evaluation of `phaseSpeed`. -/
@[simp] theorem phaseSpeed_apply (k : ℝ) (σ : ℂ) : phaseSpeed k σ = -σ.im / k := (rfl)

/-- Phase-speed decomposition $\Sigma(y) = \sigma_r + i k (\bar{U}(y) - c)$ for $k \neq 0$. -/
theorem convectiveRate_eq_phaseSpeed {k : ℝ} (hk : k ≠ 0) (σ : ℂ) (Ubar : ℝ → ℝ) (y : ℝ) :
    convectiveRate k σ Ubar y =
      (σ.re : ℂ) + Complex.I * (k : ℂ) * ((Ubar y - phaseSpeed k σ : ℝ) : ℂ) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  rw [convectiveRate_apply, phaseSpeed_apply]
  push_cast
  have him : Complex.I * (k : ℂ) * (-(σ.im : ℂ) / (k : ℂ)) = -(σ.im : ℂ) * Complex.I := by
    field_simp [hkC]
  calc
    σ + Complex.I * (k : ℂ) * (Ubar y : ℂ)
        = ((σ.re : ℂ) + (σ.im : ℂ) * Complex.I) + Complex.I * (k : ℂ) * (Ubar y : ℂ) := by
          rw [Complex.re_add_im σ]
    _ = (σ.re : ℂ) + Complex.I * (k : ℂ) * ((Ubar y : ℂ) - (-(σ.im : ℂ) / (k : ℂ))) := by
          rw [mul_sub, him]
          ring

/-! ### 2. Constitutive Sources and Pathway Stress Decomposition -/

/-- Normal-stress-difference constitutive pathway source $N_j$ for $j \in \{0, 1, 2, 3\}$
corresponding to $N_1, N_2, N_3, N_4$. -/
def normalSource (k : ℝ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
    (uHat vHat AxyHat : ℝ → ℂ) (j : Fin 4) (y : ℝ) : ℂ :=
  match j with
  | 0 => 2 * ((deriv Ubar y : ℝ) : ℂ) * AxyHat y
  | 1 => 2 * (AxyBar y : ℂ) * (deriv uHat y - Complex.I * (k : ℂ) * vHat y)
  | 2 => -2 * ((AxxBar y : ℂ) + (AyyBar y : ℂ)) * deriv vHat y
  | 3 => -(vHat y * ((deriv AxxBar y : ℝ) : ℂ))

/-- Definitional unfolding of `normalSource`. -/
theorem normalSource_def :
    normalSource = fun (k : ℝ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
        (uHat vHat AxyHat : ℝ → ℂ) (j : Fin 4) y ↦
      match j with
      | 0 => 2 * ((deriv Ubar y : ℝ) : ℂ) * AxyHat y
      | 1 => 2 * (AxyBar y : ℂ) * (deriv uHat y - Complex.I * (k : ℂ) * vHat y)
      | 2 => -2 * ((AxxBar y : ℂ) + (AyyBar y : ℂ)) * deriv vHat y
      | 3 => -(vHat y * ((deriv AxxBar y : ℝ) : ℂ)) := (rfl)

/-- Evaluation of `normalSource`. -/
@[simp] theorem normalSource_apply (k : ℝ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
    (uHat vHat AxyHat : ℝ → ℂ) (j : Fin 4) (y : ℝ) :
    normalSource k Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y =
      match j with
      | 0 => 2 * ((deriv Ubar y : ℝ) : ℂ) * AxyHat y
      | 1 => 2 * (AxyBar y : ℂ) * (deriv uHat y - Complex.I * (k : ℂ) * vHat y)
      | 2 => -2 * ((AxxBar y : ℂ) + (AyyBar y : ℂ)) * deriv vHat y
      | 3 => -(vHat y * ((deriv AxxBar y : ℝ) : ℂ)) := (rfl)

/-- First normal pathway source $N_1 = 2 (D\bar{U}) \hat{A}_{xy}$. -/
theorem normalSource_zero (k : ℝ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
    (uHat vHat AxyHat : ℝ → ℂ) (y : ℝ) :
    normalSource k Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat 0 y =
      2 * ((deriv Ubar y : ℝ) : ℂ) * AxyHat y := (rfl)

/-- Second normal pathway source $N_2 = 2 \bar{A}_{xy} (D\hat{u} - i k \hat{v})$. -/
theorem normalSource_one (k : ℝ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
    (uHat vHat AxyHat : ℝ → ℂ) (y : ℝ) :
    normalSource k Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat 1 y =
      2 * (AxyBar y : ℂ) * (deriv uHat y - Complex.I * (k : ℂ) * vHat y) := (rfl)

/-- Third normal pathway source $N_3 = -2 (\bar{A}_{xx} + \bar{A}_{yy}) D\hat{v}$. -/
theorem normalSource_two (k : ℝ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
    (uHat vHat AxyHat : ℝ → ℂ) (y : ℝ) :
    normalSource k Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat 2 y =
      -2 * ((AxxBar y : ℂ) + (AyyBar y : ℂ)) * deriv vHat y := (rfl)

/-- Fourth normal pathway source $N_4 = -\hat{v} D\bar{A}_{xx}$. -/
theorem normalSource_three (k : ℝ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
    (uHat vHat AxyHat : ℝ → ℂ) (y : ℝ) :
    normalSource k Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat 3 y =
      -(vHat y * ((deriv AxxBar y : ℝ) : ℂ)) := (rfl)

/-- Shear-stress constitutive pathway source $S_j$ for $j \in \{0, 1, 2, 3\}$ corresponding to
$S_1, S_2, S_3, S_4$. -/
def shearSource (k : ℝ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
    (uHat vHat AyyHat : ℝ → ℂ) (j : Fin 4) (y : ℝ) : ℂ :=
  match j with
  | 0 => ((deriv Ubar y : ℝ) : ℂ) * AyyHat y
  | 1 => (AyyBar y : ℂ) * deriv uHat y
  | 2 => -(vHat y * ((deriv AxyBar y : ℝ) : ℂ))
  | 3 => (AxxBar y : ℂ) * (Complex.I * (k : ℂ) * vHat y)

/-- Definitional unfolding of `shearSource`. -/
theorem shearSource_def :
    shearSource = fun (k : ℝ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
        (uHat vHat AyyHat : ℝ → ℂ) (j : Fin 4) y ↦
      match j with
      | 0 => ((deriv Ubar y : ℝ) : ℂ) * AyyHat y
      | 1 => (AyyBar y : ℂ) * deriv uHat y
      | 2 => -(vHat y * ((deriv AxyBar y : ℝ) : ℂ))
      | 3 => (AxxBar y : ℂ) * (Complex.I * (k : ℂ) * vHat y) := (rfl)

/-- Evaluation of `shearSource`. -/
@[simp] theorem shearSource_apply (k : ℝ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
    (uHat vHat AyyHat : ℝ → ℂ) (j : Fin 4) (y : ℝ) :
    shearSource k Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y =
      match j with
      | 0 => ((deriv Ubar y : ℝ) : ℂ) * AyyHat y
      | 1 => (AyyBar y : ℂ) * deriv uHat y
      | 2 => -(vHat y * ((deriv AxyBar y : ℝ) : ℂ))
      | 3 => (AxxBar y : ℂ) * (Complex.I * (k : ℂ) * vHat y) := (rfl)

/-- First shear pathway source $S_1 = (D\bar{U}) \hat{A}_{yy}$. -/
theorem shearSource_zero (k : ℝ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
    (uHat vHat AyyHat : ℝ → ℂ) (y : ℝ) :
    shearSource k Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat 0 y =
      ((deriv Ubar y : ℝ) : ℂ) * AyyHat y := (rfl)

/-- Second shear pathway source $S_2 = \bar{A}_{yy} D\hat{u}$. -/
theorem shearSource_one (k : ℝ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
    (uHat vHat AyyHat : ℝ → ℂ) (y : ℝ) :
    shearSource k Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat 1 y =
      (AyyBar y : ℂ) * deriv uHat y := (rfl)

/-- Third shear pathway source $S_3 = -\hat{v} D\bar{A}_{xy}$. -/
theorem shearSource_two (k : ℝ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
    (uHat vHat AyyHat : ℝ → ℂ) (y : ℝ) :
    shearSource k Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat 2 y =
      -(vHat y * ((deriv AxyBar y : ℝ) : ℂ)) := (rfl)

/-- Fourth shear pathway source $S_4 = \bar{A}_{xx} i k \hat{v}$. -/
theorem shearSource_three (k : ℝ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
    (uHat vHat AyyHat : ℝ → ℂ) (y : ℝ) :
    shearSource k Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat 3 y =
      (AxxBar y : ℂ) * (Complex.I * (k : ℂ) * vHat y) := (rfl)

/-- Pathway normal-stress contribution $\hat{\tau}_N^{(j)} = \frac{1 - \beta}{Wi}
\frac{N_j}{\Lambda}$. -/
def pathwayNormalStress (β Wi k : ℝ) (σ : ℂ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
    (uHat vHat AxyHat : ℝ → ℂ) (j : Fin 4) (y : ℝ) : ℂ :=
  (((1 - β) / Wi : ℝ) : ℂ) *
    (normalSource k Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y /
      responseFactor Wi k σ Ubar y)

/-- Definitional unfolding of `pathwayNormalStress`. -/
theorem pathwayNormalStress_def :
    pathwayNormalStress = fun β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y ↦
      (((1 - β) / Wi : ℝ) : ℂ) *
        (normalSource k Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y /
          responseFactor Wi k σ Ubar y) := (rfl)

/-- Evaluation of `pathwayNormalStress`. -/
@[simp] theorem pathwayNormalStress_apply (β Wi k : ℝ) (σ : ℂ)
    (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ) (uHat vHat AxyHat : ℝ → ℂ)
    (j : Fin 4) (y : ℝ) :
    pathwayNormalStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y =
      (((1 - β) / Wi : ℝ) : ℂ) *
        (normalSource k Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y /
          responseFactor Wi k σ Ubar y) := (rfl)

/-- Pathway shear-stress contribution $\hat{\tau}_S^{(j)} = \frac{1 - \beta}{Wi}
\frac{S_j}{\Lambda}$. -/
def pathwayShearStress (β Wi k : ℝ) (σ : ℂ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
    (uHat vHat AyyHat : ℝ → ℂ) (j : Fin 4) (y : ℝ) : ℂ :=
  (((1 - β) / Wi : ℝ) : ℂ) *
    (shearSource k Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y /
      responseFactor Wi k σ Ubar y)

/-- Definitional unfolding of `pathwayShearStress`. -/
theorem pathwayShearStress_def :
    pathwayShearStress = fun β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y ↦
      (((1 - β) / Wi : ℝ) : ℂ) *
        (shearSource k Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y /
          responseFactor Wi k σ Ubar y) := (rfl)

/-- Evaluation of `pathwayShearStress`. -/
@[simp] theorem pathwayShearStress_apply (β Wi k : ℝ) (σ : ℂ)
    (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ) (uHat vHat AyyHat : ℝ → ℂ)
    (j : Fin 4) (y : ℝ) :
    pathwayShearStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y =
      (((1 - β) / Wi : ℝ) : ℂ) *
        (shearSource k Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y /
          responseFactor Wi k σ Ubar y) := (rfl)

private lemma deriv_uHat_eq_div_of_divFree {y₁ y₂ k : ℝ} {uHat vHat : ℝ → ℂ} {y : ℝ}
    (hk : k ≠ 0) (hu : DifferentiableOn ℝ uHat (Ioo y₁ y₂))
    (hdv : DifferentiableOn ℝ (deriv vHat) (Ioo y₁ y₂))
    (hdiv : IsDivergenceFreeModeOn y₁ y₂ k uHat vHat) (hy : y ∈ Ioo y₁ y₂) :
    (Complex.I / (k : ℂ)) * deriv (deriv vHat) y = deriv uHat y := by
  have hnhds : Ioo y₁ y₂ ∈ nhds y := isOpen_Ioo.mem_nhds hy
  have huAt : DifferentiableAt ℝ uHat y := hu.differentiableAt hnhds
  have hdvAt : DifferentiableAt ℝ (deriv vHat) y := hdv.differentiableAt hnhds
  have hsum : HasDerivAt (fun s ↦ Complex.I * (k : ℂ) * uHat s + deriv vHat s)
      (Complex.I * (k : ℂ) * deriv uHat y + deriv (deriv vHat) y) y :=
    (huAt.hasDerivAt.const_mul (Complex.I * (k : ℂ))).add hdvAt.hasDerivAt
  have heq : (fun s ↦ Complex.I * (k : ℂ) * uHat s + deriv vHat s) =ᶠ[nhds y]
      fun _ ↦ (0 : ℂ) := by
    filter_upwards [hnhds] with s hs
    exact (isDivergenceFreeModeOn_iff y₁ y₂ k uHat vHat).mp hdiv s (Ioo_subset_Icc_self hs)
  have hderivZero : Complex.I * (k : ℂ) * deriv uHat y + deriv (deriv vHat) y = 0 := by
    rw [← hsum.deriv, heq.deriv_eq, deriv_const]
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hd : deriv (deriv vHat) y = -(Complex.I * (k : ℂ) * deriv uHat y) :=
    eq_neg_of_add_eq_zero_right hderivZero
  rw [hd]
  calc
    (Complex.I / (k : ℂ)) * -(Complex.I * (k : ℂ) * deriv uHat y)
        = -(Complex.I * Complex.I) * ((k : ℂ) / (k : ℂ)) * deriv uHat y := by ring
    _ = deriv uHat y := by simp [hkC]

/-- Normal-stress-difference pathway balance $\Lambda (\hat{A}_{xx} - \hat{A}_{yy}) =
\sum_{j=1}^4 N_j$ from the linearized conformation equations. -/
theorem conformation_normal_pathway_balance {y₁ y₂ Wi k : ℝ} {σ : ℂ}
    {Ubar AxxBar AxyBar AyyBar : ℝ → ℝ} {uHat vHat AxxHat AxyHat AyyHat : ℝ → ℂ}
    (hconf : SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ Ubar AxxBar AxyBar AyyBar
      uHat vHat AxxHat AxyHat AyyHat)
    {y : ℝ} (hy : y ∈ Icc y₁ y₂) :
    responseFactor Wi k σ Ubar y * (AxxHat y - AyyHat y) =
      ∑ j : Fin 4, normalSource k Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y := by
  rw [satisfiesLinearizedConformationOn_iff] at hconf
  obtain ⟨hxx, _, hyy⟩ := hconf y hy
  rw [Fin.sum_univ_four, normalSource_zero, normalSource_one, normalSource_two,
    normalSource_three, responseFactor_apply, convectiveRate_apply]
  calc
    (σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)) * (AxxHat y - AyyHat y)
        = (σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)) * AxxHat y -
            (σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)) * AyyHat y := by ring
    _ = (2 * ((deriv Ubar y : ℝ) : ℂ) * AxyHat y + 2 * (AxyBar y : ℂ) * deriv uHat y -
            2 * (AxxBar y : ℂ) * deriv vHat y - vHat y * ((deriv AxxBar y : ℝ) : ℂ)) -
          (2 * (AxyBar y : ℂ) * (Complex.I * (k : ℂ) * vHat y) +
            2 * (AyyBar y : ℂ) * deriv vHat y) := by rw [hxx, hyy]
    _ = 2 * ((deriv Ubar y : ℝ) : ℂ) * AxyHat y +
          2 * (AxyBar y : ℂ) * (deriv uHat y - Complex.I * (k : ℂ) * vHat y) +
          -2 * ((AxxBar y : ℂ) + (AyyBar y : ℂ)) * deriv vHat y +
          -(vHat y * ((deriv AxxBar y : ℝ) : ℂ)) := by ring

/-- Shear-stress pathway balance $\Lambda \hat{A}_{xy} = \sum_{j=1}^4 S_j$ from the linearized
conformation equations. -/
theorem conformation_shear_pathway_balance {y₁ y₂ Wi k : ℝ} {σ : ℂ}
    {Ubar AxxBar AxyBar AyyBar : ℝ → ℝ} {uHat vHat AxxHat AxyHat AyyHat : ℝ → ℂ}
    (hconf : SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ Ubar AxxBar AxyBar AyyBar
      uHat vHat AxxHat AxyHat AyyHat)
    {y : ℝ} (hy : y ∈ Icc y₁ y₂) :
    responseFactor Wi k σ Ubar y * AxyHat y =
      ∑ j : Fin 4, shearSource k Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y := by
  rw [satisfiesLinearizedConformationOn_iff] at hconf
  obtain ⟨_, hxy, _⟩ := hconf y hy
  rw [Fin.sum_univ_four, shearSource_zero, shearSource_one, shearSource_two, shearSource_three,
    responseFactor_apply, convectiveRate_apply]
  calc
    (σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)) * AxyHat y
        = ((deriv Ubar y : ℝ) : ℂ) * AyyHat y + (AyyBar y : ℂ) * deriv uHat y -
            vHat y * ((deriv AxyBar y : ℝ) : ℂ) +
            (AxxBar y : ℂ) * (Complex.I * (k : ℂ) * vHat y) := hxy
    _ = ((deriv Ubar y : ℝ) : ℂ) * AyyHat y + (AyyBar y : ℂ) * deriv uHat y +
          -(vHat y * ((deriv AxyBar y : ℝ) : ℂ)) +
          (AxxBar y : ℂ) * (Complex.I * (k : ℂ) * vHat y) := by ring

/-- Normal-stress-difference pathway balance derived from the eliminated-$\hat{u}$ conformation
equations using incompressibility on $(y_1, y_2)$. -/
theorem eliminatedConformation_normal_pathway_balance {y₁ y₂ Wi k : ℝ} {σ : ℂ}
    {Ubar AxxBar AxyBar AyyBar : ℝ → ℝ} {uHat vHat AxxHat AxyHat AyyHat : ℝ → ℂ}
    (hk : k ≠ 0) (hu : DifferentiableOn ℝ uHat (Ioo y₁ y₂))
    (hdv : DifferentiableOn ℝ (deriv vHat) (Ioo y₁ y₂))
    (hdiv : IsDivergenceFreeModeOn y₁ y₂ k uHat vHat)
    (helim : SatisfiesEliminatedConformationOn y₁ y₂ Wi k σ Ubar AxxBar AxyBar AyyBar
      vHat AxxHat AxyHat AyyHat)
    {y : ℝ} (hy : y ∈ Ioo y₁ y₂) :
    responseFactor Wi k σ Ubar y * (AxxHat y - AyyHat y) =
      ∑ j : Fin 4, normalSource k Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y := by
  rw [satisfiesEliminatedConformationOn_iff] at helim
  obtain ⟨hxx, _, hyy, _⟩ := helim y (Ioo_subset_Icc_self hy)
  have hdu := deriv_uHat_eq_div_of_divFree hk hu hdv hdiv hy
  rw [Fin.sum_univ_four, normalSource_zero, normalSource_one, normalSource_two,
    normalSource_three, responseFactor_apply, convectiveRate_apply]
  have h1 : (σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)) * AxxHat y =
      2 * ((deriv Ubar y : ℝ) : ℂ) * AxyHat y + 2 * (AxyBar y : ℂ) * deriv uHat y -
        2 * (AxxBar y : ℂ) * deriv vHat y - vHat y * ((deriv AxxBar y : ℝ) : ℂ) := by
    calc
      (σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)) * AxxHat y
          = σ * AxxHat y + (Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)) *
              AxxHat y := by ring
      _ = 2 * ((deriv Ubar y : ℝ) : ℂ) * AxyHat y +
            2 * (AxyBar y : ℂ) * ((Complex.I / (k : ℂ)) * deriv (deriv vHat) y) -
            2 * (AxxBar y : ℂ) * deriv vHat y - vHat y * ((deriv AxxBar y : ℝ) : ℂ) := by
          rw [hxx]; ring
      _ = _ := by rw [hdu]
  have h2 : (σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)) * AyyHat y =
      2 * (AxyBar y : ℂ) * (Complex.I * (k : ℂ) * vHat y) +
        2 * (AyyBar y : ℂ) * deriv vHat y := by
    calc
      (σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)) * AyyHat y
          = σ * AyyHat y + (Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)) *
              AyyHat y := by ring
      _ = _ := by rw [hyy]; ring
  calc
    (σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)) * (AxxHat y - AyyHat y)
        = (σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)) * AxxHat y -
            (σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)) * AyyHat y := by ring
    _ = _ := by rw [h1, h2]; ring

/-- Shear-stress pathway balance derived from the eliminated-$\hat{u}$ conformation equation using
incompressibility on $(y_1, y_2)$. -/
theorem eliminatedConformation_shear_pathway_balance {y₁ y₂ Wi k : ℝ} {σ : ℂ}
    {Ubar AxxBar AxyBar AyyBar : ℝ → ℝ} {uHat vHat AxxHat AxyHat AyyHat : ℝ → ℂ}
    (hk : k ≠ 0) (hu : DifferentiableOn ℝ uHat (Ioo y₁ y₂))
    (hdv : DifferentiableOn ℝ (deriv vHat) (Ioo y₁ y₂))
    (hdiv : IsDivergenceFreeModeOn y₁ y₂ k uHat vHat)
    (helim : SatisfiesEliminatedConformationOn y₁ y₂ Wi k σ Ubar AxxBar AxyBar AyyBar
      vHat AxxHat AxyHat AyyHat)
    {y : ℝ} (hy : y ∈ Ioo y₁ y₂) :
    responseFactor Wi k σ Ubar y * AxyHat y =
      ∑ j : Fin 4, shearSource k Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y := by
  rw [satisfiesEliminatedConformationOn_iff] at helim
  obtain ⟨_, hxy, _, _⟩ := helim y (Ioo_subset_Icc_self hy)
  have hdu := deriv_uHat_eq_div_of_divFree hk hu hdv hdiv hy
  rw [Fin.sum_univ_four, shearSource_zero, shearSource_one, shearSource_two, shearSource_three,
    responseFactor_apply, convectiveRate_apply]
  calc
    (σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)) * AxyHat y
        = σ * AxyHat y + (Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)) *
            AxyHat y := by ring
    _ = ((deriv Ubar y : ℝ) : ℂ) * AyyHat y +
          (AyyBar y : ℂ) * ((Complex.I / (k : ℂ)) * deriv (deriv vHat) y) +
          -(vHat y * ((deriv AxyBar y : ℝ) : ℂ)) +
          (AxxBar y : ℂ) * (Complex.I * (k : ℂ) * vHat y) := by rw [hxy]; ring
    _ = _ := by rw [hdu]

/-- Additive normal-stress pathway decomposition $\hat{\tau}_{p,xx} - \hat{\tau}_{p,yy} =
\sum_{j=1}^4 \hat{\tau}_N^{(j)}$ whenever $\Lambda(y) \neq 0$. -/
theorem pathwayNormalStress_sum {y₁ y₂ β Wi k : ℝ} {σ : ℂ}
    {Ubar AxxBar AxyBar AyyBar : ℝ → ℝ} {uHat vHat AxxHat AxyHat AyyHat : ℝ → ℂ}
    (hconf : SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ Ubar AxxBar AxyBar AyyBar
      uHat vHat AxxHat AxyHat AyyHat)
    {y : ℝ} (hy : y ∈ Icc y₁ y₂) (hlam : responseFactor Wi k σ Ubar y ≠ 0) :
    polymerStressComp β Wi (AxxHat y) - polymerStressComp β Wi (AyyHat y) =
      ∑ j : Fin 4,
        pathwayNormalStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y := by
  have hbal := conformation_normal_pathway_balance hconf hy
  have hdiff : AxxHat y - AyyHat y =
      (∑ j : Fin 4, normalSource k Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y) /
        responseFactor Wi k σ Ubar y :=
    (eq_div_iff hlam).mpr (by rw [mul_comm, hbal])
  simp only [pathwayNormalStress_apply, polymerStressComp_apply]
  rw [← Finset.mul_sum, ← Finset.sum_div, ← hdiff, mul_sub]

/-- Additive shear-stress pathway decomposition $\hat{\tau}_{p,xy} =
\sum_{j=1}^4 \hat{\tau}_S^{(j)}$ whenever $\Lambda(y) \neq 0$. -/
theorem pathwayShearStress_sum {y₁ y₂ β Wi k : ℝ} {σ : ℂ}
    {Ubar AxxBar AxyBar AyyBar : ℝ → ℝ} {uHat vHat AxxHat AxyHat AyyHat : ℝ → ℂ}
    (hconf : SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ Ubar AxxBar AxyBar AyyBar
      uHat vHat AxxHat AxyHat AyyHat)
    {y : ℝ} (hy : y ∈ Icc y₁ y₂) (hlam : responseFactor Wi k σ Ubar y ≠ 0) :
    polymerStressComp β Wi (AxyHat y) =
      ∑ j : Fin 4,
        pathwayShearStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y := by
  have hbal := conformation_shear_pathway_balance hconf hy
  have haxy : AxyHat y =
      (∑ j : Fin 4, shearSource k Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y) /
        responseFactor Wi k σ Ubar y :=
    (eq_div_iff hlam).mpr (by rw [mul_comm, hbal])
  simp only [pathwayShearStress_apply, polymerStressComp_apply]
  rw [← Finset.mul_sum, ← Finset.sum_div, ← haxy]

/-! ### 3. Effective Deformations, Local Work Densities, and Non-Vacuity -/

/-- Effective normal deformation amplitude $\hat{d}_N = -i k \hat{u}$. -/
def effectiveDeformN (k : ℝ) (uHat : ℝ → ℂ) (y : ℝ) : ℂ :=
  -Complex.I * (k : ℂ) * uHat y

/-- Definitional unfolding of `effectiveDeformN`. -/
theorem effectiveDeformN_def :
    effectiveDeformN = fun (k : ℝ) uHat y ↦ -Complex.I * (k : ℂ) * uHat y := (rfl)

/-- Evaluation of `effectiveDeformN`. -/
@[simp] theorem effectiveDeformN_apply (k : ℝ) (uHat : ℝ → ℂ) (y : ℝ) :
    effectiveDeformN k uHat y = -Complex.I * (k : ℂ) * uHat y := (rfl)

/-- Effective shear deformation amplitude $\hat{d}_S = -\hat{\gamma}$. -/
def effectiveDeformS (k : ℝ) (uHat vHat : ℝ → ℂ) (y : ℝ) : ℂ :=
  -shearRate k uHat vHat y

/-- Definitional unfolding of `effectiveDeformS`. -/
theorem effectiveDeformS_def :
    effectiveDeformS = fun k uHat vHat y ↦ -shearRate k uHat vHat y := (rfl)

/-- Evaluation of `effectiveDeformS`. -/
@[simp] theorem effectiveDeformS_apply (k : ℝ) (uHat vHat : ℝ → ℂ) (y : ℝ) :
    effectiveDeformS k uHat vHat y = -shearRate k uHat vHat y := (rfl)

/-- Local normal-pathway work density $w_{Nj} = \mathrm{Re}[(\hat{d}_N)^* \hat{\tau}_N^{(j)}]$. -/
def normalWorkDensity (β Wi k : ℝ) (σ : ℂ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
    (uHat vHat AxyHat : ℝ → ℂ) (j : Fin 4) (y : ℝ) : ℝ :=
  (starRingEnd ℂ (effectiveDeformN k uHat y) *
    pathwayNormalStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y).re

/-- Definitional unfolding of `normalWorkDensity`. -/
theorem normalWorkDensity_def :
    normalWorkDensity = fun β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y ↦
      (starRingEnd ℂ (effectiveDeformN k uHat y) *
        pathwayNormalStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y).re :=
  (rfl)

/-- Evaluation of `normalWorkDensity`. -/
@[simp] theorem normalWorkDensity_apply (β Wi k : ℝ) (σ : ℂ)
    (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ) (uHat vHat AxyHat : ℝ → ℂ)
    (j : Fin 4) (y : ℝ) :
    normalWorkDensity β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y =
      (starRingEnd ℂ (effectiveDeformN k uHat y) *
        pathwayNormalStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AxyHat j y).re :=
  (rfl)

/-- Local shear-pathway work density $w_{Sj} = \mathrm{Re}[(\hat{d}_S)^* \hat{\tau}_S^{(j)}]$. -/
def shearWorkDensity (β Wi k : ℝ) (σ : ℂ) (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ)
    (uHat vHat AyyHat : ℝ → ℂ) (j : Fin 4) (y : ℝ) : ℝ :=
  (starRingEnd ℂ (effectiveDeformS k uHat vHat y) *
    pathwayShearStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y).re

/-- Definitional unfolding of `shearWorkDensity`. -/
theorem shearWorkDensity_def :
    shearWorkDensity = fun β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y ↦
      (starRingEnd ℂ (effectiveDeformS k uHat vHat y) *
        pathwayShearStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y).re :=
  (rfl)

/-- Evaluation of `shearWorkDensity`. -/
@[simp] theorem shearWorkDensity_apply (β Wi k : ℝ) (σ : ℂ)
    (Ubar AxxBar AxyBar AyyBar : ℝ → ℝ) (uHat vHat AyyHat : ℝ → ℂ)
    (j : Fin 4) (y : ℝ) :
    shearWorkDensity β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y =
      (starRingEnd ℂ (effectiveDeformS k uHat vHat y) *
        pathwayShearStress β Wi k σ Ubar AxxBar AxyBar AyyBar uHat vHat AyyHat j y).re :=
  (rfl)

/-- Conjugation identity $(\hat{d}_N)^* = i k \hat{u}^*$ for the effective normal
deformation. -/
theorem star_effectiveDeformN_eq (k : ℝ) (uHat : ℝ → ℂ) (y : ℝ) :
    starRingEnd ℂ (effectiveDeformN k uHat y) =
      Complex.I * (k : ℂ) * starRingEnd ℂ (uHat y) := by
  simp [effectiveDeformN_apply]

/-- Sign identity $\mathrm{Re}[(\hat{d}_S)^* \tau] = -\mathrm{Re}(\hat{\gamma}^* \tau)$ for
the effective shear deformation. -/
theorem star_effectiveDeformS_mul_re (k : ℝ) (uHat vHat : ℝ → ℂ) (y : ℝ) (τ : ℂ) :
    (starRingEnd ℂ (effectiveDeformS k uHat vHat y) * τ).re =
      -(starRingEnd ℂ (shearRate k uHat vHat y) * τ).re := by
  rw [effectiveDeformS_apply, map_neg, neg_mul, Complex.neg_re]

/-- Joint non-vacuity of `IsDivergenceFreeModeOn`, `SatisfiesLinearizedConformationOn`,
`pathwayNormalStress_sum`, and `pathwayShearStress_sum` on `[0, 2]` for the Poiseuille/Oldroyd-B
base state (`Wi = 1`, $\beta = 1/2$, $k = 1$, $\sigma = 0$) with non-zero velocity, conformation,
and pathway stress fields. -/
theorem poiseuille_conformation_pathway_sum_witness :
    ∃ (uHat vHat AxxHat AxyHat AyyHat : ℝ → ℂ),
      uHat 0 ≠ 0 ∧ vHat 0 ≠ 0 ∧ AyyHat 0 ≠ 0 ∧ AxyHat 0 ≠ 0 ∧ AxxHat 0 - AyyHat 0 ≠ 0 ∧
      IsDivergenceFreeModeOn 0 2 1 uHat vHat ∧
      SatisfiesLinearizedConformationOn 0 2 1 1 0
        poiseuilleBaseVel (baseAxx 1) (baseAxy 1) (baseAyy 1)
        uHat vHat AxxHat AxyHat AyyHat ∧
      (∀ y ∈ Icc (0 : ℝ) 2,
        polymerStressComp (1 / 2) 1 (AxxHat y) - polymerStressComp (1 / 2) 1 (AyyHat y) =
          ∑ j : Fin 4,
            pathwayNormalStress (1 / 2) 1 1 0
              poiseuilleBaseVel (baseAxx 1) (baseAxy 1) (baseAyy 1) uHat vHat AxyHat j y) ∧
      (∀ y ∈ Icc (0 : ℝ) 2,
        polymerStressComp (1 / 2) 1 (AxyHat y) =
          ∑ j : Fin 4,
            pathwayShearStress (1 / 2) 1 1 0
              poiseuilleBaseVel (baseAxx 1) (baseAxy 1) (baseAyy 1) uHat vHat AyyHat j y) := by
  let uHat : ℝ → ℂ := fun _ ↦ 1
  let vHat : ℝ → ℂ := fun y ↦ 1 - Complex.I * (y : ℂ)
  let lam : ℝ → ℂ := fun y ↦ responseFactor 1 1 0 poiseuilleBaseVel y
  have hlam_ne : ∀ y : ℝ, lam y ≠ 0 := fun y hy ↦ by
    have hre : (lam y).re = 0 := by rw [hy, Complex.zero_re]
    simp [lam, responseFactor_apply, convectiveRate_apply] at hre
  let AyyHat : ℝ → ℂ := fun y ↦
    (2 * (baseAxy 1 y : ℂ) * (Complex.I * (1 : ℝ) * vHat y) +
      2 * (baseAyy 1 y : ℂ) * deriv vHat y) / lam y
  let AxyHat : ℝ → ℂ := fun y ↦
    (((deriv poiseuilleBaseVel y : ℝ) : ℂ) * AyyHat y +
      (baseAyy 1 y : ℂ) * deriv uHat y -
      vHat y * ((deriv (baseAxy 1) y : ℝ) : ℂ) +
      (baseAxx 1 y : ℂ) * (Complex.I * (1 : ℝ) * vHat y)) / lam y
  let AxxHat : ℝ → ℂ := fun y ↦
    (2 * ((deriv poiseuilleBaseVel y : ℝ) : ℂ) * AxyHat y +
      2 * (baseAxy 1 y : ℂ) * deriv uHat y -
      2 * (baseAxx 1 y : ℂ) * deriv vHat y -
      vHat y * ((deriv (baseAxx 1) y : ℝ) : ℂ)) / lam y
  have hdu : ∀ y : ℝ, deriv uHat y = 0 := fun y ↦ deriv_const y (1 : ℂ)
  have hdv : ∀ y : ℝ, deriv vHat y = -Complex.I := fun y ↦ by
    have hv : HasDerivAt vHat (0 - Complex.I * 1) y := by
      have hid := (hasDerivAt_id y).ofReal_comp
      simpa [vHat] using (hasDerivAt_const y (1 : ℂ)).fun_sub (hid.const_mul Complex.I)
    simpa using hv.deriv
  have hlam0 : lam 0 = 1 := by
    simp [lam, responseFactor_apply, convectiveRate_apply, poiseuilleBaseVel_apply]
  have hU0 : deriv poiseuilleBaseVel 0 = 2 := by
    have h : HasDerivAt poiseuilleBaseVel (1 * (2 - 0) + 0 * (0 - 1)) 0 := by
      simpa [poiseuilleBaseVel_def] using
        (hasDerivAt_id (0 : ℝ)).fun_mul ((hasDerivAt_const (0 : ℝ) 2).fun_sub (hasDerivAt_id 0))
    simpa using h.deriv
  have hAxy0 : deriv (baseAxy 1) 0 = -2 := by
    have h : HasDerivAt (baseAxy 1) ((0 - 2 * 1) * 1) 0 := by
      simpa [baseAxy_def] using
        ((hasDerivAt_const (0 : ℝ) 2).fun_sub ((hasDerivAt_id 0).const_mul 2)).mul_const (1 : ℝ)
    simpa using h.deriv
  have hAxx0 : deriv (baseAxx 1) 0 = -16 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (2 - 2 * s) * 1) ((0 - 2 * 1) * 1) 0 := by
      simpa using
        ((hasDerivAt_const (0 : ℝ) 2).fun_sub ((hasDerivAt_id 0).const_mul 2)).mul_const (1 : ℝ)
    have hfn : (fun s : ℝ ↦ 2 * (((2 - 2 * s) * 1) * ((2 - 2 * s) * 1)) + 1) = baseAxx 1 := by
      ext s; rw [baseAxx_apply]; ring
    have h : HasDerivAt (baseAxx 1) (2 * ((0 - 2 * 1) * 1 * ((2 - 2 * 0) * 1) +
        ((2 - 2 * 0) * 1) * ((0 - 2 * 1) * 1))) 0 := by
      rw [← hfn]; exact ((hlin.fun_mul hlin).const_mul 2).add_const 1
    rw [h.deriv]; norm_num
  have hAyy_val : AyyHat 0 = 2 * Complex.I := by
    dsimp only [AyyHat]; rw [hlam0, hdv 0]; simp [vHat, baseAxy_apply, baseAyy_apply]; ring
  have hAxy_val : AxyHat 0 = 2 + 13 * Complex.I := by
    dsimp only [AxyHat]; rw [hlam0, hU0, hdu 0, hAxy0, hAyy_val]
    simp [vHat, baseAxx_apply, baseAyy_apply]; ring
  have hAxx_val : AxxHat 0 - AyyHat 0 = 24 + 68 * Complex.I := by
    have hxx : AxxHat 0 = 24 + 70 * Complex.I := by
      dsimp only [AxxHat]; rw [hlam0, hU0, hdu 0, hdv 0, hAxx0, hAxy_val]
      simp [vHat, baseAxx_apply, baseAxy_apply]; ring
    rw [hxx, hAyy_val]; ring
  have hdiv : IsDivergenceFreeModeOn 0 2 1 uHat vHat := by
    rw [isDivergenceFreeModeOn_iff]; intro y _
    simp only [uHat, hdv y, Complex.ofReal_one, mul_one]; ring
  have hconf : SatisfiesLinearizedConformationOn 0 2 1 1 0
      poiseuilleBaseVel (baseAxx 1) (baseAxy 1) (baseAyy 1)
      uHat vHat AxxHat AxyHat AyyHat := by
    rw [satisfiesLinearizedConformationOn_iff]; intro y _
    have hl : (0 : ℂ) + Complex.I * ((1 : ℝ) : ℂ) * (poiseuilleBaseVel y : ℂ) +
        (((1 : ℝ)⁻¹ : ℝ) : ℂ) = lam y := by
      simp [lam, responseFactor_apply, convectiveRate_apply]
    rw [hl]
    exact ⟨mul_div_cancel₀ _ (hlam_ne y), mul_div_cancel₀ _ (hlam_ne y),
      mul_div_cancel₀ _ (hlam_ne y)⟩
  refine ⟨uHat, vHat, AxxHat, AxyHat, AyyHat, ?_, ?_, ?_, ?_, ?_, hdiv, hconf, ?_, ?_⟩
  · simp [uHat]
  · simp [vHat]
  · rw [hAyy_val]; intro h; have him := congr_arg Complex.im h; norm_num at him
  · rw [hAxy_val]; intro h; have hre := congr_arg Complex.re h; norm_num at hre
  · rw [hAxx_val]; intro h; have hre := congr_arg Complex.re h; norm_num at hre
  · intro y hy; exact pathwayNormalStress_sum hconf hy (hlam_ne y)
  · intro y hy; exact pathwayShearStress_sum hconf hy (hlam_ne y)

end Papers.arxiv_2610_02474
