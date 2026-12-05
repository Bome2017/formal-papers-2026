module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Huet, Ilaria Prosdocimi, "Orthogonal
   parametrisations of Extreme-Value distributions", arXiv:2602.16283,
   https://arxiv.org/abs/2602.16283. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Gumbel.Basic
public import TauCeti.Probability.Distributions.Gumbel.PDF
public import TauCeti.Probability.Distributions.GeneralizedExtremeValue.Basic
public import TauCeti.Probability.Distributions.GeneralizedExtremeValue.PDF
public import TauCeti.Probability.Distributions.GeneralizedPareto.Basic
public import TauCeti.Probability.Distributions.GeneralizedPareto.PDF
public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Preliminaries for Orthogonal Parametrisations of Extreme-Value Distributions

This module formalizes Section 2 (Preliminaries), together with the two-parameter GEV
distribution (`GEV_2`) and three-parameter Generalized Pareto (`GP`) definitions used in
Section 3 and the appendices of Nathan Huet and Ilaria Prosdocimi, *Orthogonal parametrisations
of Extreme-Value distributions* (`arXiv:2602.16283`).

## Main contents

- **Extreme-value distributions**: Bridge formulas matching the paper's density conventions for
  the Gumbel and Generalised Extreme-Value (GEV) distributions on `TauCeti.Probability`
  carriers, definitions and basic properties of the two-parameter distribution `gev2Measure`
  (`μ = σ / ξ`) and `gev2PDFReal`, and definitions of the three-parameter shifted Generalized
  Pareto distribution `gp3Measure` and `gp3PDFReal`.
- **Cox–Reid orthogonal parametrisation**: Definition of `IsCoxReidOrthogonalMatrix`, the block
  reparametrisation Jacobian `reparamJacobian`, its bridge to `InformationTheory.fisherMatrix`,
  the chain-rule PDE system (`coxReid_orthogonality_iff_pde`) and its one- and two-nuisance
  corollaries (`coxReid_pde_one_iff`, `coxReid_pde_two_iff`, `coxReid_pde_two_cramer`), and the
  local-orthogonality witness (`exists_coxReidOrthogonal_not_mutuallyOrthogonal`).

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2602_16283

open MeasureTheory
open scoped Matrix

public section

/-! ### Extreme-value distributions -/

/-- The Gumbel probability density function in the paper's parametrisation
`f^{Gumbel}(x; μ, σ) = (1 / σ) exp(-(x - μ)/σ) exp(-exp(-(x - μ)/σ))` for `0 < σ`. -/
theorem gumbel_pdf_eq_of_pos {σ : ℝ} (hσ : 0 < σ) (μ x : ℝ) :
    TauCeti.Probability.gumbelPDFReal μ σ x =
      (1 / σ) * Real.exp (-((x - μ) / σ)) * Real.exp (-Real.exp (-((x - μ) / σ))) := by
  rw [TauCeti.Probability.gumbelPDFReal_of_pos hσ]
  ring

/-- The GEV probability density function for non-zero shape `ξ ≠ 0` on its support
`1 + ξ ((x - μ) / σ) > 0`, written with the paper's exponents `-((ξ + 1) / ξ)` and `-1 / ξ`. -/
theorem gev_pdf_eq_of_shape_ne_zero {σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) {μ x : ℝ}
    (hx : 0 < 1 + ξ * ((x - μ) / σ)) :
    TauCeti.Probability.generalizedExtremeValuePDFReal μ σ ξ x =
      (1 / σ) * (1 + ξ * ((x - μ) / σ)) ^ (-((ξ + 1) / ξ)) *
        Real.exp (-((1 + ξ * ((x - μ) / σ)) ^ (-1 / ξ))) := by
  rw [TauCeti.Probability.generalizedExtremeValuePDFReal_of_shape_ne_zero hξ hσ hx]
  have hexp1 : -ξ⁻¹ - 1 = -((ξ + 1) / ξ) := by
    field_simp [hξ]
    ring
  have hexp2 : -ξ⁻¹ = -1 / ξ := by
    field_simp [hξ]
  rw [hexp1, hexp2]
  ring

/-- The two-parameter GEV distribution `GEV₂(σ, ξ)` obtained by fixing the boundary `B = 0`,
which sets the location parameter to `μ = σ / ξ`. -/
noncomputable def gev2Measure (σ ξ : ℝ) : Measure ℝ :=
  TauCeti.Probability.generalizedExtremeValueMeasure (σ / ξ) σ ξ

/-- Definitional unfolding of `gev2Measure`. -/
theorem gev2Measure_def (σ ξ : ℝ) :
    gev2Measure σ ξ = TauCeti.Probability.generalizedExtremeValueMeasure (σ / ξ) σ ξ := by
  rfl

/-- The real-valued probability density function `f^{GEV₂}(x; σ, ξ)` of `GEV₂(σ, ξ)`. -/
noncomputable def gev2PDFReal (σ ξ x : ℝ) : ℝ :=
  TauCeti.Probability.generalizedExtremeValuePDFReal (σ / ξ) σ ξ x

/-- Definitional unfolding of `gev2PDFReal`. -/
theorem gev2PDFReal_def (σ ξ x : ℝ) :
    gev2PDFReal σ ξ x = TauCeti.Probability.generalizedExtremeValuePDFReal (σ / ξ) σ ξ x := by
  rfl

/-- `gev2Measure σ ξ` is a probability measure whenever `0 < σ`. -/
theorem gev2Measure_isProbabilityMeasure {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    IsProbabilityMeasure (gev2Measure σ ξ) :=
  TauCeti.Probability.isProbabilityMeasure_generalizedExtremeValueMeasure hσ (σ / ξ) ξ

/-- `gev2PDFReal` is everywhere nonnegative. -/
theorem gev2PDFReal_nonneg (σ ξ x : ℝ) : 0 ≤ gev2PDFReal σ ξ x :=
  TauCeti.Probability.generalizedExtremeValuePDFReal_nonneg (σ / ξ) σ ξ x

private lemma one_add_gev2_arg {σ ξ : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) (x : ℝ) :
    1 + ξ * ((x - σ / ξ) / σ) = ξ * x / σ := by
  have hσ0 : σ ≠ 0 := hσ.ne'
  field_simp [hσ0, hξ]
  ring

/-- Explicit formula for `gev2PDFReal σ ξ x` on the support `0 < ξ * x / σ` when `0 < σ` and
`ξ ≠ 0`. -/
theorem gev2PDFReal_eq_of_pos {σ ξ x : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) (hx : 0 < ξ * x / σ) :
    gev2PDFReal σ ξ x =
      (1 / σ) * (ξ * x / σ) ^ (-1 - 1 / ξ) * Real.exp (-((ξ * x / σ) ^ (-1 / ξ))) := by
  have harg : 1 + ξ * ((x - σ / ξ) / σ) = ξ * x / σ := one_add_gev2_arg hσ hξ x
  have hx' : 0 < 1 + ξ * ((x - σ / ξ) / σ) := by rwa [harg]
  rw [gev2PDFReal_def, gev_pdf_eq_of_shape_ne_zero hσ hξ hx', harg]
  have hexp : -((ξ + 1) / ξ) = -1 - 1 / ξ := by
    field_simp [hξ]
    ring
  rw [hexp]

/-- Explicit formula for `gev2PDFReal σ ξ x` when `0 < σ`, `0 < ξ`, and `0 < x`. -/
theorem gev2PDFReal_eq_of_pos_shape {σ ξ x : ℝ} (hσ : 0 < σ) (hξ : 0 < ξ) (hx : 0 < x) :
    gev2PDFReal σ ξ x =
      (1 / σ) * (ξ * x / σ) ^ (-1 - 1 / ξ) * Real.exp (-((ξ * x / σ) ^ (-1 / ξ))) :=
  gev2PDFReal_eq_of_pos hσ hξ.ne' (div_pos (mul_pos hξ hx) hσ)

/-- Explicit formula for `gev2PDFReal σ ξ x` when `0 < σ`, `ξ < 0`, and `x < 0`. -/
theorem gev2PDFReal_eq_of_neg_shape {σ ξ x : ℝ} (hσ : 0 < σ) (hξ : ξ < 0) (hx : x < 0) :
    gev2PDFReal σ ξ x =
      (1 / σ) * (ξ * x / σ) ^ (-1 - 1 / ξ) * Real.exp (-((ξ * x / σ) ^ (-1 / ξ))) :=
  gev2PDFReal_eq_of_pos hσ hξ.ne (div_pos (mul_pos_of_neg_of_neg hξ hx) hσ)

/-- Outside the support (`ξ * x / σ ≤ 0`), `gev2PDFReal σ ξ x` vanishes. -/
theorem gev2PDFReal_eq_zero_of_nonpos {σ ξ x : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0)
    (hx : ξ * x / σ ≤ 0) :
    gev2PDFReal σ ξ x = 0 := by
  have harg : 1 + ξ * ((x - σ / ξ) / σ) = ξ * x / σ := one_add_gev2_arg hσ hξ x
  have hnot : ¬0 < 1 + ξ * ((x - σ / ξ) / σ) := by
    rw [harg]
    exact not_lt.mpr hx
  rw [gev2PDFReal_def]
  exact TauCeti.Probability.generalizedExtremeValuePDFReal_of_shape_ne_zero_of_not_pos hξ hnot

/-- `gev2PDFReal σ ξ` is Lebesgue integrable on `ℝ`. -/
theorem integrable_gev2PDFReal (σ ξ : ℝ) : Integrable (gev2PDFReal σ ξ) :=
  TauCeti.Probability.integrable_generalizedExtremeValuePDFReal (σ / ξ) σ ξ

/-- Integrability with respect to `gev2Measure σ ξ` is equivalent to Lebesgue integrability
against `gev2PDFReal σ ξ`. -/
theorem integrable_gev2Measure_iff (σ ξ : ℝ) {g : ℝ → ℝ} :
    Integrable g (gev2Measure σ ξ) ↔ Integrable fun x ↦ gev2PDFReal σ ξ x * g x := by
  rw [gev2Measure_def, TauCeti.Probability.integrable_generalizedExtremeValueMeasure_iff]
  simp only [gev2PDFReal_def, smul_eq_mul]

/-- Integration against `gev2Measure σ ξ` reduces to Lebesgue integration against
`gev2PDFReal σ ξ`. -/
theorem integral_gev2Measure_eq (σ ξ : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂(gev2Measure σ ξ) = ∫ x, gev2PDFReal σ ξ x * g x := by
  rw [gev2Measure_def, TauCeti.Probability.integral_generalizedExtremeValueMeasure_eq]
  simp only [gev2PDFReal_def, smul_eq_mul]

/-- The three-parameter Generalised Pareto distribution `GP(μ, σ, ξ)` with threshold/location
`μ`, scale `σ`, and shape `ξ`, obtained by translating `generalizedParetoMeasure σ ξ` by `μ`. -/
noncomputable def gp3Measure (μ σ ξ : ℝ) : Measure ℝ :=
  (TauCeti.Probability.generalizedParetoMeasure σ ξ).map (fun x ↦ μ + x)

/-- Definitional unfolding of `gp3Measure`. -/
theorem gp3Measure_def (μ σ ξ : ℝ) :
    gp3Measure μ σ ξ = (TauCeti.Probability.generalizedParetoMeasure σ ξ).map (fun x ↦ μ + x) := by
  rfl

/-- The real-valued probability density function of `GP(μ, σ, ξ)`. -/
noncomputable def gp3PDFReal (μ σ ξ x : ℝ) : ℝ :=
  TauCeti.Probability.generalizedParetoPDFReal σ ξ (x - μ)

/-- Definitional unfolding of `gp3PDFReal`. -/
theorem gp3PDFReal_def (μ σ ξ x : ℝ) :
    gp3PDFReal μ σ ξ x = TauCeti.Probability.generalizedParetoPDFReal σ ξ (x - μ) := by
  rfl

/-- At threshold `μ = 0`, `gp3Measure 0 σ ξ` coincides with `generalizedParetoMeasure σ ξ`. -/
theorem gp3Measure_zero_loc (σ ξ : ℝ) :
    gp3Measure 0 σ ξ = TauCeti.Probability.generalizedParetoMeasure σ ξ := by
  rw [gp3Measure_def]
  simp

/-- `gp3Measure μ σ ξ` is a probability measure whenever `0 < σ`. -/
theorem gp3Measure_isProbabilityMeasure {σ : ℝ} (hσ : 0 < σ) (μ ξ : ℝ) :
    IsProbabilityMeasure (gp3Measure μ σ ξ) := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.generalizedParetoMeasure σ ξ) :=
    TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure hσ ξ
  have hmeas : Measurable fun x : ℝ ↦ μ + x := measurable_const.add measurable_id
  rw [gp3Measure_def]
  refine ⟨?_⟩
  rw [Measure.map_apply hmeas MeasurableSet.univ]
  simp [hprob.measure_univ]

/-- `gp3PDFReal` is everywhere nonnegative. -/
theorem gp3PDFReal_nonneg (μ σ ξ x : ℝ) : 0 ≤ gp3PDFReal μ σ ξ x :=
  TauCeti.Probability.generalizedParetoPDFReal_nonneg σ ξ (x - μ)

/-- Explicit formula for `gp3PDFReal μ σ ξ x` on its support `μ < x` and
`0 < 1 + ξ * (x - μ) / σ` when `0 < σ` and `ξ ≠ 0`. -/
theorem gp3PDFReal_eq_of_shape_ne_zero {μ σ ξ x : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) (hx : μ < x)
    (hb : 0 < 1 + ξ * (x - μ) / σ) :
    gp3PDFReal μ σ ξ x = (1 / σ) * (1 + ξ * (x - μ) / σ) ^ (-1 - 1 / ξ) := by
  rw [gp3PDFReal_def,
    TauCeti.Probability.generalizedParetoPDFReal_of_shape_ne_zero hσ hξ (sub_pos.mpr hx) hb]
  have hexp : -ξ⁻¹ - 1 = -1 - 1 / ξ := by
    field_simp [hξ]
    ring
  rw [hexp]
  ring

/-- For `x ≤ μ`, `gp3PDFReal μ σ ξ x` vanishes. -/
theorem gp3PDFReal_eq_zero_of_le {μ σ ξ x : ℝ} (hx : x ≤ μ) :
    gp3PDFReal μ σ ξ x = 0 := by
  rw [gp3PDFReal_def]
  exact TauCeti.Probability.generalizedParetoPDFReal_of_nonpos (sub_nonpos.mpr hx) σ ξ

/-- Integration of a measurable function against `gp3Measure μ σ ξ` reduces to Lebesgue
integration against `generalizedParetoPDFReal σ ξ` shifted by `μ`. -/
theorem integral_gp3Measure_eq (μ σ ξ : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ x, g x ∂(gp3Measure μ σ ξ) =
      ∫ y, TauCeti.Probability.generalizedParetoPDFReal σ ξ y * g (μ + y) := by
  have hmeas : Measurable fun x : ℝ ↦ μ + x := measurable_const.add measurable_id
  rw [gp3Measure_def, integral_map hmeas.aemeasurable hg.aestronglyMeasurable,
    TauCeti.Probability.integral_generalizedParetoMeasure_eq]
  simp only [smul_eq_mul]

/-! ### Cox–Reid orthogonal parametrisation -/

/-- A `(p + 1) × (p + 1)` Fisher information matrix `I_new` in coordinates `(ψ, λ₁, …, λ_p)` is
Cox–Reid orthogonal with respect to the interest parameter `ψ` (index `0`) when every cross
entry `I_new 0 (Fin.succ j)` vanishes for `j : Fin p`. -/
def IsCoxReidOrthogonalMatrix {p : ℕ} (I_new : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) : Prop :=
  ∀ j : Fin p, I_new 0 (Fin.succ j) = 0

/-- Definitional unfolding of `IsCoxReidOrthogonalMatrix`. -/
theorem isCoxReidOrthogonalMatrix_def {p : ℕ}
    (I_new : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    IsCoxReidOrthogonalMatrix I_new = ∀ j : Fin p, I_new 0 (Fin.succ j) = 0 := by
  rfl

/-- Characterisation of `IsCoxReidOrthogonalMatrix` by vanishing of the `0`-th row off-diagonal
entries. -/
@[simp]
theorem isCoxReidOrthogonalMatrix_iff {p : ℕ}
    (I_new : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    IsCoxReidOrthogonalMatrix I_new ↔ ∀ j : Fin p, I_new 0 (Fin.succ j) = 0 :=
  Iff.rfl

/-- Accessing the `(0, Fin.succ j)` entry from `IsCoxReidOrthogonalMatrix`. -/
theorem IsCoxReidOrthogonalMatrix.apply {p : ℕ}
    {I_new : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (h : IsCoxReidOrthogonalMatrix I_new) (j : Fin p) :
    I_new 0 (Fin.succ j) = 0 :=
  h j

/-- For a symmetric matrix `I_new`, Cox–Reid orthogonality also gives `I_new (Fin.succ j) 0 = 0`. -/
theorem IsCoxReidOrthogonalMatrix.symm_entry {p : ℕ}
    {I_new : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (h : IsCoxReidOrthogonalMatrix I_new) (hsymm : I_new.IsSymm) (j : Fin p) :
    I_new (Fin.succ j) 0 = 0 := by
  rw [hsymm.apply, h j]

/-- The `(p + 1) × (p + 1)` block Jacobian matrix of a parameter-preserving reparametrisation
`(ψ, λ) ↦ (ψ, θ̃(ψ, λ))` with `∂_ψ θ̃ = dθ_dψ` and `D_λ θ̃ = dθ_dlam`. -/
def reparamJacobian {p : ℕ} (dθ_dψ : Fin p → ℝ) (dθ_dlam : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun r c ↦
    Fin.cases
      (Fin.cases 1 (fun _ ↦ 0) c)
      (fun i ↦ Fin.cases (dθ_dψ i) (fun j ↦ dθ_dlam i j) c)
      r

/-- Definitional unfolding of `reparamJacobian`. -/
theorem reparamJacobian_def {p : ℕ} (dθ_dψ : Fin p → ℝ) (dθ_dlam : Matrix (Fin p) (Fin p) ℝ) :
    reparamJacobian dθ_dψ dθ_dlam =
      Matrix.of fun r c ↦
        Fin.cases
          (Fin.cases 1 (fun _ ↦ 0) c)
          (fun i ↦ Fin.cases (dθ_dψ i) (fun j ↦ dθ_dlam i j) c)
          r := by
  rfl

/-- Top-left `(0, 0)` entry of `reparamJacobian`. -/
@[simp]
theorem reparamJacobian_zero_zero {p : ℕ} (dθ_dψ : Fin p → ℝ)
    (dθ_dlam : Matrix (Fin p) (Fin p) ℝ) :
    reparamJacobian dθ_dψ dθ_dlam 0 0 = 1 := by
  rfl

/-- Top-right `(0, Fin.succ j)` entry of `reparamJacobian`. -/
@[simp]
theorem reparamJacobian_zero_succ {p : ℕ} (dθ_dψ : Fin p → ℝ)
    (dθ_dlam : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    reparamJacobian dθ_dψ dθ_dlam 0 (Fin.succ j) = 0 := by
  rfl

/-- Bottom-left `(Fin.succ i, 0)` entry of `reparamJacobian`. -/
@[simp]
theorem reparamJacobian_succ_zero {p : ℕ} (dθ_dψ : Fin p → ℝ)
    (dθ_dlam : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) :
    reparamJacobian dθ_dψ dθ_dlam (Fin.succ i) 0 = dθ_dψ i := by
  rfl

/-- Bottom-right `(Fin.succ i, Fin.succ j)` entry of `reparamJacobian`. -/
@[simp]
theorem reparamJacobian_succ_succ {p : ℕ} (dθ_dψ : Fin p → ℝ)
    (dθ_dlam : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    reparamJacobian dθ_dψ dθ_dlam (Fin.succ i) (Fin.succ j) = dθ_dlam i j := by
  rfl

/-- The determinant of `reparamJacobian dθ_dψ dθ_dlam` equals `dθ_dlam.det`. -/
theorem reparamJacobian_det {p : ℕ} (dθ_dψ : Fin p → ℝ) (dθ_dlam : Matrix (Fin p) (Fin p) ℝ) :
    (reparamJacobian dθ_dψ dθ_dlam).det = dθ_dlam.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hsub :
      (reparamJacobian dθ_dψ dθ_dlam).submatrix Fin.succ Fin.succ = dθ_dlam := by
    ext i j
    exact reparamJacobian_succ_succ dθ_dψ dθ_dlam i j
  simp [hsub]

/-- Reparametrising a linear score operator `S` by the block Jacobian
`J = reparamJacobian dθ_dψ dθ_dlam` transforms its Fisher information matrix to
`Jᵀ * fisherMatrix S * J`. -/
theorem fisherMatrix_comp_reparamJacobian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ}
    (S : (Fin (p + 1) → ℝ) →L[ℝ] Lp ℝ 2 μ)
    (dθ_dψ : Fin p → ℝ) (dθ_dlam : Matrix (Fin p) (Fin p) ℝ) :
    InformationTheory.fisherMatrix
        (S.comp (Matrix.mulVecLin (reparamJacobian dθ_dψ dθ_dlam)).toContinuousLinearMap) =
      (reparamJacobian dθ_dψ dθ_dlam)ᵀ * InformationTheory.fisherMatrix S *
        reparamJacobian dθ_dψ dθ_dlam :=
  InformationTheory.fisherMatrix_comp_mulVecLin S (reparamJacobian dθ_dψ dθ_dlam)

/-- Cox–Reid orthogonality of a reparametrised linear score operator reduces to
`IsCoxReidOrthogonalMatrix (Jᵀ * fisherMatrix S * J)`. -/
theorem isCoxReidOrthogonalMatrix_fisherMatrix_comp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ}
    (S : (Fin (p + 1) → ℝ) →L[ℝ] Lp ℝ 2 μ)
    (dθ_dψ : Fin p → ℝ) (dθ_dlam : Matrix (Fin p) (Fin p) ℝ) :
    IsCoxReidOrthogonalMatrix
        (InformationTheory.fisherMatrix
          (S.comp (Matrix.mulVecLin (reparamJacobian dθ_dψ dθ_dlam)).toContinuousLinearMap)) ↔
      IsCoxReidOrthogonalMatrix
        ((reparamJacobian dθ_dψ dθ_dlam)ᵀ * InformationTheory.fisherMatrix S *
          reparamJacobian dθ_dψ dθ_dlam) := by
  rw [fisherMatrix_comp_reparamJacobian]

/-- Explicit entry formula for the cross-information `((Jᵀ * I_star * J) 0 (Fin.succ j))` under
`J = reparamJacobian dθ_dψ dθ_dlam`. -/
theorem reparam_fisher_cross_entry {p : ℕ}
    (I_star : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (dθ_dψ : Fin p → ℝ) (dθ_dlam : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    ((reparamJacobian dθ_dψ dθ_dlam)ᵀ * I_star * reparamJacobian dθ_dψ dθ_dlam) 0
        (Fin.succ j) =
      ∑ k : Fin p, dθ_dlam k j *
        (I_star 0 (Fin.succ k) + ∑ i : Fin p, I_star (Fin.succ i) (Fin.succ k) * dθ_dψ i) := by
  have hrow : ∀ r : Fin (p + 1),
      ((reparamJacobian dθ_dψ dθ_dlam)ᵀ * I_star) 0 r =
        I_star 0 r + ∑ i : Fin p, dθ_dψ i * I_star (Fin.succ i) r := by
    intro r
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
      reparamJacobian_zero_zero, reparamJacobian_succ_zero, one_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, hrow, reparamJacobian_zero_succ,
    reparamJacobian_succ_succ, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Cox–Reid Chain-Rule PDE Theorem** (`eq:orthogonal_pde`): when `D_λ θ̃` is invertible
(`IsUnit dθ_dlam.det`), Cox–Reid orthogonality `IsCoxReidOrthogonalMatrix (Jᵀ * I_star * J)` holds
if and only if `∑ i, I_star (Fin.succ i) (Fin.succ j) * dθ_dψ i = -I_star 0 (Fin.succ j)` for every
`j : Fin p`. -/
theorem coxReid_orthogonality_iff_pde {p : ℕ}
    (I_star : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (dθ_dψ : Fin p → ℝ) (dθ_dlam : Matrix (Fin p) (Fin p) ℝ)
    (hdet : IsUnit dθ_dlam.det) :
    IsCoxReidOrthogonalMatrix
        ((reparamJacobian dθ_dψ dθ_dlam)ᵀ * I_star * reparamJacobian dθ_dψ dθ_dlam) ↔
      ∀ j : Fin p,
        ∑ i : Fin p, I_star (Fin.succ i) (Fin.succ j) * dθ_dψ i = -I_star 0 (Fin.succ j) := by
  let v : Fin p → ℝ := fun k ↦
    I_star 0 (Fin.succ k) + ∑ i : Fin p, I_star (Fin.succ i) (Fin.succ k) * dθ_dψ i
  have hentry : ∀ j : Fin p,
      ((reparamJacobian dθ_dψ dθ_dlam)ᵀ * I_star * reparamJacobian dθ_dψ dθ_dlam) 0
        (Fin.succ j) = (dθ_dlamᵀ *ᵥ v) j := by
    intro j
    rw [reparam_fisher_cross_entry]
    simp [Matrix.mulVec, dotProduct, v]
  have hdetT : IsUnit dθ_dlamᵀ.det := by
    rwa [Matrix.det_transpose]
  have hv_iff : dθ_dlamᵀ *ᵥ v = 0 ↔ v = 0 := by
    constructor
    · intro hv
      calc
        v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (dθ_dlamᵀ⁻¹ * dθ_dlamᵀ) *ᵥ v := by rw [Matrix.nonsing_inv_mul _ hdetT]
        _ = dθ_dlamᵀ⁻¹ *ᵥ (dθ_dlamᵀ *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hv, Matrix.mulVec_zero]
    · intro hv
      rw [hv, Matrix.mulVec_zero]
  rw [isCoxReidOrthogonalMatrix_iff]
  have h1 :
      (∀ j : Fin p,
        ((reparamJacobian dθ_dψ dθ_dlam)ᵀ * I_star * reparamJacobian dθ_dψ dθ_dlam) 0
          (Fin.succ j) = 0) ↔ dθ_dlamᵀ *ᵥ v = 0 := by
    simp only [hentry, funext_iff, Pi.zero_apply]
  rw [h1, hv_iff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [Pi.zero_apply, v, add_comm, eq_neg_iff_add_eq_zero]

/-- One-nuisance-parameter specialization (`p = 1`) of the Cox–Reid PDE: for `dθ_dlam 0 0 ≠ 0`,
Cox–Reid orthogonality is equivalent to `I_star 1 1 * dθ_dψ 0 = -I_star 0 1`. -/
theorem coxReid_pde_one_iff
    (I_star : Matrix (Fin 2) (Fin 2) ℝ)
    (dθ_dψ : Fin 1 → ℝ) (dθ_dlam : Matrix (Fin 1) (Fin 1) ℝ)
    (hdet : dθ_dlam 0 0 ≠ 0) :
    IsCoxReidOrthogonalMatrix
        ((reparamJacobian dθ_dψ dθ_dlam)ᵀ * I_star * reparamJacobian dθ_dψ dθ_dlam) ↔
      I_star 1 1 * dθ_dψ 0 = -I_star 0 1 := by
  have hunit : IsUnit dθ_dlam.det := by
    rw [Matrix.det_fin_one]
    exact hdet.isUnit
  rw [coxReid_orthogonality_iff_pde I_star dθ_dψ dθ_dlam hunit]
  simp [Fin.forall_fin_one]

/-- Two-nuisance-parameter specialization (`p = 2`) of the Cox–Reid PDE: for `IsUnit dθ_dlam.det`,
Cox–Reid orthogonality is equivalent to the coupled linear system for `(dθ_dψ 0, dθ_dψ 1)`. -/
theorem coxReid_pde_two_iff
    (I_star : Matrix (Fin 3) (Fin 3) ℝ)
    (dθ_dψ : Fin 2 → ℝ) (dθ_dlam : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : IsUnit dθ_dlam.det) :
    IsCoxReidOrthogonalMatrix
        ((reparamJacobian dθ_dψ dθ_dlam)ᵀ * I_star * reparamJacobian dθ_dψ dθ_dlam) ↔
      (I_star 1 1 * dθ_dψ 0 + I_star 2 1 * dθ_dψ 1 = -I_star 0 1 ∧
        I_star 1 2 * dθ_dψ 0 + I_star 2 2 * dθ_dψ 1 = -I_star 0 2) := by
  rw [coxReid_orthogonality_iff_pde I_star dθ_dψ dθ_dlam hdet]
  simp [Fin.forall_fin_two, Fin.sum_univ_two]

/-- Symmetric-matrix specialization of `coxReid_pde_two_iff` matching the notation of
`rem:3-GEV` (`I_star 2 1 = I_star 1 2`). -/
theorem coxReid_pde_two_iff_of_isSymm
    (I_star : Matrix (Fin 3) (Fin 3) ℝ) (hsymm : I_star.IsSymm)
    (dθ_dψ : Fin 2 → ℝ) (dθ_dlam : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : IsUnit dθ_dlam.det) :
    IsCoxReidOrthogonalMatrix
        ((reparamJacobian dθ_dψ dθ_dlam)ᵀ * I_star * reparamJacobian dθ_dψ dθ_dlam) ↔
      (I_star 1 1 * dθ_dψ 0 + I_star 1 2 * dθ_dψ 1 = -I_star 0 1 ∧
        I_star 1 2 * dθ_dψ 0 + I_star 2 2 * dθ_dψ 1 = -I_star 0 2) := by
  rw [coxReid_pde_two_iff I_star dθ_dψ dθ_dlam hdet]
  have h12 : I_star 2 1 = I_star 1 2 := hsymm.apply 1 2
  rw [h12]

/-- Cramer's-rule elimination for the two-nuisance Cox–Reid PDE system (`rem:3-GEV`). -/
theorem coxReid_pde_two_cramer
    (I_star : Matrix (Fin 3) (Fin 3) ℝ) (dμ_dξ dσ_dξ : ℝ)
    (h1 : I_star 1 1 * dμ_dξ + I_star 1 2 * dσ_dξ = -I_star 0 1)
    (h2 : I_star 1 2 * dμ_dξ + I_star 2 2 * dσ_dξ = -I_star 0 2) :
    (I_star 1 2 ^ 2 - I_star 2 2 * I_star 1 1) * dσ_dξ =
        I_star 0 2 * I_star 1 1 - I_star 0 1 * I_star 1 2 ∧
      (I_star 1 2 ^ 2 - I_star 2 2 * I_star 1 1) * dμ_dξ =
        I_star 0 1 * I_star 2 2 - I_star 0 2 * I_star 1 2 := by
  constructor
  · linear_combination I_star 1 2 * h1 - I_star 1 1 * h2
  · linear_combination -(I_star 2 2 * h1 - I_star 1 2 * h2)

/-- Equivalence form of Cramer's-rule elimination for the two-nuisance Cox–Reid system when the
`2 × 2` minor determinant `I_star 1 2 ^ 2 - I_star 2 2 * I_star 1 1` is non-zero. -/
theorem coxReid_pde_two_cramer_iff
    (I_star : Matrix (Fin 3) (Fin 3) ℝ) (dμ_dξ dσ_dξ : ℝ)
    (hdet : I_star 1 2 ^ 2 - I_star 2 2 * I_star 1 1 ≠ 0) :
    (I_star 1 1 * dμ_dξ + I_star 1 2 * dσ_dξ = -I_star 0 1 ∧
        I_star 1 2 * dμ_dξ + I_star 2 2 * dσ_dξ = -I_star 0 2) ↔
      ((I_star 1 2 ^ 2 - I_star 2 2 * I_star 1 1) * dσ_dξ =
          I_star 0 2 * I_star 1 1 - I_star 0 1 * I_star 1 2 ∧
        (I_star 1 2 ^ 2 - I_star 2 2 * I_star 1 1) * dμ_dξ =
          I_star 0 1 * I_star 2 2 - I_star 0 2 * I_star 1 2) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ coxReid_pde_two_cramer I_star dμ_dξ dσ_dξ h1 h2, fun ⟨hc1, hc2⟩ ↦ ?_⟩
  set Δ := I_star 1 2 ^ 2 - I_star 2 2 * I_star 1 1
  constructor
  · have hmul : Δ * (I_star 1 1 * dμ_dξ + I_star 1 2 * dσ_dξ + I_star 0 1) = 0 := by
      calc
        Δ * (I_star 1 1 * dμ_dξ + I_star 1 2 * dσ_dξ + I_star 0 1) =
            I_star 1 1 * (Δ * dμ_dξ) + I_star 1 2 * (Δ * dσ_dξ) + Δ * I_star 0 1 := by ring
        _ = I_star 1 1 * (I_star 0 1 * I_star 2 2 - I_star 0 2 * I_star 1 2) +
              I_star 1 2 * (I_star 0 2 * I_star 1 1 - I_star 0 1 * I_star 1 2) +
              Δ * I_star 0 1 := by rw [hc1, hc2]
        _ = 0 := by simp [Δ]; ring
    exact eq_neg_iff_add_eq_zero.mpr ((mul_eq_zero.mp hmul).resolve_left hdet)
  · have hmul : Δ * (I_star 1 2 * dμ_dξ + I_star 2 2 * dσ_dξ + I_star 0 2) = 0 := by
      calc
        Δ * (I_star 1 2 * dμ_dξ + I_star 2 2 * dσ_dξ + I_star 0 2) =
            I_star 1 2 * (Δ * dμ_dξ) + I_star 2 2 * (Δ * dσ_dξ) + Δ * I_star 0 2 := by ring
        _ = I_star 1 2 * (I_star 0 1 * I_star 2 2 - I_star 0 2 * I_star 1 2) +
              I_star 2 2 * (I_star 0 2 * I_star 1 1 - I_star 0 1 * I_star 1 2) +
              Δ * I_star 0 2 := by rw [hc1, hc2]
        _ = 0 := by simp [Δ]; ring
    exact eq_neg_iff_add_eq_zero.mpr ((mul_eq_zero.mp hmul).resolve_left hdet)

/-- **Remark 2.1 (Local orthogonality)**: Cox–Reid orthogonality of `ψ` (coordinate `0`) with
respect to `(λ₁, λ₂)` (coordinates `1, 2`) does not imply mutual orthogonality between `λ₁` and
`λ₂`, even for symmetric positive-definite `3 × 3` Fisher information matrices. -/
theorem exists_coxReidOrthogonal_not_mutuallyOrthogonal :
    ∃ I_new : Matrix (Fin 3) (Fin 3) ℝ,
      I_new.PosDef ∧ IsCoxReidOrthogonalMatrix I_new ∧ I_new 1 2 ≠ 0 := by
  let I_new : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 2, 1; 0, 1, 2]
  refine ⟨I_new, ?_, ?_, ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro x hx
      have hquad :
          star x ⬝ᵥ I_new.mulVec x =
            x 0 ^ 2 + (x 1 + x 2) ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial]
        have h00 : I_new 0 0 = 1 := rfl
        have h01 : I_new 0 1 = 0 := rfl
        have h02 : I_new 0 2 = 0 := rfl
        have h10 : I_new 1 0 = 0 := rfl
        have h11 : I_new 1 1 = 2 := rfl
        have h12 : I_new 1 2 = 1 := rfl
        have h20 : I_new 2 0 = 0 := rfl
        have h21 : I_new 2 1 = 1 := rfl
        have h22 : I_new 2 2 = 2 := rfl
        rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
        ring
      rw [hquad]
      have h0 : 0 ≤ x 0 ^ 2 := sq_nonneg (x 0)
      have h12 : 0 ≤ (x 1 + x 2) ^ 2 := sq_nonneg (x 1 + x 2)
      have h1 : 0 ≤ x 1 ^ 2 := sq_nonneg (x 1)
      have h2 : 0 ≤ x 2 ^ 2 := sq_nonneg (x 2)
      by_contra hle
      push Not at hle
      have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by linarith)
      have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by linarith)
      have hx2 : x 2 = 0 := sq_eq_zero_iff.mp (by linarith)
      apply hx
      ext i
      fin_cases i <;> simp [hx0, hx1, hx2]
  · intro j
    fin_cases j <;> rfl
  · norm_num [I_new]

end

end Papers.arxiv_2602_16283
