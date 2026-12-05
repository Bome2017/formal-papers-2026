module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Palitta, Catherine E. Powell,
   Valeria Simoncini, "A class of low-rank short recurrences for nonsymmetric linear matrix
   equations", arXiv:2605.01276, https://arxiv.org/abs/2605.01276. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker
public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2605_01276.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Stochastic Galerkin Mixed Finite Element Discretization and Constraint Preconditioning

Parametric Darcy flow permeability models, stochastic Galerkin mixed finite element (SG-MFEM)
multiterm matrix equations, mean-based left-preconditioning nonsymmetry, and constraint
preconditioner spectral clustering for `arXiv:2605.01276v2` (Section 8).

## Main declarations

* `Papers.arxiv_2605_01276.paramCube`, `Papers.arxiv_2605_01276.invPermeability`,
  `Papers.arxiv_2605_01276.IsUniformlyBoundedInvPerm`,
  `Papers.arxiv_2605_01276.IsMeanPermBoundedBy`,
  `Papers.arxiv_2605_01276.IsUniformlyBoundedMeanPerm`,
  `Papers.arxiv_2605_01276.klPerturbRatio`,
  `Papers.arxiv_2605_01276.invPermeability_bounds_of_klPerturbRatio_lt_one`: affine KL-type
  reciprocal permeability, essential positivity assumptions, and `[1 - τ, 1 + τ]` bounds.
* `Papers.arxiv_2605_01276.sgPolyDim`, `Papers.arxiv_2605_01276.sgMassMatrix`,
  `Papers.arxiv_2605_01276.sgParamMatrix`, `Papers.arxiv_2605_01276.spatialVelocityMatrix`,
  `Papers.arxiv_2605_01276.posDef_spatialVelocityMatrix`, `Papers.arxiv_2605_01276.sgSpatialAr`,
  `Papers.arxiv_2605_01276.sgMatrixEq_iff_kroneckerSystem`: SG-MFEM parameter and spatial blocks
  (on `Matrix.stabilizedSaddleMatrix` and `Matrix.kroneckerVec`) and equivalence between the
  `(M + 1)`-term matrix equation and Kronecker system.
* `Papers.arxiv_2605_01276.sgPrecondMatrixEq_iff`,
  `Papers.arxiv_2605_01276.isSymm_inv_sgSpatialA0_mul_sgSpatialAr_iff`,
  `Papers.arxiv_2605_01276.exists_nonsymm_sgPrecondLeftMatrix`: mean-based `A_0⁻¹`
  preconditioning and nonsymmetry of `A_0⁻¹ A_r`.
* `Papers.arxiv_2605_01276.sgVelocityKronecker`,
  `Papers.arxiv_2605_01276.reindex_sgKronecker_eq_sgSaddleMatrix`,
  `Papers.arxiv_2605_01276.sgVelocityKronecker_rayleigh_bounds`,
  `Papers.arxiv_2605_01276.constraintPrecond_saddle_spectrum`,
  `Papers.arxiv_2605_01276.sgSaddlePrecond_spectrum`,
  `Papers.arxiv_2605_01276.exists_sgDarcy_model`: reordered saddle-point system, constraint
  preconditioner spectrum in `[1 - τ, 1 + τ]`, and non-vacuous Darcy SG-MFEM model.

## Source correspondence

* `main_rev.tex`, Subsection 8.1, `\label{A0_ass}` (lines 1128–1151): `paramCube`,
  `invPermeability`, `IsUniformlyBoundedInvPerm`, `IsMeanPermBoundedBy`,
  `IsUniformlyBoundedMeanPerm`, `klPerturbRatio`,
  `invPermeability_bounds_of_klPerturbRatio_lt_one`.
* `main_rev.tex`, Subsection 8.2,
  `\label{SGFEM_mat}` (lines 1152–1177): `sgPolyDim`, `sgMassMatrix`, `sgParamMatrix`,
  `spatialVelocityMatrix`, `posDef_spatialVelocityMatrix`, `sgSpatialAr`,
  `sgMatrixEq_iff_kroneckerSystem`.
* `main_rev.tex`, Subsection 8.3, `\label{GWflow_saddle}` (lines
  1179–1195; cf. Section 3 line 366): `sgPrecondMatrixEq_iff`,
  `isSymm_inv_sgSpatialA0_mul_sgSpatialAr_iff`, `exists_nonsymm_sgPrecondLeftMatrix`,
  `reindex_sgKronecker_eq_sgSaddleMatrix`, `sgVelocityKronecker_rayleigh_bounds`,
  `constraintPrecond_saddle_spectrum`, `sgSaddlePrecond_spectrum`.

## Source notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_01276

open Matrix MeasureTheory
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Parametric reciprocal permeability and uniform positivity bounds -/

section PermeabilityBounds

/-- Hypercube parameter domain `[-1, 1]^M` for `M` uncertain input parameters. -/
def paramCube (M : ℕ) : Set (Fin M → ℝ) := {y | ∀ r : Fin M, y r ∈ Set.Icc (-1 : ℝ) 1}

@[simp]
theorem mem_paramCube_iff {M : ℕ} {y : Fin M → ℝ} :
    y ∈ paramCube M ↔ ∀ r : Fin M, y r ∈ Set.Icc (-1 : ℝ) 1 := by rfl

/-- Affine Karhunen-Loeve-type reciprocal permeability `κ₀(x) + ∑_{r=1}^M κ_r(x) y_r`. -/
def invPermeability {D : Type*} {M : ℕ} (κ₀ : D → ℝ) (κ : Fin M → D → ℝ)
    (p : D × (Fin M → ℝ)) : ℝ :=
  κ₀ p.1 + ∑ r : Fin M, κ r p.1 * p.2 r

@[simp]
theorem invPermeability_apply {D : Type*} {M : ℕ} (κ₀ : D → ℝ) (κ : Fin M → D → ℝ)
    (p : D × (Fin M → ℝ)) :
    invPermeability κ₀ κ p = κ₀ p.1 + ∑ r : Fin M, κ r p.1 * p.2 r := by rfl

/-- Uniform essential positivity and `L^∞(D × Γ)` boundedness of a reciprocal permeability field. -/
def IsUniformlyBoundedInvPerm {D : Type*} [MeasurableSpace D] {M : ℕ}
    (μ_D : Measure D) (μ_Γ : Measure (Fin M → ℝ)) (κ_inv : D × (Fin M → ℝ) → ℝ) : Prop :=
  MemLp κ_inv ⊤ (μ_D.prod μ_Γ) ∧
    ∃ κ_min κ_max : ℝ, 0 < κ_min ∧ κ_min ≤ κ_max ∧
      ∀ᵐ p ∂(μ_D.prod μ_Γ), κ_min ≤ κ_inv p ∧ κ_inv p ≤ κ_max

@[simp]
theorem isUniformlyBoundedInvPerm_iff {D : Type*} [MeasurableSpace D] {M : ℕ}
    {μ_D : Measure D} {μ_Γ : Measure (Fin M → ℝ)} {κ_inv : D × (Fin M → ℝ) → ℝ} :
    IsUniformlyBoundedInvPerm μ_D μ_Γ κ_inv ↔
      MemLp κ_inv ⊤ (μ_D.prod μ_Γ) ∧
        ∃ κ_min κ_max : ℝ, 0 < κ_min ∧ κ_min ≤ κ_max ∧
          ∀ᵐ p ∂(μ_D.prod μ_Γ), κ_min ≤ κ_inv p ∧ κ_inv p ≤ κ_max := by rfl

/-- Explicit essential positivity and `L^∞(D)` bounds `0 < κ₀_min ≤ κ₀(x) ≤ κ₀_max` a.e. on `D`. -/
def IsMeanPermBoundedBy {D : Type*} [MeasurableSpace D]
    (μ_D : Measure D) (κ₀ : D → ℝ) (κ₀_min κ₀_max : ℝ) : Prop :=
  MemLp κ₀ ⊤ μ_D ∧ 0 < κ₀_min ∧ κ₀_min ≤ κ₀_max ∧
    ∀ᵐ x ∂μ_D, κ₀_min ≤ κ₀ x ∧ κ₀ x ≤ κ₀_max

@[simp]
theorem isMeanPermBoundedBy_iff {D : Type*} [MeasurableSpace D]
    {μ_D : Measure D} {κ₀ : D → ℝ} {κ₀_min κ₀_max : ℝ} :
    IsMeanPermBoundedBy μ_D κ₀ κ₀_min κ₀_max ↔
      MemLp κ₀ ⊤ μ_D ∧ 0 < κ₀_min ∧ κ₀_min ≤ κ₀_max ∧
        ∀ᵐ x ∂μ_D, κ₀_min ≤ κ₀ x ∧ κ₀ x ≤ κ₀_max := by rfl

/-- Existential uniform essential positivity and `L^∞(D)` boundedness of `κ₀`. -/
def IsUniformlyBoundedMeanPerm {D : Type*} [MeasurableSpace D]
    (μ_D : Measure D) (κ₀ : D → ℝ) : Prop :=
  ∃ κ₀_min κ₀_max : ℝ, IsMeanPermBoundedBy μ_D κ₀ κ₀_min κ₀_max

@[simp]
theorem isUniformlyBoundedMeanPerm_iff {D : Type*} [MeasurableSpace D]
    {μ_D : Measure D} {κ₀ : D → ℝ} :
    IsUniformlyBoundedMeanPerm μ_D κ₀ ↔
      ∃ κ₀_min κ₀_max : ℝ, IsMeanPermBoundedBy μ_D κ₀ κ₀_min κ₀_max := by rfl

/-- Relative `L^∞` perturbation ratio `τ = (1 / κ₀_min) * ∑_{r=1}^M ‖κ_r‖_{L^∞(μ_D)}`. -/
def klPerturbRatio {D : Type*} [MeasurableSpace D] {M : ℕ}
    (μ_D : Measure D) (κ₀_min : ℝ) (κ : Fin M → D → ℝ) : ℝ :=
  (1 / κ₀_min) * ∑ r : Fin M, (eLpNorm (κ r) ⊤ μ_D).toReal

theorem klPerturbRatio_def {D : Type*} [MeasurableSpace D] {M : ℕ}
    (μ_D : Measure D) (κ₀_min : ℝ) (κ : Fin M → D → ℝ) :
    klPerturbRatio μ_D κ₀_min κ =
      (1 / κ₀_min) * ∑ r : Fin M, (eLpNorm (κ r) ⊤ μ_D).toReal := by rfl

private theorem ae_abs_le_eLpNorm_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f ⊤ μ) :
    ∀ᵐ x ∂μ, |f x| ≤ (eLpNorm f ⊤ μ).toReal := by
  have htop := eLpNorm_exponent_top hf.aestronglyMeasurable
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [← htop, ← ofReal_norm, Real.norm_eq_abs] at hx
  exact (ENNReal.ofReal_le_iff_le_toReal hf.eLpNorm_lt_top.ne).mp hx

/-- If `κ₀` satisfies `IsMeanPermBoundedBy μ_D κ₀ κ₀_min κ₀_max`, every mode `κ r` is in
`L^∞(μ_D)`, `μ_Γ` is supported a.e. in `[-1, 1]^M`, and `τ = klPerturbRatio μ_D κ₀_min κ < 1`,
then `0 ≤ τ`, `(1 - τ) κ₀(x) ≤ κ⁻¹(x, y) ≤ (1 + τ) κ₀(x)` a.e., and `IsUniformlyBoundedInvPerm`
holds with positive lower bound `(1 - τ) κ₀_min` and upper bound `(1 + τ) κ₀_max`. -/
theorem invPermeability_bounds_of_klPerturbRatio_lt_one
    {D : Type*} [MeasurableSpace D] {M : ℕ} {μ_D : Measure D} {μ_Γ : Measure (Fin M → ℝ)}
    {κ₀ : D → ℝ} {κ₀_min κ₀_max : ℝ} {κ : Fin M → D → ℝ}
    (hMean : IsMeanPermBoundedBy μ_D κ₀ κ₀_min κ₀_max)
    (hκ : ∀ r : Fin M, MemLp (κ r) ⊤ μ_D)
    (hCube : ∀ᵐ y ∂μ_Γ, y ∈ paramCube M)
    (hτ : klPerturbRatio μ_D κ₀_min κ < 1) :
    let τ := klPerturbRatio μ_D κ₀_min κ
    0 ≤ τ ∧
      (∀ᵐ p ∂(μ_D.prod μ_Γ),
        (1 - τ) * κ₀ p.1 ≤ invPermeability κ₀ κ p ∧
          invPermeability κ₀ κ p ≤ (1 + τ) * κ₀ p.1) ∧
      0 < (1 - τ) * κ₀_min ∧
      (∀ᵐ p ∂(μ_D.prod μ_Γ),
        (1 - τ) * κ₀_min ≤ invPermeability κ₀ κ p ∧
          invPermeability κ₀ κ p ≤ (1 + τ) * κ₀_max) ∧
      IsUniformlyBoundedInvPerm μ_D μ_Γ (invPermeability κ₀ κ) := by
  rcases hMean with ⟨hκ₀_lp, hκ₀_pos, hκ₀_le, hκ₀_ae⟩
  set τ := klPerturbRatio μ_D κ₀_min κ
  have hτ_nonneg : 0 ≤ τ := mul_nonneg (one_div_nonneg.mpr hκ₀_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  have hsum_eq : ∑ r : Fin M, (eLpNorm (κ r) ⊤ μ_D).toReal = τ * κ₀_min := by
    simp only [τ, klPerturbRatio_def]; field_simp [hκ₀_pos.ne']
  have hD_prod := (Measure.quasiMeasurePreserving_fst (μ := μ_D) (ν := μ_Γ)).ae
    (hκ₀_ae.and (ae_all_iff.mpr fun r ↦ ae_abs_le_eLpNorm_top (hκ r)))
  have hΓ_prod := (Measure.quasiMeasurePreserving_snd (μ := μ_D) (ν := μ_Γ)).ae hCube
  have hrel : ∀ᵐ p ∂(μ_D.prod μ_Γ),
      (1 - τ) * κ₀ p.1 ≤ invPermeability κ₀ κ p ∧
        invPermeability κ₀ κ p ≤ (1 + τ) * κ₀ p.1 := by
    filter_upwards [hD_prod, hΓ_prod] with p ⟨⟨hmin_x, _⟩, hκ_x⟩ hy
    have habs : |∑ r : Fin M, κ r p.1 * p.2 r| ≤ τ * κ₀ p.1 := by
      calc |∑ r : Fin M, κ r p.1 * p.2 r|
          ≤ ∑ r : Fin M, |κ r p.1| * |p.2 r| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
        _ ≤ ∑ r : Fin M, (eLpNorm (κ r) ⊤ μ_D).toReal * 1 :=
            Finset.sum_le_sum fun r _ ↦ mul_le_mul (hκ_x r) (abs_le.mpr (hy r))
              (abs_nonneg _) ENNReal.toReal_nonneg
        _ = τ * κ₀_min := by simp [hsum_eq]
        _ ≤ τ * κ₀ p.1 := mul_le_mul_of_nonneg_left hmin_x hτ_nonneg
    rcases abs_le.mp habs with ⟨hlo, hhi⟩
    exact ⟨by simp only [invPermeability_apply]; linarith,
      by simp only [invPermeability_apply]; linarith⟩
  have h1_sub : 0 < 1 - τ := sub_pos.mpr hτ
  have h1_add : 0 < 1 + τ := by linarith
  have hmin_pos : 0 < (1 - τ) * κ₀_min := mul_pos h1_sub hκ₀_pos
  have habs_bds : ∀ᵐ p ∂(μ_D.prod μ_Γ),
      (1 - τ) * κ₀_min ≤ invPermeability κ₀ κ p ∧
        invPermeability κ₀ κ p ≤ (1 + τ) * κ₀_max := by
    filter_upwards [hD_prod, hrel] with p ⟨⟨hmin_x, hmax_x⟩, _⟩ ⟨hlo, hhi⟩
    exact ⟨(mul_le_mul_of_nonneg_left hmin_x h1_sub.le).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_left hmax_x h1_add.le)⟩
  have hmeas : AEStronglyMeasurable (invPermeability κ₀ κ) (μ_D.prod μ_Γ) := by
    have hsum : (fun p : D × (Fin M → ℝ) ↦ ∑ r : Fin M, κ r p.1 * p.2 r) =
        ∑ r : Fin M, fun p : D × (Fin M → ℝ) ↦ κ r p.1 * p.2 r := by
      ext p; simp
    refine (hκ₀_lp.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).add ?_
    rw [hsum]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun r _ ↦
      ((hκ r).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
        (((continuous_apply r).measurable.comp measurable_snd).aestronglyMeasurable)
  have hmemLp : MemLp (invPermeability κ₀ κ) ⊤ (μ_D.prod μ_Γ) := by
    refine memLp_top_of_bound hmeas ((1 + τ) * κ₀_max) ?_
    filter_upwards [habs_bds] with p ⟨hlo, hhi⟩
    rwa [Real.norm_eq_abs, abs_of_pos (hmin_pos.trans_le hlo)]
  exact ⟨hτ_nonneg, hrel, hmin_pos, habs_bds, hmemLp, (1 - τ) * κ₀_min, (1 + τ) * κ₀_max,
    hmin_pos, (mul_le_mul_of_nonneg_right (by linarith) hκ₀_pos.le).trans
      (mul_le_mul_of_nonneg_left hκ₀_le h1_add.le), habs_bds⟩

end PermeabilityBounds

/-! ### 2. Stochastic Galerkin matrices, spatial blocks, and matrix equation equivalence -/

section StochasticGalerkinMatrices

private theorem integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h_head := hf a (Finset.mem_insert_self a s)
      have h_tail : ∀ i ∈ s, Integrable (f i) μ :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      rw [integral_add h_head (integrable_sum_finset s h_tail), ih h_tail]

private theorem integrable_mul_of_memLp_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w g : α → ℝ} (hw : MemLp w ⊤ μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ w x * g x) μ := by
  refine hg.bdd_mul hw.aestronglyMeasurable (c := (eLpNorm w ⊤ μ).toReal) ?_
  filter_upwards [ae_abs_le_eLpNorm_top hw] with x hx
  rwa [Real.norm_eq_abs]

private theorem isSymm_of_posDef {n : Type*} {M : Matrix n n ℝ} (hM : M.PosDef) : M.IsSymm := by
  rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial, hM.1.eq]

/-- Dimension `choose(M + q, q)` of `M`-variate polynomials of total degree at most `q`. -/
def sgPolyDim (M q : ℕ) : ℕ := Nat.choose (M + q) q

/-- Factorial identity `sgPolyDim M q * (M! * q!) = (M + q)!` and quotient `(M + q)! / (M! q!)`. -/
theorem sgPolyDim_factorial_identities (M q : ℕ) :
    sgPolyDim M q * (M.factorial * q.factorial) = (M + q).factorial ∧
      (M + q).factorial / (M.factorial * q.factorial) = sgPolyDim M q := by
  have h := Nat.add_choose_mul_factorial_mul_factorial M q
  rw [mul_assoc] at h
  exact ⟨h, by dsimp only [sgPolyDim]; rw [← h, Nat.mul_div_cancel _
    (Nat.mul_pos (Nat.factorial_pos M) (Nat.factorial_pos q))]⟩

/-- Parametric Galerkin mass matrix `G_0` with entries `[G_0]_{i,j} = ∫_Γ ψ_i(y) ψ_j(y) dμ_Γ`. -/
def sgMassMatrix {M : ℕ} {n_q : Type*} (μ_Γ : Measure (Fin M → ℝ))
    (ψ : n_q → (Fin M → ℝ) → ℝ) : Matrix n_q n_q ℝ :=
  Matrix.of fun i j ↦ ∫ y, ψ i y * ψ j y ∂μ_Γ

@[simp]
theorem sgMassMatrix_apply {M : ℕ} {n_q : Type*} (μ_Γ : Measure (Fin M → ℝ))
    (ψ : n_q → (Fin M → ℝ) → ℝ) (i j : n_q) :
    sgMassMatrix μ_Γ ψ i j = ∫ y, ψ i y * ψ j y ∂μ_Γ := by rfl

/-- The parametric Galerkin mass matrix `sgMassMatrix μ_Γ ψ` is symmetric. -/
theorem isSymm_sgMassMatrix {M : ℕ} {n_q : Type*} (μ_Γ : Measure (Fin M → ℝ))
    (ψ : n_q → (Fin M → ℝ) → ℝ) : (sgMassMatrix μ_Γ ψ).IsSymm := by
  ext i j; simp only [transpose_apply, sgMassMatrix_apply, mul_comm (ψ j _)]

/-- For an `L^2(μ_Γ)`-orthonormal polynomial basis `ψ`, `sgMassMatrix μ_Γ ψ = 1`. -/
theorem sgMassMatrix_eq_one_of_orthonormal {M : ℕ} {n_q : Type*} [DecidableEq n_q]
    (μ_Γ : Measure (Fin M → ℝ)) (ψ : n_q → (Fin M → ℝ) → ℝ)
    (hOrtho : ∀ i j : n_q, ∫ y, ψ i y * ψ j y ∂μ_Γ = if i = j then 1 else 0) :
    sgMassMatrix μ_Γ ψ = 1 := by
  ext i j; rw [sgMassMatrix_apply, hOrtho, Matrix.one_apply]

/-- Parametric Galerkin moment matrix `G_r` with entries
`[G_r]_{i,j} = ∫_Γ y_r ψ_i(y) ψ_j(y) dμ_Γ`. -/
def sgParamMatrix {M : ℕ} {n_q : Type*} (μ_Γ : Measure (Fin M → ℝ))
    (ψ : n_q → (Fin M → ℝ) → ℝ) (r : Fin M) : Matrix n_q n_q ℝ :=
  Matrix.of fun i j ↦ ∫ y, y r * ψ i y * ψ j y ∂μ_Γ

@[simp]
theorem sgParamMatrix_apply {M : ℕ} {n_q : Type*} (μ_Γ : Measure (Fin M → ℝ))
    (ψ : n_q → (Fin M → ℝ) → ℝ) (r : Fin M) (i j : n_q) :
    sgParamMatrix μ_Γ ψ r i j = ∫ y, y r * ψ i y * ψ j y ∂μ_Γ := by rfl

/-- Every parametric Galerkin moment matrix `sgParamMatrix μ_Γ ψ r` is symmetric. -/
theorem isSymm_sgParamMatrix {M : ℕ} {n_q : Type*} (μ_Γ : Measure (Fin M → ℝ))
    (ψ : n_q → (Fin M → ℝ) → ℝ) (r : Fin M) : (sgParamMatrix μ_Γ ψ r).IsSymm := by
  ext i j; simp only [transpose_apply, sgParamMatrix_apply]; congr 1 with y; ring

/-- Spatial weighted velocity mass matrix `[K_w]_{i,j} = ∫_D w(x) (φ_i(x) · φ_j(x)) dμ_D`. -/
def spatialVelocityMatrix {D : Type*} [MeasurableSpace D] {n₁ d : Type*} [Fintype d]
    (μ_D : Measure D) (w : D → ℝ) (φ : n₁ → D → d → ℝ) : Matrix n₁ n₁ ℝ :=
  Matrix.of fun i j ↦ ∫ x, w x * (φ i x ⬝ᵥ φ j x) ∂μ_D

@[simp]
theorem spatialVelocityMatrix_apply {D : Type*} [MeasurableSpace D] {n₁ d : Type*} [Fintype d]
    (μ_D : Measure D) (w : D → ℝ) (φ : n₁ → D → d → ℝ) (i j : n₁) :
    spatialVelocityMatrix μ_D w φ i j = ∫ x, w x * (φ i x ⬝ᵥ φ j x) ∂μ_D := by rfl

/-- Any spatial weighted velocity mass matrix `spatialVelocityMatrix μ_D w φ` is symmetric. -/
theorem isSymm_spatialVelocityMatrix {D : Type*} [MeasurableSpace D] {n₁ d : Type*} [Fintype d]
    (μ_D : Measure D) (w : D → ℝ) (φ : n₁ → D → d → ℝ) :
    (spatialVelocityMatrix μ_D w φ).IsSymm := by
  ext i j; simp only [transpose_apply, spatialVelocityMatrix_apply, dotProduct_comm (φ j _)]

/-- Under `IsMeanPermBoundedBy μ_D κ₀ κ₀_min κ₀_max` and `L^2(μ_D)`-linear independence of `{φ_i}`,
the mean spatial velocity matrix `K_0 = spatialVelocityMatrix μ_D κ₀ φ` is positive definite. -/
theorem posDef_spatialVelocityMatrix {D : Type*} [MeasurableSpace D]
    {n₁ d : Type*} [Fintype n₁] [Fintype d]
    {μ_D : Measure D} {κ₀ : D → ℝ} {κ₀_min κ₀_max : ℝ} {φ : n₁ → D → d → ℝ}
    (hMean : IsMeanPermBoundedBy μ_D κ₀ κ₀_min κ₀_max)
    (hφ_int : ∀ i j : n₁, Integrable (fun x ↦ φ i x ⬝ᵥ φ j x) μ_D)
    (hφ_indep : ∀ c : n₁ → ℝ, c ≠ 0 →
      0 < ∫ x, (∑ i, (c i) • φ i x) ⬝ᵥ (∑ i, (c i) • φ i x) ∂μ_D) :
    (spatialVelocityMatrix μ_D κ₀ φ).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial,
    (isSymm_spatialVelocityMatrix μ_D κ₀ φ).eq], fun c hc ↦ ?_⟩
  rw [star_trivial]
  set g : D → ℝ := fun x ↦ (∑ i, (c i) • φ i x) ⬝ᵥ (∑ i, (c i) • φ i x)
  have hg_exp : ∀ x : D, g x = ∑ i : n₁, ∑ j : n₁, c i * (c j * (φ i x ⬝ᵥ φ j x)) := fun x ↦ by
    simp only [g, sum_dotProduct]; simp only [dotProduct_sum, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_ij : ∀ i j : n₁, Integrable (fun x ↦ c i * (c j * (κ₀ x * (φ i x ⬝ᵥ φ j x)))) μ_D :=
    fun i j ↦ ((integrable_mul_of_memLp_top hMean.1 (hφ_int i j)).const_mul (c j)).const_mul (c i)
  have hquad : c ⬝ᵥ (spatialVelocityMatrix μ_D κ₀ φ *ᵥ c) = ∫ x, κ₀ x * g x ∂μ_D := by
    have hpt : (fun x ↦ κ₀ x * g x) =
        fun x ↦ ∑ i : n₁, ∑ j : n₁, c i * (c j * (κ₀ x * (φ i x ⬝ᵥ φ j x))) := by
      ext x; rw [hg_exp x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt, integral_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦ hint_ij i j]
    change ∑ i : n₁, c i * (∑ j : n₁, spatialVelocityMatrix μ_D κ₀ φ i j * c j) = _
    simp only [spatialVelocityMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sum_finset _ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_const_mul]
    ring
  have hg_int : Integrable g μ_D := by
    have hpt : g = fun x ↦ ∑ i : n₁, ∑ j : n₁, c i * (c j * (φ i x ⬝ᵥ φ j x)) := funext hg_exp
    rw [hpt]
    exact integrable_sum_finset _ fun i _ ↦
      integrable_sum_finset _ fun j _ ↦ ((hφ_int i j).const_mul (c j)).const_mul (c i)
  have hint_le := integral_mono_ae (hg_int.const_mul κ₀_min)
    (integrable_mul_of_memLp_top hMean.1 hg_int) (by
      filter_upwards [hMean.2.2.2] with x hx
      exact mul_le_mul_of_nonneg_right hx.1 (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
  rw [integral_const_mul] at hint_le
  exact (mul_pos hMean.2.1 (hφ_indep c hc)).trans_le (hquad.symm ▸ hint_le)

/-- Fluctuation spatial block `A_r = [K_r, 0; 0, 0]` on `n₁ ⊕ n₂` for `r ≥ 1`. -/
def sgSpatialAr {n₁ n₂ : Type*} (K_r : Matrix n₁ n₁ ℝ) :
    Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ :=
  Matrix.fromBlocks K_r 0 0 0

theorem sgSpatialAr_def {n₁ n₂ : Type*} (K_r : Matrix n₁ n₁ ℝ) :
    sgSpatialAr (n₂ := n₂) K_r =
      Matrix.fromBlocks K_r (0 : Matrix n₁ n₂ ℝ) (0 : Matrix n₂ n₁ ℝ) (0 : Matrix n₂ n₂ ℝ) := by
  rfl

/-- Spatial boundary right-hand side vector `f = [gᵀ, 0ᵀ]ᵀ` on `n₁ ⊕ n₂`. -/
def sgSpatialRHS {n₁ n₂ : Type*} (g : n₁ → ℝ) : n₁ ⊕ n₂ → ℝ := Sum.elim g 0

/-- Symmetry of `Matrix.stabilizedSaddleMatrix K₀ B 0` and `sgSpatialAr K_r` from symmetry of
`K_0` and `K_r`. -/
theorem isSymm_sgSpatialBlocks {n₁ n₂ : Type*} {K₀ K_r : Matrix n₁ n₁ ℝ}
    (hK₀ : K₀.IsSymm) (hKr : K_r.IsSymm) (B : Matrix n₂ n₁ ℝ) :
    (Matrix.stabilizedSaddleMatrix K₀ B 0).IsSymm ∧ (sgSpatialAr (n₂ := n₂) K_r).IsSymm := by
  refine ⟨Matrix.isSymm_stabilizedSaddleMatrix hK₀ Matrix.isSymm_zero B, ?_⟩
  rw [IsSymm, sgSpatialAr_def, fromBlocks_transpose, hKr.eq]
  simp only [transpose_zero]

/-- Left `(M + 1)`-term spatial matrix family `none ↦ [K₀, Bᵀ; B, 0]`, `some r ↦ A_r`. -/
def sgLeftFamily {M : ℕ} {n₁ n₂ : Type*} (K₀ : Matrix n₁ n₁ ℝ) (B : Matrix n₂ n₁ ℝ)
    (K : Fin M → Matrix n₁ n₁ ℝ) : Option (Fin M) → Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ
  | none => Matrix.stabilizedSaddleMatrix K₀ B 0
  | some r => sgSpatialAr (K r)

/-- Right `(M + 1)`-term parametric matrix family `none ↦ G_0`, `some r ↦ G_r`. -/
def sgRightFamily {M : ℕ} {n_q : Type*} (G₀ : Matrix n_q n_q ℝ)
    (G : Fin M → Matrix n_q n_q ℝ) : Option (Fin M) → Matrix n_q n_q ℝ
  | none => G₀
  | some r => G r

/-- Vectorization of `vecMulVec f g₀ = f g₀ᵀ` equals `Matrix.kroneckerVec g₀ f = g₀ ⊗ f`. -/
theorem vec_vecMulVec_eq_kroneckerVec {n_h n_q : Type*} (f : n_h → ℝ) (g₀ : n_q → ℝ) :
    (vecMulVec f g₀).vec = PaperLib.Matrix.kroneckerVec g₀ f := by
  ext ⟨j, i⟩; simp [Matrix.vec, vecMulVec_apply, PaperLib.Matrix.kroneckerVec_apply, mul_comm]

/-- Symmetry of `G_0 ⊗ A_0 + ∑_r G_r ⊗ A_r` (`A_0 = Matrix.stabilizedSaddleMatrix K₀ B 0`) and
equivalence between the `(M + 1)`-term matrix equation `A_0 X G_0 + ∑_{r=1}^M A_r X G_r = f g_0ᵀ`
and the Kronecker linear system `(G_0 ⊗ A_0 + ∑_{r=1}^M G_r ⊗ A_r) vec(X) = g_0 ⊗ f`. -/
theorem sgMatrixEq_iff_kroneckerSystem {M : ℕ} {n₁ n₂ n_q : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype n_q]
    {K₀ : Matrix n₁ n₁ ℝ} (B : Matrix n₂ n₁ ℝ) {K : Fin M → Matrix n₁ n₁ ℝ}
    {G₀ : Matrix n_q n_q ℝ} {G : Fin M → Matrix n_q n_q ℝ}
    (hK₀ : K₀.IsSymm) (hK : ∀ r : Fin M, (K r).IsSymm)
    (hG₀ : G₀.IsSymm) (hG : ∀ r : Fin M, (G r).IsSymm)
    (f : n₁ ⊕ n₂ → ℝ) (g₀ : n_q → ℝ) (X : Matrix (n₁ ⊕ n₂) n_q ℝ) :
    let A₀ := Matrix.stabilizedSaddleMatrix K₀ B 0
    (G₀ ⊗ₖ A₀ + ∑ r : Fin M, G r ⊗ₖ sgSpatialAr (n₂ := n₂) (K r)).IsSymm ∧
      (multitermSylvesterMap (sgLeftFamily K₀ B K) (sgRightFamily G₀ G) X =
        A₀ * X * G₀ + ∑ r : Fin M, sgSpatialAr (n₂ := n₂) (K r) * X * G r) ∧
      (A₀ * X * G₀ + ∑ r : Fin M, sgSpatialAr (n₂ := n₂) (K r) * X * G r =
          vecMulVec f g₀ ↔
        (G₀ ⊗ₖ A₀ + ∑ r : Fin M, G r ⊗ₖ sgSpatialAr (n₂ := n₂) (K r)) *ᵥ X.vec =
          PaperLib.Matrix.kroneckerVec g₀ f) := by
  dsimp only
  have hMap : multitermSylvesterMap (sgLeftFamily K₀ B K) (sgRightFamily G₀ G) X =
      Matrix.stabilizedSaddleMatrix K₀ B 0 * X * G₀ +
        ∑ r : Fin M, sgSpatialAr (n₂ := n₂) (K r) * X * G r := by
    rw [multitermSylvesterMap_apply, Fintype.sum_option]; rfl
  have hKron : multitermSylvesterKronecker (sgLeftFamily K₀ B K) (sgRightFamily G₀ G) =
      G₀ ⊗ₖ Matrix.stabilizedSaddleMatrix K₀ B 0 +
        ∑ r : Fin M, G r ⊗ₖ sgSpatialAr (n₂ := n₂) (K r) := by
    rw [multitermSylvesterKronecker_def, Fintype.sum_option]
    simp only [sgLeftFamily, sgRightFamily, hG₀.eq, fun r ↦ (hG r).eq]
  refine ⟨hKron ▸ isSymm_multitermSylvesterKronecker ?_ ?_, hMap, ?_⟩
  · rintro (_ | r)
    · exact (isSymm_sgSpatialBlocks hK₀ hK₀ B).1
    · exact (isSymm_sgSpatialBlocks hK₀ (hK r) B).2
  · rintro (_ | r)
    · exact hG₀
    · exact hG r
  · rw [← hMap, ← vec_inj, vec_multitermSylvesterMap, hKron, vec_vecMulVec_eq_kroneckerVec]

end StochasticGalerkinMatrices

/-! ### 3. Mean-based one-term preconditioning and nonsymmetry of `A_0⁻¹ A_r` -/

section MeanBasedPreconditioning

/-- Left family of the mean-preconditioned `(M + 1)`-term matrix equation:
`none ↦ I`, `some r ↦ A_0⁻¹ A_r` with `A_0 = Matrix.stabilizedSaddleMatrix K₀ B 0`. -/
def sgPrecondLeftFamily {M : ℕ} {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (K₀ : Matrix n₁ n₁ ℝ) (B : Matrix n₂ n₁ ℝ) (K : Fin M → Matrix n₁ n₁ ℝ) :
    Option (Fin M) → Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ
  | none => 1
  | some r => (Matrix.stabilizedSaddleMatrix K₀ B 0)⁻¹ * sgSpatialAr (K r)

/-- Left-multiplying the SG-MFEM matrix equation (with `G_0 = I` and
`A_0 = Matrix.stabilizedSaddleMatrix K₀ B 0`) by `A_0⁻¹` yields an equivalent `(M + 1)`-term
matrix equation whose vectorization coincides with preconditioning the Kronecker system on the
left by `(I ⊗ A_0)⁻¹ = I ⊗ A_0⁻¹`. -/
theorem sgPrecondMatrixEq_iff {M : ℕ} {n₁ n₂ n_q : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype n_q] [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n_q]
    {K₀ : Matrix n₁ n₁ ℝ} {B : Matrix n₂ n₁ ℝ} (K : Fin M → Matrix n₁ n₁ ℝ)
    {G : Fin M → Matrix n_q n_q ℝ}
    (hK₀ : K₀.PosDef) (hB : B.HasFullRowRank) (hG : ∀ r : Fin M, (G r).IsSymm)
    (f : n₁ ⊕ n₂ → ℝ) (g₀ : n_q → ℝ) (X : Matrix (n₁ ⊕ n₂) n_q ℝ) :
    let A₀ := Matrix.stabilizedSaddleMatrix K₀ B 0
    (X + ∑ r : Fin M, (A₀⁻¹ * sgSpatialAr (n₂ := n₂) (K r)) * X * G r =
      vecMulVec (A₀⁻¹ *ᵥ f) g₀ ↔
        A₀ * X * (1 : Matrix n_q n_q ℝ) +
            ∑ r : Fin M, sgSpatialAr (n₂ := n₂) (K r) * X * G r =
          vecMulVec f g₀) ∧
      ((1 : Matrix n_q n_q ℝ) ⊗ₖ A₀)⁻¹ = (1 : Matrix n_q n_q ℝ) ⊗ₖ A₀⁻¹ ∧
      (X + ∑ r : Fin M, (A₀⁻¹ * sgSpatialAr (n₂ := n₂) (K r)) * X * G r =
        vecMulVec (A₀⁻¹ *ᵥ f) g₀ ↔
          (((1 : Matrix n_q n_q ℝ) ⊗ₖ A₀)⁻¹ *
            ((1 : Matrix n_q n_q ℝ) ⊗ₖ A₀ +
              ∑ r : Fin M, G r ⊗ₖ sgSpatialAr (n₂ := n₂) (K r))) *ᵥ X.vec =
            ((1 : Matrix n_q n_q ℝ) ⊗ₖ A₀)⁻¹ *ᵥ PaperLib.Matrix.kroneckerVec g₀ f) := by
  dsimp only
  set A₀ := Matrix.stabilizedSaddleMatrix K₀ B 0
  have hunit : IsUnit A₀ := (Matrix.isUnit_stabilizedSaddleMatrix_zero_iff hK₀).mpr hB
  have hdet : IsUnit A₀.det := (isUnit_iff_isUnit_det A₀).mp hunit
  have hmul_inv : A₀ * A₀⁻¹ = 1 := mul_nonsing_inv A₀ hdet
  have hinv_mul : A₀⁻¹ * A₀ = 1 := nonsing_inv_mul A₀ hdet
  have hrhs : A₀⁻¹ * vecMulVec f g₀ = vecMulVec (A₀⁻¹ *ᵥ f) g₀ := by
    ext i j; simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul,
      mul_assoc]
  have heq1 : X + ∑ r : Fin M, (A₀⁻¹ * sgSpatialAr (n₂ := n₂) (K r)) * X * G r =
      vecMulVec (A₀⁻¹ *ᵥ f) g₀ ↔
      A₀ * X * (1 : Matrix n_q n_q ℝ) + ∑ r : Fin M, sgSpatialAr (n₂ := n₂) (K r) * X * G r =
        vecMulVec f g₀ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := congr_arg (A₀ * ·) h
      rw [Matrix.mul_add, Matrix.mul_sum, ← hrhs, ← Matrix.mul_assoc A₀ A₀⁻¹, hmul_inv,
        Matrix.one_mul] at h'
      simpa only [Matrix.mul_one, ← Matrix.mul_assoc, hmul_inv, Matrix.one_mul] using h'
    · have h' := congr_arg (A₀⁻¹ * ·) h
      rw [Matrix.mul_add, Matrix.mul_sum, hrhs] at h'
      simpa only [Matrix.mul_one, ← Matrix.mul_assoc, hinv_mul, Matrix.one_mul] using h'
  have hkron_inv : ((1 : Matrix n_q n_q ℝ) ⊗ₖ A₀)⁻¹ = (1 : Matrix n_q n_q ℝ) ⊗ₖ A₀⁻¹ :=
    inv_eq_right_inv (by rw [← mul_kronecker_mul, Matrix.mul_one, hmul_inv, one_kronecker_one])
  refine ⟨heq1, hkron_inv, ?_⟩
  have hL : multitermSylvesterMap (sgPrecondLeftFamily K₀ B K) (sgRightFamily 1 G) X =
      X + ∑ r : Fin M, (A₀⁻¹ * sgSpatialAr (n₂ := n₂) (K r)) * X * G r := by
    rw [multitermSylvesterMap_apply, Fintype.sum_option]
    simp only [sgPrecondLeftFamily, sgRightFamily, Matrix.one_mul, Matrix.mul_one, A₀]
  have hK_kron : multitermSylvesterKronecker (sgPrecondLeftFamily K₀ B K) (sgRightFamily 1 G) =
      ((1 : Matrix n_q n_q ℝ) ⊗ₖ A₀⁻¹) *
        ((1 : Matrix n_q n_q ℝ) ⊗ₖ A₀ + ∑ r : Fin M, G r ⊗ₖ sgSpatialAr (n₂ := n₂) (K r)) := by
    rw [multitermSylvesterKronecker_def, Fintype.sum_option, Matrix.mul_add, Matrix.mul_sum,
      ← mul_kronecker_mul, Matrix.mul_one, hinv_mul]
    simp only [sgPrecondLeftFamily, sgRightFamily, transpose_one, fun r ↦ (hG r).eq,
      ← mul_kronecker_mul, Matrix.one_mul, A₀]
  have hkron_rhs : ((1 : Matrix n_q n_q ℝ) ⊗ₖ A₀⁻¹) *ᵥ PaperLib.Matrix.kroneckerVec g₀ f =
      (vecMulVec (A₀⁻¹ *ᵥ f) g₀).vec := by
    rw [vec_vecMulVec_eq_kroneckerVec, PaperLib.Matrix.kronecker_mulVec_kroneckerVec, one_mulVec]
  rw [← hL, ← vec_inj, vec_multitermSylvesterMap, hK_kron, hkron_inv, hkron_rhs]

/-- For positive definite `K_0`, full-row-rank `B`, and symmetric `K_r`,
`(Matrix.stabilizedSaddleMatrix K₀ B 0)⁻¹ * sgSpatialAr K_r` is symmetric if and only if
`K_r * K_0 = K_0 * K_r` and `K_r * Bᵀ = 0`. -/
theorem isSymm_inv_sgSpatialA0_mul_sgSpatialAr_iff {n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {K₀ : Matrix n₁ n₁ ℝ} {B : Matrix n₂ n₁ ℝ} {K_r : Matrix n₁ n₁ ℝ}
    (hK₀ : K₀.PosDef) (hB : B.HasFullRowRank) (hKr : K_r.IsSymm) :
    ((Matrix.stabilizedSaddleMatrix K₀ B 0)⁻¹ * sgSpatialAr K_r).IsSymm ↔
      K_r * K₀ = K₀ * K_r ∧ K_r * Bᵀ = 0 := by
  set A₀ := Matrix.stabilizedSaddleMatrix K₀ B 0
  set A_r := sgSpatialAr (n₂ := n₂) K_r
  have hA₀_symm := (isSymm_sgSpatialBlocks (isSymm_of_posDef hK₀) hKr B).1
  have hAr_symm := (isSymm_sgSpatialBlocks (isSymm_of_posDef hK₀) hKr B).2
  have hunit : IsUnit A₀ := (Matrix.isUnit_stabilizedSaddleMatrix_zero_iff hK₀).mpr hB
  have hdet : IsUnit A₀.det := (isUnit_iff_isUnit_det A₀).mp hunit
  have hmul_inv : A₀ * A₀⁻¹ = 1 := mul_nonsing_inv A₀ hdet
  have hinv_mul : A₀⁻¹ * A₀ = 1 := nonsing_inv_mul A₀ hdet
  have hA₀_inv : A₀⁻¹ᵀ = A₀⁻¹ := by rw [transpose_nonsing_inv, hA₀_symm.eq]
  have hcomm : (A₀⁻¹ * A_r).IsSymm ↔ A_r * A₀ = A₀ * A_r := by
    rw [IsSymm, transpose_mul, hAr_symm.eq, hA₀_inv]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc A_r * A₀ = A₀ * (A₀⁻¹ * A_r) * A₀ := by rw [← Matrix.mul_assoc, hmul_inv, Matrix.one_mul]
        _ = A₀ * (A_r * A₀⁻¹) * A₀ := by rw [h]
        _ = A₀ * A_r := by rw [Matrix.mul_assoc, Matrix.mul_assoc A_r, hinv_mul, Matrix.mul_one]
    · calc A_r * A₀⁻¹ = A₀⁻¹ * (A₀ * A_r) * A₀⁻¹ := by
            rw [← Matrix.mul_assoc, hinv_mul, Matrix.one_mul]
        _ = A₀⁻¹ * (A_r * A₀) * A₀⁻¹ := by rw [← h]
        _ = A₀⁻¹ * A_r := by rw [Matrix.mul_assoc, Matrix.mul_assoc A_r, hmul_inv, Matrix.mul_one]
  rw [hcomm]
  have hp1 : A_r * A₀ = Matrix.fromBlocks (K_r * K₀) (K_r * Bᵀ) 0 0 := by
    simp [A₀, A_r, Matrix.stabilizedSaddleMatrix_def, sgSpatialAr_def, Matrix.fromBlocks_multiply]
  have hp2 : A₀ * A_r = Matrix.fromBlocks (K₀ * K_r) 0 (B * K_r) 0 := by
    simp [A₀, A_r, Matrix.stabilizedSaddleMatrix_def, sgSpatialAr_def, Matrix.fromBlocks_multiply]
  rw [hp1, hp2, fromBlocks_inj]
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, ?_, rfl⟩⟩
  rw [← transpose_transpose (B * K_r), transpose_mul, hKr.eq, h2, transpose_zero, eq_comm]

/-- Concrete `(2 + 1)`-dimensional witness where `K_0`, `K_1` are SPD, `B` has full row rank, and
`(Matrix.stabilizedSaddleMatrix K₀ B 0)⁻¹ * sgSpatialAr K₁` is nonsymmetric. -/
theorem exists_nonsymm_sgPrecondLeftMatrix :
    ∃ (K₀ K₁ : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ),
      K₀.PosDef ∧ K₁.PosDef ∧ B.HasFullRowRank ∧
        ¬ ((Matrix.stabilizedSaddleMatrix K₀ B 0)⁻¹ * sgSpatialAr K₁).IsSymm := by
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  have hB : B.HasFullRowRank := Matrix.hasFullRowRank_iff_transpose_mulVec_injective.mpr
    fun p q hpq ↦ by ext i; fin_cases i; simpa [B, mulVec, dotProduct] using congr_fun hpq 0
  refine ⟨1, Matrix.diagonal ![1, 2], B, PosDef.one,
    posDef_diagonal_iff.mpr (fun i ↦ by fin_cases i <;> norm_num), hB, ?_⟩
  rw [isSymm_inv_sgSpatialA0_mul_sgSpatialAr_iff PosDef.one hB (isSymm_diagonal _)]
  rintro ⟨_, hzero⟩
  have h00 := congr_fun (congr_fun hzero 0) 0
  norm_num [B, Matrix.mul_apply, Matrix.diagonal] at h00

end MeanBasedPreconditioning

/-! ### 4. Reordered saddle-point matrix, constraint preconditioner, and spectral clustering -/

section ConstraintPreconditioner

/-- Velocity `(1, 1)` Kronecker block `G_0 ⊗ K_0 + ∑_{r=1}^M G_r ⊗ K_r` on `n_q × n₁`. -/
def sgVelocityKronecker {M : ℕ} {n_q n₁ : Type*}
    (G₀ : Matrix n_q n_q ℝ) (K₀ : Matrix n₁ n₁ ℝ)
    (G : Fin M → Matrix n_q n_q ℝ) (K : Fin M → Matrix n₁ n₁ ℝ) :
    Matrix (n_q × n₁) (n_q × n₁) ℝ :=
  G₀ ⊗ₖ K₀ + ∑ r : Fin M, G r ⊗ₖ K r

theorem sgVelocityKronecker_def {M : ℕ} {n_q n₁ : Type*}
    (G₀ : Matrix n_q n_q ℝ) (K₀ : Matrix n₁ n₁ ℝ)
    (G : Fin M → Matrix n_q n_q ℝ) (K : Fin M → Matrix n₁ n₁ ℝ) :
    sgVelocityKronecker G₀ K₀ G K = G₀ ⊗ₖ K₀ + ∑ r : Fin M, G r ⊗ₖ K r := by rfl

/-- Degree-of-freedom permutation equivalence `n_q × (n₁ ⊕ n₂) ≃ (n_q × n₁) ⊕ (n_q × n₂)`. -/
def sgDofPerm (n_q n₁ n₂ : Type*) : n_q × (n₁ ⊕ n₂) ≃ (n_q × n₁) ⊕ (n_q × n₂) :=
  Equiv.prodSumDistrib n_q n₁ n₂

/-- Symmetric permutation congruence (`Matrix.reindex` along `sgDofPerm`) transforms both
`I ⊗ A_0 + ∑_r G_r ⊗ A_r` into
`Matrix.stabilizedSaddleMatrix (sgVelocityKronecker 1 K₀ G K) (I ⊗ B) 0` and
`I ⊗ A_0` into `Matrix.stabilizedSaddleMatrix (I ⊗ K₀) (I ⊗ B) 0`. -/
theorem reindex_sgKronecker_eq_sgSaddleMatrix {M : ℕ} {n_q n₁ n₂ : Type*} [DecidableEq n_q]
    (K₀ : Matrix n₁ n₁ ℝ) (B : Matrix n₂ n₁ ℝ)
    (G : Fin M → Matrix n_q n_q ℝ) (K : Fin M → Matrix n₁ n₁ ℝ) :
    Matrix.reindex (sgDofPerm n_q n₁ n₂) (sgDofPerm n_q n₁ n₂)
        ((1 : Matrix n_q n_q ℝ) ⊗ₖ Matrix.stabilizedSaddleMatrix K₀ B 0 +
          ∑ r : Fin M, G r ⊗ₖ sgSpatialAr (K r)) =
      Matrix.stabilizedSaddleMatrix (sgVelocityKronecker 1 K₀ G K)
        ((1 : Matrix n_q n_q ℝ) ⊗ₖ B) 0 ∧
    Matrix.reindex (sgDofPerm n_q n₁ n₂) (sgDofPerm n_q n₁ n₂)
        ((1 : Matrix n_q n_q ℝ) ⊗ₖ Matrix.stabilizedSaddleMatrix K₀ B 0) =
      Matrix.stabilizedSaddleMatrix ((1 : Matrix n_q n_q ℝ) ⊗ₖ K₀)
        ((1 : Matrix n_q n_q ℝ) ⊗ₖ B) 0 := by
  refine ⟨?_, ?_⟩
  · ext (⟨q₁, u₁⟩ | ⟨q₁, p₁⟩) (⟨q₂, u₂⟩ | ⟨q₂, p₂⟩) <;>
      simp [sgDofPerm, Matrix.stabilizedSaddleMatrix_def, sgSpatialAr,
        sgVelocityKronecker_def, Matrix.sum_apply, kroneckerMap_apply, Matrix.one_apply, eq_comm]
  · ext (⟨q₁, u₁⟩ | ⟨q₁, p₁⟩) (⟨q₂, u₂⟩ | ⟨q₂, p₂⟩) <;>
      simp [sgDofPerm, Matrix.stabilizedSaddleMatrix_def, kroneckerMap_apply, Matrix.one_apply,
        eq_comm]

/-- Discrete tensor-product velocity field
`u_{h,q}(x, y) = ∑_{(a, i)} u_{(a, i)} ψ_a(y) φ_i(x)`. -/
def sgVelocityField {D : Type*} {M : ℕ} {n_q n₁ d : Type*} [Fintype n_q] [Fintype n₁]
    (φ : n₁ → D → d → ℝ) (ψ : n_q → (Fin M → ℝ) → ℝ)
    (u : n_q × n₁ → ℝ) (p : D × (Fin M → ℝ)) : d → ℝ :=
  ∑ ai : n_q × n₁, (u ai * ψ ai.1 p.2) • φ ai.2 p.1

private theorem sgVelocityField_sq_expand {D : Type*} {M : ℕ} {n_q n₁ d : Type*}
    [Fintype n_q] [Fintype n₁] [Fintype d]
    (φ : n₁ → D → d → ℝ) (ψ : n_q → (Fin M → ℝ) → ℝ)
    (u : n_q × n₁ → ℝ) (p : D × (Fin M → ℝ)) :
    sgVelocityField φ ψ u p ⬝ᵥ sgVelocityField φ ψ u p =
      ∑ ai : n_q × n₁, ∑ bj : n_q × n₁,
        u ai * (u bj * ((φ ai.2 p.1 ⬝ᵥ φ bj.2 p.1) * (ψ ai.1 p.2 * ψ bj.1 p.2))) := by
  simp only [sgVelocityField, sum_dotProduct]
  simp only [dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun ai _ ↦ Finset.sum_congr rfl fun bj _ ↦ by ring

private theorem kronecker_velocity_quadForm_integral
    {D : Type*} [MeasurableSpace D] {M : ℕ} {n_q n₁ d : Type*}
    [Fintype n_q] [Fintype n₁] [Fintype d]
    {μ_D : Measure D} {μ_Γ : Measure (Fin M → ℝ)} [SFinite μ_D] [SFinite μ_Γ]
    {w : D → ℝ} {η : (Fin M → ℝ) → ℝ} {φ : n₁ → D → d → ℝ} {ψ : n_q → (Fin M → ℝ) → ℝ}
    (hw : MemLp w ⊤ μ_D) (hη : MemLp η ⊤ μ_Γ)
    (hφ : ∀ i j : n₁, Integrable (fun x ↦ φ i x ⬝ᵥ φ j x) μ_D)
    (hψ : ∀ a b : n_q, Integrable (fun y ↦ ψ a y * ψ b y) μ_Γ) (u : n_q × n₁ → ℝ) :
    Integrable (fun p : D × (Fin M → ℝ) ↦
      (w p.1 * η p.2) * (sgVelocityField φ ψ u p ⬝ᵥ sgVelocityField φ ψ u p)) (μ_D.prod μ_Γ) ∧
    u ⬝ᵥ (((Matrix.of fun a b ↦ ∫ y, η y * (ψ a y * ψ b y) ∂μ_Γ) ⊗ₖ
      spatialVelocityMatrix μ_D w φ) *ᵥ u) =
      ∫ p, (w p.1 * η p.2) * (sgVelocityField φ ψ u p ⬝ᵥ sgVelocityField φ ψ u p)
        ∂(μ_D.prod μ_Γ) := by
  have hint_prod : ∀ ai bj : n_q × n₁, Integrable (fun p : D × (Fin M → ℝ) ↦
      u ai * (u bj * ((w p.1 * (φ ai.2 p.1 ⬝ᵥ φ bj.2 p.1)) *
        (η p.2 * (ψ ai.1 p.2 * ψ bj.1 p.2))))) (μ_D.prod μ_Γ) := fun ai bj ↦
    (((integrable_mul_of_memLp_top hw (hφ ai.2 bj.2)).mul_prod
      (integrable_mul_of_memLp_top hη (hψ ai.1 bj.1))).const_mul (u bj)).const_mul (u ai)
  have hpt : (fun p : D × (Fin M → ℝ) ↦
      (w p.1 * η p.2) * (sgVelocityField φ ψ u p ⬝ᵥ sgVelocityField φ ψ u p)) =
      fun p ↦ ∑ ai : n_q × n₁, ∑ bj : n_q × n₁,
        u ai * (u bj * ((w p.1 * (φ ai.2 p.1 ⬝ᵥ φ bj.2 p.1)) *
          (η p.2 * (ψ ai.1 p.2 * ψ bj.1 p.2)))) := by
    ext p; rw [sgVelocityField_sq_expand, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ai _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun bj _ ↦ by ring
  have hint_tot : Integrable (fun p : D × (Fin M → ℝ) ↦
      (w p.1 * η p.2) * (sgVelocityField φ ψ u p ⬝ᵥ sgVelocityField φ ψ u p)) (μ_D.prod μ_Γ) := by
    rw [hpt]; exact integrable_sum_finset _ fun ai _ ↦ integrable_sum_finset _ fun bj _ ↦
      hint_prod ai bj
  refine ⟨hint_tot, ?_⟩
  rw [hpt, integral_sum_finset _ fun ai _ ↦ integrable_sum_finset _ fun bj _ ↦ hint_prod ai bj]
  change ∑ ai : n_q × n₁, u ai * (∑ bj : n_q × n₁,
    ((Matrix.of fun a b ↦ ∫ y, η y * (ψ a y * ψ b y) ∂μ_Γ) ⊗ₖ
      spatialVelocityMatrix μ_D w φ) ai bj * u bj) = _
  simp only [kroneckerMap_apply, Matrix.of_apply, spatialVelocityMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ai _ ↦ ?_
  rw [integral_sum_finset _ fun bj _ ↦ hint_prod ai bj]
  refine Finset.sum_congr rfl fun bj _ ↦ ?_
  rw [integral_const_mul, integral_const_mul,
    integral_prod_mul (fun x ↦ w x * (φ ai.2 x ⬝ᵥ φ bj.2 x))
      (fun y ↦ η y * (ψ ai.1 y * ψ bj.1 y))]
  ring

/-- Integral quadratic-form representations and `[1 - τ, 1 + τ]` Rayleigh-quotient bounds on the
`(1, 1)` velocity Kronecker block `sgVelocityKronecker` relative to `I ⊗ K_0`. -/
theorem sgVelocityKronecker_rayleigh_bounds
    {D : Type*} [MeasurableSpace D] {M : ℕ} {n_q n₁ d : Type*}
    [Fintype n_q] [DecidableEq n_q] [Fintype n₁] [Fintype d]
    {μ_D : Measure D} {μ_Γ : Measure (Fin M → ℝ)} [SFinite μ_D] [SFinite μ_Γ]
    {κ₀ : D → ℝ} {κ₀_min κ₀_max : ℝ} {κ : Fin M → D → ℝ}
    {φ : n₁ → D → d → ℝ} {ψ : n_q → (Fin M → ℝ) → ℝ}
    (hMean : IsMeanPermBoundedBy μ_D κ₀ κ₀_min κ₀_max)
    (hκ : ∀ r : Fin M, MemLp (κ r) ⊤ μ_D) (hCube : ∀ᵐ y ∂μ_Γ, y ∈ paramCube M)
    (hτ : klPerturbRatio μ_D κ₀_min κ < 1)
    (hφ : ∀ i j : n₁, Integrable (fun x ↦ φ i x ⬝ᵥ φ j x) μ_D)
    (hψ : ∀ a b : n_q, Integrable (fun y ↦ ψ a y * ψ b y) μ_Γ)
    (hOrtho : ∀ a b : n_q, ∫ y, ψ a y * ψ b y ∂μ_Γ = if a = b then 1 else 0)
    (u : n_q × n₁ → ℝ) :
    let τ := klPerturbRatio μ_D κ₀_min κ
    let K₀ := spatialVelocityMatrix μ_D κ₀ φ
    let K := fun r ↦ spatialVelocityMatrix μ_D (κ r) φ
    let G := sgParamMatrix μ_Γ ψ
    u ⬝ᵥ (((1 : Matrix n_q n_q ℝ) ⊗ₖ K₀) *ᵥ u) =
        ∫ p, κ₀ p.1 * (sgVelocityField φ ψ u p ⬝ᵥ sgVelocityField φ ψ u p) ∂(μ_D.prod μ_Γ) ∧
      u ⬝ᵥ (sgVelocityKronecker 1 K₀ G K *ᵥ u) =
        ∫ p, invPermeability κ₀ κ p *
          (sgVelocityField φ ψ u p ⬝ᵥ sgVelocityField φ ψ u p) ∂(μ_D.prod μ_Γ) ∧
      (1 - τ) * (u ⬝ᵥ (((1 : Matrix n_q n_q ℝ) ⊗ₖ K₀) *ᵥ u)) ≤
          u ⬝ᵥ (sgVelocityKronecker 1 K₀ G K *ᵥ u) ∧
      u ⬝ᵥ (sgVelocityKronecker 1 K₀ G K *ᵥ u) ≤
          (1 + τ) * (u ⬝ᵥ (((1 : Matrix n_q n_q ℝ) ⊗ₖ K₀) *ᵥ u)) := by
  set τ := klPerturbRatio μ_D κ₀_min κ
  have h1_lp : MemLp (fun _ : Fin M → ℝ ↦ (1 : ℝ)) ⊤ μ_Γ := memLp_top_const 1
  have hy_lp : ∀ r : Fin M, MemLp (fun y : Fin M → ℝ ↦ y r) ⊤ μ_Γ := fun r ↦ by
    refine memLp_top_of_bound (continuous_apply r).measurable.aestronglyMeasurable 1 ?_
    filter_upwards [hCube] with y hy; rw [Real.norm_eq_abs]; exact abs_le.mpr (hy r)
  obtain ⟨hint0, hbase⟩ := kronecker_velocity_quadForm_integral hMean.1 h1_lp hφ hψ u
  simp only [one_mul, mul_one] at hint0 hbase
  have hG₀ : (Matrix.of fun a b ↦ ∫ y, ψ a y * ψ b y ∂μ_Γ) = (1 : Matrix n_q n_q ℝ) :=
    sgMassMatrix_eq_one_of_orthonormal μ_Γ ψ hOrtho
  rw [hG₀] at hbase
  have hmode := fun r ↦ kronecker_velocity_quadForm_integral (hκ r) (hy_lp r) hφ hψ u
  have hmode_eq : ∀ r : Fin M,
      u ⬝ᵥ ((sgParamMatrix μ_Γ ψ r ⊗ₖ spatialVelocityMatrix μ_D (κ r) φ) *ᵥ u) =
        ∫ p, (κ r p.1 * p.2 r) *
          (sgVelocityField φ ψ u p ⬝ᵥ sgVelocityField φ ψ u p) ∂(μ_D.prod μ_Γ) := by
    intro r; simpa [sgParamMatrix, mul_assoc] using (hmode r).2
  have hfull : u ⬝ᵥ (sgVelocityKronecker 1 (spatialVelocityMatrix μ_D κ₀ φ)
      (sgParamMatrix μ_Γ ψ) (fun r ↦ spatialVelocityMatrix μ_D (κ r) φ) *ᵥ u) =
      ∫ p, invPermeability κ₀ κ p *
        (sgVelocityField φ ψ u p ⬝ᵥ sgVelocityField φ ψ u p) ∂(μ_D.prod μ_Γ) := by
    rw [sgVelocityKronecker_def, add_mulVec, dotProduct_add, sum_mulVec, dotProduct_sum, hbase]
    simp_rw [hmode_eq]
    rw [← integral_sum_finset _ fun r _ ↦ (hmode r).1,
      ← integral_add hint0 (integrable_sum_finset _ fun r _ ↦ (hmode r).1)]
    congr 1 with p; simp [invPermeability_apply, add_mul, Finset.sum_mul]
  rcases invPermeability_bounds_of_klPerturbRatio_lt_one hMean hκ hCube hτ with
    ⟨_, hrel, _, _, hInvLp, _⟩
  have hsq_int : Integrable (fun p : D × (Fin M → ℝ) ↦
      sgVelocityField φ ψ u p ⬝ᵥ sgVelocityField φ ψ u p) (μ_D.prod μ_Γ) := by
    simpa only [one_mul, mul_one] using
      (kronecker_velocity_quadForm_integral (memLp_top_const 1) h1_lp hφ hψ u).1
  have hint_inv := integrable_mul_of_memLp_top hInvLp hsq_int
  refine ⟨hbase, hfull, ?_, ?_⟩
  · rw [hbase, hfull, ← integral_const_mul]
    refine integral_mono_ae (hint0.const_mul (1 - τ)) hint_inv ?_
    filter_upwards [hrel] with p hp; rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hp.1 (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  · rw [hbase, hfull, ← integral_const_mul]
    refine integral_mono_ae hint_inv (hint0.const_mul (1 + τ)) ?_
    filter_upwards [hrel] with p hp; rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hp.2 (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- Constraint-preconditioned saddle-point spectral clustering theorem for
`A_sp = Matrix.stabilizedSaddleMatrix K_blk C_blk 0` and
`P_sp = Matrix.stabilizedSaddleMatrix K₀_blk C_blk 0`: `P_sp` is nonsingular, `1` is an
eigenvalue of `P_sp⁻¹ * A_sp` with geometric multiplicity at least `Fintype.card P`, and every
complex or real eigenvalue is real and either equals `1` or arises from `ker C_blk`. -/
theorem constraintPrecond_saddle_spectrum {U P : Type*}
    [Fintype U] [Fintype P] [DecidableEq U] [DecidableEq P]
    {K_blk K₀_blk : Matrix U U ℝ} {C_blk : Matrix P U ℝ}
    (hK_symm : K_blk.IsSymm) (hK₀_pd : K₀_blk.PosDef) (hC_rank : C_blk.HasFullRowRank) :
    let A_sp := Matrix.stabilizedSaddleMatrix K_blk C_blk 0
    let P_sp := Matrix.stabilizedSaddleMatrix K₀_blk C_blk 0
    let M_pre := P_sp⁻¹ * A_sp
    IsUnit P_sp ∧
      (∀ (μ : ℝ) (z : U ⊕ P → ℝ), M_pre *ᵥ z = μ • z ↔ A_sp *ᵥ z = μ • (P_sp *ᵥ z)) ∧
      (∀ p : P → ℝ, M_pre *ᵥ Sum.elim (0 : U → ℝ) p = Sum.elim (0 : U → ℝ) p) ∧
      Fintype.card P ≤ Module.finrank ℝ (Module.End.eigenspace M_pre.mulVecLin 1) ∧
      (∀ (μ : ℂ) (z : U ⊕ P → ℂ), z ≠ 0 →
        (M_pre.map Complex.ofReal) *ᵥ z = μ • z →
          μ.im = 0 ∧ (μ = 1 ∨
            let ur : U → ℝ := fun i ↦ (z (Sum.inl i)).re
            let ui : U → ℝ := fun i ↦ (z (Sum.inl i)).im
            (ur ≠ 0 ∨ ui ≠ 0) ∧ C_blk *ᵥ ur = 0 ∧ C_blk *ᵥ ui = 0 ∧
              ur ⬝ᵥ (K_blk *ᵥ ur) + ui ⬝ᵥ (K_blk *ᵥ ui) =
                μ.re * (ur ⬝ᵥ (K₀_blk *ᵥ ur) + ui ⬝ᵥ (K₀_blk *ᵥ ui)))) ∧
      (∀ (μ : ℝ) (z : U ⊕ P → ℝ), z ≠ 0 → M_pre *ᵥ z = μ • z →
        μ = 1 ∨ ∃ u : U → ℝ, u ≠ 0 ∧ C_blk *ᵥ u = 0 ∧
          u ⬝ᵥ (K_blk *ᵥ u) = μ * (u ⬝ᵥ (K₀_blk *ᵥ u))) := by
  set A_sp := Matrix.stabilizedSaddleMatrix K_blk C_blk 0
  set P_sp := Matrix.stabilizedSaddleMatrix K₀_blk C_blk 0
  set M_pre := P_sp⁻¹ * A_sp
  have hC_inj : Function.Injective C_blkᵀ.mulVec := hC_rank.transpose_mulVec_injective
  have hP_unit : IsUnit P_sp := (Matrix.isUnit_stabilizedSaddleMatrix_zero_iff hK₀_pd).mpr hC_rank
  have hP_det : IsUnit P_sp.det := (isUnit_iff_isUnit_det P_sp).mp hP_unit
  have hmul_inv : P_sp * P_sp⁻¹ = 1 := mul_nonsing_inv P_sp hP_det
  have hinv_mul : P_sp⁻¹ * P_sp = 1 := nonsing_inv_mul P_sp hP_det
  have heig_iff : ∀ (μ : ℝ) (z : U ⊕ P → ℝ),
      M_pre *ᵥ z = μ • z ↔ A_sp *ᵥ z = μ • (P_sp *ᵥ z) := fun μ z ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := congr_arg (P_sp *ᵥ ·) h
      rwa [mulVec_mulVec, ← Matrix.mul_assoc, hmul_inv, Matrix.one_mul, mulVec_smul] at h'
    · have h' := congr_arg (P_sp⁻¹ *ᵥ ·) h
      rwa [mulVec_mulVec, mulVec_smul, mulVec_mulVec, hinv_mul, one_mulVec] at h'
  have hp_eig : ∀ p : P → ℝ, M_pre *ᵥ Sum.elim (0 : U → ℝ) p = Sum.elim (0 : U → ℝ) p := fun p ↦ by
    simpa [one_smul, A_sp, P_sp, Matrix.stabilizedSaddleMatrix_def, fromBlocks_mulVec] using
      (heig_iff 1 (Sum.elim (0 : U → ℝ) p)).mpr
        (by simp [A_sp, P_sp, Matrix.stabilizedSaddleMatrix_def, fromBlocks_mulVec])
  have hmult : Fintype.card P ≤ Module.finrank ℝ (Module.End.eigenspace M_pre.mulVecLin 1) := by
    let ι : (P → ℝ) →ₗ[ℝ] (U ⊕ P → ℝ) :=
      { toFun := fun p ↦ Sum.elim (0 : U → ℝ) p
        map_add' := fun p q ↦ by ext (i | j) <;> simp
        map_smul' := fun c p ↦ by ext (i | j) <;> simp }
    have hι_inj : Function.Injective ι := fun p q hpq ↦ funext fun j ↦ congr_fun hpq (Sum.inr j)
    have hle : LinearMap.range ι ≤ Module.End.eigenspace M_pre.mulVecLin 1 := by
      rintro _ ⟨p, rfl⟩; rw [Module.End.mem_eigenspace_iff, one_smul]; exact hp_eig p
    exact (Module.finrank_pi ℝ).symm.trans_le
      ((LinearMap.finrank_range_of_inj hι_inj).symm ▸ Submodule.finrank_mono hle)
  have hC_main : ∀ (μ : ℂ) (z : U ⊕ P → ℂ), z ≠ 0 →
      (M_pre.map Complex.ofReal) *ᵥ z = μ • z →
        μ.im = 0 ∧ (μ = 1 ∨
          let ur : U → ℝ := fun i ↦ (z (Sum.inl i)).re
          let ui : U → ℝ := fun i ↦ (z (Sum.inl i)).im
          (ur ≠ 0 ∨ ui ≠ 0) ∧ C_blk *ᵥ ur = 0 ∧ C_blk *ᵥ ui = 0 ∧
            ur ⬝ᵥ (K_blk *ᵥ ur) + ui ⬝ᵥ (K_blk *ᵥ ui) =
              μ.re * (ur ⬝ᵥ (K₀_blk *ᵥ ur) + ui ⬝ᵥ (K₀_blk *ᵥ ui))) := by
    intro μ z hz hMz
    have hmap_mul : ∀ (X Y : Matrix (U ⊕ P) (U ⊕ P) ℝ),
        (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := fun X Y ↦ by
      ext i j; simp [Matrix.mul_apply]
    have hAz : (A_sp.map Complex.ofReal) *ᵥ z = μ • ((P_sp.map Complex.ofReal) *ᵥ z) := by
      have h' := congr_arg ((P_sp.map Complex.ofReal) *ᵥ ·) hMz
      rwa [mulVec_mulVec, ← hmap_mul P_sp M_pre, ← Matrix.mul_assoc, hmul_inv, Matrix.one_mul,
        mulVec_smul] at h'
    by_cases hμ1 : μ = 1
    · exact ⟨by simp [hμ1], Or.inl hμ1⟩
    · set u : U → ℂ := z ∘ Sum.inl
      set p : P → ℂ := z ∘ Sum.inr
      have hA_b : A_sp.map Complex.ofReal = Matrix.fromBlocks (K_blk.map Complex.ofReal)
          (C_blk.map Complex.ofReal)ᵀ (C_blk.map Complex.ofReal) 0 := by
        ext (i | j) (k | l) <;> simp [A_sp, Matrix.stabilizedSaddleMatrix_def]
      have hP_b : P_sp.map Complex.ofReal = Matrix.fromBlocks (K₀_blk.map Complex.ofReal)
          (C_blk.map Complex.ofReal)ᵀ (C_blk.map Complex.ofReal) 0 := by
        ext (i | j) (k | l) <;> simp [P_sp, Matrix.stabilizedSaddleMatrix_def]
      rw [hA_b, hP_b] at hAz
      simp only [fromBlocks_mulVec, zero_mulVec, add_zero] at hAz
      have heq1 : (K_blk.map Complex.ofReal) *ᵥ u + (C_blk.map Complex.ofReal)ᵀ *ᵥ p =
          μ • ((K₀_blk.map Complex.ofReal) *ᵥ u + (C_blk.map Complex.ofReal)ᵀ *ᵥ p) :=
        funext fun i ↦ congr_fun hAz (Sum.inl i)
      have heq2 : (C_blk.map Complex.ofReal) *ᵥ u =
          μ • ((C_blk.map Complex.ofReal) *ᵥ u) :=
        funext fun j ↦ congr_fun hAz (Sum.inr j)
      have hCu : (C_blk.map Complex.ofReal) *ᵥ u = 0 := by
        have hsub : (1 - μ) • ((C_blk.map Complex.ofReal) *ᵥ u) = 0 := by
          rw [sub_smul, one_smul, ← heq2, sub_self]
        exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Ne.symm hμ1))
      set ur : U → ℝ := fun i ↦ (u i).re
      set ui : U → ℝ := fun i ↦ (u i).im
      have hur_ker : C_blk *ᵥ ur = 0 := funext fun j ↦ by
        simpa [ur, mulVec, dotProduct] using congr_arg Complex.re (congr_fun hCu j)
      have hui_ker : C_blk *ᵥ ui = 0 := funext fun j ↦ by
        simpa [ui, mulVec, dotProduct] using congr_arg Complex.im (congr_fun hCu j)
      have hur_or_ui : ur ≠ 0 ∨ ui ≠ 0 := by
        by_contra hboth; push Not at hboth
        have hu0 : u = 0 := funext fun i ↦
          Complex.ext (congr_fun hboth.1 i) (congr_fun hboth.2 i)
        simp only [hu0, mulVec_zero, zero_add] at heq1
        have hCp : (C_blk.map Complex.ofReal)ᵀ *ᵥ p = 0 := by
          have hsub : (1 - μ) • ((C_blk.map Complex.ofReal)ᵀ *ᵥ p) = 0 := by
            rw [sub_smul, one_smul, ← heq1, sub_self]
          exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Ne.symm hμ1))
        have hpre : (fun j ↦ (p j).re) = 0 := hC_inj (by
          rw [mulVec_zero]; ext i
          simpa [mulVec, dotProduct] using congr_arg Complex.re (congr_fun hCp i))
        have hpim : (fun j ↦ (p j).im) = 0 := hC_inj (by
          rw [mulVec_zero]; ext i
          simpa [mulVec, dotProduct] using congr_arg Complex.im (congr_fun hCp i))
        exact hz (funext fun x ↦ match x with
          | Sum.inl i => congr_fun hu0 i
          | Sum.inr j => Complex.ext (congr_fun hpre j) (congr_fun hpim j))
      have horth_C : star u ⬝ᵥ ((C_blk.map Complex.ofReal)ᵀ *ᵥ p) = 0 := by
        have h1 : star u ⬝ᵥ ((C_blk.map Complex.ofReal)ᵀ *ᵥ p) =
            star ((C_blk.map Complex.ofReal) *ᵥ u) ⬝ᵥ p := by
          simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def, Matrix.transpose_apply,
            Matrix.map_apply, map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [h1, hCu, star_zero, zero_dotProduct]
      have hdot := congr_arg (star u ⬝ᵥ ·) heq1
      have hSymm_qf : ∀ {M : Matrix U U ℝ}, M.IsSymm →
          star u ⬝ᵥ ((M.map Complex.ofReal) *ᵥ u) =
            ((ur ⬝ᵥ (M *ᵥ ur) + ui ⬝ᵥ (M *ᵥ ui) : ℝ) : ℂ) := by
        intro M hM
        refine Complex.ext ?_ ?_
        · simp only [Complex.ofReal_re, Complex.ofReal_im, dotProduct, mulVec, Pi.star_apply,
            RCLike.star_def, Complex.conj_re, Complex.conj_im, Matrix.map_apply, Complex.re_sum,
            Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, add_zero, neg_mul, sub_neg_eq_add,
            ur, ui, Finset.mul_sum, Finset.sum_add_distrib]
        · simp only [Complex.ofReal_re, Complex.ofReal_im, dotProduct, mulVec, Pi.star_apply,
            RCLike.star_def, Complex.conj_re, Complex.conj_im, Matrix.map_apply, Complex.im_sum,
            Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, add_zero, neg_mul, Finset.mul_sum,
            Finset.sum_add_distrib]
          have hswap : (∑ x : U, ∑ x_1 : U, -((u x).im * (M x x_1 * (u x_1).re))) =
              -(∑ x : U, ∑ x_1 : U, (u x).re * (M x x_1 * (u x_1).im)) := by
            rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hij := hM.apply j i
            linarith [show (u j).im * (M j i * (u i).re) = (u i).re * (M i j * (u j).im) by
              rw [hij]; ring]
          linarith
      have hK_qf := hSymm_qf hK_symm
      have hK₀_qf := hSymm_qf (isSymm_of_posDef hK₀_pd)
      rw [dotProduct_add, dotProduct_smul, dotProduct_add, horth_C, add_zero, add_zero,
        smul_eq_mul, hK_qf, hK₀_qf] at hdot
      set denom : ℝ := ur ⬝ᵥ (K₀_blk *ᵥ ur) + ui ⬝ᵥ (K₀_blk *ᵥ ui)
      have hdenom_pos : 0 < denom := by
        have h0_r : 0 ≤ ur ⬝ᵥ (K₀_blk *ᵥ ur) := by
          simpa using hK₀_pd.posSemidef.dotProduct_mulVec_nonneg ur
        have h0_i : 0 ≤ ui ⬝ᵥ (K₀_blk *ᵥ ui) := by
          simpa using hK₀_pd.posSemidef.dotProduct_mulVec_nonneg ui
        rcases hur_or_ui with hne | hne
        · have hp := hK₀_pd.dotProduct_mulVec_pos hne; rw [star_trivial] at hp; linarith
        · have hp := hK₀_pd.dotProduct_mulVec_pos hne; rw [star_trivial] at hp; linarith
      have him_eq : 0 = μ.im * denom := by
        simpa [Complex.mul_im] using congr_arg Complex.im hdot
      have hμ_im : μ.im = 0 := (mul_eq_zero.mp him_eq.symm).resolve_right hdenom_pos.ne'
      have hre_eq : ur ⬝ᵥ (K_blk *ᵥ ur) + ui ⬝ᵥ (K_blk *ᵥ ui) = μ.re * denom := by
        simpa [Complex.mul_re, hμ_im] using congr_arg Complex.re hdot
      exact ⟨hμ_im, Or.inr ⟨hur_or_ui, hur_ker, hui_ker, hre_eq⟩⟩
  refine ⟨hP_unit, heig_iff, hp_eig, hmult, hC_main, fun μ z hz hMz ↦ ?_⟩
  let zC : U ⊕ P → ℂ := fun x ↦ (z x : ℂ)
  have hzC_ne : zC ≠ 0 := fun h0 ↦ hz (funext fun x ↦ Complex.ofReal_eq_zero.mp (congr_fun h0 x))
  have hMzC : (M_pre.map Complex.ofReal) *ᵥ zC = (μ : ℂ) • zC := by
    ext x; have hx := congr_fun hMz x
    simp only [zC, mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
    exact_mod_cast hx
  rcases (hC_main (μ : ℂ) zC hzC_ne hMzC).2 with h1 | ⟨hor, hur_k, _, hre_eq⟩
  · exact Or.inl (by exact_mod_cast h1)
  · simp only [zC, Complex.ofReal_re, Complex.ofReal_im] at hor hur_k hre_eq
    have hui0 : (fun _ : U ↦ (0 : ℝ)) = 0 := rfl
    rw [hui0] at hor hre_eq
    exact Or.inr ⟨fun i ↦ z (Sum.inl i), hor.resolve_right (not_not.mpr rfl), hur_k,
      by simpa using hre_eq⟩

private theorem posDef_one_kronecker {n_q n₁ : Type*} [Finite n_q] [DecidableEq n_q]
    [Finite n₁] {K₀ : Matrix n₁ n₁ ℝ} (hK₀ : K₀.PosDef) :
    ((1 : Matrix n_q n_q ℝ) ⊗ₖ K₀).PosDef := by
  cases nonempty_fintype n_q
  cases nonempty_fintype n₁
  have hK₀_symm := isSymm_of_posDef hK₀
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u hu ↦ ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext ⟨q₁, i₁⟩ ⟨q₂, i₂⟩; simp [kroneckerMap_apply, Matrix.one_apply, eq_comm, hK₀_symm.apply]
  · rw [star_trivial]
    have hsum : u ⬝ᵥ (((1 : Matrix n_q n_q ℝ) ⊗ₖ K₀) *ᵥ u) =
        ∑ q : n_q, (fun i ↦ u (q, i)) ⬝ᵥ (K₀ *ᵥ fun i ↦ u (q, i)) := by
      simp only [dotProduct, mulVec, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; rw [Finset.sum_eq_single q]
      · simp
      · intro q' _ hq'; simp [hq'.symm]
      · intro h; exact absurd (Finset.mem_univ q) h
    rw [hsum]
    obtain ⟨⟨q₀, i₀⟩, hne⟩ := Function.ne_iff.mp hu
    have hpos := hK₀.dotProduct_mulVec_pos (x := fun i ↦ u (q₀, i)) (fun h0 ↦ hne (congr_fun h0 i₀))
    rw [star_trivial] at hpos
    exact Finset.sum_pos'
      (fun q _ ↦ by simpa using hK₀.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ u (q, i)))
      ⟨q₀, Finset.mem_univ q₀, hpos⟩

/-- Complete spectral clustering theorem for the constraint-preconditioned SG-MFEM Darcy saddle
system `𝒫⁻¹ 𝒜` where `𝒫 = Matrix.stabilizedSaddleMatrix (I ⊗ K₀) (I ⊗ B) 0` and
`𝒜 = Matrix.stabilizedSaddleMatrix (sgVelocityKronecker 1 K₀ G K) (I ⊗ B) 0`: `𝒫` is
nonsingular, `1` has geometric multiplicity at least `Fintype.card n_q * Fintype.card n₂`, and
every complex or real eigenvalue is real, positive, and contained in `[1 - τ, 1 + τ]`. -/
theorem sgSaddlePrecond_spectrum
    {D : Type*} [MeasurableSpace D] {M : ℕ} {n_q n₁ n₂ d : Type*}
    [Fintype n_q] [DecidableEq n_q] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [Fintype d]
    {μ_D : Measure D} {μ_Γ : Measure (Fin M → ℝ)} [SFinite μ_D] [SFinite μ_Γ]
    {κ₀ : D → ℝ} {κ₀_min κ₀_max : ℝ} {κ : Fin M → D → ℝ}
    {φ : n₁ → D → d → ℝ} {ψ : n_q → (Fin M → ℝ) → ℝ} {B : Matrix n₂ n₁ ℝ}
    (hMean : IsMeanPermBoundedBy μ_D κ₀ κ₀_min κ₀_max)
    (hκ : ∀ r : Fin M, MemLp (κ r) ⊤ μ_D) (hCube : ∀ᵐ y ∂μ_Γ, y ∈ paramCube M)
    (hτ : klPerturbRatio μ_D κ₀_min κ < 1)
    (hφ_int : ∀ i j : n₁, Integrable (fun x ↦ φ i x ⬝ᵥ φ j x) μ_D)
    (hφ_indep : ∀ c : n₁ → ℝ, c ≠ 0 →
      0 < ∫ x, (∑ i, (c i) • φ i x) ⬝ᵥ (∑ i, (c i) • φ i x) ∂μ_D)
    (hψ_int : ∀ a b : n_q, Integrable (fun y ↦ ψ a y * ψ b y) μ_Γ)
    (hOrtho : ∀ a b : n_q, ∫ y, ψ a y * ψ b y ∂μ_Γ = if a = b then 1 else 0)
    (hB : B.HasFullRowRank) :
    let τ := klPerturbRatio μ_D κ₀_min κ
    let K₀ := spatialVelocityMatrix μ_D κ₀ φ
    let K := fun r ↦ spatialVelocityMatrix μ_D (κ r) φ
    let G := sgParamMatrix μ_Γ ψ
    let A_sp := Matrix.stabilizedSaddleMatrix (sgVelocityKronecker 1 K₀ G K)
      ((1 : Matrix n_q n_q ℝ) ⊗ₖ B) 0
    let P_sp := Matrix.stabilizedSaddleMatrix ((1 : Matrix n_q n_q ℝ) ⊗ₖ K₀)
      ((1 : Matrix n_q n_q ℝ) ⊗ₖ B) 0
    let M_pre := P_sp⁻¹ * A_sp
    IsUnit P_sp ∧
      Fintype.card n_q * Fintype.card n₂ ≤
        Module.finrank ℝ (Module.End.eigenspace M_pre.mulVecLin 1) ∧
      (∀ (μ : ℂ) (z : (n_q × n₁) ⊕ (n_q × n₂) → ℂ), z ≠ 0 →
        (M_pre.map Complex.ofReal) *ᵥ z = μ • z →
          μ.im = 0 ∧ μ.re ∈ Set.Icc (1 - τ) (1 + τ) ∧ 0 < μ.re) ∧
      (∀ (μ : ℝ) (z : (n_q × n₁) ⊕ (n_q × n₂) → ℝ), z ≠ 0 →
        M_pre *ᵥ z = μ • z → μ ∈ Set.Icc (1 - τ) (1 + τ) ∧ 0 < μ) := by
  set τ := klPerturbRatio μ_D κ₀_min κ
  set K₀ := spatialVelocityMatrix μ_D κ₀ φ
  set K := fun r ↦ spatialVelocityMatrix μ_D (κ r) φ
  set G := sgParamMatrix μ_Γ ψ
  have hτ_nonneg := (invPermeability_bounds_of_klPerturbRatio_lt_one hMean hκ hCube hτ).1
  have h1K₀_pd : ((1 : Matrix n_q n_q ℝ) ⊗ₖ K₀).PosDef :=
    posDef_one_kronecker (posDef_spatialVelocityMatrix hMean hφ_int hφ_indep)
  have hK_symm : (sgVelocityKronecker 1 K₀ G K).IsSymm := by
    rw [IsSymm, sgVelocityKronecker_def, transpose_add, transpose_sum]
    rw [transpose_kronecker, transpose_one, (isSymm_spatialVelocityMatrix μ_D κ₀ φ).eq]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [transpose_kronecker, (isSymm_sgParamMatrix μ_Γ ψ r).eq,
      (isSymm_spatialVelocityMatrix μ_D (κ r) φ).eq]
  have hC_tr : ((1 : Matrix n_q n_q ℝ) ⊗ₖ B)ᵀ = (1 : Matrix n_q n_q ℝ) ⊗ₖ Bᵀ := by
    rw [transpose_kronecker, transpose_one]
  have hC_rank : ((1 : Matrix n_q n_q ℝ) ⊗ₖ B).HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective, hC_tr]
    exact mulVec_kronecker_injective
      (fun x y hxy ↦ by simpa [one_mulVec] using hxy) hB.transpose_mulVec_injective
  rcases constraintPrecond_saddle_spectrum hK_symm h1K₀_pd hC_rank with
    ⟨hP_u, _, _, hmult, hC_eig, hR_eig⟩
  have hray := fun u : n_q × n₁ → ℝ ↦
    (sgVelocityKronecker_rayleigh_bounds hMean hκ hCube hτ hφ_int hψ_int hOrtho u).2.2
  refine ⟨hP_u, ?_, ?_, ?_⟩
  · rw [← Fintype.card_prod]; exact hmult
  · intro μ z hz hMz
    rcases hC_eig μ z hz hMz with ⟨hμ_im, rfl | ⟨hor, _, _, hquot⟩⟩
    · exact ⟨hμ_im, ⟨by simp; linarith, by simp; linarith⟩, by simp⟩
    · set ur : n_q × n₁ → ℝ := fun i ↦ (z (Sum.inl i)).re
      set ui : n_q × n₁ → ℝ := fun i ↦ (z (Sum.inl i)).im
      rcases hray ur with ⟨hur_lo, hur_hi⟩
      rcases hray ui with ⟨hui_lo, hui_hi⟩
      set d := ur ⬝ᵥ (((1 : Matrix n_q n_q ℝ) ⊗ₖ K₀) *ᵥ ur) +
        ui ⬝ᵥ (((1 : Matrix n_q n_q ℝ) ⊗ₖ K₀) *ᵥ ui)
      have hd_pos : 0 < d := by
        have h0_r : 0 ≤ ur ⬝ᵥ (((1 : Matrix n_q n_q ℝ) ⊗ₖ K₀) *ᵥ ur) := by
          simpa using h1K₀_pd.posSemidef.dotProduct_mulVec_nonneg ur
        have h0_i : 0 ≤ ui ⬝ᵥ (((1 : Matrix n_q n_q ℝ) ⊗ₖ K₀) *ᵥ ui) := by
          simpa using h1K₀_pd.posSemidef.dotProduct_mulVec_nonneg ui
        rcases hor with hne | hne
        · have hp := h1K₀_pd.dotProduct_mulVec_pos hne; rw [star_trivial] at hp; linarith
        · have hp := h1K₀_pd.dotProduct_mulVec_pos hne; rw [star_trivial] at hp; linarith
      have hIcc : μ.re ∈ Set.Icc (1 - τ) (1 + τ) :=
        ⟨le_of_mul_le_mul_right (by linarith) hd_pos,
          le_of_mul_le_mul_right (by linarith) hd_pos⟩
      exact ⟨hμ_im, hIcc, lt_of_lt_of_le (sub_pos.mpr hτ) hIcc.1⟩
  · intro μ z hz hMz
    have hIcc : μ ∈ Set.Icc (1 - τ) (1 + τ) := by
      rcases hR_eig μ z hz hMz with rfl | ⟨u, hu_ne, _, hquot⟩
      · exact ⟨by linarith, by linarith⟩
      · rcases hray u with ⟨hu_lo, hu_hi⟩
        have hd_pos : 0 < u ⬝ᵥ (((1 : Matrix n_q n_q ℝ) ⊗ₖ K₀) *ᵥ u) := by
          have hp := h1K₀_pd.dotProduct_mulVec_pos hu_ne; rwa [star_trivial] at hp
        exact ⟨le_of_mul_le_mul_right (by linarith) hd_pos,
          le_of_mul_le_mul_right (by linarith) hd_pos⟩
    exact ⟨hIcc, lt_of_lt_of_le (sub_pos.mpr hτ) hIcc.1⟩

end ConstraintPreconditioner

/-! ### 5. Non-degenerate parametric Darcy SG-MFEM model -/

section DarcyModelInstance

/-- Concrete continuous planar (`D = ℝ × ℝ`) parametric Darcy SG-MFEM discretization (`M = 1`,
`n₁ = Fin 2`, `n₂ = Fin 1`, `n_q = Fin 2`) on the unit square `[0, 1]^2` with uniform
continuous parameter measure `(1 / 2) dy` on `[-1, 1]^1` and orthonormal Legendre polynomial
basis, jointly satisfying all permeability, orthonormality, positive definiteness,
full-row-rank, left-preconditioning nonsymmetry, and constraint-preconditioner spectral
clustering hypotheses with `0 < τ < 1`. -/
theorem exists_sgDarcy_model :
    ∃ (μ_D : Measure (ℝ × ℝ)) (μ_Γ : Measure (Fin 1 → ℝ))
      (_ : SFinite μ_D) (_ : SFinite μ_Γ)
      (κ₀ : ℝ × ℝ → ℝ) (κ : Fin 1 → (ℝ × ℝ) → ℝ)
      (φ : Fin 2 → (ℝ × ℝ) → Fin 2 → ℝ) (ψ : Fin 2 → (Fin 1 → ℝ) → ℝ)
      (B : Matrix (Fin 1) (Fin 2) ℝ),
      IsMeanPermBoundedBy μ_D κ₀ 1 1 ∧
      (∀ r : Fin 1, MemLp (κ r) ⊤ μ_D) ∧
      (∀ᵐ y ∂μ_Γ, y ∈ paramCube 1) ∧
      0 < klPerturbRatio μ_D 1 κ ∧ klPerturbRatio μ_D 1 κ < 1 ∧
      (∀ i j : Fin 2, Integrable (fun x ↦ φ i x ⬝ᵥ φ j x) μ_D) ∧
      (∀ c : Fin 2 → ℝ, c ≠ 0 →
        0 < ∫ x, (∑ i, (c i) • φ i x) ⬝ᵥ (∑ i, (c i) • φ i x) ∂μ_D) ∧
      (∀ a b : Fin 2, Integrable (fun y ↦ ψ a y * ψ b y) μ_Γ) ∧
      (∀ a b : Fin 2, ∫ y, ψ a y * ψ b y ∂μ_Γ = if a = b then 1 else 0) ∧
      B.HasFullRowRank ∧
      ¬ ((Matrix.stabilizedSaddleMatrix (spatialVelocityMatrix μ_D κ₀ φ) B 0)⁻¹ *
          sgSpatialAr (spatialVelocityMatrix μ_D (κ 0) φ)).IsSymm ∧
      IsUnit (Matrix.stabilizedSaddleMatrix
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ spatialVelocityMatrix μ_D κ₀ φ)
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ B) 0) := by
  let S_D : Set ℝ := Set.Icc (0 : ℝ) 1
  let S_Γ : Set ℝ := Set.Icc (-1 : ℝ) 1
  let eΓ : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  let μ_D1 : Measure ℝ := volume.restrict S_D
  let μ_D : Measure (ℝ × ℝ) := volume.restrict (S_D ×ˢ S_D)
  let μ_Γ0 : Measure ℝ := (1 / 2 : ENNReal) • (volume.restrict S_Γ)
  let μ_Γ : Measure (Fin 1 → ℝ) := Measure.map eΓ μ_Γ0
  let κ₀ : ℝ × ℝ → ℝ := fun _ ↦ 1
  let κ : Fin 1 → (ℝ × ℝ) → ℝ := fun _ x ↦ (1 / 4 : ℝ) + (1 / 4 : ℝ) * x.1
  let φ : Fin 2 → (ℝ × ℝ) → Fin 2 → ℝ := fun i _ ↦ if i = 0 then ![1, 0] else ![0, 1]
  let ψ : Fin 2 → (Fin 1 → ℝ) → ℝ := fun a y ↦ if a = 0 then 1 else Real.sqrt 3 * y 0
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  have hSD_meas : MeasurableSet S_D := measurableSet_Icc
  have hSΓ_meas : MeasurableSet S_Γ := measurableSet_Icc
  have hμD_prod : μ_D = μ_D1.prod μ_D1 := by
    dsimp only [μ_D, μ_D1]
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hfin_D1 : IsFiniteMeasure μ_D1 := Real.isFiniteMeasure_restrict_Icc 0 1
  have hfin_D : IsFiniteMeasure μ_D := by
    rw [hμD_prod]; infer_instance
  have hfin_Γ1 : IsFiniteMeasure (volume.restrict S_Γ) := Real.isFiniteMeasure_restrict_Icc (-1) 1
  have hhalf_top : (1 / 2 : ENNReal) ≠ ⊤ := by simp
  have hhalf_ne0 : (1 / 2 : ENNReal) ≠ 0 := by simp
  have hfin_Γ0 : IsFiniteMeasure μ_Γ0 := by
    rw [isFiniteMeasure_iff]
    dsimp only [μ_Γ0]
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hhalf_top.lt_top (measure_lt_top (volume.restrict S_Γ) Set.univ)
  have hfin_Γ : IsFiniteMeasure μ_Γ := Measure.isFiniteMeasure_map μ_Γ0 eΓ
  have hD1_one : μ_D1.real S_D = 1 := by
    dsimp only [μ_D1]
    rw [Measure.real_def, Measure.restrict_apply hSD_meas, Set.inter_self, Real.volume_Icc]
    norm_num
  have hD_one : ∫ _ : ℝ × ℝ, (1 : ℝ) ∂μ_D = 1 := by
    dsimp only [μ_D]
    rw [setIntegral_const, Measure.volume_eq_prod, Measure.real_def, Measure.prod_prod,
      Real.volume_Icc]
    norm_num
  have hint_D_of_cont : ∀ f : ℝ × ℝ → ℝ, Continuous f → Integrable f μ_D := fun f hf ↦
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).integrable
  have heval_D_prod : ∀ f g : ℝ → ℝ,
      ∫ x : ℝ × ℝ, f x.1 * g x.2 ∂μ_D = (∫ x in (0 : ℝ)..1, f x) * ∫ y in (0 : ℝ)..1, g y :=
    fun f g ↦ by
      rw [hμD_prod, integral_prod_mul]
      dsimp only [μ_D1, S_D]
      simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hint_Γ_of_cont : ∀ g : ℝ → ℝ, Continuous g →
      Integrable (fun y : Fin 1 → ℝ ↦ g (y 0)) μ_Γ := fun g hg ↦ by
    have hcomp : (fun y : Fin 1 → ℝ ↦ g (y 0)) ∘ eΓ = g := by ext t; rfl
    have hg_int0 : Integrable g μ_Γ0 :=
      (hg.continuousOn.integrableOn_Icc).integrable.smul_measure hhalf_top
    dsimp only [μ_Γ]
    rw [← hcomp] at hg_int0
    exact (integrable_map_measure (hg.comp (continuous_apply 0)).aestronglyMeasurable
      eΓ.measurable.aemeasurable).mpr hg_int0
  have heval_Γ : ∀ g : ℝ → ℝ,
      ∫ y : Fin 1 → ℝ, g (y 0) ∂μ_Γ = (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, g t := fun g ↦ by
    have heq : (fun x : ℝ ↦ g (eΓ x 0)) = g := by ext t; rfl
    rw [integral_map_equiv eΓ, integral_smul_measure]
    simp only [heq]
    have hhalf_toReal : (1 / 2 : ENNReal).toReal = (1 / 2 : ℝ) := by norm_num
    rw [smul_eq_mul, hhalf_toReal, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hMean : IsMeanPermBoundedBy μ_D κ₀ 1 1 :=
    ⟨memLp_top_const 1, one_pos, le_rfl, Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have hκ_meas : Measurable (κ 0) := measurable_const.add (measurable_const.mul measurable_fst)
  have hκ_ae_half : ∀ᵐ x ∂μ_D, ‖κ 0 x‖ ≤ (1 / 2 : ℝ) := by
    refine ae_restrict_of_forall_mem (hSD_meas.prod hSD_meas) fun x ⟨⟨hx0, hx1⟩, _⟩ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [κ]; linarith)]
    dsimp only [κ]; linarith
  have hκ_lp : ∀ r : Fin 1, MemLp (κ r) ⊤ μ_D := fun r ↦ by
    fin_cases r; exact memLp_top_of_bound hκ_meas.aestronglyMeasurable (1 / 2) hκ_ae_half
  have hCube : ∀ᵐ y ∂μ_Γ, y ∈ paramCube 1 := by
    dsimp only [μ_Γ, μ_Γ0]
    rw [eΓ.measurableEmbedding.ae_map_iff, ae_iff, smul_apply, smul_eq_mul, mul_eq_zero,
      or_iff_right hhalf_ne0, ← ae_iff]
    refine ae_restrict_of_forall_mem hSΓ_meas fun t ht r ↦ ?_
    fin_cases r; exact ht
  have hτ_lt : klPerturbRatio μ_D 1 κ < 1 := by
    rw [klPerturbRatio_def, Fin.sum_univ_one, one_div_one, one_mul,
      eLpNorm_exponent_top (hκ_lp 0).aestronglyMeasurable]
    exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound hκ_ae_half)).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))).trans_lt (by norm_num)
  have hτ_pos : 0 < klPerturbRatio μ_D 1 κ := by
    rw [klPerturbRatio_def, Fin.sum_univ_one, one_div_one, one_mul]
    refine ENNReal.toReal_pos ?_ (hκ_lp 0).eLpNorm_lt_top.ne
    rw [eLpNorm_exponent_top (hκ_lp 0).aestronglyMeasurable]
    intro h0
    have hae0 : ∀ᵐ x ∂μ_D, κ 0 x = 0 := by
      filter_upwards [eLpNormEssSup_eq_zero_iff.mp h0] with x hx; exact hx
    dsimp only [μ_D] at hae0
    rw [ae_restrict_iff' (hSD_meas.prod hSD_meas)] at hae0
    have hneg : ¬ (∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∈ S_D ×ˢ S_D → κ 0 x = 0) := by
      intro hall
      have hsub : (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ⊆
          {x : ℝ × ℝ | ¬ (x ∈ S_D ×ˢ S_D → κ 0 x = 0)} := by
        intro x ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ hfun
        have hxmem : x ∈ S_D ×ˢ S_D := ⟨⟨hx0.le, hx1.le⟩, ⟨hy0.le, hy1.le⟩⟩
        have hval := hfun hxmem
        dsimp only [κ] at hval; linarith
      have hpos_open : 0 < (volume : Measure (ℝ × ℝ))
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
        (isOpen_Ioo.prod isOpen_Ioo).measure_pos _ ⟨(1 / 2, 1 / 2), by constructor <;> norm_num⟩
      have hzero : (volume : Measure (ℝ × ℝ)) {x : ℝ × ℝ | ¬ (x ∈ S_D ×ˢ S_D → κ 0 x = 0)} = 0 :=
        ae_iff.mp hall
      exact hpos_open.ne' (le_antisymm ((measure_mono hsub).trans hzero.le) zero_le)
    exact hneg hae0
  have hFin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hφ_int : ∀ i j : Fin 2, Integrable (fun x ↦ φ i x ⬝ᵥ φ j x) μ_D := fun i j ↦
    hint_D_of_cont _ (by dsimp only [φ]; fun_prop)
  have hφ_indep : ∀ c : Fin 2 → ℝ, c ≠ 0 →
      0 < ∫ x, (∑ i, (c i) • φ i x) ⬝ᵥ (∑ i, (c i) • φ i x) ∂μ_D := by
    intro c hc
    have hconst : (fun x : ℝ × ℝ ↦ (∑ i : Fin 2, (c i) • φ i x) ⬝ᵥ ∑ i : Fin 2, (c i) • φ i x) =
        fun _ ↦ (c 0 ^ 2 + c 1 ^ 2) * (1 : ℝ) := by
      ext x; simp [Fin.sum_univ_two, φ, dotProduct]; ring
    rw [hconst, integral_const_mul, hD_one, mul_one]
    by_contra hle; push Not at hle
    have hc0 : c 0 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
    have hc1 : c 1 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
    exact hc (funext fun i ↦ by rcases hFin2 i with rfl | rfl <;> assumption)
  have hψ_int : ∀ a b : Fin 2, Integrable (fun y ↦ ψ a y * ψ b y) μ_Γ := fun a b ↦ by
    rcases hFin2 a with rfl | rfl <;> rcases hFin2 b with rfl | rfl
    · simp [ψ]
    · simpa [ψ] using hint_Γ_of_cont (fun t ↦ Real.sqrt 3 * t) (by fun_prop)
    · simpa [ψ] using hint_Γ_of_cont (fun t ↦ Real.sqrt 3 * t) (by fun_prop)
    · simpa [ψ] using hint_Γ_of_cont (fun t ↦ (Real.sqrt 3 * t) * (Real.sqrt 3 * t)) (by fun_prop)
  have hOrtho : ∀ a b : Fin 2, ∫ y, ψ a y * ψ b y ∂μ_Γ = if a = b then 1 else 0 := fun a b ↦ by
    rcases hFin2 a with rfl | rfl <;> rcases hFin2 b with rfl | rfl
    · have hfn : (fun y : Fin 1 → ℝ ↦ ψ 0 y * ψ 0 y) = fun _ ↦ (1 : ℝ) := by ext y; simp [ψ]
      rw [hfn, heval_Γ (fun _ ↦ (1 : ℝ)), intervalIntegral.integral_const]; norm_num
    · have hfn : (fun y : Fin 1 → ℝ ↦ ψ 0 y * ψ 1 y) = fun y ↦ Real.sqrt 3 * y 0 := by
        ext y; simp [ψ]
      rw [hfn, heval_Γ (fun t ↦ Real.sqrt 3 * t), intervalIntegral.integral_const_mul, integral_id]
      norm_num
    · have hfn : (fun y : Fin 1 → ℝ ↦ ψ 1 y * ψ 0 y) = fun y ↦ Real.sqrt 3 * y 0 := by
        ext y; simp [ψ]
      rw [hfn, heval_Γ (fun t ↦ Real.sqrt 3 * t), intervalIntegral.integral_const_mul, integral_id]
      norm_num
    · have hfn : (fun y : Fin 1 → ℝ ↦ ψ 1 y * ψ 1 y) = fun y ↦ (3 : ℝ) * y 0 ^ 2 := by
        ext y; simp only [ψ, Fin.isValue, one_ne_zero, ↓reduceIte]
        have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        calc Real.sqrt 3 * y 0 * (Real.sqrt 3 * y 0)
            = (Real.sqrt 3 * Real.sqrt 3) * y 0 ^ 2 := by ring
          _ = 3 * y 0 ^ 2 := by rw [hsq]
      rw [hfn, heval_Γ (fun t ↦ (3 : ℝ) * t ^ 2), intervalIntegral.integral_const_mul, integral_pow]
      norm_num
  have hB : B.HasFullRowRank := Matrix.hasFullRowRank_iff_transpose_mulVec_injective.mpr
    fun p q hpq ↦ by ext i; fin_cases i; simpa [B, mulVec, dotProduct] using congr_fun hpq 0
  have hK₀_eq : spatialVelocityMatrix μ_D κ₀ φ = 1 := by
    ext i j; rw [spatialVelocityMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [κ₀, φ, dotProduct, hD_one]
  have hK₁_eq : spatialVelocityMatrix μ_D (κ 0) φ =
      (3 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hκ_int : ∫ x : ℝ × ℝ, κ 0 x ∂μ_D = (3 / 8 : ℝ) := by
      have hfn : (fun x : ℝ × ℝ ↦ κ 0 x) = fun x ↦ ((1 / 4 : ℝ) + (1 / 4 : ℝ) * x.1) * (1 : ℝ) :=
        funext fun x ↦ by dsimp only [κ]; ring
      rw [hfn, heval_D_prod (fun t ↦ (1 / 4 : ℝ) + (1 / 4 : ℝ) * t) (fun _ ↦ (1 : ℝ)),
        intervalIntegral.integral_add
          ((by fun_prop : Continuous fun _ : ℝ ↦ (1 / 4 : ℝ)).intervalIntegrable 0 1)
          ((by fun_prop : Continuous fun x : ℝ ↦ (1 / 4 : ℝ) * x).intervalIntegrable 0 1),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
        intervalIntegral.integral_const]
      norm_num
    ext i j; rw [spatialVelocityMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [φ, dotProduct, hκ_int]
  have hnonsymm : ¬ ((Matrix.stabilizedSaddleMatrix (spatialVelocityMatrix μ_D κ₀ φ) B 0)⁻¹ *
      sgSpatialAr (spatialVelocityMatrix μ_D (κ 0) φ)).IsSymm := by
    have hK₁_symm : ((3 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSymm := by
      rw [IsSymm, transpose_smul, transpose_one]
    rw [hK₀_eq, hK₁_eq, isSymm_inv_sgSpatialA0_mul_sgSpatialAr_iff PosDef.one hB hK₁_symm]
    rintro ⟨_, hzero⟩
    have h00 := congr_fun (congr_fun hzero 0) 0
    norm_num [B, Matrix.mul_apply] at h00
  exact ⟨μ_D, μ_Γ, inferInstance, inferInstance, κ₀, κ, φ, ψ, B, hMean, hκ_lp, hCube, hτ_pos,
    hτ_lt, hφ_int, hφ_indep, hψ_int, hOrtho, hB, hnonsymm,
    (sgSaddlePrecond_spectrum hMean hκ_lp hCube hτ_lt hφ_int hφ_indep hψ_int hOrtho hB).1⟩

end DarcyModelInstance

end Papers.arxiv_2605_01276
