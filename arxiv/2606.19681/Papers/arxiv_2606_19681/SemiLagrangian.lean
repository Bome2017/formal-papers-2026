module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "A Moment-Based Eulerian
   Method for Variance-Based Finite-Time Lyapunov Exponent Computation in Stochastic Flows",
   arXiv:2606.19681v1, https://arxiv.org/abs/2606.19681. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SemiLagrangian.Interpolation
public import Papers.arxiv_2606_19681.DetFlow

import Mathlib.Analysis.Matrix.Order

/-!
# Semi-Lagrangian Componentwise and Finite-Stencil Covariance Transport

Formalization of Sections 4.1–4.2 of Shingyu Leung's preprint *A Moment-Based Eulerian Method for
Variance-Based Finite-Time Lyapunov Exponent Computation in Stochastic Flows*
(`arXiv:2606.19681v1`),
covering componentwise and finite-stencil semi-Lagrangian covariance transport, symmetry and
positive-semidefiniteness preservation under linear monotone interpolation, and positive
semidefiniteness violation under centered 4-point cubic Lagrange interpolation.

## Main declarations

- **Componentwise & finite-stencil interpolation**:
  `Papers.arxiv_2606_19681.entrywiseGridInterp`,
  `Papers.arxiv_2606_19681.isSymm_entrywiseGridInterp`,
  `Papers.arxiv_2606_19681.isHermitian_entrywiseGridInterp`,
  `Papers.arxiv_2606_19681.posSemidef_entrywiseGridInterp_of_isLinear_isMonotone`,
  `Papers.arxiv_2606_19681.posSemidef_entrywiseLinearGridInterp`,
  `Papers.arxiv_2606_19681.stencilMatrixInterp`,
  `Papers.arxiv_2606_19681.isSymm_stencilMatrixInterp`,
  `Papers.arxiv_2606_19681.posSemidef_stencilMatrixInterp`,
  `Papers.arxiv_2606_19681.entrywiseLinearGridInterp_eq_stencilMatrixInterp`.
- **1D semi-Lagrangian transport & cubic PSD violation**:
  `Papers.arxiv_2606_19681.semiLagTransportStep1D`,
  `Papers.arxiv_2606_19681.semiLagTransportStep1D_self`,
  `Papers.arxiv_2606_19681.isSymm_semiLagTransportStep1D`,
  `Papers.arxiv_2606_19681.posSemidef_semiLagTransportStep1D_linear`,
  `Papers.arxiv_2606_19681.cubicPSDViolationField`,
  `Papers.arxiv_2606_19681.posSemidef_cubicPSDViolationField`,
  `Papers.arxiv_2606_19681.not_posSemidef_entrywiseCubicGridInterp`.

## Source correspondence

- `moment_based_eulerian_vftle.tex`, Sections 4.1–4.2
  (`\label{sec:numerical_method}`, `\label{eq:semi_lag_transport}`, lines 594–610).
-/

@[expose] public section

open Filter Function Matrix Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2606_19681

/-! ### Semi-Lagrangian Componentwise and Finite-Stencil Transport -/

section SemiLagrangianTransport

variable {d : ℕ}

/-- Componentwise application of a 1D scalar grid interpolator `I : (ℤ → ℝ) → ℝ → ℝ` to a matrix
grid field `Q : ℤ → Matrix (Fin d) (Fin d) ℝ` at query location `y : ℝ`. -/
def entrywiseGridInterp (I : (ℤ → ℝ) → ℝ → ℝ)
    (Q : ℤ → Matrix (Fin d) (Fin d) ℝ) (y : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ I (fun k ↦ Q k i j) y

/-- Unfolded definition of `Papers.arxiv_2606_19681.entrywiseGridInterp`. -/
theorem entrywiseGridInterp_def (I : (ℤ → ℝ) → ℝ → ℝ)
    (Q : ℤ → Matrix (Fin d) (Fin d) ℝ) (y : ℝ) :
    entrywiseGridInterp I Q y = Matrix.of fun i j ↦ I (fun k ↦ Q k i j) y := rfl

/-- Entrywise evaluation of `Papers.arxiv_2606_19681.entrywiseGridInterp`. -/
@[simp, grind =]
theorem entrywiseGridInterp_apply (I : (ℤ → ℝ) → ℝ → ℝ)
    (Q : ℤ → Matrix (Fin d) (Fin d) ℝ) (y : ℝ) (i j : Fin d) :
    entrywiseGridInterp I Q y i j = I (fun k ↦ Q k i j) y := rfl

/-- Componentwise grid interpolation preserves matrix symmetry for every scalar interpolator `I`. -/
theorem isSymm_entrywiseGridInterp (I : (ℤ → ℝ) → ℝ → ℝ)
    {Q : ℤ → Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ k : ℤ, (Q k).IsSymm) (y : ℝ) :
    (entrywiseGridInterp I Q y).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, entrywiseGridInterp_apply]
  have hfn : (fun k : ℤ ↦ Q k j i) = fun k : ℤ ↦ Q k i j :=
    funext fun k ↦ (hQ k).apply i j
  rw [hfn]

/-- Componentwise grid interpolation preserves Hermitian symmetry over `ℝ`. -/
theorem isHermitian_entrywiseGridInterp (I : (ℤ → ℝ) → ℝ → ℝ)
    {Q : ℤ → Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ k : ℤ, (Q k).IsSymm) (y : ℝ) :
    (entrywiseGridInterp I Q y).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_entrywiseGridInterp I hQ y)

private lemma isLinearGridInterpolator_zero {I : (ℤ → ℝ) → ℝ → ℝ}
    (hlin : NumericalAnalysis.IsLinearGridInterpolator I) (y : ℝ) : I 0 y = 0 := by
  have h0 : (0 : ℤ → ℝ) = (0 : ℝ) • (0 : ℤ → ℝ) + (0 : ℝ) • (0 : ℤ → ℝ) := by simp
  rw [h0, hlin 0 0 0 0 y]
  ring

private lemma isLinearGridInterpolator_finset_sum {ι : Type*} (s : Finset ι)
    {I : (ℤ → ℝ) → ℝ → ℝ} (hlin : NumericalAnalysis.IsLinearGridInterpolator I)
    (c : ι → ℝ) (f : ι → ℤ → ℝ) (y : ℝ) :
    ∑ p ∈ s, c p * I (f p) y = I (fun k ↦ ∑ p ∈ s, c p * f p k) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (isLinearGridInterpolator_zero hlin y).symm
  | @insert a s has ih =>
    rw [Finset.sum_insert has, ih]
    have hsum : (fun k ↦ ∑ p ∈ insert a s, c p * f p k) =
        c a • f a + (1 : ℝ) • (fun k ↦ ∑ p ∈ s, c p * f p k) := by
      ext k
      simp [Finset.sum_insert has]
    rw [hsum, hlin (c a) 1 (f a) _ y, one_mul]

/-- Any linear, monotone scalar grid interpolator `I` preserves positive semidefiniteness under
componentwise interpolation `Papers.arxiv_2606_19681.entrywiseGridInterp`. -/
theorem posSemidef_entrywiseGridInterp_of_isLinear_isMonotone {I : (ℤ → ℝ) → ℝ → ℝ}
    (hlin : NumericalAnalysis.IsLinearGridInterpolator I)
    (hmono : NumericalAnalysis.IsMonotoneGridInterpolator I)
    {Q : ℤ → Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ k : ℤ, (Q k).PosSemidef) (y : ℝ) :
    (entrywiseGridInterp I Q y).PosSemidef := by
  have hsym : (entrywiseGridInterp I Q y).IsHermitian :=
    isHermitian_entrywiseGridInterp I
      (fun k ↦ Matrix.isHermitian_iff_isSymm.mp (hQ k).isHermitian) y
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun x ↦ ?_
  have hquad : star x ⬝ᵥ (entrywiseGridInterp I Q y *ᵥ x) =
      ∑ p : Fin d × Fin d, (x p.1 * x p.2) * I (fun k ↦ Q k p.1 p.2) y := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, entrywiseGridInterp_apply,
      Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [hquad, isLinearGridInterpolator_finset_sum Finset.univ hlin]
  have h0 : (0 : ℤ → ℝ) ≤ fun k ↦ ∑ p : Fin d × Fin d, (x p.1 * x p.2) * Q k p.1 p.2 := by
    intro k
    have hqk : ∑ p : Fin d × Fin d, (x p.1 * x p.2) * Q k p.1 p.2 =
        star x ⬝ᵥ (Q k *ᵥ x) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    simp only [Pi.zero_apply]
    rw [hqk]
    exact (hQ k).dotProduct_mulVec_nonneg x
  simpa only [isLinearGridInterpolator_zero hlin y] using hmono h0 y

/-- Piecewise linear componentwise interpolation `NumericalAnalysis.linearGridInterp dx` preserves
positive semidefiniteness for every grid spacing `dx : ℝ` and query point `y : ℝ`. -/
theorem posSemidef_entrywiseLinearGridInterp (dx : ℝ)
    {Q : ℤ → Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ k : ℤ, (Q k).PosSemidef) (y : ℝ) :
    (entrywiseGridInterp (NumericalAnalysis.linearGridInterp dx) Q y).PosSemidef :=
  posSemidef_entrywiseGridInterp_of_isLinear_isMonotone
    (NumericalAnalysis.isLinearGridInterpolator_linearGridInterp dx)
    (NumericalAnalysis.isMonotoneGridInterpolator_linearGridInterp dx) hQ y

/-- Finite-stencil matrix interpolation `∑ k ∈ s, w k • Q k` over an arbitrary finite stencil
`s : Finset ι`, scalar weights `w : ι → ℝ`, and matrix values `Q : ι → Matrix (Fin d) (Fin d) ℝ`. -/
def stencilMatrixInterp {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (Q : ι → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ k ∈ s, w k • Q k

/-- Unfolded definition of `Papers.arxiv_2606_19681.stencilMatrixInterp`. -/
theorem stencilMatrixInterp_def {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (Q : ι → Matrix (Fin d) (Fin d) ℝ) :
    stencilMatrixInterp s w Q = ∑ k ∈ s, w k • Q k := rfl

/-- Entrywise evaluation of `Papers.arxiv_2606_19681.stencilMatrixInterp`. -/
@[simp, grind =]
theorem stencilMatrixInterp_apply {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (Q : ι → Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    stencilMatrixInterp s w Q i j = ∑ k ∈ s, w k * Q k i j := by
  simp [stencilMatrixInterp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Finite-stencil matrix interpolation preserves symmetry whenever every stencil node is
symmetric. -/
theorem isSymm_stencilMatrixInterp {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    {Q : ι → Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ k ∈ s, (Q k).IsSymm) :
    (stencilMatrixInterp s w Q).IsSymm := by
  rw [stencilMatrixInterp_def, Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Matrix.transpose_smul, (hQ k hk).eq]

/-- Finite-stencil matrix interpolation with nonnegative weights preserves positive semidefiniteness
whenever every stencil node is positive semidefinite. -/
theorem posSemidef_stencilMatrixInterp {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ k ∈ s, 0 ≤ w k) {Q : ι → Matrix (Fin d) (Fin d) ℝ}
    (hQ : ∀ k ∈ s, (Q k).PosSemidef) :
    (stencilMatrixInterp s w Q).PosSemidef :=
  Matrix.posSemidef_sum s fun k hk ↦ (hQ k hk).smul (hw k hk)

/-- Piecewise linear componentwise interpolation agrees with the two-point finite stencil
`stencilMatrixInterp Finset.univ` on `{i, i + 1}` with convex weights `1 - θ` and `θ`. -/
theorem entrywiseLinearGridInterp_eq_stencilMatrixInterp (dx : ℝ)
    (Q : ℤ → Matrix (Fin d) (Fin d) ℝ) (y : ℝ) :
    entrywiseGridInterp (NumericalAnalysis.linearGridInterp dx) Q y =
      stencilMatrixInterp (Finset.univ : Finset (Fin 2))
        (fun k ↦ if k = 0 then 1 - NumericalAnalysis.gridLocalCoord dx y
          else NumericalAnalysis.gridLocalCoord dx y)
        (fun k ↦ if k = 0 then Q (NumericalAnalysis.gridCellIndex dx y)
          else Q (NumericalAnalysis.gridCellIndex dx y + 1)) := by
  ext i j
  rw [entrywiseGridInterp_apply, NumericalAnalysis.linearGridInterp_apply,
    stencilMatrixInterp_apply, Fin.sum_univ_two]
  simp

/-- One-dimensional semi-Lagrangian transport step updating the covariance tensor at uniform grid
node `x_i = i * dx` from `t₀` to `t₁` by interpolating `Q` at the backward departure point
`Papers.arxiv_2606_19681.backwardLabel u a b t₀ t₁ x_i`. -/
noncomputable def semiLagTransportStep1D (I : (ℤ → ℝ) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
    (a b t₀ t₁ dx : ℝ) (Q : ℤ → Matrix (Fin d) (Fin d) ℝ) (i : ℤ) :
    Matrix (Fin d) (Fin d) ℝ :=
  entrywiseGridInterp I Q
    ((backwardLabel u a b t₀ t₁
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ NumericalAnalysis.uniformGridNode dx i))) 0)

/-- Unfolded definition of `Papers.arxiv_2606_19681.semiLagTransportStep1D`. -/
theorem semiLagTransportStep1D_def (I : (ℤ → ℝ) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
    (a b t₀ t₁ dx : ℝ) (Q : ℤ → Matrix (Fin d) (Fin d) ℝ) (i : ℤ) :
    semiLagTransportStep1D I u a b t₀ t₁ dx Q i =
      entrywiseGridInterp I Q
        ((backwardLabel u a b t₀ t₁
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ NumericalAnalysis.uniformGridNode dx i))) 0) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2606_19681.semiLagTransportStep1D`. -/
@[simp, grind =]
theorem semiLagTransportStep1D_apply (I : (ℤ → ℝ) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
    (a b t₀ t₁ dx : ℝ) (Q : ℤ → Matrix (Fin d) (Fin d) ℝ) (i : ℤ) (r c : Fin d) :
    semiLagTransportStep1D I u a b t₀ t₁ dx Q i r c =
      I (fun k ↦ Q k r c)
        ((backwardLabel u a b t₀ t₁
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ NumericalAnalysis.uniformGridNode dx i))) 0) := rfl

/-- Zero-step consistency of `semiLagTransportStep1D`: for `t₀ ∈ [a, b]` and any nodal
interpolator `I`, transporting from `t₀` to `t₀` recovers `Q i` identically. -/
theorem semiLagTransportStep1D_self {I : (ℤ → ℝ) → ℝ → ℝ} {dx : ℝ}
    (hI : NumericalAnalysis.IsNodalGridInterpolator dx I)
    (u : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (Q : ℤ → Matrix (Fin d) (Fin d) ℝ) (i : ℤ) :
    semiLagTransportStep1D I u a b t₀ t₀ dx Q i = Q i := by
  ext r c
  rw [semiLagTransportStep1D_apply, backwardLabel_init u ht₀]
  exact hI (fun k ↦ Q k r c) i

/-- Symmetry preservation of `Papers.arxiv_2606_19681.semiLagTransportStep1D`. -/
theorem isSymm_semiLagTransportStep1D (I : (ℤ → ℝ) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
    (a b t₀ t₁ dx : ℝ) {Q : ℤ → Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ k : ℤ, (Q k).IsSymm)
    (i : ℤ) :
    (semiLagTransportStep1D I u a b t₀ t₁ dx Q i).IsSymm :=
  isSymm_entrywiseGridInterp I hQ _

/-- Positive semidefiniteness preservation of `Papers.arxiv_2606_19681.semiLagTransportStep1D`
under piecewise linear interpolation `NumericalAnalysis.linearGridInterp dx`. -/
theorem posSemidef_semiLagTransportStep1D_linear
    (u : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
    (a b t₀ t₁ dx : ℝ) {Q : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hQ : ∀ k : ℤ, (Q k).PosSemidef) (i : ℤ) :
    (semiLagTransportStep1D (NumericalAnalysis.linearGridInterp dx)
      u a b t₀ t₁ dx Q i).PosSemidef :=
  posSemidef_entrywiseLinearGridInterp dx hQ _

/-- Explicit `2 × 2` symmetric PSD grid field (`0` at nodes `0, 1` and `1` elsewhere) showing that
componentwise 4-point cubic interpolation violates positive semidefiniteness. -/
def cubicPSDViolationField : ℤ → Matrix (Fin 2) (Fin 2) ℝ :=
  fun k ↦ if k = 0 ∨ k = 1 then 0 else 1

/-- Every matrix in `Papers.arxiv_2606_19681.cubicPSDViolationField` is positive semidefinite. -/
theorem posSemidef_cubicPSDViolationField (k : ℤ) :
    (cubicPSDViolationField k).PosSemidef := by
  by_cases hk : k = 0 ∨ k = 1
  · simp [cubicPSDViolationField, hk, Matrix.PosSemidef.zero]
  · simp [cubicPSDViolationField, hk, Matrix.PosSemidef.one]

/-- **Sharpness counterexample**: for every `dx > 0`, componentwise centered 4-point cubic
Lagrange interpolation `NumericalAnalysis.cubicGridInterp dx` does **not** preserve positive
semidefiniteness; on `Papers.arxiv_2606_19681.cubicPSDViolationField`, evaluating at `dx / 2`
gives diagonal entry `-1 / 8 < 0`. -/
theorem not_posSemidef_entrywiseCubicGridInterp {dx : ℝ} (hdx : 0 < dx) :
    ∃ Q : ℤ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ k : ℤ, (Q k).PosSemidef) ∧
      ¬ (entrywiseGridInterp (NumericalAnalysis.cubicGridInterp dx) Q (dx / 2)).PosSemidef := by
  refine ⟨cubicPSDViolationField, posSemidef_cubicPSDViolationField, fun hpsd ↦ ?_⟩
  have hdiag : 0 ≤ entrywiseGridInterp (NumericalAnalysis.cubicGridInterp dx)
      cubicPSDViolationField (dx / 2) 0 0 := hpsd.diag_nonneg
  have hcell : NumericalAnalysis.gridCellIndex dx (dx / 2) = 0 := by
    rw [NumericalAnalysis.gridCellIndex_apply, div_div_cancel_left₀ hdx.ne', Int.floor_eq_iff]
    norm_num
  have hcoord : NumericalAnalysis.gridLocalCoord dx (dx / 2) = 1 / 2 := by
    rw [NumericalAnalysis.gridLocalCoord_apply, hcell, div_div_cancel_left₀ hdx.ne']
    norm_num
  rw [entrywiseGridInterp_apply, NumericalAnalysis.cubicGridInterp_apply, hcell, hcoord,
    NumericalAnalysis.cubicLagrangeWeightNeg1_apply, NumericalAnalysis.cubicLagrangeWeight0_apply,
    NumericalAnalysis.cubicLagrangeWeight1_apply, NumericalAnalysis.cubicLagrangeWeight2_apply]
    at hdiag
  simp only [cubicPSDViolationField] at hdiag
  norm_num at hdiag

end SemiLagrangianTransport

end Papers.arxiv_2606_19681
