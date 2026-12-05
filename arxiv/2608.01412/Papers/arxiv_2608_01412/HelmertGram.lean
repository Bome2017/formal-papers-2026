module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianxi Ji, "Bridging Differential Privacy
   and Random Triangles", arXiv:2608.01412 (v1), https://arxiv.org/abs/2608.01412. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Papers.arxiv_2608_01412.Basic

import PaperLib.Geometry.Euclidean.AnnularSector
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Helmert Reduction and SVD / Row-Space / Column-Space Gram Matrices

This module formalizes the $3 \times 2$ orthonormal Helmert contrast reduction of the centered
normalized triangle matrix $\widetilde{\triangle}$ and connects `PaperLib`'s `Matrix.FullSVD`
and `LinearMap.singularValues` directly to the $2 \times 2$ Gram matrices arising in the hemisphere
representation of `arXiv:2608.01412v1`:

1. **Helmert contrast reduction**: $\mathbf{H}^\top \mathbf{H} = \mathbf{I}_2$,
   $\mathbf{H}^\top \mathbf{1}_3 = \mathbf{0}$, $\mathbf{H}\mathbf{H}^\top =
   \mathbf{I}_3 - \frac{1}{3}\mathbf{1}_3\mathbf{1}_3^\top$, and the rank-preserving Gram identity
   $(\widetilde{\triangle}\mathbf{H})(\widetilde{\triangle}\mathbf{H})^\top =
   \widetilde{\triangle}\widetilde{\triangle}^\top$.
2. **SVD Gram matrix and spherical bijection (Proposition 2)**: explicit entry, trace, determinant,
   and $(\theta, \phi)$ equations for $\mathbf{G} = \mathbf{V}\mathrm{diag}(\sigma_1^2,
   \sigma_2^2)\mathbf{V}^\top$.
3. **Row-space vs. column-space Gram matrices & canonical SVD bridge**: unnormalized and normalized
   row-space Gram matrices $\mathbf{G}_{\mathrm{un}}, \mathbf{G}_{\mathrm{row}}$, column-space
   Gram matrix $\mathbf{G}_{\mathrm{col}} = (\widetilde{\triangle}\mathbf{H})^\top
   (\widetilde{\triangle}\mathbf{H})$, proof that $\widetilde{\triangle}$ and
   $\widetilde{\triangle}\mathbf{H}$ share exact singular values $\sigma_1 \ge \sigma_2 \ge 0$
   with $\sigma_1^2 + \sigma_2^2 = 1$ and $\sigma_i = 0$ ($i \ge 2$), identification
   $\mathbf{G}_{\mathrm{col}} = \mathrm{svdGramMatrix}(\sigma_1, \sigma_2, \alpha)$ for some
   $\alpha \in [0, \pi)$, proof that $\det(\mathbf{G}_{\mathrm{col}}) =
   \det(\mathbf{G}_{\mathrm{row}})$, and a concrete witness showing
   $\mathbf{G}_{\mathrm{col}} \ne \mathbf{G}_{\mathrm{row}}$.

## Main declarations

- `helmertMatrix`, `helmertMatrix_transpose_mul_self`, `helmertMatrix_transpose_mul_ones`,
  `helmertMatrix_mul_transpose`, `normalizedTriangle_mul_helmert_gram`: Helmert contrast matrix
  and outer-Gram invariance.
- `hemisphereLongitude`, `hemisphereHeight`, `hemisphereLatitude`, `svdGramMatrix`,
  `svdGramMatrix_diag_sub`, `svdGramMatrix_two_mul_offDiag`, `svdGramMatrix_trace`,
  `svdGramMatrix_det`, `svdGramMatrix_hemisphere_coords`: SVD Gram matrix bijection on the
  radius-$1/2$ hemisphere.
- `rowGramUnnorm`, `rowGramUnnorm_trace`, `rowGramUnnorm_det`, `rowGramNorm`, `colGramNorm`,
  `colGramNorm_trace`, `colGramNorm_diag_sub`, `colGramNorm_two_mul_offDiag`, `colGramNorm_det`,
  `colGramNorm_ne_rowGramNorm_example`: row-space and column-space Gram matrices, shared
  determinant identity, and separation witness.
- `normalizedTriangle_mul_helmert_singularValues_eq`,
  `normalizedTriangle_singularValues_eq_zero_of_two_le`,
  `normalizedTriangle_leading_singularValues_sq_sum`, `exists_svdGramMatrix_eq_colGramNorm`,
  `colGramNorm_hemisphere_coords`, `hemisphereHeight_singularValues_eq`,
  `hemisphereLatitude_singularValues_eq`: canonical SVD bridge via
  `PaperLib.Analysis.Matrix.CompactSVD`.

## Source correspondence

From `arXiv:2608.01412v1`:

- Eq. `\label{eq:unique-svd}` & Eq. `\label{eq:long-lat}` (`sections/spheretool.tex`):
  `helmertMatrix`, `helmertMatrix_transpose_mul_self`, `helmertMatrix_transpose_mul_ones`,
  `helmertMatrix_mul_transpose`, `normalizedTriangle_mul_helmert_gram`, `hemisphereLongitude`,
  `hemisphereHeight`, `hemisphereLatitude`, `normalizedTriangle_mul_helmert_singularValues_eq`,
  `normalizedTriangle_singularValues_eq_zero_of_two_le`,
  `normalizedTriangle_leading_singularValues_sq_sum`.
- Proposition `\label{prop:bijective-mapping}` (`sections/spheretool.tex`, Appendix
  `\label{app:prove-bijective}` in `sections/appendix.tex`): `svdGramMatrix`,
  `svdGramMatrix_diag_sub`, `svdGramMatrix_two_mul_offDiag`, `svdGramMatrix_trace`,
  `svdGramMatrix_det`, `svdGramMatrix_hemisphere_coords`, `colGramNorm`, `colGramNorm_trace`,
  `colGramNorm_diag_sub`, `colGramNorm_two_mul_offDiag`, `colGramNorm_det`,
  `colGramNorm_ne_rowGramNorm_example`, `exists_svdGramMatrix_eq_colGramNorm`,
  `colGramNorm_hemisphere_coords`, `hemisphereHeight_singularValues_eq`,
  `hemisphereLatitude_singularValues_eq`.
- Appendix `\label{app:diffeomorphism}` (`sections/appendix.tex`): `rowGramUnnorm`,
  `rowGramUnnorm_trace`, `rowGramUnnorm_det`, `rowGramNorm`.

## Formalization Notes

In Eq. `\label{eq:unique-svd}`, the paper displays `V` in the `Vᵀ` slot relative to
`\label{eq:gram}` (`svdGramMatrix` follows `\label{eq:gram}`), and between Proposition
`\label{prop:bijective-mapping}` and Appendix `\label{app:diffeomorphism}`, it equates the
column-space Gram matrix $\mathbf{G}_{\mathrm{col}}$ with the row-space Gram matrix
$\mathbf{G}_{\mathrm{row}}$. `colGramNorm_det` proves they share identical determinants and latitude
$\phi$, while `colGramNorm_ne_rowGramNorm_example` shows they differ in general; see
`README.md#formalization-notes`.
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2608_01412

/-! ### 1. Helmert Transformation and Gram Matrix Reduction -/

section HelmertReduction

/-- The $3 \times 2$ orthonormal Helmert contrast matrix
$\mathbf{H} = \begin{bmatrix} 1/\sqrt{2} & 1/\sqrt{6} \\ -1/\sqrt{2} & 1/\sqrt{6} \\
0 & -2/\sqrt{6} \end{bmatrix}$ mapping centered $3$-vectors onto $\mathbf{1}_3^\perp$. -/
noncomputable def helmertMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 / Real.sqrt 2 else 1 / Real.sqrt 6)
    else if i = 1 then (if j = 0 then -(1 / Real.sqrt 2) else 1 / Real.sqrt 6)
    else (if j = 0 then 0 else -(2 / Real.sqrt 6))

/-- Unfolding formula for `helmertMatrix`. -/
lemma helmertMatrix_def :
    helmertMatrix =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 1 / Real.sqrt 2 else 1 / Real.sqrt 6)
        else if i = 1 then (if j = 0 then -(1 / Real.sqrt 2) else 1 / Real.sqrt 6)
        else (if j = 0 then 0 else -(2 / Real.sqrt 6)) := by rfl

/-- The columns of `helmertMatrix` are orthonormal: $\mathbf{H}^\top \mathbf{H} = \mathbf{I}_2$. -/
theorem helmertMatrix_transpose_mul_self :
    helmertMatrixᵀ * helmertMatrix = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have h6_ne : Real.sqrt 6 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [helmertMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  · field_simp [h2_ne]; linarith
  · field_simp [h6_ne]; linarith

/-- The columns of `helmertMatrix` are orthogonal to $\mathbf{1}_3$:
$\mathbf{H}^\top \mathbf{1}_3 = \mathbf{0}$. -/
theorem helmertMatrix_transpose_mul_ones :
    helmertMatrixᵀ *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = 0 := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, helmertMatrix, Fin.sum_univ_three]
  · simp [Matrix.mulVec, dotProduct, helmertMatrix, Fin.sum_univ_three]
    ring

/-- Outer product identity $\mathbf{H} \mathbf{H}^\top = \mathbf{I}_3 - \frac{1}{3}
\mathbf{1}_3 \mathbf{1}_3^\top$. -/
theorem helmertMatrix_mul_transpose :
    helmertMatrix * helmertMatrixᵀ =
      1 - (1 / 3 : ℝ) • Matrix.of fun (_ _ : Fin 3) ↦ (1 : ℝ) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have h6_ne : Real.sqrt 6 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, helmertMatrix, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, zero_ne_one,
      one_ne_zero, Fin.reduceEq] <;>
    field_simp [h2_ne, h6_ne] <;>
    simp only [h2, h6] <;>
    ring

/-- Right-multiplying `normalizedTriangle v n` by `helmertMatrix` preserves the $M \times M$
outer Gram matrix: $(\widetilde{\triangle}\mathbf{H})(\widetilde{\triangle}\mathbf{H})^\top =
\widetilde{\triangle}\widetilde{\triangle}^\top$. -/
theorem normalizedTriangle_mul_helmert_gram {M : ℕ} (v n : EuclideanSpace ℝ (Fin M)) :
    (normalizedTriangle v n * helmertMatrix) * (normalizedTriangle v n * helmertMatrix)ᵀ =
      normalizedTriangle v n * (normalizedTriangle v n)ᵀ := by
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (normalizedTriangle v n),
    helmertMatrix_mul_transpose, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  ext i k
  rw [Matrix.sub_apply]
  have hzero :
      ((normalizedTriangle v n * ((1 / 3 : ℝ) • Matrix.of fun (_ _ : Fin 3) ↦ (1 : ℝ))) *
        (normalizedTriangle v n)ᵀ) i k = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hij :
        (normalizedTriangle v n * ((1 / 3 : ℝ) • Matrix.of fun (_ _ : Fin 3) ↦ (1 : ℝ))) i j =
          0 := by
      rw [Matrix.mul_apply]
      have hterm : ∀ x : Fin 3,
          normalizedTriangle v n i x * ((1 / 3 : ℝ) • Matrix.of fun (_ _ : Fin 3) ↦ (1 : ℝ)) x j =
            normalizedTriangle v n i x * (1 / 3) := fun x ↦ by
        simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
      simp_rw [hterm, ← Finset.sum_mul, normalizedTriangle_col_sum_zero, zero_mul]
    rw [hij, zero_mul]
  rw [hzero, sub_zero]

end HelmertReduction

/-! ### 2. SVD Gram Bijection, Row-Space, and Column-Space Gram Matrices -/

section HemisphereSVD

/-- Hemisphere longitude $\theta = 2\alpha$ associated with the singular rotation angle $\alpha$. -/
def hemisphereLongitude (α : ℝ) : ℝ :=
  2 * α

/-- Unfolding formula for `hemisphereLongitude`. -/
lemma hemisphereLongitude_def (α : ℝ) :
    hemisphereLongitude α = 2 * α := by rfl

/-- Hemisphere height $h = \sigma_1 \sigma_2$ associated with singular values
$\sigma_1, \sigma_2$. -/
noncomputable def hemisphereHeight (σ₁ σ₂ : ℝ) : ℝ :=
  σ₁ * σ₂

/-- Unfolding formula for `hemisphereHeight`. -/
lemma hemisphereHeight_def (σ₁ σ₂ : ℝ) :
    hemisphereHeight σ₁ σ₂ = σ₁ * σ₂ := by rfl

/-- Hemisphere latitude $\phi = \arcsin(2 \sigma_1 \sigma_2)$ on the radius-$1/2$ hemisphere. -/
noncomputable def hemisphereLatitude (σ₁ σ₂ : ℝ) : ℝ :=
  Real.arcsin (2 * σ₁ * σ₂)

/-- Unfolding formula for `hemisphereLatitude`. -/
lemma hemisphereLatitude_def (σ₁ σ₂ : ℝ) :
    hemisphereLatitude σ₁ σ₂ = Real.arcsin (2 * σ₁ * σ₂) := by rfl

/-- The $2 \times 2$ SVD Gram matrix $\mathbf{G} = \mathbf{V} \mathrm{diag}(\sigma_1^2,
\sigma_2^2) \mathbf{V}^\top$ for rotation angle $\alpha$. -/
noncomputable def svdGramMatrix (σ₁ σ₂ α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let V : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then Real.cos α else -Real.sin α)
      else (if j = 0 then Real.sin α else Real.cos α)
  V * Matrix.diagonal ![σ₁ ^ 2, σ₂ ^ 2] * Vᵀ

/-- Unfolding formula for `svdGramMatrix`. -/
lemma svdGramMatrix_def (σ₁ σ₂ α : ℝ) :
    svdGramMatrix σ₁ σ₂ α =
      let V : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then Real.cos α else -Real.sin α)
          else (if j = 0 then Real.sin α else Real.cos α)
      V * Matrix.diagonal ![σ₁ ^ 2, σ₂ ^ 2] * Vᵀ := by rfl

private lemma svdGramMatrix_apply_00 (σ₁ σ₂ α : ℝ) :
    svdGramMatrix σ₁ σ₂ α 0 0 = σ₁ ^ 2 * Real.cos α ^ 2 + σ₂ ^ 2 * Real.sin α ^ 2 := by
  simp [svdGramMatrix, Matrix.mul_apply, Matrix.diagonal, Matrix.of_apply, Fin.sum_univ_two]
  ring

private lemma svdGramMatrix_apply_01 (σ₁ σ₂ α : ℝ) :
    svdGramMatrix σ₁ σ₂ α 0 1 = (σ₁ ^ 2 - σ₂ ^ 2) * Real.sin α * Real.cos α := by
  simp [svdGramMatrix, Matrix.mul_apply, Matrix.diagonal, Matrix.of_apply, Fin.sum_univ_two]
  ring

private lemma svdGramMatrix_apply_10 (σ₁ σ₂ α : ℝ) :
    svdGramMatrix σ₁ σ₂ α 1 0 = (σ₁ ^ 2 - σ₂ ^ 2) * Real.sin α * Real.cos α := by
  simp [svdGramMatrix, Matrix.mul_apply, Matrix.diagonal, Matrix.of_apply, Fin.sum_univ_two]
  ring

private lemma svdGramMatrix_apply_11 (σ₁ σ₂ α : ℝ) :
    svdGramMatrix σ₁ σ₂ α 1 1 = σ₁ ^ 2 * Real.sin α ^ 2 + σ₂ ^ 2 * Real.cos α ^ 2 := by
  simp [svdGramMatrix, Matrix.mul_apply, Matrix.diagonal, Matrix.of_apply, Fin.sum_univ_two]
  ring

/-- Diagonal difference $\mathbf{G}_{11} - \mathbf{G}_{22} = (\sigma_1^2 - \sigma_2^2)
(\cos^2\alpha - \sin^2\alpha)$. -/
theorem svdGramMatrix_diag_sub (σ₁ σ₂ α : ℝ) :
    svdGramMatrix σ₁ σ₂ α 0 0 - svdGramMatrix σ₁ σ₂ α 1 1 =
      (σ₁ ^ 2 - σ₂ ^ 2) * (Real.cos α ^ 2 - Real.sin α ^ 2) := by
  rw [svdGramMatrix_apply_00, svdGramMatrix_apply_11]
  ring

/-- Off-diagonal entry identity $2\mathbf{G}_{12} = (\sigma_1^2 - \sigma_2^2)
(2\sin\alpha\cos\alpha)$. -/
theorem svdGramMatrix_two_mul_offDiag (σ₁ σ₂ α : ℝ) :
    2 * svdGramMatrix σ₁ σ₂ α 0 1 =
      (σ₁ ^ 2 - σ₂ ^ 2) * (2 * Real.sin α * Real.cos α) := by
  rw [svdGramMatrix_apply_01]
  ring

/-- Trace of `svdGramMatrix`: $\mathrm{Tr}(\mathbf{G}) = \sigma_1^2 + \sigma_2^2$. -/
theorem svdGramMatrix_trace (σ₁ σ₂ α : ℝ) :
    Matrix.trace (svdGramMatrix σ₁ σ₂ α) = σ₁ ^ 2 + σ₂ ^ 2 := by
  rw [Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, svdGramMatrix_apply_00, svdGramMatrix_apply_11]
  nlinarith [Real.cos_sq_add_sin_sq α]

/-- Determinant of `svdGramMatrix`: $\det(\mathbf{G}) = (\sigma_1 \sigma_2)^2$. -/
theorem svdGramMatrix_det (σ₁ σ₂ α : ℝ) :
    (svdGramMatrix σ₁ σ₂ α).det = (σ₁ * σ₂) ^ 2 := by
  rw [Matrix.det_fin_two, svdGramMatrix_apply_00, svdGramMatrix_apply_01,
    svdGramMatrix_apply_10, svdGramMatrix_apply_11]
  have hid : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  calc
    (σ₁ ^ 2 * Real.cos α ^ 2 + σ₂ ^ 2 * Real.sin α ^ 2) *
        (σ₁ ^ 2 * Real.sin α ^ 2 + σ₂ ^ 2 * Real.cos α ^ 2) -
        (σ₁ ^ 2 - σ₂ ^ 2) * Real.sin α * Real.cos α *
          ((σ₁ ^ 2 - σ₂ ^ 2) * Real.sin α * Real.cos α)
      = (σ₁ * σ₂) ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) ^ 2 := by ring
    _ = (σ₁ * σ₂) ^ 2 := by rw [hid, one_pow, mul_one]

/-- Algebraic bijection between normalized singular values $\sigma_1 \ge \sigma_2 \ge 0$ with
$\sigma_1^2 + \sigma_2^2 = 1$ and the radius-$1/2$ hemisphere coordinates $(\theta, \phi)$. -/
theorem svdGramMatrix_hemisphere_coords {σ₁ σ₂ α : ℝ}
    (hσ₂ : 0 ≤ σ₂) (hσ : σ₂ ≤ σ₁) (hnorm : σ₁ ^ 2 + σ₂ ^ 2 = 1) :
    svdGramMatrix σ₁ σ₂ α 0 0 - svdGramMatrix σ₁ σ₂ α 1 1 =
        Real.cos (hemisphereLatitude σ₁ σ₂) * Real.cos (hemisphereLongitude α) ∧
      2 * svdGramMatrix σ₁ σ₂ α 0 1 =
        Real.cos (hemisphereLatitude σ₁ σ₂) * Real.sin (hemisphereLongitude α) ∧
      2 * Real.sqrt (svdGramMatrix σ₁ σ₂ α).det = Real.sin (hemisphereLatitude σ₁ σ₂) := by
  have hσ₁ : 0 ≤ σ₁ := hσ₂.trans hσ
  have hprod_nn : 0 ≤ 2 * σ₁ * σ₂ := by positivity
  have hprod_le : 2 * σ₁ * σ₂ ≤ 1 := by nlinarith [sq_nonneg (σ₁ - σ₂)]
  have hcos_lat : Real.cos (hemisphereLatitude σ₁ σ₂) = σ₁ ^ 2 - σ₂ ^ 2 := by
    rw [hemisphereLatitude, Real.cos_arcsin]
    have hsq : 1 - (2 * σ₁ * σ₂) ^ 2 = (σ₁ ^ 2 - σ₂ ^ 2) ^ 2 := by
      calc
        1 - (2 * σ₁ * σ₂) ^ 2 = 1 ^ 2 - (2 * σ₁ * σ₂) ^ 2 := by ring
        _ = (σ₁ ^ 2 + σ₂ ^ 2) ^ 2 - (2 * σ₁ * σ₂) ^ 2 := by
          conv_lhs => arg 1; arg 1; rw [← hnorm]
        _ = (σ₁ ^ 2 - σ₂ ^ 2) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by nlinarith)]
  have hsin_lat : Real.sin (hemisphereLatitude σ₁ σ₂) = 2 * σ₁ * σ₂ :=
    Real.sin_arcsin (by linarith) hprod_le
  refine ⟨?_, ?_, ?_⟩
  · rw [svdGramMatrix_diag_sub, hcos_lat, hemisphereLongitude, Real.cos_two_mul']
  · rw [svdGramMatrix_two_mul_offDiag, hcos_lat, hemisphereLongitude, Real.sin_two_mul]
  · rw [svdGramMatrix_det, Real.sqrt_sq (mul_nonneg hσ₁ hσ₂), hsin_lat]; ring

/-- Unnormalized $2 \times 2$ row-space Gram matrix $\mathbf{G}_{\mathrm{un}} = \mathbf{Y}
\mathbf{Y}^\top$ in local $(n_\parallel, n_\perp)$ coordinates. -/
def rowGramUnnorm (Δ nPar nPerp : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Y : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then Δ else if j = 1 then nPar else -Δ - nPar)
      else (if j = 0 then 0 else if j = 1 then nPerp else -nPerp)
  Y * Yᵀ

/-- Unfolding formula for `rowGramUnnorm`. -/
lemma rowGramUnnorm_def (Δ nPar nPerp : ℝ) :
    rowGramUnnorm Δ nPar nPerp =
      let Y : Matrix (Fin 2) (Fin 3) ℝ :=
        Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then Δ else if j = 1 then nPar else -Δ - nPar)
          else (if j = 0 then 0 else if j = 1 then nPerp else -nPerp)
      Y * Yᵀ := by rfl

/-- Entry `(0, 0)` of `rowGramUnnorm`. -/
theorem rowGramUnnorm_apply_00 (Δ nPar nPerp : ℝ) :
    rowGramUnnorm Δ nPar nPerp 0 0 = 2 * (Δ ^ 2 + Δ * nPar + nPar ^ 2) := by
  simp [rowGramUnnorm, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]; ring

/-- Entry `(0, 1)` of `rowGramUnnorm`. -/
theorem rowGramUnnorm_apply_01 (Δ nPar nPerp : ℝ) :
    rowGramUnnorm Δ nPar nPerp 0 1 = nPerp * (Δ + 2 * nPar) := by
  simp [rowGramUnnorm, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]; ring

private lemma rowGramUnnorm_apply_10 (Δ nPar nPerp : ℝ) :
    rowGramUnnorm Δ nPar nPerp 1 0 = nPerp * (Δ + 2 * nPar) := by
  simp [rowGramUnnorm, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]; ring

/-- Entry `(1, 1)` of `rowGramUnnorm`. -/
theorem rowGramUnnorm_apply_11 (Δ nPar nPerp : ℝ) :
    rowGramUnnorm Δ nPar nPerp 1 1 = 2 * nPerp ^ 2 := by
  simp [rowGramUnnorm, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]; ring

/-- Trace of the unnormalized row-space Gram matrix:
$\mathrm{Tr}(\mathbf{G}_{\mathrm{un}}) = 2(\Delta^2 + \Delta n_\parallel + n_\parallel^2
+ n_\perp^2)$. -/
theorem rowGramUnnorm_trace (Δ nPar nPerp : ℝ) :
    Matrix.trace (rowGramUnnorm Δ nPar nPerp) =
      2 * (Δ ^ 2 + Δ * nPar + nPar ^ 2 + nPerp ^ 2) := by
  rw [Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, rowGramUnnorm_apply_00, rowGramUnnorm_apply_11]
  ring

/-- Determinant of the unnormalized row-space Gram matrix:
$\det(\mathbf{G}_{\mathrm{un}}) = 3 \Delta^2 n_\perp^2$. -/
theorem rowGramUnnorm_det (Δ nPar nPerp : ℝ) :
    (rowGramUnnorm Δ nPar nPerp).det = 3 * Δ ^ 2 * nPerp ^ 2 := by
  rw [Matrix.det_fin_two, rowGramUnnorm_apply_00, rowGramUnnorm_apply_01,
    rowGramUnnorm_apply_10, rowGramUnnorm_apply_11]
  ring

/-- Frobenius-normalized $2 \times 2$ row-space Gram matrix
$\mathbf{G}_{\mathrm{row}} = \mathbf{G}_{\mathrm{un}} /
\mathrm{Tr}(\mathbf{G}_{\mathrm{un}})$. -/
noncomputable def rowGramNorm (Δ nPar nPerp : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Matrix.trace (rowGramUnnorm Δ nPar nPerp))⁻¹ • rowGramUnnorm Δ nPar nPerp

/-- Unfolding formula for `rowGramNorm`. -/
lemma rowGramNorm_def (Δ nPar nPerp : ℝ) :
    rowGramNorm Δ nPar nPerp =
      (Matrix.trace (rowGramUnnorm Δ nPar nPerp))⁻¹ • rowGramUnnorm Δ nPar nPerp := by rfl

/-- Column-space $2 \times 2$ Gram matrix
$\mathbf{G}_{\mathrm{col}} = (\widetilde{\triangle}\mathbf{H})^\top
(\widetilde{\triangle}\mathbf{H}) = \mathbf{H}^\top \widetilde{\triangle}^\top
\widetilde{\triangle} \mathbf{H}$ defined in Proposition `\label{prop:bijective-mapping}`. -/
noncomputable def colGramNorm {M : ℕ} (v n : EuclideanSpace ℝ (Fin M)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (normalizedTriangle v n * helmertMatrix)ᵀ * (normalizedTriangle v n * helmertMatrix)

/-- Unfolding formula for `colGramNorm`. -/
lemma colGramNorm_def {M : ℕ} (v n : EuclideanSpace ℝ (Fin M)) :
    colGramNorm v n =
      (normalizedTriangle v n * helmertMatrix)ᵀ *
        (normalizedTriangle v n * helmertMatrix) := by rfl

private lemma mul_helmert_apply_zero {M : ℕ} (v n : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    (normalizedTriangle v n * helmertMatrix) i 0 =
      (v i - n i) / (Real.sqrt (triangleFrobSq v n) * Real.sqrt 2) := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [normalizedTriangle_def, Matrix.of_apply, helmertMatrix, Fin.isValue,
    ↓reduceIte, one_ne_zero, Fin.reduceEq]
  ring

private lemma mul_helmert_apply_one {M : ℕ} (v n : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    (normalizedTriangle v n * helmertMatrix) i 1 =
      3 * (n i + v i) / (Real.sqrt (triangleFrobSq v n) * Real.sqrt 6) := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [normalizedTriangle_def, Matrix.of_apply, helmertMatrix, Fin.isValue,
    ↓reduceIte, one_ne_zero, Fin.reduceEq, PiLp.sub_apply, PiLp.neg_apply]
  ring

private lemma colGramNorm_apply_00 {M : ℕ} {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0)
    (n : EuclideanSpace ℝ (Fin M)) :
    colGramNorm v n 0 0 = 1 - (3 / 2) * (simplexCoords v n).2.2 := by
  have hS : 0 < triangleFrobSq v n := triangleFrobSq_pos_of_ne_zero hv n
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [colGramNorm_def, Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, mul_helmert_apply_zero, ← sq, div_pow, mul_pow,
    Real.sq_sqrt hS.le, h2, ← Finset.sum_div]
  have hsub : ∑ i : Fin M, (v i - n i) ^ 2 = ‖v - n‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have hnorm_sub : ‖v - n‖ ^ 2 = 2 * triangleFrobSq v n - 3 * ‖n + v‖ ^ 2 := by
    rw [norm_sub_sq_real, triangleFrobSq_def, norm_add_sq_real, real_inner_comm v n]
    ring
  rw [hsub, hnorm_sub, simplexCoords_def]
  dsimp only
  field_simp [hS.ne']

private lemma colGramNorm_apply_11 {M : ℕ} {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0)
    (n : EuclideanSpace ℝ (Fin M)) :
    colGramNorm v n 1 1 = (3 / 2) * (simplexCoords v n).2.2 := by
  have hS : 0 < triangleFrobSq v n := triangleFrobSq_pos_of_ne_zero hv n
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [colGramNorm_def, Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, mul_helmert_apply_one, ← sq, div_pow, mul_pow,
    Real.sq_sqrt hS.le, h6, ← Finset.sum_div, ← Finset.mul_sum]
  have hnv : ∑ i : Fin M, (n i + v i) ^ 2 = ‖n + v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; rfl
  rw [hnv, simplexCoords_def]
  dsimp only
  field_simp [hS.ne']
  ring

private lemma colGramNorm_apply_01 {M : ℕ} {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0)
    (n : EuclideanSpace ℝ (Fin M)) :
    colGramNorm v n 0 1 =
      (Real.sqrt 3 / 2) * ((simplexCoords v n).1 - (simplexCoords v n).2.1) := by
  have hS : 0 < triangleFrobSq v n := triangleFrobSq_pos_of_ne_zero hv n
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h26 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
    calc
      Real.sqrt 2 * Real.sqrt 6 = Real.sqrt (2 * 6) :=
        (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) 6).symm
      _ = Real.sqrt (2 ^ 2 * 3) := by norm_num
      _ = 2 * Real.sqrt 3 := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2) 3, Real.sqrt_sq (by norm_num)]
  rw [colGramNorm_def, Matrix.mul_apply]
  have hterm : ∀ i : Fin M,
      ((normalizedTriangle v n * helmertMatrix)ᵀ 0 i) *
          ((normalizedTriangle v n * helmertMatrix) i 1) =
        (3 * (v i ^ 2 - n i ^ 2)) / (triangleFrobSq v n * (2 * Real.sqrt 3)) := fun i ↦ by
    rw [Matrix.transpose_apply, mul_helmert_apply_zero, mul_helmert_apply_one]
    have hmul : (Real.sqrt (triangleFrobSq v n) * Real.sqrt 2) *
        (Real.sqrt (triangleFrobSq v n) * Real.sqrt 6) =
        triangleFrobSq v n * (2 * Real.sqrt 3) := by
      calc
        (Real.sqrt (triangleFrobSq v n) * Real.sqrt 2) *
            (Real.sqrt (triangleFrobSq v n) * Real.sqrt 6)
          = (Real.sqrt (triangleFrobSq v n) * Real.sqrt (triangleFrobSq v n)) *
              (Real.sqrt 2 * Real.sqrt 6) := by ring
        _ = triangleFrobSq v n * (2 * Real.sqrt 3) := by
          rw [Real.mul_self_sqrt hS.le, h26]
    rw [div_mul_div_comm, hmul]
    ring
  simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← EuclideanSpace.real_norm_sq_eq]
  rw [simplexCoords_def]
  dsimp only
  field_simp [hS.ne', show Real.sqrt 3 ≠ 0 by positivity]
  rw [h3]
  ring

private lemma colGramNorm_apply_10 {M : ℕ} {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0)
    (n : EuclideanSpace ℝ (Fin M)) :
    colGramNorm v n 1 0 =
      (Real.sqrt 3 / 2) * ((simplexCoords v n).1 - (simplexCoords v n).2.1) := by
  have hsym : colGramNorm v n 1 0 = colGramNorm v n 0 1 := by
    rw [colGramNorm_def]
    simp [Matrix.mul_apply, mul_comm]
  rw [hsym, colGramNorm_apply_01 hv n]

/-- Trace of the column-space normalized Gram matrix: $\mathrm{Tr}(\mathbf{G}_{\mathrm{col}}) = 1$
whenever $\bm{v} \ne \mathbf{0}$. -/
theorem colGramNorm_trace {M : ℕ} {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0)
    (n : EuclideanSpace ℝ (Fin M)) :
    Matrix.trace (colGramNorm v n) = 1 := by
  rw [Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, colGramNorm_apply_00 hv n, colGramNorm_apply_11 hv n]
  ring

/-- Diagonal difference of the column-space normalized Gram matrix in simplex coordinates:
$(\mathbf{G}_{\mathrm{col}})_{11} - (\mathbf{G}_{\mathrm{col}})_{22} = 1 - 3z$. -/
theorem colGramNorm_diag_sub {M : ℕ} {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0)
    (n : EuclideanSpace ℝ (Fin M)) :
    colGramNorm v n 0 0 - colGramNorm v n 1 1 = 1 - 3 * (simplexCoords v n).2.2 := by
  rw [colGramNorm_apply_00 hv n, colGramNorm_apply_11 hv n]
  ring

/-- Off-diagonal entry of the column-space normalized Gram matrix in simplex coordinates:
$2(\mathbf{G}_{\mathrm{col}})_{12} = \sqrt{3}(x - y)$. -/
theorem colGramNorm_two_mul_offDiag {M : ℕ} {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0)
    (n : EuclideanSpace ℝ (Fin M)) :
    2 * colGramNorm v n 0 1 = Real.sqrt 3 * ((simplexCoords v n).1 - (simplexCoords v n).2.1) := by
  rw [colGramNorm_apply_01 hv n]
  ring

/-- The column-space Gram matrix `colGramNorm` and the row-space Gram matrix `rowGramNorm` share
the exact same determinant (and hence the same singular-value product $\sigma_1 \sigma_2$ and
hemisphere latitude $\phi$). -/
theorem colGramNorm_det {M : ℕ} {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0)
    (n : EuclideanSpace ℝ (Fin M)) :
    (colGramNorm v n).det =
      (rowGramNorm ‖v‖ (noiseParallel v n) (Real.sqrt (noiseOrthNormSq v n))).det := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr2_nn : 0 ≤ noiseOrthNormSq v n := by
    rw [noiseOrthNormSq_def]
    exact sq_nonneg _
  set Δ := ‖v‖
  set a := noiseParallel v n
  set r2 := noiseOrthNormSq v n
  set D := Δ ^ 2 + Δ * a + a ^ 2 + r2
  have hD_pos : 0 < D := by
    have hv_pos : 0 < Δ := norm_pos_iff.mpr hv
    nlinarith [sq_nonneg (a + Δ / 2), hr2_nn]
  have hS_eq : triangleFrobSq v n = 2 * D := by
    rw [triangleFrobSq_eq_decomp hv n]
    dsimp only [Δ, a, r2, D]
    ring
  rw [Matrix.det_fin_two, colGramNorm_apply_00 hv n, colGramNorm_apply_01 hv n,
    colGramNorm_apply_10 hv n, colGramNorm_apply_11 hv n, simplexCoords_eq_decomp hv n, hS_eq,
    rowGramNorm_def, Matrix.det_smul, Fintype.card_fin, rowGramUnnorm_det, rowGramUnnorm_trace,
    Real.sq_sqrt hr2_nn]
  dsimp only
  change (1 - 3 / 2 * (((a + Δ) ^ 2 + r2) / (2 * D))) * (3 / 2 * (((a + Δ) ^ 2 + r2) / (2 * D))) -
      Real.sqrt 3 / 2 * (Δ ^ 2 / (2 * D) - (a ^ 2 + r2) / (2 * D)) *
        (Real.sqrt 3 / 2 * (Δ ^ 2 / (2 * D) - (a ^ 2 + r2) / (2 * D))) =
    (2 * D)⁻¹ ^ 2 * (3 * Δ ^ 2 * r2)
  field_simp [hD_pos.ne']
  rw [h3]
  ring

/-- Concrete witness showing that `colGramNorm v n ≠ rowGramNorm ‖v‖ n∥ n⊥` in general (even
though they share the same eigenvalues, trace, and determinant): at $\bm{v} = (1, 0)$ and
$\mathbf{n} = (1, 1)$, their diagonal differences $(0,0)-(1,1)$ equal $-7/8$ and $1/2$. -/
theorem colGramNorm_ne_rowGramNorm_example :
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let n : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    colGramNorm v n 0 0 - colGramNorm v n 1 1 = -(7 / 8) ∧
      rowGramNorm ‖v‖ (noiseParallel v n) (Real.sqrt (noiseOrthNormSq v n)) 0 0 -
        rowGramNorm ‖v‖ (noiseParallel v n) (Real.sqrt (noiseOrthNormSq v n)) 1 1 = 1 / 2 ∧
      colGramNorm v n ≠ rowGramNorm ‖v‖ (noiseParallel v n) (Real.sqrt (noiseOrthNormSq v n)) := by
  intro v n
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [v]
    nlinarith [norm_nonneg v]
  have hv : v ≠ 0 := by
    intro h; rw [h, norm_zero] at hv_norm; norm_num at hv_norm
  have hinner : ⟪n, v⟫ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [v, n]
  have hpar : noiseParallel v n = 1 := by
    rw [noiseParallel_def, hinner, hv_norm, div_one]
  have horth_eq : noiseOrth v n = WithLp.toLp 2 ![0, 1] := by
    rw [noiseOrth_def, hpar, hv_norm]
    ext i; fin_cases i <;> simp [v, n]
  have horth_norm : Real.sqrt (noiseOrthNormSq v n) = 1 := by
    rw [noiseOrthNormSq_def, Real.sqrt_sq (norm_nonneg _)]
    have hsq : ‖noiseOrth v n‖ ^ 2 = 1 ^ 2 := by
      rw [horth_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    nlinarith [norm_nonneg (noiseOrth v n)]
  have hnv_sq : ‖n + v‖ ^ 2 = 5 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [v, n]; norm_num
  have hn_sq : ‖n‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [n]; norm_num
  have hS : triangleFrobSq v n = 8 := by
    rw [triangleFrobSq_def, hv_norm, hn_sq, hnv_sq]; norm_num
  have hcol : colGramNorm v n 0 0 - colGramNorm v n 1 1 = -(7 / 8) := by
    rw [colGramNorm_diag_sub hv n, simplexCoords_def]
    dsimp only
    rw [hnv_sq, hS]
    norm_num
  have hrow :
      rowGramNorm ‖v‖ (noiseParallel v n) (Real.sqrt (noiseOrthNormSq v n)) 0 0 -
        rowGramNorm ‖v‖ (noiseParallel v n) (Real.sqrt (noiseOrthNormSq v n)) 1 1 = 1 / 2 := by
    rw [hv_norm, hpar, horth_norm, rowGramNorm_def]
    simp only [Matrix.smul_apply, smul_eq_mul, rowGramUnnorm_trace,
      rowGramUnnorm_apply_00, rowGramUnnorm_apply_11]
    norm_num
  refine ⟨hcol, hrow, ?_⟩
  intro heq
  have hdiff : colGramNorm v n 0 0 - colGramNorm v n 1 1 =
      rowGramNorm ‖v‖ (noiseParallel v n) (Real.sqrt (noiseOrthNormSq v n)) 0 0 -
        rowGramNorm ‖v‖ (noiseParallel v n) (Real.sqrt (noiseOrthNormSq v n)) 1 1 := by
    rw [heq]
  rw [hcol, hrow] at hdiff
  norm_num at hdiff

end HemisphereSVD

/-! ### 3. Canonical SVD Bridge via `Matrix.CompactSVD` -/

section CanonicalSVDBridge

private lemma toEuclideanLin_mul {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    Matrix.toEuclideanLin (A * B) =
      (Matrix.toEuclideanLin A).comp (Matrix.toEuclideanLin B) := by
  ext y i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_transpose_eq_adjoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.toEuclideanLin Aᵀ = LinearMap.adjoint (Matrix.toEuclideanLin A) := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Right-multiplying `normalizedTriangle v n` by `helmertMatrix` preserves every singular value:
`(normalizedTriangle v n * helmertMatrix).toEuclideanLin.singularValues =
(normalizedTriangle v n).toEuclideanLin.singularValues`. -/
theorem normalizedTriangle_mul_helmert_singularValues_eq {M : ℕ}
    (v n : EuclideanSpace ℝ (Fin M)) :
    (Matrix.toEuclideanLin (normalizedTriangle v n * helmertMatrix)).singularValues =
      (Matrix.toEuclideanLin (normalizedTriangle v n)).singularValues := by
  set A := normalizedTriangle v n
  set B := A * helmertMatrix
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin M),
      ‖Matrix.toEuclideanLin Bᵀ x‖ = ‖Matrix.toEuclideanLin Aᵀ x‖ := by
    intro x
    have hsq_of : ∀ {k : ℕ} (C : Matrix (Fin M) (Fin k) ℝ),
        ‖Matrix.toEuclideanLin Cᵀ x‖ ^ 2 = ⟪x, Matrix.toEuclideanLin (C * Cᵀ) x⟫ := by
      intro k C
      rw [← real_inner_self_eq_norm_sq, toEuclideanLin_transpose_eq_adjoint,
        LinearMap.adjoint_inner_left, ← toEuclideanLin_transpose_eq_adjoint,
        ← LinearMap.comp_apply, ← toEuclideanLin_mul]
    have hsq : ‖Matrix.toEuclideanLin Bᵀ x‖ ^ 2 = ‖Matrix.toEuclideanLin Aᵀ x‖ ^ 2 := by
      rw [hsq_of B, hsq_of A, normalizedTriangle_mul_helmert_gram]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hT := LinearMap.singularValues_eq_of_norm_apply_eq hnorm
  rwa [toEuclideanLin_transpose_eq_adjoint, toEuclideanLin_transpose_eq_adjoint,
    LinearMap.singularValues_adjoint, LinearMap.singularValues_adjoint] at hT

/-- Because `normalizedTriangle v n` has rank at most `2` (equivalently via `helmertMatrix`),
all singular values at index `i ≥ 2` vanish. -/
theorem normalizedTriangle_singularValues_eq_zero_of_two_le {M : ℕ}
    (v n : EuclideanSpace ℝ (Fin M)) {i : ℕ} (hi : 2 ≤ i) :
    (Matrix.toEuclideanLin (normalizedTriangle v n)).singularValues i = 0 := by
  rw [← normalizedTriangle_mul_helmert_singularValues_eq v n, ← LinearMap.singularValues_adjoint]
  refine LinearMap.singularValues_of_finrank_le_right _ ?_
  simpa [finrank_euclideanSpace_fin] using hi

/-- Whenever `v ≠ 0`, the leading singular values `σ₁, σ₂` of `normalizedTriangle v n` (and of
`normalizedTriangle v n * helmertMatrix`) satisfy `0 ≤ σ₂ ≤ σ₁` and `σ₁ ^ 2 + σ₂ ^ 2 = 1`. -/
theorem normalizedTriangle_leading_singularValues_sq_sum {M : ℕ}
    {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0) (n : EuclideanSpace ℝ (Fin M)) :
    let σ₁ := (Matrix.toEuclideanLin (normalizedTriangle v n)).singularValues 0
    let σ₂ := (Matrix.toEuclideanLin (normalizedTriangle v n)).singularValues 1
    0 ≤ σ₂ ∧ σ₂ ≤ σ₁ ∧ σ₁ ^ 2 + σ₂ ^ 2 = 1 := by
  intro σ₁ σ₂
  set A := normalizedTriangle v n
  set B := A * helmertMatrix
  have hσ₂_nn : 0 ≤ σ₂ := (Matrix.toEuclideanLin A).singularValues_nonneg 1
  have hσ_anti : σ₂ ≤ σ₁ := (Matrix.toEuclideanLin A).singularValues_antitone (by decide : 0 ≤ 1)
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    subst hM0
    exact hv (Subsingleton.elim v 0)
  have hB_sv : ∀ k : ℕ, (Matrix.toEuclideanLin B).singularValues k =
      (Matrix.toEuclideanLin A).singularValues k := fun k ↦
    DFunLike.congr_fun (normalizedTriangle_mul_helmert_singularValues_eq v n) k
  set D := Matrix.canonicalThinSVD B
  have hD : D.IsOrderedThinSVD B := Matrix.isOrderedThinSVD_canonicalThinSVD B
  have hsum : ∑ k : Fin (min M 2), D.s k ^ 2 = (Bᵀ * B).trace :=
    hD.1.sum_sq_eq_trace_transpose_mul_self
  rw [← colGramNorm_def, colGramNorm_trace hv n] at hsum
  have hsq_sum : σ₁ ^ 2 + σ₂ ^ 2 = 1 := by
    by_cases hM2 : 2 ≤ M
    · have hmin : min M 2 = 2 := min_eq_right hM2
      have hk0 : D.s ⟨0, by omega⟩ = σ₁ := by
        rw [hD.singularValues_eq ⟨0, by omega⟩, hB_sv]
      have hk1 : D.s ⟨1, by omega⟩ = σ₂ := by
        rw [hD.singularValues_eq ⟨1, by omega⟩, hB_sv]
      have hfin : ∑ k : Fin (min M 2), D.s k ^ 2 =
          D.s ⟨0, by omega⟩ ^ 2 + D.s ⟨1, by omega⟩ ^ 2 := by
        let e : Fin 2 ≃ Fin (min M 2) := finCongr hmin.symm
        rw [← e.sum_comp, Fin.sum_univ_two]
        rfl
      rw [hfin, hk0, hk1] at hsum
      exact hsum
    · have hM1 : M = 1 := by omega
      have hmin : min M 2 = 1 := by omega
      have hk0 : D.s ⟨0, by omega⟩ = σ₁ := by
        rw [hD.singularValues_eq ⟨0, by omega⟩, hB_sv]
      have hfin : ∑ k : Fin (min M 2), D.s k ^ 2 = D.s ⟨0, by omega⟩ ^ 2 := by
        let e : Fin 1 ≃ Fin (min M 2) := finCongr hmin.symm
        rw [← e.sum_comp, Fin.sum_univ_one]
        rfl
      have hσ₂_zero : σ₂ = 0 := by
        dsimp only [σ₂]
        rw [← hB_sv 1]
        refine LinearMap.singularValues_of_finrank_le_right _ ?_
        rw [finrank_euclideanSpace_fin, hM1]
      rw [hfin, hk0] at hsum
      rw [hsum, hσ₂_zero, zero_pow two_ne_zero, add_zero]
  exact ⟨hσ₂_nn, hσ_anti, hsq_sum⟩

/-- For any `v ≠ 0`, `colGramNorm v n` equals `svdGramMatrix σ₁ σ₂ α` for the actual leading
singular values `(σ₁, σ₂)` of `normalizedTriangle v n` and `normalizedTriangle v n * helmertMatrix`,
for some rotation angle `α ∈ [0, π)`. -/
theorem exists_svdGramMatrix_eq_colGramNorm {M : ℕ} {v : EuclideanSpace ℝ (Fin M)}
    (hv : v ≠ 0) (n : EuclideanSpace ℝ (Fin M)) :
    let σ₁ := (Matrix.toEuclideanLin (normalizedTriangle v n)).singularValues 0
    let σ₂ := (Matrix.toEuclideanLin (normalizedTriangle v n)).singularValues 1
    ∃ α ∈ Set.Ico 0 Real.pi, colGramNorm v n = svdGramMatrix σ₁ σ₂ α := by
  intro σ₁ σ₂
  set A := normalizedTriangle v n
  set B := A * helmertMatrix
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    subst hM0
    exact hv (Subsingleton.elim v 0)
  have hB_sv : ∀ k : ℕ, (Matrix.toEuclideanLin B).singularValues k =
      (Matrix.toEuclideanLin A).singularValues k := fun k ↦
    DFunLike.congr_fun (normalizedTriangle_mul_helmert_singularValues_eq v n) k
  set D := Matrix.canonicalFullSVD B
  have hD : D.IsFullSVD B := Matrix.isFullSVD_canonicalFullSVD B
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin M) ℝ).mp hD.1
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hD.2.1
  have hdiag : D.sigmaMatrixᵀ * D.sigmaMatrix = Matrix.diagonal ![σ₁ ^ 2, σ₂ ^ 2] := by
    ext a b
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    simp_rw [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply]
    by_cases hab : a = b
    · subst hab
      fin_cases a
      · rw [Finset.sum_eq_single ⟨0, hM_pos⟩]
        · have hs0 : D.s ⟨0, Nat.lt_min.2 ⟨hM_pos, by omega⟩⟩ = σ₁ := by
            rw [hD.singularValues_eq ⟨0, Nat.lt_min.2 ⟨hM_pos, by omega⟩⟩, hB_sv]
          simp [hs0, sq]
        · intro i _ hi
          have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp [hi0]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · by_cases hM2 : 2 ≤ M
        · rw [Finset.sum_eq_single ⟨1, by omega⟩]
          · have hs1 : D.s ⟨1, Nat.lt_min.2 ⟨by omega, by omega⟩⟩ = σ₂ := by
              rw [hD.singularValues_eq ⟨1, Nat.lt_min.2 ⟨by omega, by omega⟩⟩, hB_sv]
            simp [hs1, sq]
          · intro i _ hi
            have hi1 : i.1 ≠ 1 := fun h ↦ hi (Fin.ext h)
            simp [hi1]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        · have hM1 : M = 1 := by omega
          have hσ₂_zero : σ₂ = 0 := by
            dsimp only [σ₂]
            rw [← hB_sv 1]
            refine LinearMap.singularValues_of_finrank_le_right _ ?_
            rw [finrank_euclideanSpace_fin, hM1]
          simp only [↓reduceIte, hσ₂_zero]
          norm_num
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          have hx1 : x.1 ≠ 1 := by omega
          simp [hx1]
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hia : i.1 = a.1
      · have hib : i.1 ≠ b.1 := fun h ↦ hab (Fin.ext (hia.symm.trans h))
        simp [hib]
      · simp [hia]
  have hcol_V : colGramNorm v n = D.V * Matrix.diagonal ![σ₁ ^ 2, σ₂ ^ 2] * D.Vᵀ := by
    rw [colGramNorm_def]
    change Bᵀ * B = _
    conv_lhs => rw [hD.2.2.2.2, Matrix.FullSVD.eval_def]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      D.V * (D.sigmaMatrixᵀ * D.Uᵀ) * (D.U * D.sigmaMatrix * D.Vᵀ)
          = D.V * D.sigmaMatrixᵀ * (D.Uᵀ * D.U) * D.sigmaMatrix * D.Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = D.V * (D.sigmaMatrixᵀ * D.sigmaMatrix) * D.Vᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.V * Matrix.diagonal ![σ₁ ^ 2, σ₂ ^ 2] * D.Vᵀ := by rw [hdiag]
  have hdet_sq : D.V.det ^ 2 = 1 := by
    calc
      D.V.det ^ 2 = D.Vᵀ.det * D.V.det := by rw [Matrix.det_transpose, sq]
      _ = (D.Vᵀ * D.V).det := (Matrix.det_mul D.Vᵀ D.V).symm
      _ = 1 := by rw [hVtV, Matrix.det_one]
  have hdet_cases : D.V.det = 1 ∨ D.V.det = -1 := sq_eq_one_iff.mp hdet_sq
  let sgn : ℝ := if D.V.det = 1 then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_cases : sgn = 1 ∨ sgn = -1 := sq_eq_one_iff.mp hsgn_sq
  let W : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then D.V i 0 else sgn * D.V i 1
  have hW_colGram : W * Matrix.diagonal ![σ₁ ^ 2, σ₂ ^ 2] * Wᵀ = colGramNorm v n := by
    rw [hcol_V]
    rcases hsgn_cases with hs | hs <;> ext i j <;>
      fin_cases i <;> fin_cases j <;>
      simp [W, hs, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two]
  have hWtW00 : W 0 0 ^ 2 + W 1 0 ^ 2 = 1 := by
    have h00 := congrFun (congrFun hVtV 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
      Fin.sum_univ_two] at h00
    simpa [W, sq] using h00
  have hWtW11 : W 0 1 ^ 2 + W 1 1 ^ 2 = 1 := by
    have h11 := congrFun (congrFun hVtV 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
      Fin.sum_univ_two] at h11
    calc
      W 0 1 ^ 2 + W 1 1 ^ 2 = sgn ^ 2 * (D.V 0 1 ^ 2 + D.V 1 1 ^ 2) := by
        simp [W]; ring
      _ = 1 := by rw [hsgn_sq, one_mul]; simpa [sq] using h11
  have hW_det : W 0 0 * W 1 1 - W 0 1 * W 1 0 = 1 := by
    have hdetV : D.V 0 0 * D.V 1 1 - D.V 0 1 * D.V 1 0 = D.V.det := (Matrix.det_fin_two D.V).symm
    rcases hdet_cases with h1 | hm1
    · have hs : sgn = 1 := by simp [sgn, h1]
      simp only [W, Matrix.of_apply, hs, Fin.isValue]
      simp only [↓reduceIte, one_ne_zero, one_mul]
      linarith
    · have hs : sgn = -1 := by simp [sgn, hm1]; norm_num
      simp only [W, Matrix.of_apply, hs, Fin.isValue]
      simp only [↓reduceIte, one_ne_zero, neg_mul, one_mul]
      linarith
  have hsq_id : (W 0 0 - W 1 1) ^ 2 + (W 0 1 + W 1 0) ^ 2 = 0 := by linarith
  have hW11 : W 1 1 = W 0 0 := by nlinarith [sq_nonneg (W 0 0 - W 1 1), sq_nonneg (W 0 1 + W 1 0)]
  have hW01 : W 0 1 = -W 1 0 := by nlinarith [sq_nonneg (W 0 0 - W 1 1), sq_nonneg (W 0 1 + W 1 0)]
  set α₀ := Real.arctan2 (W 1 0) (W 0 0)
  have hcos₀ : Real.cos α₀ = W 0 0 := by
    have h := Real.norm_mul_cos_arctan2 (W 1 0) (W 0 0)
    rwa [hWtW00, Real.sqrt_one, one_mul] at h
  have hsin₀ : Real.sin α₀ = W 1 0 := by
    have h := Real.norm_mul_sin_arctan2 (W 1 0) (W 0 0)
    rwa [hWtW00, Real.sqrt_one, one_mul] at h
  have hα₀_mem : α₀ ∈ Set.Ioc (-Real.pi) Real.pi := Real.arctan2_mem_Ioc (W 1 0) (W 0 0)
  have hsv_neg : ∀ {α : ℝ}, Real.cos α = -W 0 0 → Real.sin α = -W 1 0 →
      colGramNorm v n = svdGramMatrix σ₁ σ₂ α := by
    intro α hc hs
    rw [← hW_colGram, svdGramMatrix_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two, hc, hs, hW11, hW01]
  have hsv_pos : ∀ {α : ℝ}, Real.cos α = W 0 0 → Real.sin α = W 1 0 →
      colGramNorm v n = svdGramMatrix σ₁ σ₂ α := by
    intro α hc hs
    rw [← hW_colGram, svdGramMatrix_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two, hc, hs, hW11, hW01]
  by_cases h0 : 0 ≤ α₀
  · by_cases hlt : α₀ < Real.pi
    · exact ⟨α₀, ⟨h0, hlt⟩, hsv_pos hcos₀ hsin₀⟩
    · have hpi : α₀ = Real.pi := le_antisymm hα₀_mem.2 (not_lt.mp hlt)
      refine ⟨0, ⟨le_rfl, Real.pi_pos⟩, hsv_neg ?_ ?_⟩
      · rw [← hcos₀, hpi, Real.cos_pi, Real.cos_zero]; norm_num
      · rw [← hsin₀, hpi, Real.sin_pi, Real.sin_zero, neg_zero]
  · push Not at h0
    refine ⟨α₀ + Real.pi, ⟨by linarith [hα₀_mem.1], by linarith⟩, hsv_neg ?_ ?_⟩
    · rw [Real.cos_add_pi, hcos₀]
    · rw [Real.sin_add_pi, hsin₀]

/-- **Proposition 2 on `colGramNorm v n`**: for `v ≠ 0`, `colGramNorm v n` satisfies the
spherical coordinate equations of `svdGramMatrix_hemisphere_coords` with the actual leading
singular values `(σ₁, σ₂)` of `normalizedTriangle v n` and `normalizedTriangle v n * helmertMatrix`,
and some rotation angle `α ∈ [0, π)`. -/
theorem colGramNorm_hemisphere_coords {M : ℕ} {v : EuclideanSpace ℝ (Fin M)}
    (hv : v ≠ 0) (n : EuclideanSpace ℝ (Fin M)) :
    let σ₁ := (Matrix.toEuclideanLin (normalizedTriangle v n)).singularValues 0
    let σ₂ := (Matrix.toEuclideanLin (normalizedTriangle v n)).singularValues 1
    ∃ α ∈ Set.Ico 0 Real.pi,
      colGramNorm v n 0 0 - colGramNorm v n 1 1 =
          Real.cos (hemisphereLatitude σ₁ σ₂) * Real.cos (hemisphereLongitude α) ∧
        2 * colGramNorm v n 0 1 =
          Real.cos (hemisphereLatitude σ₁ σ₂) * Real.sin (hemisphereLongitude α) ∧
        2 * Real.sqrt (colGramNorm v n).det = Real.sin (hemisphereLatitude σ₁ σ₂) := by
  intro σ₁ σ₂
  obtain ⟨hσ₂, hσ, hnorm⟩ := normalizedTriangle_leading_singularValues_sq_sum hv n
  obtain ⟨α, hα, hG⟩ := exists_svdGramMatrix_eq_colGramNorm hv n
  refine ⟨α, hα, ?_⟩
  rw [hG]
  exact svdGramMatrix_hemisphere_coords hσ₂ hσ hnorm

/-- Hemisphere height `σ₁ * σ₂` of the actual leading singular values of `normalizedTriangle v n`
equals `√(colGramNorm v n).det` whenever `v ≠ 0`. -/
theorem hemisphereHeight_singularValues_eq {M : ℕ} {v : EuclideanSpace ℝ (Fin M)}
    (hv : v ≠ 0) (n : EuclideanSpace ℝ (Fin M)) :
    let σ₁ := (Matrix.toEuclideanLin (normalizedTriangle v n)).singularValues 0
    let σ₂ := (Matrix.toEuclideanLin (normalizedTriangle v n)).singularValues 1
    hemisphereHeight σ₁ σ₂ = Real.sqrt (colGramNorm v n).det := by
  intro σ₁ σ₂
  obtain ⟨hσ₂, hσ, _⟩ := normalizedTriangle_leading_singularValues_sq_sum hv n
  obtain ⟨α, _, hG⟩ := exists_svdGramMatrix_eq_colGramNorm hv n
  rw [hG, svdGramMatrix_det, Real.sqrt_sq (mul_nonneg (hσ₂.trans hσ) hσ₂), hemisphereHeight_def]

/-- Hemisphere latitude `arcsin (2 * σ₁ * σ₂)` of the actual leading singular values of
`normalizedTriangle v n` equals `arcsin (2 * √(colGramNorm v n).det)` whenever `v ≠ 0`. -/
theorem hemisphereLatitude_singularValues_eq {M : ℕ} {v : EuclideanSpace ℝ (Fin M)}
    (hv : v ≠ 0) (n : EuclideanSpace ℝ (Fin M)) :
    let σ₁ := (Matrix.toEuclideanLin (normalizedTriangle v n)).singularValues 0
    let σ₂ := (Matrix.toEuclideanLin (normalizedTriangle v n)).singularValues 1
    hemisphereLatitude σ₁ σ₂ = Real.arcsin (2 * Real.sqrt (colGramNorm v n).det) := by
  intro σ₁ σ₂
  have hh := hemisphereHeight_singularValues_eq hv n
  dsimp only [hemisphereHeight] at hh
  rw [hemisphereLatitude_def, mul_assoc, hh]

end CanonicalSVDBridge

end Papers.arxiv_2608_01412
