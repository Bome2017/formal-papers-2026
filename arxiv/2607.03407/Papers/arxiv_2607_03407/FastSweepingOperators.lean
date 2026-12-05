module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Valyou, Jeremy Brandman, Sanghyun
   Lee, "Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton-Jacobi
   approach", arXiv:2607.03407 (v1), https://arxiv.org/abs/2607.03407v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

/-!
# Lax–Friedrichs Fast Sweeping Grid Coordinates and Interior Update Operators

Formalization of the uniform 2D rectangular grid coordinates, Lax–Friedrichs numerical viscosity
normalization coefficient, interior node indexing, pointwise and grid-point Lax–Friedrichs
interior finite-difference update operators, constant-shift equivariance, constant and affine
exactness, monotonicity, and $L^\infty$-nonexpansiveness from Jonathan Valyou, Jeremy Brandman,
and Sanghyun Lee, *Optimal mean-time path planning for unmanned underwater vehicles: a
Hamilton–Jacobi approach* (`arXiv:2607.03407v1`,
`SpringerJournal/revision_v1_nocolor_nocomments.tex`).
All declarations depend only on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_03407.gridNode`, `Papers.arxiv_2607_03407.gridNode_def`,
  `Papers.arxiv_2607_03407.gridNode_apply_zero`,
  `Papers.arxiv_2607_03407.gridNode_apply_one`,
  `Papers.arxiv_2607_03407.gridNode_zero_zero`,
  `Papers.arxiv_2607_03407.lfCoeff`, `Papers.arxiv_2607_03407.lfCoeff_def`,
  `Papers.arxiv_2607_03407.lfCoeff_apply`, `Papers.arxiv_2607_03407.lfCoeff_pos`,
  `Papers.arxiv_2607_03407.lfCoeff_mul_weights`: uniform 2D rectangular grid coordinates and
  Lax–Friedrichs numerical viscosity normalization coefficient.
* `Papers.arxiv_2607_03407.interiorIdx`, `Papers.arxiv_2607_03407.interiorIdx_def`,
  `Papers.arxiv_2607_03407.interiorIdx_val`,
  `Papers.arxiv_2607_03407.lfInteriorUpdate`,
  `Papers.arxiv_2607_03407.lfInteriorUpdate_def`,
  `Papers.arxiv_2607_03407.lfInteriorUpdate_apply`,
  `Papers.arxiv_2607_03407.lfInteriorNodeUpdate`,
  `Papers.arxiv_2607_03407.lfInteriorNodeUpdate_def`,
  `Papers.arxiv_2607_03407.lfInteriorNodeUpdate_apply`,
  `Papers.arxiv_2607_03407.lfInteriorUpdate_add_const`,
  `Papers.arxiv_2607_03407.lfInteriorUpdate_const`,
  `Papers.arxiv_2607_03407.lfInteriorUpdate_affine`,
  `Papers.arxiv_2607_03407.lfInteriorUpdate_affine_exact`,
  `Papers.arxiv_2607_03407.lfInteriorNodeUpdate_affine_exact`,
  `Papers.arxiv_2607_03407.lfInteriorUpdate_monotone`,
  `Papers.arxiv_2607_03407.lfInteriorUpdate_nonexpansive`: interior Lax–Friedrichs stencil,
  shift equivariance, constant/affine exactness, monotonicity, and $L^\infty$ nonexpansiveness
  under coordinatewise CFL Lipschitz conditions.

## Source correspondence

Anchored to the Lax–Friedrichs fast sweeping discretization in
`SpringerJournal/revision_v1_nocolor_nocomments.tex`
(`arXiv:2607.03407v1`):

* Uniform 2D rectangular grid: `Papers.arxiv_2607_03407.gridNode`.
* Interior Lax–Friedrichs stencil:
  `Papers.arxiv_2607_03407.lfCoeff`, `Papers.arxiv_2607_03407.lfCoeff_pos`,
  `Papers.arxiv_2607_03407.interiorIdx`, `Papers.arxiv_2607_03407.lfInteriorUpdate`,
  `Papers.arxiv_2607_03407.lfInteriorNodeUpdate`,
  `Papers.arxiv_2607_03407.lfInteriorUpdate_monotone`,
  `Papers.arxiv_2607_03407.lfInteriorUpdate_nonexpansive`,
  `Papers.arxiv_2607_03407.lfInteriorUpdate_const`,
  `Papers.arxiv_2607_03407.lfInteriorUpdate_affine_exact`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_03407

/-! ### 1. Uniform 2D Rectangular Grid Nodes and Lax–Friedrichs Coefficient -/

/-- Uniform 2D rectangular grid node `x₀ + (j₁ * dx₁, j₂ * dx₂)` indexed by
`Fin (m₁ + 2) × Fin (m₂ + 2)`. -/
noncomputable def gridNode {m₁ m₂ : ℕ} (x₀ : EuclideanSpace ℝ (Fin 2)) (dx₁ dx₂ : ℝ)
    (j₁ : Fin (m₁ + 2)) (j₂ : Fin (m₂ + 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x₀ 0 + (j₁.1 : ℝ) * dx₁, x₀ 1 + (j₂.1 : ℝ) * dx₂]

/-- Definitional unfolding of `Papers.arxiv_2607_03407.gridNode`. -/
lemma gridNode_def {m₁ m₂ : ℕ} (x₀ : EuclideanSpace ℝ (Fin 2)) (dx₁ dx₂ : ℝ)
    (j₁ : Fin (m₁ + 2)) (j₂ : Fin (m₂ + 2)) :
    gridNode x₀ dx₁ dx₂ j₁ j₂ =
      WithLp.toLp 2 ![x₀ 0 + (j₁.1 : ℝ) * dx₁, x₀ 1 + (j₂.1 : ℝ) * dx₂] := by rfl

/-- First coordinate of `Papers.arxiv_2607_03407.gridNode`. -/
@[simp, grind =]
lemma gridNode_apply_zero {m₁ m₂ : ℕ} (x₀ : EuclideanSpace ℝ (Fin 2)) (dx₁ dx₂ : ℝ)
    (j₁ : Fin (m₁ + 2)) (j₂ : Fin (m₂ + 2)) :
    gridNode x₀ dx₁ dx₂ j₁ j₂ 0 = x₀ 0 + (j₁.1 : ℝ) * dx₁ := by rfl

/-- Second coordinate of `Papers.arxiv_2607_03407.gridNode`. -/
@[simp, grind =]
lemma gridNode_apply_one {m₁ m₂ : ℕ} (x₀ : EuclideanSpace ℝ (Fin 2)) (dx₁ dx₂ : ℝ)
    (j₁ : Fin (m₁ + 2)) (j₂ : Fin (m₂ + 2)) :
    gridNode x₀ dx₁ dx₂ j₁ j₂ 1 = x₀ 1 + (j₂.1 : ℝ) * dx₂ := by rfl

/-- Origin grid node `(0, 0)` evaluates to `x₀`. -/
@[simp]
lemma gridNode_zero_zero {m₁ m₂ : ℕ} (x₀ : EuclideanSpace ℝ (Fin 2)) (dx₁ dx₂ : ℝ) :
    gridNode x₀ dx₁ dx₂ (0 : Fin (m₁ + 2)) (0 : Fin (m₂ + 2)) = x₀ := by
  ext k; fin_cases k <;> simp

/-- Lax–Friedrichs step normalization coefficient `(eta₁ / dx₁ + eta₂ / dx₂)⁻¹`. -/
noncomputable def lfCoeff (dx₁ dx₂ eta₁ eta₂ : ℝ) : ℝ :=
  (eta₁ / dx₁ + eta₂ / dx₂)⁻¹

/-- Definitional unfolding of `Papers.arxiv_2607_03407.lfCoeff`. -/
lemma lfCoeff_def (dx₁ dx₂ eta₁ eta₂ : ℝ) :
    lfCoeff dx₁ dx₂ eta₁ eta₂ = (eta₁ / dx₁ + eta₂ / dx₂)⁻¹ := by rfl

/-- Evaluation formula for `Papers.arxiv_2607_03407.lfCoeff`. -/
@[simp, grind =]
lemma lfCoeff_apply (dx₁ dx₂ eta₁ eta₂ : ℝ) :
    lfCoeff dx₁ dx₂ eta₁ eta₂ = (eta₁ / dx₁ + eta₂ / dx₂)⁻¹ := by rfl

/-- Positivity of `Papers.arxiv_2607_03407.lfCoeff` for positive step sizes and viscosity
parameters. -/
theorem lfCoeff_pos {dx₁ dx₂ eta₁ eta₂ : ℝ} (hdx₁ : 0 < dx₁) (hdx₂ : 0 < dx₂)
    (heta₁ : 0 < eta₁) (heta₂ : 0 < eta₂) : 0 < lfCoeff dx₁ dx₂ eta₁ eta₂ := by
  rw [lfCoeff_apply]; positivity

/-- Reciprocal cancellation identity for `Papers.arxiv_2607_03407.lfCoeff` when the combined
viscosity weight `eta₁ / dx₁ + eta₂ / dx₂` is nonzero. -/
theorem lfCoeff_mul_weights {dx₁ dx₂ eta₁ eta₂ : ℝ} (hsum : eta₁ / dx₁ + eta₂ / dx₂ ≠ 0) :
    lfCoeff dx₁ dx₂ eta₁ eta₂ * (eta₁ / dx₁ + eta₂ / dx₂) = 1 := by
  rw [lfCoeff_apply, inv_mul_cancel₀ hsum]

/-! ### 2. Interior Lax–Friedrichs Update Operator and Stability Theorems -/

/-- Embeds an interior coordinate index `j : Fin m` into `Fin (m + 2)` via `1 + j.1`. -/
def interiorIdx {m : ℕ} (j : Fin m) : Fin (m + 2) :=
  ⟨1 + j.1, by omega⟩

/-- Definitional unfolding of `Papers.arxiv_2607_03407.interiorIdx`. -/
lemma interiorIdx_def {m : ℕ} (j : Fin m) :
    interiorIdx j = ⟨1 + j.1, by omega⟩ := by rfl

/-- Underlying natural-number index of `Papers.arxiv_2607_03407.interiorIdx`. -/
@[simp, grind =]
lemma interiorIdx_val {m : ℕ} (j : Fin m) : (interiorIdx j).1 = 1 + j.1 := by rfl

/-- Pointwise Lax–Friedrichs interior finite-difference update for spatial steps `dx₁`, `dx₂`,
numerical viscosities `eta₁`, `eta₂`, right-hand side `R_val`, Hamiltonian `H`, and cardinal
neighbor values `uE`, `uW`, `uN`, `uS`. -/
noncomputable def lfInteriorUpdate (dx₁ dx₂ eta₁ eta₂ R_val : ℝ)
    (H : ℝ → ℝ → ℝ) (uE uW uN uS : ℝ) : ℝ :=
  lfCoeff dx₁ dx₂ eta₁ eta₂ *
    (R_val - H ((uE - uW) / (2 * dx₁)) ((uN - uS) / (2 * dx₂)) +
      eta₁ * ((uE + uW) / (2 * dx₁)) + eta₂ * ((uN + uS) / (2 * dx₂)))

/-- Definitional unfolding of `Papers.arxiv_2607_03407.lfInteriorUpdate` in terms of
`Papers.arxiv_2607_03407.lfCoeff`. -/
lemma lfInteriorUpdate_def (dx₁ dx₂ eta₁ eta₂ R_val : ℝ) (H : ℝ → ℝ → ℝ)
    (uE uW uN uS : ℝ) :
    lfInteriorUpdate dx₁ dx₂ eta₁ eta₂ R_val H uE uW uN uS =
      lfCoeff dx₁ dx₂ eta₁ eta₂ *
        (R_val - H ((uE - uW) / (2 * dx₁)) ((uN - uS) / (2 * dx₂)) +
          eta₁ * ((uE + uW) / (2 * dx₁)) + eta₂ * ((uN + uS) / (2 * dx₂))) := by rfl

/-- Expanded formula for `Papers.arxiv_2607_03407.lfInteriorUpdate`. -/
@[simp, grind =]
lemma lfInteriorUpdate_apply (dx₁ dx₂ eta₁ eta₂ R_val : ℝ) (H : ℝ → ℝ → ℝ)
    (uE uW uN uS : ℝ) :
    lfInteriorUpdate dx₁ dx₂ eta₁ eta₂ R_val H uE uW uN uS =
      (eta₁ / dx₁ + eta₂ / dx₂)⁻¹ *
        (R_val - H ((uE - uW) / (2 * dx₁)) ((uN - uS) / (2 * dx₂)) +
          eta₁ * ((uE + uW) / (2 * dx₁)) + eta₂ * ((uN + uS) / (2 * dx₂))) := by rfl

/-- Grid-point wrapper applying `Papers.arxiv_2607_03407.lfInteriorUpdate` to an interior node
`(1 + j₁.1, 1 + j₂.1)` of `u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ`. -/
noncomputable def lfInteriorNodeUpdate {m₁ m₂ : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin 2)) (dx₁ dx₂ eta₁ eta₂ : ℝ)
    (R : EuclideanSpace ℝ (Fin 2) → ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) (j₁ : Fin m₁) (j₂ : Fin m₂) : ℝ :=
  let x := gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂)
  lfInteriorUpdate dx₁ dx₂ eta₁ eta₂ (R x) (H x)
    (u ⟨j₁.1 + 2, by omega⟩ (interiorIdx j₂))
    (u ⟨j₁.1, by omega⟩ (interiorIdx j₂))
    (u (interiorIdx j₁) ⟨j₂.1 + 2, by omega⟩)
    (u (interiorIdx j₁) ⟨j₂.1, by omega⟩)

/-- Definitional unfolding of `Papers.arxiv_2607_03407.lfInteriorNodeUpdate`. -/
lemma lfInteriorNodeUpdate_def {m₁ m₂ : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin 2)) (dx₁ dx₂ eta₁ eta₂ : ℝ)
    (R : EuclideanSpace ℝ (Fin 2) → ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) (j₁ : Fin m₁) (j₂ : Fin m₂) :
    lfInteriorNodeUpdate x₀ dx₁ dx₂ eta₁ eta₂ R H u j₁ j₂ =
      lfInteriorUpdate dx₁ dx₂ eta₁ eta₂
        (R (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂)))
        (H (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂)))
        (u ⟨j₁.1 + 2, by omega⟩ (interiorIdx j₂))
        (u ⟨j₁.1, by omega⟩ (interiorIdx j₂))
        (u (interiorIdx j₁) ⟨j₂.1 + 2, by omega⟩)
        (u (interiorIdx j₁) ⟨j₂.1, by omega⟩) := by rfl

/-- Evaluation formula for `Papers.arxiv_2607_03407.lfInteriorNodeUpdate`. -/
@[simp, grind =]
lemma lfInteriorNodeUpdate_apply {m₁ m₂ : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin 2)) (dx₁ dx₂ eta₁ eta₂ : ℝ)
    (R : EuclideanSpace ℝ (Fin 2) → ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ) (j₁ : Fin m₁) (j₂ : Fin m₂) :
    lfInteriorNodeUpdate x₀ dx₁ dx₂ eta₁ eta₂ R H u j₁ j₂ =
      lfInteriorUpdate dx₁ dx₂ eta₁ eta₂
        (R (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂)))
        (H (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂)))
        (u ⟨j₁.1 + 2, by omega⟩ (interiorIdx j₂))
        (u ⟨j₁.1, by omega⟩ (interiorIdx j₂))
        (u (interiorIdx j₁) ⟨j₂.1 + 2, by omega⟩)
        (u (interiorIdx j₁) ⟨j₂.1, by omega⟩) := by rfl

private lemma lfCoeff_mul_add_linear {dx₁ dx₂ eta₁ eta₂ c₀ u₀ : ℝ}
    (hsum : eta₁ / dx₁ + eta₂ / dx₂ ≠ 0) :
    lfCoeff dx₁ dx₂ eta₁ eta₂ * (c₀ + (eta₁ / dx₁ + eta₂ / dx₂) * u₀) =
      lfCoeff dx₁ dx₂ eta₁ eta₂ * c₀ + u₀ := by
  rw [mul_add, ← mul_assoc, lfCoeff_mul_weights hsum, one_mul]

/-- Constant-shift equivariance of `Papers.arxiv_2607_03407.lfInteriorUpdate` whenever
`dx₁ ≠ 0`, `dx₂ ≠ 0`, and `eta₁ / dx₁ + eta₂ / dx₂ ≠ 0`. -/
theorem lfInteriorUpdate_add_const {dx₁ dx₂ eta₁ eta₂ R_val : ℝ}
    (hdx₁ : dx₁ ≠ 0) (hdx₂ : dx₂ ≠ 0) (hsum : eta₁ / dx₁ + eta₂ / dx₂ ≠ 0)
    (H : ℝ → ℝ → ℝ) (uE uW uN uS a : ℝ) :
    lfInteriorUpdate dx₁ dx₂ eta₁ eta₂ R_val H (uE + a) (uW + a) (uN + a) (uS + a) =
      lfInteriorUpdate dx₁ dx₂ eta₁ eta₂ R_val H uE uW uN uS + a := by
  rw [lfInteriorUpdate_def, lfInteriorUpdate_def]
  have hd1 : (uE + a - (uW + a)) / (2 * dx₁) = (uE - uW) / (2 * dx₁) := by ring
  have hd2 : (uN + a - (uS + a)) / (2 * dx₂) = (uN - uS) / (2 * dx₂) := by ring
  have hlin :
      R_val - H ((uE - uW) / (2 * dx₁)) ((uN - uS) / (2 * dx₂)) +
          eta₁ * ((uE + a + (uW + a)) / (2 * dx₁)) +
          eta₂ * ((uN + a + (uS + a)) / (2 * dx₂)) =
        (R_val - H ((uE - uW) / (2 * dx₁)) ((uN - uS) / (2 * dx₂)) +
          eta₁ * ((uE + uW) / (2 * dx₁)) + eta₂ * ((uN + uS) / (2 * dx₂))) +
          (eta₁ / dx₁ + eta₂ / dx₂) * a := by
    field_simp [hdx₁, hdx₂]; ring
  rw [hd1, hd2, hlin, lfCoeff_mul_add_linear hsum]

/-- Exact evaluation of `Papers.arxiv_2607_03407.lfInteriorUpdate` on a constant stencil
`(a, a, a, a)` whenever `dx₁ ≠ 0`, `dx₂ ≠ 0`, and `eta₁ / dx₁ + eta₂ / dx₂ ≠ 0`. -/
theorem lfInteriorUpdate_const {dx₁ dx₂ eta₁ eta₂ R_val : ℝ}
    (hdx₁ : dx₁ ≠ 0) (hdx₂ : dx₂ ≠ 0) (hsum : eta₁ / dx₁ + eta₂ / dx₂ ≠ 0)
    (H : ℝ → ℝ → ℝ) (a : ℝ) :
    lfInteriorUpdate dx₁ dx₂ eta₁ eta₂ R_val H a a a a =
      lfCoeff dx₁ dx₂ eta₁ eta₂ * (R_val - H 0 0) + a := by
  rw [lfInteriorUpdate_def]
  have hd1 : (a - a) / (2 * dx₁) = 0 := by ring
  have hd2 : (a - a) / (2 * dx₂) = 0 := by ring
  have hlin :
      R_val - H 0 0 + eta₁ * ((a + a) / (2 * dx₁)) + eta₂ * ((a + a) / (2 * dx₂)) =
        (R_val - H 0 0) + (eta₁ / dx₁ + eta₂ / dx₂) * a := by
    field_simp [hdx₁, hdx₂]; ring
  rw [hd1, hd2, hlin, lfCoeff_mul_add_linear hsum]

/-- Residual identity of `Papers.arxiv_2607_03407.lfInteriorUpdate` on an affine function
`a * x₁ + b * x₂ + d` whenever `dx₁ ≠ 0`, `dx₂ ≠ 0`, and `eta₁ / dx₁ + eta₂ / dx₂ ≠ 0`. -/
theorem lfInteriorUpdate_affine {dx₁ dx₂ eta₁ eta₂ R_val : ℝ}
    (hdx₁ : dx₁ ≠ 0) (hdx₂ : dx₂ ≠ 0) (hsum : eta₁ / dx₁ + eta₂ / dx₂ ≠ 0)
    (H : ℝ → ℝ → ℝ) (a b d x₁ x₂ : ℝ) :
    lfInteriorUpdate dx₁ dx₂ eta₁ eta₂ R_val H
        (a * (x₁ + dx₁) + b * x₂ + d) (a * (x₁ - dx₁) + b * x₂ + d)
        (a * x₁ + b * (x₂ + dx₂) + d) (a * x₁ + b * (x₂ - dx₂) + d) =
      lfCoeff dx₁ dx₂ eta₁ eta₂ * (R_val - H a b) + (a * x₁ + b * x₂ + d) := by
  rw [lfInteriorUpdate_def]
  have hd1 :
      ((a * (x₁ + dx₁) + b * x₂ + d) - (a * (x₁ - dx₁) + b * x₂ + d)) / (2 * dx₁) = a := by
    field_simp [hdx₁]; ring
  have hd2 :
      ((a * x₁ + b * (x₂ + dx₂) + d) - (a * x₁ + b * (x₂ - dx₂) + d)) / (2 * dx₂) = b := by
    field_simp [hdx₂]; ring
  have hlin :
      R_val - H a b +
          eta₁ * (((a * (x₁ + dx₁) + b * x₂ + d) + (a * (x₁ - dx₁) + b * x₂ + d)) /
            (2 * dx₁)) +
          eta₂ * (((a * x₁ + b * (x₂ + dx₂) + d) + (a * x₁ + b * (x₂ - dx₂) + d)) /
            (2 * dx₂)) =
        (R_val - H a b) + (eta₁ / dx₁ + eta₂ / dx₂) * (a * x₁ + b * x₂ + d) := by
    field_simp [hdx₁, hdx₂]; ring
  rw [hd1, hd2, hlin, lfCoeff_mul_add_linear hsum]

/-- Exact consistency of `Papers.arxiv_2607_03407.lfInteriorUpdate` on an affine solution
`a * x₁ + b * x₂ + d` satisfying `H a b = R_val` when `dx₁ ≠ 0`, `dx₂ ≠ 0`, and
`eta₁ / dx₁ + eta₂ / dx₂ ≠ 0`. -/
theorem lfInteriorUpdate_affine_exact {dx₁ dx₂ eta₁ eta₂ R_val : ℝ}
    (hdx₁ : dx₁ ≠ 0) (hdx₂ : dx₂ ≠ 0) (hsum : eta₁ / dx₁ + eta₂ / dx₂ ≠ 0)
    (H : ℝ → ℝ → ℝ) {a b d x₁ x₂ : ℝ} (hPDE : H a b = R_val) :
    lfInteriorUpdate dx₁ dx₂ eta₁ eta₂ R_val H
        (a * (x₁ + dx₁) + b * x₂ + d) (a * (x₁ - dx₁) + b * x₂ + d)
        (a * x₁ + b * (x₂ + dx₂) + d) (a * x₁ + b * (x₂ - dx₂) + d) =
      a * x₁ + b * x₂ + d := by
  rw [lfInteriorUpdate_affine hdx₁ hdx₂ hsum H a b d x₁ x₂, hPDE]; ring

/-- Exact consistency of `Papers.arxiv_2607_03407.lfInteriorNodeUpdate` on an affine grid
function `x ↦ a * x 0 + b * x 1 + d` satisfying `H x a b = R x` at the interior node. -/
theorem lfInteriorNodeUpdate_affine_exact {m₁ m₂ : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {dx₁ dx₂ eta₁ eta₂ : ℝ}
    (hdx₁ : dx₁ ≠ 0) (hdx₂ : dx₂ ≠ 0) (hsum : eta₁ / dx₁ + eta₂ / dx₂ ≠ 0)
    (R : EuclideanSpace ℝ (Fin 2) → ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    {a b d : ℝ} {u : Matrix (Fin (m₁ + 2)) (Fin (m₂ + 2)) ℝ}
    (hu : ∀ i₁ i₂,
      u i₁ i₂ = a * gridNode x₀ dx₁ dx₂ i₁ i₂ 0 + b * gridNode x₀ dx₁ dx₂ i₁ i₂ 1 + d)
    (j₁ : Fin m₁) (j₂ : Fin m₂)
    (hPDE : H (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂)) a b =
      R (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂))) :
    lfInteriorNodeUpdate x₀ dx₁ dx₂ eta₁ eta₂ R H u j₁ j₂ =
      u (interiorIdx j₁) (interiorIdx j₂) := by
  rw [lfInteriorNodeUpdate_def]
  have hE : u ⟨j₁.1 + 2, by omega⟩ (interiorIdx j₂) =
      a * (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂) 0 + dx₁) +
        b * gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂) 1 + d := by
    rw [hu]
    simp only [gridNode_apply_zero, gridNode_apply_one, interiorIdx_val, Nat.cast_add]; ring
  have hW : u ⟨j₁.1, by omega⟩ (interiorIdx j₂) =
      a * (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂) 0 - dx₁) +
        b * gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂) 1 + d := by
    rw [hu]
    simp only [gridNode_apply_zero, gridNode_apply_one, interiorIdx_val, Nat.cast_add]; ring
  have hN : u (interiorIdx j₁) ⟨j₂.1 + 2, by omega⟩ =
      a * gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂) 0 +
        b * (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂) 1 + dx₂) + d := by
    rw [hu]
    simp only [gridNode_apply_zero, gridNode_apply_one, interiorIdx_val, Nat.cast_add]; ring
  have hS : u (interiorIdx j₁) ⟨j₂.1, by omega⟩ =
      a * gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂) 0 +
        b * (gridNode x₀ dx₁ dx₂ (interiorIdx j₁) (interiorIdx j₂) 1 - dx₂) + d := by
    rw [hu]
    simp only [gridNode_apply_zero, gridNode_apply_one, interiorIdx_val, Nat.cast_add]; ring
  rw [hE, hW, hN, hS, lfInteriorUpdate_affine_exact hdx₁ hdx₂ hsum _ hPDE, hu]

private lemma lip_diff_le_avg_diff {f : ℝ → ℝ} {η dx u v u' v' : ℝ}
    (hdx : 0 < dx) (hη : 0 ≤ η) (hLip : ∀ p p', |f p' - f p| ≤ η * |p' - p|)
    (hu : u ≤ u') (hv : v ≤ v') :
    f ((u' - v') / (2 * dx)) - f ((u - v) / (2 * dx)) ≤
      η * ((u' + v') / (2 * dx) - (u + v) / (2 * dx)) := by
  have h1 : f ((u' - v') / (2 * dx)) - f ((u - v) / (2 * dx)) ≤
      |f ((u' - v') / (2 * dx)) - f ((u - v) / (2 * dx))| := le_abs_self _
  have h2 := hLip ((u - v) / (2 * dx)) ((u' - v') / (2 * dx))
  have hdiv :
      (u' - v') / (2 * dx) - (u - v) / (2 * dx) = ((u' - u) - (v' - v)) / (2 * dx) := by ring
  have h2dx : 0 < 2 * dx := mul_pos two_pos hdx
  have h3 : |(u' - v') / (2 * dx) - (u - v) / (2 * dx)| ≤
      (u' + v') / (2 * dx) - (u + v) / (2 * dx) := by
    rw [hdiv, abs_div, abs_of_pos h2dx]
    have htri : |(u' - u) - (v' - v)| ≤ (u' - u) + (v' - v) := by
      have ha : 0 ≤ u' - u := sub_nonneg.mpr hu
      have hb : 0 ≤ v' - v := sub_nonneg.mpr hv
      calc
        |(u' - u) - (v' - v)| ≤ |u' - u| + |v' - v| := abs_sub _ _
        _ = (u' - u) + (v' - v) := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
    have havg : ((u' - u) + (v' - v)) / (2 * dx) =
        (u' + v') / (2 * dx) - (u + v) / (2 * dx) := by ring
    exact havg ▸ div_le_div_of_nonneg_right htri h2dx.le
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hη))

/-- Monotonicity of `Papers.arxiv_2607_03407.lfInteriorUpdate` in all four neighbor arguments
`(uE, uW, uN, uS)` under positive steps/viscosities and the coordinatewise Lax–Friedrichs CFL
Lipschitz condition. -/
theorem lfInteriorUpdate_monotone {dx₁ dx₂ eta₁ eta₂ : ℝ} (R_val : ℝ)
    (hdx₁ : 0 < dx₁) (hdx₂ : 0 < dx₂) (heta₁ : 0 < eta₁) (heta₂ : 0 < eta₂)
    {H : ℝ → ℝ → ℝ}
    (hLip₁ : ∀ p₁ p₁' p₂, |H p₁' p₂ - H p₁ p₂| ≤ eta₁ * |p₁' - p₁|)
    (hLip₂ : ∀ p₁ p₂ p₂', |H p₁ p₂' - H p₁ p₂| ≤ eta₂ * |p₂' - p₂|)
    {uE uW uN uS vE vW vN vS : ℝ}
    (hE : uE ≤ vE) (hW : uW ≤ vW) (hN : uN ≤ vN) (hS : uS ≤ vS) :
    lfInteriorUpdate dx₁ dx₂ eta₁ eta₂ R_val H uE uW uN uS ≤
      lfInteriorUpdate dx₁ dx₂ eta₁ eta₂ R_val H vE vW vN vS := by
  have hc : 0 < lfCoeff dx₁ dx₂ eta₁ eta₂ := lfCoeff_pos hdx₁ hdx₂ heta₁ heta₂
  rw [lfInteriorUpdate_def, lfInteriorUpdate_def]
  apply mul_le_mul_of_nonneg_left _ hc.le
  have h_axis1 :
      H ((vE - vW) / (2 * dx₁)) ((uN - uS) / (2 * dx₂)) -
          H ((uE - uW) / (2 * dx₁)) ((uN - uS) / (2 * dx₂)) ≤
        eta₁ * ((vE + vW) / (2 * dx₁) - (uE + uW) / (2 * dx₁)) :=
    lip_diff_le_avg_diff hdx₁ heta₁.le (fun p p' ↦ hLip₁ p p' _) hE hW
  have h_axis2 :
      H ((vE - vW) / (2 * dx₁)) ((vN - vS) / (2 * dx₂)) -
          H ((vE - vW) / (2 * dx₁)) ((uN - uS) / (2 * dx₂)) ≤
        eta₂ * ((vN + vS) / (2 * dx₂) - (uN + uS) / (2 * dx₂)) :=
    lip_diff_le_avg_diff hdx₂ heta₂.le (fun p p' ↦ hLip₂ _ p p') hN hS
  linarith

/-- $L^\infty$-nonexpansiveness of `Papers.arxiv_2607_03407.lfInteriorUpdate` under positive
steps/viscosities and the coordinatewise Lax–Friedrichs CFL Lipschitz condition. -/
theorem lfInteriorUpdate_nonexpansive {dx₁ dx₂ eta₁ eta₂ : ℝ} (R_val : ℝ)
    (hdx₁ : 0 < dx₁) (hdx₂ : 0 < dx₂) (heta₁ : 0 < eta₁) (heta₂ : 0 < eta₂)
    {H : ℝ → ℝ → ℝ}
    (hLip₁ : ∀ p₁ p₁' p₂, |H p₁' p₂ - H p₁ p₂| ≤ eta₁ * |p₁' - p₁|)
    (hLip₂ : ∀ p₁ p₂ p₂', |H p₁ p₂' - H p₁ p₂| ≤ eta₂ * |p₂' - p₂|)
    (uE uW uN uS vE vW vN vS : ℝ) :
    |lfInteriorUpdate dx₁ dx₂ eta₁ eta₂ R_val H uE uW uN uS -
        lfInteriorUpdate dx₁ dx₂ eta₁ eta₂ R_val H vE vW vN vS| ≤
      max (max |uE - vE| |uW - vW|) (max |uN - vN| |uS - vS|) := by
  let M : ℝ := max (max |uE - vE| |uW - vW|) (max |uN - vN| |uS - vS|)
  have hsum : eta₁ / dx₁ + eta₂ / dx₂ ≠ 0 := by positivity
  have hE : |uE - vE| ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hW : |uW - vW| ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN : |uN - vN| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hS : |uS - vS| ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hUpper :
      lfInteriorUpdate dx₁ dx₂ eta₁ eta₂ R_val H uE uW uN uS ≤
        lfInteriorUpdate dx₁ dx₂ eta₁ eta₂ R_val H vE vW vN vS + M := by
    calc
      lfInteriorUpdate dx₁ dx₂ eta₁ eta₂ R_val H uE uW uN uS ≤
          lfInteriorUpdate dx₁ dx₂ eta₁ eta₂ R_val H
            (vE + M) (vW + M) (vN + M) (vS + M) :=
        lfInteriorUpdate_monotone R_val hdx₁ hdx₂ heta₁ heta₂ hLip₁ hLip₂
          (sub_le_iff_le_add'.mp (abs_le.mp hE).2)
          (sub_le_iff_le_add'.mp (abs_le.mp hW).2)
          (sub_le_iff_le_add'.mp (abs_le.mp hN).2)
          (sub_le_iff_le_add'.mp (abs_le.mp hS).2)
      _ = lfInteriorUpdate dx₁ dx₂ eta₁ eta₂ R_val H vE vW vN vS + M :=
        lfInteriorUpdate_add_const hdx₁.ne' hdx₂.ne' hsum H vE vW vN vS M
  have hLower :
      lfInteriorUpdate dx₁ dx₂ eta₁ eta₂ R_val H vE vW vN vS ≤
        lfInteriorUpdate dx₁ dx₂ eta₁ eta₂ R_val H uE uW uN uS + M := by
    calc
      lfInteriorUpdate dx₁ dx₂ eta₁ eta₂ R_val H vE vW vN vS ≤
          lfInteriorUpdate dx₁ dx₂ eta₁ eta₂ R_val H
            (uE + M) (uW + M) (uN + M) (uS + M) :=
        lfInteriorUpdate_monotone R_val hdx₁ hdx₂ heta₁ heta₂ hLip₁ hLip₂
          (sub_le_iff_le_add'.mp (abs_le.mp (by rwa [abs_sub_comm])).2)
          (sub_le_iff_le_add'.mp (abs_le.mp (by rwa [abs_sub_comm])).2)
          (sub_le_iff_le_add'.mp (abs_le.mp (by rwa [abs_sub_comm])).2)
          (sub_le_iff_le_add'.mp (abs_le.mp (by rwa [abs_sub_comm])).2)
      _ = lfInteriorUpdate dx₁ dx₂ eta₁ eta₂ R_val H uE uW uN uS + M :=
        lfInteriorUpdate_add_const hdx₁.ne' hdx₂.ne' hsum H uE uW uN uS M
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end Papers.arxiv_2607_03407
