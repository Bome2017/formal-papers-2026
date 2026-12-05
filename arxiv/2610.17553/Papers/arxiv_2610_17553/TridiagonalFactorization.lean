module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Cai, César Herrera, "Efficient
   Shallow Ritz Method: 1D Semi-Linear Diffusion-Reaction and Allen-Cahn Equations",
   arXiv:2610.17553, https://arxiv.org/abs/2610.17553. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tridiagonal Hessian Factorizations and Block `(2, 2)` SPD Criterion

This module formalizes the matrix algebra from Section 3.2 (`arXiv:2610.17553v1`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* The lower bidiagonal difference matrix `G_j` (`lowerBidiagOne`) and its explicit lower-triangular
  unit-entry inverse `L_j = G_j⁻¹` (`lowerTriOnes`).
* The congruence transformation matrix `Q_j = G_j diag(h)⁻¹ G_j` (`tridiagTransformMat`) and its
  explicit inverse `Q_j⁻¹ = L_j diag(h) L_j` (`tridiagTransformMatInv`), together with the action
  identities for `G_j Q_j⁻¹` and `(I - G_j) Q_j⁻¹`.
* The tridiagonal matrices `T_1`, `T_2`, `T_{11} = T_1 + T_2`, and `T_{22}` (`tridiagT1`,
  `tridiagT2`, `tridiagT11`, `tridiagT22`), their symmetry and `Matrix.IsTridiagonal` properties,
  and the congruence identities `Q⁻¹ᵀ T_2 Q⁻¹`, `Q⁻¹ᵀ T_{22} Q⁻¹`, and `Q⁻¹ᵀ T_1 Q⁻¹`.
* The discrete piecewise-constant step inequality (`half_sum_step_sq_le`) and algebraic block
  `(2, 2)` positive-definiteness criterion (`posDef_block22_of_step_lower_bound`).

## Main declarations

* `lowerBidiagOne`, `lowerTriOnes`, `isLowerBidiagonal_lowerBidiagOne`,
  `lowerBidiagOne_mul_lowerTriOnes`, `lowerTriOnes_mul_lowerBidiagOne`, `inv_lowerBidiagOne`
* `tridiagTransformMat`, `tridiagTransformMatInv`, `tridiagTransformMat_mul_inv`,
  `inv_mul_tridiagTransformMat`, `isUnit_tridiagTransformMat`, `inv_tridiagTransformMat`,
  `lowerBidiagOne_mul_inv`, `one_sub_lowerBidiagOne_mul_inv`
* `tridiagT1`, `tridiagT2`, `tridiagT11`, `tridiagT22`, `isSymm_tridiagT1`, `isSymm_tridiagT2`,
  `isSymm_tridiagT11`, `isSymm_tridiagT22`, `isTridiagonal_tridiagT1`, `isTridiagonal_tridiagT2`,
  `isTridiagonal_tridiagT11`, `isTridiagonal_tridiagT22`,
  `inv_transpose_mul_tridiagT2_mul_inv`, `inv_transpose_mul_tridiagT22_mul_inv`,
  `inv_transpose_mul_tridiagT1_mul_inv`, `inv_transpose_mul_tridiagT1_mul_inv_eq_lowerTriOnes`
* `half_sum_step_sq_le`, `posDef_block22_of_step_lower_bound`,
  `posDef_block22_of_two_mul_step_lower_bound`

## Source correspondence

Corresponds to Section 3.2 (Matrix Inversion) of `main.tex`:
* `G_j`, `L_j = G_j⁻¹`, `Q_j = G_j D_j(h)⁻¹ G_j`: `lowerBidiagOne`, `lowerTriOnes`,
  `tridiagTransformMat`, `tridiagTransformMatInv`
* `T_1`, `T_2`, `T_{11}`, `T_{22}` and their congruence factorizations: `tridiagT1`, `tridiagT2`,
  `tridiagT11`, `tridiagT22`
* `\label{sufff}` and discrete step inequality: `half_sum_step_sq_le`,
  `posDef_block22_of_step_lower_bound`, `posDef_block22_of_two_mul_step_lower_bound`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_17553

open Finset
open scoped Matrix

/-! ### 1. Lower bidiagonal matrix `G_j` and its lower-triangular inverse `L_j` -/

section BidiagonalInverse

/-- The `j × j` lower bidiagonal matrix with `1` on the main diagonal, `-1` on the first
subdiagonal, and `0` elsewhere. -/
def lowerBidiagOne (j : ℕ) : Matrix (Fin j) (Fin j) ℝ :=
  Matrix.of fun p q : Fin j ↦
    if p.val = q.val then 1 else if p.val = q.val + 1 then -1 else 0

/-- Definitional expansion of `lowerBidiagOne`. -/
theorem lowerBidiagOne_def (j : ℕ) :
    lowerBidiagOne j = Matrix.of fun p q : Fin j ↦
      if p.val = q.val then 1 else if p.val = q.val + 1 then -1 else 0 := rfl

/-- Entrywise evaluation of `lowerBidiagOne`. -/
@[simp, grind =]
theorem lowerBidiagOne_apply (j : ℕ) (p q : Fin j) :
    lowerBidiagOne j p q =
      if p.val = q.val then 1 else if p.val = q.val + 1 then -1 else 0 := rfl

/-- Main diagonal entries of `lowerBidiagOne j` equal `1`. -/
theorem lowerBidiagOne_apply_self (j : ℕ) (p : Fin j) : lowerBidiagOne j p p = 1 := by
  simp [lowerBidiagOne_apply]

/-- First subdiagonal entries of `lowerBidiagOne j` equal `-1`. -/
theorem lowerBidiagOne_apply_subdiag (j : ℕ) {p q : Fin j} (hpq : p.val = q.val + 1) :
    lowerBidiagOne j p q = -1 := by
  simp [lowerBidiagOne_apply, hpq]

/-- Off-band entries of `lowerBidiagOne j` vanish. -/
theorem lowerBidiagOne_apply_of_ne (j : ℕ) {p q : Fin j}
    (hpq : p.val ≠ q.val ∧ p.val ≠ q.val + 1) : lowerBidiagOne j p q = 0 := by
  simp [lowerBidiagOne_apply, hpq.1, hpq.2]

/-- The `j × j` lower-triangular matrix of ones, with `1` for `q ≤ p` and `0` otherwise. -/
def lowerTriOnes (j : ℕ) : Matrix (Fin j) (Fin j) ℝ :=
  Matrix.of fun p q : Fin j ↦ if q.val ≤ p.val then 1 else 0

/-- Definitional expansion of `lowerTriOnes`. -/
theorem lowerTriOnes_def (j : ℕ) :
    lowerTriOnes j = Matrix.of fun p q : Fin j ↦ if q.val ≤ p.val then 1 else 0 := rfl

/-- Entrywise evaluation of `lowerTriOnes`. -/
@[simp, grind =]
theorem lowerTriOnes_apply (j : ℕ) (p q : Fin j) :
    lowerTriOnes j p q = if q.val ≤ p.val then 1 else 0 := rfl

/-- Entrywise evaluation of the strictly lower-triangular matrix `lowerTriOnes j - 1`. -/
theorem lowerTriOnes_sub_one_apply (j : ℕ) (p q : Fin j) :
    (lowerTriOnes j - 1) p q = if q.val < p.val then 1 else 0 := by
  rw [Matrix.sub_apply, lowerTriOnes_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hval : p.val ≠ q.val := fun h ↦ hpq (Fin.ext h)
    by_cases hlt : q.val < p.val
    · simp [hpq, hlt, hlt.le]
    · simp [hpq, hlt, show ¬ q.val ≤ p.val by omega]

/-- `lowerBidiagOne j` is lower bidiagonal. -/
theorem isLowerBidiagonal_lowerBidiagOne (j : ℕ) : (lowerBidiagOne j).IsLowerBidiagonal :=
  fun _ _ hpq ↦ lowerBidiagOne_apply_of_ne j hpq

/-- `1 - lowerBidiagOne j` is lower bidiagonal. -/
theorem isLowerBidiagonal_one_sub_lowerBidiagOne (j : ℕ) :
    (1 - lowerBidiagOne j).IsLowerBidiagonal := fun p q hpq ↦ by
  rw [Matrix.sub_apply, Matrix.one_apply_ne (fun h ↦ hpq.1 (congrArg Fin.val h)),
    lowerBidiagOne_apply_of_ne j hpq, sub_zero]

/-- Right-inverse identity `lowerBidiagOne j * lowerTriOnes j = 1`. -/
@[simp]
theorem lowerBidiagOne_mul_lowerTriOnes (j : ℕ) : lowerBidiagOne j * lowerTriOnes j = 1 := by
  ext p q; rw [Matrix.mul_apply, Matrix.one_apply]
  have hrow : ∀ k : Fin j, lowerBidiagOne j p k * lowerTriOnes j k q =
      (if k = p then lowerTriOnes j p q else 0) +
        (if p.val = k.val + 1 then -lowerTriOnes j k q else 0) := fun k ↦ by
    by_cases hkp : k = p
    · subst hkp; simp
    · by_cases hsub : p.val = k.val + 1
      · rw [lowerBidiagOne_apply_subdiag j hsub, neg_one_mul]; simp [hkp, hsub]
      · rw [lowerBidiagOne_apply_of_ne j ⟨fun h ↦ hkp (Fin.ext h.symm), hsub⟩, zero_mul]
        simp [hkp, hsub]
  rw [Finset.sum_congr rfl fun k _ ↦ hrow k, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hp0 : p.val = 0
  · have hzero : ∑ k : Fin j, (if p.val = k.val + 1 then -lowerTriOnes j k q else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [show p.val ≠ k.val + 1 by omega]
    rw [hzero, add_zero, lowerTriOnes_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : p.val ≠ q.val := fun h ↦ hpq (Fin.ext h)
      simp [hpq, show ¬ q.val ≤ p.val by omega]
  · let pPred : Fin j := ⟨p.val - 1, by omega⟩
    have hpred : ∑ k : Fin j, (if p.val = k.val + 1 then -lowerTriOnes j k q else 0) =
        -lowerTriOnes j pPred q := by
      have hne : ∀ k : Fin j, k ≠ pPred → p.val ≠ k.val + 1 := fun k hk h ↦
        hk (Fin.ext (by dsimp [pPred]; omega))
      rw [Finset.sum_eq_single pPred (fun k _ hk ↦ by simp [hne k hk])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [show p.val = pPred.val + 1 by dsimp [pPred]; omega]
    rw [hpred, lowerTriOnes_apply, lowerTriOnes_apply]
    by_cases hpq : p = q
    · subst hpq; simp [show ¬ p.val ≤ pPred.val by dsimp [pPred]; omega]
    · have hne : p.val ≠ q.val := fun h ↦ hpq (Fin.ext h)
      by_cases hqp : q.val ≤ p.val
      · simp [hpq, hqp, show q.val ≤ pPred.val by dsimp [pPred]; omega]
      · simp [hpq, hqp, show ¬ q.val ≤ pPred.val by dsimp [pPred]; omega]

/-- Left-inverse identity `lowerTriOnes j * lowerBidiagOne j = 1`. -/
@[simp]
theorem lowerTriOnes_mul_lowerBidiagOne (j : ℕ) : lowerTriOnes j * lowerBidiagOne j = 1 := by
  have hdet := Matrix.isUnit_det_of_right_inverse (lowerBidiagOne_mul_lowerTriOnes j)
  rw [← Matrix.inv_eq_right_inv (lowerBidiagOne_mul_lowerTriOnes j),
    Matrix.nonsing_inv_mul _ hdet]

/-- `lowerBidiagOne j` is a unit in `Matrix (Fin j) (Fin j) ℝ`. -/
theorem isUnit_lowerBidiagOne (j : ℕ) : IsUnit (lowerBidiagOne j) :=
  ⟨⟨lowerBidiagOne j, lowerTriOnes j,
    lowerBidiagOne_mul_lowerTriOnes j, lowerTriOnes_mul_lowerBidiagOne j⟩, rfl⟩

/-- `lowerTriOnes j` is a unit in `Matrix (Fin j) (Fin j) ℝ`. -/
theorem isUnit_lowerTriOnes (j : ℕ) : IsUnit (lowerTriOnes j) :=
  ⟨⟨lowerTriOnes j, lowerBidiagOne j,
    lowerTriOnes_mul_lowerBidiagOne j, lowerBidiagOne_mul_lowerTriOnes j⟩, rfl⟩

/-- Explicit inverse `(lowerBidiagOne j)⁻¹ = lowerTriOnes j`. -/
@[simp]
theorem inv_lowerBidiagOne (j : ℕ) : (lowerBidiagOne j)⁻¹ = lowerTriOnes j :=
  Matrix.inv_eq_right_inv (lowerBidiagOne_mul_lowerTriOnes j)

/-- Explicit inverse `(lowerTriOnes j)⁻¹ = lowerBidiagOne j`. -/
@[simp]
theorem inv_lowerTriOnes (j : ℕ) : (lowerTriOnes j)⁻¹ = lowerBidiagOne j :=
  Matrix.inv_eq_right_inv (lowerTriOnes_mul_lowerBidiagOne j)

end BidiagonalInverse

/-! ### 2. Congruence transformation matrix `Q_j` and its inverse -/

section TransformMatrix

/-- The congruence transformation matrix `Q_j = G_j diag(h)⁻¹ G_j`. -/
noncomputable def tridiagTransformMat {j : ℕ} (h : Fin j → ℝ) : Matrix (Fin j) (Fin j) ℝ :=
  lowerBidiagOne j * Matrix.diagonal (fun i ↦ (h i)⁻¹) * lowerBidiagOne j

/-- Definitional expansion of `tridiagTransformMat`. -/
theorem tridiagTransformMat_def {j : ℕ} (h : Fin j → ℝ) :
    tridiagTransformMat h =
      lowerBidiagOne j * Matrix.diagonal (fun i ↦ (h i)⁻¹) * lowerBidiagOne j := rfl

/-- The explicit inverse matrix `L_j diag(h) L_j` of `tridiagTransformMat h` when `h` has
nonzero entries. -/
def tridiagTransformMatInv {j : ℕ} (h : Fin j → ℝ) : Matrix (Fin j) (Fin j) ℝ :=
  lowerTriOnes j * Matrix.diagonal h * lowerTriOnes j

/-- Definitional expansion of `tridiagTransformMatInv`. -/
theorem tridiagTransformMatInv_def {j : ℕ} (h : Fin j → ℝ) :
    tridiagTransformMatInv h = lowerTriOnes j * Matrix.diagonal h * lowerTriOnes j := rfl

/-- When all entries of `h` are nonzero, `tridiagTransformMat h * tridiagTransformMatInv h = 1`. -/
theorem tridiagTransformMat_mul_inv {j : ℕ} {h : Fin j → ℝ} (hh : ∀ i, h i ≠ 0) :
    tridiagTransformMat h * tridiagTransformMatInv h = 1 := by
  rw [tridiagTransformMat_def, tridiagTransformMatInv_def]
  have hdiag : Matrix.diagonal (fun i ↦ (h i)⁻¹) * Matrix.diagonal h = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin j) (α := ℝ) with i
    exact inv_mul_cancel₀ (hh i)
  have hassoc : lowerBidiagOne j * Matrix.diagonal (fun i ↦ (h i)⁻¹) * lowerBidiagOne j *
      (lowerTriOnes j * Matrix.diagonal h * lowerTriOnes j) =
      lowerBidiagOne j * (Matrix.diagonal (fun i ↦ (h i)⁻¹) *
        ((lowerBidiagOne j * lowerTriOnes j) * Matrix.diagonal h)) * lowerTriOnes j := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, lowerBidiagOne_mul_lowerTriOnes, Matrix.one_mul, hdiag, Matrix.mul_one,
    lowerBidiagOne_mul_lowerTriOnes]

/-- When all entries of `h` are nonzero, `tridiagTransformMatInv h * tridiagTransformMat h = 1`. -/
theorem inv_mul_tridiagTransformMat {j : ℕ} {h : Fin j → ℝ} (hh : ∀ i, h i ≠ 0) :
    tridiagTransformMatInv h * tridiagTransformMat h = 1 := by
  have hdet := Matrix.isUnit_det_of_right_inverse (tridiagTransformMat_mul_inv hh)
  rw [← Matrix.inv_eq_right_inv (tridiagTransformMat_mul_inv hh), Matrix.nonsing_inv_mul _ hdet]

/-- When all entries of `h` are nonzero, `tridiagTransformMat h` is a unit. -/
theorem isUnit_tridiagTransformMat {j : ℕ} {h : Fin j → ℝ} (hh : ∀ i, h i ≠ 0) :
    IsUnit (tridiagTransformMat h) :=
  ⟨⟨tridiagTransformMat h, tridiagTransformMatInv h,
    tridiagTransformMat_mul_inv hh, inv_mul_tridiagTransformMat hh⟩, rfl⟩

/-- Explicit matrix inverse `(tridiagTransformMat h)⁻¹ = tridiagTransformMatInv h` when all
entries of `h` are nonzero. -/
@[simp]
theorem inv_tridiagTransformMat {j : ℕ} {h : Fin j → ℝ} (hh : ∀ i, h i ≠ 0) :
    (tridiagTransformMat h)⁻¹ = tridiagTransformMatInv h :=
  Matrix.inv_eq_right_inv (tridiagTransformMat_mul_inv hh)

/-- Left action of `G_j` on `Q_j⁻¹`: `lowerBidiagOne j * tridiagTransformMatInv h = diag(h) * L_j`.
-/
theorem lowerBidiagOne_mul_inv {j : ℕ} (h : Fin j → ℝ) :
    lowerBidiagOne j * tridiagTransformMatInv h = Matrix.diagonal h * lowerTriOnes j := by
  rw [tridiagTransformMatInv_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    lowerBidiagOne_mul_lowerTriOnes, Matrix.one_mul]

/-- Left action of `I - G_j` on `Q_j⁻¹`:
`(1 - lowerBidiagOne j) * tridiagTransformMatInv h = (lowerTriOnes j - 1) * diag(h) * L_j`. -/
theorem one_sub_lowerBidiagOne_mul_inv {j : ℕ} (h : Fin j → ℝ) :
    (1 - lowerBidiagOne j) * tridiagTransformMatInv h =
      (lowerTriOnes j - 1) * Matrix.diagonal h * lowerTriOnes j := by
  rw [sub_mul, one_mul, lowerBidiagOne_mul_inv, tridiagTransformMatInv_def, sub_mul, one_mul,
    sub_mul]

/-- Entrywise evaluation of `Matrix.diagonal h * lowerTriOnes j`. -/
theorem diagonal_mul_lowerTriOnes_apply {j : ℕ} (h : Fin j → ℝ) (p q : Fin j) :
    (Matrix.diagonal h * lowerTriOnes j) p q = if q.val ≤ p.val then h p else 0 := by
  rw [Matrix.diagonal_mul, lowerTriOnes_apply]; split_ifs <;> simp

/-- Entrywise evaluation of `(lowerTriOnes j - 1) * Matrix.diagonal h * lowerTriOnes j`. -/
theorem lowerTriOnes_sub_one_mul_diagonal_mul_lowerTriOnes_apply {j : ℕ} (h : Fin j → ℝ)
    (p q : Fin j) :
    ((lowerTriOnes j - 1) * Matrix.diagonal h * lowerTriOnes j) p q =
      ∑ m : Fin j, if q.val ≤ m.val ∧ m.val < p.val then h m else 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [lowerTriOnes_sub_one_apply, diagonal_mul_lowerTriOnes_apply]
  by_cases h1 : m.val < p.val <;> by_cases h2 : q.val ≤ m.val <;> simp [h1, h2]

end TransformMatrix

/-! ### 3. Tridiagonal matrices `T_1`, `T_2`, `T_{11}`, `T_{22}` and congruences -/

section TridiagonalBlocks

/-- Tridiagonal block `T_1` in the congruence factorization of the weighted mass matrix. -/
noncomputable def tridiagT1 {n : ℕ} (h s0 s1 s2 : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (1 - (lowerBidiagOne (n + 1))ᵀ) * Matrix.diagonal s0 * (1 - lowerBidiagOne (n + 1)) +
    (1 - (lowerBidiagOne (n + 1))ᵀ) * Matrix.diagonal (fun i ↦ (h i)⁻¹) *
      Matrix.diagonal s1 * lowerBidiagOne (n + 1) +
    (lowerBidiagOne (n + 1))ᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹) *
      Matrix.diagonal s1 * (1 - lowerBidiagOne (n + 1)) +
    (lowerBidiagOne (n + 1))ᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹ ^ 2) *
      Matrix.diagonal s2 * lowerBidiagOne (n + 1)

/-- Definitional expansion of `tridiagT1`. -/
theorem tridiagT1_def {n : ℕ} (h s0 s1 s2 : Fin (n + 1) → ℝ) :
    tridiagT1 h s0 s1 s2 =
      (1 - (lowerBidiagOne (n + 1))ᵀ) * Matrix.diagonal s0 * (1 - lowerBidiagOne (n + 1)) +
      (1 - (lowerBidiagOne (n + 1))ᵀ) * Matrix.diagonal (fun i ↦ (h i)⁻¹) *
        Matrix.diagonal s1 * lowerBidiagOne (n + 1) +
      (lowerBidiagOne (n + 1))ᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹) *
        Matrix.diagonal s1 * (1 - lowerBidiagOne (n + 1)) +
      (lowerBidiagOne (n + 1))ᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹ ^ 2) *
        Matrix.diagonal s2 * lowerBidiagOne (n + 1) := rfl

/-- Tridiagonal block `T_2` in the congruence factorization of the stiffness matrix `A_{n+1}`. -/
noncomputable def tridiagT2 {n : ℕ} (h w : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (lowerBidiagOne (n + 1))ᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹ ^ 2) *
    Matrix.diagonal w * lowerBidiagOne (n + 1)

/-- Definitional expansion of `tridiagT2`. -/
theorem tridiagT2_def {n : ℕ} (h w : Fin (n + 1) → ℝ) :
    tridiagT2 h w =
      (lowerBidiagOne (n + 1))ᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹ ^ 2) *
        Matrix.diagonal w * lowerBidiagOne (n + 1) := rfl

/-- Combined tridiagonal factor `T_{11} = T_1 + T_2` for the `(1, 1)` Hessian block. -/
noncomputable def tridiagT11 {n : ℕ} (h w s0 s1 s2 : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  tridiagT1 h s0 s1 s2 + tridiagT2 h w

/-- Definitional expansion of `tridiagT11`. -/
theorem tridiagT11_def {n : ℕ} (h w s0 s1 s2 : Fin (n + 1) → ℝ) :
    tridiagT11 h w s0 s1 s2 = tridiagT1 h s0 s1 s2 + tridiagT2 h w := rfl

/-- Tridiagonal factor `T_{22}` for the stiffness term in the `(2, 2)` Hessian block. -/
noncomputable def tridiagT22 {n : ℕ} (h s0 : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (lowerBidiagOne n)ᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹ ^ 2) *
    Matrix.diagonal s0 * lowerBidiagOne n

/-- Definitional expansion of `tridiagT22`. -/
theorem tridiagT22_def {n : ℕ} (h s0 : Fin n → ℝ) :
    tridiagT22 h s0 =
      (lowerBidiagOne n)ᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹ ^ 2) *
        Matrix.diagonal s0 * lowerBidiagOne n := rfl

private theorem isSymm_transpose_mul_diagonal_mul_self {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (d : Fin m → ℝ) : (Aᵀ * Matrix.diagonal d * A).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.transpose_transpose, Matrix.mul_assoc]

private theorem isTridiagonal_transpose_mul_diagonal_mul {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsLowerBidiagonal) (hB : B.IsLowerBidiagonal)
    (d : Fin m → ℝ) : (Aᵀ * Matrix.diagonal d * B).IsTridiagonal := by
  refine Matrix.isTridiagonal_iff.mpr fun i j hij ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  by_cases hki : k.val = i.val ∨ k.val = i.val + 1
  · rw [hB k j ⟨by omega, by omega⟩, mul_zero]
  · rw [hA k i ⟨by omega, by omega⟩, zero_mul, zero_mul]

/-- `tridiagT1 h s0 s1 s2` is symmetric. -/
theorem isSymm_tridiagT1 {n : ℕ} (h s0 s1 s2 : Fin (n + 1) → ℝ) :
    (tridiagT1 h s0 s1 s2).IsSymm := by
  rw [tridiagT1_def]
  let G := lowerBidiagOne (n + 1)
  have h1G : (1 - Gᵀ) = (1 - G)ᵀ := by rw [Matrix.transpose_sub, Matrix.transpose_one]
  have h1 : ((1 - Gᵀ) * Matrix.diagonal s0 * (1 - G)).IsSymm := by
    rw [h1G]; exact isSymm_transpose_mul_diagonal_mul_self (1 - G) s0
  have htr : ((1 - Gᵀ) * Matrix.diagonal (fun i ↦ (h i)⁻¹) * Matrix.diagonal s1 * G)ᵀ =
      Gᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹) * Matrix.diagonal s1 * (1 - G) := by
    rw [Matrix.mul_assoc (1 - Gᵀ), Matrix.diagonal_mul_diagonal, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.diagonal_transpose, h1G, Matrix.transpose_transpose,
      ← Matrix.diagonal_mul_diagonal]
    simp only [Matrix.mul_assoc]
  have h23 : ((1 - Gᵀ) * Matrix.diagonal (fun i ↦ (h i)⁻¹) * Matrix.diagonal s1 * G +
      Gᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹) * Matrix.diagonal s1 * (1 - G)).IsSymm := by
    rw [← htr]; exact Matrix.isSymm_add_transpose_self _
  have h4 : (Gᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹ ^ 2) * Matrix.diagonal s2 * G).IsSymm := by
    rw [Matrix.mul_assoc Gᵀ, Matrix.diagonal_mul_diagonal]
    exact isSymm_transpose_mul_diagonal_mul_self G _
  simpa only [add_assoc] using h1.add (h23.add h4)

/-- `tridiagT2 h w` is symmetric. -/
theorem isSymm_tridiagT2 {n : ℕ} (h w : Fin (n + 1) → ℝ) : (tridiagT2 h w).IsSymm := by
  rw [tridiagT2_def, Matrix.mul_assoc (lowerBidiagOne (n + 1))ᵀ, Matrix.diagonal_mul_diagonal]
  exact isSymm_transpose_mul_diagonal_mul_self (lowerBidiagOne (n + 1)) _

/-- `tridiagT11 h w s0 s1 s2` is symmetric. -/
theorem isSymm_tridiagT11 {n : ℕ} (h w s0 s1 s2 : Fin (n + 1) → ℝ) :
    (tridiagT11 h w s0 s1 s2).IsSymm :=
  (isSymm_tridiagT1 h s0 s1 s2).add (isSymm_tridiagT2 h w)

/-- `tridiagT22 h s0` is symmetric. -/
theorem isSymm_tridiagT22 {n : ℕ} (h s0 : Fin n → ℝ) : (tridiagT22 h s0).IsSymm := by
  rw [tridiagT22_def, Matrix.mul_assoc (lowerBidiagOne n)ᵀ, Matrix.diagonal_mul_diagonal]
  exact isSymm_transpose_mul_diagonal_mul_self (lowerBidiagOne n) _

/-- `tridiagT1 h s0 s1 s2` is tridiagonal. -/
theorem isTridiagonal_tridiagT1 {n : ℕ} (h s0 s1 s2 : Fin (n + 1) → ℝ) :
    (tridiagT1 h s0 s1 s2).IsTridiagonal := by
  rw [tridiagT1_def]
  let G := lowerBidiagOne (n + 1)
  have hG := isLowerBidiagonal_lowerBidiagOne (n + 1)
  have h1G_lb := isLowerBidiagonal_one_sub_lowerBidiagOne (n + 1)
  have h1G : (1 - Gᵀ) = (1 - G)ᵀ := by rw [Matrix.transpose_sub, Matrix.transpose_one]
  have h1 : ((1 - Gᵀ) * Matrix.diagonal s0 * (1 - G)).IsTridiagonal := by
    rw [h1G]; exact isTridiagonal_transpose_mul_diagonal_mul h1G_lb h1G_lb s0
  have h2 :
      ((1 - Gᵀ) * Matrix.diagonal (fun i ↦ (h i)⁻¹) * Matrix.diagonal s1 * G).IsTridiagonal := by
    rw [h1G, Matrix.mul_assoc (1 - G)ᵀ, Matrix.diagonal_mul_diagonal]
    exact isTridiagonal_transpose_mul_diagonal_mul h1G_lb hG _
  have h3 :
      (Gᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹) * Matrix.diagonal s1 * (1 - G)).IsTridiagonal := by
    rw [Matrix.mul_assoc Gᵀ, Matrix.diagonal_mul_diagonal]
    exact isTridiagonal_transpose_mul_diagonal_mul hG h1G_lb _
  have h4 :
      (Gᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹ ^ 2) * Matrix.diagonal s2 * G).IsTridiagonal := by
    rw [Matrix.mul_assoc Gᵀ, Matrix.diagonal_mul_diagonal]
    exact isTridiagonal_transpose_mul_diagonal_mul hG hG _
  exact ((h1.add h2).add h3).add h4

/-- `tridiagT2 h w` is tridiagonal. -/
theorem isTridiagonal_tridiagT2 {n : ℕ} (h w : Fin (n + 1) → ℝ) :
    (tridiagT2 h w).IsTridiagonal := by
  rw [tridiagT2_def, Matrix.mul_assoc (lowerBidiagOne (n + 1))ᵀ, Matrix.diagonal_mul_diagonal]
  exact isTridiagonal_transpose_mul_diagonal_mul
    (isLowerBidiagonal_lowerBidiagOne (n + 1)) (isLowerBidiagonal_lowerBidiagOne (n + 1)) _

/-- `tridiagT11 h w s0 s1 s2` is tridiagonal. -/
theorem isTridiagonal_tridiagT11 {n : ℕ} (h w s0 s1 s2 : Fin (n + 1) → ℝ) :
    (tridiagT11 h w s0 s1 s2).IsTridiagonal :=
  (isTridiagonal_tridiagT1 h s0 s1 s2).add (isTridiagonal_tridiagT2 h w)

/-- `tridiagT22 h s0` is tridiagonal. -/
theorem isTridiagonal_tridiagT22 {n : ℕ} (h s0 : Fin n → ℝ) :
    (tridiagT22 h s0).IsTridiagonal := by
  rw [tridiagT22_def, Matrix.mul_assoc (lowerBidiagOne n)ᵀ, Matrix.diagonal_mul_diagonal]
  exact isTridiagonal_transpose_mul_diagonal_mul
    (isLowerBidiagonal_lowerBidiagOne n) (isLowerBidiagonal_lowerBidiagOne n) _

private theorem inv_transpose_mul_gram_mul_inv {j : ℕ} {h : Fin j → ℝ} (hh : ∀ i, h i ≠ 0)
    (w : Fin j → ℝ) :
    (tridiagTransformMat h)⁻¹ᵀ * ((lowerBidiagOne j)ᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹ ^ 2) *
        Matrix.diagonal w * lowerBidiagOne j) * (tridiagTransformMat h)⁻¹ =
      (lowerTriOnes j)ᵀ * Matrix.diagonal w * lowerTriOnes j := by
  rw [inv_tridiagTransformMat hh]
  set Qinv := tridiagTransformMatInv h
  have hGQ := lowerBidiagOne_mul_inv h
  have hQGt : Qinvᵀ * (lowerBidiagOne j)ᵀ = (lowerTriOnes j)ᵀ * Matrix.diagonal h := by
    rw [← Matrix.transpose_mul, hGQ, Matrix.transpose_mul, Matrix.diagonal_transpose]
  have hdiag : Matrix.diagonal h * Matrix.diagonal (fun i ↦ (h i)⁻¹ ^ 2) *
      Matrix.diagonal w * Matrix.diagonal h = Matrix.diagonal w := by
    simp only [Matrix.diagonal_mul_diagonal]; congr 1; funext i; field_simp [hh i]
  have hassoc : Qinvᵀ * ((lowerBidiagOne j)ᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹ ^ 2) *
        Matrix.diagonal w * lowerBidiagOne j) * Qinv =
      (Qinvᵀ * (lowerBidiagOne j)ᵀ) *
        (Matrix.diagonal (fun i ↦ (h i)⁻¹ ^ 2) * Matrix.diagonal w) *
        (lowerBidiagOne j * Qinv) := by simp only [Matrix.mul_assoc]
  rw [hassoc, hQGt, hGQ]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Matrix.diagonal h), ← Matrix.mul_assoc (Matrix.diagonal h * _),
    ← Matrix.mul_assoc _ (Matrix.diagonal h) (lowerTriOnes j), hdiag]

/-- Congruence identity `(tridiagTransformMat h)⁻¹ᵀ * tridiagT2 h w * (tridiagTransformMat h)⁻¹`
for nonzero step sizes `h`. -/
theorem inv_transpose_mul_tridiagT2_mul_inv {n : ℕ} {h : Fin (n + 1) → ℝ} (hh : ∀ i, h i ≠ 0)
    (w : Fin (n + 1) → ℝ) :
    (tridiagTransformMat h)⁻¹ᵀ * tridiagT2 h w * (tridiagTransformMat h)⁻¹ =
      (lowerTriOnes (n + 1))ᵀ * Matrix.diagonal w * lowerTriOnes (n + 1) :=
  inv_transpose_mul_gram_mul_inv hh w

/-- Congruence identity
`(tridiagTransformMat h)⁻¹ᵀ * tridiagT22 h s0 * (tridiagTransformMat h)⁻¹` for nonzero step
sizes `h`. -/
theorem inv_transpose_mul_tridiagT22_mul_inv {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, h i ≠ 0)
    (s0 : Fin n → ℝ) :
    (tridiagTransformMat h)⁻¹ᵀ * tridiagT22 h s0 * (tridiagTransformMat h)⁻¹ =
      (lowerTriOnes n)ᵀ * Matrix.diagonal s0 * lowerTriOnes n :=
  inv_transpose_mul_gram_mul_inv hh s0

/-- Congruence identity for `tridiagT1 h s0 s1 s2` expressed in terms of
`U = (L_{n+1} - 1) diag(h) L_{n+1}` and `V = diag(h) L_{n+1}` when all `h i ≠ 0`. -/
theorem inv_transpose_mul_tridiagT1_mul_inv {n : ℕ} {h : Fin (n + 1) → ℝ} (hh : ∀ i, h i ≠ 0)
    (s0 s1 s2 : Fin (n + 1) → ℝ) :
    let U := (lowerTriOnes (n + 1) - 1) * Matrix.diagonal h * lowerTriOnes (n + 1)
    let V := Matrix.diagonal h * lowerTriOnes (n + 1)
    (tridiagTransformMat h)⁻¹ᵀ * tridiagT1 h s0 s1 s2 * (tridiagTransformMat h)⁻¹ =
      Uᵀ * Matrix.diagonal s0 * U +
      Uᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹) * Matrix.diagonal s1 * V +
      Vᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹) * Matrix.diagonal s1 * U +
      Vᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹ ^ 2) * Matrix.diagonal s2 * V := by
  intro U V
  rw [inv_tridiagTransformMat hh, tridiagT1_def]
  set Qinv := tridiagTransformMatInv h
  have hU : (1 - lowerBidiagOne (n + 1)) * Qinv = U := one_sub_lowerBidiagOne_mul_inv h
  have hV : lowerBidiagOne (n + 1) * Qinv = V := lowerBidiagOne_mul_inv h
  have hUt : Qinvᵀ * (1 - (lowerBidiagOne (n + 1))ᵀ) = Uᵀ := by
    rw [← Matrix.transpose_one, ← Matrix.transpose_sub, ← Matrix.transpose_mul, hU]
  have hVt : Qinvᵀ * (lowerBidiagOne (n + 1))ᵀ = Vᵀ := by rw [← Matrix.transpose_mul, hV]
  have t1 : Qinvᵀ * ((1 - (lowerBidiagOne (n + 1))ᵀ) * Matrix.diagonal s0 *
      (1 - lowerBidiagOne (n + 1))) * Qinv = Uᵀ * Matrix.diagonal s0 * U := by
    simp only [Matrix.mul_assoc, hU]; rw [← Matrix.mul_assoc Qinvᵀ, hUt]
  have t2 : Qinvᵀ * ((1 - (lowerBidiagOne (n + 1))ᵀ) * Matrix.diagonal (fun i ↦ (h i)⁻¹) *
      Matrix.diagonal s1 * lowerBidiagOne (n + 1)) * Qinv =
      Uᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹) * Matrix.diagonal s1 * V := by
    simp only [Matrix.mul_assoc, hV]; rw [← Matrix.mul_assoc Qinvᵀ, hUt]
  have t3 : Qinvᵀ * ((lowerBidiagOne (n + 1))ᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹) *
      Matrix.diagonal s1 * (1 - lowerBidiagOne (n + 1))) * Qinv =
      Vᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹) * Matrix.diagonal s1 * U := by
    simp only [Matrix.mul_assoc, hU]; rw [← Matrix.mul_assoc Qinvᵀ, hVt]
  have t4 : Qinvᵀ * ((lowerBidiagOne (n + 1))ᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹ ^ 2) *
      Matrix.diagonal s2 * lowerBidiagOne (n + 1)) * Qinv =
      Vᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹ ^ 2) * Matrix.diagonal s2 * V := by
    simp only [Matrix.mul_assoc, hV]; rw [← Matrix.mul_assoc Qinvᵀ, hVt]
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    Matrix.add_mul, t1, t2, t3, t4]

/-- Simplified congruence identity for `tridiagT1 h s0 s1 s2` in terms of
`U = (L_{n+1} - 1) diag(h) L_{n+1}` and `L = L_{n+1}` when all `h i ≠ 0`. -/
theorem inv_transpose_mul_tridiagT1_mul_inv_eq_lowerTriOnes {n : ℕ} {h : Fin (n + 1) → ℝ}
    (hh : ∀ i, h i ≠ 0) (s0 s1 s2 : Fin (n + 1) → ℝ) :
    let U := (lowerTriOnes (n + 1) - 1) * Matrix.diagonal h * lowerTriOnes (n + 1)
    let L := lowerTriOnes (n + 1)
    (tridiagTransformMat h)⁻¹ᵀ * tridiagT1 h s0 s1 s2 * (tridiagTransformMat h)⁻¹ =
      Uᵀ * Matrix.diagonal s0 * U + Uᵀ * Matrix.diagonal s1 * L +
      Lᵀ * Matrix.diagonal s1 * U + Lᵀ * Matrix.diagonal s2 * L := by
  intro U L
  rw [inv_transpose_mul_tridiagT1_mul_inv hh s0 s1 s2]
  have hdiag1 : Matrix.diagonal (fun i ↦ (h i)⁻¹) * Matrix.diagonal s1 * Matrix.diagonal h =
      Matrix.diagonal s1 := by
    simp only [Matrix.diagonal_mul_diagonal]; congr 1; funext i; field_simp [hh i]
  have h_inv : Matrix.diagonal h * Matrix.diagonal (fun i ↦ (h i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin (n + 1)) (α := ℝ) with i
    exact mul_inv_cancel₀ (hh i)
  have hdiag2 : Matrix.diagonal h * Matrix.diagonal (fun i ↦ (h i)⁻¹ ^ 2) *
      Matrix.diagonal s2 * Matrix.diagonal h = Matrix.diagonal s2 := by
    simp only [Matrix.diagonal_mul_diagonal]; congr 1; funext i; field_simp [hh i]
  have h1 : Matrix.diagonal (fun i ↦ (h i)⁻¹) * Matrix.diagonal s1 * (Matrix.diagonal h * L) =
      Matrix.diagonal s1 * L := by rw [← Matrix.mul_assoc, hdiag1]
  have h2 : (Matrix.diagonal h * L)ᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹) * Matrix.diagonal s1 =
      Lᵀ * Matrix.diagonal s1 := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc Lᵀ, h_inv,
      Matrix.mul_one]
  have h3 : (Matrix.diagonal h * L)ᵀ * Matrix.diagonal (fun i ↦ (h i)⁻¹ ^ 2) *
      Matrix.diagonal s2 * (Matrix.diagonal h * L) = Lᵀ * Matrix.diagonal s2 * L := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    have hassoc : Lᵀ * Matrix.diagonal h * Matrix.diagonal (fun i ↦ (h i)⁻¹ ^ 2) *
          Matrix.diagonal s2 * (Matrix.diagonal h * L) =
        Lᵀ * (Matrix.diagonal h * Matrix.diagonal (fun i ↦ (h i)⁻¹ ^ 2) *
          Matrix.diagonal s2 * Matrix.diagonal h) * L := by simp only [Matrix.mul_assoc]
    rw [hassoc, hdiag2]
  dsimp only [U, L]
  rw [Matrix.mul_assoc _ (Matrix.diagonal (fun i ↦ (h i)⁻¹)) _,
    Matrix.mul_assoc _ _ (Matrix.diagonal h * lowerTriOnes (n + 1)), h1, h2, h3,
    ← Matrix.mul_assoc _ (Matrix.diagonal s1)]

end TridiagonalBlocks

/-! ### 4. Discrete piecewise-constant step inequality and block `(2, 2)` SPD criterion -/

section Block22PosDef

/-- Discrete piecewise-constant step inequality relating `(1/2) ∑ h_tilde_i rHat_i y_i^2` to the
prefix-sum squares over `[b_i, b_{i+1}]` and `[b_{i-1}, b_i]`. -/
theorem half_sum_step_sq_le {n : ℕ} (h : Fin (n + 1) → ℝ) (hh0 : ∀ k, 0 ≤ h k)
    (rHat : Fin n → ℝ) (hr : ∀ i, 0 ≤ rHat i) (h_tilde : Fin n → ℝ)
    (hh_succ : ∀ i, h_tilde i ≤ h i.succ)
    (hh_cast : ∀ i : Fin n, 0 < i.val → h_tilde i ≤ h i.castSucc) (y : Fin n → ℝ) :
    (1 / 2 : ℝ) * ∑ i : Fin n, h_tilde i * rHat i * (y i) ^ 2 ≤
      ∑ i : Fin n, h i.succ * rHat i *
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val), y j) ^ 2 +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.val),
          h i.castSucc * rHat i *
            (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < i.val), y j) ^ 2 := by
  let S_le : Fin n → ℝ :=
    fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val), y j
  let S_lt : Fin n → ℝ :=
    fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < i.val), y j
  rw [Finset.mul_sum, Finset.sum_filter (p := fun i : Fin n ↦ 0 < i.val),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdiff : y i = S_le i - S_lt i := by
    dsimp [S_le, S_lt]
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val) =
        insert i (Finset.univ.filter (fun j : Fin n ↦ j.val < i.val)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp)]; ring
  by_cases hi0 : i.val = 0
  · have hS0 : S_lt i = 0 := Finset.sum_eq_zero fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega
    have hy : y i = S_le i := by rw [hdiff, hS0, sub_zero]
    rw [ite_eq_right (by omega), add_zero, hy]
    have hle1 := mul_le_mul_of_nonneg_right (hh_succ i) (mul_nonneg (hr i) (sq_nonneg (S_le i)))
    have hnonneg : 0 ≤ h i.succ * rHat i * (S_le i) ^ 2 :=
      mul_nonneg (mul_nonneg (hh0 i.succ) (hr i)) (sq_nonneg _)
    linarith
  · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
    simp only [hipos, ↓reduceIte]
    by_cases hht : 0 ≤ h_tilde i
    · have hsq : (1 / 2 : ℝ) * (y i) ^ 2 ≤ (S_le i) ^ 2 + (S_lt i) ^ 2 := by
        rw [hdiff]; nlinarith [sq_nonneg (S_le i + S_lt i)]
      have h1 := mul_le_mul_of_nonneg_left hsq (mul_nonneg hht (hr i))
      have h2 := mul_le_mul_of_nonneg_right (hh_succ i) (mul_nonneg (hr i) (sq_nonneg (S_le i)))
      have h3 :=
        mul_le_mul_of_nonneg_right (hh_cast i hipos) (mul_nonneg (hr i) (sq_nonneg (S_lt i)))
      linarith
    · have hlhs : (1 / 2 : ℝ) * (h_tilde i * rHat i * (y i) ^ 2) ≤ 0 := by
        have hle0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hht) (mul_nonneg (hr i) (sq_nonneg (y i)))
        linarith
      have hrhs1 : 0 ≤ h i.succ * rHat i * (S_le i) ^ 2 :=
        mul_nonneg (mul_nonneg (hh0 i.succ) (hr i)) (sq_nonneg _)
      have hrhs2 : 0 ≤ h i.castSucc * rHat i * (S_lt i) ^ 2 :=
        mul_nonneg (mul_nonneg (hh0 i.castSucc) (hr i)) (sq_nonneg _)
      linarith

/-- Algebraic positive-definiteness criterion for the `(2, 2)` Hessian block
`diag(c) * (A * diag(c) + diag(g))` from a quadratic-form lower bound `(1/4) ∑ h_tilde_i rHat_i
(c_i ξ_i)^2 ≤ ξᵀ (diag(c) A diag(c)) ξ` and entrywise positivity `0 < g_i / c_i + rHat_i
h_tilde_i / 4`. -/
theorem posDef_block22_of_step_lower_bound {n : ℕ}
    (c g rHat h_tilde : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (hc : ∀ i, c i ≠ 0) (hcond : ∀ i, 0 < g i / c i + rHat i * (h_tilde i / 4))
    (hlb : ∀ ξ : Fin n → ℝ,
      (1 / 4 : ℝ) * ∑ i : Fin n, h_tilde i * rHat i * (c i * ξ i) ^ 2 ≤
        ξ ⬝ᵥ (Matrix.diagonal c * A * Matrix.diagonal c) *ᵥ ξ) :
    (Matrix.diagonal c * (A * Matrix.diagonal c + Matrix.diagonal g)).PosDef := by
  have hsplit : Matrix.diagonal c * (A * Matrix.diagonal c + Matrix.diagonal g) =
      Matrix.diagonal c * A * Matrix.diagonal c + Matrix.diagonal (fun i ↦ c i * g i) := by
    rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  have hsymm : (Matrix.diagonal c * (A * Matrix.diagonal c + Matrix.diagonal g)).IsSymm := by
    rw [hsplit]
    refine Matrix.IsSymm.add ?_ (Matrix.isSymm_diagonal _)
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      hA.eq, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsymm) ?_
  intro ξ hξ
  rw [star_trivial, hsplit, Matrix.add_mulVec, dotProduct_add]
  have hdiag_quad : ξ ⬝ᵥ Matrix.diagonal (fun i ↦ c i * g i) *ᵥ ξ =
      ∑ i : Fin n, c i * g i * (ξ i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiag_quad]
  have hsum_eq : (1 / 4 : ℝ) * ∑ i : Fin n, h_tilde i * rHat i * (c i * ξ i) ^ 2 +
        ∑ i : Fin n, c i * g i * (ξ i) ^ 2 =
      ∑ i : Fin n, (c i * ξ i) ^ 2 * (g i / c i + rHat i * (h_tilde i / 4)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hc i]; ring
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hξ
  have hpos : 0 < ∑ i : Fin n, (c i * ξ i) ^ 2 * (g i / c i + rHat i * (h_tilde i / 4)) :=
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (sq_nonneg _) (hcond i).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos (sq_pos_iff.mpr (mul_ne_zero (hc i₀) hi₀)) (hcond i₀)⟩
  linarith [hlb ξ]

/-- Variant of `posDef_block22_of_step_lower_bound` taking the un-halved bound
`(1/2) ∑ h_tilde_i rHat_i (c_i ξ_i)^2 ≤ 2 * ξᵀ (diag(c) A diag(c)) ξ`. -/
theorem posDef_block22_of_two_mul_step_lower_bound {n : ℕ}
    (c g rHat h_tilde : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (hc : ∀ i, c i ≠ 0) (hcond : ∀ i, 0 < g i / c i + rHat i * (h_tilde i / 4))
    (hlb : ∀ ξ : Fin n → ℝ,
      (1 / 2 : ℝ) * ∑ i : Fin n, h_tilde i * rHat i * (c i * ξ i) ^ 2 ≤
        2 * (ξ ⬝ᵥ (Matrix.diagonal c * A * Matrix.diagonal c) *ᵥ ξ)) :
    (Matrix.diagonal c * (A * Matrix.diagonal c + Matrix.diagonal g)).PosDef :=
  posDef_block22_of_step_lower_bound c g rHat h_tilde A hA hc hcond fun ξ ↦ by linarith [hlb ξ]

/-- Variant of `posDef_block22_of_step_lower_bound` when `0 ≤ h_tilde i * rHat i` and
`(1/2) ∑ h_tilde_i rHat_i (c_i ξ_i)^2 ≤ ξᵀ (diag(c) A diag(c)) ξ`. -/
theorem posDef_block22_of_half_step_lower_bound {n : ℕ}
    (c g rHat h_tilde : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (hc : ∀ i, c i ≠ 0) (hnonneg : ∀ i, 0 ≤ h_tilde i * rHat i)
    (hcond : ∀ i, 0 < g i / c i + rHat i * (h_tilde i / 4))
    (hlb : ∀ ξ : Fin n → ℝ,
      (1 / 2 : ℝ) * ∑ i : Fin n, h_tilde i * rHat i * (c i * ξ i) ^ 2 ≤
        ξ ⬝ᵥ (Matrix.diagonal c * A * Matrix.diagonal c) *ᵥ ξ) :
    (Matrix.diagonal c * (A * Matrix.diagonal c + Matrix.diagonal g)).PosDef :=
  posDef_block22_of_step_lower_bound c g rHat h_tilde A hA hc hcond fun ξ ↦ by
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, h_tilde i * rHat i * (c i * ξ i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hnonneg i) (sq_nonneg _)
    linarith [hlb ξ]

end Block22PosDef

end Papers.arxiv_2610_17553
