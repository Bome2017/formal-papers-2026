module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justo E. Karell, "Spectral Analysis and
   Redistribution Thresholds for Cut-Cell Finite-Volume Methods", arXiv:2607.28808,
   https://arxiv.org/abs/2607.28808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28808.UpwindModel

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Cell-Merging and Blended Redistribution Operators (`arXiv:2607.28808`, Section 3)

Shared operator definitions and basic algebraic identities for the two-cell merging operator `M`,
the merged one-step operator `A_ℛ`, and the scalar-blended operator `A_s = (1 - s) A + s A_ℛ`
analyzed in Sections 3.1–3.2 of Justo E. Karell, *"Spectral Analysis and Redistribution Thresholds
for Cut-Cell Finite-Volume Methods"* (`arXiv:2607.28808`), formalized in Lean 4 under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_28808.mergedNeighborhoodValue`: volume-weighted neighborhood average
  `Q̂_c = (Û_{c - 1} + alpha * Û_c) / (1 + alpha)`.
* `Papers.arxiv_2607_28808.mergeMatrix`: two-cell merging matrix `M` replacing rows `c - 1` and
  `c` by the volume-weighted average over `{c - 1, c}`.
* `Papers.arxiv_2607_28808.cellMergingMatrix`: full cell-merging one-step operator
  `A_ℛ = M * A`.
* `Papers.arxiv_2607_28808.blendedCellMergingMatrix`: scalar-blended redistribution operator
  `A_s = (1 - s) • A + s • A_ℛ`, with cyclic shift conjugation and constant-vector invariance.

## Source correspondence

* Section 3.1 (`\eqref{eq:Qhat}`, `\eqref{eq:Asrd-def}`): `mergedNeighborhoodValue`,
  `mergeMatrix`, `cellMergingMatrix`, `cellMergingMatrix_mulVec`, `cellMergingMatrix_reindex`.
* Section 3.2 (`\eqref{eq:As}`): `blendedCellMergingMatrix`, `blendedCellMergingMatrix_zero`,
  `blendedCellMergingMatrix_one`, `blendedCellMergingMatrix_mulVec`,
  `blendedCellMergingMatrix_mulVec_const`, `blendedCellMergingMatrix_reindex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix

namespace Papers.arxiv_2607_28808

/-- Volume-weighted merged neighborhood value `(U (c - 1) + alpha * U c) / (1 + alpha)` over the
two-cell neighborhood `{c - 1, c}`. -/
@[expose] def mergedNeighborhoodValue {N : ℕ} [NeZero N] (c : Fin N) (alpha : ℝ)
    (U : Fin N → ℝ) : ℝ :=
  (U (c - 1) + alpha * U c) / (1 + alpha)

/-- Definitional equation for `mergedNeighborhoodValue`. -/
theorem mergedNeighborhoodValue_def {N : ℕ} [NeZero N] (c : Fin N) (alpha : ℝ)
    (U : Fin N → ℝ) :
    mergedNeighborhoodValue c alpha U = (U (c - 1) + alpha * U c) / (1 + alpha) :=
  rfl

/-- Two-cell merging matrix `M` on `Fin N` replacing rows `c - 1` and `c` with the volume-weighted
average over `{c - 1, c}` and leaving all other rows unchanged. -/
@[expose] def mergeMatrix (N : ℕ) [NeZero N] (c : Fin N) (alpha : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = c - 1 ∨ i = c then
      (if j = c - 1 then 1 / (1 + alpha) else 0) +
        (if j = c then alpha / (1 + alpha) else 0)
    else
      if j = i then 1 else 0

/-- Definitional equation for `mergeMatrix`. -/
theorem mergeMatrix_def (N : ℕ) [NeZero N] (c : Fin N) (alpha : ℝ) :
    mergeMatrix N c alpha =
      Matrix.of fun i j ↦
        if i = c - 1 ∨ i = c then
          (if j = c - 1 then 1 / (1 + alpha) else 0) +
            (if j = c then alpha / (1 + alpha) else 0)
        else
          if j = i then 1 else 0 :=
  rfl

@[simp]
theorem mergeMatrix_apply (N : ℕ) [NeZero N] (c : Fin N) (alpha : ℝ) (i j : Fin N) :
    mergeMatrix N c alpha i j =
      if i = c - 1 ∨ i = c then
        (if j = c - 1 then 1 / (1 + alpha) else 0) +
          (if j = c then alpha / (1 + alpha) else 0)
      else
        if j = i then 1 else 0 :=
  rfl

/-- Action of `mergeMatrix` on a vector `U : Fin N → ℝ`. -/
@[simp]
theorem mergeMatrix_mulVec (N : ℕ) [NeZero N] (c : Fin N) (alpha : ℝ) (U : Fin N → ℝ)
    (i : Fin N) :
    (mergeMatrix N c alpha).mulVec U i =
      if i = c - 1 ∨ i = c then mergedNeighborhoodValue c alpha U else U i := by
  simp only [Matrix.mulVec, dotProduct, mergeMatrix_apply]
  split_ifs with hi
  · simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, mergedNeighborhoodValue_def]
    ring
  · simp [ite_mul, Finset.sum_ite_eq']

/-- Constant vectors are invariant under `mergeMatrix` whenever `1 + alpha ≠ 0`. -/
theorem mergeMatrix_mulVec_const (N : ℕ) [NeZero N] (c : Fin N) {alpha : ℝ}
    (h1α : 1 + alpha ≠ 0) (v : ℝ) :
    (mergeMatrix N c alpha).mulVec (Function.const (Fin N) v) = Function.const (Fin N) v := by
  ext i
  rw [mergeMatrix_mulVec]
  split_ifs with hi
  · simp only [mergedNeighborhoodValue_def, Function.const_apply]
    field_simp
  · rfl

/-- Cyclic shift conjugation of `mergeMatrix` moving cut cell `c` to `0`. -/
theorem mergeMatrix_reindex (N : ℕ) [NeZero N] (c : Fin N) (alpha : ℝ) :
    Matrix.reindex (Equiv.addLeft c).symm (Equiv.addLeft c).symm (mergeMatrix N c alpha) =
      mergeMatrix N 0 alpha := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.coe_addLeft,
    mergeMatrix_apply]
  have hi1 : (c + i = c - 1) ↔ (i = 0 - 1) :=
    ⟨fun h ↦ by simpa [sub_eq_add_neg, add_assoc] using congrArg (-c + ·) h,
     fun h ↦ by simpa [sub_eq_add_neg, add_assoc] using congrArg (c + ·) h⟩
  have hi0 : (c + i = c) ↔ (i = 0) := add_eq_left
  have hj1 : (c + j = c - 1) ↔ (j = 0 - 1) :=
    ⟨fun h ↦ by simpa [sub_eq_add_neg, add_assoc] using congrArg (-c + ·) h,
     fun h ↦ by simpa [sub_eq_add_neg, add_assoc] using congrArg (c + ·) h⟩
  have hj0 : (c + j = c) ↔ (j = 0) := add_eq_left
  have hji : (c + j = c + i) ↔ (j = i) := add_right_inj c
  simp [hi1, hi0, hj1, hj0, hji]

/-- Full cell-merging one-step update matrix `A_ℛ = mergeMatrix * cutCellUpwindMatrix`. -/
@[expose] def cellMergingMatrix (N : ℕ) [NeZero N] (c : Fin N) (alpha lam : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  mergeMatrix N c alpha * cutCellUpwindMatrix N c alpha lam

/-- Definitional equation for `cellMergingMatrix`. -/
theorem cellMergingMatrix_def (N : ℕ) [NeZero N] (c : Fin N) (alpha lam : ℝ) :
    cellMergingMatrix N c alpha lam =
      mergeMatrix N c alpha * cutCellUpwindMatrix N c alpha lam :=
  rfl

/-- Componentwise action of `cellMergingMatrix` on `U : Fin N → ℝ`. -/
theorem cellMergingMatrix_mulVec (N : ℕ) [NeZero N] (c : Fin N) (alpha lam : ℝ)
    (U : Fin N → ℝ) (i : Fin N) :
    (cellMergingMatrix N c alpha lam).mulVec U i =
      if i = c - 1 ∨ i = c then
        mergedNeighborhoodValue c alpha ((cutCellUpwindMatrix N c alpha lam).mulVec U)
      else
        (cutCellUpwindMatrix N c alpha lam).mulVec U i := by
  rw [cellMergingMatrix_def, ← Matrix.mulVec_mulVec, mergeMatrix_mulVec]

/-- Constant vectors are invariant under `cellMergingMatrix` whenever `1 + alpha ≠ 0`. -/
theorem cellMergingMatrix_mulVec_const (N : ℕ) [NeZero N] (c : Fin N) {alpha : ℝ}
    (h1α : 1 + alpha ≠ 0) (lam v : ℝ) :
    (cellMergingMatrix N c alpha lam).mulVec (Function.const (Fin N) v) =
      Function.const (Fin N) v := by
  rw [cellMergingMatrix_def, ← Matrix.mulVec_mulVec, cutCellUpwindMatrix_mulVec_const,
    mergeMatrix_mulVec_const N c h1α v]

/-- Cyclic shift conjugation of `cellMergingMatrix` moving cut cell `c` to `0`. -/
theorem cellMergingMatrix_reindex (N : ℕ) [NeZero N] (c : Fin N) (alpha lam : ℝ) :
    Matrix.reindex (Equiv.addLeft c).symm (Equiv.addLeft c).symm
        (cellMergingMatrix N c alpha lam) =
      cellMergingMatrix N 0 alpha lam := by
  rw [cellMergingMatrix_def, cellMergingMatrix_def, ← mergeMatrix_reindex N c alpha,
    ← cutCellUpwindMatrix_reindex N c alpha lam]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Equiv.symm_symm,
    Equiv.coe_addLeft]
  exact (Equiv.sum_comp (Equiv.addLeft c) _).symm

/-- Scalar-blended redistribution update matrix `A_s = (1 - s) • A + s • A_ℛ`. -/
@[expose] def blendedCellMergingMatrix (N : ℕ) [NeZero N] (c : Fin N) (alpha lam s : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (1 - s) • cutCellUpwindMatrix N c alpha lam + s • cellMergingMatrix N c alpha lam

/-- Definitional equation for `blendedCellMergingMatrix`. -/
theorem blendedCellMergingMatrix_def (N : ℕ) [NeZero N] (c : Fin N) (alpha lam s : ℝ) :
    blendedCellMergingMatrix N c alpha lam s =
      (1 - s) • cutCellUpwindMatrix N c alpha lam + s • cellMergingMatrix N c alpha lam :=
  rfl

@[simp]
theorem blendedCellMergingMatrix_zero (N : ℕ) [NeZero N] (c : Fin N) (alpha lam : ℝ) :
    blendedCellMergingMatrix N c alpha lam 0 = cutCellUpwindMatrix N c alpha lam := by
  simp [blendedCellMergingMatrix_def]

@[simp]
theorem blendedCellMergingMatrix_one (N : ℕ) [NeZero N] (c : Fin N) (alpha lam : ℝ) :
    blendedCellMergingMatrix N c alpha lam 1 = cellMergingMatrix N c alpha lam := by
  simp [blendedCellMergingMatrix_def]

/-- Action of `blendedCellMergingMatrix` on a vector `U : Fin N → ℝ`. -/
theorem blendedCellMergingMatrix_mulVec (N : ℕ) [NeZero N] (c : Fin N) (alpha lam s : ℝ)
    (U : Fin N → ℝ) :
    (blendedCellMergingMatrix N c alpha lam s).mulVec U =
      (1 - s) • (cutCellUpwindMatrix N c alpha lam).mulVec U +
        s • (cellMergingMatrix N c alpha lam).mulVec U := by
  rw [blendedCellMergingMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]

/-- Constant vectors are invariant under `blendedCellMergingMatrix` whenever `1 + alpha ≠ 0`. -/
theorem blendedCellMergingMatrix_mulVec_const (N : ℕ) [NeZero N] (c : Fin N) {alpha : ℝ}
    (h1α : 1 + alpha ≠ 0) (lam s v : ℝ) :
    (blendedCellMergingMatrix N c alpha lam s).mulVec (Function.const (Fin N) v) =
      Function.const (Fin N) v := by
  rw [blendedCellMergingMatrix_mulVec, cutCellUpwindMatrix_mulVec_const,
    cellMergingMatrix_mulVec_const N c h1α lam v]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.const_apply]
  ring

/-- Cyclic shift conjugation of `blendedCellMergingMatrix` moving cut cell `c` to `0`. -/
theorem blendedCellMergingMatrix_reindex (N : ℕ) [NeZero N] (c : Fin N) (alpha lam s : ℝ) :
    Matrix.reindex (Equiv.addLeft c).symm (Equiv.addLeft c).symm
        (blendedCellMergingMatrix N c alpha lam s) =
      blendedCellMergingMatrix N 0 alpha lam s := by
  rw [blendedCellMergingMatrix_def, blendedCellMergingMatrix_def,
    ← cutCellUpwindMatrix_reindex N c alpha lam, ← cellMergingMatrix_reindex N c alpha lam]
  ext i j
  simp [Matrix.reindex_apply]

end Papers.arxiv_2607_28808
