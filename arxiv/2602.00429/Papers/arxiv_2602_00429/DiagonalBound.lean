module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zayn Wang, "A Hybrid Relaxation-Heuristic
   Framework for Solving MIP with Binary Variables", arXiv:2602.00429,
   https://arxiv.org/abs/2602.00429. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant

import PaperLib.Analysis.Matrix.Loewner.Basic

/-!
# Diagonal Lower-Bound Matrix for Positive-Definite MIQP Quadratics (`arXiv:2602.00429`)

For a real symmetric positive-definite matrix `Q : Matrix ι ι ℝ`, this module constructs the
diagonal matrix `Φ = diagInvL1Matrix Q` with diagonal entries
`Φ i i = (∑ k, |Q⁻¹ i k|)⁻¹` and proves the positive-definite Loewner bound `0 < Φ ≤ Q`, i.e.
`(diagInvL1Matrix Q).PosDef` and `(Q - diagInvL1Matrix Q).PosSemidef`.

The proof proceeds by showing `(diagInvL1Matrix Q)⁻¹ - Q⁻¹` is symmetric and weakly row
diagonally dominant with nonnegative diagonal entries, applying
`Matrix.IsHermitian.posSemidef_of_isRowDiagDominant` from
`PaperLib.LinearAlgebra.Matrix.DiagDominant`, and transferring `Q⁻¹ ≤ (diagInvL1Matrix Q)⁻¹`
to `diagInvL1Matrix Q ≤ Q` via `Matrix.PosDef.inv_le_inv` from
`PaperLib.Analysis.Matrix.Loewner.Basic`.

## Main declarations

- `Papers.arxiv_2602_00429.diagInvL1Weight`, `Papers.arxiv_2602_00429.diagInvL1Weight_def`,
  `Papers.arxiv_2602_00429.diagInvL1Matrix`, `Papers.arxiv_2602_00429.diagInvL1Matrix_def`,
  `Papers.arxiv_2602_00429.diagInvL1Matrix_apply_same`,
  `Papers.arxiv_2602_00429.diagInvL1Matrix_apply_ne`,
  `Papers.arxiv_2602_00429.diagInvL1Matrix_apply`,
  `Papers.arxiv_2602_00429.diagInvL1Matrix_isSymm`,
  `Papers.arxiv_2602_00429.diagInvL1Matrix_isHermitian`.
- `Papers.arxiv_2602_00429.sum_abs_inv_pos`, `Papers.arxiv_2602_00429.diagInvL1Weight_pos`,
  `Papers.arxiv_2602_00429.posDef_diagInvL1Matrix`,
  `Papers.arxiv_2602_00429.inv_diagInvL1Matrix_eq`,
  `Papers.arxiv_2602_00429.isRowDiagDominant_inv_diagInvL1Matrix_sub_inv`,
  `Papers.arxiv_2602_00429.posSemidef_inv_diagInvL1Matrix_sub_inv`,
  `Papers.arxiv_2602_00429.posSemidef_sub_diagInvL1Matrix`.
- `Papers.arxiv_2602_00429.dotProduct_mulVec_diagInvL1Matrix_le`,
  `Papers.arxiv_2602_00429.dotProduct_mulVec_inv_le_diagInvL1Matrix_inv`,
  `Papers.arxiv_2602_00429.dotProduct_mulVec_add_dotProduct_diagInvL1Matrix_le`.
- `Papers.arxiv_2602_00429.diagInvL1Matrix_diagonal`,
  `Papers.arxiv_2602_00429.coupledPDTwoFin2`,
  `Papers.arxiv_2602_00429.coupledPDTwoFin2_posDef`,
  `Papers.arxiv_2602_00429.diagInvL1Matrix_coupledPDTwoFin2`,
  `Papers.arxiv_2602_00429.posSemidef_sub_coupledPDTwoFin2`,
  `Papers.arxiv_2602_00429.coupledPDTwoFin2_sub_diagInvL1Matrix_ne_zero`,
  `Papers.arxiv_2602_00429.coupledCovFin3`,
  `Papers.arxiv_2602_00429.coupledCovFin3_posDef`,
  `Papers.arxiv_2602_00429.diagInvL1Matrix_coupledCovFin3`,
  `Papers.arxiv_2602_00429.posSemidef_sub_coupledCovFin3`,
  `Papers.arxiv_2602_00429.coupledCovFin3_sub_diagInvL1Matrix_ne_zero`.

## Source correspondence

- `paper.tex`, Section 2.3, Theorem 2.6 (`arXiv:2602.00429v1`):
  diagonal matrix `Φ` and Loewner bound `0 < Φ ≤ Q` for the Dual Model relaxation.
-/

@[expose] public section

namespace Papers.arxiv_2602_00429

open scoped Matrix

/-! ### Definition and entrywise API -/

section Defs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `j`-th diagonal weight `(∑ k, |Q⁻¹ j k|)⁻¹` associated with `Q : Matrix ι ι ℝ`. -/
noncomputable def diagInvL1Weight (Q : Matrix ι ι ℝ) (j : ι) : ℝ :=
  (∑ k : ι, |Q⁻¹ j k|)⁻¹

/-- Definitional expansion of `diagInvL1Weight`. -/
theorem diagInvL1Weight_def (Q : Matrix ι ι ℝ) (j : ι) :
    diagInvL1Weight Q j = (∑ k : ι, |Q⁻¹ j k|)⁻¹ := rfl

/-- The diagonal matrix with `j`-th diagonal entry `diagInvL1Weight Q j`. -/
noncomputable def diagInvL1Matrix (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (diagInvL1Weight Q)

/-- Definitional expansion of `diagInvL1Matrix`. -/
theorem diagInvL1Matrix_def (Q : Matrix ι ι ℝ) :
    diagInvL1Matrix Q = Matrix.diagonal (diagInvL1Weight Q) := rfl

/-- Diagonal entries of `diagInvL1Matrix Q` equal `diagInvL1Weight Q`. -/
@[simp, grind =]
theorem diagInvL1Matrix_apply_same (Q : Matrix ι ι ℝ) (j : ι) :
    diagInvL1Matrix Q j j = diagInvL1Weight Q j :=
  Matrix.diagonal_apply_eq _ j

/-- Off-diagonal entries of `diagInvL1Matrix Q` vanish. -/
@[simp, grind =]
theorem diagInvL1Matrix_apply_ne (Q : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) :
    diagInvL1Matrix Q i j = 0 :=
  Matrix.diagonal_apply_ne _ hij

/-- Entrywise characterization of `diagInvL1Matrix Q`. -/
theorem diagInvL1Matrix_apply (Q : Matrix ι ι ℝ) (i j : ι) :
    diagInvL1Matrix Q i j = if i = j then diagInvL1Weight Q i else 0 :=
  Matrix.diagonal_apply _ i j

/-- `diagInvL1Matrix Q` is symmetric. -/
theorem diagInvL1Matrix_isSymm (Q : Matrix ι ι ℝ) : (diagInvL1Matrix Q).IsSymm :=
  Matrix.isSymm_diagonal _

/-- `diagInvL1Matrix Q` is Hermitian. -/
theorem diagInvL1Matrix_isHermitian (Q : Matrix ι ι ℝ) : (diagInvL1Matrix Q).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (diagInvL1Matrix_isSymm Q)

end Defs

/-! ### Positivity, diagonal dominance, and Loewner bound -/

section LoewnerBridge

open scoped MatrixOrder

private lemma posSemidef_sub_of_inv_sub_inv_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hinv : (B⁻¹ - A⁻¹).PosSemidef) : (A - B).PosSemidef := by
  have hle_inv : A⁻¹ ≤ B⁻¹ := Matrix.le_iff.mpr hinv
  have hle_inv_inv : (B⁻¹)⁻¹ ≤ (A⁻¹)⁻¹ := hA.inv.inv_le_inv hle_inv
  let _ : Invertible A := hA.isUnit.invertible
  let _ : Invertible B := hB.isUnit.invertible
  rw [Matrix.inv_inv_of_invertible, Matrix.inv_inv_of_invertible] at hle_inv_inv
  exact Matrix.le_iff.mp hle_inv_inv

end LoewnerBridge

section CoreBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every row `ℓ₁` sum of `Q⁻¹` is strictly positive when `Q` is positive definite. -/
theorem sum_abs_inv_pos {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (j : ι) :
    0 < ∑ k : ι, |Q⁻¹ j k| := by
  have hdiag : 0 < Q⁻¹ j j := hQ.inv.diag_pos
  have hle : |Q⁻¹ j j| ≤ ∑ k : ι, |Q⁻¹ j k| :=
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (Q⁻¹ j k)) (Finset.mem_univ j)
  exact hdiag.trans_le ((le_abs_self _).trans hle)

/-- Every diagonal weight `diagInvL1Weight Q j` is strictly positive when `Q` is positive
definite. -/
theorem diagInvL1Weight_pos {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (j : ι) :
    0 < diagInvL1Weight Q j := by
  rw [diagInvL1Weight_def, inv_pos]
  exact sum_abs_inv_pos hQ j

/-- The diagonal matrix `diagInvL1Matrix Q` is positive definite whenever `Q` is positive
definite. -/
theorem posDef_diagInvL1Matrix {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    (diagInvL1Matrix Q).PosDef := by
  rw [diagInvL1Matrix_def]
  exact Matrix.PosDef.diagonal (diagInvL1Weight_pos hQ)

/-- The matrix inverse of `diagInvL1Matrix Q` for positive definite `Q` is the diagonal matrix
with entries `∑ k, |Q⁻¹ j k|`. -/
theorem inv_diagInvL1Matrix_eq {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    (diagInvL1Matrix Q)⁻¹ = Matrix.diagonal (fun j ↦ ∑ k : ι, |Q⁻¹ j k|) := by
  apply Matrix.inv_eq_right_inv
  rw [diagInvL1Matrix_def, Matrix.diagonal_mul_diagonal]
  have hmul : (fun j ↦ diagInvL1Weight Q j * ∑ k : ι, |Q⁻¹ j k|) = fun _ ↦ (1 : ℝ) := by
    ext j
    rw [diagInvL1Weight_def, inv_mul_cancel₀ (sum_abs_inv_pos hQ j).ne']
  rw [hmul, Matrix.diagonal_one]

/-- When `Q` is positive definite, `(diagInvL1Matrix Q)⁻¹ - Q⁻¹` is weakly row diagonally
dominant. -/
theorem isRowDiagDominant_inv_diagInvL1Matrix_sub_inv {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    ((diagInvL1Matrix Q)⁻¹ - Q⁻¹).IsRowDiagDominant := by
  rw [Matrix.isRowDiagDominant_iff]
  intro i
  rw [inv_diagInvL1Matrix_eq hQ, Matrix.offDiagRowSum_def]
  have hdiag_pos : 0 < Q⁻¹ i i := hQ.inv.diag_pos
  have hsplit : ∑ k : ι, |Q⁻¹ i k| =
      Q⁻¹ i i + ∑ k ∈ Finset.univ.erase i, |Q⁻¹ i k| := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ |Q⁻¹ i k|) (Finset.mem_univ i),
      abs_of_pos hdiag_pos]
  have hdiag_eq : ((Matrix.diagonal fun j ↦ ∑ k : ι, |Q⁻¹ j k|) - Q⁻¹) i i =
      ∑ k ∈ Finset.univ.erase i, |Q⁻¹ i k| := by
    rw [Matrix.sub_apply, Matrix.diagonal_apply_eq, hsplit, add_sub_cancel_left]
  have hoff_eq : ∑ j ∈ Finset.univ.erase i,
      ‖((Matrix.diagonal fun j ↦ ∑ k : ι, |Q⁻¹ j k|) - Q⁻¹) i j‖ =
      ∑ k ∈ Finset.univ.erase i, |Q⁻¹ i k| := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, zero_sub, Real.norm_eq_abs, abs_neg]
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.univ.erase i, |Q⁻¹ i k| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [hoff_eq, hdiag_eq, Real.norm_of_nonneg hsum_nonneg]

/-- When `Q` is positive definite, `(diagInvL1Matrix Q)⁻¹ - Q⁻¹` is positive semidefinite. -/
theorem posSemidef_inv_diagInvL1Matrix_sub_inv {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    ((diagInvL1Matrix Q)⁻¹ - Q⁻¹).PosSemidef := by
  refine ((posDef_diagInvL1Matrix hQ).inv.isHermitian.sub hQ.inv.isHermitian
    ).posSemidef_of_isRowDiagDominant
      (fun i ↦ ?_) (isRowDiagDominant_inv_diagInvL1Matrix_sub_inv hQ)
  rw [RCLike.re_to_real, Matrix.sub_apply, inv_diagInvL1Matrix_eq hQ, Matrix.diagonal_apply_eq,
    sub_nonneg]
  exact (le_abs_self _).trans
    (Finset.single_le_sum (fun k _ ↦ abs_nonneg (Q⁻¹ i k)) (Finset.mem_univ i))

/-- When `Q` is positive definite, `Q - diagInvL1Matrix Q` is positive semidefinite, i.e.,
`diagInvL1Matrix Q ≤ Q` in the Loewner order. -/
theorem posSemidef_sub_diagInvL1Matrix {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    (Q - diagInvL1Matrix Q).PosSemidef :=
  posSemidef_sub_of_inv_sub_inv_posSemidef hQ (posDef_diagInvL1Matrix hQ)
    (posSemidef_inv_diagInvL1Matrix_sub_inv hQ)

/-- Quadratic-form lower bound: `x ⬝ᵥ (diagInvL1Matrix Q *ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x)` for every
vector `x` when `Q` is positive definite. -/
theorem dotProduct_mulVec_diagInvL1Matrix_le {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (x : ι → ℝ) :
    x ⬝ᵥ (diagInvL1Matrix Q *ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) := by
  have hnonneg : 0 ≤ x ⬝ᵥ ((Q - diagInvL1Matrix Q) *ᵥ x) := by
    simpa only [star_trivial] using
      (posSemidef_sub_diagInvL1Matrix hQ).dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnonneg
  exact hnonneg

/-- Inverse quadratic-form inequality: `v ⬝ᵥ (Q⁻¹ *ᵥ v) ≤ v ⬝ᵥ ((diagInvL1Matrix Q)⁻¹ *ᵥ v)` for
every vector `v` when `Q` is positive definite. -/
theorem dotProduct_mulVec_inv_le_diagInvL1Matrix_inv {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (v : ι → ℝ) :
    v ⬝ᵥ (Q⁻¹ *ᵥ v) ≤ v ⬝ᵥ ((diagInvL1Matrix Q)⁻¹ *ᵥ v) := by
  have hnonneg : 0 ≤ v ⬝ᵥ (((diagInvL1Matrix Q)⁻¹ - Q⁻¹) *ᵥ v) := by
    simpa only [star_trivial] using
      (posSemidef_inv_diagInvL1Matrix_sub_inv hQ).dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnonneg
  exact hnonneg

/-- Pointwise quadratic-plus-linear relaxation bound:
`x ⬝ᵥ (diagInvL1Matrix Q *ᵥ x) + c ⬝ᵥ x ≤ x ⬝ᵥ (Q *ᵥ x) + c ⬝ᵥ x` when `Q` is positive
definite. -/
theorem dotProduct_mulVec_add_dotProduct_diagInvL1Matrix_le {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (c x : ι → ℝ) :
    x ⬝ᵥ (diagInvL1Matrix Q *ᵥ x) + c ⬝ᵥ x ≤ x ⬝ᵥ (Q *ᵥ x) + c ⬝ᵥ x :=
  add_le_add (dotProduct_mulVec_diagInvL1Matrix_le hQ x) le_rfl

/-- For a diagonal positive-definite matrix `Matrix.diagonal d`, `diagInvL1Matrix` recovers
`Matrix.diagonal d` identically. -/
theorem diagInvL1Matrix_diagonal {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    diagInvL1Matrix (Matrix.diagonal d) = Matrix.diagonal d := by
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    have hmul : (fun i ↦ d i * (d i)⁻¹) = fun _ ↦ (1 : ℝ) := by
      ext i
      exact mul_inv_cancel₀ (hd i).ne'
    rw [hmul, Matrix.diagonal_one]
  rw [diagInvL1Matrix_def]
  congr 1
  ext j
  rw [diagInvL1Weight_def, hinv]
  have hsum : ∑ k : ι, |Matrix.diagonal (fun i ↦ (d i)⁻¹) j k| = (d j)⁻¹ := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun k ↦ |Matrix.diagonal (fun i ↦ (d i)⁻¹) j k|) (Finset.mem_univ j)]
    have hzero : ∑ k ∈ Finset.univ.erase j,
        |Matrix.diagonal (fun i ↦ (d i)⁻¹) j k| = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Matrix.diagonal_apply_ne _ (Finset.mem_erase.mp hk).1.symm, abs_zero]
    rw [hzero, add_zero, Matrix.diagonal_apply_eq, abs_of_pos (inv_pos.mpr (hd j))]
  rw [hsum, inv_inv]

end CoreBounds

/-! ### Concrete non-diagonal positive-definite witnesses -/

section Witnesses

/-- Concrete `2 × 2` real non-diagonal positive-definite matrix `[[2, 1], [1, 2]]`. -/
def coupledPDTwoFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

private lemma coupledPDTwoFin2_isHermitian : coupledPDTwoFin2.IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [coupledPDTwoFin2]

/-- `coupledPDTwoFin2` is positive definite. -/
theorem coupledPDTwoFin2_posDef : coupledPDTwoFin2.PosDef := by
  have hdom : coupledPDTwoFin2.IsStrictlyRowDiagDominant := by
    rw [Matrix.isStrictlyRowDiagDominant_iff]
    intro i
    rw [Matrix.offDiagRowSum_def]
    fin_cases i <;> simp [coupledPDTwoFin2, Fin.sum_univ_two]
  have hdiag : ∀ i : Fin 2, 0 ≤ RCLike.re (coupledPDTwoFin2 i i) := fun i ↦ by
    fin_cases i <;> simp [coupledPDTwoFin2]
  exact coupledPDTwoFin2_isHermitian.posDef_of_isStrictlyRowDiagDominant hdiag hdom

private lemma inv_coupledPDTwoFin2 :
    coupledPDTwoFin2⁻¹ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (2 / 3 : ℝ) else (-1 / 3 : ℝ) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coupledPDTwoFin2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- On `coupledPDTwoFin2`, the diagonal lower-bound matrix equals the identity matrix `1`. -/
theorem diagInvL1Matrix_coupledPDTwoFin2 : diagInvL1Matrix coupledPDTwoFin2 = 1 := by
  ext i j
  have hw : ∀ k : Fin 2, diagInvL1Weight coupledPDTwoFin2 k = 1 := fun k ↦ by
    rw [diagInvL1Weight_def, inv_coupledPDTwoFin2]
    fin_cases k <;> simp [Fin.sum_univ_two] <;> norm_num
  fin_cases i <;> fin_cases j <;> simp [hw]

/-- `coupledPDTwoFin2 - diagInvL1Matrix coupledPDTwoFin2` is positive semidefinite. -/
theorem posSemidef_sub_coupledPDTwoFin2 :
    (coupledPDTwoFin2 - diagInvL1Matrix coupledPDTwoFin2).PosSemidef :=
  posSemidef_sub_diagInvL1Matrix coupledPDTwoFin2_posDef

/-- `diagInvL1Matrix coupledPDTwoFin2` is a strict lower bound of `coupledPDTwoFin2`. -/
theorem coupledPDTwoFin2_sub_diagInvL1Matrix_ne_zero :
    coupledPDTwoFin2 - diagInvL1Matrix coupledPDTwoFin2 ≠ 0 := by
  intro h0
  have h01 := congr_fun (congr_fun h0 0) 1
  simp [coupledPDTwoFin2] at h01

/-- Concrete `3 × 3` dense positive-definite covariance matrix `[[3, 2, 1], [2, 4, 2], [1, 2, 3]]`
with heterogeneous diagonal and strictly positive entries. -/
def coupledCovFin3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if i = 1 then 4 else 3)
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
    else 2

private lemma coupledCovFin3_isHermitian : coupledCovFin3.IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [coupledCovFin3]

/-- `coupledCovFin3` is positive definite. -/
theorem coupledCovFin3_posDef : coupledCovFin3.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos coupledCovFin3_isHermitian fun x hx ↦ ?_
  have hid : star x ⬝ᵥ (coupledCovFin3 *ᵥ x) =
      2 * (x 0 + x 1) ^ 2 + 2 * (x 1 + x 2) ^ 2 + (x 0 + x 2) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, coupledCovFin3]
    norm_num
    ring
  rw [hid]
  by_contra! hle
  have h01 : x 0 + x 1 = 0 := sq_eq_zero_iff.mp (by
    linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2), sq_nonneg (x 0 + x 2)])
  have h12 : x 1 + x 2 = 0 := sq_eq_zero_iff.mp (by
    linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2), sq_nonneg (x 0 + x 2)])
  have h02 : x 0 + x 2 = 0 := sq_eq_zero_iff.mp (by
    linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2), sq_nonneg (x 0 + x 2)])
  have hx0 : x 0 = 0 := by linarith
  have hx1 : x 1 = 0 := by linarith
  have hx2 : x 2 = 0 := by linarith
  exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1, hx2])

private lemma inv_coupledCovFin3 :
    coupledCovFin3⁻¹ = Matrix.of fun i j : Fin 3 ↦
      if i = j then (1 / 2 : ℝ)
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 0
      else (-1 / 4 : ℝ) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coupledCovFin3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- On `coupledCovFin3`, the diagonal lower-bound matrix has non-uniform diagonal entries
`(4 / 3, 1, 4 / 3)`. -/
theorem diagInvL1Matrix_coupledCovFin3 :
    diagInvL1Matrix coupledCovFin3 =
      Matrix.diagonal (fun i : Fin 3 ↦ if i = 1 then (1 : ℝ) else 4 / 3) := by
  ext i j
  have hw0 : diagInvL1Weight coupledCovFin3 0 = 4 / 3 := by
    rw [diagInvL1Weight_def, inv_coupledCovFin3]
    simp [Fin.sum_univ_three]
    norm_num
  have hw1 : diagInvL1Weight coupledCovFin3 1 = 1 := by
    rw [diagInvL1Weight_def, inv_coupledCovFin3]
    simp [Fin.sum_univ_three]
    norm_num
  have hw2 : diagInvL1Weight coupledCovFin3 2 = 4 / 3 := by
    rw [diagInvL1Weight_def, inv_coupledCovFin3]
    simp [Fin.sum_univ_three]
    norm_num
  fin_cases i <;> fin_cases j <;> simp [hw0, hw1, hw2]

/-- `coupledCovFin3 - diagInvL1Matrix coupledCovFin3` is positive semidefinite. -/
theorem posSemidef_sub_coupledCovFin3 :
    (coupledCovFin3 - diagInvL1Matrix coupledCovFin3).PosSemidef :=
  posSemidef_sub_diagInvL1Matrix coupledCovFin3_posDef

/-- `diagInvL1Matrix coupledCovFin3` is a strict lower bound of `coupledCovFin3`. -/
theorem coupledCovFin3_sub_diagInvL1Matrix_ne_zero :
    coupledCovFin3 - diagInvL1Matrix coupledCovFin3 ≠ 0 := by
  intro h0
  have h01 := congr_fun (congr_fun h0 0) 1
  simp [coupledCovFin3] at h01

end Witnesses

end Papers.arxiv_2602_00429
