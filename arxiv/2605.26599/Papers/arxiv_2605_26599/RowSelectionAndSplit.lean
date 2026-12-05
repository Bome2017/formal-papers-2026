module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiyi Zhan, Dajun Huang, Lu Shi, Shaoshuai
   Zhang, "Revisiting Eigenvalue-Only Divide-and-Conquer Tridiagonal Eigensolver from
   Algorithmic Perspective", arXiv:2605.26599 (v1), https://arxiv.org/abs/2605.26599. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Papers.arxiv_2605_26599.Defs

import Mathlib.Tactic.Ring

/-!
# Selected-Row Algebra, Block-Diagonal Splits, and Secular Reduction (`arXiv:2605.26599v1`)

Selected-row multiplication, column-metadata commutation, local boundary-row propagation,
boundary sufficiency, orthogonal reduction of rank-one tridiagonal splits, and the normalized
secular eigenvector identity for Ruiyi Zhan, Dajun Huang, Lu Shi, and Shaoshuai Zhang,
*"Reducing Internal State in Eigenvalue-Only Divide-and-Conquer Tridiagonal Eigensolvers"*
(`arXiv:2605.26599v1`), proved under standard Lean axioms:

1. **Selected-row multiplication, streamed columns, and metadata commutation**:
   `rowSelect_mul`, `col_rowSelect_mul`, `rowSelect_mul_permMatrix`, `rowSelect_submatrix_perm`,
   `rowSelect_mul_givensMatrix`, `givensMatrix_mem_orthogonalGroup`, `rowSelect_mul_perm_diag`,
   and `signedPermBoundaryState_eq_boundaryStateOf_mul`.
2. **Block-diagonal orthogonal matrices and local boundary-row recurrence**:
   `blockDiagMatrix`, its block-indexing and algebraic API, `blockDiagMatrix_mem_orthogonalGroup`,
   and `boundaryStateOf_blockDiag_mul`.
3. **Boundary sufficiency, orthogonal split reduction, and tridiagonal/symmetric preservation**:
   `boundary_sufficiency`, `secularVec_eq_of_boundary_eq`, `dcSplit_orthogonal_reduction`,
   `dcSplitMatrix_isTridiagonal`, and `dcSplitMatrix_isHermitian`.
4. **Active secular eigenpair identity**: `secularMatrix_mulVec_secularEigenvector`.

## Main declarations

- `Papers.arxiv_2605_26599.rowSelect_mul`, `Papers.arxiv_2605_26599.col_rowSelect_mul`,
  `Papers.arxiv_2605_26599.rowSelect_mul_permMatrix`,
  `Papers.arxiv_2605_26599.rowSelect_submatrix_perm`,
  `Papers.arxiv_2605_26599.rowSelect_mul_givensMatrix`,
  `Papers.arxiv_2605_26599.givensMatrix_mem_orthogonalGroup`,
  `Papers.arxiv_2605_26599.rowSelect_mul_perm_diag`,
  `Papers.arxiv_2605_26599.signedPermBoundaryState_eq_boundaryStateOf_mul`.
- `Papers.arxiv_2605_26599.blockDiagMatrix`,
  `Papers.arxiv_2605_26599.blockDiagMatrix_mem_orthogonalGroup`,
  `Papers.arxiv_2605_26599.boundaryStateOf_blockDiag_mul`.
- `Papers.arxiv_2605_26599.boundary_sufficiency`,
  `Papers.arxiv_2605_26599.secularVec_eq_of_boundary_eq`,
  `Papers.arxiv_2605_26599.dcSplit_orthogonal_reduction`,
  `Papers.arxiv_2605_26599.dcSplitMatrix_isTridiagonal`,
  `Papers.arxiv_2605_26599.dcSplitMatrix_isHermitian`.
- `Papers.arxiv_2605_26599.secularMatrix_mulVec_secularEigenvector`.

## Source correspondence

- `sections/method.tex` `\eqref{eq:dc-split}` and `\eqref{eq:merge-problem}`
  (`dcSplit_orthogonal_reduction`, `dcSplitMatrix_isTridiagonal`, `dcSplitMatrix_isHermitian`),
  `\label{fig:state-comparison}` (`boundaryStateOf_blockDiag_mul`),
  `\label{lem:boundary-sufficiency}` (`boundary_sufficiency`, `secularVec_eq_of_boundary_eq`),
  and `\label{lem:selected-row}` (`rowSelect_mul`).
- `sections/implementation.tex` lines 16–33 (`secularMatrix_mulVec_secularEigenvector`,
  `col_rowSelect_mul`).
- `sections/appendix-proof.tex` Appendix B lines 30–59 (`rowSelect_mul_permMatrix`,
  `rowSelect_submatrix_perm`, `rowSelect_mul_givensMatrix`, `givensMatrix_mem_orthogonalGroup`,
  `rowSelect_mul_perm_diag`, `signedPermBoundaryState_eq_boundaryStateOf_mul`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_26599

/-! ### Selected-row multiplication, streamed column updates, and metadata commutation -/

section RowSelectionAlgebra

/-- Selected-row multiplication: for any matrix `Q`, right multiplier `S`, and row index map
`σ` (possibly unordered and with repetitions), `(Q * S)_σ = Q_σ * S`. -/
theorem rowSelect_mul {I M K L R : Type*} [Fintype K] [NonUnitalNonAssocSemiring R]
    (Q : Matrix M K R) (S : Matrix K L R) (σ : I → M) :
    rowSelect (Q * S) σ = rowSelect Q σ * S := by
  ext i j
  simp [Matrix.mul_apply]

/-- Streamed column update for selected rows: the `j`-th column of `rowSelect Q σ * Y` equals
the matrix-vector product of the selected-row block `rowSelect Q σ` with the `j`-th column of
`Y`. -/
theorem col_rowSelect_mul {I M K L R : Type*} [Fintype K] [NonUnitalNonAssocSemiring R]
    (Q : Matrix M K R) (Y : Matrix K L R) (σ : I → M) (j : L) :
    (fun i ↦ (rowSelect Q σ * Y) i j) = (rowSelect Q σ).mulVec (fun t ↦ Y t j) := by
  ext i
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Column permutation matrices commute with row selection:
`(Q * π.permMatrix R)_σ = Q_σ * π.permMatrix R`. -/
theorem rowSelect_mul_permMatrix {I M K R : Type*} [Fintype K] [DecidableEq K] [Semiring R]
    (Q : Matrix M K R) (π : Equiv.Perm K) (σ : I → M) :
    rowSelect (Q * π.permMatrix R) σ = rowSelect Q σ * π.permMatrix R :=
  rowSelect_mul Q (π.permMatrix R) σ

/-- Column reindexing commutes with row selection: `(Q_{:, π})_σ = (Q_σ)_{:, π}`. -/
theorem rowSelect_submatrix_perm {I M K K' R : Type*}
    (Q : Matrix M K R) (π : K' → K) (σ : I → M) :
    rowSelect (Q.submatrix id π) σ = (rowSelect Q σ).submatrix id π := by
  ext i j
  simp

/-- Right-multiplication by a Givens rotation `Matrix.givensMatrix p q c s` commutes with row
selection. -/
theorem rowSelect_mul_givensMatrix {I M K 𝕜 : Type*} [Fintype K] [DecidableEq K] [RCLike 𝕜]
    (Q : Matrix M K 𝕜) (p q : K) (c s : 𝕜) (σ : I → M) :
    rowSelect (Q * Matrix.givensMatrix p q c s) σ =
      rowSelect Q σ * Matrix.givensMatrix p q c s :=
  rowSelect_mul Q (Matrix.givensMatrix p q c s) σ

/-- A real Givens rotation `Matrix.givensMatrix p q c s` on `Fin k` belongs to the real
orthogonal group `Matrix.orthogonalGroup (Fin k) ℝ` whenever `p ≠ q` and `c ^ 2 + s ^ 2 = 1`. -/
theorem givensMatrix_mem_orthogonalGroup {k : ℕ} {p q : Fin k} (hpq : p ≠ q) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) :
    Matrix.givensMatrix p q c s ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
  have hnorm : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1 := by
    simpa [Real.norm_eq_abs, sq_abs] using hcs
  have hunit : Matrix.givensMatrix p q c s ∈ Matrix.unitaryGroup (Fin k) ℝ :=
    Matrix.givensMatrix_mem_unitaryGroup hpq hnorm
  rw [Matrix.mem_unitaryGroup_iff] at hunit
  rw [Matrix.mem_orthogonalGroup_iff]
  have hstar : star (Matrix.givensMatrix p q c s) = (Matrix.givensMatrix p q c s).transpose := by
    ext i j
    simp
  rwa [← hstar]

/-- Entrywise action of a column permutation `π` and column-sign vector `s` on selected rows:
`rowSelect (Q * π⁻¹.permMatrix ℝ * Matrix.diagonal s) σ i j = s j * rowSelect Q σ i (π j)`. -/
theorem rowSelect_mul_perm_diag {I M : Type*} {k : ℕ}
    (Q : Matrix M (Fin k) ℝ) (π : Equiv.Perm (Fin k)) (s : Fin k → ℝ) (σ : I → M)
    (i : I) (j : Fin k) :
    rowSelect (Q * (π⁻¹).permMatrix ℝ * Matrix.diagonal s) σ i j =
      s j * rowSelect Q σ i (π j) := by
  rw [rowSelect_apply, Matrix.mul_diagonal, Matrix.mul_apply]
  have hsum : ∑ x : Fin k, Q (σ i) x * (π⁻¹).permMatrix ℝ x j = Q (σ i) (π j) := by
    rw [Finset.sum_eq_single (π j)]
    · simp
    · intro x _ hx
      have hne : (Equiv.symm π) x ≠ j := fun h ↦ hx ((Equiv.symm_apply_eq π).mp h)
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ (π j)))
  rw [hsum, rowSelect_apply, mul_comm]

/-- The signed and permuted boundary-row state `signedPermBoundaryState hm Q π s` equals the
boundary-row state of the column-permuted and column-signed matrix
`Q * π⁻¹.permMatrix ℝ * Matrix.diagonal s`. -/
theorem signedPermBoundaryState_eq_boundaryStateOf_mul {m k : ℕ} (hm : 0 < m)
    (Q : Matrix (Fin m) (Fin k) ℝ) (π : Equiv.Perm (Fin k)) (s : Fin k → ℝ) :
    signedPermBoundaryState hm Q π s =
      boundaryStateOf hm (Q * (π⁻¹).permMatrix ℝ * Matrix.diagonal s) := by
  ext j
  · have h := (rowSelect_mul_perm_diag Q π s id ⟨0, hm⟩ j).symm
    simp only [rowSelect_apply, id_eq] at h
    simp only [signedPermBoundaryState_lo, boundaryStateOf_lo, blo_apply]
    exact h
  · have h :=
      (rowSelect_mul_perm_diag Q π s id ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ j).symm
    simp only [rowSelect_apply, id_eq] at h
    simp only [signedPermBoundaryState_hi, boundaryStateOf_hi, bhi_apply]
    exact h

end RowSelectionAlgebra

/-! ### Block-diagonal orthogonal matrices, boundary-row recurrence, and split reduction -/

section BlockDiagAndSplit

/-- Block-diagonal matrix `Q_L ⊕ Q_R` reindexed onto `Fin (nL + nR) × Fin (kL + kR)`. -/
def blockDiagMatrix {nL kL nR kR : ℕ} (Q_L : Matrix (Fin nL) (Fin kL) ℝ)
    (Q_R : Matrix (Fin nR) (Fin kR) ℝ) : Matrix (Fin (nL + nR)) (Fin (kL + kR)) ℝ :=
  (Matrix.fromBlocks Q_L 0 0 Q_R).reindex finSumFinEquiv finSumFinEquiv

theorem blockDiagMatrix_def {nL kL nR kR : ℕ} (Q_L : Matrix (Fin nL) (Fin kL) ℝ)
    (Q_R : Matrix (Fin nR) (Fin kR) ℝ) :
    blockDiagMatrix Q_L Q_R =
      (Matrix.fromBlocks Q_L 0 0 Q_R).reindex finSumFinEquiv finSumFinEquiv := by rfl

@[simp, grind =] theorem blockDiagMatrix_castAdd_castAdd {nL kL nR kR : ℕ}
    (Q_L : Matrix (Fin nL) (Fin kL) ℝ) (Q_R : Matrix (Fin nR) (Fin kR) ℝ)
    (i : Fin nL) (j : Fin kL) :
    blockDiagMatrix Q_L Q_R (Fin.castAdd nR i) (Fin.castAdd kR j) = Q_L i j := by
  simp [blockDiagMatrix_def]

@[simp, grind =] theorem blockDiagMatrix_castAdd_natAdd {nL kL nR kR : ℕ}
    (Q_L : Matrix (Fin nL) (Fin kL) ℝ) (Q_R : Matrix (Fin nR) (Fin kR) ℝ)
    (i : Fin nL) (j : Fin kR) :
    blockDiagMatrix Q_L Q_R (Fin.castAdd nR i) (Fin.natAdd kL j) = 0 := by
  simp [blockDiagMatrix_def]

@[simp, grind =] theorem blockDiagMatrix_natAdd_castAdd {nL kL nR kR : ℕ}
    (Q_L : Matrix (Fin nL) (Fin kL) ℝ) (Q_R : Matrix (Fin nR) (Fin kR) ℝ)
    (i : Fin nR) (j : Fin kL) :
    blockDiagMatrix Q_L Q_R (Fin.natAdd nL i) (Fin.castAdd kR j) = 0 := by
  simp [blockDiagMatrix_def]

@[simp, grind =] theorem blockDiagMatrix_natAdd_natAdd {nL kL nR kR : ℕ}
    (Q_L : Matrix (Fin nL) (Fin kL) ℝ) (Q_R : Matrix (Fin nR) (Fin kR) ℝ)
    (i : Fin nR) (j : Fin kR) :
    blockDiagMatrix Q_L Q_R (Fin.natAdd nL i) (Fin.natAdd kL j) = Q_R i j := by
  simp [blockDiagMatrix_def]

/-- Transpose of `blockDiagMatrix Q_L Q_R` equals `blockDiagMatrix Q_Lᵀ Q_Rᵀ`. -/
@[simp, grind =] theorem blockDiagMatrix_transpose {nL kL nR kR : ℕ}
    (Q_L : Matrix (Fin nL) (Fin kL) ℝ) (Q_R : Matrix (Fin nR) (Fin kR) ℝ) :
    (blockDiagMatrix Q_L Q_R).transpose = blockDiagMatrix Q_L.transpose Q_R.transpose := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

/-- Product of two compatible block-diagonal matrices is the block-diagonal matrix of their
block products. -/
theorem blockDiagMatrix_mul {nL mL kL nR mR kR : ℕ}
    (A_L : Matrix (Fin nL) (Fin mL) ℝ) (A_R : Matrix (Fin nR) (Fin mR) ℝ)
    (B_L : Matrix (Fin mL) (Fin kL) ℝ) (B_R : Matrix (Fin mR) (Fin kR) ℝ) :
    blockDiagMatrix A_L A_R * blockDiagMatrix B_L B_R =
      blockDiagMatrix (A_L * B_L) (A_R * B_R) := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]

/-- Block-diagonal combination of two identity matrices is the identity matrix. -/
@[simp, grind =] theorem blockDiagMatrix_one (nL nR : ℕ) :
    blockDiagMatrix (1 : Matrix (Fin nL) (Fin nL) ℝ) (1 : Matrix (Fin nR) (Fin nR) ℝ) = 1 := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · simp [Matrix.one_apply, Fin.ext_iff]
  · simp only [blockDiagMatrix_castAdd_natAdd]
    symm
    exact Matrix.one_apply_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
  · simp only [blockDiagMatrix_natAdd_castAdd]
    symm
    exact Matrix.one_apply_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
  · simp [Matrix.one_apply, Fin.ext_iff]

/-- Block-diagonal combination of two real orthogonal matrices belongs to
`Matrix.orthogonalGroup (Fin (nL + nR)) ℝ`. -/
theorem blockDiagMatrix_mem_orthogonalGroup {nL nR : ℕ}
    {Q_L : Matrix (Fin nL) (Fin nL) ℝ} {Q_R : Matrix (Fin nR) (Fin nR) ℝ}
    (hL : Q_L ∈ Matrix.orthogonalGroup (Fin nL) ℝ)
    (hR : Q_R ∈ Matrix.orthogonalGroup (Fin nR) ℝ) :
    blockDiagMatrix Q_L Q_R ∈ Matrix.orthogonalGroup (Fin (nL + nR)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff] at hL hR ⊢
  rw [blockDiagMatrix_transpose, blockDiagMatrix_mul, hL, hR, blockDiagMatrix_one]

/-- Local boundary-row state recurrence across a block-diagonal merge: for nonempty child blocks
`Q_L` and `Q_R` and any local transform `S`, the parent boundary state
`boundaryStateOf _ (blockDiagMatrix Q_L Q_R * S)` depends solely on `(boundaryStateOf hnL Q_L).lo`,
`(boundaryStateOf hnR Q_R).hi`, and `S`. -/
theorem boundaryStateOf_blockDiag_mul {nL kL nR kR m : ℕ} (hnL : 0 < nL) (hnR : 0 < nR)
    (Q_L : Matrix (Fin nL) (Fin kL) ℝ) (Q_R : Matrix (Fin nR) (Fin kR) ℝ)
    (S : Matrix (Fin (kL + kR)) (Fin m) ℝ) :
    boundaryStateOf (Nat.add_pos_left hnL nR) (blockDiagMatrix Q_L Q_R * S) =
      ⟨S.transpose.mulVec (Fin.append (boundaryStateOf hnL Q_L).lo (0 : Fin kR → ℝ)),
        S.transpose.mulVec (Fin.append (0 : Fin kL → ℝ) (boundaryStateOf hnR Q_R).hi)⟩ := by
  ext j
  · dsimp only
    have h0 : (⟨0, Nat.add_pos_left hnL nR⟩ : Fin (nL + nR)) = Fin.castAdd nR ⟨0, hnL⟩ := by
      ext; rfl
    rw [boundaryStateOf_lo, blo_apply, h0, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun tL _ ↦ ?_
      change blockDiagMatrix Q_L Q_R (Fin.castAdd nR ⟨0, hnL⟩) (Fin.castAdd kR tL) *
          S (Fin.castAdd kR tL) j =
        S.transpose j (Fin.castAdd kR tL) *
          Fin.append (boundaryStateOf hnL Q_L).lo (0 : Fin kR → ℝ) (Fin.castAdd kR tL)
      rw [blockDiagMatrix_castAdd_castAdd, Matrix.transpose_apply, Fin.append_left,
        boundaryStateOf_lo, blo_apply, mul_comm]
    · refine Finset.sum_congr rfl fun tR _ ↦ ?_
      change blockDiagMatrix Q_L Q_R (Fin.castAdd nR ⟨0, hnL⟩) (Fin.natAdd kL tR) *
          S (Fin.natAdd kL tR) j =
        S.transpose j (Fin.natAdd kL tR) *
          Fin.append (boundaryStateOf hnL Q_L).lo (0 : Fin kR → ℝ) (Fin.natAdd kL tR)
      rw [blockDiagMatrix_castAdd_natAdd, Fin.append_right, Pi.zero_apply, zero_mul, mul_zero]
  · dsimp only
    have hlast : (⟨nL + nR - 1, Nat.sub_lt (Nat.add_pos_left hnL nR) zero_lt_one⟩ :
        Fin (nL + nR)) = Fin.natAdd nL ⟨nR - 1, Nat.sub_lt hnR zero_lt_one⟩ := by
      ext; dsimp; omega
    rw [boundaryStateOf_hi, bhi_apply, hlast, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun tL _ ↦ ?_
      change blockDiagMatrix Q_L Q_R
          (Fin.natAdd nL ⟨nR - 1, Nat.sub_lt hnR zero_lt_one⟩) (Fin.castAdd kR tL) *
          S (Fin.castAdd kR tL) j =
        S.transpose j (Fin.castAdd kR tL) *
          Fin.append (0 : Fin kL → ℝ) (boundaryStateOf hnR Q_R).hi (Fin.castAdd kR tL)
      rw [blockDiagMatrix_natAdd_castAdd, Fin.append_left, Pi.zero_apply, zero_mul, mul_zero]
    · refine Finset.sum_congr rfl fun tR _ ↦ ?_
      change blockDiagMatrix Q_L Q_R
          (Fin.natAdd nL ⟨nR - 1, Nat.sub_lt hnR zero_lt_one⟩) (Fin.natAdd kL tR) *
          S (Fin.natAdd kL tR) j =
        S.transpose j (Fin.natAdd kL tR) *
          Fin.append (0 : Fin kL → ℝ) (boundaryStateOf hnR Q_R).hi (Fin.natAdd kL tR)
      rw [blockDiagMatrix_natAdd_natAdd, Matrix.transpose_apply, Fin.append_right,
        boundaryStateOf_hi, bhi_apply, mul_comm]

/-- Boundary sufficiency: transforming the rank-one split coupling vector
`splitCouplingVec hnL hnR signL` by `(blockDiagMatrix Q_L Q_R)ᵀ` produces
`Fin.append (fun j ↦ signL * bhi hnL Q_L j) (blo hnR Q_R)`, depending solely on the last row of
`Q_L` and the first row of `Q_R`. -/
theorem boundary_sufficiency {nL kL nR kR : ℕ} (hnL : 0 < nL) (hnR : 0 < nR)
    (Q_L : Matrix (Fin nL) (Fin kL) ℝ) (Q_R : Matrix (Fin nR) (Fin kR) ℝ)
    (signL : ℝ := 1) :
    (blockDiagMatrix Q_L Q_R).transpose.mulVec (splitCouplingVec hnL hnR signL) =
      Fin.append (fun j ↦ signL * bhi hnL Q_L j) (blo hnR Q_R) := by
  ext c
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  set iLast : Fin nL := ⟨nL - 1, Nat.sub_lt hnL zero_lt_one⟩
  set jFirst : Fin nR := ⟨0, hnR⟩
  induction c using Fin.addCases with
  | left cL =>
      rw [Fin.append_left]
      have hL : ∑ x : Fin nL,
          (blockDiagMatrix Q_L Q_R).transpose (Fin.castAdd kR cL)
            (finSumFinEquiv (Sum.inl x)) *
            splitCouplingVec hnL hnR signL (finSumFinEquiv (Sum.inl x)) =
          signL * bhi hnL Q_L cL := by
        rw [Finset.sum_eq_single iLast]
        · change (blockDiagMatrix Q_L Q_R).transpose (Fin.castAdd kR cL) (Fin.castAdd nR iLast) *
            splitCouplingVec hnL hnR signL (Fin.castAdd nR iLast) = signL * bhi hnL Q_L cL
          rw [Matrix.transpose_apply, blockDiagMatrix_castAdd_castAdd, splitCouplingVec_castAdd]
          simp [iLast, mul_comm]
        · intro x _ hx
          change (blockDiagMatrix Q_L Q_R).transpose (Fin.castAdd kR cL) (Fin.castAdd nR x) *
            splitCouplingVec hnL hnR signL (Fin.castAdd nR x) = 0
          rw [splitCouplingVec_castAdd]; simp [iLast, hx]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ iLast))
      have hR : ∑ y : Fin nR,
          (blockDiagMatrix Q_L Q_R).transpose (Fin.castAdd kR cL)
            (finSumFinEquiv (Sum.inr y)) *
            splitCouplingVec hnL hnR signL (finSumFinEquiv (Sum.inr y)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp
      rw [hL, hR, add_zero]
  | right cR =>
      rw [Fin.append_right]
      have hL : ∑ x : Fin nL,
          (blockDiagMatrix Q_L Q_R).transpose (Fin.natAdd kL cR)
            (finSumFinEquiv (Sum.inl x)) *
            splitCouplingVec hnL hnR signL (finSumFinEquiv (Sum.inl x)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp
      have hR : ∑ y : Fin nR,
          (blockDiagMatrix Q_L Q_R).transpose (Fin.natAdd kL cR)
            (finSumFinEquiv (Sum.inr y)) *
            splitCouplingVec hnL hnR signL (finSumFinEquiv (Sum.inr y)) =
          blo hnR Q_R cR := by
        rw [Finset.sum_eq_single jFirst]
        · change (blockDiagMatrix Q_L Q_R).transpose (Fin.natAdd kL cR) (Fin.natAdd nL jFirst) *
            splitCouplingVec hnL hnR signL (Fin.natAdd nL jFirst) = blo hnR Q_R cR
          rw [Matrix.transpose_apply, blockDiagMatrix_natAdd_natAdd, splitCouplingVec_natAdd]
          simp [jFirst]
        · intro y _ hy
          change (blockDiagMatrix Q_L Q_R).transpose (Fin.natAdd kL cR) (Fin.natAdd nL y) *
            splitCouplingVec hnL hnR signL (Fin.natAdd nL y) = 0
          rw [splitCouplingVec_natAdd]; simp [jFirst, hy]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ jFirst))
      rw [hL, hR, zero_add]

/-- Boundary-row invariance of the secular merge vector: any two pairs of child eigenvector
blocks `(Q_L, Q_R)` and `(Q_L', Q_R')` sharing `bhi(Q_L) = bhi(Q_L')` and `blo(Q_R) = blo(Q_R')`
induce identical secular merge vectors. -/
theorem secularVec_eq_of_boundary_eq {nL kL nR kR : ℕ} (hnL : 0 < nL) (hnR : 0 < nR)
    {Q_L Q_L' : Matrix (Fin nL) (Fin kL) ℝ} {Q_R Q_R' : Matrix (Fin nR) (Fin kR) ℝ}
    (hL : bhi hnL Q_L = bhi hnL Q_L') (hR : blo hnR Q_R = blo hnR Q_R') (signL : ℝ := 1) :
    (blockDiagMatrix Q_L Q_R).transpose.mulVec (splitCouplingVec hnL hnR signL) =
      (blockDiagMatrix Q_L' Q_R').transpose.mulVec (splitCouplingVec hnL hnR signL) := by
  rw [boundary_sufficiency hnL hnR Q_L Q_R signL,
    boundary_sufficiency hnL hnR Q_L' Q_R' signL, hL, hR]

private theorem transpose_mul_vecMulVec_mul {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ)
    (u : Fin m → ℝ) :
    Q.transpose * Matrix.vecMulVec u u * Q =
      Matrix.vecMulVec (Q.transpose.mulVec u) (Q.transpose.mulVec u) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, Matrix.mulVec, dotProduct,
    dotProduct]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun (b : Fin m) _ ↦ by ring

private theorem blockDiagMatrix_conj_diagonal {nL nR : ℕ}
    {T_L Q_L : Matrix (Fin nL) (Fin nL) ℝ} {T_R Q_R : Matrix (Fin nR) (Fin nR) ℝ}
    {Λ_L : Fin nL → ℝ} {Λ_R : Fin nR → ℝ}
    (hL : Q_L.transpose * T_L * Q_L = Matrix.diagonal Λ_L)
    (hR : Q_R.transpose * T_R * Q_R = Matrix.diagonal Λ_R) :
    (blockDiagMatrix Q_L Q_R).transpose * blockDiagMatrix T_L T_R * blockDiagMatrix Q_L Q_R =
      Matrix.diagonal (Fin.append Λ_L Λ_R) := by
  rw [blockDiagMatrix_transpose, blockDiagMatrix_mul, blockDiagMatrix_mul, hL, hR]
  ext i j
  induction i using Fin.addCases with
  | left iL =>
      induction j using Fin.addCases with
      | left jL =>
          rw [blockDiagMatrix_castAdd_castAdd]
          by_cases hij : iL = jL
          · subst hij; simp
          · rw [Matrix.diagonal_apply_ne _ hij,
              Matrix.diagonal_apply_ne _ (fun h ↦ hij (Fin.castAdd_injective nL nR h))]
      | right jR =>
          rw [blockDiagMatrix_castAdd_natAdd, Matrix.diagonal_apply_ne _
            (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
  | right iR =>
      induction j using Fin.addCases with
      | left jL =>
          rw [blockDiagMatrix_natAdd_castAdd, Matrix.diagonal_apply_ne _
            (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
      | right jR =>
          rw [blockDiagMatrix_natAdd_natAdd]
          by_cases hij : iR = jR
          · subst hij; simp
          · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _
              (fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h)))]

/-- Orthogonal reduction of a rank-one tridiagonal split: if `Q_Lᵀ T_L Q_L = diag(Λ_L)` and
`Q_Rᵀ T_R Q_R = diag(Λ_R)`, then conjugating `dcSplitMatrix T_L T_R hnL hnR ρ signL` by
`blockDiagMatrix Q_L Q_R` yields `secularMatrix` with concatenated poles `Fin.append Λ_L Λ_R`
and merge vector `Fin.append (fun j ↦ signL * bhi hnL Q_L j) (blo hnR Q_R)`. -/
theorem dcSplit_orthogonal_reduction {nL nR : ℕ} (hnL : 0 < nL) (hnR : 0 < nR)
    {T_L Q_L : Matrix (Fin nL) (Fin nL) ℝ} {T_R Q_R : Matrix (Fin nR) (Fin nR) ℝ}
    {Λ_L : Fin nL → ℝ} {Λ_R : Fin nR → ℝ} (ρ : ℝ) (signL : ℝ := 1)
    (hL : Q_L.transpose * T_L * Q_L = Matrix.diagonal Λ_L)
    (hR : Q_R.transpose * T_R * Q_R = Matrix.diagonal Λ_R) :
    (blockDiagMatrix Q_L Q_R).transpose *
        dcSplitMatrix T_L T_R hnL hnR ρ signL *
        blockDiagMatrix Q_L Q_R =
      secularMatrix
        ⟨Fin.append Λ_L Λ_R,
          Fin.append (fun j ↦ signL * bhi hnL Q_L j) (blo hnR Q_R),
          ρ⟩ := by
  rw [dcSplitMatrix_def T_L T_R hnL hnR ρ signL, ← blockDiagMatrix_def, secularMatrix_def]
  set Q := blockDiagMatrix Q_L Q_R
  set u := splitCouplingVec hnL hnR signL
  rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [blockDiagMatrix_conj_diagonal hL hR, transpose_mul_vecMulVec_mul Q u,
    boundary_sufficiency hnL hnR Q_L Q_R signL]

/-- The rank-one split matrix `dcSplitMatrix T_L T_R hnL hnR ρ signL` is tridiagonal whenever
`T_L` and `T_R` are tridiagonal. -/
theorem dcSplitMatrix_isTridiagonal {nL nR : ℕ} (hnL : 0 < nL) (hnR : 0 < nR)
    {T_L : Matrix (Fin nL) (Fin nL) ℝ} {T_R : Matrix (Fin nR) (Fin nR) ℝ}
    (hL : T_L.IsTridiagonal) (hR : T_R.IsTridiagonal) (ρ : ℝ) (signL : ℝ := 1) :
    (dcSplitMatrix T_L T_R hnL hnR ρ signL).IsTridiagonal := by
  rw [Matrix.isTridiagonal_iff] at hL hR ⊢
  intro i j hij
  rw [dcSplitMatrix_def T_L T_R hnL hnR ρ signL, ← blockDiagMatrix_def, Matrix.add_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  induction i using Fin.addCases with
  | left iL =>
      induction j using Fin.addCases with
      | left jL =>
          simp only [Fin.val_castAdd] at hij
          rw [blockDiagMatrix_castAdd_castAdd, splitCouplingVec_castAdd, splitCouplingVec_castAdd,
            hL iL jL hij, zero_add]
          split_ifs with hi hj
          · subst hi hj; omega
          all_goals simp
      | right jR =>
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hij
          rw [blockDiagMatrix_castAdd_natAdd, splitCouplingVec_castAdd, splitCouplingVec_natAdd,
            zero_add]
          split_ifs with hi hj
          · subst hi hj; simp at hij; omega
          all_goals simp
  | right iR =>
      induction j using Fin.addCases with
      | left jL =>
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hij
          rw [blockDiagMatrix_natAdd_castAdd, splitCouplingVec_natAdd, splitCouplingVec_castAdd,
            zero_add]
          split_ifs with hi hj
          · subst hi hj; simp at hij; omega
          all_goals simp
      | right jR =>
          simp only [Fin.val_natAdd] at hij
          rw [blockDiagMatrix_natAdd_natAdd, splitCouplingVec_natAdd, splitCouplingVec_natAdd,
            hR iR jR (by omega), zero_add]
          split_ifs with hi hj
          · subst hi hj; omega
          all_goals simp

/-- The rank-one split matrix `dcSplitMatrix T_L T_R hnL hnR ρ signL` is real symmetric
(`Matrix.IsHermitian`) whenever `T_L` and `T_R` are real symmetric. -/
theorem dcSplitMatrix_isHermitian {nL nR : ℕ} (hnL : 0 < nL) (hnR : 0 < nR)
    {T_L : Matrix (Fin nL) (Fin nL) ℝ} {T_R : Matrix (Fin nR) (Fin nR) ℝ}
    (hL : T_L.IsHermitian) (hR : T_R.IsHermitian) (ρ : ℝ) (signL : ℝ := 1) :
    (dcSplitMatrix T_L T_R hnL hnR ρ signL).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    dcSplitMatrix_def T_L T_R hnL hnR ρ signL, ← blockDiagMatrix_def,
    Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_vecMulVec]
  congr 1
  rw [blockDiagMatrix_transpose]
  have hLt : T_L.transpose = T_L := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hL
  have hRt : T_R.transpose = T_R := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hR
  rw [hLt, hRt]

end BlockDiagAndSplit

/-! ### Active secular root eigenpair identity -/

section SecularEigenpair

/-- For any secular problem `P` with nonzero merge vector `P.vec ≠ 0` and any root `lam`
distinct from all poles (`∀ i, P.poles i - lam ≠ 0`) satisfying `secularFun P lam = 0`, the
vector `secularEigenvector P lam` is a unit-norm eigenvector of `secularMatrix P` with
eigenvalue `lam`. -/
theorem secularMatrix_mulVec_secularEigenvector {K : ℕ} {P : SecularProblem K} {lam : ℝ}
    (hz : P.vec ≠ 0) (hpoles : ∀ i : Fin K, P.poles i - lam ≠ 0)
    (hsec : secularFun P lam = 0) :
    (secularMatrix P).mulVec (secularEigenvector P lam) = lam • secularEigenvector P lam ∧
      ‖WithLp.toLp 2 (secularEigenvector P lam)‖ = 1 := by
  set w : Fin K → ℝ := fun j ↦ P.vec j / (P.poles j - lam)
  have hw_ne : WithLp.toLp 2 w ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
    exact fun h0 ↦ div_ne_zero hi₀ (hpoles i₀) (congrFun (congrArg WithLp.ofLp h0) i₀)
  have hnorm_ne : ‖WithLp.toLp 2 w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
  have hnorm_pos : 0 < ‖WithLp.toLp 2 w‖ := norm_pos_iff.mpr hw_ne
  have hmulVec_w : (secularMatrix P).mulVec w = lam • w := by
    ext i
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ k : Fin K,
        secularMatrix P i k * w k =
          (if i = k then P.poles i * w k else 0) +
            P.rho * P.vec i * (P.vec k ^ 2 / (P.poles k - lam)) := by
      intro k
      rw [secularMatrix_apply]
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte, w]; ring
      · simp only [hik, ↓reduceIte, zero_add, w]; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdiag : ∑ k : Fin K, (if i = k then P.poles i * w k else 0) = P.poles i * w i := by simp
    rw [hdiag]
    have hwi : P.poles i * w i = P.vec i + lam * w i := by
      dsimp only [w]
      calc P.poles i * (P.vec i / (P.poles i - lam))
          = (P.poles i - lam) * (P.vec i / (P.poles i - lam)) +
              lam * (P.vec i / (P.poles i - lam)) := by ring
        _ = P.vec i + lam * (P.vec i / (P.poles i - lam)) := by
              rw [mul_div_cancel₀ _ (hpoles i)]
    rw [hwi]
    have hsec' : 1 + P.rho * ∑ k : Fin K, P.vec k ^ 2 / (P.poles k - lam) = 0 := by
      rwa [secularFun_def] at hsec
    calc P.vec i + lam * w i + P.rho * P.vec i * ∑ k : Fin K, P.vec k ^ 2 / (P.poles k - lam)
        = P.vec i * (1 + P.rho * ∑ k : Fin K, P.vec k ^ 2 / (P.poles k - lam)) + lam * w i := by
            ring
      _ = P.vec i * 0 + lam * w i := by rw [hsec']
      _ = lam * w i := by ring
  have heig_eq : secularEigenvector P lam = (‖WithLp.toLp 2 w‖)⁻¹ • w := by
    ext i
    rw [secularEigenvector_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only [w]
    rw [div_eq_inv_mul]
  refine ⟨?_, ?_⟩
  · rw [heig_eq, Matrix.mulVec_smul, hmulVec_w, smul_comm]
  · have hlp_eq : WithLp.toLp 2 (secularEigenvector P lam) =
        (‖WithLp.toLp 2 w‖)⁻¹ • WithLp.toLp 2 w := by
      rw [heig_eq]
      rfl
    rw [hlp_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hnorm_pos)),
      inv_mul_cancel₀ hnorm_ne]

end SecularEigenpair

end Papers.arxiv_2605_26599
