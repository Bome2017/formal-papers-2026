module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boon Suan Ho, "The Ferrers bound for
   spanning trees in bipartite graphs", arXiv:2603.17997, https://arxiv.org/abs/2603.17997.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Kirchhoff's Matrix-Tree Theorem, Schur Complement, and Rank-One Laplacian Identities

Provides the determinant, adjugate, and characteristic-polynomial bridge lemmas in Lean with
standard axioms:
1. Equivalence between `SimpleGraph.weightedLapMatrix` with unit weights and
   `SimpleGraph.lapMatrix`, cofactor formula for spanning trees, symmetric cofactor identity for
   single-vertex-deleted minors, and Kirchhoff's matrix-tree theorem.
2. The Schur complement determinant formula and the adjugate of a block-diagonal matrix.
3. Determinant and characteristic polynomial of rank-one all-ones perturbations of zero-row-sum,
   zero-column-sum real matrices.

## Main declarations

- `weightedLapMatrix_one_eq_lapMatrix`: unit-weight `weightedLapMatrix` equals `lapMatrix`.
- `adjugate_lapMatrix_eq_card_spanningTree`: every cofactor of `G.lapMatrix R` equals
  `Fintype.card G.SpanningTree`.
- `det_submatrix_ne_eq_adjugate`: determinant of deleting row and column `r` from `A` equals
  `A.adjugate r r`.
- `kirchhoff_matrix_tree`: deleted minor determinant of `H.lapMatrix ℝ` equals
  `Fintype.card H.SpanningTree`.
- `kirchhoff_matrix_tree_independent`: deleted minor determinant of `H.lapMatrix ℝ` is
  independent of the deleted vertex.
- `schur_complement_det`: Schur complement determinant formula `(fromBlocks U V W Z).det`.
- `adjugate_fromBlocks_zero`: adjugate of a `2 × 2` block-diagonal matrix `fromBlocks A 0 0 B`.
- `det_add_smul_allOnes_eq_of_sum_zero`: determinant of `A + t • J` when `A` has zero row and
  column sums.
- `charpoly_add_smul_allOnes_of_sum_zero`: characteristic polynomial relation between `A + t • J`
  and `A` when `A` has zero row and column sums.

## Source correspondence

`ferrers.tex`:
- `\label{thm:kirchhoff}`: `weightedLapMatrix_one_eq_lapMatrix`,
  `adjugate_lapMatrix_eq_card_spanningTree`, `det_submatrix_ne_eq_adjugate`,
  `kirchhoff_matrix_tree`, `kirchhoff_matrix_tree_independent`.
- `\label{prop:schur-complement}`: `schur_complement_det`.
- `\label{prop:reduction}` (and rank-one shift / block-adjugate ingredients):
  `adjugate_fromBlocks_zero`, `det_add_smul_allOnes_eq_of_sum_zero`,
  `charpoly_add_smul_allOnes_of_sum_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_17997

/-! ### Kirchhoff's Matrix-Tree Theorem for `SimpleGraph.lapMatrix` -/

section Kirchhoff

/-- For any simple graph `G` on a finite vertex type, the unit-weight `weightedLapMatrix`
coincides with Mathlib's `SimpleGraph.lapMatrix`. -/
theorem weightedLapMatrix_one_eq_lapMatrix {V R : Type*} [Fintype V] [DecidableEq V] [Ring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph.weightedLapMatrix G (fun _ _ ↦ (1 : R)) = G.lapMatrix R := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [SimpleGraph.weightedLapMatrix_def, Matrix.of_apply, ite_eq_left rfl]
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
      Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.of_apply, G.degree_eq_sum_if_adj]
    have hloop : (if G.Adj i i then (1 : R) else 0) = 0 := by simp
    rw [hloop, sub_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [G.adj_comm]
  · rw [SimpleGraph.weightedLapMatrix_apply_of_ne G _ hij]
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
      Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, Matrix.of_apply, zero_sub]
    by_cases hadj : G.Adj i j <;> simp [hadj]

/-- Over any commutative ring `R`, every entry of `(G.lapMatrix R).adjugate` equals the number
of spanning trees of `G`. -/
theorem adjugate_lapMatrix_eq_card_spanningTree {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    (G.lapMatrix R).adjugate x y = (Fintype.card G.SpanningTree : R) := by
  rw [← weightedLapMatrix_one_eq_lapMatrix (R := R) G,
    SimpleGraph.adjugate_weightedLapMatrix_eq_sum_spanningTree G (fun _ _ ↦ rfl) x y]
  have hterm : ∀ F : G.SpanningTree,
      (∏ e ∈ F.toSimpleGraph.edgeFinsetClassical,
        SimpleGraph.sym2Weight (fun _ _ ↦ (1 : R)) e) = 1 := fun F ↦
    Finset.prod_eq_one fun e _ ↦ rfl
  simp [hterm]

/-- Deleting row `r` and column `r` from a square matrix `A` gives a principal minor whose
determinant equals the diagonal adjugate entry `A.adjugate r r`. -/
theorem det_submatrix_ne_eq_adjugate {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (r : ι) :
    (A.submatrix (Subtype.val : {x : ι // x ≠ r} → ι) Subtype.val).det = A.adjugate r r := by
  let e : {x : ι // x = r} ⊕ {x : ι // x ≠ r} ≃ ι := Equiv.sumCompl (· = r)
  let M : Matrix ι ι R := A.updateRow r (Pi.single r 1)
  have hM : M.submatrix e e =
      Matrix.fromBlocks (1 : Matrix {x : ι // x = r} {x : ι // x = r} R) 0
        (Matrix.of fun i j ↦ M i.1 j.1)
        (A.submatrix (Subtype.val : {x : ι // x ≠ r} → ι) Subtype.val) := by
    ext (i | i) (j | j)
    · have hi : i.1 = r := i.2
      have hj : j.1 = r := j.2
      have hij : i = j := Subtype.ext (hi.trans hj.symm)
      simp [M, e, hj, hij]
    · have hi : i.1 = r := i.2
      simp [M, e, hi, j.2]
    · simp [M, e]
    · simp [M, e, Matrix.updateRow_ne i.2]
  rw [Matrix.adjugate_apply, ← Matrix.det_submatrix_equiv_self e M, hM,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

/-- Kirchhoff's matrix-tree theorem: deleting row and column `r` from `H.lapMatrix ℝ` produces a
submatrix whose determinant equals the number of spanning trees of `H`. -/
theorem kirchhoff_matrix_tree {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (r : V) :
    ((H.lapMatrix ℝ).submatrix (Subtype.val : {v : V // v ≠ r} → V) Subtype.val).det =
      (Fintype.card H.SpanningTree : ℝ) := by
  rw [det_submatrix_ne_eq_adjugate, adjugate_lapMatrix_eq_card_spanningTree]

/-- The determinant of a single-vertex-deleted principal minor of `H.lapMatrix ℝ` is independent
of the deleted vertex. -/
theorem kirchhoff_matrix_tree_independent {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (r s : V) :
    ((H.lapMatrix ℝ).submatrix (Subtype.val : {v : V // v ≠ r} → V) Subtype.val).det =
      ((H.lapMatrix ℝ).submatrix (Subtype.val : {v : V // v ≠ s} → V) Subtype.val).det := by
  rw [kirchhoff_matrix_tree H r, kirchhoff_matrix_tree H s]

end Kirchhoff

/-! ### Schur Complement Determinant and Block-Diagonal Adjugate -/

section BlockMatrices

/-- Schur complement determinant formula for a `2 × 2` block matrix over a field whose
bottom-right block `Z` is a unit. -/
theorem schur_complement_det {m n α : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Field α]
    {U : Matrix m m α} {V : Matrix m n α} {W : Matrix n m α} {Z : Matrix n n α}
    (hZ : IsUnit Z) :
    (Matrix.fromBlocks U V W Z).det = Z.det * (U - V * Z⁻¹ * W).det := by
  obtain ⟨_⟩ := hZ.nonempty_invertible
  rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv]

/-- Adjugate of a `2 × 2` block-diagonal matrix `fromBlocks A 0 0 B` over any commutative ring,
valid without assuming invertibility or nonemptiness of the index types. -/
theorem adjugate_fromBlocks_zero {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R]
    (A : Matrix α α R) (B : Matrix β β R) :
    (Matrix.fromBlocks A 0 0 B).adjugate =
      Matrix.fromBlocks (B.det • A.adjugate) 0 0 (A.det • B.adjugate) := by
  let AX : Matrix α α (Polynomial R) :=
    A.map Polynomial.C + (Polynomial.X : Polynomial R) • (1 : Matrix α α (Polynomial R))
  let BX : Matrix β β (Polynomial R) :=
    B.map Polynomial.C + (Polynomial.X : Polynomial R) • (1 : Matrix β β (Polynomial R))
  let M : Matrix (α ⊕ β) (α ⊕ β) (Polynomial R) := Matrix.fromBlocks AX 0 0 BX
  let RHS : Matrix (α ⊕ β) (α ⊕ β) (Polynomial R) :=
    Matrix.fromBlocks (BX.det • AX.adjugate) 0 0 (AX.det • BX.adjugate)
  have hAX_reg : IsRegular AX.det := by
    refine Polynomial.Monic.isRegular ?_
    simpa [AX, Polynomial.Monic.def, add_comm] using
      Polynomial.leadingCoeff_det_X_one_add_C A
  have hBX_reg : IsRegular BX.det := by
    refine Polynomial.Monic.isRegular ?_
    simpa [BX, Polynomial.Monic.def, add_comm] using
      Polynomial.leadingCoeff_det_X_one_add_C B
  have hM_det : M.det = AX.det * BX.det := by
    simp [M]
  have hM_reg : IsRegular M :=
    Matrix.isRegular_of_isLeftRegular_det (hM_det ▸ hAX_reg.mul hBX_reg).left
  have hmul : M * RHS = M.det • (1 : Matrix (α ⊕ β) (α ⊕ β) (Polynomial R)) := by
    calc
      M * RHS = Matrix.fromBlocks (AX * (BX.det • AX.adjugate)) 0 0
          (BX * (AX.det • BX.adjugate)) := by
        simp [M, RHS, Matrix.fromBlocks_multiply]
      _ = Matrix.fromBlocks ((AX.det * BX.det) • (1 : Matrix α α (Polynomial R))) 0 0
          ((AX.det * BX.det) • (1 : Matrix β β (Polynomial R))) := by
        simp [Matrix.mul_adjugate, smul_smul, mul_comm]
      _ = M.det • (1 : Matrix (α ⊕ β) (α ⊕ β) (Polynomial R)) := by
        ext (i | i) (j | j) : 2
        · by_cases hij : i = j <;> simp [hM_det, hij]
        · simp
        · simp
        · by_cases hij : i = j <;> simp [hM_det, hij]
  have hMR : M.adjugate = RHS := by
    refine hM_reg.left ?_
    dsimp only
    rw [Matrix.mul_adjugate, hmul]
  let f : Polynomial R →+* R := Polynomial.evalRingHom 0
  have hfA : f.mapMatrix AX = A := by
    ext i j
    by_cases hij : i = j <;> simp [f, AX, hij]
  have hfB : f.mapMatrix BX = B := by
    ext i j
    by_cases hij : i = j <;> simp [f, BX, hij]
  have hRHS_map : f.mapMatrix RHS =
      Matrix.fromBlocks (B.det • A.adjugate) 0 0 (A.det • B.adjugate) := by
    have hAdet : f AX.det = A.det := by
      rw [RingHom.map_det, hfA]
    have hBdet : f BX.det = B.det := by
      rw [RingHom.map_det, hfB]
    have hAadj : f.mapMatrix AX.adjugate = A.adjugate := by
      rw [RingHom.map_adjugate, hfA]
    have hBadj : f.mapMatrix BX.adjugate = B.adjugate := by
      rw [RingHom.map_adjugate, hfB]
    ext (i | i) (j | j)
    · have hi := congrFun (congrFun hAadj i) j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hi
      simp [RHS, hBdet, hi]
    · simp [RHS]
    · simp [RHS]
    · have hi := congrFun (congrFun hBadj i) j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hi
      simp [RHS, hAdet, hi]
  have hM_map : f.mapMatrix M = Matrix.fromBlocks A 0 0 B := by
    ext (i | i) (j | j)
    · by_cases hij : i = j <;> simp [M, AX, f, hij]
    · simp [M]
    · simp [M]
    · by_cases hij : i = j <;> simp [M, BX, f, hij]
  calc
    (Matrix.fromBlocks A 0 0 B).adjugate = (f.mapMatrix M).adjugate := by rw [hM_map]
    _ = f.mapMatrix M.adjugate := (RingHom.map_adjugate f M).symm
    _ = f.mapMatrix RHS := by rw [hMR]
    _ = Matrix.fromBlocks (B.det • A.adjugate) 0 0 (A.det • B.adjugate) := hRHS_map

end BlockMatrices

/-! ### Constant Row/Column Sums and Rank-One All-Ones Perturbations -/

section RankOnePerturbation

open scoped Matrix

private theorem det_add_smul_allOnes_of_const_sum {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (K : Matrix ι ι R) (s c mInv : R)
    (hm : (Fintype.card ι : R) * mInv = 1)
    (hrow : ∀ x, ∑ y, K x y = s) (hcol : ∀ y, ∑ x, K x y = s) (r : ι) :
    (K + c • Matrix.of (fun _ _ : ι ↦ (1 : R))).det =
      (Fintype.card ι : R) * (s + (Fintype.card ι : R) * c) *
        (K.submatrix (Subtype.val : {x : ι // x ≠ r} → ι) Subtype.val -
          (mInv * s) • Matrix.of (fun _ _ : {x : ι // x ≠ r} ↦ (1 : R))).det := by
  let ι' := {x : ι // x ≠ r}
  let e : Unit ⊕ ι' ≃ ι :=
    { toFun := Sum.elim (fun _ ↦ r) Subtype.val
      invFun := fun x ↦ if h : x = r then Sum.inl () else Sum.inr ⟨x, h⟩
      left_inv := fun x ↦ by
        rcases x with ⟨⟩ | ⟨x, hx⟩
        · simp
        · simp [hx]
      right_inv := fun x ↦ by
        by_cases h : x = r <;> simp [h] }
  let J : Matrix ι ι R := Matrix.of (fun _ _ ↦ 1)
  let J₂₂ : Matrix ι' ι' R := Matrix.of (fun _ _ ↦ 1)
  let K₂₂ : Matrix ι' ι' R := K.submatrix Subtype.val Subtype.val
  let M : Matrix ι ι R := K + c • J
  let M' : Matrix (Unit ⊕ ι') (Unit ⊕ ι') R := M.submatrix e e
  let M₁₁ : Matrix Unit Unit R := Matrix.of (fun _ _ ↦ M r r)
  let M₁₂ : Matrix Unit ι' R := Matrix.of (fun _ j ↦ M r j.1)
  let M₂₁ : Matrix ι' Unit R := Matrix.of (fun i _ ↦ M i.1 r)
  let M₂₂ : Matrix ι' ι' R := M.submatrix Subtype.val Subtype.val
  let u : Matrix Unit ι' R := Matrix.of (fun _ _ ↦ 1)
  let v : Matrix ι' Unit R := Matrix.of (fun _ _ ↦ 1)
  let E : Matrix (Unit ⊕ ι') (Unit ⊕ ι') R := Matrix.fromBlocks 1 u 0 1
  let F : Matrix (Unit ⊕ ι') (Unit ⊕ ι') R := Matrix.fromBlocks 1 0 (-mInv • v) 1
  let m : R := (Fintype.card ι : R)
  have hcard : (1 : R) + (Fintype.card ι' : R) = m := by
    have hnat : Fintype.card ι = 1 + Fintype.card ι' := by
      simpa using Fintype.card_congr e.symm
    simpa [m] using congrArg (Nat.cast : ℕ → R) hnat.symm
  have hsum_split : ∀ f : ι → R, f r + ∑ x : ι', f x.1 = ∑ x : ι, f x := fun f ↦ by
    simpa [e, Fintype.sum_sum_type] using Fintype.sum_equiv e (fun z ↦ f (e z)) f fun _ ↦ rfl
  have hMrow : ∀ x : ι, ∑ y : ι, M x y = s + m * c := fun x ↦ by
    simp [M, J, m, Finset.sum_add_distrib, hrow x, Finset.sum_const, nsmul_eq_mul]
  have hMcol : ∀ y : ι, ∑ x : ι, M x y = s + m * c := fun y ↦ by
    simp [M, J, m, Finset.sum_add_distrib, hcol y, Finset.sum_const, nsmul_eq_mul]
  have hM' : M' = Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ := by
    ext (i | i) (j | j) <;> rfl
  have hET : Eᵀ = Matrix.fromBlocks 1 0 v 1 := by
    have huT : uᵀ = v := by ext i j; rfl
    simp [E, Matrix.fromBlocks_transpose, huT]
  have hEM' : E * M' = Matrix.fromBlocks ((s + m * c) • (1 : Matrix Unit Unit R))
      ((s + m * c) • u) M₂₁ M₂₂ := by
    rw [hM', show E = Matrix.fromBlocks 1 u 0 1 from rfl, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, zero_add]
    congr 1
    · ext i j
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
      simp only [M₁₁, M₂₁, u, Matrix.of_apply, one_mul]
      exact (hsum_split (fun x ↦ M x r)).trans (hMcol r)
    · ext i j
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      simp only [M₁₂, M₂₂, u, Matrix.of_apply, Matrix.submatrix_apply, one_mul, mul_one]
      exact (hsum_split (fun x ↦ M x j.1)).trans (hMcol j.1)
  have hEME : E * M' * Eᵀ =
      Matrix.fromBlocks ((m * (s + m * c)) • (1 : Matrix Unit Unit R))
        ((s + m * c) • u) ((s + m * c) • v) M₂₂ := by
    rw [hEM', hET, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, zero_add]
    congr 1
    · ext i j
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, mul_one]
      simp only [Matrix.smul_apply, u, v, Matrix.of_apply, smul_eq_mul, mul_one,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← hcard]
      ring
    · ext i j
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      simp only [M₂₁, M₂₂, v, Matrix.of_apply, Matrix.submatrix_apply, mul_one]
      exact (hsum_split (fun y ↦ M i.1 y)).trans (hMrow i.1)
  have hFEME : F * (E * M' * Eᵀ) =
      Matrix.fromBlocks ((m * (s + m * c)) • (1 : Matrix Unit Unit R))
        ((s + m * c) • u) 0 (K₂₂ - (mInv * s) • J₂₂) := by
    rw [hEME, show F = Matrix.fromBlocks 1 0 (-mInv • v) 1 from rfl, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero]
    congr 1
    · ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.smul_apply,
        v, Matrix.of_apply, smul_eq_mul, mul_one, Matrix.one_apply_eq, Matrix.zero_apply]
      rw [show -mInv * (m * (s + m * c)) + (s + m * c) =
        -(m * mInv) * (s + m * c) + (s + m * c) by ring, hm]
      ring
    · ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.smul_apply,
        v, u, Matrix.of_apply, smul_eq_mul, mul_one,
        Matrix.sub_apply, M₂₂, M, J, K₂₂, J₂₂, Matrix.submatrix_apply]
      rw [show -mInv * (s + m * c) + (K i.1 j.1 + c) =
        K i.1 j.1 - mInv * s + c - (m * mInv) * c by ring, hm]
      ring
  have hdetF : F.det = 1 := by simp [F]
  have hdetE : E.det = 1 := by simp [E]
  have hdet_lhs : M.det = (F * (E * M' * Eᵀ)).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetF, hdetE,
      one_mul, one_mul, mul_one, Matrix.det_submatrix_equiv_self]
  rw [hdet_lhs, hFEME, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, m, K₂₂, J₂₂]
  convert rfl

/-- Determinant of `A + t • J` for a matrix `A : Matrix ι ι ℝ` whose rows and columns all sum
to `0`: it equals `|ι|² * t * A.adjugate r r`. -/
theorem det_add_smul_allOnes_eq_of_sum_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ}
    (hrow : ∀ x, ∑ y, A x y = 0) (hcol : ∀ y, ∑ x, A x y = 0) (t : ℝ) (r : ι) :
    (A + t • Matrix.of (fun _ _ : ι ↦ (1 : ℝ))).det =
      (Fintype.card ι : ℝ) ^ 2 * t * A.adjugate r r := by
  have hm_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := det_add_smul_allOnes_of_const_sum A 0 t (Fintype.card ι : ℝ)⁻¹
    (mul_inv_cancel₀ hm_ne) hrow hcol r
  rw [mul_zero, zero_smul, sub_zero, det_submatrix_ne_eq_adjugate A r, zero_add] at h
  rw [h]
  ring

/-- Characteristic polynomial relation for rank-one all-ones perturbations of a real matrix `A`
with zero row and column sums: `X * charpoly (A + t • J) = (X - C (|ι| * t)) * charpoly A`. -/
theorem charpoly_add_smul_allOnes_of_sum_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ}
    (hrow : ∀ x, ∑ y, A x y = 0) (hcol : ∀ y, ∑ x, A x y = 0) (t : ℝ) :
    Polynomial.X * (A + t • Matrix.of (fun _ _ : ι ↦ (1 : ℝ))).charpoly =
      (Polynomial.X - Polynomial.C ((Fintype.card ι : ℝ) * t)) * A.charpoly := by
  obtain ⟨r⟩ := ‹Nonempty ι›
  let K : Matrix ι ι (Polynomial ℝ) := A.charmatrix
  let J : Matrix ι ι (Polynomial ℝ) := Matrix.of (fun _ _ ↦ 1)
  let mInv : Polynomial ℝ := Polynomial.C ((Fintype.card ι : ℝ)⁻¹)
  have hm_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : (Fintype.card ι : Polynomial ℝ) * mInv = 1 := by
    dsimp only [mInv]
    rw [← Polynomial.C_eq_natCast, ← Polynomial.C_mul, mul_inv_cancel₀ hm_ne, Polynomial.C_1]
  have hKrow : ∀ x, ∑ y, K x y = Polynomial.X := fun x ↦ by
    have hdiag : ∑ y : ι, Matrix.diagonal (fun _ : ι ↦ (Polynomial.X : Polynomial ℝ)) x y =
        Polynomial.X := by
      simp [Matrix.diagonal_apply]
    have hC : ∑ y : ι, Polynomial.C (A x y) = 0 := by
      rw [← map_sum, hrow x, Polynomial.C_0]
    simp [K, Matrix.charmatrix, Matrix.scalar_apply, Finset.sum_sub_distrib, hdiag, hC]
  have hKcol : ∀ y, ∑ x, K x y = Polynomial.X := fun y ↦ by
    have hdiag : ∑ x : ι, Matrix.diagonal (fun _ : ι ↦ (Polynomial.X : Polynomial ℝ)) x y =
        Polynomial.X := by
      simp [Matrix.diagonal_apply]
    have hC : ∑ x : ι, Polynomial.C (A x y) = 0 := by
      rw [← map_sum, hcol y, Polynomial.C_0]
    simp [K, Matrix.charmatrix, Matrix.scalar_apply, Finset.sum_sub_distrib, hdiag, hC]
  have h0 := det_add_smul_allOnes_of_const_sum K Polynomial.X 0 mInv hm hKrow hKcol r
  have ht := det_add_smul_allOnes_of_const_sum K Polynomial.X (Polynomial.C (-t)) mInv hm
    hKrow hKcol r
  have hchA : A.charpoly = K.det := rfl
  have hchAt : (A + t • Matrix.of (fun _ _ : ι ↦ (1 : ℝ))).charpoly =
      (K + Polynomial.C (-t) • J).det := by
    simp only [Matrix.charpoly]
    congr 1
    ext i j : 2
    dsimp only [K, J, Matrix.charmatrix]
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one, map_add, map_neg]
    ring_nf
  rw [hchA, hchAt]
  rw [zero_smul, add_zero] at h0
  rw [h0, ht, Polynomial.C_neg, Polynomial.C_mul, Polynomial.C_eq_natCast]
  ring

end RankOnePerturbation

end Papers.arxiv_2603_17997
