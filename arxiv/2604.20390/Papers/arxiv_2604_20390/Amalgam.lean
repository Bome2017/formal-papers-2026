module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francis Brown, "Multivariable Vandermonde
   determinants, amalgams of matrices and Specht modules", arXiv:2604.20390v1,
   https://arxiv.org/abs/2604.20390v1, DOI: https://doi.org/10.1016/j.jalgebra.2025.03.040.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.Combinatorics.Young.Tableau
public import TauCeti.RepresentationTheory.Symmetric.RowColumnSubgroup
public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy

import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import TauCeti.RepresentationTheory.Symmetric.Factorization
import TauCeti.RepresentationTheory.Symmetric.Vanishing

/-!
# Matrix Amalgams, Rectangular Tableau Minors, and Hook Products

Formalization of the matrix amalgam $A \star B$, the Kronecker tensor-product special case,
rectangular Young tableau column minors, column-group sign covariance, and the rectangular
hook-length product identity from Francis Brown, *Multivariable Vandermonde determinants,
amalgams of matrices and Specht modules* (`arXiv:2604.20390v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Section 3.1 (Definition 3.1): `amalgamEquiv`, `amalgam` (`A ⋆ B`), `amalgam_apply`,
  `amalgam_map`, `amalgam_submatrix_left`.
* Section 3.2: `kroneckerLeftMatrix`, `kroneckerRightMatrix`,
  `amalgam_kronecker_submatrix_eq_kronecker`, `det_amalgam_kronecker`.
* Sections 3.3 and 3.5 (Notation 3.5): `rectColSubmatrix`, `rectColMinor`,
  `rectConjColSubmatrix`, `rectConjColMinor`, `rectColMinor_relabel_of_mem_colSubgroup`,
  `rectConjColMinor_relabel_of_mem_colSubgroup`.
* Sections 3.5 and 3.8 (Theorem 3.8 hook product $H_{m,n}$ and Kronecker minor check):
  `colSuperstandard_rectangle_apply`, `rectColMinor_kroneckerLeftMatrix`,
  `rectConjColMinor_kroneckerRightMatrix`, `brownHookProd`, `hookProd`,
  `brownHookProd_eq_hookProd`, `brownHookProd_two_two`, `brownHookProd_three_two`,
  `brownHookProd_three_three`.
-/

@[expose] public section

open scoped BigOperators Matrix Kronecker

namespace Papers.arxiv_2604_20390

open TauCeti

/-! ### 1. Column-Major Amalgam Indexing and Matrix Amalgams -/

/-- Column-major indexing equivalence `Fin m × Fin n ≃ Fin (m * n)` sending `(i, j)` to
`i + m * j`, matching Brown's Kronecker row-vector convention. -/
def amalgamEquiv (m n : ℕ) : Fin m × Fin n ≃ Fin (m * n) :=
  (Equiv.prodComm (Fin m) (Fin n)).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm n m)))

/-- Definitional unfolding of `amalgamEquiv`. -/
theorem amalgamEquiv_def (m n : ℕ) :
    amalgamEquiv m n =
      (Equiv.prodComm (Fin m) (Fin n)).trans
        (finProdFinEquiv.trans (finCongr (Nat.mul_comm n m))) := rfl

/-- The underlying natural value of `amalgamEquiv m n p` is `p.1.val + m * p.2.val`. -/
@[simp, grind =]
theorem val_amalgamEquiv {m n : ℕ} (p : Fin m × Fin n) :
    (amalgamEquiv m n p).val = p.1.val + m * p.2.val := rfl

private lemma val_amalgamEquiv_symm {m n : ℕ} (c : Fin (m * n)) :
    ((amalgamEquiv m n).symm c).1.val + m * ((amalgamEquiv m n).symm c).2.val = c.val := by
  rw [← val_amalgamEquiv ((amalgamEquiv m n).symm c)]
  exact congrArg Fin.val ((amalgamEquiv m n).apply_symm_apply c)

/-- The first coordinate of `(amalgamEquiv m n).symm c` has value `c.val % m`. -/
@[simp, grind =]
theorem amalgamEquiv_symm_fst_val {m n : ℕ} (c : Fin (m * n)) :
    ((amalgamEquiv m n).symm c).1.val = c.val % m := by
  rw [← val_amalgamEquiv_symm c, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ((amalgamEquiv m n).symm c).1.isLt]

/-- The second coordinate of `(amalgamEquiv m n).symm c` has value `c.val / m`. -/
@[simp, grind =]
theorem amalgamEquiv_symm_snd_val {m n : ℕ} (c : Fin (m * n)) :
    ((amalgamEquiv m n).symm c).2.val = c.val / m := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) ((amalgamEquiv m n).symm c).1.isLt
  rw [← val_amalgamEquiv_symm c, Nat.add_mul_div_left _ _ hm,
    Nat.div_eq_of_lt ((amalgamEquiv m n).symm c).1.isLt, Nat.zero_add]

/-- The **amalgamated matrix** $A \star B$ obtained by taking the column-major Kronecker product
of each row of `A` with the corresponding row of `B`. -/
def amalgam {m n : ℕ} {R : Type*} [Mul R]
    (A : Matrix (Fin (m * n)) (Fin m) R) (B : Matrix (Fin (m * n)) (Fin n) R) :
    Matrix (Fin (m * n)) (Fin (m * n)) R :=
  Matrix.of fun r c ↦ A r ((amalgamEquiv m n).symm c).1 * B r ((amalgamEquiv m n).symm c).2

/-- Infix notation `A ⋆ B` for matrix amalgamation inside `Papers.arxiv_2604_20390`. -/
scoped infixl:70 " ⋆ " => amalgam

/-- Definitional unfolding of `amalgam`. -/
theorem amalgam_def {m n : ℕ} {R : Type*} [Mul R]
    (A : Matrix (Fin (m * n)) (Fin m) R) (B : Matrix (Fin (m * n)) (Fin n) R) :
    A ⋆ B = Matrix.of fun r c ↦
      A r ((amalgamEquiv m n).symm c).1 * B r ((amalgamEquiv m n).symm c).2 := rfl

/-- Entrywise evaluation of `A ⋆ B`. -/
@[simp, grind =]
theorem amalgam_apply {m n : ℕ} {R : Type*} [Mul R] (A : Matrix (Fin (m * n)) (Fin m) R)
    (B : Matrix (Fin (m * n)) (Fin n) R) (r c : Fin (m * n)) :
    (A ⋆ B) r c = A r ((amalgamEquiv m n).symm c).1 * B r ((amalgamEquiv m n).symm c).2 := rfl

/-- Entrywise evaluation of `A ⋆ B` at a column `amalgamEquiv m n (i, j)`. -/
theorem amalgam_apply_equiv {m n : ℕ} {R : Type*} [Mul R] (A : Matrix (Fin (m * n)) (Fin m) R)
    (B : Matrix (Fin (m * n)) (Fin n) R) (r : Fin (m * n)) (i : Fin m) (j : Fin n) :
    (A ⋆ B) r (amalgamEquiv m n (i, j)) = A r i * B r j := by simp

/-- Functoriality of matrix amalgamation under a ring homomorphism. -/
theorem amalgam_map {m n : ℕ} {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) (A : Matrix (Fin (m * n)) (Fin m) R) (B : Matrix (Fin (m * n)) (Fin n) R) :
    (A ⋆ B).map f = A.map f ⋆ B.map f := by ext r c; simp

/-- Row reindexing commutes with matrix amalgamation. -/
theorem amalgam_submatrix_left {m n : ℕ} {R : Type*} [Mul R]
    (A : Matrix (Fin (m * n)) (Fin m) R) (B : Matrix (Fin (m * n)) (Fin n) R)
    (σ : Fin (m * n) → Fin (m * n)) :
    (A ⋆ B).submatrix σ id = A.submatrix σ id ⋆ B.submatrix σ id := by ext r c; simp

/-! ### 2. Kronecker Tensor-Product Special Case -/

/-- Matrix stacking `n` vertical copies of `C : Matrix (Fin m) (Fin m) R`. -/
def kroneckerLeftMatrix {m : ℕ} (n : ℕ) {R : Type*} (C : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (m * n)) (Fin m) R :=
  Matrix.of fun r i' ↦ C ((amalgamEquiv m n).symm r).1 i'

/-- Definitional unfolding of `kroneckerLeftMatrix`. -/
theorem kroneckerLeftMatrix_def {m : ℕ} (n : ℕ) {R : Type*} (C : Matrix (Fin m) (Fin m) R) :
    kroneckerLeftMatrix n C = Matrix.of fun r i' ↦ C ((amalgamEquiv m n).symm r).1 i' := rfl

/-- Entrywise formula for `kroneckerLeftMatrix`. -/
@[simp, grind =]
theorem kroneckerLeftMatrix_apply {m : ℕ} (n : ℕ) {R : Type*} (C : Matrix (Fin m) (Fin m) R)
    (r : Fin (m * n)) (i' : Fin m) :
    kroneckerLeftMatrix n C r i' = C ((amalgamEquiv m n).symm r).1 i' := rfl

/-- Evaluation of `kroneckerLeftMatrix` on `amalgamEquiv m n (i, j)`. -/
theorem kroneckerLeftMatrix_apply_equiv {m n : ℕ} {R : Type*} (C : Matrix (Fin m) (Fin m) R)
    (i i' : Fin m) (j : Fin n) :
    kroneckerLeftMatrix n C (amalgamEquiv m n (i, j)) i' = C i i' := by simp

/-- Matrix repeating each row of `D : Matrix (Fin n) (Fin n) R` `m` consecutive times. -/
def kroneckerRightMatrix (m : ℕ) {n : ℕ} {R : Type*} (D : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (m * n)) (Fin n) R :=
  Matrix.of fun r j' ↦ D ((amalgamEquiv m n).symm r).2 j'

/-- Definitional unfolding of `kroneckerRightMatrix`. -/
theorem kroneckerRightMatrix_def (m : ℕ) {n : ℕ} {R : Type*} (D : Matrix (Fin n) (Fin n) R) :
    kroneckerRightMatrix m D = Matrix.of fun r j' ↦ D ((amalgamEquiv m n).symm r).2 j' := rfl

/-- Entrywise formula for `kroneckerRightMatrix`. -/
@[simp, grind =]
theorem kroneckerRightMatrix_apply (m : ℕ) {n : ℕ} {R : Type*} (D : Matrix (Fin n) (Fin n) R)
    (r : Fin (m * n)) (j' : Fin n) :
    kroneckerRightMatrix m D r j' = D ((amalgamEquiv m n).symm r).2 j' := rfl

/-- Evaluation of `kroneckerRightMatrix` on `amalgamEquiv m n (i, j)`. -/
theorem kroneckerRightMatrix_apply_equiv {m n : ℕ} {R : Type*} (D : Matrix (Fin n) (Fin n) R)
    (i : Fin m) (j j' : Fin n) :
    kroneckerRightMatrix m D (amalgamEquiv m n (i, j)) j' = D j j' := by simp

/-- Reindexing `kroneckerLeftMatrix n C ⋆ kroneckerRightMatrix m D` by `amalgamEquiv m n`
yields Mathlib's Kronecker product `C ⊗ₖ D`. -/
theorem amalgam_kronecker_submatrix_eq_kronecker {m n : ℕ} {R : Type*} [Mul R]
    (C : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin n) (Fin n) R) :
    (kroneckerLeftMatrix n C ⋆ kroneckerRightMatrix m D).submatrix
      (amalgamEquiv m n) (amalgamEquiv m n) = C ⊗ₖ D := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp

/-- Over a commutative magma, `(kroneckerLeftMatrix n C ⋆ kroneckerRightMatrix m D)` reindexed
by `amalgamEquiv m n` equals `(D ⊗ₖ C).submatrix Prod.swap Prod.swap`. -/
theorem amalgam_kronecker_submatrix {m n : ℕ} {R : Type*} [CommMagma R]
    (C : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin n) (Fin n) R) :
    (kroneckerLeftMatrix n C ⋆ kroneckerRightMatrix m D).submatrix
      (amalgamEquiv m n) (amalgamEquiv m n) = (D ⊗ₖ C).submatrix Prod.swap Prod.swap := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [mul_comm]

/-- Determinant of the Kronecker amalgam: `\det(A \star B) = (\det C)^n (\det D)^m`. -/
theorem det_amalgam_kronecker {m n : ℕ} {R : Type*} [CommRing R]
    (C : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin n) (Fin n) R) :
    (kroneckerLeftMatrix n C ⋆ kroneckerRightMatrix m D).det = C.det ^ n * D.det ^ m := by
  rw [← Matrix.det_submatrix_equiv_self (amalgamEquiv m n),
    amalgam_kronecker_submatrix_eq_kronecker, Matrix.det_kronecker,
    Fintype.card_fin, Fintype.card_fin]

/-! ### 3. Rectangular Tableau Column Minors and Column-Group Covariance -/

private abbrev rectCell {m n : ℕ} (i : Fin m) (j : Fin n) :
    ↥(YoungDiagram.rectangle m n).cells :=
  ⟨(i.1, j.1), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩)⟩

private abbrev rectConjCell {m n : ℕ} (j : Fin n) (i : Fin m) :
    ↥(YoungDiagram.rectangle m n).transpose.cells :=
  ⟨(j.1, i.1), (YoungDiagram.mem_cells _).mpr
    (YoungDiagram.mem_transpose.mpr (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩))⟩

/-- Transposing an $m \times n$ rectangular Young diagram yields the $n \times m$ rectangle. -/
theorem rectangle_transpose (m n : ℕ) :
    (YoungDiagram.rectangle m n).transpose = YoungDiagram.rectangle n m := by
  ext ⟨a, b⟩; simp [YoungDiagram.mem_cells, and_comm]

/-- Submatrix of `A : Matrix (Fin (m * n)) (Fin m) R` whose rows are given top-to-bottom by
column `j` of a rectangular tableau `t`. -/
def rectColSubmatrix {m n : ℕ} {R : Type*} (A : Matrix (Fin (m * n)) (Fin m) R)
    (t : YoungTableau (YoungDiagram.rectangle m n)) (j : Fin n) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i i' ↦ A (Fin.cast (YoungDiagram.card_rectangle m n) (t ⟨(i.1, j.1),
    (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩)⟩)) i'

/-- Definitional unfolding of `rectColSubmatrix`. -/
theorem rectColSubmatrix_def {m n : ℕ} {R : Type*} (A : Matrix (Fin (m * n)) (Fin m) R)
    (t : YoungTableau (YoungDiagram.rectangle m n)) (j : Fin n) :
    rectColSubmatrix A t j = Matrix.of fun i i' ↦
      A (Fin.cast (YoungDiagram.card_rectangle m n) (t ⟨(i.1, j.1),
        (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩)⟩)) i' :=
  rfl

/-- Entrywise evaluation of `rectColSubmatrix`. -/
@[simp, grind =]
theorem rectColSubmatrix_apply {m n : ℕ} {R : Type*} (A : Matrix (Fin (m * n)) (Fin m) R)
    (t : YoungTableau (YoungDiagram.rectangle m n)) (j : Fin n) (i i' : Fin m) :
    rectColSubmatrix A t j i i' = A (Fin.cast (YoungDiagram.card_rectangle m n)
      (t ⟨(i.1, j.1), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩)⟩)) i' := rfl

/-- Product of column-minor determinants $A_t = \prod_{j=0}^{n-1} \det A_{\mathrm{col}_j(t)}$. -/
def rectColMinor {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m * n)) (Fin m) R) (t : YoungTableau (YoungDiagram.rectangle m n)) : R :=
  ∏ j : Fin n, (rectColSubmatrix A t j).det

/-- Definitional unfolding of `rectColMinor`. -/
theorem rectColMinor_def {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m * n)) (Fin m) R) (t : YoungTableau (YoungDiagram.rectangle m n)) :
    rectColMinor A t = ∏ j : Fin n, (rectColSubmatrix A t j).det := rfl

/-- Functoriality of `rectColMinor` under a ring homomorphism. -/
theorem rectColMinor_map {m n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin (m * n)) (Fin m) R) (t : YoungTableau (YoungDiagram.rectangle m n)) :
    f (rectColMinor A t) = rectColMinor (A.map f) t := by
  simp only [rectColMinor_def, map_prod, RingHom.map_det]
  exact Finset.prod_congr rfl fun j _ ↦ congrArg Matrix.det (by ext i i'; simp)

/-- Transport a tableau on `(YoungDiagram.rectangle m n).transpose` to
`YoungDiagram.rectangle n m`. -/
def conjRectTableau {m n : ℕ} (s : YoungTableau (YoungDiagram.rectangle m n).transpose) :
    YoungTableau (YoungDiagram.rectangle n m) :=
  ((Equiv.subtypeEquivRight fun _ ↦ by
      simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
        YoungDiagram.mem_rectangle_iff, Prod.fst_swap, Prod.snd_swap, and_comm]).symm.trans
    s).trans (finCongr (by rw [YoungDiagram.card_transpose, YoungDiagram.card_rectangle,
      YoungDiagram.card_rectangle, Nat.mul_comm]))

/-- Entrywise value of `conjRectTableau s` on a cell `(j, i)`. -/
@[simp, grind =]
theorem conjRectTableau_apply_val {m n : ℕ}
    (s : YoungTableau (YoungDiagram.rectangle m n).transpose) (j : Fin n) (i : Fin m) :
    (conjRectTableau s ⟨(j.1, i.1), (YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_rectangle_iff.mpr ⟨j.2, i.2⟩)⟩).val =
      (s ⟨(j.1, i.1), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_transpose.mpr
        (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩))⟩).val := rfl

/-- Submatrix of `B : Matrix (Fin (m * n)) (Fin n) R` whose rows are given top-to-bottom by
column `i` of a conjugate rectangular tableau `s`. -/
def rectConjColSubmatrix {m n : ℕ} {R : Type*} (B : Matrix (Fin (m * n)) (Fin n) R)
    (s : YoungTableau (YoungDiagram.rectangle m n).transpose) (i : Fin m) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j j' ↦
    B (Fin.cast ((YoungDiagram.card_transpose _).trans (YoungDiagram.card_rectangle m n))
      (s ⟨(j.1, i.1), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_transpose.mpr
        (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩))⟩)) j'

/-- Entrywise evaluation of `rectConjColSubmatrix`. -/
@[simp, grind =]
theorem rectConjColSubmatrix_apply {m n : ℕ} {R : Type*} (B : Matrix (Fin (m * n)) (Fin n) R)
    (s : YoungTableau (YoungDiagram.rectangle m n).transpose) (i : Fin m) (j j' : Fin n) :
    rectConjColSubmatrix B s i j j' =
      B (Fin.cast ((YoungDiagram.card_transpose _).trans (YoungDiagram.card_rectangle m n))
        (s ⟨(j.1, i.1), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_transpose.mpr
          (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩))⟩)) j' := rfl

/-- Product of column-minor determinants $B_s = \prod_{i=0}^{m-1} \det B_{\mathrm{col}_i(s)}$. -/
def rectConjColMinor {m n : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin (m * n)) (Fin n) R)
    (s : YoungTableau (YoungDiagram.rectangle m n).transpose) : R :=
  ∏ i : Fin m, (rectConjColSubmatrix B s i).det

/-- Definitional unfolding of `rectConjColMinor`. -/
theorem rectConjColMinor_def {m n : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin (m * n)) (Fin n) R)
    (s : YoungTableau (YoungDiagram.rectangle m n).transpose) :
    rectConjColMinor B s = ∏ i : Fin m, (rectConjColSubmatrix B s i).det := rfl

/-- Functoriality of `rectConjColMinor` under a ring homomorphism. -/
theorem rectConjColMinor_map {m n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (B : Matrix (Fin (m * n)) (Fin n) R)
    (s : YoungTableau (YoungDiagram.rectangle m n).transpose) :
    f (rectConjColMinor B s) = rectConjColMinor (B.map f) s := by
  simp only [rectConjColMinor_def, map_prod, RingHom.map_det]
  exact Finset.prod_congr rfl fun i _ ↦ congrArg Matrix.det (by ext j j'; simp)

/-- Transporting `rectConjColMinor` along `rectangle_transpose` recovers `rectColMinor` on
`B.submatrix (finCongr (Nat.mul_comm n m)) id`. -/
theorem rectConjColMinor_eq_rectColMinor {m n : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin (m * n)) (Fin n) R)
    (s : YoungTableau (YoungDiagram.rectangle m n).transpose) :
    rectConjColMinor B s =
      rectColMinor (B.submatrix (finCongr (Nat.mul_comm n m)) id) (conjRectTableau s) := by
  refine Finset.prod_congr rfl fun i _ ↦ congrArg Matrix.det ?_
  ext j j'
  simp only [rectConjColSubmatrix_apply, rectColSubmatrix_apply, Matrix.submatrix_apply, id_eq]
  exact congrArg (fun r ↦ B r j') (Fin.ext (by simp))

/-- Columns of a standard rectangular Young tableau are strictly increasing top to bottom. -/
theorem strictMono_col_standardTableau {m n : ℕ}
    (α : StandardYoungTableau (YoungDiagram.rectangle m n)) (j : Fin n) :
    StrictMono fun i : Fin m ↦ (α ⟨(i.1, j.1), (YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩)⟩).val :=
  fun _ i₂ hi ↦ α.col_strict hi (YoungDiagram.mem_rectangle_iff.mpr ⟨i₂.2, j.2⟩)

/-- Columns of a standard conjugate rectangular Young tableau are strictly increasing top to
bottom. -/
theorem strictMono_conjCol_standardTableau {m n : ℕ}
    (β : StandardYoungTableau (YoungDiagram.rectangle m n).transpose) (i : Fin m) :
    StrictMono fun j : Fin n ↦ (β ⟨(j.1, i.1), (YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_transpose.mpr (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩))⟩).val :=
  fun _ j₂ hj ↦ β.col_strict hj
    (YoungDiagram.mem_transpose.mpr (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j₂.2⟩))

private def rectCellEquiv {m n : ℕ} (t : YoungTableau (YoungDiagram.rectangle m n)) :
    Fin n × Fin m ≃ Fin (YoungDiagram.rectangle m n).card where
  toFun p := t (rectCell p.2 p.1)
  invFun k :=
    let c := t.symm k
    have hc := YoungDiagram.mem_rectangle_iff.mp ((YoungDiagram.mem_cells _).mp c.2)
    (⟨c.1.2, hc.2⟩, ⟨c.1.1, hc.1⟩)
  left_inv p := by rcases p with ⟨j, i⟩; ext <;> simp [rectCell]
  right_inv k := by dsimp only; conv_rhs => rw [← t.apply_symm_apply k]

private lemma colPerm_mem_row {m n : ℕ} (t : YoungTableau (YoungDiagram.rectangle m n))
    {q : Equiv.Perm (Fin (YoungDiagram.rectangle m n).card)}
    (hq : q ∈ YoungTableau.colSubgroup t) (j : Fin n) (i : Fin m) :
    ((rectCellEquiv t).symm (q (rectCellEquiv t (j, i)))).1 = j := by
  have hcol := (YoungTableau.mem_colSubgroup.mp hq) (rectCellEquiv t (j, i))
  apply Fin.ext; change (t.symm (q (rectCellEquiv t (j, i))) : ℕ × ℕ).2 = j.1
  rw [← YoungTableau.colIndex_def, hcol]; exact YoungTableau.colIndex_apply t _

private noncomputable def rectColPerm {m n : ℕ} (t : YoungTableau (YoungDiagram.rectangle m n))
    {q : Equiv.Perm (Fin (YoungDiagram.rectangle m n).card)}
    (hq : q ∈ YoungTableau.colSubgroup t) (j : Fin n) : Equiv.Perm (Fin m) :=
  let e := (rectCellEquiv t).symm.permCongr q
  Equiv.ofBijective (fun i ↦ (e (j, i)).2)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i₁ i₂ h ↦ congrArg Prod.snd <| e.injective <|
        Prod.ext ((colPerm_mem_row t hq j i₁).trans (colPerm_mem_row t hq j i₂).symm) h, rfl⟩)

/-- Column-group sign covariance: relabeling `t` by `q ∈ colSubgroup t` scales
`rectColMinor A t` by `Equiv.Perm.sign q`. -/
theorem rectColMinor_relabel_of_mem_colSubgroup {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m * n)) (Fin m) R) (t : YoungTableau (YoungDiagram.rectangle m n))
    {q : Equiv.Perm (Fin (YoungDiagram.rectangle m n).card)}
    (hq : q ∈ YoungTableau.colSubgroup t) :
    rectColMinor A (YoungTableau.relabel q t) = (Equiv.Perm.sign q : R) * rectColMinor A t := by
  have hcol : ∀ j : Fin n, rectColSubmatrix A (YoungTableau.relabel q t) j =
      (rectColSubmatrix A t j).submatrix (rectColPerm t hq j) id := fun j ↦ by
    ext i i'
    simp only [rectColSubmatrix_apply, YoungTableau.relabel_apply, Matrix.submatrix_apply, id_eq]
    congr 2
    have hp : (j, rectColPerm t hq j i) = (rectCellEquiv t).symm (q (rectCellEquiv t (j, i))) :=
      Prod.ext (colPerm_mem_row t hq j i).symm rfl
    exact ((congrArg (rectCellEquiv t) hp).trans
      ((rectCellEquiv t).apply_symm_apply (q (rectCellEquiv t (j, i))))).symm
  have heq : (rectCellEquiv t).symm.permCongr q = Equiv.prodCongrRight (rectColPerm t hq) := by
    ext ⟨j, i⟩ <;> [exact congrArg Fin.val (colPerm_mem_row t hq j i); rfl]
  have hsign : (∏ j : Fin n, Equiv.Perm.sign (rectColPerm t hq j)) = Equiv.Perm.sign q := by
    rw [← Equiv.Perm.sign_prodCongrRight, ← heq, Equiv.Perm.sign_permCongr]
  have hprod : (∏ j : Fin n, ((Equiv.Perm.sign (rectColPerm t hq j) : ℤ) : R)) =
      (Equiv.Perm.sign q : R) := by
    rw [← hsign]
    exact (map_prod ((Int.castRingHom R).toMonoidHom.comp (Units.coeHom ℤ))
      (fun j ↦ Equiv.Perm.sign (rectColPerm t hq j)) Finset.univ).symm
  rw [rectColMinor_def, Finset.prod_congr rfl fun j _ ↦ by
      rw [hcol j, Matrix.det_permute (rectColPerm t hq j)],
    Finset.prod_mul_distrib, hprod, ← rectColMinor_def]

/-- Column-group sign covariance: relabeling `s` by `q ∈ colSubgroup s` scales
`rectConjColMinor B s` by `Equiv.Perm.sign q`. -/
theorem rectConjColMinor_relabel_of_mem_colSubgroup {m n : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin (m * n)) (Fin n) R)
    (s : YoungTableau (YoungDiagram.rectangle m n).transpose)
    {q : Equiv.Perm (Fin (YoungDiagram.rectangle m n).transpose.card)}
    (hq : q ∈ YoungTableau.colSubgroup s) :
    rectConjColMinor B (YoungTableau.relabel q s) =
      (Equiv.Perm.sign q : R) * rectConjColMinor B s := by
  let eFin : Fin (YoungDiagram.rectangle m n).transpose.card ≃
      Fin (YoungDiagram.rectangle n m).card :=
    finCongr (by rw [YoungDiagram.card_transpose, YoungDiagram.card_rectangle,
      YoungDiagram.card_rectangle, Nat.mul_comm])
  let q' := eFin.permCongr q
  have hrel : conjRectTableau (YoungTableau.relabel q s) =
      YoungTableau.relabel q' (conjRectTableau s) := by
    ext c; simp [conjRectTableau, YoungTableau.relabel_apply, eFin, q']
  have hq' : q' ∈ YoungTableau.colSubgroup (conjRectTableau s) := by
    rw [YoungTableau.mem_colSubgroup]; intro k
    have hsymm : ∀ x, ((conjRectTableau s).symm x : ℕ × ℕ).2 =
        (s.symm (eFin.symm x) : ℕ × ℕ).2 := fun x ↦ by simp [conjRectTableau, eFin]
    rw [YoungTableau.colIndex_def, YoungTableau.colIndex_def, hsymm (q' k), hsymm k]
    simpa [q', eFin, YoungTableau.colIndex_def] using
      YoungTableau.mem_colSubgroup.mp hq (eFin.symm k)
  rw [rectConjColMinor_eq_rectColMinor, rectConjColMinor_eq_rectColMinor, hrel,
    rectColMinor_relabel_of_mem_colSubgroup _ _ hq']
  simp [q', Equiv.Perm.sign_permCongr]

/-! ### 4. Kronecker Special Case Minors -/

/-- The column-superstandard tableau $1_{n^m}$ agrees entrywise with `amalgamEquiv m n`. -/
theorem colSuperstandard_rectangle_apply {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.cast (YoungDiagram.card_rectangle m n) ((StandardYoungTableau.colSuperstandard
      (YoungDiagram.rectangle m n)).toTableau ⟨(i.1, j.1), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩)⟩) = amalgamEquiv m n (i, j) := by
  apply Fin.ext
  rw [Fin.val_cast, StandardYoungTableau.toTableau_apply,
    StandardYoungTableau.colSuperstandard_apply_val, Prod.swap_prod_mk,
    YoungDiagram.readingIndex_def, val_amalgamEquiv]
  have hconst : ∀ k ∈ Finset.range j.1,
      (YoungDiagram.rectangle m n).transpose.rowLen k = m := fun k hk ↦ by
    rw [YoungDiagram.rowLen_transpose, YoungDiagram.colLen_rectangle,
      YoungDiagram.detColProfile_of_lt ((Finset.mem_range.mp hk).trans j.2)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Nat.mul_comm j.1 m, Nat.add_comm]

/-- The transposed tableau $1'_{m^n}$ agrees entrywise with `amalgamEquiv m n`. -/
theorem transpose_colSuperstandard_rectangle_apply {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.cast ((YoungDiagram.card_transpose _).trans (YoungDiagram.card_rectangle m n))
      ((StandardYoungTableau.colSuperstandard (YoungDiagram.rectangle m n)).transpose.toTableau
        ⟨(j.1, i.1), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_transpose.mpr
          (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩))⟩) = amalgamEquiv m n (i, j) := by
  apply Fin.ext
  rw [Fin.val_cast, StandardYoungTableau.toTableau_apply,
    StandardYoungTableau.transpose_apply_val]
  simpa using congrArg Fin.val (colSuperstandard_rectangle_apply i j)

/-- The row index of `k` in $1_{n^m}$ equals `((amalgamEquiv m n).symm k).1.val`. -/
theorem rowIndex_colSuperstandard_rectangle {m n : ℕ}
    (k : Fin (YoungDiagram.rectangle m n).card) :
    YoungTableau.rowIndex (StandardYoungTableau.colSuperstandard
      (YoungDiagram.rectangle m n)).toTableau k =
      ((amalgamEquiv m n).symm (Fin.cast (YoungDiagram.card_rectangle m n) k)).1.val := by
  set p := (amalgamEquiv m n).symm (Fin.cast (YoungDiagram.card_rectangle m n) k)
  have hk : k = (StandardYoungTableau.colSuperstandard (YoungDiagram.rectangle m n)).toTableau
      (rectCell p.1 p.2) :=
    Fin.ext (by simpa [p, rectCell] using
      (congrArg Fin.val (colSuperstandard_rectangle_apply p.1 p.2)).symm)
  conv_lhs => rw [hk, YoungTableau.rowIndex_apply]

/-- The row index of `k` in $1'_{m^n}$ equals `((amalgamEquiv m n).symm k).2.val`. -/
theorem rowIndex_transpose_colSuperstandard_rectangle {m n : ℕ}
    (k : Fin (YoungDiagram.rectangle m n).transpose.card) :
    YoungTableau.rowIndex (StandardYoungTableau.colSuperstandard
      (YoungDiagram.rectangle m n)).transpose.toTableau k =
      ((amalgamEquiv m n).symm (Fin.cast ((YoungDiagram.card_transpose _).trans
        (YoungDiagram.card_rectangle m n)) k)).2.val := by
  set p := (amalgamEquiv m n).symm
    (Fin.cast ((YoungDiagram.card_transpose _).trans (YoungDiagram.card_rectangle m n)) k)
  have hk : k = (StandardYoungTableau.colSuperstandard
      (YoungDiagram.rectangle m n)).transpose.toTableau (rectConjCell p.2 p.1) :=
    Fin.ext (by simpa [p, rectConjCell] using
      (congrArg Fin.val (transpose_colSuperstandard_rectangle_apply p.1 p.2)).symm)
  conv_lhs => rw [hk, YoungTableau.rowIndex_apply]

/-- On `relabel (p * q) 1_{n^m}` with `p ∈ rowSubgroup 1_{n^m}` and `q ∈ colSubgroup 1_{n^m}`,
`rectColMinor` of `kroneckerLeftMatrix n C` equals `q.sign * C.det ^ n`. -/
theorem rectColMinor_kroneckerLeftMatrix_relabel_mul {m n : ℕ} {R : Type*} [CommRing R]
    (C : Matrix (Fin m) (Fin m) R) {p q : Equiv.Perm (Fin (YoungDiagram.rectangle m n).card)}
    (hp : p ∈ YoungTableau.rowSubgroup
      (StandardYoungTableau.colSuperstandard (YoungDiagram.rectangle m n)).toTableau)
    (hq : q ∈ YoungTableau.colSubgroup
      (StandardYoungTableau.colSuperstandard (YoungDiagram.rectangle m n)).toTableau) :
    rectColMinor (kroneckerLeftMatrix n C) (YoungTableau.relabel (p * q)
      (StandardYoungTableau.colSuperstandard (YoungDiagram.rectangle m n)).toTableau) =
      (Equiv.Perm.sign q : R) * C.det ^ n := by
  set c₁ := (StandardYoungTableau.colSuperstandard (YoungDiagram.rectangle m n)).toTableau
  have hrow : ∀ j : Fin n,
      rectColSubmatrix (kroneckerLeftMatrix n C) (YoungTableau.relabel (p * q) c₁) j =
        rectColSubmatrix (kroneckerLeftMatrix n C) (YoungTableau.relabel q c₁) j := fun j ↦ by
    ext i i'
    simp only [rectColSubmatrix_apply, kroneckerLeftMatrix_apply, YoungTableau.relabel_apply,
      Equiv.Perm.mul_apply]
    refine congrArg (fun r ↦ C r i') (Fin.ext ?_)
    rw [← rowIndex_colSuperstandard_rectangle, ← rowIndex_colSuperstandard_rectangle]
    exact YoungTableau.mem_rowSubgroup.mp hp _
  have hbase : rectColMinor (kroneckerLeftMatrix n C) c₁ = C.det ^ n := by
    rw [rectColMinor_def, Finset.prod_congr rfl fun j _ ↦ congrArg Matrix.det (by
      ext i i'; rw [rectColSubmatrix_apply, colSuperstandard_rectangle_apply]
      exact kroneckerLeftMatrix_apply_equiv C i i' j)]; simp
  rw [rectColMinor_def, Finset.prod_congr rfl fun j _ ↦ congrArg Matrix.det (hrow j),
    ← rectColMinor_def, rectColMinor_relabel_of_mem_colSubgroup _ _ hq, hbase]

private lemma not_rowMeetsColumnTwice_colSuperstandard {m n : ℕ}
    (t : YoungTableau (YoungDiagram.rectangle m n))
    (hinj : ∀ j : Fin n, Function.Injective fun i : Fin m ↦ YoungTableau.rowIndex
      (StandardYoungTableau.colSuperstandard (YoungDiagram.rectangle m n)).toTableau
      (t (rectCell i j))) :
    ¬ YoungTableau.RowMeetsColumnTwice
      (StandardYoungTableau.colSuperstandard (YoungDiagram.rectangle m n)).toTableau t := by
  intro hmeet
  obtain ⟨x, y, hxy, hrow, hcol⟩ := (YoungTableau.rowMeetsColumnTwice_def _ _).mp hmeet
  have hcx := YoungDiagram.mem_rectangle_iff.mp ((YoungDiagram.mem_cells _).mp (t.symm x).2)
  have hcy := YoungDiagram.mem_rectangle_iff.mp ((YoungDiagram.mem_cells _).mp (t.symm y).2)
  have hcol' : (t.symm x : ℕ × ℕ).2 = (t.symm y : ℕ × ℕ).2 := by
    simpa [YoungTableau.colIndex_def] using hcol
  let j : Fin n := ⟨(t.symm x : ℕ × ℕ).2, hcx.2⟩
  let i₁ : Fin m := ⟨(t.symm x : ℕ × ℕ).1, hcx.1⟩
  let i₂ : Fin m := ⟨(t.symm y : ℕ × ℕ).1, hcy.1⟩
  have heq := hinj j (a₁ := i₁) (a₂ := i₂) (by
    dsimp only
    rw [show t (rectCell i₁ j) = x by simp [rectCell, i₁, j],
      show t (rectCell i₂ j) = y by
        rw [show rectCell i₂ j = t.symm y from Subtype.ext (Prod.ext rfl hcol'),
          t.apply_symm_apply]]
    exact hrow)
  exact hxy (t.symm.injective (Subtype.ext (Prod.ext (congrArg Fin.val heq) hcol')))

/-- Evaluation of `rectColMinor (kroneckerLeftMatrix n C) t`: if `t` has distinct row-indices of
$1_{n^m}$ in every column, it equals `± C.det ^ n`, and otherwise it vanishes. -/
theorem rectColMinor_kroneckerLeftMatrix {m n : ℕ} {R : Type*} [CommRing R]
    (C : Matrix (Fin m) (Fin m) R) (t : YoungTableau (YoungDiagram.rectangle m n)) :
    ((∀ j : Fin n, Function.Injective fun i : Fin m ↦ YoungTableau.rowIndex
        (StandardYoungTableau.colSuperstandard (YoungDiagram.rectangle m n)).toTableau
        (t ⟨(i.1, j.1), (YoungDiagram.mem_cells _).mpr
          (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩)⟩)) →
      ∃ ε : ℤˣ, rectColMinor (kroneckerLeftMatrix n C) t = (ε : R) * C.det ^ n) ∧
    ((¬ ∀ j : Fin n, Function.Injective fun i : Fin m ↦ YoungTableau.rowIndex
        (StandardYoungTableau.colSuperstandard (YoungDiagram.rectangle m n)).toTableau
        (t ⟨(i.1, j.1), (YoungDiagram.mem_cells _).mpr
          (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩)⟩)) →
      rectColMinor (kroneckerLeftMatrix n C) t = 0) := by
  classical
  set c₁ := (StandardYoungTableau.colSuperstandard (YoungDiagram.rectangle m n)).toTableau
  refine ⟨fun hinj ↦ ?_, fun hnot ↦ ?_⟩
  · obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_mul.mp (YoungTableau.mem_mul_of_not_rowMeetsColumnTwice
      (by rw [YoungTableau.relabel_relabelPerm]
          exact not_rowMeetsColumnTwice_colSuperstandard t hinj))
    refine ⟨Equiv.Perm.sign q, ?_⟩
    rw [show t = YoungTableau.relabel (p * q) c₁ by rw [hpq, YoungTableau.relabel_relabelPerm]]
    exact rectColMinor_kroneckerLeftMatrix_relabel_mul C
      (SetLike.mem_coe.mp hp) (SetLike.mem_coe.mp hq)
  · push Not at hnot; obtain ⟨j, hj⟩ := hnot
    rw [Function.Injective] at hj; push Not at hj; obtain ⟨i₁, i₂, hrow, hne⟩ := hj
    refine Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.det_zero_of_row_eq hne ?_)
    ext i'; simp only [rectColSubmatrix_apply, kroneckerLeftMatrix_apply]
    refine congrArg (fun r ↦ C r i') (Fin.ext ?_)
    rwa [← rowIndex_colSuperstandard_rectangle, ← rowIndex_colSuperstandard_rectangle]

/-- On `relabel (p * q) 1'_{m^n}` with `p ∈ rowSubgroup 1'_{m^n}` and `q ∈ colSubgroup 1'_{m^n}`,
`rectConjColMinor` of `kroneckerRightMatrix m D` equals `q.sign * D.det ^ m`. -/
theorem rectConjColMinor_kroneckerRightMatrix_relabel_mul {m n : ℕ} {R : Type*} [CommRing R]
    (D : Matrix (Fin n) (Fin n) R)
    {p q : Equiv.Perm (Fin (YoungDiagram.rectangle m n).transpose.card)}
    (hp : p ∈ YoungTableau.rowSubgroup (StandardYoungTableau.colSuperstandard
      (YoungDiagram.rectangle m n)).transpose.toTableau)
    (hq : q ∈ YoungTableau.colSubgroup (StandardYoungTableau.colSuperstandard
      (YoungDiagram.rectangle m n)).transpose.toTableau) :
    rectConjColMinor (kroneckerRightMatrix m D) (YoungTableau.relabel (p * q)
      (StandardYoungTableau.colSuperstandard (YoungDiagram.rectangle m n)).transpose.toTableau) =
      (Equiv.Perm.sign q : R) * D.det ^ m := by
  set r₁ := (StandardYoungTableau.colSuperstandard
    (YoungDiagram.rectangle m n)).transpose.toTableau
  have hrow : ∀ i : Fin m,
      rectConjColSubmatrix (kroneckerRightMatrix m D) (YoungTableau.relabel (p * q) r₁) i =
        rectConjColSubmatrix (kroneckerRightMatrix m D) (YoungTableau.relabel q r₁) i := by
    intro i; ext j j'
    simp only [rectConjColSubmatrix_apply, kroneckerRightMatrix_apply, YoungTableau.relabel_apply,
      Equiv.Perm.mul_apply]
    refine congrArg (fun r ↦ D r j') (Fin.ext ?_)
    rw [← rowIndex_transpose_colSuperstandard_rectangle,
      ← rowIndex_transpose_colSuperstandard_rectangle]
    exact YoungTableau.mem_rowSubgroup.mp hp _
  have hbase : rectConjColMinor (kroneckerRightMatrix m D) r₁ = D.det ^ m := by
    rw [rectConjColMinor_def, Finset.prod_congr rfl fun i _ ↦ congrArg Matrix.det (by
      ext j j'; rw [rectConjColSubmatrix_apply, transpose_colSuperstandard_rectangle_apply]
      exact kroneckerRightMatrix_apply_equiv D i j j')]; simp
  rw [rectConjColMinor_def, Finset.prod_congr rfl fun i _ ↦ congrArg Matrix.det (hrow i),
    ← rectConjColMinor_def, rectConjColMinor_relabel_of_mem_colSubgroup _ _ hq, hbase]

private lemma not_rowMeetsColumnTwice_transpose_colSuperstandard {m n : ℕ}
    (s : YoungTableau (YoungDiagram.rectangle m n).transpose)
    (hinj : ∀ i : Fin m, Function.Injective fun j : Fin n ↦ YoungTableau.rowIndex
      (StandardYoungTableau.colSuperstandard
        (YoungDiagram.rectangle m n)).transpose.toTableau (s (rectConjCell j i))) :
    ¬ YoungTableau.RowMeetsColumnTwice (StandardYoungTableau.colSuperstandard
      (YoungDiagram.rectangle m n)).transpose.toTableau s := by
  intro hmeet
  obtain ⟨x, y, hxy, hrow, hcol⟩ := (YoungTableau.rowMeetsColumnTwice_def _ _).mp hmeet
  have hcx := YoungDiagram.mem_rectangle_iff.mp
    (YoungDiagram.mem_transpose.mp ((YoungDiagram.mem_cells _).mp (s.symm x).2))
  have hcy := YoungDiagram.mem_rectangle_iff.mp
    (YoungDiagram.mem_transpose.mp ((YoungDiagram.mem_cells _).mp (s.symm y).2))
  have hcol' : (s.symm x : ℕ × ℕ).2 = (s.symm y : ℕ × ℕ).2 := by
    simpa [YoungTableau.colIndex_def] using hcol
  let i : Fin m := ⟨(s.symm x : ℕ × ℕ).2, hcx.1⟩
  let j₁ : Fin n := ⟨(s.symm x : ℕ × ℕ).1, hcx.2⟩
  let j₂ : Fin n := ⟨(s.symm y : ℕ × ℕ).1, hcy.2⟩
  have heq := hinj i (a₁ := j₁) (a₂ := j₂) (by
    dsimp only
    rw [show s (rectConjCell j₁ i) = x by simp [rectConjCell, j₁, i],
      show s (rectConjCell j₂ i) = y by
        rw [show rectConjCell j₂ i = s.symm y from Subtype.ext (Prod.ext rfl hcol'),
          s.apply_symm_apply]]
    exact hrow)
  exact hxy (s.symm.injective (Subtype.ext (Prod.ext (congrArg Fin.val heq) hcol')))

/-- Evaluation of `rectConjColMinor (kroneckerRightMatrix m D) s`: if `s` has distinct
row-indices of $1'_{m^n}$ in every column, it equals `± D.det ^ m`, and otherwise it vanishes. -/
theorem rectConjColMinor_kroneckerRightMatrix {m n : ℕ} {R : Type*} [CommRing R]
    (D : Matrix (Fin n) (Fin n) R)
    (s : YoungTableau (YoungDiagram.rectangle m n).transpose) :
    ((∀ i : Fin m, Function.Injective fun j : Fin n ↦ YoungTableau.rowIndex
        (StandardYoungTableau.colSuperstandard
          (YoungDiagram.rectangle m n)).transpose.toTableau
        (s ⟨(j.1, i.1), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_transpose.mpr
          (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩))⟩)) →
      ∃ ε : ℤˣ, rectConjColMinor (kroneckerRightMatrix m D) s = (ε : R) * D.det ^ m) ∧
    ((¬ ∀ i : Fin m, Function.Injective fun j : Fin n ↦ YoungTableau.rowIndex
        (StandardYoungTableau.colSuperstandard
          (YoungDiagram.rectangle m n)).transpose.toTableau
        (s ⟨(j.1, i.1), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_transpose.mpr
          (YoungDiagram.mem_rectangle_iff.mpr ⟨i.2, j.2⟩))⟩)) →
      rectConjColMinor (kroneckerRightMatrix m D) s = 0) := by
  classical
  set r₁ := (StandardYoungTableau.colSuperstandard
    (YoungDiagram.rectangle m n)).transpose.toTableau
  refine ⟨fun hinj ↦ ?_, fun hnot ↦ ?_⟩
  · obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_mul.mp (YoungTableau.mem_mul_of_not_rowMeetsColumnTwice
      (by rw [YoungTableau.relabel_relabelPerm]
          exact not_rowMeetsColumnTwice_transpose_colSuperstandard s hinj))
    refine ⟨Equiv.Perm.sign q, ?_⟩
    rw [show s = YoungTableau.relabel (p * q) r₁ by rw [hpq, YoungTableau.relabel_relabelPerm]]
    exact rectConjColMinor_kroneckerRightMatrix_relabel_mul D
      (SetLike.mem_coe.mp hp) (SetLike.mem_coe.mp hq)
  · push Not at hnot; obtain ⟨i, hi⟩ := hnot
    rw [Function.Injective] at hi; push Not at hi; obtain ⟨j₁, j₂, hrow, hne⟩ := hi
    refine Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.det_zero_of_row_eq hne ?_)
    ext j'; simp only [rectConjColSubmatrix_apply, kroneckerRightMatrix_apply]
    refine congrArg (fun r ↦ D r j') (Fin.ext ?_)
    rwa [← rowIndex_transpose_colSuperstandard_rectangle,
      ← rowIndex_transpose_colSuperstandard_rectangle]

/-! ### 5. Rectangular Hook-Length Product $H_{m,n}$ -/

/-- Brown's closed-form factorial product $H_{m,n} = \prod_{i=0}^{n-1} \frac{(m+i)!}{i!}$. -/
def brownHookProd (m n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, (m + i).factorial / i.factorial

/-- Definitional unfolding of `brownHookProd`. -/
theorem brownHookProd_def (m n : ℕ) :
    brownHookProd m n = ∏ i ∈ Finset.range n, (m + i).factorial / i.factorial := rfl

/-- `brownHookProd m n` is strictly positive for all `m, n : ℕ`. -/
theorem brownHookProd_pos (m n : ℕ) : 0 < brownHookProd m n :=
  Finset.prod_pos fun i _ ↦
    Nat.div_pos (Nat.factorial_le (Nat.le_add_left i m)) (Nat.factorial_pos i)

/-- The product of all hook lengths of the $m \times n$ rectangular Young diagram. -/
def hookProd (m n : ℕ) : ℕ :=
  ∏ c ∈ (YoungDiagram.rectangle m n).cells, (YoungDiagram.rectangle m n).hookLength c

/-- Definitional unfolding of `hookProd`. -/
theorem hookProd_def (m n : ℕ) :
    hookProd m n =
      ∏ c ∈ (YoungDiagram.rectangle m n).cells, (YoungDiagram.rectangle m n).hookLength c := rfl

/-- `hookProd m n` is strictly positive for all `m, n : ℕ`. -/
theorem hookProd_pos (m n : ℕ) : 0 < hookProd m n :=
  YoungDiagram.prod_hookLength_pos (YoungDiagram.rectangle m n)

/-- Symmetry of the rectangular hook-length product: `hookProd m n = hookProd n m`. -/
theorem hookProd_comm (m n : ℕ) : hookProd m n = hookProd n m := by
  rw [hookProd_def, hookProd_def, ← rectangle_transpose m n,
    YoungDiagram.prod_hookLength_transpose]

private lemma prod_range_add_add_one (m j : ℕ) :
    ∏ i ∈ Finset.range m, (i + j + 1) = (m + j).factorial / j.factorial := by
  have hmul : (∏ i ∈ Finset.range m, (i + j + 1)) * j.factorial = (m + j).factorial := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, mul_assoc, mul_comm (m + j + 1) j.factorial, ← mul_assoc, ih,
        show m + 1 + j = (m + j) + 1 by omega, Nat.factorial_succ, mul_comm]
  exact Nat.eq_div_of_mul_eq_left (Nat.factorial_ne_zero j) hmul

/-- Brown's formula $H_{m,n} = \prod_{i=0}^{n-1} \frac{(m+i)!}{i!}$ equals the product of all
hook lengths of the $m \times n$ rectangular Young diagram for all `m, n : ℕ`. -/
theorem brownHookProd_eq_hookProd (m n : ℕ) : brownHookProd m n = hookProd m n := by
  rw [brownHookProd_def, hookProd_def, YoungDiagram.cells_rectangle, Finset.prod_product]
  have hhook : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range n,
      (YoungDiagram.rectangle m n).hookLength (i, j) = (m - 1 - i) + (n - 1 - j) + 1 := by
    intro i hi j hj
    rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
      YoungDiagram.rowLen_rectangle, YoungDiagram.colLen_rectangle,
      YoungDiagram.detColProfile_of_lt (Finset.mem_range.mp hj)]
    simp only [Finset.mem_range.mp hi, ↓reduceIte]; omega
  calc
    ∏ j ∈ Finset.range n, (m + j).factorial / j.factorial
        = ∏ j ∈ Finset.range n, ∏ i ∈ Finset.range m, ((m - 1 - i) + j + 1) :=
          Finset.prod_congr rfl fun j _ ↦ by
            rw [← prod_range_add_add_one, ← Finset.prod_range_reflect (fun i ↦ i + j + 1) m]
    _ = ∏ j ∈ Finset.range n, ∏ i ∈ Finset.range m, ((m - 1 - i) + (n - 1 - j) + 1) :=
          (Finset.prod_range_reflect
            (fun j ↦ ∏ i ∈ Finset.range m, ((m - 1 - i) + j + 1)) n).symm
    _ = ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range n,
          (YoungDiagram.rectangle m n).hookLength (i, j) := by
          rw [Finset.prod_comm]
          exact Finset.prod_congr rfl fun i hi ↦
            Finset.prod_congr rfl fun j hj ↦ (hhook i hi j hj).symm

/-- Symmetry of Brown's hook product: `brownHookProd m n = brownHookProd n m`. -/
theorem brownHookProd_comm (m n : ℕ) : brownHookProd m n = brownHookProd n m := by
  rw [brownHookProd_eq_hookProd, hookProd_comm, ← brownHookProd_eq_hookProd]

/-- Concrete value $H_{2,2} = 12$. -/
theorem brownHookProd_two_two : brownHookProd 2 2 = 12 := by
  rw [brownHookProd_def, Finset.prod_range_succ, Finset.prod_range_one]; decide

/-- Concrete value $H_{3,2} = 144$. -/
theorem brownHookProd_three_two : brownHookProd 3 2 = 144 := by
  rw [brownHookProd_def, Finset.prod_range_succ, Finset.prod_range_one]; decide

/-- Concrete value $H_{3,3} = 8640$. -/
theorem brownHookProd_three_three : brownHookProd 3 3 = 8640 := by
  rw [brownHookProd_def, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one]; decide

end Papers.arxiv_2604_20390
