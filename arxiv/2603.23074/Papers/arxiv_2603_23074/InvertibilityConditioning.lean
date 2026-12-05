module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Kuruc, David Levin, Pep Mulet, Juan
   Ruiz-Álvarez, Dionisio F. Yáñez, "Data-dependent approximation through RBF",
   arXiv:2603.23074, https://arxiv.org/abs/2603.23074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Papers.arxiv_2603_23074.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Invertibility and Conditioning of Data-Dependent RBF Interpolation Matrices

Formalization of Sections 3 and 4 of Kuruc, Levin, Mulet, Ruiz-Álvarez, and Yáñez
(`arXiv:2603.23074`), establishing non-singularity of column-modified positive definite
interpolation matrices, block lower-triangular decoupling after reordering smooth and singular
nodes, and an upper bound on the $\infty$-norm condition number of the reordered system.

## Main declarations

- `det_colModifiedMatrix_singleton`, `lemma1_colModifiedMatrix_singleton_det_ne_zero`,
  `lemma1_colModifiedMatrix_singleton_isUnit`: determinant expansion along a single modified
  column and resulting invertibility for positive definite matrices
  (`main.tex`, Section 3.1, Lemma `\ref{lema1}`).
- `prop1_colModifiedMatrix_det_ne_zero`, `prop1_colModifiedMatrix_isUnit`: inductive
  invertibility when finitely many columns are replaced by nonzero diagonal entries
  (`main.tex`, Section 3.1, Proposition `\ref{prop1}`).
- `colModifiedMatrix_reindex_blockLowerTriMatrix`: permutation equivalence putting the
  column-modified system into block lower-triangular form (`main.tex`, Section 4,
  Eq. `\eqref{block1}`).
- `det_blockLowerTriMatrix`, `isUnit_blockLowerTriMatrix`, `blockLowerTriMatrix_mulVec_iff`,
  `inv_blockLowerTriMatrix`: determinant, invertibility, forward-substitution decoupling, and
  explicit inverse of the block lower-triangular system (`main.tex`, Section 4,
  Eqs. `\eqref{flechas}`, `\eqref{sistema_b}`).
- `linftyOpNorm_fromBlocks_le`, `lemma2_linftyCondNumber_blockLowerTriMatrix_le`: block
  $\ell^\infty$ operator norm bound and condition-number estimate for the reordered system
  (`main.tex`, Section 4, Lemma 2).

## Source correspondence

- `main.tex` (`arXiv:2603.23074`): Section 3.1
  (Lemma `\ref{lema1}`, Proposition `\ref{prop1}`) and Section 4 (Eqs. `\eqref{block1}`,
  `\eqref{flechas}`, `\eqref{sistema_b}`, Lemma 2).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2603_23074

open Matrix
open scoped Matrix.Norms.Operator

public section

/-! ### Section 3.1: Single-Column Modification (Lemma 1) -/

/-- Equivalence between `Fin (k + 1)` and `n` mapping `0` to a prescribed index `j₀ : n`. -/
private noncomputable def equivFinSuccAt {n : Type*} [Fintype n] (j₀ : n) :
    Fin (Fintype.card n - 1 + 1) ≃ n :=
  have hcard : Fintype.card (Fin (Fintype.card n - 1 + 1)) = Fintype.card n := by
    have hpos : 0 < Fintype.card n := Fintype.card_pos_iff.mpr ⟨j₀⟩
    simp [Nat.sub_add_cancel hpos]
  let e₀ : Fin (Fintype.card n - 1 + 1) ≃ n := Fintype.equivOfCardEq hcard
  (Equiv.swap (0 : Fin (Fintype.card n - 1 + 1)) (e₀.symm j₀)).trans e₀

private theorem equivFinSuccAt_zero {n : Type*} [Fintype n] (j₀ : n) :
    equivFinSuccAt j₀ 0 = j₀ := by
  simp [equivFinSuccAt]

/-- Equivalence between `Fin (Fintype.card n - 1)` and `{i : n // i ≠ j₀}` induced by
`equivFinSuccAt j₀`. -/
private noncomputable def equivSubtypeNeAt {n : Type*} [Fintype n] (j₀ : n) :
    Fin (Fintype.card n - 1) ≃ {i : n // i ≠ j₀} :=
  Equiv.ofBijective
    (fun a ↦ ⟨equivFinSuccAt j₀ a.succ, fun h ↦
      Fin.succ_ne_zero a ((equivFinSuccAt j₀).injective (h.trans (equivFinSuccAt_zero j₀).symm))⟩)
    ⟨fun a b h ↦ by
      have hab : equivFinSuccAt j₀ a.succ = equivFinSuccAt j₀ b.succ := congrArg Subtype.val h
      exact Fin.succ_injective _ ((equivFinSuccAt j₀).injective hab),
     fun ⟨x, hx⟩ ↦ by
      let y := (equivFinSuccAt j₀).symm x
      have hy0 : y ≠ 0 := by
        intro hy
        apply hx
        have : equivFinSuccAt j₀ y = equivFinSuccAt j₀ 0 := congrArg (equivFinSuccAt j₀) hy
        simpa [y, equivFinSuccAt_zero] using this
      refine ⟨y.pred hy0, Subtype.ext ?_⟩
      simp [y]⟩

private theorem equivSubtypeNeAt_val {n : Type*} [Fintype n] (j₀ : n)
    (a : Fin (Fintype.card n - 1)) :
    (equivSubtypeNeAt j₀ a).1 = equivFinSuccAt j₀ a.succ :=
  rfl

/-- Column expansion along `j₀` for the determinant of a matrix whose `j₀`-th column is replaced
by `lam` on the diagonal and `0` elsewhere (`main.tex`, Section 3.1, Lemma `\ref{lema1}`). -/
theorem det_colModifiedMatrix_singleton {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (j₀ : n) (lam : ℝ) :
    (colModifiedMatrix A {j₀} (fun _ ↦ lam)).det =
      lam * (A.submatrix (fun i : {i : n // i ≠ j₀} ↦ i.1)
        (fun j : {j : n // j ≠ j₀} ↦ j.1)).det := by
  let e := equivFinSuccAt j₀
  let B' : Matrix (Fin (Fintype.card n - 1 + 1)) (Fin (Fintype.card n - 1 + 1)) ℝ :=
    (colModifiedMatrix A {j₀} (fun _ ↦ lam)).submatrix e e
  have hdet_reindex : (colModifiedMatrix A {j₀} (fun _ ↦ lam)).det = B'.det :=
    (Matrix.det_submatrix_equiv_self e (colModifiedMatrix A {j₀} (fun _ ↦ lam))).symm
  rw [hdet_reindex, Matrix.det_succ_column_zero]
  rw [Finset.sum_eq_single (0 : Fin (Fintype.card n - 1 + 1))]
  · have hB00 : B' 0 0 = lam := by
      simp [B', e, equivFinSuccAt_zero]
    simp only [Fin.val_zero, pow_zero, one_mul, hB00, Fin.succAbove_zero]
    congr 1
    let e' := equivSubtypeNeAt j₀
    rw [← Matrix.det_submatrix_equiv_self e']
    congr 1
    ext a b
    have hb : e b.succ ∉ ({j₀} : Finset n) := Finset.notMem_singleton.mpr (e' b).2
    simp only [B', Matrix.submatrix_apply, colModifiedMatrix_apply_not_mem _ _ _ _ hb]
    rfl
  · intro i _ hi0
    have hi_ne : e i ≠ j₀ := by
      intro h
      exact hi0 (e.injective (h.trans (equivFinSuccAt_zero j₀).symm))
    have hBi0 : B' i 0 = 0 := by
      change colModifiedMatrix A {j₀} (fun _ ↦ lam) (e i) (e 0) = 0
      rw [equivFinSuccAt_zero]
      exact colModifiedMatrix_apply_mem_offDiag A {j₀} (fun _ ↦ lam)
        (Finset.mem_singleton_self j₀) hi_ne
    simp [hBi0]
  · intro h0
    exact absurd (Finset.mem_univ _) h0

/-- A positive definite matrix modified in a single column `j₀` by placing a nonzero entry `lam`
on the diagonal and zeros elsewhere has nonzero determinant (`main.tex`, Section 3.1,
Lemma `\ref{lema1}`). -/
theorem lemma1_colModifiedMatrix_singleton_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (j₀ : n) {lam : ℝ} (hlam : lam ≠ 0) :
    (colModifiedMatrix A {j₀} (fun _ ↦ lam)).det ≠ 0 := by
  rw [det_colModifiedMatrix_singleton]
  have hsub :
      (A.submatrix (fun i : {i : n // i ≠ j₀} ↦ i.1)
        (fun j : {j : n // j ≠ j₀} ↦ j.1)).PosDef :=
    hA.submatrix Subtype.val_injective
  exact mul_ne_zero hlam hsub.det_pos.ne'

/-- A positive definite matrix modified in a single column `j₀` by a nonzero diagonal entry is
invertible (`main.tex`, Section 3.1, Lemma `\ref{lema1}`). -/
theorem lemma1_colModifiedMatrix_singleton_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (j₀ : n) {lam : ℝ} (hlam : lam ≠ 0) :
    IsUnit (colModifiedMatrix A {j₀} (fun _ ↦ lam)) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (lemma1_colModifiedMatrix_singleton_det_ne_zero hA j₀ hlam))

/-! ### Section 3.1: Multi-Column Modification (Proposition 3) -/

/-- Replacing column `j₀` after already modifying columns in `S'` equals modifying `insert j₀ S'`
at once. -/
private theorem colModifiedMatrix_insert_eq {n R : Type*} [DecidableEq n] [Zero R]
    (A : Matrix n n R) (j₀ : n) (S' : Finset n) (lam : n → R) :
    colModifiedMatrix A (insert j₀ S') lam =
      colModifiedMatrix (colModifiedMatrix A S' lam) {j₀} (fun _ ↦ lam j₀) := by
  ext i j
  by_cases hj : j = j₀
  · subst hj
    by_cases hi : i = j
    · subst hi
      simp
    · simp [hi]
  · have hj_sing : j ∉ ({j₀} : Finset n) := Finset.notMem_singleton.mpr hj
    rw [colModifiedMatrix_apply_not_mem _ _ _ _ hj_sing]
    by_cases hjS' : j ∈ S'
    · by_cases hi : i = j
      · subst hi
        simp [hjS']
      · simp [hjS', hi]
    · have hj_ins : j ∉ insert j₀ S' := by simp [hj, hjS']
      simp [hjS', hj_ins]

/-- Restricting `colModifiedMatrix A S' lam` to indices `≠ j₀` yields `colModifiedMatrix` on the
principal submatrix. -/
private theorem colModifiedMatrix_submatrix_ne {n R : Type*} [DecidableEq n] [Zero R]
    (A : Matrix n n R) (j₀ : n) (S' : Finset n) (lam : n → R) :
    (colModifiedMatrix A S' lam).submatrix
        (fun i : {i : n // i ≠ j₀} ↦ i.1) (fun j : {j : n // j ≠ j₀} ↦ j.1) =
      colModifiedMatrix
        (A.submatrix (fun i : {i : n // i ≠ j₀} ↦ i.1) (fun j : {j : n // j ≠ j₀} ↦ j.1))
        (S'.preimage Subtype.val Subtype.val_injective.injOn)
        (fun j ↦ lam j.1) := by
  ext a b
  by_cases hb : b.1 ∈ S'
  · have hb' : b ∈ S'.preimage Subtype.val Subtype.val_injective.injOn :=
      Finset.mem_preimage.mpr hb
    by_cases hab : a = b
    · subst hab
      simp [hb, hb']
    · have hab' : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      simp [hb, hb', hab, hab']
  · have hb' : b ∉ S'.preimage Subtype.val Subtype.val_injective.injOn := by
      simp [hb]
    simp [hb, hb']

/-- Inductive core for Proposition 3 parameterized by the cardinality `k` of `S`. -/
private theorem prop1_colModifiedMatrix_det_ne_zero_card (k : ℕ) :
    ∀ {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (_ : A.PosDef)
      (S : Finset n) (_ : S.card = k) {lam : n → ℝ} (_ : ∀ j ∈ S, lam j ≠ 0),
      (colModifiedMatrix A S lam).det ≠ 0 := by
  induction k with
  | zero =>
    intro n _ _ A hA S hS lam _
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hS
    subst hS0
    have hempty : colModifiedMatrix A ∅ lam = A := by
      ext i j
      simp
    rw [hempty]
    exact hA.det_pos.ne'
  | succ k ih =>
    intro n _ _ A hA S hS lam hlam
    have hnonempty : S.Nonempty := Finset.card_pos.mp (hS ▸ Nat.succ_pos k)
    obtain ⟨j₀, hj₀⟩ := hnonempty
    let S' := S.erase j₀
    have hins : insert j₀ S' = S := Finset.insert_erase hj₀
    have hS'card : S'.card = k := by
      simp [S', Finset.card_erase_of_mem hj₀, hS]
    rw [← hins, colModifiedMatrix_insert_eq, det_colModifiedMatrix_singleton,
      colModifiedMatrix_submatrix_ne]
    refine mul_ne_zero (hlam j₀ hj₀) ?_
    refine ih (hA.submatrix Subtype.val_injective) _ ?_ ?_
    · have hfilter : {x ∈ S' | x ∈ Set.range (Subtype.val : {i : n // i ≠ j₀} → n)} = S' := by
        ext x
        simp only [Finset.mem_filter, Set.mem_range, Subtype.exists, exists_prop, exists_eq_right,
          and_iff_left_iff_imp]
        intro hx hxj
        rw [hxj] at hx
        exact Finset.notMem_erase j₀ S hx
      rw [Finset.card_preimage, hfilter]
      exact hS'card
    · intro j hj
      have hjS' : j.1 ∈ S' := Finset.mem_preimage.mp hj
      exact hlam j.1 (Finset.mem_of_mem_erase hjS')

/-- A positive definite matrix modified in any finite set `S` of columns by placing nonzero entries
`lam j` on the diagonal and zeros elsewhere has nonzero determinant (`main.tex`, Section 3.1,
Proposition `\ref{prop1}`). -/
theorem prop1_colModifiedMatrix_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (S : Finset n) {lam : n → ℝ}
    (hlam : ∀ j ∈ S, lam j ≠ 0) :
    (colModifiedMatrix A S lam).det ≠ 0 :=
  prop1_colModifiedMatrix_det_ne_zero_card S.card hA S rfl hlam

/-- A positive definite matrix modified in any finite set `S` of columns by nonzero diagonal entries
is invertible (`main.tex`, Section 3.1, Proposition `\ref{prop1}`). -/
theorem prop1_colModifiedMatrix_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (S : Finset n) {lam : n → ℝ}
    (hlam : ∀ j ∈ S, lam j ≠ 0) :
    IsUnit (colModifiedMatrix A S lam) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (prop1_colModifiedMatrix_det_ne_zero hA S hlam))

/-- Specialization of Proposition 3 to a positive definite RBF interpolation matrix
`rbfMatrix φ ε x` (`main.tex`, Eq. `\eqref{sistema}` and Proposition `\ref{prop1}`). -/
theorem prop1_rbfMatrix_colModified_isUnit {n E : Type*} [Fintype n] [DecidableEq n]
    [SeminormedAddCommGroup E] {φ : ℝ → ℝ} {ε : ℝ} {x : n → E}
    (hA : (rbfMatrix φ ε x).PosDef) (S : Finset n) {lam : n → ℝ}
    (hlam : ∀ j ∈ S, lam j ≠ 0) :
    IsUnit (colModifiedMatrix (rbfMatrix φ ε x) S lam) :=
  prop1_colModifiedMatrix_isUnit hA S hlam

/-! ### Section 4: Block Lower-Triangular Reordering, Determinant, and Decoupling -/

/-- Permutation equivalence `{i // i ∉ S} ⊕ {i // i ∈ S} ≃ n` placing smooth indices first and
singular indices second (`main.tex`, Section 4, Eq. `\eqref{block1}`). -/
def smoothSingularEquiv {n : Type*} [DecidableEq n] (S : Finset n) :
    {i : n // i ∉ S} ⊕ {i : n // i ∈ S} ≃ n :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun _ ↦ not_not.symm)).trans
    (Equiv.sumCompl (· ∉ S))

/-- Reindexing `n` via `smoothSingularEquiv S` (placing smooth nodes `{i // i ∉ S}` first and
singular nodes `{i // i ∈ S}` second) transforms `colModifiedMatrix A S (fun _ ↦ 1)` into
`blockLowerTriMatrix A_tilde C` (`main.tex`, Section 4, Eq. `\eqref{block1}`). -/
theorem colModifiedMatrix_reindex_blockLowerTriMatrix {n R : Type*} [DecidableEq n]
    [Zero R] [One R] (A : Matrix n n R) (S : Finset n) :
    (colModifiedMatrix A S (fun _ ↦ (1 : R))).submatrix
        (smoothSingularEquiv S) (smoothSingularEquiv S) =
      blockLowerTriMatrix
        (A.submatrix (fun i : {i : n // i ∉ S} ↦ i.1) (fun j : {j : n // j ∉ S} ↦ j.1))
        (A.submatrix (fun i : {i : n // i ∈ S} ↦ i.1) (fun j : {j : n // j ∉ S} ↦ j.1)) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp [smoothSingularEquiv, blockLowerTriMatrix_def, j.2]
    | inr j =>
      have hij : i.1 ≠ j.1 := fun h ↦ i.2 (h ▸ j.2)
      simp [smoothSingularEquiv, blockLowerTriMatrix_def, j.2, hij]
  | inr i =>
    cases j with
    | inl j =>
      simp [smoothSingularEquiv, blockLowerTriMatrix_def, j.2]
    | inr j =>
      by_cases hij : i = j
      · subst hij
        simp [smoothSingularEquiv, blockLowerTriMatrix_def, i.2]
      · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
        simp [smoothSingularEquiv, blockLowerTriMatrix_def, j.2, hij, hij']

/-- The determinant of the block lower-triangular system matrix equals the determinant of its
upper-left smooth block `A_tilde` (`main.tex`, Section 4, L520). -/
theorem det_blockLowerTriMatrix {m k R : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [CommRing R]
    (A_tilde : Matrix m m R) (C : Matrix k m R) :
    (blockLowerTriMatrix A_tilde C).det = A_tilde.det := by
  rw [blockLowerTriMatrix_def, Matrix.det_fromBlocks_one₂₂]
  simp

/-- The block lower-triangular system matrix is invertible if and only if its upper-left smooth
block `A_tilde` is invertible (`main.tex`, Section 4). -/
theorem isUnit_blockLowerTriMatrix {m k R : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [CommRing R]
    (A_tilde : Matrix m m R) (C : Matrix k m R) :
    IsUnit (blockLowerTriMatrix A_tilde C) ↔ IsUnit A_tilde := by
  rw [blockLowerTriMatrix_def, Matrix.isUnit_fromBlocks_zero₁₂]
  simp

/-- Forward-substitution decoupling of the block lower-triangular linear system
`M *ᵥ Sum.elim u u' = Sum.elim z z'` when `A_tilde` is invertible (`main.tex`, Section 4,
Eqs. `\eqref{flechas}` and `\eqref{sistema_b}`). -/
theorem blockLowerTriMatrix_mulVec_iff {m k R : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [CommRing R]
    {A_tilde : Matrix m m R} (hA : IsUnit A_tilde) (C : Matrix k m R)
    (u : m → R) (u' : k → R) (z : m → R) (z' : k → R) :
    blockLowerTriMatrix A_tilde C *ᵥ Sum.elim u u' = Sum.elim z z' ↔
      u = A_tilde⁻¹ *ᵥ z ∧ u' = z' - C *ᵥ u := by
  have hdet : IsUnit A_tilde.det := (Matrix.isUnit_iff_isUnit_det A_tilde).mp hA
  rw [blockLowerTriMatrix_def, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, Matrix.one_mulVec]
  constructor
  · intro h
    have hz : A_tilde *ᵥ u = z := congrArg (fun v ↦ v ∘ Sum.inl) h
    have hz' : C *ᵥ u + u' = z' := congrArg (fun v ↦ v ∘ Sum.inr) h
    have hu : u = A_tilde⁻¹ *ᵥ z := by
      rw [← hz, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A_tilde hdet, Matrix.one_mulVec]
    have hu' : u' = z' - C *ᵥ u := eq_sub_of_add_eq' hz'
    exact ⟨hu, hu'⟩
  · rintro ⟨hu, hu'⟩
    ext i
    cases i with
    | inl i =>
      have hz : A_tilde *ᵥ u = z := by
        rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A_tilde hdet, Matrix.one_mulVec]
      simpa using congrFun hz i
    | inr i =>
      have hz' : C *ᵥ u + u' = z' := by
        rw [hu']
        exact add_sub_cancel (C *ᵥ u) z'
      simpa using congrFun hz' i

/-- Explicit block lower-triangular inverse of `blockLowerTriMatrix A_tilde C` when `A_tilde` is
invertible (`main.tex`, Section 4, L574). -/
theorem inv_blockLowerTriMatrix {m k R : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [CommRing R]
    (A_tilde : Matrix m m R) (C : Matrix k m R) (hA : IsUnit A_tilde) :
    (blockLowerTriMatrix A_tilde C)⁻¹ = Matrix.fromBlocks A_tilde⁻¹ 0 (-(C * A_tilde⁻¹)) 1 := by
  rw [blockLowerTriMatrix_def,
    Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff A_tilde C 1 (by simp [hA])]
  simp

/-! ### Section 4: Matrix $\ell^\infty$ Operator Norm and Condition Number Bound (Lemma 2) -/

/-- Block upper bound for the matrix $\ell^\infty$ operator norm of a $2 \times 2$ block matrix
(`main.tex`, Section 4, L579-580). -/
theorem linftyOpNorm_fromBlocks_le {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (P : Matrix m₁ n₁ ℝ) (Q : Matrix m₁ n₂ ℝ) (R : Matrix m₂ n₁ ℝ) (S : Matrix m₂ n₂ ℝ) :
    ‖Matrix.fromBlocks P Q R S‖ ≤ max (‖P‖ + ‖Q‖) (‖R‖ + ‖S‖) := by
  rw [Matrix.linfty_opNorm_def]
  have hsup : ((Finset.univ : Finset (m₁ ⊕ m₂)).sup fun i : m₁ ⊕ m₂ ↦
      ∑ j : n₁ ⊕ n₂, ‖Matrix.fromBlocks P Q R S i j‖₊) ≤
      max (‖P‖₊ + ‖Q‖₊) (‖R‖₊ + ‖S‖₊) := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [Fintype.sum_sum_type]
    cases i with
    | inl i₁ =>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
      have hP : (∑ j₁ : n₁, ‖P i₁ j₁‖₊) ≤ ‖P‖₊ := by
        rw [Matrix.linfty_opNNNorm_def]
        exact Finset.le_sup (f := fun r : m₁ ↦ ∑ j₁ : n₁, ‖P r j₁‖₊) (Finset.mem_univ i₁)
      have hQ : (∑ j₂ : n₂, ‖Q i₁ j₂‖₊) ≤ ‖Q‖₊ := by
        rw [Matrix.linfty_opNNNorm_def]
        exact Finset.le_sup (f := fun r : m₁ ↦ ∑ j₂ : n₂, ‖Q r j₂‖₊) (Finset.mem_univ i₁)
      exact le_trans (add_le_add hP hQ) (le_max_left _ _)
    | inr i₂ =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
      have hR : (∑ j₁ : n₁, ‖R i₂ j₁‖₊) ≤ ‖R‖₊ := by
        rw [Matrix.linfty_opNNNorm_def]
        exact Finset.le_sup (f := fun r : m₂ ↦ ∑ j₁ : n₁, ‖R r j₁‖₊) (Finset.mem_univ i₂)
      have hS : (∑ j₂ : n₂, ‖S i₂ j₂‖₊) ≤ ‖S‖₊ := by
        rw [Matrix.linfty_opNNNorm_def]
        exact Finset.le_sup (f := fun r : m₂ ↦ ∑ j₂ : n₂, ‖S r j₂‖₊) (Finset.mem_univ i₂)
      exact le_trans (add_le_add hR hS) (le_max_right _ _)
  exact_mod_cast hsup

/-- The $\ell^\infty$ operator norm of the identity matrix on `k` is at most `1` (even when `k`
is empty). -/
private theorem linftyOpNorm_one_le_one {k : Type*} [Fintype k] [DecidableEq k] :
    ‖(1 : Matrix k k ℝ)‖ ≤ 1 := by
  by_cases hk : Nonempty k
  · exact le_of_eq (Matrix.linfty_opNormOneClass.norm_one)
  · rw [Matrix.linfty_opNorm_def]
    have huniv : (Finset.univ : Finset k) = ∅ :=
      Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hk)
    simp [huniv]

/-- An invertible square matrix over a nonempty index type has strictly positive $\ell^\infty$
operator norm. -/
private theorem linftyOpNorm_pos_of_isUnit {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {A : Matrix m m ℝ} (hA : IsUnit A) :
    0 < ‖A‖ := by
  refine lt_of_le_of_ne (norm_nonneg A) (fun h0 ↦ ?_)
  have hA0 : A = 0 := norm_eq_zero.mp h0.symm
  subst hA0
  have hdet : (0 : Matrix m m ℝ).det = 0 := Matrix.det_zero
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hA).ne_zero hdet

/-- Upper bound on the $\ell^\infty$ operator norm of `blockLowerTriMatrix A_tilde C`
(`main.tex`, Section 4, Lemma 2). -/
theorem linftyOpNorm_blockLowerTriMatrix_le {m k : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [Fintype k] [DecidableEq k]
    {A_tilde : Matrix m m ℝ} (hA : IsUnit A_tilde) (C : Matrix k m ℝ) :
    ‖blockLowerTriMatrix A_tilde C‖ ≤ ‖A_tilde‖ * max 1 ((1 + ‖C‖) / ‖A_tilde‖) := by
  have hpos : 0 < ‖A_tilde‖ := linftyOpNorm_pos_of_isUnit hA
  have hblk : ‖blockLowerTriMatrix A_tilde C‖ ≤
      max (‖A_tilde‖ + ‖(0 : Matrix m k ℝ)‖) (‖C‖ + ‖(1 : Matrix k k ℝ)‖) := by
    rw [blockLowerTriMatrix_def]
    exact linftyOpNorm_fromBlocks_le A_tilde 0 C 1
  have h1 : ‖(1 : Matrix k k ℝ)‖ ≤ 1 := linftyOpNorm_one_le_one
  have hmax : max (‖A_tilde‖ + ‖(0 : Matrix m k ℝ)‖) (‖C‖ + ‖(1 : Matrix k k ℝ)‖) ≤
      max ‖A_tilde‖ (1 + ‖C‖) := by
    simp only [norm_zero, add_zero]
    exact max_le_max_left ‖A_tilde‖ (by linarith)
  have hrewrite : ‖A_tilde‖ * max 1 ((1 + ‖C‖) / ‖A_tilde‖) = max ‖A_tilde‖ (1 + ‖C‖) := by
    rw [mul_max_of_nonneg _ _ hpos.le, mul_one, mul_div_cancel₀ _ hpos.ne']
  rw [hrewrite]
  exact hblk.trans hmax

/-- Upper bound on the $\ell^\infty$ operator norm of `(blockLowerTriMatrix A_tilde C)⁻¹`
(`main.tex`, Section 4, Lemma 2). -/
theorem linftyOpNorm_inv_blockLowerTriMatrix_le {m k : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] [Fintype k] [DecidableEq k]
    {A_tilde : Matrix m m ℝ} (hA : IsUnit A_tilde) (C : Matrix k m ℝ) :
    ‖(blockLowerTriMatrix A_tilde C)⁻¹‖ ≤
      ‖A_tilde⁻¹‖ * max 1 (‖C‖ + 1 / ‖A_tilde⁻¹‖) := by
  have hAinv_unit : IsUnit A_tilde⁻¹ := by
    simpa [Matrix.nonsing_inv_eq_ringInverse] using hA.unit⁻¹.isUnit
  have hpos : 0 < ‖A_tilde⁻¹‖ := linftyOpNorm_pos_of_isUnit hAinv_unit
  have hblk : ‖(blockLowerTriMatrix A_tilde C)⁻¹‖ ≤
      max (‖A_tilde⁻¹‖ + ‖(0 : Matrix m k ℝ)‖)
        (‖-(C * A_tilde⁻¹)‖ + ‖(1 : Matrix k k ℝ)‖) := by
    rw [inv_blockLowerTriMatrix A_tilde C hA]
    exact linftyOpNorm_fromBlocks_le A_tilde⁻¹ 0 (-(C * A_tilde⁻¹)) 1
  have hmul : ‖-(C * A_tilde⁻¹)‖ ≤ ‖C‖ * ‖A_tilde⁻¹‖ := by
    rw [norm_neg]
    exact Matrix.linfty_opNorm_mul C A_tilde⁻¹
  have h1 : ‖(1 : Matrix k k ℝ)‖ ≤ 1 := linftyOpNorm_one_le_one
  have hmax :
      max (‖A_tilde⁻¹‖ + ‖(0 : Matrix m k ℝ)‖) (‖-(C * A_tilde⁻¹)‖ + ‖(1 : Matrix k k ℝ)‖) ≤
        max ‖A_tilde⁻¹‖ (‖A_tilde⁻¹‖ * ‖C‖ + 1) := by
    simp only [norm_zero, add_zero]
    refine max_le_max_left ‖A_tilde⁻¹‖ ?_
    nlinarith [mul_comm ‖C‖ ‖A_tilde⁻¹‖]
  have hrewrite :
      ‖A_tilde⁻¹‖ * max 1 (‖C‖ + 1 / ‖A_tilde⁻¹‖) = max ‖A_tilde⁻¹‖ (‖A_tilde⁻¹‖ * ‖C‖ + 1) := by
    rw [mul_max_of_nonneg _ _ hpos.le, mul_one, mul_add, mul_one_div_cancel hpos.ne']
  rw [hrewrite]
  exact hblk.trans hmax

/-- Condition-number upper bound for the reordered block lower-triangular interpolation matrix
`M = [[A_tilde, 0], [C, I]]` in the $\ell^\infty$ matrix norm (`main.tex`, Section 4, Lemma 2). -/
theorem lemma2_linftyCondNumber_blockLowerTriMatrix_le {m k : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] [Fintype k] [DecidableEq k]
    {A_tilde : Matrix m m ℝ} (hA : IsUnit A_tilde) (C : Matrix k m ℝ) :
    (blockLowerTriMatrix A_tilde C).linftyCondNumber ≤
      A_tilde.linftyCondNumber *
        max 1 ((1 + ‖C‖) / ‖A_tilde‖) *
        max 1 (‖C‖ + 1 / ‖A_tilde⁻¹‖) := by
  rw [Matrix.linftyCondNumber_def, Matrix.linftyCondNumber_def]
  have hM : ‖blockLowerTriMatrix A_tilde C‖ ≤ ‖A_tilde‖ * max 1 ((1 + ‖C‖) / ‖A_tilde‖) :=
    linftyOpNorm_blockLowerTriMatrix_le hA C
  have hMinv : ‖(blockLowerTriMatrix A_tilde C)⁻¹‖ ≤
      ‖A_tilde⁻¹‖ * max 1 (‖C‖ + 1 / ‖A_tilde⁻¹‖) :=
    linftyOpNorm_inv_blockLowerTriMatrix_le hA C
  calc
    ‖blockLowerTriMatrix A_tilde C‖ * ‖(blockLowerTriMatrix A_tilde C)⁻¹‖
      ≤ (‖A_tilde‖ * max 1 ((1 + ‖C‖) / ‖A_tilde‖)) *
          (‖A_tilde⁻¹‖ * max 1 (‖C‖ + 1 / ‖A_tilde⁻¹‖)) :=
        mul_le_mul hM hMinv (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _)))
    _ = ‖A_tilde‖ * ‖A_tilde⁻¹‖ *
          max 1 ((1 + ‖C‖) / ‖A_tilde‖) *
          max 1 (‖C‖ + 1 / ‖A_tilde⁻¹‖) := by
        ring

end

end Papers.arxiv_2603_23074
