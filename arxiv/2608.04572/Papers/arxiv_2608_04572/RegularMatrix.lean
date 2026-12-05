module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keshab Chandra Bakshi, Indrajit Ghosh,
   Sumit Kumar, "A Complete Characterization of Regular Inclusions of Finite Dimensional
   $C^*$-algebras", arXiv:2608.04572, https://arxiv.org/abs/2608.04572. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Block
public import Mathlib.NumberTheory.Divisors

import Mathlib.Combinatorics.Enumerative.Composition

/-!
# Regular Matrices, Normalizer Matrices, and OEIS Counting Formulas

Formalizes Section 1 and the matrix-combinatorial Proposition 2.9 of Bakshi, Ghosh, and Kumar
(`arXiv:2608.04572`) under standard Lean axioms: regular matrices, normalizer matrices, the
block-diagonal permutation characterization, and the exact OEIS counting formulas (`A034729`,
`A007425`, and Table 1).

## Main declarations

- `rowSupport`, `IsRegularMatrix`, `IsNormalizerMatrix`,
  `isRegularMatrix_iff_forall_pos_eq`, `isRegularMatrix_iff_isNormalizerMatrix`,
  `isRegularMatrix_submatrix_equiv`, `exists_perm_blockDiagonal_pos_of_isRegularMatrix`,
  `isRegularMatrix_iff_exists_perm_blockDiagonal`.
- `regularTuplePairSet`, `unitaryRegularTuplePairSet`, `finite_regularTuplePairSet`,
  `finite_unitaryRegularTuplePairSet`, `card_regularTuplePairSet_eq`,
  `card_unitaryRegularTuplePairSet_eq`, `table1_formula_values`.

## Source correspondence

- `sections/intro.tex`:
  - OEIS formulas (`A034729`, `A007425`) and `\label{tab:formula_values}`:
    `regularTuplePairSet`, `unitaryRegularTuplePairSet`, `card_regularTuplePairSet_eq`,
    `card_unitaryRegularTuplePairSet_eq`, `table1_formula_values`.
  - `\label{def:regular_mat}`: `rowSupport`, `IsRegularMatrix`, `isRegularMatrix_iff_forall_pos_eq`.
- `sections/prelims.tex`:
  - `\label{prop:reg_mat-iff-normaliser_mat}`: `IsNormalizerMatrix`,
    `isRegularMatrix_iff_isNormalizerMatrix`, `isRegularMatrix_iff_exists_perm_blockDiagonal`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2608_04572

/-! ### Regular Matrices, Normalizer Matrices, and Block-Diagonal Permutations -/

section RegularMatrices

/-- The support $\{j : \Lambda_{ij} > 0\}$ of the $i$-th row of a nonnegative integer matrix
$\Lambda$. -/
def rowSupport {m n : Type*} [Fintype n] (Λ : Matrix m n ℕ) (i : m) : Finset n :=
  Finset.univ.filter (fun j ↦ 0 < Λ i j)

/-- Definitional formula for `rowSupport`. -/
theorem rowSupport_def {m n : Type*} [Fintype n] (Λ : Matrix m n ℕ) (i : m) :
    rowSupport Λ i = Finset.univ.filter (fun j ↦ 0 < Λ i j) := rfl

/-- Membership characterization for `rowSupport`. -/
@[simp, grind =] theorem mem_rowSupport_iff {m n : Type*} [Fintype n] {Λ : Matrix m n ℕ}
    {i : m} {j : n} : j ∈ rowSupport Λ i ↔ 0 < Λ i j := by
  simp [rowSupport_def]

/-- A nonnegative integer matrix $\Lambda$ is **regular** if in every row all positive entries
are equal to a positive integer $p_i$, and any two columns in the same row support are identical. -/
def IsRegularMatrix {m n : Type*} [Fintype n] (Λ : Matrix m n ℕ) : Prop :=
  (∀ i : m, ∃ p : ℕ, 0 < p ∧ ∀ j ∈ rowSupport Λ i, Λ i j = p) ∧
    (∀ i : m, ∀ j ∈ rowSupport Λ i, ∀ j' ∈ rowSupport Λ i, ∀ i' : m, Λ i' j = Λ i' j')

/-- Definitional unfolding of `IsRegularMatrix`. -/
theorem isRegularMatrix_def {m n : Type*} [Fintype n] (Λ : Matrix m n ℕ) :
    IsRegularMatrix Λ =
      ((∀ i : m, ∃ p : ℕ, 0 < p ∧ ∀ j ∈ rowSupport Λ i, Λ i j = p) ∧
        (∀ i : m, ∀ j ∈ rowSupport Λ i, ∀ j' ∈ rowSupport Λ i, ∀ i' : m, Λ i' j = Λ i' j')) := rfl

/-- Logical characterization of `IsRegularMatrix`. -/
@[simp, grind =] theorem isRegularMatrix_iff {m n : Type*} [Fintype n] {Λ : Matrix m n ℕ} :
    IsRegularMatrix Λ ↔
      (∀ i : m, ∃ p : ℕ, 0 < p ∧ ∀ j ∈ rowSupport Λ i, Λ i j = p) ∧
        (∀ i : m, ∀ j ∈ rowSupport Λ i, ∀ j' ∈ rowSupport Λ i, ∀ i' : m, Λ i' j = Λ i' j') :=
  Iff.rfl

/-- Equivalent characterization of `IsRegularMatrix` stating that all positive entries in each row
are equal and any two columns sharing a positive entry in some row coincide everywhere. -/
theorem isRegularMatrix_iff_forall_pos_eq {m n : Type*} [Fintype n] {Λ : Matrix m n ℕ} :
    IsRegularMatrix Λ ↔
      (∀ i : m, ∀ j j' : n, 0 < Λ i j → 0 < Λ i j' → Λ i j = Λ i j') ∧
        (∀ i : m, ∀ j ∈ rowSupport Λ i, ∀ j' ∈ rowSupport Λ i, ∀ i' : m, Λ i' j = Λ i' j') := by
  rw [isRegularMatrix_iff]
  refine and_congr_left' ⟨fun h i j j' hj hj' ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨p, _, hp⟩ := h i
    rw [hp j (mem_rowSupport_iff.mpr hj), hp j' (mem_rowSupport_iff.mpr hj')]
  · by_cases hne : (rowSupport Λ i).Nonempty
    · obtain ⟨j₀, hj₀⟩ := hne
      exact ⟨Λ i j₀, mem_rowSupport_iff.mp hj₀,
        fun j hj ↦ h i j j₀ (mem_rowSupport_iff.mp hj) (mem_rowSupport_iff.mp hj₀)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, Nat.one_pos, fun j hj ↦ absurd (hne ▸ hj) (Finset.notMem_empty j)⟩

/-- A nonnegative integer matrix $\Lambda$ is a **normalizer matrix** if in each row all nonzero
entries coincide, and whenever $\Lambda_{ij} = 0$ while $\Lambda_{kj} \neq 0$, every column $l$
with $\Lambda_{il} \neq 0$ satisfies $\Lambda_{kl} = 0$. -/
def IsNormalizerMatrix {m n : Type*} (Λ : Matrix m n ℕ) : Prop :=
  (∀ i : m, ∀ j j' : n, Λ i j ≠ 0 → Λ i j' ≠ 0 → Λ i j = Λ i j') ∧
    (∀ i k : m, (∃ j : n, Λ i j = 0 ∧ Λ k j ≠ 0) → ∀ l : n, Λ i l ≠ 0 → Λ k l = 0)

/-- Definitional unfolding of `IsNormalizerMatrix`. -/
theorem isNormalizerMatrix_def {m n : Type*} (Λ : Matrix m n ℕ) :
    IsNormalizerMatrix Λ =
      ((∀ i : m, ∀ j j' : n, Λ i j ≠ 0 → Λ i j' ≠ 0 → Λ i j = Λ i j') ∧
        (∀ i k : m, (∃ j : n, Λ i j = 0 ∧ Λ k j ≠ 0) → ∀ l : n, Λ i l ≠ 0 → Λ k l = 0)) := rfl

/-- Logical characterization of `IsNormalizerMatrix`. -/
@[simp, grind =] theorem isNormalizerMatrix_iff {m n : Type*} {Λ : Matrix m n ℕ} :
    IsNormalizerMatrix Λ ↔
      (∀ i : m, ∀ j j' : n, Λ i j ≠ 0 → Λ i j' ≠ 0 → Λ i j = Λ i j') ∧
        (∀ i k : m, (∃ j : n, Λ i j = 0 ∧ Λ k j ≠ 0) → ∀ l : n, Λ i l ≠ 0 → Λ k l = 0) :=
  Iff.rfl

/-- A nonnegative integer matrix is regular if and only if it is a normalizer matrix. -/
theorem isRegularMatrix_iff_isNormalizerMatrix {m n : Type*} [Fintype n] (Λ : Matrix m n ℕ) :
    IsRegularMatrix Λ ↔ IsNormalizerMatrix Λ := by
  rw [isRegularMatrix_iff_forall_pos_eq, isNormalizerMatrix_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j j' hj hj' ↦ h1 i j j' (Nat.pos_of_ne_zero hj)
      (Nat.pos_of_ne_zero hj'), fun i k ⟨j, hij0, hkj⟩ l hil ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i j j' hj hj' ↦ h1 i j j' hj.ne' hj'.ne', fun i j hj j' hj' k ↦ ?_⟩⟩
  · by_contra hkl
    have hcol := h2 k j (mem_rowSupport_iff.mpr (Nat.pos_of_ne_zero hkj))
      l (mem_rowSupport_iff.mpr (Nat.pos_of_ne_zero hkl)) i
    exact hil (hcol.symm.trans hij0)
  · have hij : Λ i j ≠ 0 := (mem_rowSupport_iff.mp hj).ne'
    have hij' : Λ i j' ≠ 0 := (mem_rowSupport_iff.mp hj').ne'
    by_cases hkj : Λ k j = 0
    · by_cases hkj' : Λ k j' = 0
      · exact hkj.trans hkj'.symm
      · exfalso
        have hk0 : Λ k j = 0 := hkj
        have hi_ne : Λ i j ≠ 0 := hij
        have h_eq : Λ i j' = 0 := h2 k i ⟨j, hk0, hi_ne⟩ j' hkj'
        exact hij' h_eq
    · by_cases hkj' : Λ k j' = 0
      · exfalso
        have hk0 : Λ k j' = 0 := hkj'
        have hi_ne : Λ i j' ≠ 0 := hij'
        have h_eq : Λ i j = 0 := h2 k i ⟨j', hk0, hi_ne⟩ j hkj
        exact hij h_eq
      · exact h1 k j j' hkj hkj'

/-- Reindexing rows and columns by equivalences preserves `IsRegularMatrix`. -/
theorem isRegularMatrix_submatrix_equiv {m n m' n' : Type*} [Fintype n] [Fintype n']
    (Λ : Matrix m n ℕ) (eRow : m' ≃ m) (eCol : n' ≃ n) :
    IsRegularMatrix (Λ.submatrix eRow eCol) ↔ IsRegularMatrix Λ := by
  simp only [isRegularMatrix_iff_forall_pos_eq, mem_rowSupport_iff, Matrix.submatrix_apply]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j j' hj hj' ↦ ?_, fun i j hj j' hj' k ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i j j' hj hj' ↦ h1 (eRow i) (eCol j) (eCol j') hj hj',
      fun i j hj j' hj' k ↦ h2 (eRow i) (eCol j) hj (eCol j') hj' (eRow k)⟩⟩
  · simpa using h1 (eRow.symm i) (eCol.symm j) (eCol.symm j') (by simpa using hj)
      (by simpa using hj')
  · simpa using h2 (eRow.symm i) (eCol.symm j) (by simpa using hj)
      (eCol.symm j') (by simpa using hj') (eRow.symm k)

private lemma rowSupport_eq_or_disjoint_of_isRegularMatrix {m n : Type*} [Fintype n]
    {Λ : Matrix m n ℕ} (hΛ : IsRegularMatrix Λ) (i₁ i₂ : m) :
    rowSupport Λ i₁ = rowSupport Λ i₂ ∨ Disjoint (rowSupport Λ i₁) (rowSupport Λ i₂) := by
  classical
  by_cases hdisj : Disjoint (rowSupport Λ i₁) (rowSupport Λ i₂)
  · exact Or.inr hdisj
  · left
    rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨j₀, hj₀₁, hj₀₂⟩ := hdisj
    ext j
    simp only [mem_rowSupport_iff]
    refine ⟨fun hj₁ ↦ ?_, fun hj₂ ↦ ?_⟩
    · have heq := hΛ.2 i₁ j (mem_rowSupport_iff.mpr hj₁) j₀ hj₀₁ i₂
      change Λ i₂ j = Λ i₂ j₀ at heq
      rw [heq]; exact mem_rowSupport_iff.mp hj₀₂
    · have heq := hΛ.2 i₂ j (mem_rowSupport_iff.mpr hj₂) j₀ hj₀₂ i₁
      change Λ i₁ j = Λ i₁ j₀ at heq
      rw [heq]; exact mem_rowSupport_iff.mp hj₀₁

private def sigmaFiberEquiv {α : Type*} {M : ℕ}
    (f : α → Fin M) : (Σ m : Fin M, {a : α // f a = m}) ≃ α where
  toFun s := s.2.1
  invFun a := ⟨f a, ⟨a, rfl⟩⟩
  left_inv := fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl
  right_inv _ := rfl

private lemma exists_perm_blockDiagonal_pos_aux {l k : ℕ} (Λ : Matrix (Fin l) (Fin k) ℕ)
    (hΛ : IsRegularMatrix Λ) (hrow : ∀ i : Fin l, ∃ j : Fin k, 0 < Λ i j)
    (hcol : ∀ j : Fin k, ∃ i : Fin l, 0 < Λ i j) :
    ∃ (M : ℕ) (r c : Fin M → ℕ) (_ : ∑ m, r m = l) (_ : ∑ m, c m = k)
      (eRow : (Σ m : Fin M, Fin (r m)) ≃ Fin l)
      (eCol : (Σ m : Fin M, Fin (c m)) ≃ Fin k)
      (B : ∀ m : Fin M, Matrix (Fin (r m)) (Fin (c m)) ℕ),
      (∀ m : Fin M, 0 < r m ∧ 0 < c m) ∧
      (∀ m (i : Fin (r m)), ∃ p : ℕ, 0 < p ∧ ∀ j : Fin (c m), B m i j = p) ∧
      Λ.submatrix eRow eCol = Matrix.blockDiagonal' B := by
  classical
  let Sset : Finset (Finset (Fin k)) := Finset.univ.image (rowSupport Λ)
  let M : ℕ := Sset.card
  let eS : Fin M ≃ Sset := (Fintype.equivFinOfCardEq (Fintype.card_coe Sset)).symm
  have hrow_mem : ∀ i : Fin l, rowSupport Λ i ∈ Sset :=
    fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  let fRow : Fin l → Fin M := fun i ↦ eS.symm ⟨rowSupport Λ i, hrow_mem i⟩
  have hfRow_spec : ∀ i : Fin l, (eS (fRow i)).1 = rowSupport Λ i := fun i ↦ by simp [fRow]
  have hcol_ex : ∀ j : Fin k, ∃ m : Fin M, j ∈ (eS m).1 := fun j ↦ by
    obtain ⟨i, hi⟩ := hcol j
    exact ⟨fRow i, by rw [hfRow_spec]; exact mem_rowSupport_iff.mpr hi⟩
  have hS_disj : ∀ {m₁ m₂ : Fin M}, m₁ ≠ m₂ → Disjoint (eS m₁).1 (eS m₂).1 := by
    intro m₁ m₂ hne
    obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp (eS m₁).2
    obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp (eS m₂).2
    rw [← hi₁, ← hi₂]
    rcases rowSupport_eq_or_disjoint_of_isRegularMatrix hΛ i₁ i₂ with heq | hdisj
    · exact absurd (eS.injective (Subtype.ext (hi₁.symm.trans (heq.trans hi₂)))) hne
    · exact hdisj
  choose fCol hfCol using hcol_ex
  have hfCol_iff : ∀ (j : Fin k) (m : Fin M), j ∈ (eS m).1 ↔ fCol j = m := fun j m ↦
    ⟨fun hjm ↦ by
      by_contra hne
      exact Finset.disjoint_left.mp (hS_disj hne) (hfCol j) hjm,
     fun h ↦ h ▸ hfCol j⟩
  let Rtype : Fin M → Type := fun m ↦ {i : Fin l // fRow i = m}
  let Ctype : Fin M → Type := fun m ↦ {j : Fin k // fCol j = m}
  let r : Fin M → ℕ := fun m ↦ Fintype.card (Rtype m)
  let c : Fin M → ℕ := fun m ↦ Fintype.card (Ctype m)
  let eR : ∀ m, Fin (r m) ≃ Rtype m := fun m ↦ (Fintype.equivFin (Rtype m)).symm
  let eC : ∀ m, Fin (c m) ≃ Ctype m := fun m ↦ (Fintype.equivFin (Ctype m)).symm
  let eRow : (Σ m : Fin M, Fin (r m)) ≃ Fin l :=
    (Equiv.sigmaCongrRight eR).trans (sigmaFiberEquiv fRow)
  let eCol : (Σ m : Fin M, Fin (c m)) ≃ Fin k :=
    (Equiv.sigmaCongrRight eC).trans (sigmaFiberEquiv fCol)
  have hr : ∑ m, r m = l := by
    have hcard := Fintype.card_congr eRow
    simpa [Fintype.card_sigma, Fintype.card_fin] using hcard
  have hc : ∑ m, c m = k := by
    have hcard := Fintype.card_congr eCol
    simpa [Fintype.card_sigma, Fintype.card_fin] using hcard
  let B : ∀ m : Fin M, Matrix (Fin (r m)) (Fin (c m)) ℕ :=
    fun m ↦ Matrix.of fun a b ↦ Λ (eR m a).1 (eC m b).1
  refine ⟨M, r, c, hr, hc, eRow, eCol, B, fun m ↦ ⟨?_, ?_⟩, fun m a ↦ ?_, ?_⟩
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (eS m).2
    have hfm : fRow i = m := eS.injective (Subtype.ext ((hfRow_spec i).trans hi))
    exact Fintype.card_pos_iff.mpr ⟨⟨i, hfm⟩⟩
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (eS m).2
    obtain ⟨j, hj⟩ := hrow i
    have hjm : j ∈ (eS m).1 := hi ▸ mem_rowSupport_iff.mpr hj
    exact Fintype.card_pos_iff.mpr ⟨⟨j, (hfCol_iff j m).mp hjm⟩⟩
  · obtain ⟨p, hp0, hp⟩ := hΛ.1 (eR m a).1
    refine ⟨p, hp0, fun b ↦ hp (eC m b).1 ?_⟩
    have hrow_a : rowSupport Λ (eR m a).1 = (eS m).1 := by
      rw [← hfRow_spec (eR m a).1, (eR m a).2]
    rw [hrow_a, hfCol_iff]
    exact (eC m b).2
  · ext ⟨m₁, a⟩ ⟨m₂, b⟩
    simp only [Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]
    have hsupp : rowSupport Λ (eR m₁ a).1 = (eS m₁).1 := by
      rw [← hfRow_spec (eR m₁ a).1, (eR m₁ a).2]
    by_cases hm : m₁ = m₂
    · subst hm
      simp only [↓reduceDIte, cast_eq]
      rfl
    · rw [dite_eq_right hm]
      by_contra hpos
      have hmem : (eC m₂ b).1 ∈ rowSupport Λ (eR m₁ a).1 := by
        rw [mem_rowSupport_iff]
        exact Nat.pos_of_ne_zero hpos
      rw [hsupp, hfCol_iff, (eC m₂ b).2] at hmem
      exact hm hmem.symm

/-- When every row and every column of a regular matrix $\Lambda$ contains at least one positive
entry, $\Lambda$ is permutation-equivalent to a block-diagonal matrix with nonempty blocks in which
each block row is a constant positive integer. -/
theorem exists_perm_blockDiagonal_pos_of_isRegularMatrix {l k : ℕ} (Λ : Matrix (Fin l) (Fin k) ℕ)
    (hΛ : IsRegularMatrix Λ) (hrow : ∀ i : Fin l, ∃ j : Fin k, 0 < Λ i j)
    (hcol : ∀ j : Fin k, ∃ i : Fin l, 0 < Λ i j) :
    ∃ (M : ℕ) (r c : Fin M → ℕ) (_ : ∑ m, r m = l) (_ : ∑ m, c m = k)
      (eRow : (Σ m : Fin M, Fin (r m)) ≃ Fin l)
      (eCol : (Σ m : Fin M, Fin (c m)) ≃ Fin k)
      (B : ∀ m : Fin M, Matrix (Fin (r m)) (Fin (c m)) ℕ),
      (∀ m : Fin M, 0 < r m ∧ 0 < c m) ∧
      (∀ m (i : Fin (r m)), ∃ p : ℕ, 0 < p ∧ ∀ j : Fin (c m), B m i j = p) ∧
      Λ.submatrix eRow eCol = Matrix.blockDiagonal' B :=
  exists_perm_blockDiagonal_pos_aux Λ hΛ hrow hcol

private def splitFinsetEquiv {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    S ⊕ (Sᶜ : Finset α) ≃ α where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun a := if h : a ∈ S then Sum.inl ⟨a, h⟩ else Sum.inr ⟨a, Finset.mem_compl.mpr h⟩
  left_inv := by
    rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · simp [ha]
    · have hna : a ∉ S := Finset.mem_compl.mp ha; simp [hna]
  right_inv a := by by_cases h : a ∈ S <;> simp [h]

private def appendZeroBlockSumEquiv (M : ℕ) (f : Fin M → ℕ) (l₀ k₀ : ℕ) :
    (Σ m : Fin (M + 2), Fin (if h : m.1 < M then f ⟨m.1, h⟩ else if m.1 = M then l₀ else k₀)) ≃
      ((Σ m : Fin M, Fin (f m)) ⊕ Fin l₀) ⊕ Fin k₀ where
  toFun s :=
    if h1 : s.1.1 < M then
      Sum.inl (Sum.inl ⟨⟨s.1.1, h1⟩, Fin.cast (dite_eq_left h1) s.2⟩)
    else if h2 : s.1.1 = M then
      Sum.inl (Sum.inr (Fin.cast (by rw [dite_eq_right h1, ite_eq_left h2]) s.2))
    else
      Sum.inr (Fin.cast (by rw [dite_eq_right h1, ite_eq_right h2]) s.2)
  invFun := Sum.elim
    (Sum.elim
      (fun ⟨m₀, x⟩ ↦ ⟨⟨m₀.1, by omega⟩, Fin.cast (dite_eq_left m₀.2).symm x⟩)
      (fun y ↦ ⟨⟨M, by omega⟩,
        Fin.cast (show l₀ = if h : M < M then f ⟨M, h⟩ else if M = M then l₀ else k₀ by
          rw [dite_eq_right (Nat.lt_irrefl M), ite_eq_left rfl]) y⟩))
    (fun z ↦ ⟨⟨M + 1, by omega⟩,
      Fin.cast (show k₀ = if h : M + 1 < M then f ⟨M + 1, h⟩ else
          if M + 1 = M then l₀ else k₀ by
        rw [dite_eq_right (by omega : ¬ M + 1 < M),
          ite_eq_right (by omega : M + 1 ≠ M)]) z⟩)
  left_inv s := by
    rcases s with ⟨⟨m, hm⟩, x⟩
    by_cases h1 : m < M
    · change Sum.elim _ _ (if h1' : m < M then _ else _) = _
      rw [dite_eq_left h1, Sum.elim_inl, Sum.elim_inl]
      exact Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext rfl))
    · by_cases h2 : m = M
      · change Sum.elim _ _ (if h1' : m < M then _ else _) = _
        rw [dite_eq_right h1, dite_eq_left h2, Sum.elim_inl, Sum.elim_inr]
        subst h2
        exact Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext rfl))
      · have h3 : m = M + 1 := by omega
        change Sum.elim _ _ (if h1' : m < M then _ else _) = _
        rw [dite_eq_right h1, dite_eq_right h2, Sum.elim_inr]
        subst h3
        exact Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext rfl))
  right_inv := by
    rintro ((⟨m₀, x⟩ | y) | z)
    · have h1 : m₀.1 < M := m₀.2
      dsimp
      rw [dite_eq_left h1]
    · have h1 : ¬ M < M := Nat.lt_irrefl M
      dsimp
      rw [dite_eq_right h1, dite_eq_left rfl]
    · have h1 : ¬ M + 1 < M := by omega
      have h2 : M + 1 ≠ M := by omega
      dsimp
      rw [dite_eq_right h1, dite_eq_right h2]

/-- Block-diagonal permutation characterization of regular matrices: an $l \times k$ nonnegative
integer matrix $\Lambda$ is regular if and only if after permuting rows and columns it is
block-diagonal with blocks whose rows are constant positive vectors (allowing blocks with zero rows
or zero columns to absorb all-zero rows and columns). -/
theorem isRegularMatrix_iff_exists_perm_blockDiagonal {l k : ℕ} (Λ : Matrix (Fin l) (Fin k) ℕ) :
    IsRegularMatrix Λ ↔
      ∃ (M : ℕ) (r c : Fin M → ℕ) (_ : ∑ m, r m = l) (_ : ∑ m, c m = k)
        (eRow : (Σ m : Fin M, Fin (r m)) ≃ Fin l)
        (eCol : (Σ m : Fin M, Fin (c m)) ≃ Fin k)
        (B : ∀ m : Fin M, Matrix (Fin (r m)) (Fin (c m)) ℕ),
        (∀ m (i : Fin (r m)), ∃ p : ℕ, 0 < p ∧ ∀ j : Fin (c m), B m i j = p) ∧
          Λ.submatrix eRow eCol = Matrix.blockDiagonal' B := by
  refine ⟨fun hΛ ↦ ?_, ?_⟩
  · classical
    let Rpos : Finset (Fin l) := Finset.univ.filter (fun i ↦ ∃ j : Fin k, 0 < Λ i j)
    let Cpos : Finset (Fin k) := Finset.univ.filter (fun j ↦ ∃ i : Fin l, 0 < Λ i j)
    let l₁ := Rpos.card; let l₀ := Rposᶜ.card
    let k₁ := Cpos.card; let k₀ := Cposᶜ.card
    let eR₁ : Fin l₁ ≃ Rpos := (Fintype.equivFinOfCardEq (Fintype.card_coe Rpos)).symm
    let eR₀ : Fin l₀ ≃ (Rposᶜ : Finset (Fin l)) :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe Rposᶜ)).symm
    let eC₁ : Fin k₁ ≃ Cpos := (Fintype.equivFinOfCardEq (Fintype.card_coe Cpos)).symm
    let eC₀ : Fin k₀ ≃ (Cposᶜ : Finset (Fin k)) :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe Cposᶜ)).symm
    let Λ' : Matrix (Fin l₁) (Fin k₁) ℕ := Matrix.of fun i j ↦ Λ (eR₁ i).1 (eC₁ j).1
    have hrow' : ∀ i : Fin l₁, ∃ j : Fin k₁, 0 < Λ' i j := fun i ↦ by
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp (eR₁ i).2).2
      have hjC : j ∈ Cpos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(eR₁ i).1, hj⟩⟩
      exact ⟨eC₁.symm ⟨j, hjC⟩, by simpa [Λ'] using hj⟩
    have hcol' : ∀ j : Fin k₁, ∃ i : Fin l₁, 0 < Λ' i j := fun j ↦ by
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp (eC₁ j).2).2
      have hiR : i ∈ Rpos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(eC₁ j).1, hi⟩⟩
      exact ⟨eR₁.symm ⟨i, hiR⟩, by simpa [Λ'] using hi⟩
    have hΛ' : IsRegularMatrix Λ' := by
      rw [isRegularMatrix_iff_forall_pos_eq] at hΛ ⊢
      refine ⟨fun i j j' hj hj' ↦ hΛ.1 (eR₁ i).1 (eC₁ j).1 (eC₁ j').1 hj hj',
        fun i j hj j' hj' i' ↦ ?_⟩
      rw [mem_rowSupport_iff] at hj hj'
      exact hΛ.2 (eR₁ i).1 (eC₁ j).1 (mem_rowSupport_iff.mpr hj)
        (eC₁ j').1 (mem_rowSupport_iff.mpr hj') (eR₁ i').1
    obtain ⟨M, r', c', hr', hc', eRow', eCol', B', _, hB', hsub'⟩ :=
      exists_perm_blockDiagonal_pos_aux Λ' hΛ' hrow' hcol'
    let r : Fin (M + 2) → ℕ :=
      fun m ↦ if _ : m.1 < M then r' ⟨m.1, ‹_›⟩ else if m.1 = M then l₀ else 0
    let c : Fin (M + 2) → ℕ :=
      fun m ↦ if _ : m.1 < M then c' ⟨m.1, ‹_›⟩ else if m.1 = M then 0 else k₀
    have hl_split : l₁ + l₀ = l := by simp [l₁, l₀]
    have hk_split : k₁ + k₀ = k := by simp [k₁, k₀]
    have hr_sum : ∑ m : Fin (M + 2), r m = l := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hM : ∑ m : Fin M, r m.castSucc.castSucc = l₁ := by
        rw [← hr']
        refine Finset.sum_congr rfl fun m _ ↦ dite_eq_left m.2
      have hM0 : r (Fin.last M).castSucc = l₀ := by
        have h1 : ¬ (Fin.last M : ℕ) < M := by simp
        change (if h : (Fin.last M : ℕ) < M then _ else if (Fin.last M : ℕ) = M then l₀ else 0) = l₀
        rw [dite_eq_right h1, ite_eq_left (by simp)]
      have hM1 : r (Fin.last (M + 1)) = 0 := by
        have h1 : ¬ M + 1 < M := by omega
        have h2 : M + 1 ≠ M := by omega
        change (if h : M + 1 < M then _ else if M + 1 = M then l₀ else 0) = 0
        rw [dite_eq_right h1, ite_eq_right h2]
      rw [hM, hM0, hM1, add_zero, hl_split]
    have hc_sum : ∑ m : Fin (M + 2), c m = k := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hM : ∑ m : Fin M, c m.castSucc.castSucc = k₁ := by
        rw [← hc']
        refine Finset.sum_congr rfl fun m _ ↦ dite_eq_left m.2
      have hM0 : c (Fin.last M).castSucc = 0 := by
        have h1 : ¬ (Fin.last M : ℕ) < M := by simp
        change (if h : (Fin.last M : ℕ) < M then _ else if (Fin.last M : ℕ) = M then 0 else k₀) = 0
        rw [dite_eq_right h1, ite_eq_left (by simp)]
      have hM1 : c (Fin.last (M + 1)) = k₀ := by
        have h1 : ¬ M + 1 < M := by omega
        have h2 : M + 1 ≠ M := by omega
        change (if h : M + 1 < M then _ else if M + 1 = M then 0 else k₀) = k₀
        rw [dite_eq_right h1, ite_eq_right h2]
      rw [hM, hM0, hM1, add_zero, hk_split]
    let dropRight0 : ((Σ m : Fin M, Fin (c' m)) ⊕ Fin 0) ⊕ Fin k₀ ≃
        (Σ m : Fin M, Fin (c' m)) ⊕ Fin k₀ :=
      Equiv.sumCongr
        { toFun := Sum.elim id Fin.elim0
          invFun := Sum.inl
          left_inv := by rintro (x | y) <;> [rfl; exact Fin.elim0 y]
          right_inv := fun _ ↦ rfl }
        (Equiv.refl _)
    let eRow : (Σ m : Fin (M + 2), Fin (r m)) ≃ Fin l :=
      (appendZeroBlockSumEquiv M r' l₀ 0).trans
        { toFun := Sum.elim
            (Sum.elim (fun s ↦ (eR₁ (eRow' s)).1) (fun y ↦ (eR₀ y).1))
            Fin.elim0
          invFun := fun a ↦
            if ha : a ∈ Rpos then Sum.inl (Sum.inl (eRow'.symm (eR₁.symm ⟨a, ha⟩)))
            else Sum.inl (Sum.inr (eR₀.symm ⟨a, Finset.mem_compl.mpr ha⟩))
          left_inv := by
            rintro ((s | y) | z)
            · simp
            · simp [Finset.mem_compl.mp (eR₀ y).2]
            · exact Fin.elim0 z
          right_inv := fun a ↦ by
            by_cases ha : a ∈ Rpos <;> simp [ha] }
    let eCol : (Σ m : Fin (M + 2), Fin (c m)) ≃ Fin k :=
      ((appendZeroBlockSumEquiv M c' 0 k₀).trans dropRight0).trans
        ((Equiv.sumCongr (eCol'.trans eC₁) eC₀).trans (splitFinsetEquiv Cpos))
    let B : ∀ m : Fin (M + 2), Matrix (Fin (r m)) (Fin (c m)) ℕ := fun m ↦
      Matrix.of fun i j ↦ Λ (eRow ⟨m, i⟩) (eCol ⟨m, j⟩)
    refine ⟨M + 2, r, c, hr_sum, hc_sum, eRow, eCol, B, fun m i ↦ ?_, ?_⟩
    · by_cases hm1 : m.1 < M
      · let m₀ : Fin M := ⟨m.1, hm1⟩
        let i' : Fin (r' m₀) := Fin.cast (dite_eq_left hm1) i
        obtain ⟨p, hp0, hp⟩ := hB' m₀ i'
        refine ⟨p, hp0, fun j ↦ ?_⟩
        let j' : Fin (c' m₀) := Fin.cast (dite_eq_left hm1) j
        have hsub_entry := congrFun (congrFun hsub' ⟨m₀, i'⟩) ⟨m₀, j'⟩
        simp only [Matrix.submatrix_apply, Matrix.blockDiagonal'_apply_eq, Λ',
          Matrix.of_apply] at hsub_entry
        have hrow_eq : eRow ⟨m, i⟩ = (eR₁ (eRow' ⟨m₀, i'⟩)).1 := by
          change Sum.elim _ _ (appendZeroBlockSumEquiv M r' l₀ 0 ⟨m, i⟩) = _
          dsimp [appendZeroBlockSumEquiv]
          rw [dite_eq_left hm1]
          rfl
        have hcol_eq : eCol ⟨m, j⟩ = (eC₁ (eCol' ⟨m₀, j'⟩)).1 := by
          change splitFinsetEquiv Cpos
            (Equiv.sumCongr (eCol'.trans eC₁) eC₀
              (dropRight0 (appendZeroBlockSumEquiv M c' 0 k₀ ⟨m, j⟩))) = _
          dsimp [appendZeroBlockSumEquiv]
          rw [dite_eq_left hm1]
          rfl
        change Λ (eRow ⟨m, i⟩) (eCol ⟨m, j⟩) = p
        rw [hrow_eq, hcol_eq]
        exact hsub_entry.trans (hp j')
      · by_cases hm2 : m.1 = M
        · refine ⟨1, Nat.one_pos, fun j ↦ ?_⟩
          exfalso
          have hj0 : j.1 < 0 := by
            have hc0 : c m = 0 := by
              change (if h : m.1 < M then _ else if m.1 = M then 0 else k₀) = 0
              rw [dite_eq_right hm1, ite_eq_left hm2]
            exact hc0 ▸ j.2
          exact Nat.not_lt_zero _ hj0
        · exfalso
          have hi0 : i.1 < 0 := by
            have hr0 : r m = 0 := by
              change (if h : m.1 < M then _ else if m.1 = M then l₀ else 0) = 0
              rw [dite_eq_right hm1, ite_eq_right hm2]
            exact hr0 ▸ i.2
          exact Nat.not_lt_zero _ hi0
    · ext ⟨m₁, a⟩ ⟨m₂, b⟩
      simp only [Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]
      by_cases hm : m₁ = m₂
      · subst hm; simp only [↓reduceDIte, cast_eq]; rfl
      · rw [dite_eq_right hm]
        by_cases hm1 : m₁.1 < M
        · let m₁₀ : Fin M := ⟨m₁.1, hm1⟩
          by_cases hm2 : m₂.1 < M
          · let m₂₀ : Fin M := ⟨m₂.1, hm2⟩
            have hne₀ : m₁₀ ≠ m₂₀ :=
              fun h ↦ hm (Fin.ext (by simpa [m₁₀, m₂₀] using congrArg Fin.val h))
            let a' : Fin (r' m₁₀) := Fin.cast (dite_eq_left hm1) a
            let b' : Fin (c' m₂₀) := Fin.cast (dite_eq_left hm2) b
            have hsub_entry := congrFun (congrFun hsub' ⟨m₁₀, a'⟩) ⟨m₂₀, b'⟩
            simp only [Matrix.submatrix_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hne₀,
              Λ', Matrix.of_apply] at hsub_entry
            have hrow_eq : eRow ⟨m₁, a⟩ = (eR₁ (eRow' ⟨m₁₀, a'⟩)).1 := by
              change Sum.elim _ _ (appendZeroBlockSumEquiv M r' l₀ 0 ⟨m₁, a⟩) = _
              dsimp [appendZeroBlockSumEquiv]
              rw [dite_eq_left hm1]; rfl
            have hcol_eq : eCol ⟨m₂, b⟩ = (eC₁ (eCol' ⟨m₂₀, b'⟩)).1 := by
              change splitFinsetEquiv Cpos
                (Equiv.sumCongr (eCol'.trans eC₁) eC₀
                  (dropRight0 (appendZeroBlockSumEquiv M c' 0 k₀ ⟨m₂, b⟩))) = _
              dsimp [appendZeroBlockSumEquiv]
              rw [dite_eq_left hm2]; rfl
            rw [hrow_eq, hcol_eq]; exact hsub_entry
          · by_cases hm2' : m₂.1 = M
            · exfalso
              have hb0 : b.1 < 0 := by
                have hc0 : c m₂ = 0 := by
                  change (if h : m₂.1 < M then _ else if m₂.1 = M then 0 else k₀) = 0
                  rw [dite_eq_right hm2, ite_eq_left hm2']
                exact hc0 ▸ b.2
              exact Nat.not_lt_zero _ hb0
            · let b₀ : Fin k₀ := Fin.cast (by
                change (if h : m₂.1 < M then _ else if m₂.1 = M then 0 else k₀) = k₀
                rw [dite_eq_right hm2, ite_eq_right hm2']) b
              have hnot : (eC₀ b₀).1 ∉ Cpos := Finset.mem_compl.mp (eC₀ b₀).2
              have hzero : ∀ i : Fin l, Λ i (eC₀ b₀).1 = 0 := fun i ↦ by
                by_contra hne
                exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, Nat.pos_of_ne_zero hne⟩⟩)
              have hcol_eq : eCol ⟨m₂, b⟩ = (eC₀ b₀).1 := by
                change splitFinsetEquiv Cpos
                  (Equiv.sumCongr (eCol'.trans eC₁) eC₀
                    (dropRight0 (appendZeroBlockSumEquiv M c' 0 k₀ ⟨m₂, b⟩))) = _
                dsimp [appendZeroBlockSumEquiv]
                rw [dite_eq_right hm2, dite_eq_right hm2']; rfl
              rw [hcol_eq]; exact hzero _
        · by_cases hm1' : m₁.1 = M
          · let a₀ : Fin l₀ := Fin.cast (by
              change (if h : m₁.1 < M then _ else if m₁.1 = M then l₀ else 0) = l₀
              rw [dite_eq_right hm1, ite_eq_left hm1']) a
            have hnot : (eR₀ a₀).1 ∉ Rpos := Finset.mem_compl.mp (eR₀ a₀).2
            have hzero : ∀ j : Fin k, Λ (eR₀ a₀).1 j = 0 := fun j ↦ by
              by_contra hne
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, Nat.pos_of_ne_zero hne⟩⟩)
            have hrow_eq : eRow ⟨m₁, a⟩ = (eR₀ a₀).1 := by
              change Sum.elim _ _ (appendZeroBlockSumEquiv M r' l₀ 0 ⟨m₁, a⟩) = _
              dsimp [appendZeroBlockSumEquiv]
              rw [dite_eq_right hm1, dite_eq_left hm1']; rfl
            rw [hrow_eq]; exact hzero _
          · exfalso
            have ha0 : a.1 < 0 := by
              have hr0 : r m₁ = 0 := by
                change (if h : m₁.1 < M then _ else if m₁.1 = M then l₀ else 0) = 0
                rw [dite_eq_right hm1, ite_eq_right hm1']
              exact hr0 ▸ a.2
            exact Nat.not_lt_zero _ ha0
  · rintro ⟨M, r, c, _, _, eRow, eCol, B, hB, hsub⟩
    rw [← isRegularMatrix_submatrix_equiv Λ eRow eCol, hsub, isRegularMatrix_iff_forall_pos_eq]
    refine ⟨fun ⟨m, a⟩ ⟨m₁, b₁⟩ ⟨m₂, b₂⟩ h₁ h₂ ↦ ?_,
      fun ⟨m, a⟩ ⟨m₁, b₁⟩ h₁ ⟨m₂, b₂⟩ h₂ ⟨m', a'⟩ ↦ ?_⟩
    · by_cases hm₁ : m = m₁
      · subst hm₁
        by_cases hm₂ : m = m₂
        · subst hm₂
          obtain ⟨p, _, hp⟩ := hB m a
          simp [Matrix.blockDiagonal'_apply_eq, hp b₁, hp b₂]
        · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hm₂] at h₂
      · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hm₁] at h₁
    · rw [mem_rowSupport_iff] at h₁ h₂
      by_cases hm₁ : m = m₁
      · subst hm₁
        by_cases hm₂ : m = m₂
        · subst hm₂
          by_cases hm' : m' = m
          · subst hm'
            obtain ⟨p, _, hp⟩ := hB m' a'
            simp [Matrix.blockDiagonal'_apply_eq, hp b₁, hp b₂]
          · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hm']
        · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hm₂] at h₂
      · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hm₁] at h₁

end RegularMatrices

/-! ### OEIS Counting Formulas (`A034729`, `A007425`) and Table 1 -/

section OEISCounting

/-- Set of positive integer vector pairs $(\vec{p}, \vec{d})$ of common length $k$ satisfying
$\sum_{j=1}^k p_j d_j = n$ and $p_1 = \cdots = p_k$, parameterizing regular subalgebras of
$\mathrm{M}_n(\mathbb{C})$. -/
def regularTuplePairSet (n : ℕ) : Set (Σ k : ℕ, (Fin k → ℕ) × (Fin k → ℕ)) :=
  {pd | (∀ j, 0 < pd.2.1 j) ∧ (∀ j, 0 < pd.2.2 j) ∧ (∑ j, pd.2.1 j * pd.2.2 j = n) ∧
    (∀ i j, pd.2.1 i = pd.2.1 j)}

/-- Definitional formula for `regularTuplePairSet`. -/
theorem regularTuplePairSet_def (n : ℕ) :
    regularTuplePairSet n =
      {pd | (∀ j, 0 < pd.2.1 j) ∧ (∀ j, 0 < pd.2.2 j) ∧ (∑ j, pd.2.1 j * pd.2.2 j = n) ∧
        (∀ i j, pd.2.1 i = pd.2.1 j)} := rfl

/-- Membership characterization for `regularTuplePairSet`. -/
@[simp, grind =] theorem mem_regularTuplePairSet_iff {n : ℕ}
    {pd : Σ k : ℕ, (Fin k → ℕ) × (Fin k → ℕ)} :
    pd ∈ regularTuplePairSet n ↔
      (∀ j, 0 < pd.2.1 j) ∧ (∀ j, 0 < pd.2.2 j) ∧ (∑ j, pd.2.1 j * pd.2.2 j = n) ∧
        (∀ i j, pd.2.1 i = pd.2.1 j) := Iff.rfl

/-- Set of positive integer vector pairs $(\vec{p}, \vec{d})$ of common length $k$ satisfying
$\sum_{j=1}^k p_j d_j = n$, $p_1 = \cdots = p_k$, and $d_1 = \cdots = d_k$, parameterizing
unitarily regular subalgebras of $\mathrm{M}_n(\mathbb{C})$. -/
def unitaryRegularTuplePairSet (n : ℕ) : Set (Σ k : ℕ, (Fin k → ℕ) × (Fin k → ℕ)) :=
  {pd | (∀ j, 0 < pd.2.1 j) ∧ (∀ j, 0 < pd.2.2 j) ∧ (∑ j, pd.2.1 j * pd.2.2 j = n) ∧
    (∀ i j, pd.2.1 i = pd.2.1 j) ∧ (∀ i j, pd.2.2 i = pd.2.2 j)}

/-- Definitional formula for `unitaryRegularTuplePairSet`. -/
theorem unitaryRegularTuplePairSet_def (n : ℕ) :
    unitaryRegularTuplePairSet n =
      {pd | (∀ j, 0 < pd.2.1 j) ∧ (∀ j, 0 < pd.2.2 j) ∧ (∑ j, pd.2.1 j * pd.2.2 j = n) ∧
        (∀ i j, pd.2.1 i = pd.2.1 j) ∧ (∀ i j, pd.2.2 i = pd.2.2 j)} := rfl

/-- Membership characterization for `unitaryRegularTuplePairSet`. -/
@[simp, grind =] theorem mem_unitaryRegularTuplePairSet_iff {n : ℕ}
    {pd : Σ k : ℕ, (Fin k → ℕ) × (Fin k → ℕ)} :
    pd ∈ unitaryRegularTuplePairSet n ↔
      (∀ j, 0 < pd.2.1 j) ∧ (∀ j, 0 < pd.2.2 j) ∧ (∑ j, pd.2.1 j * pd.2.2 j = n) ∧
        (∀ i j, pd.2.1 i = pd.2.1 j) ∧ (∀ i j, pd.2.2 i = pd.2.2 j) := Iff.rfl

private def regularTupleEquiv {n : ℕ} (hn : 0 < n) :
    regularTuplePairSet n ≃ Σ S : n.divisors, Composition S.1 where
  toFun := fun ⟨⟨k, p, d⟩, hp, hd, hsum, hpconst⟩ ↦ by
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp at hsum; omega
      · exact hkpos
    let i₀ : Fin k := ⟨0, hk⟩
    let p₀ : ℕ := p i₀
    let S : ℕ := ∑ j : Fin k, d j
    have hp_eq : ∀ j, p j = p₀ := fun j ↦ hpconst j i₀
    have hpS : p₀ * S = n := by
      calc p₀ * S = ∑ j : Fin k, p₀ * d j := Finset.mul_sum _ _ _
        _ = ∑ j : Fin k, p j * d j := Finset.sum_congr rfl fun j _ ↦ by rw [hp_eq j]
        _ = n := hsum
    have hS_div : S ∈ n.divisors := Nat.mem_divisors.mpr ⟨⟨p₀, by rw [mul_comm, hpS]⟩, hn.ne'⟩
    refine ⟨⟨S, hS_div⟩, ⟨List.ofFn d, ?_, ?_⟩⟩
    · intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact hd j
    · rw [List.sum_ofFn]
  invFun := fun ⟨⟨S, hS⟩, c⟩ ↦ by
    let p₀ : ℕ := n / S
    have hS_dvd : S ∣ n := (Nat.mem_divisors.mp hS).1
    have hS_pos : 0 < S := Nat.pos_of_dvd_of_pos hS_dvd hn
    have hp₀_pos : 0 < p₀ := Nat.div_pos (Nat.le_of_dvd hn hS_dvd) hS_pos
    refine ⟨⟨c.length, (fun _ ↦ p₀, c.blocksFun)⟩, fun _ ↦ hp₀_pos,
      fun j ↦ c.one_le_blocksFun j, ?_, fun _ _ ↦ rfl⟩
    change ∑ j : Fin c.length, p₀ * c.blocksFun j = n
    rw [← Finset.mul_sum, c.sum_blocksFun]
    exact Nat.div_mul_cancel hS_dvd
  left_inv := fun ⟨⟨k, p, d⟩, hp, hd, hsum, hpconst⟩ ↦ by
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp at hsum; omega
      · exact hkpos
    let i₀ : Fin k := ⟨0, hk⟩
    have hp_eq : ∀ j, p j = p i₀ := fun j ↦ hpconst j i₀
    have hpS : p i₀ * (∑ j : Fin k, d j) = n := by
      calc p i₀ * (∑ j : Fin k, d j) = ∑ j : Fin k, p i₀ * d j := Finset.mul_sum _ _ _
        _ = ∑ j : Fin k, p j * d j := Finset.sum_congr rfl fun j _ ↦ by rw [hp_eq j]
        _ = n := hsum
    have hS_pos : 0 < ∑ j : Fin k, d j :=
      Finset.sum_pos (fun j _ ↦ hd j) (Finset.univ_nonempty_iff.mpr ⟨i₀⟩)
    have hdiv : n / (∑ j : Fin k, d j) = p i₀ := by
      rw [← hpS, Nat.mul_div_left _ hS_pos]
    apply Subtype.ext
    have hlen : (List.ofFn d).length = k := List.length_ofFn
    refine Sigma.ext hlen ?_
    have hfun : ∀ (a b : ℕ) (hab : a = b) (f₁ g₁ : Fin a → ℕ) (f₂ g₂ : Fin b → ℕ),
        (∀ (i : Fin a) (j : Fin b), i.1 = j.1 → f₁ i = f₂ j ∧ g₁ i = g₂ j) →
        HEq (f₁, g₁) (f₂, g₂) := by
      rintro a _ rfl f₁ g₁ f₂ g₂ hfg
      have hf : f₁ = f₂ := funext fun i ↦ (hfg i i rfl).1
      have hg : g₁ = g₂ := funext fun i ↦ (hfg i i rfl).2
      rw [hf, hg]
    refine hfun (List.ofFn d).length k hlen _ _ p d fun i j hij ↦ ⟨?_, ?_⟩
    · exact hdiv.trans (hp_eq j).symm
    · change (List.ofFn d).get i = d j
      rw [List.get_ofFn]
      exact congrArg d (Fin.ext hij)
  right_inv := fun ⟨⟨S, hS⟩, c⟩ ↦ by
    have hsum : ∑ j : Fin c.length, c.blocksFun j = S := c.sum_blocksFun
    refine Sigma.ext (Subtype.ext hsum) ?_
    have hcomp : ∀ (a b : ℕ) (hab : a = b) (c₁ : Composition a) (c₂ : Composition b),
        c₁.blocks = c₂.blocks → HEq c₁ c₂ := by
      rintro a _ rfl ⟨b₁, p₁, s₁⟩ ⟨b₂, p₂, s₂⟩ hb
      subst hb; rfl
    exact hcomp _ S hsum _ c c.ofFn_blocksFun

/-- For every $n \in \mathbb{N}$, `regularTuplePairSet n` is finite. -/
theorem finite_regularTuplePairSet (n : ℕ) : (regularTuplePairSet n).Finite := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : regularTuplePairSet 0 ⊆ {⟨0, (Fin.elim0, Fin.elim0)⟩} := by
      rintro ⟨k, p, d⟩ ⟨hp, hd, hsum, _⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [Set.mem_singleton_iff]
        congr 1; ext i <;> exact i.elim0
      · exfalso
        have hpos : 0 < ∑ j : Fin k, p j * d j :=
          Finset.sum_pos (fun j _ ↦ Nat.mul_pos (hp j) (hd j))
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
        exact hpos.ne' hsum
    exact (Set.finite_singleton _).subset hsub
  · have : Finite (Σ S : n.divisors, Composition S.1) := inferInstance
    exact Finite.of_equiv _ (regularTupleEquiv hn).symm

/-- Exact counting formula (OEIS `A034729`) for regular tuple pairs of $n > 0$:
$|\mathrm{regularTuplePairSet}(n)| = \sum_{S \mid n} 2^{S - 1}$. -/
theorem card_regularTuplePairSet_eq {n : ℕ} (hn : 0 < n) :
    Nat.card (regularTuplePairSet n) = ∑ S ∈ n.divisors, 2 ^ (S - 1) := by
  rw [Nat.card_congr (regularTupleEquiv hn), Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.univ_eq_attach, ← Finset.sum_attach n.divisors (fun S ↦ 2 ^ (S - 1))]
  exact Finset.sum_congr rfl fun S _ ↦ composition_card S.1

/-- For every $n \in \mathbb{N}$, `unitaryRegularTuplePairSet n` is finite. -/
theorem finite_unitaryRegularTuplePairSet (n : ℕ) : (unitaryRegularTuplePairSet n).Finite :=
  (finite_regularTuplePairSet n).subset fun _ ⟨h1, h2, h3, h4, _⟩ ↦ ⟨h1, h2, h3, h4⟩

private def unitaryRegularTupleEquiv {n : ℕ} (hn : 0 < n) :
    unitaryRegularTuplePairSet n ≃ Σ S : n.divisors, S.1.divisors where
  toFun := fun ⟨⟨k, p, d⟩, hp, hd, hsum, hpconst, hdconst⟩ ↦ by
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp at hsum; omega
      · exact hkpos
    let i₀ : Fin k := ⟨0, hk⟩
    let p₀ : ℕ := p i₀
    let d₀ : ℕ := d i₀
    let S : ℕ := k * d₀
    have hp_eq : ∀ j, p j = p₀ := fun j ↦ hpconst j i₀
    have hd_eq : ∀ j, d j = d₀ := fun j ↦ hdconst j i₀
    have hpS : p₀ * S = n := by
      calc p₀ * (k * d₀) = ∑ _ : Fin k, p₀ * d₀ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
        _ = ∑ j : Fin k, p j * d j := Finset.sum_congr rfl fun j _ ↦ by rw [hp_eq j, hd_eq j]
        _ = n := hsum
    have hS_pos : 0 < S := Nat.mul_pos hk (hd i₀)
    have hS_div : S ∈ n.divisors := Nat.mem_divisors.mpr ⟨⟨p₀, by rw [mul_comm, hpS]⟩, hn.ne'⟩
    have hk_div : k ∈ S.divisors := Nat.mem_divisors.mpr ⟨⟨d₀, rfl⟩, hS_pos.ne'⟩
    exact ⟨⟨S, hS_div⟩, ⟨k, hk_div⟩⟩
  invFun := fun ⟨⟨S, hS⟩, ⟨k, hk⟩⟩ ↦ by
    have hS_dvd : S ∣ n := (Nat.mem_divisors.mp hS).1
    have hS_pos : 0 < S := Nat.pos_of_dvd_of_pos hS_dvd hn
    have hk_dvd : k ∣ S := (Nat.mem_divisors.mp hk).1
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk_dvd hS_pos
    let p₀ : ℕ := n / S
    let d₀ : ℕ := S / k
    have hp₀_pos : 0 < p₀ := Nat.div_pos (Nat.le_of_dvd hn hS_dvd) hS_pos
    have hd₀_pos : 0 < d₀ := Nat.div_pos (Nat.le_of_dvd hS_pos hk_dvd) hk_pos
    refine ⟨⟨k, (fun _ ↦ p₀, fun _ ↦ d₀)⟩, fun _ ↦ hp₀_pos, fun _ ↦ hd₀_pos, ?_,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    change ∑ _ : Fin k, p₀ * d₀ = n
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    calc k * (p₀ * d₀) = p₀ * (k * d₀) := by ring
      _ = p₀ * S := by rw [Nat.mul_div_cancel' hk_dvd]
      _ = n := Nat.div_mul_cancel hS_dvd
  left_inv := fun ⟨⟨k, p, d⟩, hp, hd, hsum, hpconst, hdconst⟩ ↦ by
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp at hsum; omega
      · exact hkpos
    let i₀ : Fin k := ⟨0, hk⟩
    have hp_eq : ∀ j, p j = p i₀ := fun j ↦ hpconst j i₀
    have hd_eq : ∀ j, d j = d i₀ := fun j ↦ hdconst j i₀
    have hpS : p i₀ * (k * d i₀) = n := by
      calc p i₀ * (k * d i₀) = ∑ _ : Fin k, p i₀ * d i₀ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
        _ = ∑ j : Fin k, p j * d j := Finset.sum_congr rfl fun j _ ↦ by rw [hp_eq j, hd_eq j]
        _ = n := hsum
    have hS_pos : 0 < k * d i₀ := Nat.mul_pos hk (hd i₀)
    have hdiv_p : n / (k * d i₀) = p i₀ := by rw [← hpS, Nat.mul_div_left _ hS_pos]
    have hdiv_d : (k * d i₀) / k = d i₀ := Nat.mul_div_right _ hk
    apply Subtype.ext
    refine Sigma.ext rfl ?_
    have hpeq : (fun _ : Fin k ↦ n / (k * d i₀), fun _ : Fin k ↦ (k * d i₀) / k) = (p, d) :=
      Prod.ext (funext fun j ↦ hdiv_p.trans (hp_eq j).symm)
        (funext fun j ↦ hdiv_d.trans (hd_eq j).symm)
    exact heq_of_eq hpeq
  right_inv := fun ⟨⟨S, hS⟩, ⟨k, hk⟩⟩ ↦ by
    have hk_dvd : k ∣ S := (Nat.mem_divisors.mp hk).1
    have hkS : k * (S / k) = S := Nat.mul_div_cancel' hk_dvd
    refine Sigma.ext (Subtype.ext hkS) ?_
    have hsub : ∀ {a b : ℕ} (hab : a = b) (x : ↥a.divisors) (y : ↥b.divisors),
        x.1 = y.1 → HEq x y := by
      rintro a _ rfl ⟨x, _⟩ ⟨y, _⟩ hxy; subst hxy; rfl
    exact hsub hkS ⟨k, _⟩ ⟨k, hk⟩ rfl

/-- Exact counting formula (OEIS `A007425`) for unitarily regular tuple pairs of $n > 0$:
$|\mathrm{unitaryRegularTuplePairSet}(n)| = \sum_{d \mid n} \tau(d)$. -/
theorem card_unitaryRegularTuplePairSet_eq {n : ℕ} (hn : 0 < n) :
    Nat.card (unitaryRegularTuplePairSet n) = ∑ d ∈ n.divisors, d.divisors.card := by
  rw [Nat.card_congr (unitaryRegularTupleEquiv hn), Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.univ_eq_attach, ← Finset.sum_attach n.divisors (fun d ↦ d.divisors.card)]
  exact Finset.sum_congr rfl fun d _ ↦ Fintype.card_coe d.1.divisors

/-- Verification of all ten rows ($1 \le n \le 10$) of the small-$n$ counting table for regular
and unitarily regular subalgebras of $\mathrm{M}_n(\mathbb{C})$. -/
theorem table1_formula_values :
    (List.range 10).map (fun m ↦ Nat.card (regularTuplePairSet (m + 1))) =
      [1, 3, 5, 11, 17, 39, 65, 139, 261, 531] ∧
    (List.range 10).map (fun m ↦ Nat.card (unitaryRegularTuplePairSet (m + 1))) =
      [1, 3, 3, 6, 3, 9, 3, 10, 6, 9] := by
  have hreg : ∀ m : ℕ, Nat.card (regularTuplePairSet (m + 1)) =
      ∑ S ∈ (m + 1).divisors, 2 ^ (S - 1) :=
    fun m ↦ card_regularTuplePairSet_eq (Nat.succ_pos m)
  have hun : ∀ m : ℕ, Nat.card (unitaryRegularTuplePairSet (m + 1)) =
      ∑ d ∈ (m + 1).divisors, d.divisors.card :=
    fun m ↦ card_unitaryRegularTuplePairSet_eq (Nat.succ_pos m)
  simp only [hreg, hun]
  decide

end OEISCounting

end Papers.arxiv_2608_04572
