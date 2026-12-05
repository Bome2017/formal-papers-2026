module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamolidin K. Abdurakhmanov, "On the
   existence of heavy columns in binary matrices with distinct rows", arXiv:2601.18450,
   https://arxiv.org/abs/2601.18450. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Matrix.Basic
public import Mathlib.InformationTheory.Hamming

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Preliminaries for Heavy Columns in Binary Matrices

This module formalizes Section 4 (Definitions 1--9, `main.tex:118-186`) and the
sequential-reduction claim (`main.tex:373-379`) of Jamolidin K. Abdurakhmanov,
*On the Existence of Heavy Columns in Binary Matrices with Distinct Rows* (`arXiv:2601.18450`).

Binary matrices of size `m × n` with entries in `{0, 1}` are represented on the canonical
Mathlib carrier `Matrix (Fin m) (Fin n) (Fin 2)` (with row indexing `M t k` for Definition 2,
and row count `m` or `X.1` for Definition 3).

## Main definitions

* `Papers.arxiv_2601_18450.colCount`: number of rows with entry `b` in column `k` (`|M_k^b|`).
* `Papers.arxiv_2601_18450.IsHeavyCol`, `HasHeavyCol`: Definition 1.
* `Papers.arxiv_2601_18450.filterRows`, `reduce`, `submatrixSetVal`, `submatrixSet`:
  Definitions 4 and 7.
* `Papers.arxiv_2601_18450.IsConjugateRow`: Definition 5.
* `Papers.arxiv_2601_18450.IsUnpairedRow`: Definition 6.
* `Papers.arxiv_2601_18450.consistentRows`: Definition 9.
* `Papers.arxiv_2601_18450.SeqReductionState`, `seqReductionStep`, `seqReductionResult`:
  Definition 8.

## Main results

* `isHeavyCol_iff_ceil_div_two`: equivalence of `#1 ≥ #0` with `#1 ≥ ⌈m/2⌉`.
* `isConjugateRow_iff_hammingDist`: Hamming-distance-1 characterization.
* `reduce_injective`: matrix reduction preserves distinct rows (`main.tex:223`).
* `seqReductionResult_all_zero_of_unpaired`: all entries of the sequential reduction with
  respect to an unpaired row are `0` (Claim, `main.tex:373-379`).
-/

public section

namespace Papers.arxiv_2601_18450

/-- Every element of `Fin 2` equals `0` or `1`. -/
theorem fin2_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 := by
  rcases b with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl

/-- The ordered list of row indices of `M` whose entry in column `k` equals `b`. -/
@[expose] def rowListWith {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) (b : Fin 2) : List (Fin m) :=
  (List.finRange m).filter (fun i ↦ M i k == b)

/-- The set of row indices of `M` whose entry in column `k` equals `b`. -/
@[expose] def rowIndicesWith {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) (b : Fin 2) : Finset (Fin m) :=
  Finset.univ.filter (fun i ↦ M i k = b)

/-- The number of rows of `M` whose entry in column `k` equals `b` (denoted `|M_k^b|`). -/
@[expose] def colCount {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) (b : Fin 2) : ℕ :=
  (rowListWith M k b).length

theorem mem_rowListWith_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) (b : Fin 2) (i : Fin m) :
    i ∈ rowListWith M k b ↔ M i k = b := by
  simp [rowListWith]

theorem mem_rowIndicesWith_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) (b : Fin 2) (i : Fin m) :
    i ∈ rowIndicesWith M k b ↔ M i k = b := by
  simp [rowIndicesWith]

theorem rowListWith_nodup {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) (b : Fin 2) :
    (rowListWith M k b).Nodup :=
  (List.nodup_finRange m).filter _

theorem rowListWith_pairwise_lt {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) (b : Fin 2) :
    (rowListWith M k b).Pairwise (· < ·) := by
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

theorem rowListWith_toFinset {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) (b : Fin 2) :
    (rowListWith M k b).toFinset = rowIndicesWith M k b := by
  ext i
  simp [mem_rowListWith_iff, mem_rowIndicesWith_iff]

theorem colCount_eq_card_rowIndicesWith {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) (b : Fin 2) :
    colCount M k b = (rowIndicesWith M k b).card := by
  rw [← rowListWith_toFinset, List.toFinset_card_of_nodup (rowListWith_nodup M k b)]
  rfl

/-- Strict order embedding of `Fin (colCount M k b)` into `Fin m` enumerating rows with
entry `b` in column `k` in increasing order. -/
def rowEmbWith {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) (b : Fin 2) : Fin (colCount M k b) ↪o Fin m :=
  OrderEmbedding.ofStrictMono (fun i ↦ (rowListWith M k b).get i) fun i j hij ↦ by
    have hp := rowListWith_pairwise_lt M k b
    rw [List.pairwise_iff_getElem] at hp
    exact hp i.1 j.1 i.2 j.2 hij

theorem rowEmbWith_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) (b : Fin 2) (i : Fin (colCount M k b)) :
    rowEmbWith M k b i = (rowListWith M k b).get i := by
  rfl

theorem mem_range_rowEmbWith_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) (b : Fin 2) (i : Fin m) :
    i ∈ Set.range (rowEmbWith M k b) ↔ M i k = b := by
  rw [← mem_rowListWith_iff M k b i, List.mem_iff_get]
  rfl

theorem row_get_entry_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) (b : Fin 2) (i : Fin (colCount M k b)) :
    M ((rowListWith M k b).get i) k = b :=
  (mem_rowListWith_iff M k b _).mp (List.get_mem _ i)

theorem colCount_zero_add_one {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) :
    colCount M k 0 + colCount M k 1 = m := by
  rw [colCount_eq_card_rowIndicesWith, colCount_eq_card_rowIndicesWith]
  have hdisj : Disjoint (rowIndicesWith M k 0) (rowIndicesWith M k 1) := by
    rw [Finset.disjoint_left]
    intro i hi0 hi1
    rw [mem_rowIndicesWith_iff] at hi0 hi1
    have h01 : (0 : Fin 2) = 1 := hi0.symm.trans hi1
    exact absurd h01 (by decide)
  have hunion : rowIndicesWith M k 0 ∪ rowIndicesWith M k 1 = Finset.univ := by
    ext i
    simp only [Finset.mem_union, mem_rowIndicesWith_iff, Finset.mem_univ, iff_true]
    exact fin2_eq_zero_or_one (M i k)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]

theorem colCount_le_rows {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) (b : Fin 2) :
    colCount M k b ≤ m := by
  rcases fin2_eq_zero_or_one b with rfl | rfl
  · linarith [colCount_zero_add_one M k]
  · linarith [colCount_zero_add_one M k]

theorem colCount_pos_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) (b : Fin 2) :
    0 < colCount M k b ↔ ∃ i : Fin m, M i k = b := by
  rw [colCount_eq_card_rowIndicesWith]
  simp [Finset.card_pos, Finset.Nonempty, mem_rowIndicesWith_iff]

theorem colCount_eq_zero_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) (b : Fin 2) :
    colCount M k b = 0 ↔ ∀ i : Fin m, M i k ≠ b := by
  rw [colCount_eq_card_rowIndicesWith]
  simp [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, mem_rowIndicesWith_iff]

/-- Definition 1 (`def:heavy`, `main.tex:122-124`): column `k` of `M` is *heavy* if the
number of ones in column `k` is at least the number of zeros in column `k`. -/
@[expose] def IsHeavyCol {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) (k : Fin n) : Prop :=
  colCount M k 0 ≤ colCount M k 1

theorem isHeavyCol_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) (k : Fin n) :
    IsHeavyCol M k ↔ colCount M k 0 ≤ colCount M k 1 :=
  Iff.rfl

instance instDecidableIsHeavyCol {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) (k : Fin n) :
    Decidable (IsHeavyCol M k) :=
  inferInstanceAs (Decidable (colCount M k 0 ≤ colCount M k 1))

/-- Existence of at least one heavy column in `M`. -/
@[expose] def HasHeavyCol {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) : Prop :=
  ∃ k : Fin n, IsHeavyCol M k

/-- Computable Boolean test for `HasHeavyCol M`. -/
@[expose] def hasHeavyColBool {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) : Bool :=
  (List.finRange n).any (fun k ↦ decide (IsHeavyCol M k))

theorem hasHeavyColBool_eq_true_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    hasHeavyColBool M = true ↔ HasHeavyCol M := by
  simp [hasHeavyColBool, HasHeavyCol]

instance instDecidableHasHeavyCol {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) :
    Decidable (HasHeavyCol M) :=
  decidable_of_iff (hasHeavyColBool M = true) (hasHeavyColBool_eq_true_iff M)

/-- Condition that `M` contains no all-zero columns (every column has at least one `1`). -/
@[expose] def HasNoAllZeroCol {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) : Prop :=
  ∀ k : Fin n, ∃ i : Fin m, M i k = 1

/-- Equivalence of `IsHeavyCol M k` with the ceiling bound `⌈m/2⌉ ≤ #ones`
(Definition 1, `main.tex:123`). -/
theorem isHeavyCol_iff_ceil_div_two {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) :
    IsHeavyCol M k ↔ (m + 1) / 2 ≤ colCount M k 1 := by
  have hsum := colCount_zero_add_one M k
  unfold IsHeavyCol
  omega

theorem isHeavyCol_iff_two_mul {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) :
    IsHeavyCol M k ↔ m ≤ 2 * colCount M k 1 := by
  have hsum := colCount_zero_add_one M k
  unfold IsHeavyCol
  omega

/-- The submatrix `M_k^b` consisting of all rows of `M` having entry `b` in column `k`,
preserving row order (Definition 4, `main.tex:137-138`). -/
@[expose] def filterRows {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) (b : Fin 2) :
    Matrix (Fin (colCount M k b)) (Fin n) (Fin 2) :=
  M.submatrix (fun i ↦ (rowListWith M k b).get i) id

/-- Definitions 4 & 7 (`def:Sk`, `def:reduction`, `main.tex:134-141, 156-163`): the matrix
reduction `M_k^{b-}` obtained by selecting all rows of `M` with entry `b` in column `k` and
deleting column `k`. When `colCount M k b = 0`, this is the empty `0 × n` matrix. -/
@[expose] def reduce {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 1)) (Fin 2))
    (k : Fin (n + 1)) (b : Fin 2) :
    Matrix (Fin (colCount M k b)) (Fin n) (Fin 2) :=
  M.submatrix (fun i ↦ (rowListWith M k b).get i) k.succAbove

theorem reduce_apply {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 1)) (Fin 2))
    (k : Fin (n + 1)) (b : Fin 2) (i : Fin (colCount M k b)) (j : Fin n) :
    reduce M k b i j = M ((rowListWith M k b).get i) (k.succAbove j) :=
  rfl

/-- Distinct rows are preserved under matrix reduction (`main.tex:223`). -/
theorem reduce_injective {m n : ℕ} {M : Matrix (Fin m) (Fin (n + 1)) (Fin 2)}
    (hM : Function.Injective M) (k : Fin (n + 1)) (b : Fin 2) :
    Function.Injective (reduce M k b) := by
  intro i₁ i₂ hrow
  have hfull : M ((rowListWith M k b).get i₁) = M ((rowListWith M k b).get i₂) := by
    funext j
    refine Fin.succAboveCases k ?_ ?_ j
    · rw [row_get_entry_eq M k b i₁, row_get_entry_eq M k b i₂]
    · intro j'
      exact congrFun hrow j'
  exact (rowEmbWith M k b).injective (hM hfull)

/-- Definition 4 (`def:Sk`, `main.tex:137-138`): the set `S_k^b` (`b ∈ {0, 1}`), which is
empty when column `k` contains no `b` and `{M_k^{b-}}` otherwise. -/
@[expose] def submatrixSetVal {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 1)) (Fin 2))
    (k : Fin (n + 1)) (b : Fin 2) :
    Finset (Σ d : ℕ, Matrix (Fin d) (Fin n) (Fin 2)) :=
  if colCount M k b = 0 then ∅ else {⟨colCount M k b, reduce M k b⟩}

/-- Definition 4 (`def:Sk`, `main.tex:139`): the set `S_k = S_k^0 ∪ S_k^1`. -/
@[expose] def submatrixSet {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 1)) (Fin 2))
    (k : Fin (n + 1)) :
    Finset (Σ d : ℕ, Matrix (Fin d) (Fin n) (Fin 2)) :=
  submatrixSetVal M k 0 ∪ submatrixSetVal M k 1

theorem mem_submatrixSetVal_iff {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 1)) (Fin 2))
    (k : Fin (n + 1)) (b : Fin 2) (K : Σ d : ℕ, Matrix (Fin d) (Fin n) (Fin 2)) :
    K ∈ submatrixSetVal M k b ↔
      0 < colCount M k b ∧ K = ⟨colCount M k b, reduce M k b⟩ := by
  unfold submatrixSetVal
  split_ifs with h
  · simp [h]
  · simp [Nat.pos_of_ne_zero h]

theorem mem_submatrixSet_iff {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 1)) (Fin 2))
    (k : Fin (n + 1)) (K : Σ d : ℕ, Matrix (Fin d) (Fin n) (Fin 2)) :
    K ∈ submatrixSet M k ↔
      (0 < colCount M k 0 ∧ K = ⟨colCount M k 0, reduce M k 0⟩) ∨
      (0 < colCount M k 1 ∧ K = ⟨colCount M k 1, reduce M k 1⟩) := by
  simp [submatrixSet, mem_submatrixSetVal_iff]

theorem reduce_mem_submatrixSet_of_pos {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 1)) (Fin 2))
    (k : Fin (n + 1)) (b : Fin 2) (hpos : 0 < colCount M k b) :
    ⟨colCount M k b, reduce M k b⟩ ∈ submatrixSet M k := by
  rw [mem_submatrixSet_iff]
  rcases fin2_eq_zero_or_one b with rfl | rfl
  · exact Or.inl ⟨hpos, rfl⟩
  · exact Or.inr ⟨hpos, rfl⟩

/-- Definition 5 (`def:conjugate`, `main.tex:143-150`): two distinct rows `t` and `s` of `M`
are *conjugate with respect to column `k`* if they differ only in position `k`. -/
def IsConjugateRow {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) (t s : Fin m) : Prop :=
  t ≠ s ∧ M t k ≠ M s k ∧ ∀ j : Fin n, j ≠ k → M t j = M s j

theorem isConjugateRow_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) (t s : Fin m) :
    IsConjugateRow M k t s ↔ t ≠ s ∧ M t k ≠ M s k ∧ ∀ j : Fin n, j ≠ k → M t j = M s j :=
  Iff.rfl

theorem isConjugateRow_symm {m n : ℕ} {M : Matrix (Fin m) (Fin n) (Fin 2)}
    {k : Fin n} {t s : Fin m} (h : IsConjugateRow M k t s) :
    IsConjugateRow M k s t :=
  ⟨h.1.symm, h.2.1.symm, fun j hj ↦ (h.2.2 j hj).symm⟩

/-- Equivalence of `IsConjugateRow` with having Hamming distance `1` with unique differing
position `k` (Definition 5, `main.tex:149`). -/
theorem isConjugateRow_iff_hammingDist {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) (t s : Fin m) :
    IsConjugateRow M k t s ↔ hammingDist (M t) (M s) = 1 ∧ M t k ≠ M s k := by
  constructor
  · rintro ⟨_, hne, heq⟩
    refine ⟨?_, hne⟩
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ M t j ≠ M s j) = {k} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        by_contra hjk
        exact h (heq j hjk)
      · rintro rfl
        exact hne
    unfold hammingDist
    rw [hfilt, Finset.card_singleton]
  · rintro ⟨hdist, hne⟩
    have hts : t ≠ s := by
      intro h
      subst h
      exact hne rfl
    refine ⟨hts, hne, ?_⟩
    have hk_mem : k ∈ Finset.univ.filter (fun j : Fin n ↦ M t j ≠ M s j) := by
      simp [hne]
    have hcard : (Finset.univ.filter (fun j : Fin n ↦ M t j ≠ M s j)).card = 1 := hdist
    have hsing : Finset.univ.filter (fun j : Fin n ↦ M t j ≠ M s j) = {k} := by
      rcases Finset.card_eq_one.mp hcard with ⟨j₀, hj₀⟩
      rw [hj₀] at hk_mem
      rw [hj₀, Finset.mem_singleton.mp hk_mem]
    intro j hjk
    by_contra hneq
    have hj_mem : j ∈ Finset.univ.filter (fun j : Fin n ↦ M t j ≠ M s j) := by
      simp [hneq]
    rw [hsing, Finset.mem_singleton] at hj_mem
    exact hjk hj_mem

/-- Definition 6 (`def:unpaired`, `main.tex:152-154`): row `r` of `M` is *unpaired with
respect to column `k`* if `M r k = 0` and no row of `M` is conjugate to `r` with respect
to `k`. -/
def IsUnpairedRow {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) (r : Fin m) : Prop :=
  M r k = 0 ∧ ¬ ∃ s : Fin m, IsConjugateRow M k r s

theorem isUnpairedRow_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (k : Fin n) (r : Fin m) :
    IsUnpairedRow M k r ↔ M r k = 0 ∧ ¬ ∃ s : Fin m, IsConjugateRow M k r s :=
  Iff.rfl

/-- Definition 9 (`def:consistent`, `main.tex:180-186`): the set `C(M, r, l)` of all rows
of `M` that coincide with row `r` in every column except possibly column `l`. -/
def consistentRows {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (r : Fin m) (l : Fin n) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun t ↦ ∀ j : Fin n, j ≠ l → M t j = M r j)
    (fun _ ↦ Fintype.decidableForallFintype) Finset.univ

theorem mem_consistentRows_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (r : Fin m) (l : Fin n) (t : Fin m) :
    t ∈ consistentRows M r l ↔ ∀ j : Fin n, j ≠ l → M t j = M r j := by
  simp [consistentRows]

theorem self_mem_consistentRows {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (r : Fin m) (l : Fin n) :
    r ∈ consistentRows M r l := by
  rw [mem_consistentRows_iff]
  intro _ _
  rfl

theorem card_consistentRows_pos {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (r : Fin m) (l : Fin n) :
    0 < (consistentRows M r l).card :=
  Finset.card_pos.mpr ⟨r, self_mem_consistentRows M r l⟩

/-- Claim (`main.tex:373-379`, row-level form): if `r` is unpaired with respect to column `l`,
then every row `t ∈ C(M, r, l)` has `M t l = 0`. -/
theorem entry_eq_zero_of_mem_consistentRows_of_unpaired {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) (Fin 2)} {l : Fin n} {r : Fin m}
    (hunp : IsUnpairedRow M l r) {t : Fin m} (ht : t ∈ consistentRows M r l) :
    M t l = 0 := by
  rcases fin2_eq_zero_or_one (M t l) with h | h
  · exact h
  · exfalso
    have htr : r ≠ t := by
      intro heq
      subst heq
      have h01 : (0 : Fin 2) = 1 := hunp.1.symm.trans h
      exact absurd h01 (by decide)
    have hne : M r l ≠ M t l := by
      rw [hunp.1, h]
      decide
    have hagree : ∀ j : Fin n, j ≠ l → M r j = M t j := fun j hj ↦
      ((mem_consistentRows_iff M r l t).mp ht j hj).symm
    exact hunp.2 ⟨t, htr, hne, hagree⟩

/-- State tracked during Definition 8's sequential reduction (`def:seq_reduction`,
`main.tex:165-178`): at a stage with `d` columns remaining, `rows` is the current row count,
`mat` is the `rows × d` submatrix, and `rowEmb` / `colEmb` record the order-preserving
embeddings of the surviving rows and columns into the original matrix. -/
structure SeqReductionState (m n d : ℕ) where
  /-- Number of surviving rows. -/
  rows : ℕ
  /-- The current `rows × d` reduced binary matrix. -/
  mat : Matrix (Fin rows) (Fin d) (Fin 2)
  /-- Order-preserving embedding of surviving rows into `Fin m`. -/
  rowEmb : Fin rows ↪o Fin m
  /-- Order-preserving embedding of surviving columns into `Fin n`. -/
  colEmb : Fin d ↪o Fin n

/-- Perform one step of matrix reduction on a `SeqReductionState` by deleting local column `k`
and filtering rows to value `b`. -/
def SeqReductionState.step {m n d : ℕ} (st : SeqReductionState m n (d + 1))
    (k : Fin (d + 1)) (b : Fin 2) : SeqReductionState m n d where
  rows := colCount st.mat k b
  mat := reduce st.mat k b
  rowEmb := (rowEmbWith st.mat k b).trans st.rowEmb
  colEmb := (Fin.succAboveOrderEmb k).trans st.colEmb

/-- Initial state `M^{(0)} = M` of sequential reduction (Definition 8, `main.tex:172`),
reindexed to a target column dimension `d = n` without dependent type casts. -/
def seqReductionInit {m n d : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) (hd : d = n) :
    SeqReductionState m n d where
  rows := m
  mat := M.submatrix id (Fin.cast hd)
  rowEmb := (OrderIso.refl (Fin m)).toOrderEmbedding
  colEmb := (Fin.castOrderIso hd).toOrderEmbedding

theorem seqReductionInit_mat_eq_submatrix {m n d : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (hd : d = n) :
    (seqReductionInit M hd).mat =
      M.submatrix (seqReductionInit M hd).rowEmb (seqReductionInit M hd).colEmb := by
  funext i j
  rfl

theorem mem_range_seqReductionInit_colEmb {m n d : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (hd : d = n) (c : Fin n) :
    c ∈ Set.range (seqReductionInit M hd).colEmb :=
  ⟨Fin.cast hd.symm c, by simp [seqReductionInit]⟩

theorem mem_range_seqReductionInit_rowEmb {m n d : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (hd : d = n) (i : Fin m) :
    i ∈ Set.range (seqReductionInit M hd).rowEmb :=
  ⟨i, rfl⟩

/-- Auxiliary recursion implementing Definition 8 (`def:seq_reduction`, `main.tex:165-178`):
given a list `ks` of distinct original columns contained in `Set.range st.colEmb`, reduce
`st` sequentially along `ks` using the values of row `r` in `M`. -/
noncomputable def seqReductionAux {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (r : Fin m) {d : ℕ} :
    ∀ (ks : List (Fin n)) (st : SeqReductionState m n (d + ks.length)),
      ks.Nodup → (∀ c ∈ ks, c ∈ Set.range st.colEmb) → SeqReductionState m n d
  | [], st, _, _ => st
  | c :: ks, st, hnodup, hmem =>
    let hk : ∃ k : Fin (d + ks.length + 1), st.colEmb k = c :=
      Set.mem_range.mp (hmem c List.mem_cons_self)
    let k : Fin (d + ks.length + 1) := Classical.choose hk
    let st' : SeqReductionState m n (d + ks.length) := st.step k (M r c)
    have hnodup' : ks.Nodup := (List.nodup_cons.mp hnodup).2
    have hc_not_mem : c ∉ ks := (List.nodup_cons.mp hnodup).1
    have hmem' : ∀ c' ∈ ks, c' ∈ Set.range st'.colEmb := by
      intro c' hc'
      rcases hmem c' (List.mem_cons_of_mem c hc') with ⟨j, hj⟩
      have hjk : j ≠ k := by
        intro heq
        subst heq
        have hcc' : c = c' := (Classical.choose_spec hk).symm.trans hj
        exact hc_not_mem (hcc' ▸ hc')
      rcases Fin.exists_succAbove_eq hjk with ⟨j', hj'⟩
      refine ⟨j', ?_⟩
      change st.colEmb (k.succAbove j') = c'
      rw [hj', hj]
    seqReductionAux M r ks st' hnodup' hmem'

/-- Auxiliary invariant for `seqReductionAux`: the resulting matrix is the submatrix of `M`
indexed by `rowEmb` and `colEmb`, its surviving columns are those originally in `st.colEmb`
excluding `ks`, and its surviving rows are those originally in `st.rowEmb` agreeing with `r`
on all columns in `ks`. -/
theorem seqReductionAux_spec {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) (r : Fin m)
    {d : ℕ} :
    ∀ (ks : List (Fin n)) (st : SeqReductionState m n (d + ks.length))
      (hnodup : ks.Nodup) (hmem : ∀ c ∈ ks, c ∈ Set.range st.colEmb)
      (_hsub : st.mat = M.submatrix st.rowEmb st.colEmb),
      let res := seqReductionAux M r ks st hnodup hmem
      res.mat = M.submatrix res.rowEmb res.colEmb ∧
      (∀ c : Fin n, c ∈ Set.range res.colEmb ↔ c ∈ Set.range st.colEmb ∧ c ∉ ks) ∧
      (∀ i : Fin m, i ∈ Set.range res.rowEmb ↔
        i ∈ Set.range st.rowEmb ∧ ∀ c ∈ ks, M i c = M r c)
  | [], st, _, _, hsub => by
    refine ⟨hsub, ?_, ?_⟩
    · intro c; simp [seqReductionAux]
    · intro i
      simp only [seqReductionAux, List.not_mem_nil, false_implies, implies_true, and_true]
      rfl
  | c :: ks, st, hnodup, hmem, hsub => by
    dsimp only [seqReductionAux]
    have hk : ∃ k : Fin (d + ks.length + 1), st.colEmb k = c :=
      Set.mem_range.mp (hmem c List.mem_cons_self)
    set k : Fin (d + ks.length + 1) := Classical.choose hk
    have hk_spec : st.colEmb k = c := Classical.choose_spec hk
    set st' : SeqReductionState m n (d + ks.length) := st.step k (M r c)
    have hsub' : st'.mat = M.submatrix st'.rowEmb st'.colEmb := by
      funext i j
      dsimp only [st', SeqReductionState.step] at i ⊢
      rw [reduce_apply, congrFun (congrFun hsub _) _]
      rfl
    have hih := seqReductionAux_spec M r ks st' (List.nodup_cons.mp hnodup).2
      (by
        intro c' hc'
        rcases hmem c' (List.mem_cons_of_mem c hc') with ⟨j, hj⟩
        have hjk : j ≠ k := by
          intro heq
          subst heq
          exact (List.nodup_cons.mp hnodup).1 ((hk_spec.symm.trans hj) ▸ hc')
        rcases Fin.exists_succAbove_eq hjk with ⟨j', hj'⟩
        exact ⟨j', by change st.colEmb (k.succAbove j') = c'; rw [hj', hj]⟩)
      hsub'
    have hcol_step : ∀ c' : Fin n,
        c' ∈ Set.range st'.colEmb ↔ c' ∈ Set.range st.colEmb ∧ c' ≠ c := by
      intro c'
      constructor
      · rintro ⟨j', rfl⟩
        refine ⟨⟨k.succAbove j', rfl⟩, ?_⟩
        intro heq
        have : k.succAbove j' = k := st.colEmb.injective (heq.trans hk_spec.symm)
        exact Fin.succAbove_ne k j' this
      · rintro ⟨⟨j, rfl⟩, hne⟩
        have hjk : j ≠ k := by
          intro heq
          subst heq
          exact hne hk_spec
        rcases Fin.exists_succAbove_eq hjk with ⟨j', hj'⟩
        exact ⟨j', by change st.colEmb (k.succAbove j') = st.colEmb j; rw [hj']⟩
    have hrow_step : ∀ i : Fin m,
        i ∈ Set.range st'.rowEmb ↔ i ∈ Set.range st.rowEmb ∧ M i c = M r c := by
      intro i
      constructor
      · rintro ⟨i', rfl⟩
        refine ⟨⟨rowEmbWith st.mat k (M r c) i', rfl⟩, ?_⟩
        have hmem_i : st.mat (rowEmbWith st.mat k (M r c) i') k = M r c :=
          row_get_entry_eq st.mat k (M r c) i'
        have hval := congrFun (congrFun hsub (rowEmbWith st.mat k (M r c) i')) k
        rw [hval] at hmem_i
        change M (st.rowEmb (rowEmbWith st.mat k (M r c) i')) c = M r c
        simpa [Matrix.submatrix_apply, hk_spec] using hmem_i
      · rintro ⟨⟨j, rfl⟩, heq⟩
        have hj_eq : st.mat j k = M r c := by
          rw [congrFun (congrFun hsub j) k]
          simpa [Matrix.submatrix_apply, hk_spec] using heq
        rcases (mem_range_rowEmbWith_iff st.mat k (M r c) j).mpr hj_eq with ⟨i', hi'⟩
        refine ⟨i', ?_⟩
        change st.rowEmb (rowEmbWith st.mat k (M r c) i') = st.rowEmb j
        rw [hi']
    refine ⟨hih.1, ?_, ?_⟩
    · intro c'
      rw [hih.2.1, hcol_step]
      simp [and_assoc, and_comm, and_left_comm]
    · intro i
      rw [hih.2.2, hrow_step]
      simp [and_assoc, and_comm, and_left_comm]

/-- A valid column ordering for Definition 8 (`def:seq_reduction`, `main.tex:165-178`):
an arbitrary bijection `ord : Fin n ≃ {j : Fin (n + 1) // j ≠ l}` listing the `n` columns
distinct from `l`. -/
def seqReductionList {n : ℕ} {l : Fin (n + 1)}
    (ord : Fin n ≃ {j : Fin (n + 1) // j ≠ l}) : List (Fin (n + 1)) :=
  (List.finRange n).map (fun i ↦ (ord i).1)

theorem seqReductionList_nodup {n : ℕ} {l : Fin (n + 1)}
    (ord : Fin n ≃ {j : Fin (n + 1) // j ≠ l}) :
    (seqReductionList ord).Nodup := by
  refine List.Nodup.map ?_ (List.nodup_finRange n)
  intro i₁ i₂ h
  exact ord.injective (Subtype.ext h)

theorem mem_seqReductionList_iff {n : ℕ} {l : Fin (n + 1)}
    (ord : Fin n ≃ {j : Fin (n + 1) // j ≠ l}) (c : Fin (n + 1)) :
    c ∈ seqReductionList ord ↔ c ≠ l := by
  constructor
  · intro hc
    rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
    exact (ord i).2
  · intro hne
    refine List.mem_map.mpr ⟨ord.symm ⟨c, hne⟩, List.mem_finRange _, ?_⟩
    simp

theorem seqReductionList_length {n : ℕ} {l : Fin (n + 1)}
    (ord : Fin n ≃ {j : Fin (n + 1) // j ≠ l}) :
    (seqReductionList ord).length = n := by
  simp [seqReductionList]

/-- Definition 8 (`def:seq_reduction`, `main.tex:165-178`): the intermediate matrix
`M^{(t)}` obtained after `t ≤ n` steps of sequential reduction of `M` with respect to row `r`
preserving column `l` along an arbitrary ordering `ord` of `{1, ..., n+1} \ {l}`. -/
noncomputable def seqReductionStep {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 1)) (Fin 2))
    (r : Fin m) (l : Fin (n + 1)) (ord : Fin n ≃ {j : Fin (n + 1) // j ≠ l})
    (t : ℕ) (ht : t ≤ n) :
    SeqReductionState m (n + 1) (n + 1 - t) :=
  let ks := (seqReductionList ord).take t
  have hdim : n + 1 - t + ks.length = n + 1 := by
    have hlen : ks.length = t := by
      simp [ks, List.length_take, seqReductionList_length, min_eq_left ht]
    omega
  seqReductionAux M r ks (seqReductionInit M hdim)
    (seqReductionList_nodup ord).take
    (fun c _ ↦ mem_range_seqReductionInit_colEmb M hdim c)

/-- Definition 8 (`def:seq_reduction`, `main.tex:177`): the final `m' × 1` result `M^{(n)}`
of sequential reduction of `M` (`m × (n + 1)`) with respect to row `r` preserving column `l`
along an arbitrary ordering `ord` of the remaining `n` columns. -/
noncomputable def seqReductionResult {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 1)) (Fin 2))
    (r : Fin m) (l : Fin (n + 1)) (ord : Fin n ≃ {j : Fin (n + 1) // j ≠ l}) :
    SeqReductionState m (n + 1) 1 :=
  have hdim : 1 + (seqReductionList ord).length = n + 1 := by
    rw [seqReductionList_length]
    omega
  seqReductionAux M r (seqReductionList ord) (seqReductionInit M hdim)
    (seqReductionList_nodup ord)
    (fun c _ ↦ mem_range_seqReductionInit_colEmb M hdim c)

/-- Characterization of the final `m' × 1` result of sequential reduction: its surviving
column is `l`, its surviving rows are precisely `consistentRows M r l`, and each entry is the
corresponding entry of `M` in column `l`. -/
theorem seqReductionResult_spec {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 1)) (Fin 2))
    (r : Fin m) (l : Fin (n + 1)) (ord : Fin n ≃ {j : Fin (n + 1) // j ≠ l}) :
    let res := seqReductionResult M r l ord
    res.colEmb 0 = l ∧
    (∀ i : Fin m, i ∈ Set.range res.rowEmb ↔ i ∈ consistentRows M r l) ∧
    (∀ i : Fin res.rows, res.mat i 0 = M (res.rowEmb i) l) := by
  dsimp only [seqReductionResult]
  have hdim : 1 + (seqReductionList ord).length = n + 1 := by
    rw [seqReductionList_length]
    omega
  have haux := seqReductionAux_spec M r (seqReductionList ord) (seqReductionInit M hdim)
    (seqReductionList_nodup ord) (fun c _ ↦ mem_range_seqReductionInit_colEmb M hdim c)
    (seqReductionInit_mat_eq_submatrix M hdim)
  have hcol0 : (seqReductionAux M r (seqReductionList ord) (seqReductionInit M hdim)
      (seqReductionList_nodup ord)
      (fun c _ ↦ mem_range_seqReductionInit_colEmb M hdim c)).colEmb 0 = l := by
    have hmem0 : (seqReductionAux M r (seqReductionList ord) (seqReductionInit M hdim)
        (seqReductionList_nodup ord)
        (fun c _ ↦ mem_range_seqReductionInit_colEmb M hdim c)).colEmb 0 ∈
        Set.range (seqReductionAux M r (seqReductionList ord) (seqReductionInit M hdim)
          (seqReductionList_nodup ord)
          (fun c _ ↦ mem_range_seqReductionInit_colEmb M hdim c)).colEmb := ⟨0, rfl⟩
    rw [haux.2.1] at hmem0
    have hnotmem := hmem0.2
    rw [mem_seqReductionList_iff] at hnotmem
    push Not at hnotmem
    exact hnotmem
  refine ⟨hcol0, ?_, ?_⟩
  · intro i
    rw [haux.2.2, mem_consistentRows_iff]
    constructor
    · rintro ⟨_, hall⟩ j hj
      exact hall j ((mem_seqReductionList_iff ord j).mpr hj)
    · intro hall
      refine ⟨mem_range_seqReductionInit_rowEmb M hdim i,
        fun c hc ↦ hall c ((mem_seqReductionList_iff ord c).mp hc)⟩
  · intro i
    rw [congrFun (congrFun haux.1 i) 0]
    simp [Matrix.submatrix_apply, hcol0]

/-- The result of sequential reduction has `m' = |C(M, r, l)| ≥ 1` rows
(Definition 8, `main.tex:177`). -/
theorem seqReductionResult_rows_eq_card_consistent {m n : ℕ}
    (M : Matrix (Fin m) (Fin (n + 1)) (Fin 2))
    (r : Fin m) (l : Fin (n + 1)) (ord : Fin n ≃ {j : Fin (n + 1) // j ≠ l}) :
    (seqReductionResult M r l ord).rows = (consistentRows M r l).card := by
  have hspec := seqReductionResult_spec M r l ord
  have hset : Finset.univ.image (seqReductionResult M r l ord).rowEmb = consistentRows M r l := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact hspec.2.1 i
  rw [← hset, Finset.card_image_of_injective _ (seqReductionResult M r l ord).rowEmb.injective,
    Finset.card_fin]

theorem seqReductionResult_rows_pos {m n : ℕ}
    (M : Matrix (Fin m) (Fin (n + 1)) (Fin 2))
    (r : Fin m) (l : Fin (n + 1)) (ord : Fin n ≃ {j : Fin (n + 1) // j ≠ l}) :
    1 ≤ (seqReductionResult M r l ord).rows := by
  rw [seqReductionResult_rows_eq_card_consistent]
  exact card_consistentRows_pos M r l

/-- Claim (`main.tex:373-379`): if row `r` is unpaired with respect to column `l`, then every
entry of the `m' × 1` sequential reduction result `M^{(n)}` equals `0`. -/
theorem seqReductionResult_all_zero_of_unpaired {m n : ℕ}
    {M : Matrix (Fin m) (Fin (n + 1)) (Fin 2)} {l : Fin (n + 1)} {r : Fin m}
    (hunp : IsUnpairedRow M l r) (ord : Fin n ≃ {j : Fin (n + 1) // j ≠ l})
    (i : Fin (seqReductionResult M r l ord).rows) (j : Fin 1) :
    (seqReductionResult M r l ord).mat i j = 0 := by
  rw [Fin.eq_zero j]
  have hspec := seqReductionResult_spec M r l ord
  rw [hspec.2.2 i]
  have hmem : (seqReductionResult M r l ord).rowEmb i ∈ consistentRows M r l :=
    (hspec.2.1 _).mp ⟨i, rfl⟩
  exact entry_eq_zero_of_mem_consistentRows_of_unpaired hunp hmem

/-- Consequently, when `r` is unpaired with respect to `l`, the single column of the
sequential reduction result is not heavy (`main.tex:273, 381`). -/
theorem seqReductionResult_not_heavy_of_unpaired {m n : ℕ}
    {M : Matrix (Fin m) (Fin (n + 1)) (Fin 2)} {l : Fin (n + 1)} {r : Fin m}
    (hunp : IsUnpairedRow M l r) (ord : Fin n ≃ {j : Fin (n + 1) // j ≠ l}) :
    ¬ IsHeavyCol (seqReductionResult M r l ord).mat 0 := by
  have hones : colCount (seqReductionResult M r l ord).mat 0 1 = 0 := by
    rw [colCount_eq_zero_iff]
    intro i
    rw [seqReductionResult_all_zero_of_unpaired hunp ord i 0]
    decide
  have hsum := colCount_zero_add_one (seqReductionResult M r l ord).mat 0
  have hpos := seqReductionResult_rows_pos M r l ord
  unfold IsHeavyCol
  omega

/-- Canonical ordering of `{0, ..., n} \ {l}` given by `Fin.succAbove l`. -/
noncomputable def canonicalColOrder {n : ℕ} (l : Fin (n + 1)) :
    Fin n ≃ {j : Fin (n + 1) // j ≠ l} :=
  Equiv.ofBijective (fun j : Fin n ↦ ⟨l.succAbove j, Fin.succAbove_ne l j⟩)
    ⟨fun _ _ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h),
     fun ⟨_, hx⟩ ↦ let ⟨j, hj⟩ := Fin.exists_succAbove_eq hx; ⟨j, Subtype.ext hj⟩⟩

/-- Any property of binary matrices that is inherited by every non-empty submatrix in `S_k`
(for matrices with at least `2` columns) is preserved along every step of `seqReductionAux`
whenever at least `1` column remains and row `r` is present. -/
theorem seqReductionAux_preserves {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) (r : Fin m)
    (P : ∀ {r' c' : ℕ}, Matrix (Fin r') (Fin c') (Fin 2) → Prop)
    (hstep : ∀ {r' c' : ℕ}, 1 ≤ c' → ∀ (N : Matrix (Fin r') (Fin (c' + 1)) (Fin 2))
      (k : Fin (c' + 1)) (K : Σ d : ℕ, Matrix (Fin d) (Fin c') (Fin 2)),
      K ∈ submatrixSet N k → P N → P K.2)
    {d : ℕ} :
    ∀ (ks : List (Fin n)) (st : SeqReductionState m n (d + 1 + ks.length))
      (hnodup : ks.Nodup) (hmem : ∀ c ∈ ks, c ∈ Set.range st.colEmb),
      st.mat = M.submatrix st.rowEmb st.colEmb →
      r ∈ Set.range st.rowEmb →
      P st.mat →
      P (seqReductionAux M r ks st hnodup hmem).mat
  | [], _, _, _, _, _, hP => hP
  | c :: ks, st, hnodup, hmem, hsub, hr, hP => by
    dsimp only [seqReductionAux]
    have hk : ∃ k : Fin (d + 1 + ks.length + 1), st.colEmb k = c :=
      Set.mem_range.mp (hmem c List.mem_cons_self)
    set k : Fin (d + 1 + ks.length + 1) := Classical.choose hk
    have hk_spec : st.colEmb k = c := Classical.choose_spec hk
    set st' : SeqReductionState m n (d + 1 + ks.length) := st.step k (M r c)
    have hpos : 0 < colCount st.mat k (M r c) := by
      rw [colCount_pos_iff]
      rcases hr with ⟨i₀, hi₀⟩
      refine ⟨i₀, ?_⟩
      rw [congrFun (congrFun hsub i₀) k]
      simp [Matrix.submatrix_apply, hi₀, hk_spec]
    have hK_mem : ⟨colCount st.mat k (M r c), reduce st.mat k (M r c)⟩ ∈ submatrixSet st.mat k :=
      reduce_mem_submatrixSet_of_pos st.mat k (M r c) hpos
    have hc1 : 1 ≤ d + 1 + ks.length := by omega
    have hP' : P st'.mat := hstep hc1 st.mat k _ hK_mem hP
    have hsub' : st'.mat = M.submatrix st'.rowEmb st'.colEmb := by
      funext i j
      dsimp only [st', SeqReductionState.step] at i ⊢
      rw [reduce_apply, congrFun (congrFun hsub _) _]
      rfl
    have hr' : r ∈ Set.range st'.rowEmb := by
      rcases hr with ⟨i₀, hi₀⟩
      have hi₀_eq : st.mat i₀ k = M r c := by
        rw [congrFun (congrFun hsub i₀) k]
        simp [Matrix.submatrix_apply, hi₀, hk_spec]
      rcases (mem_range_rowEmbWith_iff st.mat k (M r c) i₀).mpr hi₀_eq with ⟨j₀, hj₀⟩
      refine ⟨j₀, ?_⟩
      change st.rowEmb (rowEmbWith st.mat k (M r c) j₀) = r
      rw [hj₀, hi₀]
    exact seqReductionAux_preserves M r P hstep ks st'
      (List.nodup_cons.mp hnodup).2 _ hsub' hr' hP'

/-- Any property inherited by all non-empty submatrices in `S_k` (for matrices with at least
`2` columns) and invariant under column reindexing by `Fin.cast` transfers from `M` to
`seqReductionResult M r l ord`. -/
theorem seqReductionResult_preserves {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 1)) (Fin 2))
    (r : Fin m) (l : Fin (n + 1)) (ord : Fin n ≃ {j : Fin (n + 1) // j ≠ l})
    (P : ∀ {r' c' : ℕ}, Matrix (Fin r') (Fin c') (Fin 2) → Prop)
    (hstep : ∀ {r' c' : ℕ}, 1 ≤ c' → ∀ (N : Matrix (Fin r') (Fin (c' + 1)) (Fin 2))
      (k : Fin (c' + 1)) (K : Σ d : ℕ, Matrix (Fin d) (Fin c') (Fin 2)),
      K ∈ submatrixSet N k → P N → P K.2)
    (hcast : ∀ {r' c₁ c₂ : ℕ} (N : Matrix (Fin r') (Fin c₁) (Fin 2)) (hc : c₂ = c₁),
      P N → P (N.submatrix id (Fin.cast hc)))
    (hP : P M) :
    P (seqReductionResult M r l ord).mat := by
  dsimp only [seqReductionResult]
  have hdim : 1 + (seqReductionList ord).length = n + 1 := by
    rw [seqReductionList_length]
    omega
  exact seqReductionAux_preserves (d := 0) M r P hstep (seqReductionList ord)
    (seqReductionInit M hdim) (seqReductionList_nodup ord)
    (fun c _ ↦ mem_range_seqReductionInit_colEmb M hdim c)
    (seqReductionInit_mat_eq_submatrix M hdim)
    (mem_range_seqReductionInit_rowEmb M hdim r)
    (hcast M hdim hP)

theorem matrix_injective_of_all {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (h : (List.finRange m).all (fun i₁ ↦ (List.finRange m).all fun i₂ ↦
      !(List.finRange n).all (fun j ↦ M i₁ j == M i₂ j) || (i₁ == i₂)) = true) :
    Function.Injective M := by
  intro i₁ i₂ heq
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, beq_iff_eq] at h
  rcases h i₁ i₂ with hne | hsame
  · exfalso
    apply hne
    rw [List.all_eq_true]
    intro j _
    simp [congrFun heq j]
  · exact hsame

theorem hasNoAllZeroCol_of_all {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2))
    (h : (List.finRange n).all (fun k ↦ (List.finRange m).any fun i ↦ M i k == 1) = true) :
    HasNoAllZeroCol M := by
  intro k
  simp only [List.all_eq_true, List.mem_finRange, true_implies, List.any_eq_true,
    beq_iff_eq] at h
  rcases h k with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

end Papers.arxiv_2601_18450

end
