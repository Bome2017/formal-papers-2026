module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Bahmanian, Anna Johnsen-Yu, "Embedding
   Equitable Rectangles", arXiv:2606.26335, https://arxiv.org/abs/2606.26335. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26335.Defs
public import Mathlib.Data.Multiset.Count

import Mathlib.Data.Multiset.Replicate
import Mathlib.Tactic.Linarith

/-!
# Multi-Arrays, Weight Functions, and Square Extraction

Formalizes multi-arrays (`Fin r → Fin s → Multiset (Fin k)`), symbol and cell counts,
out-of-bounds-zero padded counts, row/column weights (`multiRowWeight`, `multiColWeight`), the
inductive completion invariant `IsValidMultiCompletion`, single-cell square extraction
(`multiToSquare`, `IsValidMultiCompletion.toSquare`), and the literal `Claim1LiteralCond`
statement for `Errata.lean`.

## Source correspondence

Corresponds to multi-array notation (`arXiv_Embedding_Equitable_Rectangles.tex:111-113`),
Lemma 2.1 (`arXiv_Embedding_Equitable_Rectangles.tex:368-383`), and Lemma 2.2
(`arXiv_Embedding_Equitable_Rectangles.tex:487-511`) of `arXiv:2606.26335`.
-/

public section

namespace Papers.arxiv_2606_26335

open Finset

section MultiCounts

/-- Number of occurrences of symbol `ℓ` in row `i` of a multi-array `P`. -/
def multiRowCount {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k))
    (i : Fin r) (ℓ : Fin k) : ℕ :=
  ∑ j : Fin s, (P i j).count ℓ

lemma multiRowCount_def {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k))
    (i : Fin r) (ℓ : Fin k) :
    multiRowCount P i ℓ = ∑ j : Fin s, (P i j).count ℓ := (rfl)

/-- Number of occurrences of symbol `ℓ` in column `j` of a multi-array `P`. -/
def multiColCount {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k))
    (j : Fin s) (ℓ : Fin k) : ℕ :=
  ∑ i : Fin r, (P i j).count ℓ

lemma multiColCount_def {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k))
    (j : Fin s) (ℓ : Fin k) :
    multiColCount P j ℓ = ∑ i : Fin r, (P i j).count ℓ := (rfl)

/-- Total number of occurrences of symbol `ℓ` in a multi-array `P`. -/
def multiTotalCount {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k)) (ℓ : Fin k) : ℕ :=
  ∑ i : Fin r, ∑ j : Fin s, (P i j).count ℓ

lemma multiTotalCount_def {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k)) (ℓ : Fin k) :
    multiTotalCount P ℓ = ∑ i : Fin r, ∑ j : Fin s, (P i j).count ℓ := (rfl)

/-- Cardinality of the multiset in cell `(i, j)` of `P`. -/
def multiCellCard {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k))
    (i : Fin r) (j : Fin s) : ℕ :=
  (P i j).card

lemma multiCellCard_def {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k))
    (i : Fin r) (j : Fin s) :
    multiCellCard P i j = (P i j).card := (rfl)

/-- Out-of-bounds-zero cell cardinality (`arXiv_Embedding_Equitable_Rectangles.tex:112`). -/
def paddedMultiCellCard {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k))
    (i j : ℕ) : ℕ :=
  if h : i < r ∧ j < s then (P ⟨i, h.1⟩ ⟨j, h.2⟩).card else 0

lemma paddedMultiCellCard_def {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k)) (i j : ℕ) :
    paddedMultiCellCard P i j =
      if h : i < r ∧ j < s then (P ⟨i, h.1⟩ ⟨j, h.2⟩).card else 0 := (rfl)

/-- Out-of-bounds-zero row symbol count. -/
def paddedMultiRowCount {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k))
    (i : ℕ) (ℓ : Fin k) : ℕ :=
  if h : i < r then multiRowCount P ⟨i, h⟩ ℓ else 0

lemma paddedMultiRowCount_def {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k))
    (i : ℕ) (ℓ : Fin k) :
    paddedMultiRowCount P i ℓ = if h : i < r then multiRowCount P ⟨i, h⟩ ℓ else 0 := (rfl)

/-- Out-of-bounds-zero column symbol count. -/
def paddedMultiColCount {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k))
    (j : ℕ) (ℓ : Fin k) : ℕ :=
  if h : j < s then multiColCount P ⟨j, h⟩ ℓ else 0

lemma paddedMultiColCount_def {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k))
    (j : ℕ) (ℓ : Fin k) :
    paddedMultiColCount P j ℓ = if h : j < s then multiColCount P ⟨j, h⟩ ℓ else 0 := (rfl)

theorem multiTotalCount_eq_sum_multiRowCount {r s k : ℕ}
    (P : Fin r → Fin s → Multiset (Fin k)) (ℓ : Fin k) :
    multiTotalCount P ℓ = ∑ i : Fin r, multiRowCount P i ℓ := by
  simp [multiTotalCount_def, multiRowCount_def]

theorem multiTotalCount_eq_sum_multiColCount {r s k : ℕ}
    (P : Fin r → Fin s → Multiset (Fin k)) (ℓ : Fin k) :
    multiTotalCount P ℓ = ∑ j : Fin s, multiColCount P j ℓ := by
  rw [multiTotalCount_def, Finset.sum_comm]
  simp [multiColCount_def]

private lemma sum_count_eq_card {k : ℕ} (m : Multiset (Fin k)) :
    ∑ ℓ : Fin k, m.count ℓ = m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.count_cons, Multiset.card_cons]
    rw [Finset.sum_add_distrib, ih, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ a) h]

theorem sum_multiRowCount_eq {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k)) (i : Fin r) :
    ∑ ℓ : Fin k, multiRowCount P i ℓ = ∑ j : Fin s, multiCellCard P i j := by
  simp only [multiRowCount_def, multiCellCard_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ sum_count_eq_card (P i j)

theorem sum_multiColCount_eq {r s k : ℕ} (P : Fin r → Fin s → Multiset (Fin k)) (j : Fin s) :
    ∑ ℓ : Fin k, multiColCount P j ℓ = ∑ i : Fin r, multiCellCard P i j := by
  simp only [multiColCount_def, multiCellCard_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ sum_count_eq_card (P i j)

end MultiCounts

section MultiExtends

/-- Embedding an ordinary `r × s` array `M` as a singleton-cell multi-array. -/
def arrayToMulti {r s k : ℕ} (M : Fin r → Fin s → Fin k) : Fin r → Fin s → Multiset (Fin k) :=
  fun i j ↦ {M i j}

lemma arrayToMulti_def {r s k : ℕ} (M : Fin r → Fin s → Fin k) :
    arrayToMulti M = fun i j ↦ ({M i j} : Multiset (Fin k)) := (rfl)

@[simp]
lemma arrayToMulti_apply {r s k : ℕ} (M : Fin r → Fin s → Fin k) (i : Fin r) (j : Fin s) :
    arrayToMulti M i j = ({M i j} : Multiset (Fin k)) := (rfl)

@[simp]
theorem multiRowCount_arrayToMulti {r s k : ℕ} (M : Fin r → Fin s → Fin k)
    (i : Fin r) (ℓ : Fin k) :
    multiRowCount (arrayToMulti M) i ℓ = rowCount M i ℓ := by
  rw [multiRowCount_def, rowCount_eq_sum_ite]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [arrayToMulti_apply, Multiset.count_singleton]
  split_ifs <;> simp_all

@[simp]
theorem multiColCount_arrayToMulti {r s k : ℕ} (M : Fin r → Fin s → Fin k)
    (j : Fin s) (ℓ : Fin k) :
    multiColCount (arrayToMulti M) j ℓ = colCount M j ℓ := by
  rw [multiColCount_def, colCount_eq_sum_ite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [arrayToMulti_apply, Multiset.count_singleton]
  split_ifs <;> simp_all

@[simp]
theorem multiTotalCount_arrayToMulti {r s k : ℕ} (M : Fin r → Fin s → Fin k) (ℓ : Fin k) :
    multiTotalCount (arrayToMulti M) ℓ = totalCount M ℓ := by
  rw [multiTotalCount_eq_sum_multiRowCount, totalCount_eq_sum_rowCount]
  exact Finset.sum_congr rfl fun i _ ↦ multiRowCount_arrayToMulti M i ℓ

/-- A multi-array `P : Fin r' → Fin s' → Multiset (Fin k)` extends an ordinary array `M` when
its top-left `r × s` subarray has singleton cell multisets `{M i j}`. -/
def MultiExtendsRect {r s r' s' k : ℕ} (hr : r ≤ r') (hs : s ≤ s')
    (M : Fin r → Fin s → Fin k) (P : Fin r' → Fin s' → Multiset (Fin k)) : Prop :=
  ∀ (i : Fin r) (j : Fin s), P (Fin.castLE hr i) (Fin.castLE hs j) = {M i j}

lemma multiExtendsRect_def {r s r' s' k : ℕ} (hr : r ≤ r') (hs : s ≤ s')
    (M : Fin r → Fin s → Fin k) (P : Fin r' → Fin s' → Multiset (Fin k)) :
    MultiExtendsRect hr hs M P =
      ∀ (i : Fin r) (j : Fin s), P (Fin.castLE hr i) (Fin.castLE hs j) = {M i j} := (rfl)

@[simp, grind =]
lemma multiExtendsRect_iff {r s r' s' k : ℕ} {hr : r ≤ r'} {hs : s ≤ s'}
    {M : Fin r → Fin s → Fin k} {P : Fin r' → Fin s' → Multiset (Fin k)} :
    MultiExtendsRect hr hs M P ↔
      ∀ (i : Fin r) (j : Fin s), P (Fin.castLE hr i) (Fin.castLE hs j) = {M i j} := Iff.rfl

end MultiExtends

section WeightsAndInvariant

/-- Row weight `p^i` (`arXiv_Embedding_Equitable_Rectangles.tex:499-503`) on `Fin (r + v)`:
`n - r - v + 1` on the last row `i = r + v - 1`, and `1` on earlier rows. -/
def multiRowWeight (n r v : ℕ) (i : Fin (r + v)) : ℕ :=
  if i.1 + 1 = r + v then n - r - v + 1 else 1

lemma multiRowWeight_def (n r v : ℕ) (i : Fin (r + v)) :
    multiRowWeight n r v i = if i.1 + 1 = r + v then n - r - v + 1 else 1 := (rfl)

@[simp]
lemma multiRowWeight_of_lt {n r v : ℕ} {i : Fin (r + v)} (hi : i.1 + 1 < r + v) :
    multiRowWeight n r v i = 1 := by
  simp [multiRowWeight_def, hi.ne]

@[simp]
lemma multiRowWeight_last {n r v : ℕ} (hrv : 0 < r + v) :
    multiRowWeight n r v ⟨r + v - 1, Nat.sub_lt hrv Nat.one_pos⟩ = n - r - v + 1 := by
  have : r + v - 1 + 1 = r + v := Nat.sub_add_cancel hrv
  simp [multiRowWeight_def, this]

@[simp]
lemma multiRowWeight_full {n r v : ℕ} (hrv : r + v = n) (i : Fin (r + v)) :
    multiRowWeight n r v i = 1 := by
  rw [multiRowWeight_def]
  split_ifs <;> omega

theorem multiRowWeight_pos {n r v : ℕ} (i : Fin (r + v)) : 0 < multiRowWeight n r v i := by
  rw [multiRowWeight_def]
  split_ifs <;> omega

/-- Column weight `^j p` (`arXiv_Embedding_Equitable_Rectangles.tex:505-509`) on `Fin (s + w)`:
`n - s - w + 1` on the last column `j = s + w - 1`, and `1` on earlier columns. -/
def multiColWeight (n s w : ℕ) (j : Fin (s + w)) : ℕ :=
  if j.1 + 1 = s + w then n - s - w + 1 else 1

lemma multiColWeight_def (n s w : ℕ) (j : Fin (s + w)) :
    multiColWeight n s w j = if j.1 + 1 = s + w then n - s - w + 1 else 1 := (rfl)

@[simp]
lemma multiColWeight_of_lt {n s w : ℕ} {j : Fin (s + w)} (hj : j.1 + 1 < s + w) :
    multiColWeight n s w j = 1 := by
  simp [multiColWeight_def, hj.ne]

@[simp]
lemma multiColWeight_last {n s w : ℕ} (hsw : 0 < s + w) :
    multiColWeight n s w ⟨s + w - 1, Nat.sub_lt hsw Nat.one_pos⟩ = n - s - w + 1 := by
  have : s + w - 1 + 1 = s + w := Nat.sub_add_cancel hsw
  simp [multiColWeight_def, this]

@[simp]
lemma multiColWeight_full {n s w : ℕ} (hsw : s + w = n) (j : Fin (s + w)) :
    multiColWeight n s w j = 1 := by
  rw [multiColWeight_def]
  split_ifs <;> omega

theorem multiColWeight_pos {n s w : ℕ} (j : Fin (s + w)) : 0 < multiColWeight n s w j := by
  rw [multiColWeight_def]
  split_ifs <;> omega

/-- Inductive multi-array invariant (equation (4),
`arXiv_Embedding_Equitable_Rectangles.tex:489-496`) for `(r + v) × (s + w)` multi-array `P`. -/
def IsValidMultiCompletion {r s v w k : ℕ} (hr : r ≤ r + v) (hs : s ≤ s + w)
    (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (P : Fin (r + v) → Fin (s + w) → Multiset (Fin k)) : Prop :=
  MultiExtendsRect hr hs M P ∧
  (∀ ℓ : Fin k, multiTotalCount P ℓ = ρ ℓ) ∧
  (∀ (i : Fin (r + v)) (j : Fin (s + w)),
    multiCellCard P i j = multiRowWeight n r v i * multiColWeight n s w j) ∧
  (∀ (i : Fin (r + v)) (ℓ : Fin k),
    FloorRing.ApproxEq ((multiRowCount P i ℓ : ℚ) / multiRowWeight n r v i)
      ((ρ ℓ : ℚ) / n)) ∧
  (∀ (j : Fin (s + w)) (ℓ : Fin k),
    FloorRing.ApproxEq ((multiColCount P j ℓ : ℚ) / multiColWeight n s w j)
      ((ρ ℓ : ℚ) / n))

lemma isValidMultiCompletion_def {r s v w k : ℕ} (hr : r ≤ r + v) (hs : s ≤ s + w)
    (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (P : Fin (r + v) → Fin (s + w) → Multiset (Fin k)) :
    IsValidMultiCompletion hr hs n ρ M P =
      (MultiExtendsRect hr hs M P ∧
       (∀ ℓ : Fin k, multiTotalCount P ℓ = ρ ℓ) ∧
       (∀ (i : Fin (r + v)) (j : Fin (s + w)),
         multiCellCard P i j = multiRowWeight n r v i * multiColWeight n s w j) ∧
       (∀ (i : Fin (r + v)) (ℓ : Fin k),
         FloorRing.ApproxEq ((multiRowCount P i ℓ : ℚ) / multiRowWeight n r v i)
           ((ρ ℓ : ℚ) / n)) ∧
       (∀ (j : Fin (s + w)) (ℓ : Fin k),
         FloorRing.ApproxEq ((multiColCount P j ℓ : ℚ) / multiColWeight n s w j)
           ((ρ ℓ : ℚ) / n))) := (rfl)

@[simp, grind =]
lemma isValidMultiCompletion_iff {r s v w k : ℕ} {hr : r ≤ r + v} {hs : s ≤ s + w}
    {n : ℕ} {ρ : Fin k → ℕ} {M : Fin r → Fin s → Fin k}
    {P : Fin (r + v) → Fin (s + w) → Multiset (Fin k)} :
    IsValidMultiCompletion hr hs n ρ M P ↔
      MultiExtendsRect hr hs M P ∧
      (∀ ℓ : Fin k, multiTotalCount P ℓ = ρ ℓ) ∧
      (∀ (i : Fin (r + v)) (j : Fin (s + w)),
        multiCellCard P i j = multiRowWeight n r v i * multiColWeight n s w j) ∧
      (∀ (i : Fin (r + v)) (ℓ : Fin k),
        FloorRing.ApproxEq ((multiRowCount P i ℓ : ℚ) / multiRowWeight n r v i)
          ((ρ ℓ : ℚ) / n)) ∧
      (∀ (j : Fin (s + w)) (ℓ : Fin k),
        FloorRing.ApproxEq ((multiColCount P j ℓ : ℚ) / multiColWeight n s w j)
          ((ρ ℓ : ℚ) / n)) := Iff.rfl

/-- Extract an ordinary array `Fin r' → Fin s' → Fin k` from a multi-array whose cells all have
cardinality `1`. -/
noncomputable def multiToSquare {r' s' k : ℕ} (P : Fin r' → Fin s' → Multiset (Fin k))
    (hcard : ∀ i j, multiCellCard P i j = 1) : Fin r' → Fin s' → Fin k :=
  fun i j ↦ Classical.choose (Multiset.card_eq_one.mp (hcard i j))

lemma multiToSquare_spec {r' s' k : ℕ} (P : Fin r' → Fin s' → Multiset (Fin k))
    (hcard : ∀ i j, multiCellCard P i j = 1) (i : Fin r') (j : Fin s') :
    P i j = {multiToSquare P hcard i j} :=
  Classical.choose_spec (Multiset.card_eq_one.mp (hcard i j))

@[simp]
lemma arrayToMulti_multiToSquare {r' s' k : ℕ} (P : Fin r' → Fin s' → Multiset (Fin k))
    (hcard : ∀ i j, multiCellCard P i j = 1) :
    arrayToMulti (multiToSquare P hcard) = P := by
  ext i j
  rw [arrayToMulti_apply, ← multiToSquare_spec P hcard i j]

theorem rowCount_multiToSquare {r' s' k : ℕ} (P : Fin r' → Fin s' → Multiset (Fin k))
    (hcard : ∀ i j, multiCellCard P i j = 1) (i : Fin r') (ℓ : Fin k) :
    rowCount (multiToSquare P hcard) i ℓ = multiRowCount P i ℓ := by
  rw [← multiRowCount_arrayToMulti, arrayToMulti_multiToSquare]

theorem colCount_multiToSquare {r' s' k : ℕ} (P : Fin r' → Fin s' → Multiset (Fin k))
    (hcard : ∀ i j, multiCellCard P i j = 1) (j : Fin s') (ℓ : Fin k) :
    colCount (multiToSquare P hcard) j ℓ = multiColCount P j ℓ := by
  rw [← multiColCount_arrayToMulti, arrayToMulti_multiToSquare]

theorem totalCount_multiToSquare {r' s' k : ℕ} (P : Fin r' → Fin s' → Multiset (Fin k))
    (hcard : ∀ i j, multiCellCard P i j = 1) (ℓ : Fin k) :
    totalCount (multiToSquare P hcard) ℓ = multiTotalCount P ℓ := by
  rw [← multiTotalCount_arrayToMulti, arrayToMulti_multiToSquare]

/-- Extract an `n × n` equitable `ρ`-Latin square extending `M` from a valid `(r + v) × (s + w)`
multi-array completion with `r + v = n` and `s + w = n`. -/
theorem IsValidMultiCompletion.exists_square {r s v w k n : ℕ} (hn : 0 < n)
    (hrv : r + v = n) (hsw : s + w = n) {ρ : Fin k → ℕ} {M : Fin r → Fin s → Fin k}
    {P : Fin (r + v) → Fin (s + w) → Multiset (Fin k)}
    (hP : IsValidMultiCompletion (Nat.le_add_right r v) (Nat.le_add_right s w) n ρ M P) :
    ∃ N : Fin n → Fin n → Fin k,
      ExtendsRect (hrv ▸ Nat.le_add_right r v) (hsw ▸ Nat.le_add_right s w) M N ∧
        IsEquitableRhoLatinSquare n ρ N := by
  have hcard : ∀ i j, multiCellCard P i j = 1 := fun i j ↦ by
    rw [hP.2.2.1 i j, multiRowWeight_full hrv i, multiColWeight_full hsw j, mul_one]
  let Q := multiToSquare P hcard
  let N : Fin n → Fin n → Fin k := fun i j ↦ Q (Fin.cast hrv.symm i) (Fin.cast hsw.symm j)
  have hrow : ∀ i ℓ, rowCount N i ℓ = multiRowCount P (Fin.cast hrv.symm i) ℓ := by
    intro i ℓ
    rw [rowCount_eq_sum_ite, ← rowCount_multiToSquare P hcard, rowCount_eq_sum_ite]
    exact Fintype.sum_equiv (finCongr hsw.symm) _ _ fun j ↦ by rfl
  have hcol : ∀ j ℓ, colCount N j ℓ = multiColCount P (Fin.cast hsw.symm j) ℓ := by
    intro j ℓ
    rw [colCount_eq_sum_ite, ← colCount_multiToSquare P hcard, colCount_eq_sum_ite]
    exact Fintype.sum_equiv (finCongr hrv.symm) _ _ fun i ↦ by rfl
  have htot : ∀ ℓ, totalCount N ℓ = multiTotalCount P ℓ := by
    intro ℓ
    rw [totalCount_eq_sum_rowCount, ← totalCount_multiToSquare P hcard, totalCount_eq_sum_rowCount]
    simp_rw [hrow, rowCount_multiToSquare]
    exact Fintype.sum_equiv (finCongr hrv.symm) _ _ fun i ↦ by rfl
  refine ⟨N, ?_, ?_⟩
  · refine extendsRect_iff.mpr fun i j ↦ ?_
    have hm := hP.1 i j
    rw [multiToSquare_spec P hcard] at hm
    have hq : Q (Fin.castLE (Nat.le_add_right r v) i) (Fin.castLE (Nat.le_add_right s w) j) =
        M i j := Multiset.singleton_inj.mp hm
    simpa [N, Fin.cast, Fin.castLE] using hq
  · refine isEquitableRhoLatinSquare_iff.mpr ⟨hn, ?_, ?_, ?_⟩
    · intro i ℓ
      have hr := hP.2.2.2.1 (Fin.cast hrv.symm i) ℓ
      rw [multiRowWeight_full hrv _, Nat.cast_one, div_one, ← hrow] at hr
      exact hr
    · intro j ℓ
      have hc := hP.2.2.2.2 (Fin.cast hsw.symm j) ℓ
      rw [multiColWeight_full hsw _, Nat.cast_one, div_one, ← hcol] at hc
      exact hc
    · intro ℓ
      rw [htot, hP.2.1 ℓ]

/-- Literal conclusion of Lemma 2.1 (`arXiv_Embedding_Equitable_Rectangles.tex:370-382`)
using out-of-bounds-zero row/column counts; used in `Errata.lean` to refute lines 378-379. -/
def Claim1LiteralCond {r s k : ℕ} (n : ℕ) (hr : r ≤ n) (hs : s ≤ n) (ρ : Fin k → ℕ)
    (M : Fin r → Fin s → Fin k)
    (T : Fin (min n (r + 1)) → Fin (min n (s + 1)) → Multiset (Fin k)) : Prop :=
  MultiExtendsRect (le_min hr (Nat.le_succ r)) (le_min hs (Nat.le_succ s)) M T ∧
  (∀ ℓ : Fin k, multiTotalCount T ℓ = ρ ℓ) ∧
  (∀ i : Fin r, paddedMultiCellCard T i.1 s = n - s) ∧
  (∀ j : Fin s, paddedMultiCellCard T r j.1 = n - r) ∧
  (paddedMultiCellCard T r s = (n - r) * (n - s)) ∧
  (∀ (i : Fin r) (ℓ : Fin k),
    FloorRing.ApproxEq
      (multiRowCount T ⟨i.1, lt_min (lt_of_lt_of_le i.2 hr) (Nat.lt_succ_of_le i.2.le)⟩ ℓ : ℚ)
      ((ρ ℓ : ℚ) / n)) ∧
  (∀ (j : Fin s) (ℓ : Fin k),
    FloorRing.ApproxEq
      (multiColCount T ⟨j.1, lt_min (lt_of_lt_of_le j.2 hs) (Nat.lt_succ_of_le j.2.le)⟩ ℓ : ℚ)
      ((ρ ℓ : ℚ) / n)) ∧
  (∀ ℓ : Fin k,
    FloorRing.ApproxEq (paddedMultiRowCount T r ℓ : ℚ) (((n - r : ℕ) : ℚ) * ((ρ ℓ : ℚ) / n))) ∧
  (∀ ℓ : Fin k,
    FloorRing.ApproxEq (paddedMultiColCount T s ℓ : ℚ) (((n - s : ℕ) : ℚ) * ((ρ ℓ : ℚ) / n)))

lemma claim1LiteralCond_def {r s k : ℕ} (n : ℕ) (hr : r ≤ n) (hs : s ≤ n) (ρ : Fin k → ℕ)
    (M : Fin r → Fin s → Fin k)
    (T : Fin (min n (r + 1)) → Fin (min n (s + 1)) → Multiset (Fin k)) :
    Claim1LiteralCond n hr hs ρ M T =
      (MultiExtendsRect (le_min hr (Nat.le_succ r)) (le_min hs (Nat.le_succ s)) M T ∧
      (∀ ℓ : Fin k, multiTotalCount T ℓ = ρ ℓ) ∧
      (∀ i : Fin r, paddedMultiCellCard T i.1 s = n - s) ∧
      (∀ j : Fin s, paddedMultiCellCard T r j.1 = n - r) ∧
      (paddedMultiCellCard T r s = (n - r) * (n - s)) ∧
      (∀ (i : Fin r) (ℓ : Fin k),
        FloorRing.ApproxEq
          (multiRowCount T
            ⟨i.1, lt_min (lt_of_lt_of_le i.2 hr) (Nat.lt_succ_of_le i.2.le)⟩ ℓ : ℚ)
          ((ρ ℓ : ℚ) / n)) ∧
      (∀ (j : Fin s) (ℓ : Fin k),
        FloorRing.ApproxEq
          (multiColCount T
            ⟨j.1, lt_min (lt_of_lt_of_le j.2 hs) (Nat.lt_succ_of_le j.2.le)⟩ ℓ : ℚ)
          ((ρ ℓ : ℚ) / n)) ∧
      (∀ ℓ : Fin k,
        FloorRing.ApproxEq (paddedMultiRowCount T r ℓ : ℚ)
          (((n - r : ℕ) : ℚ) * ((ρ ℓ : ℚ) / n))) ∧
      (∀ ℓ : Fin k,
        FloorRing.ApproxEq (paddedMultiColCount T s ℓ : ℚ)
          (((n - s : ℕ) : ℚ) * ((ρ ℓ : ℚ) / n)))) := (rfl)

@[simp, grind =]
lemma claim1LiteralCond_iff {r s k n : ℕ} {hr : r ≤ n} {hs : s ≤ n} {ρ : Fin k → ℕ}
    {M : Fin r → Fin s → Fin k}
    {T : Fin (min n (r + 1)) → Fin (min n (s + 1)) → Multiset (Fin k)} :
    Claim1LiteralCond n hr hs ρ M T ↔
      MultiExtendsRect (le_min hr (Nat.le_succ r)) (le_min hs (Nat.le_succ s)) M T ∧
      (∀ ℓ : Fin k, multiTotalCount T ℓ = ρ ℓ) ∧
      (∀ i : Fin r, paddedMultiCellCard T i.1 s = n - s) ∧
      (∀ j : Fin s, paddedMultiCellCard T r j.1 = n - r) ∧
      (paddedMultiCellCard T r s = (n - r) * (n - s)) ∧
      (∀ (i : Fin r) (ℓ : Fin k),
        FloorRing.ApproxEq
          (multiRowCount T
            ⟨i.1, lt_min (lt_of_lt_of_le i.2 hr) (Nat.lt_succ_of_le i.2.le)⟩ ℓ : ℚ)
          ((ρ ℓ : ℚ) / n)) ∧
      (∀ (j : Fin s) (ℓ : Fin k),
        FloorRing.ApproxEq
          (multiColCount T
            ⟨j.1, lt_min (lt_of_lt_of_le j.2 hs) (Nat.lt_succ_of_le j.2.le)⟩ ℓ : ℚ)
          ((ρ ℓ : ℚ) / n)) ∧
      (∀ ℓ : Fin k,
        FloorRing.ApproxEq (paddedMultiRowCount T r ℓ : ℚ)
          (((n - r : ℕ) : ℚ) * ((ρ ℓ : ℚ) / n))) ∧
      (∀ ℓ : Fin k,
        FloorRing.ApproxEq (paddedMultiColCount T s ℓ : ℚ)
          (((n - s : ℕ) : ℚ) * ((ρ ℓ : ℚ) / n))) := Iff.rfl

end WeightsAndInvariant

end Papers.arxiv_2606_26335
