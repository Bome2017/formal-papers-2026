module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Arrepol, Mauricio Soto-Gomez,
   Christopher Thraves Caro, "Robinson spaces and their representation in low-dimensional metric
   spaces", arXiv:2602.21023 (v1), https://arxiv.org/abs/2602.21023. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2602_21023/README.md. -/

public import Papers.arxiv_2602_21023.Feasibility

/-!
# Redundant Columns of `Y_S` and Support Reduction for `(LP-S)`

This module formalizes the first part of Section 8 of
`arXiv:2602.21023v1`: Type-1 and Type-2 redundant columns of the kernel matrix
`kernelConstraintMatrix` (`Y_S`), canonical non-redundant column representatives, and support
reduction showing that every feasible `(LP-S)` instance admits a witness supported exclusively on
non-redundant columns.

## Main declarations

- **Redundant columns of `Y_S`**: `RobinsonSpace.IsRedundantColumn`,
  `RobinsonSpace.isRedundantColumn_def`, `RobinsonSpace.isRedundantColumn_iff`,
  `RobinsonSpace.isRedundantColumn_of_leftCenter_eq_left`,
  `RobinsonSpace.isRedundantColumn_of_rightCenter_eq_right`,
  `RobinsonSpace.isRedundantColumn_of_leftCenter_dom`,
  `RobinsonSpace.isRedundantColumn_of_rightCenter_dom`.
- **Canonical non-redundant columns and support reduction**:
  `RobinsonSpace.CanonicalNonRedundant`, `RobinsonSpace.canonicalNonRedundant_def`,
  `RobinsonSpace.canonicalNonRedundant_iff`, `RobinsonSpace.isRedundantColumn_iff_not_canonical`,
  `RobinsonSpace.exists_kernelLPFeasible_supported_on_nonRedundant`.

## Source correspondence

- `sn-article.tex` (`arXiv:2602.21023v1`), Section 8: `IsRedundantColumn` formalizes the Type-1
  (`LC(i, j) = i` for `i < j`, `RC(i, j) = i` for `j < i`) and Type-2 (column dominance)
  structural redundancy conditions (`sn-article.tex:999-1050`), which justify simultaneous
  elimination of all redundant columns in `exists_kernelLPFeasible_supported_on_nonRedundant`
  (`sn-article.tex:1152`) beyond the per-column feasibility remark (`sn-article.tex:978-979`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_21023

namespace RobinsonSpace

open scoped Matrix

private lemma sum_le_single_of_nonpos {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i, f i ≤ 0) (i₀ : ι) : ∑ i, f i ≤ f i₀ := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hsum : ∑ x ∈ Finset.univ.erase i₀, f x ≤ 0 := Finset.sum_nonpos fun i _ ↦ hf i
  linarith

section RedundantColumns

/-- A column `col : NonConsecPair n` of `kernelConstraintMatrix ρ` (`Y_S`) is *redundant* if it is
either Type-1 redundant (`leftCenter ρ i j = i` for `i < j`, or `rightCenter ρ i j = i` for
`j < i`) or Type-2 componentwise dominated by another column of the same orientation and center. -/
@[expose] def IsRedundantColumn {n : ℕ} (ρ : Fin n → Fin n → ℝ) (col : NonConsecPair n) : Prop :=
  (col.1.1 < col.1.2 ∧
    (leftCenter ρ col.1.1 col.1.2 = col.1.1 ∨
      ∃ c : NonConsecPair n, c ≠ col ∧ c.1.1 < c.1.2 ∧
        leftCenter ρ col.1.1 col.1.2 = leftCenter ρ c.1.1 c.1.2 ∧
        c.1.1 ≤ col.1.1 ∧ c.1.2 ≤ col.1.2)) ∨
  (col.1.2 < col.1.1 ∧
    (rightCenter ρ col.1.1 col.1.2 = col.1.1 ∨
      ∃ c : NonConsecPair n, c ≠ col ∧ c.1.2 < c.1.1 ∧
        rightCenter ρ col.1.1 col.1.2 = rightCenter ρ c.1.1 c.1.2 ∧
        col.1.2 ≤ c.1.2 ∧ col.1.1 ≤ c.1.1))

/-- Definitional unfolding of `IsRedundantColumn`. -/
theorem isRedundantColumn_def {n : ℕ} (ρ : Fin n → Fin n → ℝ) (col : NonConsecPair n) :
    IsRedundantColumn ρ col =
      ((col.1.1 < col.1.2 ∧
        (leftCenter ρ col.1.1 col.1.2 = col.1.1 ∨
          ∃ c : NonConsecPair n, c ≠ col ∧ c.1.1 < c.1.2 ∧
            leftCenter ρ col.1.1 col.1.2 = leftCenter ρ c.1.1 c.1.2 ∧
            c.1.1 ≤ col.1.1 ∧ c.1.2 ≤ col.1.2)) ∨
      (col.1.2 < col.1.1 ∧
        (rightCenter ρ col.1.1 col.1.2 = col.1.1 ∨
          ∃ c : NonConsecPair n, c ≠ col ∧ c.1.2 < c.1.1 ∧
            rightCenter ρ col.1.1 col.1.2 = rightCenter ρ c.1.1 c.1.2 ∧
            col.1.2 ≤ c.1.2 ∧ col.1.1 ≤ c.1.1))) :=
  rfl

/-- Logical characterization of `IsRedundantColumn`. -/
@[simp, grind =]
theorem isRedundantColumn_iff {n : ℕ} (ρ : Fin n → Fin n → ℝ) (col : NonConsecPair n) :
    IsRedundantColumn ρ col ↔
      (col.1.1 < col.1.2 ∧
        (leftCenter ρ col.1.1 col.1.2 = col.1.1 ∨
          ∃ c : NonConsecPair n, c ≠ col ∧ c.1.1 < c.1.2 ∧
            leftCenter ρ col.1.1 col.1.2 = leftCenter ρ c.1.1 c.1.2 ∧
            c.1.1 ≤ col.1.1 ∧ c.1.2 ≤ col.1.2)) ∨
      (col.1.2 < col.1.1 ∧
        (rightCenter ρ col.1.1 col.1.2 = col.1.1 ∨
          ∃ c : NonConsecPair n, c ≠ col ∧ c.1.2 < c.1.1 ∧
            rightCenter ρ col.1.1 col.1.2 = rightCenter ρ c.1.1 c.1.2 ∧
            col.1.2 ≤ c.1.2 ∧ col.1.1 ≤ c.1.1)) :=
  Iff.rfl

private lemma kernelCol_nonpos_of_leftCenter_eq {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    (col : NonConsecPair n) (hij : col.1.1 < col.1.2)
    (heq : leftCenter ρ col.1.1 col.1.2 = col.1.1) (r : VarIdx n) :
    kernelConstraintMatrix ρ r col ≤ 0 := by
  rcases r with q | q
  · rw [(kernelConstraintMatrix_apply_lt ρ col hij q).1]
    split_ifs <;> norm_num
  · rw [(kernelConstraintMatrix_apply_lt ρ col hij q).2, heq]
    have hfalse : ¬ (col.1.1.val ≤ q.val ∧ q.val < col.1.1.val) := by omega
    simp [hfalse]

private lemma kernelCol_nonpos_of_rightCenter_eq {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    (col : NonConsecPair n) (hji : col.1.2 < col.1.1)
    (heq : rightCenter ρ col.1.1 col.1.2 = col.1.1) (r : VarIdx n) :
    kernelConstraintMatrix ρ r col ≤ 0 := by
  rcases r with q | q
  · rw [(kernelConstraintMatrix_apply_gt ρ col hji q).1, heq]
    have hfalse : ¬ (col.1.1.val ≤ q.val ∧ q.val < col.1.1.val) := by omega
    simp [hfalse]
  · rw [(kernelConstraintMatrix_apply_gt ρ col hji q).2]
    split_ifs <;> norm_num

/-- **Type-1 Redundancy (Left Center)**: if `i + 1 < j` and `leftCenter ρ i j = i`, then column
`(i, j)` of `Y_S` is redundant. -/
theorem isRedundantColumn_of_leftCenter_eq_left {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    (col : NonConsecPair n) (hij : col.1.1 < col.1.2)
    (heq : leftCenter ρ col.1.1 col.1.2 = col.1.1) :
    IsRedundantColumn ρ col :=
  Or.inl ⟨hij, Or.inl heq⟩

/-- **Type-1 Redundancy (Right Center)**: if `j + 1 < i` and `rightCenter ρ i j = i`, then column
`(i, j)` of `Y_S` is redundant. -/
theorem isRedundantColumn_of_rightCenter_eq_right {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    (col : NonConsecPair n) (hji : col.1.2 < col.1.1)
    (heq : rightCenter ρ col.1.1 col.1.2 = col.1.1) :
    IsRedundantColumn ρ col :=
  Or.inr ⟨hji, Or.inl heq⟩

private lemma kernelCol_le_of_leftCenter_dom {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    {col₁ col₂ : NonConsecPair n} (h1 : col₁.1.1 < col₁.1.2) (h2 : col₂.1.1 < col₂.1.2)
    (hc : leftCenter ρ col₁.1.1 col₁.1.2 = leftCenter ρ col₂.1.1 col₂.1.2)
    (hi : col₂.1.1 ≤ col₁.1.1) (hj : col₂.1.2 ≤ col₁.1.2) (r : VarIdx n) :
    kernelConstraintMatrix ρ r col₁ ≤ kernelConstraintMatrix ρ r col₂ := by
  rcases r with q | q
  · rw [(kernelConstraintMatrix_apply_lt ρ col₁ h1 q).1,
      (kernelConstraintMatrix_apply_lt ρ col₂ h2 q).1, hc]
    have hi_le : col₂.1.1.val ≤ col₁.1.1.val := Fin.le_def.mp hi
    have hj_le : col₂.1.2.val ≤ col₁.1.2.val := Fin.le_def.mp hj
    by_cases hq2 : (leftCenter ρ col₂.1.1 col₂.1.2).val ≤ q.val ∧ q.val < col₂.1.2.val
    · have hq1 : (leftCenter ρ col₂.1.1 col₂.1.2).val ≤ q.val ∧ q.val < col₁.1.2.val :=
        ⟨hq2.1, lt_of_lt_of_le hq2.2 hj_le⟩
      simp [hq1, hq2]
    · simp only [hq2, ↓reduceIte]
      split_ifs <;> norm_num
  · rw [(kernelConstraintMatrix_apply_lt ρ col₁ h1 q).2,
      (kernelConstraintMatrix_apply_lt ρ col₂ h2 q).2, hc]
    have hi_le : col₂.1.1.val ≤ col₁.1.1.val := Fin.le_def.mp hi
    by_cases hq1 : col₁.1.1.val ≤ q.val ∧ q.val < (leftCenter ρ col₂.1.1 col₂.1.2).val
    · have hq2 : col₂.1.1.val ≤ q.val ∧ q.val < (leftCenter ρ col₂.1.1 col₂.1.2).val :=
        ⟨le_trans hi_le hq1.1, hq1.2⟩
      simp [hq1, hq2]
    · simp only [hq1, ↓reduceIte]
      split_ifs <;> norm_num

private lemma kernelCol_le_of_rightCenter_dom {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    {col₁ col₂ : NonConsecPair n} (h1 : col₁.1.2 < col₁.1.1) (h2 : col₂.1.2 < col₂.1.1)
    (hc : rightCenter ρ col₁.1.1 col₁.1.2 = rightCenter ρ col₂.1.1 col₂.1.2)
    (hj : col₁.1.2 ≤ col₂.1.2) (hi : col₁.1.1 ≤ col₂.1.1) (r : VarIdx n) :
    kernelConstraintMatrix ρ r col₁ ≤ kernelConstraintMatrix ρ r col₂ := by
  rcases r with q | q
  · rw [(kernelConstraintMatrix_apply_gt ρ col₁ h1 q).1,
      (kernelConstraintMatrix_apply_gt ρ col₂ h2 q).1, hc]
    have hi_le : col₁.1.1.val ≤ col₂.1.1.val := Fin.le_def.mp hi
    by_cases hq1 : (rightCenter ρ col₂.1.1 col₂.1.2).val ≤ q.val ∧ q.val < col₁.1.1.val
    · have hq2 : (rightCenter ρ col₂.1.1 col₂.1.2).val ≤ q.val ∧ q.val < col₂.1.1.val :=
        ⟨hq1.1, lt_of_lt_of_le hq1.2 hi_le⟩
      simp [hq1, hq2]
    · simp only [hq1, ↓reduceIte]
      split_ifs <;> norm_num
  · rw [(kernelConstraintMatrix_apply_gt ρ col₁ h1 q).2,
      (kernelConstraintMatrix_apply_gt ρ col₂ h2 q).2, hc]
    have hj_le : col₁.1.2.val ≤ col₂.1.2.val := Fin.le_def.mp hj
    by_cases hq2 : col₂.1.2.val ≤ q.val ∧ q.val < (rightCenter ρ col₂.1.1 col₂.1.2).val
    · have hq1 : col₁.1.2.val ≤ q.val ∧ q.val < (rightCenter ρ col₂.1.1 col₂.1.2).val :=
        ⟨le_trans hj_le hq2.1, hq2.2⟩
      simp [hq1, hq2]
    · simp only [hq2, ↓reduceIte]
      split_ifs <;> norm_num

/-- **Type-2 Redundancy (Left Center)**: if `i' ≤ i`, `j' ≤ j`, `(i, j) ≠ (i', j')`, and
`leftCenter ρ i j = leftCenter ρ i' j'`, then column `(i, j)` of `Y_S` is entrywise dominated by
column `(i', j')` and is therefore redundant. -/
theorem isRedundantColumn_of_leftCenter_dom {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    {col₁ col₂ : NonConsecPair n} (hne : col₁ ≠ col₂)
    (h1 : col₁.1.1 < col₁.1.2) (h2 : col₂.1.1 < col₂.1.2)
    (hc : leftCenter ρ col₁.1.1 col₁.1.2 = leftCenter ρ col₂.1.1 col₂.1.2)
    (hi : col₂.1.1 ≤ col₁.1.1) (hj : col₂.1.2 ≤ col₁.1.2) :
    IsRedundantColumn ρ col₁ :=
  Or.inl ⟨h1, Or.inr ⟨col₂, hne.symm, h2, hc, hi, hj⟩⟩

/-- **Type-2 Redundancy (Right Center)**: if `i ≤ i'`, `j ≤ j'`, `(j, i) ≠ (j', i')`, and
`rightCenter ρ j i = rightCenter ρ j' i'`, then column `(j, i)` of `Y_S` is entrywise dominated by
column `(j', i')` and is therefore redundant. -/
theorem isRedundantColumn_of_rightCenter_dom {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    {col₁ col₂ : NonConsecPair n} (hne : col₁ ≠ col₂)
    (h1 : col₁.1.2 < col₁.1.1) (h2 : col₂.1.2 < col₂.1.1)
    (hc : rightCenter ρ col₁.1.1 col₁.1.2 = rightCenter ρ col₂.1.1 col₂.1.2)
    (hj : col₁.1.2 ≤ col₂.1.2) (hi : col₁.1.1 ≤ col₂.1.1) :
    IsRedundantColumn ρ col₁ :=
  Or.inr ⟨h1, Or.inr ⟨col₂, hne.symm, h2, hc, hj, hi⟩⟩

/-- A column `col : NonConsecPair n` is *canonical non-redundant* if it avoids Type-1 redundancy
and is minimal/maximal with respect to Type-2 column dominance in its center class. -/
@[expose] def CanonicalNonRedundant {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    (col : NonConsecPair n) : Prop :=
  (col.1.1 < col.1.2 ∧
    col.1.1 < leftCenter ρ col.1.1 col.1.2 ∧
    ∀ c : NonConsecPair n, c.1.1 < c.1.2 →
      leftCenter ρ c.1.1 c.1.2 = leftCenter ρ col.1.1 col.1.2 →
      c.1.1 ≤ col.1.1 → c.1.2 ≤ col.1.2 → c = col) ∨
  (col.1.2 < col.1.1 ∧
    rightCenter ρ col.1.1 col.1.2 < col.1.1 ∧
    ∀ c : NonConsecPair n, c.1.2 < c.1.1 →
      rightCenter ρ c.1.1 c.1.2 = rightCenter ρ col.1.1 col.1.2 →
      col.1.2 ≤ c.1.2 → col.1.1 ≤ c.1.1 → c = col)

/-- Definitional unfolding of `CanonicalNonRedundant`. -/
theorem canonicalNonRedundant_def {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    (col : NonConsecPair n) :
    CanonicalNonRedundant ρ col =
      ((col.1.1 < col.1.2 ∧
        col.1.1 < leftCenter ρ col.1.1 col.1.2 ∧
        ∀ c : NonConsecPair n, c.1.1 < c.1.2 →
          leftCenter ρ c.1.1 c.1.2 = leftCenter ρ col.1.1 col.1.2 →
          c.1.1 ≤ col.1.1 → c.1.2 ≤ col.1.2 → c = col) ∨
      (col.1.2 < col.1.1 ∧
        rightCenter ρ col.1.1 col.1.2 < col.1.1 ∧
        ∀ c : NonConsecPair n, c.1.2 < c.1.1 →
          rightCenter ρ c.1.1 c.1.2 = rightCenter ρ col.1.1 col.1.2 →
          col.1.2 ≤ c.1.2 → col.1.1 ≤ c.1.1 → c = col)) :=
  rfl

/-- Logical characterization of `CanonicalNonRedundant`. -/
@[simp, grind =]
theorem canonicalNonRedundant_iff {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    (col : NonConsecPair n) :
    CanonicalNonRedundant ρ col ↔
      (col.1.1 < col.1.2 ∧
        col.1.1 < leftCenter ρ col.1.1 col.1.2 ∧
        ∀ c : NonConsecPair n, c.1.1 < c.1.2 →
          leftCenter ρ c.1.1 c.1.2 = leftCenter ρ col.1.1 col.1.2 →
          c.1.1 ≤ col.1.1 → c.1.2 ≤ col.1.2 → c = col) ∨
      (col.1.2 < col.1.1 ∧
        rightCenter ρ col.1.1 col.1.2 < col.1.1 ∧
        ∀ c : NonConsecPair n, c.1.2 < c.1.1 →
          rightCenter ρ c.1.1 c.1.2 = rightCenter ρ col.1.1 col.1.2 →
          col.1.2 ≤ c.1.2 → col.1.1 ≤ c.1.1 → c = col) :=
  Iff.rfl

/-- A column of `Y_S` is redundant if and only if it is not canonical non-redundant. -/
theorem isRedundantColumn_iff_not_canonical {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    (col : NonConsecPair n) :
    IsRedundantColumn ρ col ↔ ¬ CanonicalNonRedundant ρ col := by
  constructor
  · rintro (⟨hij, heq | ⟨c, hcne, hc1, hc2, hc3, hc4⟩⟩ |
      ⟨hji, heq | ⟨c, hcne, hc1, hc2, hc3, hc4⟩⟩) hcanon
    · rcases hcanon with ⟨_, hlt, _⟩ | ⟨hji, _, _⟩
      · exact hlt.ne' heq
      · exact hij.asymm hji
    · rcases hcanon with ⟨_, _, huniq⟩ | ⟨hji, _, _⟩
      · exact hcne (huniq c hc1 hc2.symm hc3 hc4)
      · exact hij.asymm hji
    · rcases hcanon with ⟨hij, _, _⟩ | ⟨_, hlt, _⟩
      · exact hji.asymm hij
      · exact hlt.ne heq
    · rcases hcanon with ⟨hij, _, _⟩ | ⟨_, _, huniq⟩
      · exact hji.asymm hij
      · exact hcne (huniq c hc1 hc2.symm hc3 hc4)
  · intro hnot
    by_cases hij : col.1.1 < col.1.2
    · by_cases hlc : leftCenter ρ col.1.1 col.1.2 = col.1.1
      · exact isRedundantColumn_of_leftCenter_eq_left ρ col hij hlc
      · have hlc_lt : col.1.1 < leftCenter ρ col.1.1 col.1.2 :=
          lt_of_le_of_ne (le_leftCenter ρ col.1.1 col.1.2) (Ne.symm hlc)
        have hex : ∃ c : NonConsecPair n, c.1.1 < c.1.2 ∧
            leftCenter ρ c.1.1 c.1.2 = leftCenter ρ col.1.1 col.1.2 ∧
            c.1.1 ≤ col.1.1 ∧ c.1.2 ≤ col.1.2 ∧ c ≠ col := by
          by_contra hall
          push Not at hall
          exact hnot (Or.inl ⟨hij, hlc_lt, fun c h1 h2 h3 h4 ↦ hall c h1 h2 h3 h4⟩)
        obtain ⟨c, hc1, hc2, hc3, hc4, hcne⟩ := hex
        exact isRedundantColumn_of_leftCenter_dom ρ hcne.symm hij hc1 hc2.symm hc3 hc4
    · have hji : col.1.2 < col.1.1 := by
        have := col.2
        exact Fin.lt_def.mpr (by omega)
      by_cases hrc : rightCenter ρ col.1.1 col.1.2 = col.1.1
      · exact isRedundantColumn_of_rightCenter_eq_right ρ col hji hrc
      · have hrc_lt : rightCenter ρ col.1.1 col.1.2 < col.1.1 :=
          lt_of_le_of_ne (rightCenter_le ρ col.1.1 col.1.2) hrc
        have hex : ∃ c : NonConsecPair n, c.1.2 < c.1.1 ∧
            rightCenter ρ c.1.1 c.1.2 = rightCenter ρ col.1.1 col.1.2 ∧
            col.1.2 ≤ c.1.2 ∧ col.1.1 ≤ c.1.1 ∧ c ≠ col := by
          by_contra hall
          push Not at hall
          exact hnot (Or.inr ⟨hji, hrc_lt, fun c h1 h2 h3 h4 ↦ hall c h1 h2 h3 h4⟩)
        obtain ⟨c, hc1, hc2, hc3, hc4, hcne⟩ := hex
        exact isRedundantColumn_of_rightCenter_dom ρ hcne.symm hji hc1 hc2.symm hc3 hc4

private lemma exists_canonicalColRep_lt {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    (col : NonConsecPair n) (hij : col.1.1 < col.1.2) :
    ∃ rep : NonConsecPair n,
      rep.1.1 < rep.1.2 ∧
      leftCenter ρ rep.1.1 rep.1.2 = leftCenter ρ col.1.1 col.1.2 ∧
      rep.1.1 ≤ col.1.1 ∧
      rep.1.2 ≤ col.1.2 ∧
      (∀ r : VarIdx n, kernelConstraintMatrix ρ r col ≤ kernelConstraintMatrix ρ r rep) ∧
      (∀ c : NonConsecPair n, c.1.1 < c.1.2 →
        leftCenter ρ c.1.1 c.1.2 = leftCenter ρ rep.1.1 rep.1.2 →
        c.1.1 ≤ rep.1.1 → c.1.2 ≤ rep.1.2 → c = rep) := by
  classical
  let S : Finset (NonConsecPair n) := Finset.univ.filter fun c ↦
    c.1.1 < c.1.2 ∧ leftCenter ρ c.1.1 c.1.2 = leftCenter ρ col.1.1 col.1.2 ∧
    c.1.1 ≤ col.1.1 ∧ c.1.2 ≤ col.1.2
  have hne : S.Nonempty :=
    ⟨col, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, rfl, le_rfl, le_rfl⟩⟩
  obtain ⟨rep, hrep_mem, hmin⟩ :=
    Finset.exists_min_image S (fun c : NonConsecPair n ↦ c.1.1.val + c.1.2.val) hne
  obtain ⟨_, hrep_lt, hrep_lc, hrep_i, hrep_j⟩ := Finset.mem_filter.mp hrep_mem
  refine ⟨rep, hrep_lt, hrep_lc, hrep_i, hrep_j,
    kernelCol_le_of_leftCenter_dom ρ hij hrep_lt hrep_lc.symm hrep_i hrep_j, ?_⟩
  intro c hc_lt hc_lc hc_i hc_j
  have hc_mem : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_lt,
    hc_lc.trans hrep_lc, hc_i.trans hrep_i, hc_j.trans hrep_j⟩
  have hle_sum := hmin c hc_mem
  have hci : c.1.1.val ≤ rep.1.1.val := Fin.le_def.mp hc_i
  have hcj : c.1.2.val ≤ rep.1.2.val := Fin.le_def.mp hc_j
  exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private lemma exists_canonicalColRep_gt {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    (col : NonConsecPair n) (hji : col.1.2 < col.1.1) :
    ∃ rep : NonConsecPair n,
      rep.1.2 < rep.1.1 ∧
      rightCenter ρ rep.1.1 rep.1.2 = rightCenter ρ col.1.1 col.1.2 ∧
      col.1.2 ≤ rep.1.2 ∧
      col.1.1 ≤ rep.1.1 ∧
      (∀ r : VarIdx n, kernelConstraintMatrix ρ r col ≤ kernelConstraintMatrix ρ r rep) ∧
      (∀ c : NonConsecPair n, c.1.2 < c.1.1 →
        rightCenter ρ c.1.1 c.1.2 = rightCenter ρ rep.1.1 rep.1.2 →
        rep.1.2 ≤ c.1.2 → rep.1.1 ≤ c.1.1 → c = rep) := by
  classical
  let S : Finset (NonConsecPair n) := Finset.univ.filter fun c ↦
    c.1.2 < c.1.1 ∧ rightCenter ρ c.1.1 c.1.2 = rightCenter ρ col.1.1 col.1.2 ∧
    col.1.2 ≤ c.1.2 ∧ col.1.1 ≤ c.1.1
  have hne : S.Nonempty :=
    ⟨col, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, rfl, le_rfl, le_rfl⟩⟩
  obtain ⟨rep, hrep_mem, hmax⟩ :=
    Finset.exists_max_image S (fun c : NonConsecPair n ↦ c.1.1.val + c.1.2.val) hne
  obtain ⟨_, hrep_gt, hrep_rc, hrep_j, hrep_i⟩ := Finset.mem_filter.mp hrep_mem
  refine ⟨rep, hrep_gt, hrep_rc, hrep_j, hrep_i,
    kernelCol_le_of_rightCenter_dom ρ hji hrep_gt hrep_rc.symm hrep_j hrep_i, ?_⟩
  intro c hc_gt hc_rc hc_j hc_i
  have hc_mem : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_gt,
    hc_rc.trans hrep_rc, hrep_j.trans hc_j, hrep_i.trans hc_i⟩
  have hle_sum := hmax c hc_mem
  have hci : rep.1.1.val ≤ c.1.1.val := Fin.le_def.mp hc_i
  have hcj : rep.1.2.val ≤ c.1.2.val := Fin.le_def.mp hc_j
  exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private noncomputable def canonicalColRep {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    (col : NonConsecPair n) : NonConsecPair n :=
  if hij : col.1.1 < col.1.2 then
    Classical.choose (exists_canonicalColRep_lt ρ col hij)
  else
    Classical.choose (exists_canonicalColRep_gt ρ col (by
      have := col.2
      exact Fin.lt_def.mpr (by omega)))

private lemma canonicalColRep_spec_lt {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    {col : NonConsecPair n} (hij : col.1.1 < col.1.2) :
    let rep := canonicalColRep ρ col
    rep.1.1 < rep.1.2 ∧
    leftCenter ρ rep.1.1 rep.1.2 = leftCenter ρ col.1.1 col.1.2 ∧
    rep.1.1 ≤ col.1.1 ∧
    rep.1.2 ≤ col.1.2 ∧
    (∀ r : VarIdx n, kernelConstraintMatrix ρ r col ≤ kernelConstraintMatrix ρ r rep) ∧
    (∀ c : NonConsecPair n, c.1.1 < c.1.2 →
      leftCenter ρ c.1.1 c.1.2 = leftCenter ρ rep.1.1 rep.1.2 →
      c.1.1 ≤ rep.1.1 → c.1.2 ≤ rep.1.2 → c = rep) := by
  simp only [canonicalColRep, hij, ↓reduceDIte]
  exact Classical.choose_spec (exists_canonicalColRep_lt ρ col hij)

private lemma canonicalColRep_spec_gt {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    {col : NonConsecPair n} (hji : col.1.2 < col.1.1) :
    let rep := canonicalColRep ρ col
    rep.1.2 < rep.1.1 ∧
    rightCenter ρ rep.1.1 rep.1.2 = rightCenter ρ col.1.1 col.1.2 ∧
    col.1.2 ≤ rep.1.2 ∧
    col.1.1 ≤ rep.1.1 ∧
    (∀ r : VarIdx n, kernelConstraintMatrix ρ r col ≤ kernelConstraintMatrix ρ r rep) ∧
    (∀ c : NonConsecPair n, c.1.2 < c.1.1 →
      rightCenter ρ c.1.1 c.1.2 = rightCenter ρ rep.1.1 rep.1.2 →
      rep.1.2 ≤ c.1.2 → rep.1.1 ≤ c.1.1 → c = rep) := by
  have hnot : ¬ (col.1.1 < col.1.2) := hji.not_gt
  simp only [canonicalColRep, hnot, ↓reduceDIte]
  exact Classical.choose_spec (exists_canonicalColRep_gt ρ col hji)

private def IsType1Redundant {n : ℕ} (ρ : Fin n → Fin n → ℝ) (col : NonConsecPair n) : Prop :=
  (col.1.1 < col.1.2 ∧ leftCenter ρ col.1.1 col.1.2 = col.1.1) ∨
  (col.1.2 < col.1.1 ∧ rightCenter ρ col.1.1 col.1.2 = col.1.1)

private lemma exists_kernelLPFeasible_no_type1 {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    (hLP : KernelLPFeasible ρ) :
    ∃ yN₁ : NonConsecPair n → ℝ,
      (∀ col : NonConsecPair n, 0 ≤ yN₁ col) ∧
      yN₁ ≠ 0 ∧
      (∀ r : VarIdx n, 0 ≤ (kernelConstraintMatrix ρ *ᵥ yN₁) r) ∧
      ∀ col : NonConsecPair n, IsType1Redundant ρ col → yN₁ col = 0 := by
  classical
  obtain ⟨yN, hyN_nonneg, hyN_ne, hyN_pos⟩ := (kernelLPFeasible_iff ρ).mp hLP
  let yN₁ : NonConsecPair n → ℝ := fun col ↦
    if IsType1Redundant ρ col then 0 else yN col
  have hyN₁_nonneg : ∀ col, 0 ≤ yN₁ col := fun col ↦ by
    dsimp only [yN₁]
    split_ifs
    · exact le_rfl
    · exact hyN_nonneg col
  have hyN₁_pos : ∀ r : VarIdx n, 0 ≤ (kernelConstraintMatrix ρ *ᵥ yN₁) r := by
    intro r
    have hge : (kernelConstraintMatrix ρ *ᵥ yN) r ≤ (kernelConstraintMatrix ρ *ᵥ yN₁) r := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_le_sum fun col _ ↦ ?_
      dsimp only [yN₁]
      split_ifs with ht1
      · rw [mul_zero]
        refine mul_nonpos_of_nonpos_of_nonneg ?_ (hyN_nonneg col)
        rcases ht1 with ⟨hij, heq⟩ | ⟨hji, heq⟩
        · exact kernelCol_nonpos_of_leftCenter_eq ρ col hij heq r
        · exact kernelCol_nonpos_of_rightCenter_eq ρ col hji heq r
      · exact le_rfl
    exact le_trans (hyN_pos r) hge
  have hyN₁_ne : yN₁ ≠ 0 := by
    intro hzero
    have hall_t1 : ∀ col : NonConsecPair n, ¬ IsType1Redundant ρ col → yN col = 0 := by
      intro col hnot
      have h0 := congrFun hzero col
      dsimp only [yN₁] at h0
      by_cases ht1 : IsType1Redundant ρ col
      · exact absurd ht1 hnot
      · simp only [ht1, ↓reduceIte] at h0
        exact h0
    have hex_pos : ∃ c₀ : NonConsecPair n, 0 < yN c₀ := by
      by_contra hnone
      push Not at hnone
      apply hyN_ne
      ext col
      exact le_antisymm (hnone col) (hyN_nonneg col)
    obtain ⟨c₀, hc₀_pos⟩ := hex_pos
    have hc₀_t1 : IsType1Redundant ρ c₀ := by
      by_contra hnot
      linarith [hall_t1 c₀ hnot]
    rcases hc₀_t1 with ⟨hij, heq⟩ | ⟨hji, heq⟩
    · have hlt1 : c₀.1.1.val + 1 < c₀.1.2.val := by
        rcases c₀.2 with h1 | h2
        · exact h1
        · have := Fin.lt_def.mp hij; omega
      let q₀ : Fin (n - 1) := ⟨c₀.1.1.val, by omega⟩
      have hc₀_entry : kernelConstraintMatrix ρ (.inl q₀) c₀ = -1 := by
        rw [(kernelConstraintMatrix_apply_lt ρ c₀ hij q₀).1, heq]
        have hc : c₀.1.1.val ≤ q₀.val ∧ q₀.val < c₀.1.2.val := by dsimp [q₀]; omega
        simp [hc]
      have hnonpos : ∀ c : NonConsecPair n,
          kernelConstraintMatrix ρ (.inl q₀) c * yN c ≤ 0 := by
        intro c
        by_cases ht1 : IsType1Redundant ρ c
        · refine mul_nonpos_of_nonpos_of_nonneg ?_ (hyN_nonneg c)
          rcases ht1 with ⟨hij', heq'⟩ | ⟨hji', heq'⟩
          · exact kernelCol_nonpos_of_leftCenter_eq ρ c hij' heq' (.inl q₀)
          · exact kernelCol_nonpos_of_rightCenter_eq ρ c hji' heq' (.inl q₀)
        · rw [hall_t1 c ht1, mul_zero]
      have hle_neg := sum_le_single_of_nonpos hnonpos c₀
      have hle_neg' : (kernelConstraintMatrix ρ *ᵥ yN) (.inl q₀) ≤ -1 * yN c₀ := by
        simpa only [Matrix.mulVec, dotProduct, hc₀_entry] using hle_neg
      linarith [hyN_pos (.inl q₀)]
    · have hlt1 : c₀.1.2.val + 1 < c₀.1.1.val := by
        rcases c₀.2 with h1 | h2
        · have := Fin.lt_def.mp hji; omega
        · exact h2
      let q₀ : Fin (n - 1) := ⟨c₀.1.2.val, by omega⟩
      have hc₀_entry : kernelConstraintMatrix ρ (.inr q₀) c₀ = -1 := by
        rw [(kernelConstraintMatrix_apply_gt ρ c₀ hji q₀).2, heq]
        have hc : c₀.1.2.val ≤ q₀.val ∧ q₀.val < c₀.1.1.val := by dsimp [q₀]; omega
        simp [hc]
      have hnonpos : ∀ c : NonConsecPair n,
          kernelConstraintMatrix ρ (.inr q₀) c * yN c ≤ 0 := by
        intro c
        by_cases ht1 : IsType1Redundant ρ c
        · refine mul_nonpos_of_nonpos_of_nonneg ?_ (hyN_nonneg c)
          rcases ht1 with ⟨hij', heq'⟩ | ⟨hji', heq'⟩
          · exact kernelCol_nonpos_of_leftCenter_eq ρ c hij' heq' (.inr q₀)
          · exact kernelCol_nonpos_of_rightCenter_eq ρ c hji' heq' (.inr q₀)
        · rw [hall_t1 c ht1, mul_zero]
      have hle_neg := sum_le_single_of_nonpos hnonpos c₀
      have hle_neg' : (kernelConstraintMatrix ρ *ᵥ yN) (.inr q₀) ≤ -1 * yN c₀ := by
        simpa only [Matrix.mulVec, dotProduct, hc₀_entry] using hle_neg
      linarith [hyN_pos (.inr q₀)]
  refine ⟨yN₁, hyN₁_nonneg, hyN₁_ne, hyN₁_pos, fun col ht1 ↦ ?_⟩
  dsimp only [yN₁]
  split_ifs
  exact rfl

/-- **Support Reduction onto Non-Redundant Columns**: whenever `(LP-S)` (`KernelLPFeasible ρ`) is
feasible, there exists a nonzero nonnegative witness `yN'` satisfying `Y_S *ᵥ yN' ≥ 0` that
vanishes on every redundant column of `Y_S`. -/
theorem exists_kernelLPFeasible_supported_on_nonRedundant {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    (hLP : KernelLPFeasible ρ) :
    ∃ yN' : NonConsecPair n → ℝ,
      (∀ col : NonConsecPair n, 0 ≤ yN' col) ∧
      yN' ≠ 0 ∧
      (∀ r : VarIdx n, 0 ≤ (kernelConstraintMatrix ρ *ᵥ yN') r) ∧
      ∀ col : NonConsecPair n, IsRedundantColumn ρ col → yN' col = 0 := by
  classical
  obtain ⟨yN, hyN_nonneg, hyN_ne, hyN_pos, hyN_t1⟩ :=
    exists_kernelLPFeasible_no_type1 ρ hLP
  let yN' : NonConsecPair n → ℝ := fun c ↦
    ∑ col : NonConsecPair n, if canonicalColRep ρ col = c then yN col else 0
  have hyN'_nonneg : ∀ c, 0 ≤ yN' c := fun c ↦
    Finset.sum_nonneg fun col _ ↦ by
      split_ifs
      · exact hyN_nonneg col
      · exact le_rfl
  have hsum_eq : ∑ c : NonConsecPair n, yN' c = ∑ col : NonConsecPair n, yN col := by
    dsimp only [yN']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    simp
  have hyN'_ne : yN' ≠ 0 := by
    intro hzero
    have hsum0 : ∑ col : NonConsecPair n, yN col = 0 := by
      rw [← hsum_eq]
      simp [hzero]
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun col _ ↦ hyN_nonneg col).mp hsum0
    apply hyN_ne
    ext col
    exact hall0 col (Finset.mem_univ col)
  have hyN'_pos : ∀ r : VarIdx n, 0 ≤ (kernelConstraintMatrix ρ *ᵥ yN') r := by
    intro r
    have hge : (kernelConstraintMatrix ρ *ᵥ yN) r ≤ (kernelConstraintMatrix ρ *ᵥ yN') r := by
      simp only [Matrix.mulVec, dotProduct, yN', Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun col _ ↦ ?_
      have h1 : (∑ c : NonConsecPair n, kernelConstraintMatrix ρ r c *
          (if canonicalColRep ρ col = c then yN col else 0)) =
          kernelConstraintMatrix ρ r (canonicalColRep ρ col) * yN col := by
        have hiff : ∀ c : NonConsecPair n,
            (canonicalColRep ρ col = c) ↔ c = canonicalColRep ρ col := fun _ ↦ eq_comm
        simp [hiff]
      rw [h1]
      by_cases hij : col.1.1 < col.1.2
      · exact mul_le_mul_of_nonneg_right
          ((canonicalColRep_spec_lt ρ hij).2.2.2.2.1 r) (hyN_nonneg col)
      · have hji : col.1.2 < col.1.1 := by
          have := col.2
          exact Fin.lt_def.mpr (by omega)
        exact mul_le_mul_of_nonneg_right
          ((canonicalColRep_spec_gt ρ hji).2.2.2.2.1 r) (hyN_nonneg col)
    exact le_trans (hyN_pos r) hge
  refine ⟨yN', hyN'_nonneg, hyN'_ne, hyN'_pos, fun col hred ↦ ?_⟩
  have hnot_canon : ¬ CanonicalNonRedundant ρ col :=
    (isRedundantColumn_iff_not_canonical ρ col).mp hred
  by_contra hne0
  have hpos_col : 0 < yN' col := lt_of_le_of_ne (hyN'_nonneg col) (Ne.symm hne0)
  have hex : ∃ c₀ : NonConsecPair n, canonicalColRep ρ c₀ = col ∧ 0 < yN c₀ := by
    by_contra hnone
    push Not at hnone
    have hzero_sum : yN' col = 0 := by
      refine Finset.sum_eq_zero fun c₀ _ ↦ ?_
      split_ifs with heq
      · exact le_antisymm (hnone c₀ heq) (hyN_nonneg c₀)
      · rfl
    linarith
  obtain ⟨c₀, hrep_eq, hc₀_pos⟩ := hex
  apply hnot_canon
  by_cases hij₀ : c₀.1.1 < c₀.1.2
  · obtain ⟨hrep_lt, _, _, _, _, huniq⟩ := canonicalColRep_spec_lt ρ hij₀
    rw [hrep_eq] at hrep_lt huniq
    have hnot_t1 : ¬ IsType1Redundant ρ c₀ := fun ht1 ↦ by
      linarith [hyN_t1 c₀ ht1]
    have hc₀_lc_ne : leftCenter ρ c₀.1.1 c₀.1.2 ≠ c₀.1.1 := fun heq ↦
      hnot_t1 (Or.inl ⟨hij₀, heq⟩)
    have hc₀_lc_gt : c₀.1.1 < leftCenter ρ c₀.1.1 c₀.1.2 :=
      lt_of_le_of_ne (le_leftCenter ρ c₀.1.1 c₀.1.2) (Ne.symm hc₀_lc_ne)
    obtain ⟨_, hrep_lc, hrep_i, _, _, _⟩ := canonicalColRep_spec_lt ρ hij₀
    rw [hrep_eq] at hrep_lc hrep_i
    exact Or.inl ⟨hrep_lt, lt_of_le_of_lt hrep_i (hrep_lc ▸ hc₀_lc_gt), huniq⟩
  · have hji₀ : c₀.1.2 < c₀.1.1 := by
      have := c₀.2
      exact Fin.lt_def.mpr (by omega)
    obtain ⟨hrep_gt, hrep_rc, _, hrep_i, _, huniq⟩ := canonicalColRep_spec_gt ρ hji₀
    rw [hrep_eq] at hrep_gt hrep_rc hrep_i huniq
    have hnot_t1 : ¬ IsType1Redundant ρ c₀ := fun ht1 ↦ by
      linarith [hyN_t1 c₀ ht1]
    have hc₀_rc_ne : rightCenter ρ c₀.1.1 c₀.1.2 ≠ c₀.1.1 := fun heq ↦
      hnot_t1 (Or.inr ⟨hji₀, heq⟩)
    have hc₀_rc_lt : rightCenter ρ c₀.1.1 c₀.1.2 < c₀.1.1 :=
      lt_of_le_of_ne (rightCenter_le ρ c₀.1.1 c₀.1.2) hc₀_rc_ne
    exact Or.inr ⟨hrep_gt, lt_of_lt_of_le (hrep_rc ▸ hc₀_rc_lt) hrep_i, huniq⟩

end RedundantColumns

end RobinsonSpace

end Papers.arxiv_2602_21023
