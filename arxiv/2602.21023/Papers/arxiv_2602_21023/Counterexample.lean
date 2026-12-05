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

public import Papers.arxiv_2602_21023.RedundantColumns

/-!
# Six-Element and Seven-Element Strict Robinson Counterexamples (`Theorems 13 and 15`)

This module formalizes two explicit strict Robinson counterexamples from Section 8 of
`arXiv:2602.21023v1`:
1. `RobinsonSpace.sixElementNoTreeDissimilarity` (`Theorem 15`,
   `Fig11` and `Fig12`): the exact `6 × 6` strict Robinson dissimilarity matrix on `Fin 6` from
   `Fig11(a)`, its center matrix `C(S)` from `Fig11(b)`, the characterization of its `6`
   non-redundant columns, the exact `10 × 6` reduced kernel matrix `Y'_S` from `Fig12`, and the
   explicit nonnegative nonzero witness `yN_six` (`y'_N = (1, 1, 1, 0, 1, 0)^T`) satisfying
   `Y_S *ᵥ yN_six = (0, 1, 0, 0, 0, 0, 0, 0, 0, 0)^T`, proving via `Lemma 12` and `Corollary 10`
   that it admits no valid drawing in any caterpillar or real tree.
2. `RobinsonSpace.sevenElementMidpointCounterexample` (`Theorem 13`):
   an explicit `7 × 7` strict Robinson dissimilarity matrix on `Fin 7` satisfying
   `LC(i, j) ≤ (i + j) / 2 ≤ RC(j, i)` for every `i < j`, yet admitting a `7`-column
   nonnegative nonzero vector in `ker(Y_S)` and therefore no valid drawing in any caterpillar
   or real tree.

## Main declarations

- `RobinsonSpace.sixElemTable`, `RobinsonSpace.sixElementNoTreeDissimilarity`,
  `RobinsonSpace.sixElemCenterTable`, `RobinsonSpace.centerMatrix_sixElementNoTreeDissimilarity`,
  `RobinsonSpace.nonRedundantColumn_sixElementNoTreeDissimilarity_iff`,
  `RobinsonSpace.sixElemNonRedundantCol`, `RobinsonSpace.sixElemReducedKernelTable`,
  `RobinsonSpace.kernelConstraintMatrix_sixElementNoTree_nonRedundant`,
  `RobinsonSpace.yN_six`, `RobinsonSpace.kernelConstraintMatrix_mulVec_yN_six`,
  `RobinsonSpace.isStrictRobinson_sixElementNoTreeDissimilarity`,
  `RobinsonSpace.kernelLPFeasible_sixElementNoTreeDissimilarity`,
  `RobinsonSpace.not_admitsCaterpillarValidDrawing_sixElementNoTreeDissimilarity`,
  `RobinsonSpace.not_admitsRealTreeValidDrawing_sixElementNoTreeDissimilarity`,
  `RobinsonSpace.exists_strictRobinson_six_not_admitsRealTreeValidDrawing`,
  `RobinsonSpace.exists_robinson_six_not_admitsRealTreeValidDrawing`.
- `RobinsonSpace.sevenElemMidpointTable`, `RobinsonSpace.sevenElementMidpointCounterexample`,
  `RobinsonSpace.isStrictRobinson_sevenElementMidpointCounterexample`,
  `RobinsonSpace.center_midpoint_sevenElementMidpointCounterexample`,
  `RobinsonSpace.kernelLPFeasible_sevenElementMidpointCounterexample`,
  `RobinsonSpace.not_admitsCaterpillarValidDrawing_sevenElementMidpointCounterexample`,
  `RobinsonSpace.exists_strictRobinson_center_midpoint_not_admitsCaterpillarValidDrawing`.

## Source correspondence

- `sn-article.tex` (`arXiv:2602.21023v1`), Section 8:
  - `Theorem 15`, `Fig11`, and `Fig12`: exact `6 × 6` dissimilarity matrix `S`, center matrix
    `C(S)`, `6` non-redundant columns, `10 × 6` reduced kernel matrix `Y'_S`, and `(LP-S)`
    witness `y'_N = (1, 1, 1, 0, 1, 0)^T` giving `Y'_S y'_N = (0, 1, 0, 0, 0, 0, 0, 0, 0, 0)^T`.
  - `Theorem 13`: `sevenElementMidpointCounterexample` on `Fin 7`
    demonstrates that `LC(i, j) ≤ (i + j) / 2 ≤ RC(j, i)` for all `i < j` allows a nonzero
    nonnegative kernel vector `Y_S *ᵥ y_N = 0` (`sn-article.tex:1138-1140`), so excluding
    `Y_S *ᵥ y_N = 0` is necessary for the conclusion `AdmitsCaterpillarValidDrawing ρ`.
-/

@[expose] public section

namespace Papers.arxiv_2602_21023

namespace RobinsonSpace

open scoped Matrix

/-- Explicit `6 × 6` integer dissimilarity table on `Fin 6` from `Fig11(a)` of
`arXiv:2602.21023v1`, realizing a strict Robinson space without any real-tree valid drawing. -/
def sixElemTable : Fin 6 → Fin 6 → ℕ
  | 0, 0 => 0  | 0, 1 => 9  | 0, 2 => 10 | 0, 3 => 11 | 0, 4 => 13 | 0, 5 => 15
  | 1, 0 => 9  | 1, 1 => 0  | 1, 2 => 5  | 1, 3 => 7  | 1, 4 => 8  | 1, 5 => 14
  | 2, 0 => 10 | 2, 1 => 5  | 2, 2 => 0  | 2, 3 => 2  | 2, 4 => 4  | 2, 5 => 12
  | 3, 0 => 11 | 3, 1 => 7  | 3, 2 => 2  | 3, 3 => 0  | 3, 4 => 3  | 3, 5 => 6
  | 4, 0 => 13 | 4, 1 => 8  | 4, 2 => 4  | 4, 3 => 3  | 4, 4 => 0  | 4, 5 => 1
  | 5, 0 => 15 | 5, 1 => 14 | 5, 2 => 12 | 5, 3 => 6  | 5, 4 => 1  | 5, 5 => 0

/-- The `6 × 6` strict Robinson dissimilarity matrix `S` on `Fin 6` from `Fig11(a)` of
`arXiv:2602.21023v1`, admitting no valid drawing in any caterpillar or real tree. -/
def sixElementNoTreeDissimilarity (i j : Fin 6) : ℝ :=
  (sixElemTable i j : ℝ)

/-- `sixElementNoTreeDissimilarity` is a dissimilarity. -/
theorem isDissimilarity_sixElementNoTreeDissimilarity :
    IsDissimilarity sixElementNoTreeDissimilarity := by
  refine ⟨fun i j ↦ Nat.cast_nonneg _, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · exact congrArg Nat.cast
      ((by revert i j; decide :
        ∀ i j : Fin 6, sixElemTable i j = sixElemTable j i) i j)
  · simp only [sixElementNoTreeDissimilarity, Nat.cast_eq_zero]
    revert i j; decide

/-- `sixElementNoTreeDissimilarity` is a strict dissimilarity. -/
theorem isStrictDissimilarity_sixElementNoTreeDissimilarity :
    IsStrictDissimilarity sixElementNoTreeDissimilarity := by
  refine isStrictDissimilarity_of_lt_pairwise_ne isDissimilarity_sixElementNoTreeDissimilarity
    fun i j u v hij huv hne heq ↦ ?_
  simp only [sixElementNoTreeDissimilarity, Nat.cast_inj] at heq
  exact (by revert i j u v; decide : ∀ i j u v : Fin 6,
    i < j → u < v → (i, j) ≠ (u, v) → sixElemTable i j ≠ sixElemTable u v)
    i j u v hij huv hne heq

/-- `sixElementNoTreeDissimilarity` is Robinson with respect to the natural order `<` on `Fin 6`. -/
theorem isRobinsonWithOrder_sixElementNoTreeDissimilarity :
    IsRobinsonWithOrder sixElementNoTreeDissimilarity (· < ·) := by
  refine ⟨inferInstance, fun x y z hxy hyz ↦ max_le_iff.mpr ⟨?_, ?_⟩⟩
  · simp only [sixElementNoTreeDissimilarity, Nat.cast_le]
    exact (by revert x y z; decide :
      ∀ x y z : Fin 6, x < y → y < z → sixElemTable x y ≤ sixElemTable x z)
      x y z hxy hyz
  · simp only [sixElementNoTreeDissimilarity, Nat.cast_le]
    exact (by revert x y z; decide :
      ∀ x y z : Fin 6, x < y → y < z → sixElemTable y z ≤ sixElemTable x z)
      x y z hxy hyz

/-- `sixElementNoTreeDissimilarity` is a strict Robinson dissimilarity. -/
theorem isStrictRobinson_sixElementNoTreeDissimilarity :
    IsStrictRobinson sixElementNoTreeDissimilarity :=
  ⟨isStrictDissimilarity_sixElementNoTreeDissimilarity, (· < ·),
    isRobinsonWithOrder_sixElementNoTreeDissimilarity⟩

/-- Explicit `6 × 6` center matrix `C(S)` on `Fin 6` from `Fig11(b)` of `arXiv:2602.21023v1`
(in `0`-based indexing). -/
def sixElemCenterTable : Fin 6 → Fin 6 → Fin 6
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0 | 0, 4 => 0 | 0, 5 => 2
  | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 1 | 1, 5 => 2
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 2 | 2, 3 => 2 | 2, 4 => 3 | 2, 5 => 3
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 3 | 3, 3 => 3 | 3, 4 => 3 | 3, 5 => 3
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 4 | 4, 3 => 4 | 4, 4 => 4 | 4, 5 => 4
  | 5, 0 => 3 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 4 | 5, 4 => 5 | 5, 5 => 5

private lemma leftCenter_six_eq_nat (i k : Fin 6) :
    leftCenter sixElementNoTreeDissimilarity i k =
      (insert i ((Finset.Icc i k).filter
        fun j ↦ sixElemTable i j < sixElemTable j k)).max'
        (Finset.insert_nonempty _ _) := by
  classical
  rw [leftCenter_def]
  congr 1
  ext j
  simp [sixElementNoTreeDissimilarity, Nat.cast_lt]

private lemma leftCenter_six_of_lt {i j : Fin 6} (hij : i < j) :
    leftCenter sixElementNoTreeDissimilarity i j = sixElemCenterTable i j := by
  rw [leftCenter_six_eq_nat]
  revert i j hij
  decide

private lemma rightCenter_six_of_gt {i j : Fin 6} (hji : j < i) :
    rightCenter sixElementNoTreeDissimilarity i j = sixElemCenterTable i j := by
  have hsucc := leftCenter_add_one_eq_rightCenter
    isStrictDissimilarity_sixElementNoTreeDissimilarity
    isRobinsonWithOrder_sixElementNoTreeDissimilarity hji
  rw [leftCenter_six_of_lt hji] at hsucc
  refine Fin.ext ?_
  have hdec : ∀ a b : Fin 6, b < a →
      (sixElemCenterTable b a).val + 1 = (sixElemCenterTable a b).val := by decide
  rw [← hsucc]
  exact hdec i j hji

/-- The center matrix `centerMatrix sixElementNoTreeDissimilarity` equals `sixElemCenterTable`
from `Fig11(b)` of `arXiv:2602.21023v1`. -/
theorem centerMatrix_sixElementNoTreeDissimilarity (i j : Fin 6) :
    centerMatrix sixElementNoTreeDissimilarity i j = sixElemCenterTable i j := by
  rw [centerMatrix_apply]
  split_ifs with hij hji
  · exact leftCenter_six_of_lt hij
  · exact rightCenter_six_of_gt hji
  · have heq : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
    subst heq
    fin_cases i <;> rfl

/-- Exact characterization of the non-redundant columns of `Y_S` for
`sixElementNoTreeDissimilarity` (`Fig11(b)`): the `6` highlighted pairs `(0, 5)`, `(2, 4)`,
`(4, 0)`, `(4, 1)`, `(5, 1)`, and `(5, 3)` are non-redundant, and all other `14` non-consecutive
pairs are Type-1 or Type-2 redundant. -/
theorem nonRedundantColumn_sixElementNoTreeDissimilarity_iff (col : NonConsecPair 6) :
    ¬ IsRedundantColumn sixElementNoTreeDissimilarity col ↔
      col.1 = (0, 5) ∨ col.1 = (2, 4) ∨ col.1 = (4, 0) ∨
      col.1 = (4, 1) ∨ col.1 = (5, 1) ∨ col.1 = (5, 3) := by
  have hiff : IsRedundantColumn sixElementNoTreeDissimilarity col ↔
      (col.1.1 < col.1.2 ∧
        (sixElemCenterTable col.1.1 col.1.2 = col.1.1 ∨
          ∃ a b : Fin 6, (a, b) ≠ col.1 ∧ a.val + 1 < b.val ∧
            sixElemCenterTable col.1.1 col.1.2 = sixElemCenterTable a b ∧
            a ≤ col.1.1 ∧ b ≤ col.1.2)) ∨
      (col.1.2 < col.1.1 ∧
        (sixElemCenterTable col.1.1 col.1.2 = col.1.1 ∨
          ∃ a b : Fin 6, (a, b) ≠ col.1 ∧ b.val + 1 < a.val ∧
            sixElemCenterTable col.1.1 col.1.2 = sixElemCenterTable a b ∧
            col.1.2 ≤ b ∧ col.1.1 ≤ a)) := by
    rw [isRedundantColumn_iff]
    constructor
    · rintro (⟨hij, heq | ⟨⟨⟨a, b⟩, hc⟩, hne, hlt, hlc, hi, hj⟩⟩ |
        ⟨hji, heq | ⟨⟨⟨a, b⟩, hc⟩, hne, hgt, hrc, hj, hi⟩⟩)
      · exact Or.inl ⟨hij, Or.inl (by rwa [← leftCenter_six_of_lt hij])⟩
      · dsimp only at hlt hlc hi hj hc
        have hlt' : a.val + 1 < b.val := by
          rcases hc with h1 | h2
          · exact h1
          · have := Fin.lt_def.mp hlt; omega
        exact Or.inl ⟨hij, Or.inr ⟨a, b, fun h ↦ hne (Subtype.ext h), hlt',
          by rwa [← leftCenter_six_of_lt hij, ← leftCenter_six_of_lt hlt], hi, hj⟩⟩
      · exact Or.inr ⟨hji, Or.inl (by rwa [← rightCenter_six_of_gt hji])⟩
      · dsimp only at hgt hrc hj hi hc
        have hgt' : b.val + 1 < a.val := by
          rcases hc with h1 | h2
          · have := Fin.lt_def.mp hgt; omega
          · exact h2
        exact Or.inr ⟨hji, Or.inr ⟨a, b, fun h ↦ hne (Subtype.ext h), hgt',
          by rwa [← rightCenter_six_of_gt hji, ← rightCenter_six_of_gt hgt], hj, hi⟩⟩
    · rintro (⟨hij, heq | ⟨a, b, hne, hlt, hlc, hi, hj⟩⟩ |
        ⟨hji, heq | ⟨a, b, hne, hgt, hrc, hj, hi⟩⟩)
      · exact Or.inl ⟨hij, Or.inl (by rwa [leftCenter_six_of_lt hij])⟩
      · have hlt' : a < b := Fin.lt_def.mpr (by omega)
        exact Or.inl ⟨hij, Or.inr ⟨⟨(a, b), Or.inl hlt⟩, fun h ↦ hne (congrArg Subtype.val h),
          hlt', by rwa [leftCenter_six_of_lt hij, leftCenter_six_of_lt hlt'], hi, hj⟩⟩
      · exact Or.inr ⟨hji, Or.inl (by rwa [rightCenter_six_of_gt hji])⟩
      · have hgt' : b < a := Fin.lt_def.mpr (by omega)
        exact Or.inr ⟨hji, Or.inr ⟨⟨(a, b), Or.inr hgt⟩, fun h ↦ hne (congrArg Subtype.val h),
          hgt', by rwa [rightCenter_six_of_gt hji, rightCenter_six_of_gt hgt'], hj, hi⟩⟩
  have hdec : ∀ i j : Fin 6, (i.val + 1 < j.val ∨ j.val + 1 < i.val) →
      ((¬ ((i < j ∧
          (sixElemCenterTable i j = i ∨
            ∃ a b : Fin 6, (a, b) ≠ (i, j) ∧ a.val + 1 < b.val ∧
              sixElemCenterTable i j = sixElemCenterTable a b ∧
              a ≤ i ∧ b ≤ j)) ∨
        (j < i ∧
          (sixElemCenterTable i j = i ∨
            ∃ a b : Fin 6, (a, b) ≠ (i, j) ∧ b.val + 1 < a.val ∧
              sixElemCenterTable i j = sixElemCenterTable a b ∧
              j ≤ b ∧ i ≤ a)))) ↔
      ((i, j) = (0, 5) ∨ (i, j) = (2, 4) ∨ (i, j) = (4, 0) ∨
       (i, j) = (4, 1) ∨ (i, j) = (5, 1) ∨ (i, j) = (5, 3))) := by
    decide
  rw [hiff]
  exact hdec col.1.1 col.1.2 col.2

/-- The `6` non-redundant columns of `Y_S` for `sixElementNoTreeDissimilarity` (`Fig11(b)` and
`Fig12`, corresponding in `1`-based indexing to
`y_{16}, y_{35}, y_{51}, y_{52}, y_{62}, y_{64}`). -/
def sixElemNonRedundantCol : Fin 6 → NonConsecPair 6
  | 0 => ⟨(0, 5), by decide⟩
  | 1 => ⟨(2, 4), by decide⟩
  | 2 => ⟨(4, 0), by decide⟩
  | 3 => ⟨(4, 1), by decide⟩
  | 4 => ⟨(5, 1), by decide⟩
  | 5 => ⟨(5, 3), by decide⟩

/-- Explicit `10 × 6` integer matrix `Y'_S` from `Fig12` of `arXiv:2602.21023v1` (rows indexed by
`VarIdx 6`, i.e., `h_2, …, h_6` and `l_2, …, l_6`; columns indexed by `sixElemNonRedundantCol`). -/
def sixElemReducedKernelTable : VarIdx 6 → Fin 6 → ℤ
  | .inl 0, 0 =>  0 | .inl 0, 1 =>  0 | .inl 0, 2 =>  0
  | .inl 0, 3 =>  0 | .inl 0, 4 =>  0 | .inl 0, 5 =>  0
  | .inl 1, 0 =>  0 | .inl 1, 1 =>  0 | .inl 1, 2 =>  1
  | .inl 1, 3 =>  0 | .inl 1, 4 =>  0 | .inl 1, 5 =>  0
  | .inl 2, 0 => -1 | .inl 2, 1 =>  0 | .inl 2, 2 =>  1
  | .inl 2, 3 =>  1 | .inl 2, 4 =>  0 | .inl 2, 5 =>  0
  | .inl 3, 0 => -1 | .inl 3, 1 => -1 | .inl 3, 2 =>  1
  | .inl 3, 3 =>  1 | .inl 3, 4 =>  1 | .inl 3, 5 =>  0
  | .inl 4, 0 => -1 | .inl 4, 1 =>  0 | .inl 4, 2 =>  0
  | .inl 4, 3 =>  0 | .inl 4, 4 =>  1 | .inl 4, 5 =>  1
  | .inr 0, 0 =>  1 | .inr 0, 1 =>  0 | .inr 0, 2 => -1
  | .inr 0, 3 =>  0 | .inr 0, 4 =>  0 | .inr 0, 5 =>  0
  | .inr 1, 0 =>  1 | .inr 1, 1 =>  0 | .inr 1, 2 =>  0
  | .inr 1, 3 => -1 | .inr 1, 4 => -1 | .inr 1, 5 =>  0
  | .inr 2, 0 =>  0 | .inr 2, 1 =>  1 | .inr 2, 2 =>  0
  | .inr 2, 3 =>  0 | .inr 2, 4 => -1 | .inr 2, 5 =>  0
  | .inr 3, 0 =>  0 | .inr 3, 1 =>  0 | .inr 3, 2 =>  0
  | .inr 3, 3 =>  0 | .inr 3, 4 =>  0 | .inr 3, 5 => -1
  | .inr 4, 0 =>  0 | .inr 4, 1 =>  0 | .inr 4, 2 =>  0
  | .inr 4, 3 =>  0 | .inr 4, 4 =>  0 | .inr 4, 5 =>  0

/-- Every entry of the `6`-column non-redundant submatrix of
`kernelConstraintMatrix sixElementNoTreeDissimilarity` matches `Y'_S` in `Fig12` of
`arXiv:2602.21023v1`. -/
theorem kernelConstraintMatrix_sixElementNoTree_nonRedundant
    (row : VarIdx 6) (j : Fin 6) :
    kernelConstraintMatrix sixElementNoTreeDissimilarity row (sixElemNonRedundantCol j) =
      (sixElemReducedKernelTable row j : ℝ) := by
  fin_cases j <;> rcases row with q | q
  · rw [(kernelConstraintMatrix_apply_lt _ _ (by decide) q).1,
      leftCenter_six_of_lt (by decide)]
    fin_cases q <;> simp [sixElemNonRedundantCol, sixElemCenterTable, sixElemReducedKernelTable]
  · rw [(kernelConstraintMatrix_apply_lt _ _ (by decide) q).2,
      leftCenter_six_of_lt (by decide)]
    fin_cases q <;> simp [sixElemNonRedundantCol, sixElemCenterTable, sixElemReducedKernelTable]
  · rw [(kernelConstraintMatrix_apply_lt _ _ (by decide) q).1,
      leftCenter_six_of_lt (by decide)]
    fin_cases q <;> simp [sixElemNonRedundantCol, sixElemCenterTable, sixElemReducedKernelTable]
  · rw [(kernelConstraintMatrix_apply_lt _ _ (by decide) q).2,
      leftCenter_six_of_lt (by decide)]
    fin_cases q <;> simp [sixElemNonRedundantCol, sixElemCenterTable, sixElemReducedKernelTable]
  · rw [(kernelConstraintMatrix_apply_gt _ _ (by decide) q).1,
      rightCenter_six_of_gt (by decide)]
    fin_cases q <;> simp [sixElemNonRedundantCol, sixElemCenterTable, sixElemReducedKernelTable]
  · rw [(kernelConstraintMatrix_apply_gt _ _ (by decide) q).2,
      rightCenter_six_of_gt (by decide)]
    fin_cases q <;> simp [sixElemNonRedundantCol, sixElemCenterTable, sixElemReducedKernelTable]
  · rw [(kernelConstraintMatrix_apply_gt _ _ (by decide) q).1,
      rightCenter_six_of_gt (by decide)]
    fin_cases q <;> simp [sixElemNonRedundantCol, sixElemCenterTable, sixElemReducedKernelTable]
  · rw [(kernelConstraintMatrix_apply_gt _ _ (by decide) q).2,
      rightCenter_six_of_gt (by decide)]
    fin_cases q <;> simp [sixElemNonRedundantCol, sixElemCenterTable, sixElemReducedKernelTable]
  · rw [(kernelConstraintMatrix_apply_gt _ _ (by decide) q).1,
      rightCenter_six_of_gt (by decide)]
    fin_cases q <;> simp [sixElemNonRedundantCol, sixElemCenterTable, sixElemReducedKernelTable]
  · rw [(kernelConstraintMatrix_apply_gt _ _ (by decide) q).2,
      rightCenter_six_of_gt (by decide)]
    fin_cases q <;> simp [sixElemNonRedundantCol, sixElemCenterTable, sixElemReducedKernelTable]
  · rw [(kernelConstraintMatrix_apply_gt _ _ (by decide) q).1,
      rightCenter_six_of_gt (by decide)]
    fin_cases q <;> simp [sixElemNonRedundantCol, sixElemCenterTable, sixElemReducedKernelTable]
  · rw [(kernelConstraintMatrix_apply_gt _ _ (by decide) q).2,
      rightCenter_six_of_gt (by decide)]
    fin_cases q <;> simp [sixElemNonRedundantCol, sixElemCenterTable, sixElemReducedKernelTable]

/-- Nonnegative nonzero `(LP-S)` witness vector `y'_N = (1, 1, 1, 0, 1, 0)^T` from `Fig12` of
`arXiv:2602.21023v1` (supported on `(0, 5)`, `(2, 4)`, `(4, 0)`, and `(5, 1)`). -/
def yN_six (col : NonConsecPair 6) : ℝ :=
  if col.1 = (0, 5) ∨ col.1 = (2, 4) ∨ col.1 = (4, 0) ∨ col.1 = (5, 1) then 1 else 0

private lemma yN_six_nonneg (col : NonConsecPair 6) : 0 ≤ yN_six col := by
  dsimp [yN_six]; split_ifs <;> norm_num

private lemma yN_six_ne_zero : yN_six ≠ 0 := by
  intro h
  let c05 : NonConsecPair 6 := ⟨(0, 5), by decide⟩
  have hv := congrFun h c05
  simp [yN_six, c05] at hv

/-- Exact kernel-matrix image of `yN_six` (`Fig12` of `arXiv:2602.21023v1`):
`Y_S *ᵥ yN_six = (0, 1, 0, 0, 0, 0, 0, 0, 0, 0)^T = Pi.single (.inl 1) 1`. -/
theorem kernelConstraintMatrix_mulVec_yN_six :
    kernelConstraintMatrix sixElementNoTreeDissimilarity *ᵥ yN_six =
      Pi.single (.inl ⟨1, by decide⟩) 1 := by
  ext row
  simp only [Matrix.mulVec, dotProduct]
  let c05 : NonConsecPair 6 := sixElemNonRedundantCol 0
  let c24 : NonConsecPair 6 := sixElemNonRedundantCol 1
  let c40 : NonConsecPair 6 := sixElemNonRedundantCol 2
  let c51 : NonConsecPair 6 := sixElemNonRedundantCol 4
  have hsupp : ∀ col : NonConsecPair 6,
      col ≠ c05 → col ≠ c24 → col ≠ c40 → col ≠ c51 →
      kernelConstraintMatrix sixElementNoTreeDissimilarity row col * yN_six col = 0 := by
    intro col h1 h2 h3 h4
    have h0 : yN_six col = 0 := by
      dsimp [yN_six]
      refine ite_eq_right_iff.mpr fun h ↦ ?_
      rcases h with he | he | he | he
      · exact False.elim (h1 (Subtype.ext he))
      · exact False.elim (h2 (Subtype.ext he))
      · exact False.elim (h3 (Subtype.ext he))
      · exact False.elim (h4 (Subtype.ext he))
    rw [h0, mul_zero]
  have hy05 : yN_six c05 = 1 := by simp [yN_six, c05, sixElemNonRedundantCol]
  have hy24 : yN_six c24 = 1 := by simp [yN_six, c24, sixElemNonRedundantCol]
  have hy40 : yN_six c40 = 1 := by simp [yN_six, c40, sixElemNonRedundantCol]
  have hy51 : yN_six c51 = 1 := by simp [yN_six, c51, sixElemNonRedundantCol]
  have hsum : (∑ col : NonConsecPair 6,
      kernelConstraintMatrix sixElementNoTreeDissimilarity row col * yN_six col) =
      kernelConstraintMatrix sixElementNoTreeDissimilarity row c05 +
      kernelConstraintMatrix sixElementNoTreeDissimilarity row c24 +
      kernelConstraintMatrix sixElementNoTreeDissimilarity row c40 +
      kernelConstraintMatrix sixElementNoTreeDissimilarity row c51 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c05)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ c24⟩)]
    rw [← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ c40⟩⟩)]
    rw [← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ c51⟩⟩⟩)]
    have hrest : (∑ col ∈ (((Finset.univ.erase c05).erase c24).erase c40).erase c51,
        kernelConstraintMatrix sixElementNoTreeDissimilarity row col * yN_six col) = 0 := by
      refine Finset.sum_eq_zero fun col hmem ↦ ?_
      simp only [Finset.mem_erase] at hmem
      exact hsupp col hmem.2.2.2.1 hmem.2.2.1 hmem.2.1 hmem.1
    rw [hrest, hy05, hy24, hy40, hy51]
    ring
  rw [hsum]
  dsimp only [c05, c24, c40, c51]
  rw [kernelConstraintMatrix_sixElementNoTree_nonRedundant row 0,
    kernelConstraintMatrix_sixElementNoTree_nonRedundant row 1,
    kernelConstraintMatrix_sixElementNoTree_nonRedundant row 2,
    kernelConstraintMatrix_sixElementNoTree_nonRedundant row 4]
  rcases row with q | q <;> fin_cases q <;> simp [sixElemReducedKernelTable]

/-- The reduced `(LP-S)` kernel system for `sixElementNoTreeDissimilarity` is feasible. -/
theorem kernelLPFeasible_sixElementNoTreeDissimilarity :
    KernelLPFeasible sixElementNoTreeDissimilarity := by
  refine ⟨yN_six, yN_six_nonneg, yN_six_ne_zero, fun row ↦ ?_⟩
  rw [kernelConstraintMatrix_mulVec_yN_six, Pi.single_apply]
  split_ifs <;> norm_num

/-- `sixElementNoTreeDissimilarity` admits no valid drawing in any caterpillar. -/
theorem not_admitsCaterpillarValidDrawing_sixElementNoTreeDissimilarity :
    ¬ AdmitsCaterpillarValidDrawing sixElementNoTreeDissimilarity := by
  rw [admitsCaterpillarValidDrawing_iff_not_kernelLPFeasible
    isStrictDissimilarity_sixElementNoTreeDissimilarity
    isRobinsonWithOrder_sixElementNoTreeDissimilarity, not_not]
  exact kernelLPFeasible_sixElementNoTreeDissimilarity

/-- `sixElementNoTreeDissimilarity` admits no valid drawing in any real tree. -/
theorem not_admitsRealTreeValidDrawing_sixElementNoTreeDissimilarity :
    ¬ AdmitsRealTreeValidDrawing sixElementNoTreeDissimilarity := by
  rw [← admitsCaterpillarValidDrawing_iff_admitsRealTreeValidDrawing
    isStrictRobinson_sixElementNoTreeDissimilarity]
  exact not_admitsCaterpillarValidDrawing_sixElementNoTreeDissimilarity

/-- **Existence of a `6`-Element Strict Robinson Counterexample**: there exists a
strict Robinson dissimilarity on `Fin 6` that admits no valid drawing in any real tree. -/
theorem exists_strictRobinson_six_not_admitsRealTreeValidDrawing :
    ∃ ρ : Fin 6 → Fin 6 → ℝ, IsStrictRobinson ρ ∧ ¬ AdmitsRealTreeValidDrawing ρ :=
  ⟨sixElementNoTreeDissimilarity, isStrictRobinson_sixElementNoTreeDissimilarity,
    not_admitsRealTreeValidDrawing_sixElementNoTreeDissimilarity⟩

/-- **Existence of a `6`-Element Robinson Counterexample**: there exists a
Robinson dissimilarity on `Fin 6` that admits no valid drawing in any real tree. -/
theorem exists_robinson_six_not_admitsRealTreeValidDrawing :
    ∃ ρ : Fin 6 → Fin 6 → ℝ, IsRobinson ρ ∧ ¬ AdmitsRealTreeValidDrawing ρ :=
  ⟨sixElementNoTreeDissimilarity,
    isStrictRobinson_sixElementNoTreeDissimilarity.isRobinson,
    not_admitsRealTreeValidDrawing_sixElementNoTreeDissimilarity⟩

/-! ### 2. Seven-Element Midpoint Counterexample (`Theorem 13`) -/

/-- Explicit `7 × 7` integer dissimilarity table on `Fin 7` realizing a strict Robinson space
that satisfies `LC(i, j) ≤ (i + j) / 2 ≤ RC(j, i)` for every `i < j` yet admits a `7`-column
nonnegative nonzero kernel vector in `ker(Y_S)`. -/
def sevenElemMidpointTable : Fin 7 → Fin 7 → ℕ
  | 0, 0 => 0  | 0, 1 => 3  | 0, 2 => 11 | 0, 3 => 13 | 0, 4 => 16 | 0, 5 => 19 | 0, 6 => 21
  | 1, 0 => 3  | 1, 1 => 0  | 1, 2 => 1  | 1, 3 => 9  | 1, 4 => 12 | 1, 5 => 17 | 1, 6 => 20
  | 2, 0 => 11 | 2, 1 => 1  | 2, 2 => 0  | 2, 3 => 2  | 2, 4 => 10 | 2, 5 => 14 | 2, 6 => 18
  | 3, 0 => 13 | 3, 1 => 9  | 3, 2 => 2  | 3, 3 => 0  | 3, 4 => 4  | 3, 5 => 7  | 3, 6 => 15
  | 4, 0 => 16 | 4, 1 => 12 | 4, 2 => 10 | 4, 3 => 4  | 4, 4 => 0  | 4, 5 => 5  | 4, 6 => 8
  | 5, 0 => 19 | 5, 1 => 17 | 5, 2 => 14 | 5, 3 => 7  | 5, 4 => 5  | 5, 5 => 0  | 5, 6 => 6
  | 6, 0 => 21 | 6, 1 => 20 | 6, 2 => 18 | 6, 3 => 15 | 6, 4 => 8  | 6, 5 => 6  | 6, 6 => 0

/-- Real-valued strict Robinson dissimilarity on `Fin 7` induced by `sevenElemMidpointTable`. -/
def sevenElementMidpointCounterexample (i j : Fin 7) : ℝ :=
  (sevenElemMidpointTable i j : ℝ)

/-- `sevenElementMidpointCounterexample` is a dissimilarity. -/
theorem isDissimilarity_sevenElementMidpointCounterexample :
    IsDissimilarity sevenElementMidpointCounterexample := by
  refine ⟨fun i j ↦ Nat.cast_nonneg _, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · exact congrArg Nat.cast
      ((by revert i j; decide :
        ∀ i j : Fin 7, sevenElemMidpointTable i j = sevenElemMidpointTable j i) i j)
  · simp only [sevenElementMidpointCounterexample, Nat.cast_eq_zero]
    revert i j; decide

/-- `sevenElementMidpointCounterexample` is a strict dissimilarity. -/
theorem isStrictDissimilarity_sevenElementMidpointCounterexample :
    IsStrictDissimilarity sevenElementMidpointCounterexample := by
  refine isStrictDissimilarity_of_lt_pairwise_ne isDissimilarity_sevenElementMidpointCounterexample
    fun a b c d hab hcd hne heq ↦ ?_
  simp only [sevenElementMidpointCounterexample, Nat.cast_inj] at heq
  exact (by revert a b c d; decide : ∀ a b c d : Fin 7,
    a < b → c < d → (a, b) ≠ (c, d) → sevenElemMidpointTable a b ≠ sevenElemMidpointTable c d)
    a b c d hab hcd hne heq

/-- `sevenElementMidpointCounterexample` is Robinson with respect to `(· < ·)` on `Fin 7`. -/
theorem isRobinsonWithOrder_sevenElementMidpointCounterexample :
    IsRobinsonWithOrder sevenElementMidpointCounterexample (· < ·) := by
  refine ⟨inferInstance, fun x y z hxy hyz ↦ max_le_iff.mpr ⟨?_, ?_⟩⟩
  · simp only [sevenElementMidpointCounterexample, Nat.cast_le]
    exact (by revert x y z; decide :
      ∀ x y z : Fin 7, x < y → y < z → sevenElemMidpointTable x y ≤ sevenElemMidpointTable x z)
      x y z hxy hyz
  · simp only [sevenElementMidpointCounterexample, Nat.cast_le]
    exact (by revert x y z; decide :
      ∀ x y z : Fin 7, x < y → y < z → sevenElemMidpointTable y z ≤ sevenElemMidpointTable x z)
      x y z hxy hyz

/-- `sevenElementMidpointCounterexample` is a strict Robinson dissimilarity. -/
theorem isStrictRobinson_sevenElementMidpointCounterexample :
    IsStrictRobinson sevenElementMidpointCounterexample :=
  ⟨isStrictDissimilarity_sevenElementMidpointCounterexample, (· < ·),
    isRobinsonWithOrder_sevenElementMidpointCounterexample⟩

private lemma leftCenter_seven_eq_nat (i k : Fin 7) :
    leftCenter sevenElementMidpointCounterexample i k =
      (insert i ((Finset.Icc i k).filter
        fun j ↦ sevenElemMidpointTable i j < sevenElemMidpointTable j k)).max'
        (Finset.insert_nonempty _ _) := by
  classical
  rw [leftCenter_def]
  congr 1
  ext j
  simp [sevenElementMidpointCounterexample, Nat.cast_lt]

private lemma leftCenter_seven_04 :
    leftCenter sevenElementMidpointCounterexample 0 4 = 1 := by
  rw [leftCenter_seven_eq_nat]; decide

private lemma leftCenter_seven_06 :
    leftCenter sevenElementMidpointCounterexample 0 6 = 3 := by
  rw [leftCenter_seven_eq_nat]; decide

private lemma leftCenter_seven_13 :
    leftCenter sevenElementMidpointCounterexample 1 3 = 2 := by
  rw [leftCenter_seven_eq_nat]; decide

private lemma leftCenter_seven_15 :
    leftCenter sevenElementMidpointCounterexample 1 5 = 2 := by
  rw [leftCenter_seven_eq_nat]; decide

private lemma leftCenter_seven_24 :
    leftCenter sevenElementMidpointCounterexample 2 4 = 3 := by
  rw [leftCenter_seven_eq_nat]; decide

private lemma leftCenter_seven_26 :
    leftCenter sevenElementMidpointCounterexample 2 6 = 3 := by
  rw [leftCenter_seven_eq_nat]; decide

private lemma leftCenter_seven_35 :
    leftCenter sevenElementMidpointCounterexample 3 5 = 4 := by
  rw [leftCenter_seven_eq_nat]; decide

private lemma rightCenter_seven_40 :
    rightCenter sevenElementMidpointCounterexample 4 0 = 2 := Fin.ext <| by
  rw [← leftCenter_add_one_eq_rightCenter
    isStrictDissimilarity_sevenElementMidpointCounterexample
    isRobinsonWithOrder_sevenElementMidpointCounterexample (by decide : (0 : Fin 7) < 4),
    leftCenter_seven_04]; rfl

private lemma rightCenter_seven_51 :
    rightCenter sevenElementMidpointCounterexample 5 1 = 3 := Fin.ext <| by
  rw [← leftCenter_add_one_eq_rightCenter
    isStrictDissimilarity_sevenElementMidpointCounterexample
    isRobinsonWithOrder_sevenElementMidpointCounterexample (by decide : (1 : Fin 7) < 5),
    leftCenter_seven_15]; rfl

private lemma rightCenter_seven_62 :
    rightCenter sevenElementMidpointCounterexample 6 2 = 4 := Fin.ext <| by
  rw [← leftCenter_add_one_eq_rightCenter
    isStrictDissimilarity_sevenElementMidpointCounterexample
    isRobinsonWithOrder_sevenElementMidpointCounterexample (by decide : (2 : Fin 7) < 6),
    leftCenter_seven_26]; rfl

/-- `sevenElementMidpointCounterexample` satisfies the center-midpoint inequality
`LC(i, j) ≤ (i + j) / 2 ≤ RC(j, i)` for every `i < j`. -/
theorem center_midpoint_sevenElementMidpointCounterexample :
    ∀ ⦃i j : Fin 7⦄, i < j →
      ((leftCenter sevenElementMidpointCounterexample i j).val : ℝ) ≤
        ((i.val : ℝ) + (j.val : ℝ)) / 2 ∧
      ((i.val : ℝ) + (j.val : ℝ)) / 2 ≤
        ((rightCenter sevenElementMidpointCounterexample j i).val : ℝ) := by
  intro i j hij
  rw [← leftCenter_add_one_eq_rightCenter
    isStrictDissimilarity_sevenElementMidpointCounterexample
    isRobinsonWithOrder_sevenElementMidpointCounterexample hij, leftCenter_seven_eq_nat]
  have hnat : ∀ a b : Fin 7, a < b →
      let c := (insert a ((Finset.Icc a b).filter
        fun k ↦ sevenElemMidpointTable a k < sevenElemMidpointTable k b)).max'
        (Finset.insert_nonempty _ _)
      2 * c.val ≤ a.val + b.val ∧ a.val + b.val ≤ 2 * (c.val + 1) := by
    decide
  obtain ⟨h1, h2⟩ := hnat i j hij
  have h1r : (2 : ℝ) * (((insert i ((Finset.Icc i j).filter
      fun k ↦ sevenElemMidpointTable i k < sevenElemMidpointTable k j)).max'
      (Finset.insert_nonempty _ _)).val : ℝ) ≤ (i.val : ℝ) + (j.val : ℝ) := by
    exact_mod_cast h1
  have h2r : (i.val : ℝ) + (j.val : ℝ) ≤ (2 : ℝ) * ((((insert i ((Finset.Icc i j).filter
      fun k ↦ sevenElemMidpointTable i k < sevenElemMidpointTable k j)).max'
      (Finset.insert_nonempty _ _)).val + 1 : ℕ) : ℝ) := by
    exact_mod_cast h2
  exact ⟨by linarith, by linarith⟩

private def yN_seven (col : NonConsecPair 7) : ℝ :=
  if col.1 = (4, 0) ∨ col.1 = (0, 6) ∨ col.1 = (1, 3) ∨
     col.1 = (5, 1) ∨ col.1 = (2, 4) ∨ col.1 = (6, 2) ∨ col.1 = (3, 5) then 1 else 0

private lemma yN_seven_nonneg (col : NonConsecPair 7) : 0 ≤ yN_seven col := by
  dsimp [yN_seven]; split_ifs <;> norm_num

private lemma yN_seven_ne_zero : yN_seven ≠ 0 := by
  intro h
  let c06 : NonConsecPair 7 := ⟨(0, 6), by decide⟩
  have hv := congrFun h c06
  simp [yN_seven, c06] at hv

private lemma kernel_mulVec_yN_seven_eq_zero (row : VarIdx 7) :
    (kernelConstraintMatrix sevenElementMidpointCounterexample *ᵥ yN_seven) row = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  let c40 : NonConsecPair 7 := ⟨(4, 0), by decide⟩
  let c06 : NonConsecPair 7 := ⟨(0, 6), by decide⟩
  let c13 : NonConsecPair 7 := ⟨(1, 3), by decide⟩
  let c51 : NonConsecPair 7 := ⟨(5, 1), by decide⟩
  let c24 : NonConsecPair 7 := ⟨(2, 4), by decide⟩
  let c62 : NonConsecPair 7 := ⟨(6, 2), by decide⟩
  let c35 : NonConsecPair 7 := ⟨(3, 5), by decide⟩
  have hsupp : ∀ col : NonConsecPair 7,
      col ≠ c40 → col ≠ c06 → col ≠ c13 → col ≠ c51 → col ≠ c24 → col ≠ c62 → col ≠ c35 →
      kernelConstraintMatrix sevenElementMidpointCounterexample row col * yN_seven col = 0 := by
    intro col h1 h2 h3 h4 h5 h6 h7
    have h0 : yN_seven col = 0 := by
      dsimp [yN_seven]
      refine ite_eq_right_iff.mpr fun h ↦ ?_
      rcases h with he | he | he | he | he | he | he
      · exact False.elim (h1 (Subtype.ext he))
      · exact False.elim (h2 (Subtype.ext he))
      · exact False.elim (h3 (Subtype.ext he))
      · exact False.elim (h4 (Subtype.ext he))
      · exact False.elim (h5 (Subtype.ext he))
      · exact False.elim (h6 (Subtype.ext he))
      · exact False.elim (h7 (Subtype.ext he))
    rw [h0, mul_zero]
  have hy40 : yN_seven c40 = 1 := by simp [yN_seven, c40]
  have hy06 : yN_seven c06 = 1 := by simp [yN_seven, c06]
  have hy13 : yN_seven c13 = 1 := by simp [yN_seven, c13]
  have hy51 : yN_seven c51 = 1 := by simp [yN_seven, c51]
  have hy24 : yN_seven c24 = 1 := by simp [yN_seven, c24]
  have hy62 : yN_seven c62 = 1 := by simp [yN_seven, c62]
  have hy35 : yN_seven c35 = 1 := by simp [yN_seven, c35]
  have hsum : (∑ col : NonConsecPair 7,
      kernelConstraintMatrix sevenElementMidpointCounterexample row col * yN_seven col) =
      kernelConstraintMatrix sevenElementMidpointCounterexample row c40 +
      kernelConstraintMatrix sevenElementMidpointCounterexample row c06 +
      kernelConstraintMatrix sevenElementMidpointCounterexample row c13 +
      kernelConstraintMatrix sevenElementMidpointCounterexample row c51 +
      kernelConstraintMatrix sevenElementMidpointCounterexample row c24 +
      kernelConstraintMatrix sevenElementMidpointCounterexample row c62 +
      kernelConstraintMatrix sevenElementMidpointCounterexample row c35 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c40)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ c06⟩)]
    rw [← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ c13⟩⟩)]
    rw [← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ c51⟩⟩⟩)]
    rw [← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ c24⟩⟩⟩⟩)]
    rw [← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ c62⟩⟩⟩⟩⟩)]
    rw [← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ c35⟩⟩⟩⟩⟩⟩)]
    have hrest : (∑ col ∈ ((((((Finset.univ.erase c40).erase c06).erase c13).erase c51).erase
        c24).erase c62).erase c35,
        kernelConstraintMatrix sevenElementMidpointCounterexample row col * yN_seven col) = 0 := by
      refine Finset.sum_eq_zero fun col hmem ↦ ?_
      simp only [Finset.mem_erase] at hmem
      exact hsupp col hmem.2.2.2.2.2.2.1 hmem.2.2.2.2.2.1 hmem.2.2.2.2.1
        hmem.2.2.2.1 hmem.2.2.1 hmem.2.1 hmem.1
    rw [hrest, hy40, hy06, hy13, hy51, hy24, hy62, hy35]
    ring
  rw [hsum]
  rcases row with q | q
  · rw [(kernelConstraintMatrix_apply_gt _ c40 (by decide) q).1,
      (kernelConstraintMatrix_apply_lt _ c06 (by decide) q).1,
      (kernelConstraintMatrix_apply_lt _ c13 (by decide) q).1,
      (kernelConstraintMatrix_apply_gt _ c51 (by decide) q).1,
      (kernelConstraintMatrix_apply_lt _ c24 (by decide) q).1,
      (kernelConstraintMatrix_apply_gt _ c62 (by decide) q).1,
      (kernelConstraintMatrix_apply_lt _ c35 (by decide) q).1]
    fin_cases q <;> simp [c40, c06, c13, c51, c24, c62, c35,
      rightCenter_seven_40, leftCenter_seven_06, leftCenter_seven_13,
      rightCenter_seven_51, leftCenter_seven_24, rightCenter_seven_62, leftCenter_seven_35]
  · rw [(kernelConstraintMatrix_apply_gt _ c40 (by decide) q).2,
      (kernelConstraintMatrix_apply_lt _ c06 (by decide) q).2,
      (kernelConstraintMatrix_apply_lt _ c13 (by decide) q).2,
      (kernelConstraintMatrix_apply_gt _ c51 (by decide) q).2,
      (kernelConstraintMatrix_apply_lt _ c24 (by decide) q).2,
      (kernelConstraintMatrix_apply_gt _ c62 (by decide) q).2,
      (kernelConstraintMatrix_apply_lt _ c35 (by decide) q).2]
    fin_cases q <;> simp [c40, c06, c13, c51, c24, c62, c35,
      rightCenter_seven_40, leftCenter_seven_06, leftCenter_seven_13,
      rightCenter_seven_51, leftCenter_seven_24, rightCenter_seven_62, leftCenter_seven_35]

/-- The reduced `(LP-S)` kernel system for `sevenElementMidpointCounterexample` is feasible
via a nonzero nonnegative vector in `ker(Y_S)`. -/
theorem kernelLPFeasible_sevenElementMidpointCounterexample :
    KernelLPFeasible sevenElementMidpointCounterexample :=
  ⟨yN_seven, yN_seven_nonneg, yN_seven_ne_zero, fun row ↦ by
    rw [kernel_mulVec_yN_seven_eq_zero]⟩

/-- `sevenElementMidpointCounterexample` admits no valid drawing in any caterpillar, despite
satisfying `LC(i, j) ≤ (i + j) / 2 ≤ RC(j, i)` for every `i < j`. -/
theorem not_admitsCaterpillarValidDrawing_sevenElementMidpointCounterexample :
    ¬ AdmitsCaterpillarValidDrawing sevenElementMidpointCounterexample := by
  rw [admitsCaterpillarValidDrawing_iff_not_kernelLPFeasible
    isStrictDissimilarity_sevenElementMidpointCounterexample
    isRobinsonWithOrder_sevenElementMidpointCounterexample, not_not]
  exact kernelLPFeasible_sevenElementMidpointCounterexample

/-- **Counterexample to the literal midpoint condition without kernel exclusion**: there exists a
strict Robinson space on `Fin 7` satisfying `LC(i, j) ≤ (i + j) / 2 ≤ RC(j, i)` for all `i < j`
that admits no valid drawing in any caterpillar (showing that excluding nonzero nonnegative
kernel vectors of `Y_S` is necessary). -/
theorem exists_strictRobinson_center_midpoint_not_admitsCaterpillarValidDrawing :
    ∃ (n : ℕ) (ρ : Fin n → Fin n → ℝ),
      IsStrictDissimilarity ρ ∧ IsRobinsonWithOrder ρ (· < ·) ∧
      (∀ ⦃i j : Fin n⦄, i < j →
        ((leftCenter ρ i j).val : ℝ) ≤ ((i.val : ℝ) + (j.val : ℝ)) / 2 ∧
        ((i.val : ℝ) + (j.val : ℝ)) / 2 ≤ ((rightCenter ρ j i).val : ℝ)) ∧
      ¬ AdmitsCaterpillarValidDrawing ρ :=
  ⟨7, sevenElementMidpointCounterexample,
    isStrictDissimilarity_sevenElementMidpointCounterexample,
    isRobinsonWithOrder_sevenElementMidpointCounterexample,
    center_midpoint_sevenElementMidpointCounterexample,
    not_admitsCaterpillarValidDrawing_sevenElementMidpointCounterexample⟩

end RobinsonSpace

end Papers.arxiv_2602_21023
