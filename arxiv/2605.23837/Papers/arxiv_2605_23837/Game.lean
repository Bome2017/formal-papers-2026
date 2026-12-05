module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erez Sheiner, "Unique Winning Opening Move
   in Three-Row Chomp", arXiv:2605.23837, https://arxiv.org/abs/2605.23837. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ImpartialGame.Grundy
public import Mathlib.Data.Matrix.Basic

/-!
# Binary-Matrix Chomp, Three-Row Positions, and Strategy-Stealing

This module formalizes the game-theoretic foundations of Chomp and its three-row specialization in
standard Lean axioms, establishing the equivalence between the binary-matrix presentation and
the nonincreasing row-length representation `[p, q, r]` together with the strategy-stealing theorem
on rectangular boards:

1. **General `m × n` binary-matrix Chomp**:
   - Initial rectangle `chompInitialMatrix`, legal move predicate `IsLegalMatrixMove`, Chomp move
     operator `applyMatrixMove` (with domination absorption `applyMatrixMove_absorbs`), and
     poisoned-square predicate `HasPoisonedSquare`.
   - Normal-play non-poisoned move digraph `chompMatrixDigraph` with reverse-move well-foundedness
     `chompMatrixDigraph_wellFounded_flip` and out-local finiteness
     `chompMatrixDigraph_isOutLocallyFinite`.
   - Outcome predicates `IsChompMatrixPPos`, `IsChompMatrixNPos`, and `IsWinningMatrixMove`, move
     characterizations `isChompMatrixPPos_iff_forall_move` and `isChompMatrixNPos_iff_exists_move`,
     and general strategy-stealing `isChompMatrixNPos_initial` for every `m × n` rectangle with
     `m > 0`, `n > 0`, and `m * n > 1`.
2. **Three-row Chomp positions `[p, q, r]`**:
   - Canonical structure `ChompPos` of nonincreasing triples `p ≥ q ≥ r ≥ 0`, special positions
     `zeroPos`, `singleRowPos`, and `rectPos`, and row-reduction operators `ChompPos.reduceRow1`,
     `ChompPos.reduceRow2`, and `ChompPos.reduceRow3`.
   - Legal move relation `ChompMove` with disjointness and parameter-recovery lemmas, strictly
     decreasing coordinate sum `sum_lt_of_chompMove`, and normal-play game digraph
     `nonemptyChompDigraph` on `{u : ChompPos // 0 < u.p}` with unique sink `singleRowPos 1`.
   - Outcome predicates `IsPPos`, `IsNPos`, and `IsWinningMove` with complete unfolding-free API.
3. **`3 × n` matrix–position equivalence and three-row strategy-stealing**:
   - Matrix embedding `ChompPos.toMatrix`, injectivity `toMatrix_inj_of_le`, and explicit computable
     move equivalence `matrixMoveEquivChompMove`.
   - Outcome equivalences `isChompMatrixPPos_toMatrix_iff` and `isChompMatrixNPos_toMatrix_iff`,
     three-row rectangular strategy-stealing `isNPos_rectPos` and `not_isPPos_rectPos`, and opening
     winning-move equivalence `winningMatrixMoveEquivWinningMove` and
     `existsUnique_isWinningMatrixMove_iff`.

## Main declarations

- `Papers.arxiv_2605_23837.chompInitialMatrix`, `Papers.arxiv_2605_23837.IsLegalMatrixMove`,
  `Papers.arxiv_2605_23837.applyMatrixMove`, `Papers.arxiv_2605_23837.HasPoisonedSquare`,
  `Papers.arxiv_2605_23837.chompMatrixDigraph`
- `Papers.arxiv_2605_23837.IsChompMatrixPPos`, `Papers.arxiv_2605_23837.IsChompMatrixNPos`,
  `Papers.arxiv_2605_23837.IsWinningMatrixMove`,
  `Papers.arxiv_2605_23837.isChompMatrixNPos_initial`
- `Papers.arxiv_2605_23837.ChompPos`, `Papers.arxiv_2605_23837.zeroPos`,
  `Papers.arxiv_2605_23837.singleRowPos`, `Papers.arxiv_2605_23837.rectPos`,
  `Papers.arxiv_2605_23837.ChompPos.reduceRow1`, `Papers.arxiv_2605_23837.ChompPos.reduceRow2`,
  `Papers.arxiv_2605_23837.ChompPos.reduceRow3`
- `Papers.arxiv_2605_23837.ChompMove`, `Papers.arxiv_2605_23837.nonemptyChompDigraph`,
  `Papers.arxiv_2605_23837.IsPPos`, `Papers.arxiv_2605_23837.IsNPos`,
  `Papers.arxiv_2605_23837.IsWinningMove`
- `Papers.arxiv_2605_23837.ChompPos.toMatrix`,
  `Papers.arxiv_2605_23837.matrixMoveEquivChompMove`,
  `Papers.arxiv_2605_23837.isChompMatrixPPos_toMatrix_iff`,
  `Papers.arxiv_2605_23837.isNPos_rectPos`,
  `Papers.arxiv_2605_23837.winningMatrixMoveEquivWinningMove`,
  `Papers.arxiv_2605_23837.existsUnique_isWinningMatrixMove_iff`

## Source correspondence

- `chomp_unique_opening_sheiner_revised.tex`, Section 1
  ("Introduction", lines 45–85) and Section 2 (lines 113–154, 538–555):
  - Binary-matrix rules of Chomp, poisoned top-left square, and P/N-position semantics:
    `chompInitialMatrix`, `IsLegalMatrixMove`, `applyMatrixMove`, `HasPoisonedSquare`,
    `chompMatrixDigraph`, `IsChompMatrixPPos`, `IsChompMatrixNPos`, `IsWinningMatrixMove`.
  - Three-row positions `[p, q, r]` with `p ≥ q ≥ r ≥ 0` and row-reduction formulas:
    `ChompPos`, `zeroPos`, `singleRowPos`, `rectPos`, `ChompPos.reduceRow1`,
    `ChompPos.reduceRow2`, `ChompPos.reduceRow3`, `ChompMove`, `nonemptyChompDigraph`,
    `IsPPos`, `IsNPos`, `IsWinningMove`.
  - Equivalence between `3 × n` binary-matrix Chomp and three-row `[p, q, r]` positions, and
    strategy-stealing on rectangles `[k, k, k]` for `k ≥ 1`:
    `ChompPos.toMatrix`, `matrixMoveEquivChompMove`, `isChompMatrixPPos_toMatrix_iff`,
    `isChompMatrixNPos_initial`, `isNPos_rectPos`, `not_isPPos_rectPos`,
    `winningMatrixMoveEquivWinningMove`, `existsUnique_isWinningMatrixMove_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_23837

open Function

/-! ### 1. General `m × n` Binary-Matrix Chomp -/

/-- The initial `m × n` binary Chomp matrix, in which every entry equals `1`. -/
def chompInitialMatrix (m n : ℕ) : Matrix (Fin m) (Fin n) (Fin 2) :=
  Matrix.of fun _ _ ↦ 1
/-- Definitional unfolding of `chompInitialMatrix`. -/
lemma chompInitialMatrix_def (m n : ℕ) : chompInitialMatrix m n = Matrix.of fun _ _ ↦ 1 := rfl
/-- Every entry of `chompInitialMatrix m n` is `1`. -/
@[simp, grind =] theorem chompInitialMatrix_apply {m n : ℕ} (i : Fin m) (j : Fin n) :
    chompInitialMatrix m n i j = 1 := rfl

/-- A move `(p, q)` on an `m × n` binary Chomp matrix `A` is legal when `A p q = 1`. -/
def IsLegalMatrixMove {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2)) (p : Fin m) (q : Fin n) :
    Prop := A p q = 1
/-- Definitional unfolding of `IsLegalMatrixMove`. -/
lemma isLegalMatrixMove_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2))
    (p : Fin m) (q : Fin n) : IsLegalMatrixMove A p q = (A p q = 1) := rfl
/-- `(p, q)` is a legal move on `A` if and only if `A p q = 1`. -/
@[simp, grind =] theorem isLegalMatrixMove_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) (Fin 2)}
    {p : Fin m} {q : Fin n} : IsLegalMatrixMove A p q ↔ A p q = 1 := .rfl
/-- Decidability of `IsLegalMatrixMove`. -/
instance instDecidableIsLegalMatrixMove {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2))
    (p : Fin m) (q : Fin n) : Decidable (IsLegalMatrixMove A p q) :=
  inferInstanceAs (Decidable (A p q = 1))

/-- Result of playing `(p, q)` on an `m × n` binary Chomp matrix `A`: every entry `(i, j)` with
`p ≤ i` and `q ≤ j` is set to `0`, and all remaining entries stay unchanged. -/
def applyMatrixMove {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2))
    (p : Fin m) (q : Fin n) : Matrix (Fin m) (Fin n) (Fin 2) :=
  Matrix.of fun i j ↦ if p ≤ i ∧ q ≤ j then 0 else A i j
/-- Definitional unfolding of `applyMatrixMove`. -/
lemma applyMatrixMove_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2)) (p : Fin m) (q : Fin n) :
    applyMatrixMove A p q = Matrix.of fun i j ↦ if p ≤ i ∧ q ≤ j then 0 else A i j := rfl
/-- Entrywise evaluation of `applyMatrixMove A p q`. -/
@[simp, grind =] theorem applyMatrixMove_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2))
    (p : Fin m) (q : Fin n) (i : Fin m) (j : Fin n) :
    applyMatrixMove A p q i j = if p ≤ i ∧ q ≤ j then 0 else A i j := rfl

/-- Playing `(p', q')` followed by a dominating move `(p, q)` with `p ≤ p'` and `q ≤ q'` produces
the same matrix as playing `(p, q)` directly on `A`. -/
theorem applyMatrixMove_absorbs {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2))
    {p p' : Fin m} {q q' : Fin n} (hp : p ≤ p') (hq : q ≤ q') :
    applyMatrixMove (applyMatrixMove A p' q') p q = applyMatrixMove A p q := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [applyMatrixMove_apply]
  split_ifs with h₁ h₂
  · rfl
  · exact absurd ⟨hp.trans h₂.1, hq.trans h₂.2⟩ h₁
  · rfl

/-- An `m × n` Chomp matrix `A` still contains the poisoned top-left square when `0 < m`, `0 < n`,
and `A ⟨0, hm⟩ ⟨0, hn⟩ = 1`. -/
def HasPoisonedSquare {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2)) : Prop :=
  ∃ (hm : 0 < m) (hn : 0 < n), A ⟨0, hm⟩ ⟨0, hn⟩ = 1
/-- Definitional unfolding of `HasPoisonedSquare`. -/
lemma hasPoisonedSquare_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    HasPoisonedSquare A = ∃ (hm : 0 < m) (hn : 0 < n), A ⟨0, hm⟩ ⟨0, hn⟩ = 1 := rfl
/-- Characterization of `HasPoisonedSquare A`. -/
@[simp, grind =] theorem hasPoisonedSquare_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) (Fin 2)} :
    HasPoisonedSquare A ↔ ∃ (hm : 0 < m) (hn : 0 < n), A ⟨0, hm⟩ ⟨0, hn⟩ = 1 := .rfl
/-- Every nonempty initial Chomp matrix `chompInitialMatrix m n` contains the poisoned square. -/
theorem hasPoisonedSquare_initial {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    HasPoisonedSquare (chompInitialMatrix m n) := ⟨hm, hn, rfl⟩

/-- Any move `(p, q)` other than the top-left square `(0, 0)` preserves `HasPoisonedSquare`. -/
theorem HasPoisonedSquare.applyMatrixMove_of_ne_zero {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) (Fin 2)} (hA : HasPoisonedSquare A)
    {p : Fin m} {q : Fin n} (hpq : (p : ℕ) ≠ 0 ∨ (q : ℕ) ≠ 0) :
    HasPoisonedSquare (applyMatrixMove A p q) := by
  obtain ⟨hm, hn, h00⟩ := hA
  refine ⟨hm, hn, ?_⟩
  rw [applyMatrixMove_apply]
  split_ifs with hle
  · have hp0 : (p : ℕ) = 0 := Nat.eq_zero_of_le_zero hle.1
    have hq0 : (q : ℕ) = 0 := Nat.eq_zero_of_le_zero hle.2
    exact (hpq.elim (fun h ↦ h hp0) (fun h ↦ h hq0)).elim
  · exact h00

/-- Playing the poisoned square `(0, 0)` removes the poisoned square from the board. -/
theorem not_hasPoisonedSquare_applyMatrixMove_zero {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (Fin 2)) {p : Fin m} {q : Fin n}
    (hp : (p : ℕ) = 0) (hq : (q : ℕ) = 0) :
    ¬ HasPoisonedSquare (applyMatrixMove A p q) := by
  rintro ⟨hm, hn, h00⟩
  have hp' : p ≤ ⟨0, hm⟩ := Fin.le_def.mpr (by omega)
  have hq' : q ≤ ⟨0, hn⟩ := Fin.le_def.mpr (by omega)
  rw [applyMatrixMove_apply, ite_eq_left ⟨hp', hq'⟩] at h00
  exact zero_ne_one h00

private def matrixOnesCount {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2)) : ℕ :=
  (Finset.univ.filter fun ij : Fin m × Fin n ↦ A ij.1 ij.2 = 1).card

private lemma matrixOnesCount_applyMatrixMove_lt {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) (Fin 2)} {p : Fin m} {q : Fin n}
    (hleg : IsLegalMatrixMove A p q) :
    matrixOnesCount (applyMatrixMove A p q) < matrixOnesCount A := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun ij hij ↦ ?_, fun heq ↦ ?_⟩)
  · rw [Finset.mem_filter] at hij ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 := hij.2
    rw [applyMatrixMove_apply] at h1
    split_ifs at h1 with hle
    · exact absurd h1 zero_ne_one
    · exact h1
  · have hmem : (p, q) ∈ Finset.univ.filter (fun ij : Fin m × Fin n ↦ A ij.1 ij.2 = 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleg⟩
    rw [← heq, Finset.mem_filter] at hmem
    have h0 : applyMatrixMove A p q p q = 0 := by
      rw [applyMatrixMove_apply, ite_eq_left ⟨le_rfl, le_rfl⟩]
    exact zero_ne_one (h0 ▸ hmem.2)

/-- Normal-play game digraph of `m × n` binary-matrix Chomp, whose directed arcs correspond to
legal moves strictly excluding the poisoned square `(0, 0)`. -/
def chompMatrixDigraph (m n : ℕ) : Digraph (Matrix (Fin m) (Fin n) (Fin 2)) where
  Adj A B := ∃ (p : Fin m) (q : Fin n),
    ((p : ℕ) ≠ 0 ∨ (q : ℕ) ≠ 0) ∧ IsLegalMatrixMove A p q ∧ B = applyMatrixMove A p q
/-- Definitional unfolding of `chompMatrixDigraph`. -/
lemma chompMatrixDigraph_def (m n : ℕ) :
    chompMatrixDigraph m n = { Adj := fun A B ↦ ∃ (p : Fin m) (q : Fin n),
      ((p : ℕ) ≠ 0 ∨ (q : ℕ) ≠ 0) ∧ IsLegalMatrixMove A p q ∧ B = applyMatrixMove A p q } := rfl
/-- Adjacency characterization in `chompMatrixDigraph m n`. -/
@[simp, grind =]
theorem chompMatrixDigraph_adj_iff {m n : ℕ} {A B : Matrix (Fin m) (Fin n) (Fin 2)} :
    (chompMatrixDigraph m n).Adj A B ↔ ∃ (p : Fin m) (q : Fin n),
      ((p : ℕ) ≠ 0 ∨ (q : ℕ) ≠ 0) ∧ IsLegalMatrixMove A p q ∧ B = applyMatrixMove A p q := .rfl

/-- The reverse move relation of `chompMatrixDigraph m n` is well-founded, as every legal move
strictly decreases the number of `1` entries. -/
theorem chompMatrixDigraph_wellFounded_flip (m n : ℕ) :
    WellFounded (flip (chompMatrixDigraph m n).Adj) :=
  Digraph.wellFounded_flip_of_measure (f := matrixOnesCount) fun ⟨_, _, _, hleg, hB⟩ ↦
    hB ▸ matrixOnesCount_applyMatrixMove_lt hleg

/-- `chompMatrixDigraph m n` is out-locally finite since its vertex carrier is finite. -/
theorem chompMatrixDigraph_isOutLocallyFinite (m n : ℕ) :
    (chompMatrixDigraph m n).IsOutLocallyFinite :=
  Digraph.IsOutLocallyFinite.of_finite (chompMatrixDigraph m n)

/-- An `m × n` binary Chomp matrix `A` is a Chomp P-position if it still contains the poisoned
square and is a normal-play P-position in `chompMatrixDigraph m n`. -/
def IsChompMatrixPPos {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2)) : Prop :=
  HasPoisonedSquare A ∧
    (chompMatrixDigraph m n).IsPPosition (chompMatrixDigraph_wellFounded_flip m n) A
/-- Definitional unfolding of `IsChompMatrixPPos`. -/
lemma isChompMatrixPPos_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    IsChompMatrixPPos A = (HasPoisonedSquare A ∧
      (chompMatrixDigraph m n).IsPPosition (chompMatrixDigraph_wellFounded_flip m n) A) := rfl
/-- Every Chomp matrix P-position still contains the poisoned square. -/
theorem IsChompMatrixPPos.hasPoisonedSquare {m n : ℕ} {A : Matrix (Fin m) (Fin n) (Fin 2)}
    (hA : IsChompMatrixPPos A) : HasPoisonedSquare A := hA.1

/-- An `m × n` binary Chomp matrix `A` is a Chomp N-position if either the poisoned square has
already been removed or `A` is a normal-play N-position in `chompMatrixDigraph m n`. -/
def IsChompMatrixNPos {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2)) : Prop :=
  ¬ HasPoisonedSquare A ∨
    (chompMatrixDigraph m n).IsNPosition (chompMatrixDigraph_wellFounded_flip m n) A
/-- Definitional unfolding of `IsChompMatrixNPos`. -/
lemma isChompMatrixNPos_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    IsChompMatrixNPos A = (¬ HasPoisonedSquare A ∨
      (chompMatrixDigraph m n).IsNPosition (chompMatrixDigraph_wellFounded_flip m n) A) := rfl

/-- An `m × n` binary Chomp matrix is an N-position if and only if it is not a P-position. -/
theorem isChompMatrixNPos_iff_not_isChompMatrixPPos {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) (Fin 2)} : IsChompMatrixNPos A ↔ ¬ IsChompMatrixPPos A := by
  rw [isChompMatrixNPos_def, isChompMatrixPPos_def, Digraph.isNPosition_iff_not_isPPosition,
    Classical.not_and_iff_not_or_not]

/-- Negating `IsChompMatrixPPos` is equivalent to `IsChompMatrixNPos`. -/
theorem not_isChompMatrixPPos_iff_isChompMatrixNPos {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) (Fin 2)} : ¬ IsChompMatrixPPos A ↔ IsChompMatrixNPos A :=
  isChompMatrixNPos_iff_not_isChompMatrixPPos.symm

/-- Recursive characterization of Chomp matrix P-positions over all legal matrix moves (including
the poisoned move `(0, 0)`, which clears the poisoned square and therefore never produces a
P-position). -/
theorem isChompMatrixPPos_iff_forall_move {m n : ℕ} {A : Matrix (Fin m) (Fin n) (Fin 2)} :
    IsChompMatrixPPos A ↔ HasPoisonedSquare A ∧
      ∀ (p : Fin m) (q : Fin n), IsLegalMatrixMove A p q →
        ¬ IsChompMatrixPPos (applyMatrixMove A p q) := by
  rw [isChompMatrixPPos_def, Digraph.isPPosition_iff]
  refine and_congr_right fun hA ↦ ⟨fun hall p q hleg hP ↦ ?_, fun hall B hAB hPB ↦ ?_⟩
  · by_cases hpq : (p : ℕ) = 0 ∧ (q : ℕ) = 0
    · exact not_hasPoisonedSquare_applyMatrixMove_zero A hpq.1 hpq.2 hP.1
    · rw [not_and_or] at hpq
      exact hall (applyMatrixMove A p q) ⟨p, q, hpq, hleg, rfl⟩ hP.2
  · obtain ⟨p, q, hpq, hleg, rfl⟩ := hAB
    exact hall p q hleg ⟨hA.applyMatrixMove_of_ne_zero hpq, hPB⟩

/-- When `A` contains the poisoned square, `A` is a Chomp N-position if and only if some legal
matrix move from `A` leads to a Chomp P-position. -/
theorem isChompMatrixNPos_iff_exists_move {m n : ℕ} {A : Matrix (Fin m) (Fin n) (Fin 2)}
    (hA : HasPoisonedSquare A) :
    IsChompMatrixNPos A ↔
      ∃ (p : Fin m) (q : Fin n),
        IsLegalMatrixMove A p q ∧ IsChompMatrixPPos (applyMatrixMove A p q) := by
  rw [isChompMatrixNPos_iff_not_isChompMatrixPPos, isChompMatrixPPos_iff_forall_move]
  push Not
  exact ⟨fun h ↦ h hA, fun ⟨p, q, hleg, hP⟩ _ ↦ ⟨p, q, hleg, hP⟩⟩

/-- A move `(p, q)` on an `m × n` binary Chomp matrix `A` is a winning move if it is legal and the
resulting position `applyMatrixMove A p q` is a Chomp P-position. -/
def IsWinningMatrixMove {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2))
    (p : Fin m) (q : Fin n) : Prop :=
  IsLegalMatrixMove A p q ∧ IsChompMatrixPPos (applyMatrixMove A p q)
/-- Definitional unfolding of `IsWinningMatrixMove`. -/
lemma isWinningMatrixMove_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) (Fin 2))
    (p : Fin m) (q : Fin n) :
    IsWinningMatrixMove A p q =
      (IsLegalMatrixMove A p q ∧ IsChompMatrixPPos (applyMatrixMove A p q)) := rfl
/-- Characterization of `IsWinningMatrixMove`. -/
@[simp, grind =] theorem isWinningMatrixMove_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) (Fin 2)}
    {p : Fin m} {q : Fin n} :
    IsWinningMatrixMove A p q ↔
      IsLegalMatrixMove A p q ∧ IsChompMatrixPPos (applyMatrixMove A p q) := .rfl

/-- **Strategy-Stealing for Rectangular Chomp.** No `m × n` initial Chomp rectangle with `0 < m`,
`0 < n`, and `1 < m * n` is a P-position: if it were, chomping the bottom-right corner
`(m - 1, n - 1)` would leave an N-position still containing `(0, 0)`, and any winning reply `(p, q)`
could be played directly as an opening move by absorption. -/
theorem not_isChompMatrixPPos_initial {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : 1 < m * n) :
    ¬ IsChompMatrixPPos (chompInitialMatrix m n) := by
  intro hP
  let pmax : Fin m := ⟨m - 1, by omega⟩
  let qmax : Fin n := ⟨n - 1, by omega⟩
  have hN_corner : IsChompMatrixNPos (applyMatrixMove (chompInitialMatrix m n) pmax qmax) :=
    isChompMatrixNPos_iff_not_isChompMatrixPPos.mpr
      ((isChompMatrixPPos_iff_forall_move.mp hP).2 pmax qmax rfl)
  have hne_zero : (pmax : ℕ) ≠ 0 ∨ (qmax : ℕ) ≠ 0 := by
    change m - 1 ≠ 0 ∨ n - 1 ≠ 0
    by_contra! hboth
    have hm1 : m = 1 := by omega
    have hn1 : n = 1 := by omega
    subst hm1 hn1; omega
  have hpois_corner : HasPoisonedSquare (applyMatrixMove (chompInitialMatrix m n) pmax qmax) :=
    (hasPoisonedSquare_initial hm hn).applyMatrixMove_of_ne_zero hne_zero
  obtain ⟨p, q, _, hP_reply⟩ := (isChompMatrixNPos_iff_exists_move hpois_corner).mp hN_corner
  have hp_le : p ≤ pmax := Fin.le_def.mpr (by have := p.isLt; change (p : ℕ) ≤ m - 1; omega)
  have hq_le : q ≤ qmax := Fin.le_def.mpr (by have := q.isLt; change (q : ℕ) ≤ n - 1; omega)
  rw [applyMatrixMove_absorbs (chompInitialMatrix m n) hp_le hq_le] at hP_reply
  exact (isChompMatrixPPos_iff_forall_move.mp hP).2 p q rfl hP_reply

/-- **Strategy-Stealing for Rectangular Chomp.** Every `m × n` initial Chomp rectangle with
`0 < m`, `0 < n`, and `1 < m * n` is an N-position (a first-player win). -/
theorem isChompMatrixNPos_initial {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : 1 < m * n) :
    IsChompMatrixNPos (chompInitialMatrix m n) :=
  isChompMatrixNPos_iff_not_isChompMatrixPPos.mpr (not_isChompMatrixPPos_initial hm hn hmn)

/-! ### 2. Three-Row Chomp Positions (`[p, q, r]`) -/

/-- A three-row Chomp position `[p, q, r]` consisting of nonincreasing row lengths
`p ≥ q ≥ r ≥ 0`. -/
@[ext]
structure ChompPos where
  /-- Length of the first (top) row. -/
  p : ℕ
  /-- Length of the second (middle) row. -/
  q : ℕ
  /-- Length of the third (bottom) row. -/
  r : ℕ
  /-- Nonincreasing order between the first two rows (`q ≤ p`). -/
  q_le_p : q ≤ p
  /-- Nonincreasing order between the lower two rows (`r ≤ q`). -/
  r_le_q : r ≤ q
  deriving DecidableEq

/-- Transitive row-length inequality `r ≤ p` on any `ChompPos`. -/
theorem ChompPos.r_le_p (u : ChompPos) : u.r ≤ u.p := u.r_le_q.trans u.q_le_p

/-- The empty three-row Chomp position `[0, 0, 0]`. -/
def zeroPos : ChompPos := ⟨0, 0, 0, by omega, by omega⟩
/-- Definitional unfolding of `zeroPos`. -/
lemma zeroPos_def : zeroPos = ⟨0, 0, 0, le_rfl, le_rfl⟩ := rfl
/-- First row length of `zeroPos`. -/
@[simp, grind =] theorem zeroPos_p : zeroPos.p = 0 := rfl
/-- Second row length of `zeroPos`. -/
@[simp, grind =] theorem zeroPos_q : zeroPos.q = 0 := rfl
/-- Third row length of `zeroPos`. -/
@[simp, grind =] theorem zeroPos_r : zeroPos.r = 0 := rfl

/-- A three-row Chomp position has `p = 0` if and only if it equals `zeroPos`. -/
theorem p_eq_zero_iff {u : ChompPos} : u.p = 0 ↔ u = zeroPos :=
  ⟨fun hp ↦ ChompPos.ext hp (Nat.eq_zero_of_le_zero (hp ▸ u.q_le_p))
      (Nat.eq_zero_of_le_zero (hp ▸ u.r_le_p)),
    fun h ↦ h ▸ rfl⟩

/-- A three-row Chomp position has `0 < p` if and only if it is distinct from `zeroPos`. -/
theorem p_pos_iff_ne_zeroPos {u : ChompPos} : 0 < u.p ↔ u ≠ zeroPos := by
  rw [Nat.pos_iff_ne_zero, ne_eq, p_eq_zero_iff]

/-- The single-row Chomp position `[p, 0, 0]`. -/
def singleRowPos (p : ℕ) : ChompPos := ⟨p, 0, 0, by omega, by omega⟩
/-- Definitional unfolding of `singleRowPos`. -/
lemma singleRowPos_def (p : ℕ) : singleRowPos p = ⟨p, 0, 0, Nat.zero_le p, le_rfl⟩ := rfl
/-- First row length of `singleRowPos p`. -/
@[simp, grind =] theorem singleRowPos_p (p : ℕ) : (singleRowPos p).p = p := rfl
/-- Second row length of `singleRowPos p`. -/
@[simp, grind =] theorem singleRowPos_q (p : ℕ) : (singleRowPos p).q = 0 := rfl
/-- Third row length of `singleRowPos p`. -/
@[simp, grind =] theorem singleRowPos_r (p : ℕ) : (singleRowPos p).r = 0 := rfl
/-- `singleRowPos 0` is `zeroPos`. -/
@[simp] theorem singleRowPos_zero : singleRowPos 0 = zeroPos := rfl
/-- Injectivity characterization of `singleRowPos`. -/
@[simp, grind =] theorem singleRowPos_inj {p₁ p₂ : ℕ} :
    singleRowPos p₁ = singleRowPos p₂ ↔ p₁ = p₂ :=
  ⟨congr_arg ChompPos.p, congr_arg singleRowPos⟩

/-- A position `u` equals `singleRowPos p` if and only if `u.p = p` and `u.q = 0`. -/
theorem eq_singleRowPos_iff {u : ChompPos} {p : ℕ} :
    u = singleRowPos p ↔ u.p = p ∧ u.q = 0 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩,
    fun ⟨hp, hq⟩ ↦ ChompPos.ext hp hq (Nat.eq_zero_of_le_zero (hq ▸ u.r_le_q))⟩

/-- The three-row rectangular Chomp position `[n, n, n]`. -/
def rectPos (n : ℕ) : ChompPos := ⟨n, n, n, by omega, by omega⟩
/-- Definitional unfolding of `rectPos`. -/
lemma rectPos_def (n : ℕ) : rectPos n = ⟨n, n, n, le_rfl, le_rfl⟩ := rfl
/-- First row length of `rectPos n`. -/
@[simp, grind =] theorem rectPos_p (n : ℕ) : (rectPos n).p = n := rfl
/-- Second row length of `rectPos n`. -/
@[simp, grind =] theorem rectPos_q (n : ℕ) : (rectPos n).q = n := rfl
/-- Third row length of `rectPos n`. -/
@[simp, grind =] theorem rectPos_r (n : ℕ) : (rectPos n).r = n := rfl
/-- `rectPos 0` is `zeroPos`. -/
@[simp] theorem rectPos_zero : rectPos 0 = zeroPos := rfl
/-- Injectivity characterization of `rectPos`. -/
@[simp, grind =] theorem rectPos_inj {m n : ℕ} : rectPos m = rectPos n ↔ m = n :=
  ⟨congr_arg ChompPos.p, congr_arg rectPos⟩

/-- Position `[a, min a u.q, min a u.r]` obtained by truncating the first row of `u` (and all lower
rows exceeding `a`) to length `a`. -/
def ChompPos.reduceRow1 (u : ChompPos) (a : ℕ) : ChompPos :=
  ⟨a, min a u.q, min a u.r, by omega, by have := u.r_le_q; omega⟩
/-- Definitional unfolding of `ChompPos.reduceRow1`. -/
lemma reduceRow1_def (u : ChompPos) (a : ℕ) :
    u.reduceRow1 a = ⟨a, min a u.q, min a u.r, Nat.min_le_left _ _,
      by have := u.r_le_q; omega⟩ := rfl
/-- First row length of `u.reduceRow1 a`. -/
@[simp, grind =] theorem reduceRow1_p (u : ChompPos) (a : ℕ) : (u.reduceRow1 a).p = a := rfl
/-- Second row length of `u.reduceRow1 a`. -/
@[simp, grind =] theorem reduceRow1_q (u : ChompPos) (a : ℕ) : (u.reduceRow1 a).q = min a u.q := rfl
/-- Third row length of `u.reduceRow1 a`. -/
@[simp, grind =] theorem reduceRow1_r (u : ChompPos) (a : ℕ) : (u.reduceRow1 a).r = min a u.r := rfl

/-- Reducing the first row of any position to `0` yields `zeroPos`. -/
@[simp] theorem reduceRow1_zero (u : ChompPos) : u.reduceRow1 0 = zeroPos := by ext <;> simp

/-- Reducing the first row of `u` to `u.p` leaves `u` unchanged. -/
@[simp] theorem reduceRow1_self (u : ChompPos) : u.reduceRow1 u.p = u :=
  ChompPos.ext rfl (Nat.min_eq_right u.q_le_p) (Nat.min_eq_right u.r_le_p)

/-- Reducing the first row of `u` to `a ≤ u.r` yields the rectangle `rectPos a` (`[a, a, a]`). -/
theorem reduceRow1_eq_rectPos {u : ChompPos} {a : ℕ} (ha : a ≤ u.r) :
    u.reduceRow1 a = rectPos a :=
  ChompPos.ext rfl (Nat.min_eq_left (ha.trans u.r_le_q)) (Nat.min_eq_left ha)

/-- Reducing the first row of `u` to `a` with `u.r ≤ a ≤ u.q` gives `[a, a, u.r]`. -/
theorem reduceRow1_eq_of_r_le_of_le_q {u : ChompPos} {a : ℕ} (har : u.r ≤ a) (haq : a ≤ u.q) :
    u.reduceRow1 a = ⟨a, a, u.r, le_rfl, har⟩ :=
  ChompPos.ext rfl (Nat.min_eq_left haq) (Nat.min_eq_right har)

/-- Reducing the first row of `u` to `a ≥ u.q` gives `[a, u.q, u.r]`. -/
theorem reduceRow1_eq_of_q_le {u : ChompPos} {a : ℕ} (haq : u.q ≤ a) :
    u.reduceRow1 a = ⟨a, u.q, u.r, haq, u.r_le_q⟩ :=
  ChompPos.ext rfl (Nat.min_eq_right haq) (Nat.min_eq_right (u.r_le_q.trans haq))

/-- Iterated row-1 reduction with `a ≤ b` equals a single row-1 reduction to `a`. -/
theorem reduceRow1_reduceRow1 (u : ChompPos) {a b : ℕ} (hab : a ≤ b) :
    (u.reduceRow1 b).reduceRow1 a = u.reduceRow1 a :=
  ChompPos.ext rfl (by change min a (min b u.q) = min a u.q; omega)
    (by change min a (min b u.r) = min a u.r; omega)

/-- Position `[u.p, a, min a u.r]` obtained by reducing the second row of `u` to `a ≤ u.p`. -/
def ChompPos.reduceRow2 (u : ChompPos) (a : ℕ) (ha : a ≤ u.p) : ChompPos :=
  ⟨u.p, a, min a u.r, by exact ha, by omega⟩
/-- Definitional unfolding of `ChompPos.reduceRow2`. -/
lemma reduceRow2_def (u : ChompPos) (a : ℕ) (ha : a ≤ u.p) :
    u.reduceRow2 a ha = ⟨u.p, a, min a u.r, ha, Nat.min_le_left _ _⟩ := rfl
/-- First row length of `u.reduceRow2 a ha`. -/
@[simp, grind =] theorem reduceRow2_p (u : ChompPos) (a : ℕ) (ha : a ≤ u.p) :
    (u.reduceRow2 a ha).p = u.p := rfl
/-- Second row length of `u.reduceRow2 a ha`. -/
@[simp, grind =] theorem reduceRow2_q (u : ChompPos) (a : ℕ) (ha : a ≤ u.p) :
    (u.reduceRow2 a ha).q = a := rfl
/-- Third row length of `u.reduceRow2 a ha`. -/
@[simp, grind =] theorem reduceRow2_r (u : ChompPos) (a : ℕ) (ha : a ≤ u.p) :
    (u.reduceRow2 a ha).r = min a u.r := rfl

/-- When `a ≤ u.r`, reducing the second row of `u` to `a` truncates both lower rows to `a`,
yielding `[u.p, a, a]`. -/
theorem reduceRow2_eq_of_le_r (u : ChompPos) {a : ℕ} (ha : a ≤ u.p) (har : a ≤ u.r) :
    u.reduceRow2 a ha = ⟨u.p, a, a, ha, le_rfl⟩ :=
  ChompPos.ext rfl rfl (Nat.min_eq_left har)

/-- When `u.r ≤ a ≤ u.p`, reducing the second row of `u` to `a` leaves the third row unchanged,
yielding `[u.p, a, u.r]`. -/
theorem reduceRow2_eq_of_r_le (u : ChompPos) {a : ℕ} (ha : a ≤ u.p) (hra : u.r ≤ a) :
    u.reduceRow2 a ha = ⟨u.p, a, u.r, ha, hra⟩ :=
  ChompPos.ext rfl rfl (Nat.min_eq_right hra)

/-- Iterated row-2 reduction from `b` down to `a ≤ b` equals reducing row 2 directly to `a`. -/
theorem reduceRow2_reduceRow2 (u : ChompPos) {a b : ℕ} (hb : b ≤ u.p) (hab : a ≤ b) :
    (u.reduceRow2 b hb).reduceRow2 a (hab.trans hb) = u.reduceRow2 a (hab.trans hb) :=
  ChompPos.ext rfl rfl (by change min a (min b u.r) = min a u.r; omega)

/-- Reducing row 2 to `b ≤ u.q` and then reducing row 1 to `a ≤ b` equals reducing row 1 of `u`
directly to `a`. -/
theorem reduceRow1_reduceRow2_of_le (u : ChompPos) {a b : ℕ} (hb : b ≤ u.q) (hab : a ≤ b) :
    (u.reduceRow2 b (hb.trans u.q_le_p)).reduceRow1 a = u.reduceRow1 a :=
  ChompPos.ext rfl (by change min a b = min a u.q; omega)
    (by change min a (min b u.r) = min a u.r; omega)

/-- Position `[u.p, u.q, b]` obtained by reducing the third row of `u` to `b ≤ u.q`. -/
def ChompPos.reduceRow3 (u : ChompPos) (b : ℕ) (hb : b ≤ u.q) : ChompPos :=
  ⟨u.p, u.q, b, by exact u.q_le_p, by exact hb⟩
/-- Definitional unfolding of `ChompPos.reduceRow3`. -/
lemma reduceRow3_def (u : ChompPos) (b : ℕ) (hb : b ≤ u.q) :
    u.reduceRow3 b hb = ⟨u.p, u.q, b, u.q_le_p, hb⟩ := rfl
/-- First row length of `u.reduceRow3 b hb`. -/
@[simp, grind =] theorem reduceRow3_p (u : ChompPos) (b : ℕ) (hb : b ≤ u.q) :
    (u.reduceRow3 b hb).p = u.p := rfl
/-- Second row length of `u.reduceRow3 b hb`. -/
@[simp, grind =] theorem reduceRow3_q (u : ChompPos) (b : ℕ) (hb : b ≤ u.q) :
    (u.reduceRow3 b hb).q = u.q := rfl
/-- Third row length of `u.reduceRow3 b hb`. -/
@[simp, grind =] theorem reduceRow3_r (u : ChompPos) (b : ℕ) (hb : b ≤ u.q) :
    (u.reduceRow3 b hb).r = b := rfl

/-- Iterated row-3 reduction from `b` down to `a ≤ b` equals reducing row 3 directly to `a`. -/
theorem reduceRow3_reduceRow3 (u : ChompPos) {a b : ℕ} (hb : b ≤ u.q) (hab : a ≤ b) :
    (u.reduceRow3 b hb).reduceRow3 a (hab.trans hb) = u.reduceRow3 a (hab.trans hb) := by
  ext <;> simp

/-- Injectivity of `ChompPos.reduceRow1` in the target length. -/
theorem reduceRow1_inj {u : ChompPos} {a₁ a₂ : ℕ} (h : u.reduceRow1 a₁ = u.reduceRow1 a₂) :
    a₁ = a₂ := congr_arg ChompPos.p h

/-- Injectivity of `ChompPos.reduceRow2` in the target length. -/
theorem reduceRow2_inj {u : ChompPos} {a₁ a₂ : ℕ} {h₁ : a₁ ≤ u.p} {h₂ : a₂ ≤ u.p}
    (h : u.reduceRow2 a₁ h₁ = u.reduceRow2 a₂ h₂) : a₁ = a₂ := congr_arg ChompPos.q h

/-- Injectivity of `ChompPos.reduceRow3` in the target length. -/
theorem reduceRow3_inj {u : ChompPos} {b₁ b₂ : ℕ} {h₁ : b₁ ≤ u.q} {h₂ : b₂ ≤ u.q}
    (h : u.reduceRow3 b₁ h₁ = u.reduceRow3 b₂ h₂) : b₁ = b₂ := congr_arg ChompPos.r h

/-- A strict row-1 reduction (`a₁ < u.p`) is never equal to a row-2 reduction. -/
theorem reduceRow1_ne_reduceRow2 {u : ChompPos} {a₁ a₂ : ℕ} (ha₁ : a₁ < u.p) (h₂ : a₂ ≤ u.p) :
    u.reduceRow1 a₁ ≠ u.reduceRow2 a₂ h₂ := fun heq ↦ ha₁.ne (congr_arg ChompPos.p heq)

/-- A strict row-1 reduction (`a < u.p`) is never equal to a row-3 reduction. -/
theorem reduceRow1_ne_reduceRow3 {u : ChompPos} {a b : ℕ} (ha : a < u.p) (hb : b ≤ u.q) :
    u.reduceRow1 a ≠ u.reduceRow3 b hb := fun heq ↦ ha.ne (congr_arg ChompPos.p heq)

/-- A strict row-2 reduction (`a < u.q`) is never equal to a row-3 reduction. -/
theorem reduceRow2_ne_reduceRow3 {u : ChompPos} {a b : ℕ} (ha : a < u.q)
    (hap : a ≤ u.p) (hb : b ≤ u.q) :
    u.reduceRow2 a hap ≠ u.reduceRow3 b hb := fun heq ↦ ha.ne (congr_arg ChompPos.q heq)

/-- Legal move relation on three-row Chomp positions: `ChompMove u v` holds when `v` is obtained
from `u` by strictly reducing the first row (`a < u.p`), the second row (`a < u.q`), or the third
row (`b < u.r`). -/
def ChompMove (u v : ChompPos) : Prop :=
  (∃ a < u.p, v = u.reduceRow1 a) ∨
    (∃ (a : ℕ) (ha : a < u.q), v = u.reduceRow2 a (ha.le.trans u.q_le_p)) ∨
    (∃ (b : ℕ) (hb : b < u.r), v = u.reduceRow3 b (hb.le.trans u.r_le_q))

/-- Definitional unfolding of `ChompMove`. -/
lemma chompMove_def (u v : ChompPos) :
    ChompMove u v = ((∃ a < u.p, v = u.reduceRow1 a) ∨
      (∃ (a : ℕ) (ha : a < u.q), v = u.reduceRow2 a (ha.le.trans u.q_le_p)) ∨
      (∃ (b : ℕ) (hb : b < u.r), v = u.reduceRow3 b (hb.le.trans u.r_le_q))) := rfl

/-- Three-way characterization of `ChompMove u v`. -/
@[simp, grind =] theorem chompMove_iff {u v : ChompPos} :
    ChompMove u v ↔ (∃ a < u.p, v = u.reduceRow1 a) ∨
      (∃ (a : ℕ) (ha : a < u.q), v = u.reduceRow2 a (ha.le.trans u.q_le_p)) ∨
      (∃ (b : ℕ) (hb : b < u.r), v = u.reduceRow3 b (hb.le.trans u.r_le_q)) := .rfl

/-- Strictly reducing the first row (`a < u.p`) is a legal `ChompMove`. -/
theorem chompMove_reduceRow1 {u : ChompPos} {a : ℕ} (ha : a < u.p) :
    ChompMove u (u.reduceRow1 a) := .inl ⟨a, ha, rfl⟩

/-- Strictly reducing the second row (`a < u.q`) is a legal `ChompMove`. -/
theorem chompMove_reduceRow2 {u : ChompPos} {a : ℕ} (ha : a < u.q) :
    ChompMove u (u.reduceRow2 a (ha.le.trans u.q_le_p)) := .inr (.inl ⟨a, ha, rfl⟩)

/-- Strictly reducing the second row (`a < u.q`) with any proof `hap : a ≤ u.p` is a legal
`ChompMove`. -/
theorem chompMove_reduceRow2_of_lt {u : ChompPos} {a : ℕ} (hap : a ≤ u.p) (ha : a < u.q) :
    ChompMove u (u.reduceRow2 a hap) := .inr (.inl ⟨a, ha, rfl⟩)

/-- Strictly reducing the third row (`b < u.r`) is a legal `ChompMove`. -/
theorem chompMove_reduceRow3 {u : ChompPos} {b : ℕ} (hb : b < u.r) :
    ChompMove u (u.reduceRow3 b (hb.le.trans u.r_le_q)) := .inr (.inr ⟨b, hb, rfl⟩)

/-- Strictly reducing the third row (`b < u.r`) with any proof `hbq : b ≤ u.q` is a legal
`ChompMove`. -/
theorem chompMove_reduceRow3_of_lt {u : ChompPos} {b : ℕ} (hbq : b ≤ u.q) (hb : b < u.r) :
    ChompMove u (u.reduceRow3 b hbq) := .inr (.inr ⟨b, hb, rfl⟩)

/-- No move is available from `zeroPos`. -/
theorem not_chompMove_zeroPos (v : ChompPos) : ¬ ChompMove zeroPos v := by simp [ChompMove]

/-- Every `ChompMove` weakly decreases the first row length. -/
theorem ChompMove.p_le {u v : ChompPos} (h : ChompMove u v) : v.p ≤ u.p := by
  rcases h with ⟨a, ha, rfl⟩ | ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩
  · simp; omega
  · simp
  · simp

/-- Every `ChompMove` weakly decreases the second row length. -/
theorem ChompMove.q_le {u v : ChompPos} (h : ChompMove u v) : v.q ≤ u.q := by
  rcases h with ⟨a, _, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨b, _, rfl⟩
  · simp
  · simp; omega
  · simp

/-- Every `ChompMove` weakly decreases the third row length. -/
theorem ChompMove.r_le {u v : ChompPos} (h : ChompMove u v) : v.r ≤ u.r := by
  rcases h with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ | ⟨b, hb, rfl⟩
  · simp
  · simp
  · simp; omega

/-- Every `ChompMove` strictly decreases the total number of squares `p + q + r`. -/
theorem sum_lt_of_chompMove {u v : ChompPos} (h : ChompMove u v) :
    v.p + v.q + v.r < u.p + u.q + u.r := by
  rcases h with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ <;> simp <;> omega

/-- If `ChompMove u v` and `v.p < u.p`, then `v` is uniquely the row-1 reduction `u.reduceRow1 v.p`.
-/
theorem ChompMove.eq_reduceRow1_of_p_lt {u v : ChompPos} (h : ChompMove u v) (hp : v.p < u.p) :
    v = u.reduceRow1 v.p := by
  rcases h with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩
  · rfl
  · simp at hp
  · simp at hp

/-- If `ChompMove u v`, `v.p = u.p`, and `v.q < u.q`, then `v` is uniquely the row-2 reduction
`u.reduceRow2 v.q _`. -/
theorem ChompMove.eq_reduceRow2_of_p_eq_of_q_lt {u v : ChompPos} (h : ChompMove u v)
    (hp : v.p = u.p) (hq : v.q < u.q) : v = u.reduceRow2 v.q (hp ▸ v.q_le_p) := by
  rcases h with ⟨a, ha, rfl⟩ | ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩
  · simp at hp; omega
  · rfl
  · simp at hq

/-- If `ChompMove u v`, `v.p = u.p`, and `v.q = u.q`, then `v.r < u.r` and `v` is uniquely the
row-3 reduction `u.reduceRow3 v.r _`. -/
theorem ChompMove.eq_reduceRow3_of_p_eq_of_q_eq {u v : ChompPos} (h : ChompMove u v)
    (hp : v.p = u.p) (hq : v.q = u.q) : v.r < u.r ∧ v = u.reduceRow3 v.r (hq ▸ v.r_le_q) := by
  rcases h with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · simp at hp; omega
  · simp at hq; omega
  · exact ⟨hb, rfl⟩

/-- Moves from `singleRowPos p` strictly reduce `p` to a smaller `singleRowPos a`. -/
theorem chompMove_singleRowPos_iff {p : ℕ} {v : ChompPos} :
    ChompMove (singleRowPos p) v ↔ ∃ a < p, v = singleRowPos a := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases h with ⟨a, ha, rfl⟩ | ⟨a, ha, _⟩ | ⟨b, hb, _⟩
    · refine ⟨a, ha, ?_⟩; ext <;> simp
    · simp at ha
    · simp at hb
  · rintro ⟨a, ha, rfl⟩
    have heq : singleRowPos a = (singleRowPos p).reduceRow1 a := by ext <;> simp
    exact heq ▸ chompMove_reduceRow1 ha

/-- Normal-play game digraph on nonempty three-row Chomp positions `{u : ChompPos // 0 < u.p}`,
whose arcs are legal moves preserving `0 < p` (that is, moves that do not remove the poisoned
square). -/
def nonemptyChompDigraph : Digraph {u : ChompPos // 0 < u.p} where
  Adj u v := ChompMove u.1 v.1
/-- Definitional unfolding of `nonemptyChompDigraph`. -/
lemma nonemptyChompDigraph_def : nonemptyChompDigraph = { Adj := fun u v ↦ ChompMove u.1 v.1 } :=
  rfl
/-- Adjacency characterization in `nonemptyChompDigraph`. -/
@[simp, grind =] theorem nonemptyChompDigraph_adj_iff {u v : {u : ChompPos // 0 < u.p}} :
    nonemptyChompDigraph.Adj u v ↔ ChompMove u.1 v.1 := .rfl

/-- Reverse-move well-foundedness of `nonemptyChompDigraph`, proved via the decreasing measure
`u.1.p + u.1.q + u.1.r`. -/
theorem nonemptyChompDigraph_wellFounded_flip :
    WellFounded (flip nonemptyChompDigraph.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun u : {u : ChompPos // 0 < u.p} ↦
    u.1.p + u.1.q + u.1.r) fun h ↦ sum_lt_of_chompMove h

/-- `nonemptyChompDigraph` is out-locally finite, as the options of any `u` have bounded row
lengths `≤ (u.p, u.q, u.r)`. -/
theorem nonemptyChompDigraph_isOutLocallyFinite :
    nonemptyChompDigraph.IsOutLocallyFinite := by
  intro u
  let f : {v : ChompPos // 0 < v.p} → ℕ × ℕ × ℕ := fun v ↦ (v.1.p, v.1.q, v.1.r)
  have hf : Function.Injective f := fun v₁ v₂ h ↦ by
    simp only [f, Prod.mk.injEq] at h
    exact Subtype.ext (ChompPos.ext h.1 h.2.1 h.2.2)
  have hfin_box : (Set.Iic u.1.p ×ˢ (Set.Iic u.1.q ×ˢ Set.Iic u.1.r)).Finite :=
    (Set.finite_le_nat u.1.p).prod ((Set.finite_le_nat u.1.q).prod (Set.finite_le_nat u.1.r))
  refine (hfin_box.subset ?_).of_finite_image hf.injOn
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨hv.p_le, hv.q_le, hv.r_le⟩

/-- `singleRowPos 1` (`[1, 0, 0]`) is the unique sink of `nonemptyChompDigraph`. -/
@[simp] theorem nonemptyChompDigraph_isSink_iff {u : {u : ChompPos // 0 < u.p}} :
    nonemptyChompDigraph.IsSink u ↔ u.1 = singleRowPos 1 := by
  refine ⟨fun hs ↦ ?_, fun hu v hv ↦ ?_⟩
  · have hp_pos : 0 < u.1.p := u.2
    have hp1 : u.1.p = 1 := by
      by_contra hne
      exact hs ⟨u.1.reduceRow1 1, Nat.zero_lt_one⟩ (chompMove_reduceRow1 (by omega))
    have hq0 : u.1.q = 0 := by
      by_contra hne
      exact hs ⟨u.1.reduceRow2 0 (Nat.zero_le _), hp_pos⟩
        (chompMove_reduceRow2_of_lt (Nat.zero_le _) (Nat.pos_of_ne_zero hne))
    exact eq_singleRowPos_iff.mpr ⟨hp1, hq0⟩
  · rw [nonemptyChompDigraph_adj_iff, hu, chompMove_singleRowPos_iff] at hv
    obtain ⟨a, ha, hveq⟩ := hv
    have ha0 : a = 0 := by omega
    have hvp : v.1.p = 0 := by simp [hveq, ha0]
    exact absurd v.2 (by omega)

/-- A three-row Chomp position `u` is a P-position if `0 < u.p` and `⟨u, h⟩` is a P-position in
`nonemptyChompDigraph`. -/
def IsPPos (u : ChompPos) : Prop :=
  if h : 0 < u.p then
    nonemptyChompDigraph.IsPPosition nonemptyChompDigraph_wellFounded_flip ⟨u, h⟩
  else False

/-- Definitional unfolding of `IsPPos`. -/
lemma isPPos_def (u : ChompPos) :
    IsPPos u = if h : 0 < u.p then
      nonemptyChompDigraph.IsPPosition nonemptyChompDigraph_wellFounded_flip ⟨u, h⟩ else False :=
  rfl

/-- A three-row Chomp position `u` is an N-position if either `u = zeroPos` (`u.p = 0`, poisoned
square already taken) or `⟨u, h⟩` is an N-position in `nonemptyChompDigraph`. -/
def IsNPos (u : ChompPos) : Prop :=
  if h : 0 < u.p then
    nonemptyChompDigraph.IsNPosition nonemptyChompDigraph_wellFounded_flip ⟨u, h⟩
  else True

/-- Definitional unfolding of `IsNPos`. -/
lemma isNPos_def (u : ChompPos) :
    IsNPos u = if h : 0 < u.p then
      nonemptyChompDigraph.IsNPosition nonemptyChompDigraph_wellFounded_flip ⟨u, h⟩ else True :=
  rfl

/-- `zeroPos` is not a P-position. -/
@[simp, grind .] theorem not_isPPos_zeroPos : ¬ IsPPos zeroPos := by simp [IsPPos]
/-- `zeroPos` is an N-position. -/
@[simp, grind .] theorem isNPos_zeroPos : IsNPos zeroPos := by simp [IsNPos]

/-- Every P-position has positive first-row length (`0 < u.p`). -/
theorem IsPPos.p_pos {u : ChompPos} (hu : IsPPos u) : 0 < u.p := by
  rw [isPPos_def] at hu; split_ifs at hu with h; exact h

/-- Compatibility of `nonemptyChompDigraph.IsPPosition` with `IsPPos`. -/
@[simp] theorem nonemptyChompDigraph_isPPosition_iff (u : {u : ChompPos // 0 < u.p}) :
    nonemptyChompDigraph.IsPPosition nonemptyChompDigraph_wellFounded_flip u ↔ IsPPos u.1 := by
  rw [isPPos_def, dite_eq_left u.2]

/-- Compatibility of `nonemptyChompDigraph.IsNPosition` with `IsNPos`. -/
@[simp] theorem nonemptyChompDigraph_isNPosition_iff (u : {u : ChompPos // 0 < u.p}) :
    nonemptyChompDigraph.IsNPosition nonemptyChompDigraph_wellFounded_flip u ↔ IsNPos u.1 := by
  rw [isNPos_def, dite_eq_left u.2]

/-- A three-row Chomp position `u` is an N-position if and only if it is not a P-position. -/
theorem isNPos_iff_not_isPPos {u : ChompPos} : IsNPos u ↔ ¬ IsPPos u := by
  rw [isNPos_def, isPPos_def]
  split_ifs with h
  · exact Digraph.isNPosition_iff_not_isPPosition
  · simp

/-- Negating `IsPPos u` is equivalent to `IsNPos u`. -/
theorem not_isPPos_iff_isNPos {u : ChompPos} : ¬ IsPPos u ↔ IsNPos u :=
  isNPos_iff_not_isPPos.symm

/-- Recursive characterization of `IsPPos`: `u` is a P-position if and only if `0 < u.p` and no
legal `ChompMove` from `u` leads to a P-position. -/
theorem isPPos_iff {u : ChompPos} :
    IsPPos u ↔ 0 < u.p ∧ ∀ v : ChompPos, ChompMove u v → ¬ IsPPos v := by
  by_cases hu : 0 < u.p
  · rw [isPPos_def, dite_eq_left hu, Digraph.isPPosition_iff]
    refine ⟨fun hall ↦ ⟨hu, fun v huv hPv ↦ hall ⟨v, hPv.p_pos⟩ huv
        ((nonemptyChompDigraph_isPPosition_iff ⟨v, hPv.p_pos⟩).mpr hPv)⟩,
      fun ⟨_, hall⟩ v huv hPv ↦ hall v.1 huv
        ((nonemptyChompDigraph_isPPosition_iff v).mp hPv)⟩
  · exact ⟨fun hP ↦ absurd hP.p_pos hu, fun ⟨h, _⟩ ↦ absurd h hu⟩

/-- When `0 < u.p`, `u` is an N-position if and only if some legal `ChompMove` from `u` leads to a
P-position. -/
theorem isNPos_iff_of_pos {u : ChompPos} (hu : 0 < u.p) :
    IsNPos u ↔ ∃ v : ChompPos, ChompMove u v ∧ IsPPos v := by
  rw [isNPos_iff_not_isPPos, isPPos_iff]
  push Not
  exact ⟨fun h ↦ h hu, fun ⟨v, huv, hPv⟩ _ ↦ ⟨v, huv, hPv⟩⟩

/-- No legal move from a P-position leads to another P-position. -/
theorem not_isPPos_of_chompMove {u v : ChompPos} (hu : IsPPos u) (huv : ChompMove u v) :
    ¬ IsPPos v := (isPPos_iff.mp hu).2 v huv

/-- Every option of a P-position is an N-position. -/
theorem isNPos_of_chompMove {u v : ChompPos} (hu : IsPPos u) (huv : ChompMove u v) :
    IsNPos v := isNPos_iff_not_isPPos.mpr (not_isPPos_of_chompMove hu huv)

/-- Among the single-row positions `[p, 0, 0]`, `[1, 0, 0]` is the unique P-position. -/
@[simp, grind =] theorem isPPos_singleRowPos_iff {p : ℕ} : IsPPos (singleRowPos p) ↔ p = 1 := by
  have h1 : IsPPos (singleRowPos 1) := by
    rw [← nonemptyChompDigraph_isPPosition_iff ⟨singleRowPos 1, Nat.zero_lt_one⟩]
    exact Digraph.isPPosition_of_isSink (nonemptyChompDigraph_isSink_iff.mpr rfl)
  refine ⟨fun hp ↦ ?_, fun h ↦ h ▸ h1⟩
  have hpos : 0 < p := hp.p_pos
  by_contra hne
  exact not_isPPos_of_chompMove hp (chompMove_singleRowPos_iff.mpr ⟨1, by omega, rfl⟩) h1

/-- A legal move from `u` to `v` is a winning move when `v` is a P-position. -/
def IsWinningMove (u v : ChompPos) : Prop := ChompMove u v ∧ IsPPos v
/-- Definitional unfolding of `IsWinningMove`. -/
lemma isWinningMove_def (u v : ChompPos) : IsWinningMove u v = (ChompMove u v ∧ IsPPos v) := rfl
/-- Characterization of `IsWinningMove`. -/
@[simp, grind =] theorem isWinningMove_iff {u v : ChompPos} :
    IsWinningMove u v ↔ ChompMove u v ∧ IsPPos v := .rfl

/-! ### 3. `3 × n` Matrix–Position Equivalence and Three-Row Strategy-Stealing -/

/-- Canonical embedding of a three-row Chomp position `u = [p, q, r]` as a `3 × n` binary Chomp
matrix whose three rows begin with `u.p`, `u.q`, and `u.r` ones (truncated to `n` columns). -/
def ChompPos.toMatrix (u : ChompPos) (n : ℕ) : Matrix (Fin 3) (Fin n) (Fin 2) :=
  Matrix.of fun i j ↦
    match i with
    | ⟨0, _⟩ => if (j : ℕ) < u.p then 1 else 0
    | ⟨1, _⟩ => if (j : ℕ) < u.q then 1 else 0
    | ⟨2, _⟩ => if (j : ℕ) < u.r then 1 else 0

/-- Definitional unfolding of `ChompPos.toMatrix`. -/
lemma toMatrix_def (u : ChompPos) (n : ℕ) :
    u.toMatrix n = Matrix.of fun i j ↦ match i with
      | ⟨0, _⟩ => if (j : ℕ) < u.p then 1 else 0
      | ⟨1, _⟩ => if (j : ℕ) < u.q then 1 else 0
      | ⟨2, _⟩ => if (j : ℕ) < u.r then 1 else 0 := rfl

/-- Row-0 entry of `u.toMatrix n`. -/
@[simp, grind =] theorem toMatrix_apply_zero (u : ChompPos) (n : ℕ) (j : Fin n) :
    u.toMatrix n 0 j = if (j : ℕ) < u.p then 1 else 0 := rfl
/-- Row-1 entry of `u.toMatrix n`. -/
@[simp, grind =] theorem toMatrix_apply_one (u : ChompPos) (n : ℕ) (j : Fin n) :
    u.toMatrix n 1 j = if (j : ℕ) < u.q then 1 else 0 := rfl
/-- Row-2 entry of `u.toMatrix n`. -/
@[simp, grind =] theorem toMatrix_apply_two (u : ChompPos) (n : ℕ) (j : Fin n) :
    u.toMatrix n 2 j = if (j : ℕ) < u.r then 1 else 0 := rfl

/-- Embedding `rectPos n` into `3 × n` matrices recovers `chompInitialMatrix 3 n`. -/
@[simp] theorem rectPos_toMatrix (n : ℕ) : (rectPos n).toMatrix n = chompInitialMatrix 3 n := by
  refine Matrix.ext fun i j ↦ ?_
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · change (if (j : ℕ) < n then (1 : Fin 2) else 0) = 1; exact ite_eq_left j.isLt
  · change (if (j : ℕ) < n then (1 : Fin 2) else 0) = 1; exact ite_eq_left j.isLt
  · change (if (j : ℕ) < n then (1 : Fin 2) else 0) = 1; exact ite_eq_left j.isLt
  · omega

private lemma eq_of_forall_fin_lt_iff {a b n : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (h : ∀ j : Fin n, ((j : ℕ) < a ↔ (j : ℕ) < b)) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact Nat.lt_irrefl a ((h ⟨a, hab.trans_le hb⟩).mpr hab)
  · exact Nat.lt_irrefl b ((h ⟨b, hba.trans_le ha⟩).mp hba)

private lemma ite_one_zero_eq_iff {P Q : Prop} [Decidable P] [Decidable Q] :
    (if P then (1 : Fin 2) else 0) = (if Q then 1 else 0) ↔ (P ↔ Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- `ChompPos.toMatrix` is injective on positions whose first-row length is at most `n`. -/
theorem toMatrix_inj_of_le {u v : ChompPos} {n : ℕ} (hu : u.p ≤ n) (hv : v.p ≤ n)
    (h : u.toMatrix n = v.toMatrix n) : u = v :=
  ChompPos.ext
    (eq_of_forall_fin_lt_iff hu hv fun j ↦
      ite_one_zero_eq_iff.mp (by simpa using congr_fun (congr_fun h 0) j))
    (eq_of_forall_fin_lt_iff (u.q_le_p.trans hu) (v.q_le_p.trans hv) fun j ↦
      ite_one_zero_eq_iff.mp (by simpa using congr_fun (congr_fun h 1) j))
    (eq_of_forall_fin_lt_iff (u.r_le_p.trans hu) (v.r_le_p.trans hv) fun j ↦
      ite_one_zero_eq_iff.mp (by simpa using congr_fun (congr_fun h 2) j))

/-- When `u.p ≤ n`, `u.toMatrix n` contains the poisoned square if and only if `0 < u.p`. -/
theorem hasPoisonedSquare_toMatrix_iff_of_le {u : ChompPos} {n : ℕ} (hun : u.p ≤ n) :
    HasPoisonedSquare (u.toMatrix n) ↔ 0 < u.p := by
  rw [hasPoisonedSquare_iff]
  refine ⟨fun ⟨_, hn, h00⟩ ↦ ?_, fun hup ↦ ⟨by omega, by omega, ?_⟩⟩
  · change u.toMatrix n 0 ⟨0, hn⟩ = 1 at h00
    rw [toMatrix_apply_zero] at h00
    split_ifs at h00 with h
    · exact h
    · exact absurd h00 zero_ne_one
  · change u.toMatrix n 0 ⟨0, by omega⟩ = 1
    rw [toMatrix_apply_zero]
    exact ite_eq_left hup

/-- Legal moves in row `0` of `u.toMatrix n` correspond to column indices `< u.p`. -/
theorem isLegalMatrixMove_toMatrix_zero_iff {u : ChompPos} {n : ℕ} {j : Fin n} :
    IsLegalMatrixMove (u.toMatrix n) 0 j ↔ (j : ℕ) < u.p := by
  rw [isLegalMatrixMove_iff, toMatrix_apply_zero]; by_cases h : (j : ℕ) < u.p <;> simp [h]

/-- Legal moves in row `1` of `u.toMatrix n` correspond to column indices `< u.q`. -/
theorem isLegalMatrixMove_toMatrix_one_iff {u : ChompPos} {n : ℕ} {j : Fin n} :
    IsLegalMatrixMove (u.toMatrix n) 1 j ↔ (j : ℕ) < u.q := by
  rw [isLegalMatrixMove_iff, toMatrix_apply_one]; by_cases h : (j : ℕ) < u.q <;> simp [h]

/-- Legal moves in row `2` of `u.toMatrix n` correspond to column indices `< u.r`. -/
theorem isLegalMatrixMove_toMatrix_two_iff {u : ChompPos} {n : ℕ} {j : Fin n} :
    IsLegalMatrixMove (u.toMatrix n) 2 j ↔ (j : ℕ) < u.r := by
  rw [isLegalMatrixMove_iff, toMatrix_apply_two]; by_cases h : (j : ℕ) < u.r <;> simp [h]

/-- Forward map sending a legal matrix move on `u.toMatrix n` to the resulting `ChompPos` option of
`u`. -/
def matrixMoveToChompMove {u : ChompPos} {n : ℕ} :
    {ij : Fin 3 × Fin n // IsLegalMatrixMove (u.toMatrix n) ij.1 ij.2} →
      {v : ChompPos // ChompMove u v}
  | ⟨(⟨0, _⟩, j), hij⟩ =>
    ⟨u.reduceRow1 j, by exact chompMove_reduceRow1 (isLegalMatrixMove_toMatrix_zero_iff.mp hij)⟩
  | ⟨(⟨1, _⟩, j), hij⟩ =>
    ⟨u.reduceRow2 j (by exact (isLegalMatrixMove_toMatrix_one_iff.mp hij).le.trans u.q_le_p),
      by exact chompMove_reduceRow2_of_lt _ (isLegalMatrixMove_toMatrix_one_iff.mp hij)⟩
  | ⟨(⟨2, _⟩, j), hij⟩ =>
    ⟨u.reduceRow3 j (by exact (isLegalMatrixMove_toMatrix_two_iff.mp hij).le.trans u.r_le_q),
      by exact chompMove_reduceRow3_of_lt _ (isLegalMatrixMove_toMatrix_two_iff.mp hij)⟩

/-- Inverse map sending a `ChompMove` option of `u` (when `u.p ≤ n`) to the unique legal matrix
move on `u.toMatrix n` producing it. -/
def chompMoveToMatrixMove {u : ChompPos} {n : ℕ} (hun : u.p ≤ n)
    (v : {v : ChompPos // ChompMove u v}) :
    {ij : Fin 3 × Fin n // IsLegalMatrixMove (u.toMatrix n) ij.1 ij.2} :=
  if hp : v.1.p < u.p then
    ⟨(0, ⟨v.1.p, by omega⟩), by exact isLegalMatrixMove_toMatrix_zero_iff.mpr hp⟩
  else if hq : v.1.q < u.q then
    ⟨(1, ⟨v.1.q, by have := u.q_le_p; omega⟩), by exact isLegalMatrixMove_toMatrix_one_iff.mpr hq⟩
  else
    ⟨(2, ⟨v.1.r, by
        have hp_eq : v.1.p = u.p := le_antisymm v.2.p_le (not_lt.mp hp)
        have hq_eq : v.1.q = u.q := le_antisymm v.2.q_le (not_lt.mp hq)
        have hr := (v.2.eq_reduceRow3_of_p_eq_of_q_eq hp_eq hq_eq).1
        have := u.r_le_p; omega⟩),
      by
        have hp_eq : v.1.p = u.p := le_antisymm v.2.p_le (not_lt.mp hp)
        have hq_eq : v.1.q = u.q := le_antisymm v.2.q_le (not_lt.mp hq)
        exact isLegalMatrixMove_toMatrix_two_iff.mpr
          (v.2.eq_reduceRow3_of_p_eq_of_q_eq hp_eq hq_eq).1⟩

/-- Explicit computable bijection between legal matrix moves on `u.toMatrix n` and legal
three-row `ChompMove` options of `u` when `u.p ≤ n`. -/
def matrixMoveEquivChompMove {u : ChompPos} {n : ℕ} (hun : u.p ≤ n) :
    {ij : Fin 3 × Fin n // IsLegalMatrixMove (u.toMatrix n) ij.1 ij.2} ≃
      {v : ChompPos // ChompMove u v} where
  toFun := matrixMoveToChompMove
  invFun := chompMoveToMatrixMove hun
  left_inv := by
    rintro ⟨⟨⟨_ | _ | _ | i, hi⟩, j⟩, hij⟩
    · have hj : (j : ℕ) < u.p := isLegalMatrixMove_toMatrix_zero_iff.mp hij
      unfold matrixMoveToChompMove chompMoveToMatrixMove; dsimp only
      split_ifs with hp
      · exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
      · exact absurd hj hp
      · exact absurd hj hp
    · have hj : (j : ℕ) < u.q := isLegalMatrixMove_toMatrix_one_iff.mp hij
      unfold matrixMoveToChompMove chompMoveToMatrixMove; dsimp only
      split_ifs with hp hq
      · exact absurd hp (Nat.lt_irrefl u.p)
      · exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
      · exact absurd hj hq
    · have hj : (j : ℕ) < u.r := isLegalMatrixMove_toMatrix_two_iff.mp hij
      unfold matrixMoveToChompMove chompMoveToMatrixMove; dsimp only
      split_ifs with hp hq
      · exact absurd hp (Nat.lt_irrefl u.p)
      · exact absurd hq (Nat.lt_irrefl u.q)
      · exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
    · omega
  right_inv := by
    rintro ⟨v, hv⟩
    unfold chompMoveToMatrixMove
    split_ifs with hp hq
    · exact Subtype.ext (hv.eq_reduceRow1_of_p_lt hp).symm
    · exact Subtype.ext (hv.eq_reduceRow2_of_p_eq_of_q_lt (le_antisymm hv.p_le (not_lt.mp hp))
        hq).symm
    · exact Subtype.ext (hv.eq_reduceRow3_of_p_eq_of_q_eq (le_antisymm hv.p_le (not_lt.mp hp))
        (le_antisymm hv.q_le (not_lt.mp hq))).2.symm

/-- Applying a legal matrix move `ij` to `u.toMatrix n` produces the matrix of the corresponding
three-row position `matrixMoveEquivChompMove hun ij`. -/
@[simp]
theorem applyMatrixMove_toMatrix {u : ChompPos} {n : ℕ} (hun : u.p ≤ n)
    (ij : {ij : Fin 3 × Fin n // IsLegalMatrixMove (u.toMatrix n) ij.1 ij.2}) :
    applyMatrixMove (u.toMatrix n) ij.1.1 ij.1.2 =
      ((matrixMoveEquivChompMove hun ij).1).toMatrix n := by
  rcases ij with ⟨⟨⟨_ | _ | _ | i, hi⟩, j⟩, hij⟩
  · refine Matrix.ext fun r c ↦ ?_; rcases r with ⟨_ | _ | _ | r, hr⟩
    · change applyMatrixMove (u.toMatrix n) 0 j 0 c = (u.reduceRow1 j).toMatrix n 0 c
      simp only [applyMatrixMove_apply, toMatrix_apply_zero, reduceRow1_p, Fin.le_def]
      have hj : (j : ℕ) < u.p := isLegalMatrixMove_toMatrix_zero_iff.mp hij
      by_cases h₁ : (j : ℕ) ≤ c <;> by_cases h₂ : (c : ℕ) < u.p <;>
        by_cases h₃ : (c : ℕ) < j <;> simp [h₁, h₂, h₃] <;> omega
    · change applyMatrixMove (u.toMatrix n) 0 j 1 c = (u.reduceRow1 j).toMatrix n 1 c
      simp only [applyMatrixMove_apply, toMatrix_apply_one, reduceRow1_q, Fin.le_def]
      by_cases h₁ : (j : ℕ) ≤ c <;> by_cases h₂ : (c : ℕ) < u.q <;>
        by_cases h₃ : (c : ℕ) < min (j : ℕ) u.q <;> simp [h₁, h₂, h₃] <;> omega
    · change applyMatrixMove (u.toMatrix n) 0 j 2 c = (u.reduceRow1 j).toMatrix n 2 c
      simp only [applyMatrixMove_apply, toMatrix_apply_two, reduceRow1_r, Fin.le_def]
      by_cases h₁ : (j : ℕ) ≤ c <;> by_cases h₂ : (c : ℕ) < u.r <;>
        by_cases h₃ : (c : ℕ) < min (j : ℕ) u.r <;> simp [h₁, h₂, h₃] <;> omega
    · omega
  · refine Matrix.ext fun r c ↦ ?_; rcases r with ⟨_ | _ | _ | r, hr⟩
    · change applyMatrixMove (u.toMatrix n) 1 j 0 c = (u.reduceRow2 j _).toMatrix n 0 c
      have hnot : ¬ ((1 : Fin 3) ≤ 0 ∧ j ≤ c) := fun h ↦ absurd h.1 (by decide)
      rw [applyMatrixMove_apply, ite_eq_right hnot, toMatrix_apply_zero, toMatrix_apply_zero,
        reduceRow2_p]
    · change applyMatrixMove (u.toMatrix n) 1 j 1 c = (u.reduceRow2 j _).toMatrix n 1 c
      simp only [applyMatrixMove_apply, toMatrix_apply_one, reduceRow2_q, le_rfl, true_and,
        Fin.le_def]
      have hj : (j : ℕ) < u.q := isLegalMatrixMove_toMatrix_one_iff.mp hij
      by_cases h₁ : (j : ℕ) ≤ c <;> by_cases h₂ : (c : ℕ) < u.q <;>
        by_cases h₃ : (c : ℕ) < j <;> simp [h₁, h₂, h₃] <;> omega
    · change applyMatrixMove (u.toMatrix n) 1 j 2 c = (u.reduceRow2 j _).toMatrix n 2 c
      have h12 : (1 : Fin 3) ≤ 2 := by decide
      simp only [applyMatrixMove_apply, toMatrix_apply_two, reduceRow2_r, h12, true_and,
        Fin.le_def]
      by_cases h₁ : (j : ℕ) ≤ c <;> by_cases h₂ : (c : ℕ) < u.r <;>
        by_cases h₃ : (c : ℕ) < min (j : ℕ) u.r <;> simp [h₁, h₂, h₃] <;> omega
    · omega
  · refine Matrix.ext fun r c ↦ ?_; rcases r with ⟨_ | _ | _ | r, hr⟩
    · change applyMatrixMove (u.toMatrix n) 2 j 0 c = (u.reduceRow3 j _).toMatrix n 0 c
      have hnot : ¬ ((2 : Fin 3) ≤ 0 ∧ j ≤ c) := fun h ↦ absurd h.1 (by decide)
      rw [applyMatrixMove_apply, ite_eq_right hnot, toMatrix_apply_zero, toMatrix_apply_zero,
        reduceRow3_p]
    · change applyMatrixMove (u.toMatrix n) 2 j 1 c = (u.reduceRow3 j _).toMatrix n 1 c
      have hnot : ¬ ((2 : Fin 3) ≤ 1 ∧ j ≤ c) := fun h ↦ absurd h.1 (by decide)
      rw [applyMatrixMove_apply, ite_eq_right hnot, toMatrix_apply_one, toMatrix_apply_one,
        reduceRow3_q]
    · change applyMatrixMove (u.toMatrix n) 2 j 2 c = (u.reduceRow3 j _).toMatrix n 2 c
      simp only [applyMatrixMove_apply, toMatrix_apply_two, reduceRow3_r, le_rfl, true_and,
        Fin.le_def]
      have hj : (j : ℕ) < u.r := isLegalMatrixMove_toMatrix_two_iff.mp hij
      by_cases h₁ : (j : ℕ) ≤ c <;> by_cases h₂ : (c : ℕ) < u.r <;>
        by_cases h₃ : (c : ℕ) < j <;> simp [h₁, h₂, h₃] <;> omega
    · omega
  · omega

/-- Every option returned by `matrixMoveEquivChompMove hun` maintains `p ≤ n`. -/
theorem matrixMoveEquivChompMove_p_le {u : ChompPos} {n : ℕ} (hun : u.p ≤ n)
    (ij : {ij : Fin 3 × Fin n // IsLegalMatrixMove (u.toMatrix n) ij.1 ij.2}) :
    ((matrixMoveEquivChompMove hun ij).1).p ≤ n :=
  (matrixMoveEquivChompMove hun ij).2.p_le.trans hun

/-- **Matrix–Position P-Position Equivalence.** For every three-row Chomp position `u` with
`u.p ≤ n`, `u.toMatrix n` is a Chomp matrix P-position if and only if `u` is a `ChompPos`
P-position. -/
theorem isChompMatrixPPos_toMatrix_iff {u : ChompPos} {n : ℕ} (hun : u.p ≤ n) :
    IsChompMatrixPPos (u.toMatrix n) ↔ IsPPos u := by
  suffices ∀ s : ℕ, ∀ v : ChompPos, v.p + v.q + v.r = s → v.p ≤ n →
      (IsChompMatrixPPos (v.toMatrix n) ↔ IsPPos v) from
    this (u.p + u.q + u.r) u rfl hun
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro v hsum hvn
    rw [isChompMatrixPPos_iff_forall_move, isPPos_iff, hasPoisonedSquare_toMatrix_iff_of_le hvn]
    refine and_congr_right fun _ ↦ ⟨fun hall w hvw ↦ ?_, fun hall p q hleg ↦ ?_⟩
    · let ij := (matrixMoveEquivChompMove hvn).symm ⟨w, hvw⟩
      have hmat : applyMatrixMove (v.toMatrix n) ij.1.1 ij.1.2 = w.toMatrix n := by
        rw [applyMatrixMove_toMatrix hvn ij, Equiv.apply_symm_apply]
      exact (ih (w.p + w.q + w.r) (hsum ▸ sum_lt_of_chompMove hvw) w rfl
        (hvw.p_le.trans hvn)).not.mp (hmat ▸ hall ij.1.1 ij.1.2 ij.2)
    · let w := matrixMoveEquivChompMove hvn ⟨(p, q), hleg⟩
      rw [show applyMatrixMove (v.toMatrix n) p q = w.1.toMatrix n from
        applyMatrixMove_toMatrix hvn ⟨(p, q), hleg⟩]
      exact (ih (w.1.p + w.1.q + w.1.r) (hsum ▸ sum_lt_of_chompMove w.2) w.1 rfl
        (matrixMoveEquivChompMove_p_le hvn ⟨(p, q), hleg⟩)).not.mpr (hall w.1 w.2)

/-- **Matrix–Position N-Position Equivalence.** For every three-row Chomp position `u` with
`u.p ≤ n`, `u.toMatrix n` is a Chomp matrix N-position if and only if `u` is a `ChompPos`
N-position. -/
theorem isChompMatrixNPos_toMatrix_iff {u : ChompPos} {n : ℕ} (hun : u.p ≤ n) :
    IsChompMatrixNPos (u.toMatrix n) ↔ IsNPos u := by
  rw [isChompMatrixNPos_iff_not_isChompMatrixPPos, isNPos_iff_not_isPPos,
    isChompMatrixPPos_toMatrix_iff hun]

/-- **Three-Row Strategy-Stealing.** For every positive integer `k`, the three-row rectangle
`[k, k, k]` (`rectPos k`) is an N-position. -/
theorem isNPos_rectPos {k : ℕ} (hk : 0 < k) : IsNPos (rectPos k) := by
  rw [← isChompMatrixNPos_toMatrix_iff (rectPos_p k).le, rectPos_toMatrix]
  exact isChompMatrixNPos_initial (by omega) hk (by omega)

/-- **Three-Row Strategy-Stealing.** For every positive integer `k`, the three-row rectangle
`[k, k, k]` (`rectPos k`) is not a P-position. -/
theorem not_isPPos_rectPos {k : ℕ} (hk : 0 < k) : ¬ IsPPos (rectPos k) :=
  not_isPPos_iff_isNPos.mpr (isNPos_rectPos hk)

/-- Explicit bijection between winning opening matrix moves on `chompInitialMatrix 3 n` and
winning opening `ChompPos` moves from `rectPos n`. -/
def winningMatrixMoveEquivWinningMove (n : ℕ) :
    {ij : Fin 3 × Fin n // IsWinningMatrixMove (chompInitialMatrix 3 n) ij.1 ij.2} ≃
      {v : ChompPos // IsWinningMove (rectPos n) v} where
  toFun := fun ⟨ij, hleg, hP⟩ ↦
    let ij' : {ij : Fin 3 × Fin n // IsLegalMatrixMove ((rectPos n).toMatrix n) ij.1 ij.2} :=
      ⟨ij, by rwa [rectPos_toMatrix]⟩
    let v := matrixMoveEquivChompMove (rectPos_p n).le ij'
    ⟨v.1, v.2, by
      have h1 : applyMatrixMove (chompInitialMatrix 3 n) ij.1 ij.2 =
          applyMatrixMove ((rectPos n).toMatrix n) ij.1 ij.2 := by rw [rectPos_toMatrix]
      have h2 : applyMatrixMove ((rectPos n).toMatrix n) ij.1 ij.2 = v.1.toMatrix n :=
        applyMatrixMove_toMatrix (rectPos_p n).le ij'
      exact (isChompMatrixPPos_toMatrix_iff
        (matrixMoveEquivChompMove_p_le (rectPos_p n).le ij')).mp ((h1.trans h2) ▸ hP)⟩
  invFun := fun ⟨v, hmv, hPv⟩ ↦
    let ij' := (matrixMoveEquivChompMove (rectPos_p n).le).symm ⟨v, hmv⟩
    let ij0 : Fin 3 × Fin n := ij'.1
    ⟨ij0, by have hleg : IsLegalMatrixMove ((rectPos n).toMatrix n) ij0.1 ij0.2 := ij'.2
             rwa [rectPos_toMatrix] at hleg,
      by
        have h1 : applyMatrixMove (chompInitialMatrix 3 n) ij0.1 ij0.2 =
            applyMatrixMove ((rectPos n).toMatrix n) ij0.1 ij0.2 := by rw [rectPos_toMatrix]
        have h2 : applyMatrixMove ((rectPos n).toMatrix n) ij0.1 ij0.2 =
            ((matrixMoveEquivChompMove (rectPos_p n).le ij').1).toMatrix n :=
          applyMatrixMove_toMatrix (rectPos_p n).le ij'
        have h3 : ((matrixMoveEquivChompMove (rectPos_p n).le ij').1).toMatrix n = v.toMatrix n :=
          congr_arg (fun w ↦ (Subtype.val w).toMatrix n)
            ((matrixMoveEquivChompMove (rectPos_p n).le).apply_symm_apply ⟨v, hmv⟩)
        rw [h1, h2, h3]
        exact (isChompMatrixPPos_toMatrix_iff (hmv.p_le.trans (rectPos_p n).le)).mpr hPv⟩
  left_inv := by
    rintro ⟨ij, hleg, hP⟩; apply Subtype.ext; dsimp only
    exact congr_arg Subtype.val
      ((matrixMoveEquivChompMove (rectPos_p n).le).symm_apply_apply ⟨ij, by rwa [rectPos_toMatrix]⟩)
  right_inv := by
    rintro ⟨v, hmv, hPv⟩; apply Subtype.ext; dsimp only
    exact congr_arg Subtype.val
      ((matrixMoveEquivChompMove (rectPos_p n).le).apply_symm_apply ⟨v, hmv⟩)

private lemma existsUnique_iff_of_subtype_equiv {α β : Type*} {P : α → Prop} {Q : β → Prop}
    (e : {x : α // P x} ≃ {y : β // Q y}) : (∃! x : α, P x) ↔ (∃! y : β, Q y) := by
  refine ⟨fun ⟨x, hx, huniq⟩ ↦ ⟨(e ⟨x, hx⟩).1, (e ⟨x, hx⟩).2, fun y' hy' ↦ ?_⟩,
    fun ⟨y, hy, huniq⟩ ↦ ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2, fun x' hx' ↦ ?_⟩⟩
  · have hsub : e.symm ⟨y', hy'⟩ = ⟨x, hx⟩ := Subtype.ext (huniq _ (e.symm ⟨y', hy'⟩).2)
    exact congr_arg Subtype.val ((e.apply_symm_apply ⟨y', hy'⟩).symm.trans (congr_arg e hsub))
  · have hsub : e ⟨x', hx'⟩ = ⟨y, hy⟩ := Subtype.ext (huniq _ (e ⟨x', hx'⟩).2)
    exact congr_arg Subtype.val
      ((e.symm_apply_apply ⟨x', hx'⟩).symm.trans (congr_arg e.symm hsub))

/-- Uniqueness of a winning opening matrix move on `chompInitialMatrix 3 n` is equivalent to
uniqueness of a winning opening `ChompPos` move from `rectPos n`. -/
theorem existsUnique_isWinningMatrixMove_iff (n : ℕ) :
    (∃! ij : Fin 3 × Fin n, IsWinningMatrixMove (chompInitialMatrix 3 n) ij.1 ij.2) ↔
      (∃! v : ChompPos, IsWinningMove (rectPos n) v) :=
  existsUnique_iff_of_subtype_equiv (winningMatrixMoveEquivWinningMove n)

end Papers.arxiv_2605_23837
