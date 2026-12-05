module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aled Williams, "Measuring Sudoku
   Difficulty: Formulation, Propagation and Uniqueness Certification", arXiv:2610.37411,
   https://arxiv.org/abs/2610.37411. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37411.SudokuDefs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Natural Cell-Value Formulations and Continuous Relaxations

Formalization of the natural cell-value MILP formulations, uniqueness exclusion variants, and
continuous LP relaxations from Williams (`arXiv:2610.37411`):
- Natural cell values `z_{ij} ∈ {1, ..., 9}` with peer-pair linearization (`|E| = 810`),
  model dimensions, feasibility equivalence with valid completions, and cell-witness reference
  exclusion (`prop_cellWitness_exclude`).
- Ordering exclusion over row pairs `E_R` (`|E_R| = 324`) and all peer pairs `E` (`prop_order`),
  established via row-rank recovery of digit values from pairwise row orderings.
- Continuous LP relaxation projections onto the clue-consistent box `B(P)` (`prop_box`) for the
  completion model and all three certification variants, together with explicit pair-slack
  identities, orientation independence of disagreement terms, and generalized `{1, ..., q}`
  interval nonemptiness.
- Unit-sum valid inequalities (`45`), the constant-`5` counterexample demonstrating their
  insufficiency alone, and row-rank equalities forcing every row sum to `45` even in the
  fractional LP relaxation.

## Main declarations

- `NaturalCellVar`, `PairOrderVar`, `CellWitnessVar`, `naturalCellValOfGrid`,
  `naturalOrderOfGrid`, `NaturalPairConstraints`, `NaturalCompletionFeasible`,
  `naturalCompletionFeasible_iff_isCompletion`, `isIntegralNaturalVar_iff_forall`,
  `naturalCompletionModel_dims`, `exists_naturalOrder_naturalCompletionFeasible`,
  `naturalCompletionFeasible_equiv_isCompletion`.
- `IsBinaryCellWitness`, `NaturalCellWitnessConstraints`, `prop_cellWitness_exclude`,
  `NaturalCellWitnessFeasible`, `naturalCellWitnessFeasible_infeasible_iff_hasUniqueCompletion`.
- `orderExclusionTerm`, `RowOrderExclusion`, `AllOrderExclusion`, `row_val_eq_card_lt`,
  `prop_order`.
- `ClueConsistentBox`, `NaturalCompletionLPFeasible`, `NaturalCellWitnessLPFeasible`,
  `NaturalRowOrderLPFeasible`, `NaturalAllOrderLPFeasible`, `pair_slacks_nonneg`,
  `order_disagreement_orientation_indep`, `generalized_pair_interval_nonempty`, `prop_box`,
  `prop_box_feasible_when_unique`.
- `UnitSums45`, `IsCompletedGrid.unitSums45`, `constantFiveGrid`,
  `constantFiveGrid_unitSums45_not_sudoku`, `RowRankConstraints`,
  `IsCompletedGrid.rowRankConstraints`, `rowRankConstraints_row_sum_eq_45`.

## Source correspondence

- Section 4.2 (`eq:pair1`--`eq:some`), Section 4.3 (`sec:order`, `prop:order`), Section 4.4
  (`sec:relaxation`, `prop:box`, `eq:ranks`), and Appendix A.1 (`app:math-projection`) of
  `paper.tex` (`arXiv:2610.37411`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37411

/-! ### Natural cell values, peer-pair linearization, and cell-witness exclusion -/

/-- Natural cell values `z_{ij} ∈ ℝ` (intended integral domain `{1, ..., 9}`). -/
abbrev NaturalCellVar : Type := Fin 9 → Fin 9 → ℝ

/-- Ordering variables `y_e ∈ ℝ` indexed by ordered pairs `e ∈ Cell × Cell`. -/
abbrev PairOrderVar : Type := Cell × Cell → ℝ

/-- Disagreement witness variables `(d^-_{ij}, d^+_{ij})` for cell-witness exclusion. -/
abbrev CellWitnessVar : Type := (Fin 9 → Fin 9 → ℝ) × (Fin 9 → Fin 9 → ℝ)

/-- Canonical `1`-based cell value `(z_{ij}).val + 1 ∈ {1, ..., 9}` of a grid `z`. -/
def naturalCellValOfGrid (z : SudokuGrid) : NaturalCellVar :=
  fun i j ↦ ((z i j).val : ℝ) + 1

lemma naturalCellValOfGrid_def (z : SudokuGrid) :
    naturalCellValOfGrid z = fun i j ↦ ((z i j).val : ℝ) + 1 := rfl

@[simp, grind =]
lemma naturalCellValOfGrid_apply (z : SudokuGrid) (i j : Fin 9) :
    naturalCellValOfGrid z i j = ((z i j).val : ℝ) + 1 := rfl

lemma naturalCellValOfGrid_bounds (z : SudokuGrid) (i j : Fin 9) :
    1 ≤ naturalCellValOfGrid z i j ∧ naturalCellValOfGrid z i j ≤ 9 := by
  have hi := (z i j).isLt
  have h0 : (0 : ℝ) ≤ (z i j).val := Nat.cast_nonneg _
  have h8 : ((z i j).val : ℝ) ≤ 8 := by exact_mod_cast (by omega : (z i j).val ≤ 8)
  simp only [naturalCellValOfGrid_apply]
  constructor <;> linarith

lemma naturalCellValOfGrid_injective : Function.Injective naturalCellValOfGrid := by
  intro z₁ z₂ h
  ext i j
  have hij : ((z₁ i j).val : ℝ) + 1 = ((z₂ i j).val : ℝ) + 1 :=
    congrFun (congrFun h i) j
  have hnat : (z₁ i j).val = (z₂ i j).val := by
    exact_mod_cast (by linarith : ((z₁ i j).val : ℝ) = ((z₂ i j).val : ℝ))
  exact hnat

/-- Integrality predicate `z_{ij} ∈ {1, ..., 9}` via existence of `g : SudokuGrid`. -/
def IsIntegralNaturalVar (z : NaturalCellVar) : Prop :=
  ∃ g : SudokuGrid, z = naturalCellValOfGrid g

lemma isIntegralNaturalVar_def (z : NaturalCellVar) :
    IsIntegralNaturalVar z = ∃ g : SudokuGrid, z = naturalCellValOfGrid g := rfl

@[simp, grind =]
lemma isIntegralNaturalVar_iff {z : NaturalCellVar} :
    IsIntegralNaturalVar z ↔ ∃ g : SudokuGrid, z = naturalCellValOfGrid g := Iff.rfl

/-- Elementwise characterization of integrality for natural cell variables in `{1, ..., 9}`. -/
theorem isIntegralNaturalVar_iff_forall (z : NaturalCellVar) :
    IsIntegralNaturalVar z ↔ ∀ i j : Fin 9, ∃ d : Digit, z i j = (d.val : ℝ) + 1 := by
  constructor
  · rintro ⟨g, rfl⟩ i j
    exact ⟨g i j, rfl⟩
  · intro h
    refine ⟨Matrix.of fun i j ↦ (h i j).choose, ?_⟩
    funext i j
    exact (h i j).choose_spec

/-- Canonical ordering variables `\bar y_{uv} = 1` iff `\bar z_u < \bar z_v` (with `y_{uv} = 0`
iff `\bar z_u > \bar z_v` on unequal entries). -/
def naturalOrderOfGrid (z : SudokuGrid) : PairOrderVar :=
  fun e ↦ if z e.1.1 e.1.2 < z e.2.1 e.2.2 then 1 else 0

lemma naturalOrderOfGrid_def (z : SudokuGrid) :
    naturalOrderOfGrid z = fun e ↦ if z e.1.1 e.1.2 < z e.2.1 e.2.2 then 1 else 0 := rfl

@[simp, grind =]
lemma naturalOrderOfGrid_apply (z : SudokuGrid) (e : Cell × Cell) :
    naturalOrderOfGrid z e = if z e.1.1 e.1.2 < z e.2.1 e.2.2 then 1 else 0 := rfl

lemma naturalOrderOfGrid_eq_one_iff (z : SudokuGrid) (e : Cell × Cell) :
    naturalOrderOfGrid z e = 1 ↔ z e.1.1 e.1.2 < z e.2.1 e.2.2 := by
  rw [naturalOrderOfGrid_apply]
  split_ifs with h <;> simp [h]

lemma naturalOrderOfGrid_eq_zero_iff (z : SudokuGrid) (e : Cell × Cell) :
    naturalOrderOfGrid z e = 0 ↔ ¬ z e.1.1 e.1.2 < z e.2.1 e.2.2 := by
  rw [naturalOrderOfGrid_apply]
  split_ifs with h <;> simp [h]

lemma naturalOrderOfGrid_binary (z : SudokuGrid) (e : Cell × Cell) :
    naturalOrderOfGrid z e = 0 ∨ naturalOrderOfGrid z e = 1 := by
  rw [naturalOrderOfGrid_apply]
  split_ifs <;> simp

/-- Pairwise disequality inequalities on `E = peerPairs` with big-`M = 9`. -/
def NaturalPairConstraints (z : NaturalCellVar) (y : PairOrderVar) : Prop :=
  ∀ e ∈ peerPairs,
    z e.1.1 e.1.2 - z e.2.1 e.2.2 ≥ 1 - 9 * y e ∧
    z e.2.1 e.2.2 - z e.1.1 e.1.2 ≥ 1 - 9 * (1 - y e)

lemma naturalPairConstraints_def (z : NaturalCellVar) (y : PairOrderVar) :
    NaturalPairConstraints z y = ∀ e ∈ peerPairs,
      z e.1.1 e.1.2 - z e.2.1 e.2.2 ≥ 1 - 9 * y e ∧
      z e.2.1 e.2.2 - z e.1.1 e.1.2 ≥ 1 - 9 * (1 - y e) := rfl

@[simp, grind =]
lemma naturalPairConstraints_iff {z : NaturalCellVar} {y : PairOrderVar} :
    NaturalPairConstraints z y ↔ ∀ e ∈ peerPairs,
      z e.1.1 e.1.2 - z e.2.1 e.2.2 ≥ 1 - 9 * y e ∧
      z e.2.1 e.2.2 - z e.1.1 e.1.2 ≥ 1 - 9 * (1 - y e) := Iff.rfl

private lemma naturalPairConstraints_congr_order {z : NaturalCellVar} {y₁ y₂ : PairOrderVar}
    (hy : ∀ e ∈ peerPairs, y₁ e = y₂ e) :
    NaturalPairConstraints z y₁ ↔ NaturalPairConstraints z y₂ := by
  simp only [naturalPairConstraints_iff]
  constructor <;> intro h e he <;> [rw [← hy e he]; rw [hy e he]] <;> exact h e he

/-- Natural completion MILP feasibility (integer `z`, binary `y` on `peerPairs`, pair
inequalities, and clue fixings). -/
def NaturalCompletionFeasible (P : SudokuPuzzle) (z : NaturalCellVar) (y : PairOrderVar) : Prop :=
  IsIntegralNaturalVar z ∧
  (∀ e ∈ peerPairs, y e = 0 ∨ y e = 1) ∧
  NaturalPairConstraints z y ∧
  (∀ i j : Fin 9, ∀ d : Digit, P i j = some d → z i j = (d.val : ℝ) + 1)

lemma naturalCompletionFeasible_def (P : SudokuPuzzle) (z : NaturalCellVar) (y : PairOrderVar) :
    NaturalCompletionFeasible P z y =
      (IsIntegralNaturalVar z ∧
       (∀ e ∈ peerPairs, y e = 0 ∨ y e = 1) ∧
       NaturalPairConstraints z y ∧
       (∀ i j : Fin 9, ∀ d : Digit, P i j = some d → z i j = (d.val : ℝ) + 1)) := rfl

@[simp, grind =]
lemma naturalCompletionFeasible_iff {P : SudokuPuzzle} {z : NaturalCellVar} {y : PairOrderVar} :
    NaturalCompletionFeasible P z y ↔
      IsIntegralNaturalVar z ∧
      (∀ e ∈ peerPairs, y e = 0 ∨ y e = 1) ∧
      NaturalPairConstraints z y ∧
      (∀ i j : Fin 9, ∀ d : Digit, P i j = some d → z i j = (d.val : ℝ) + 1) := Iff.rfl

lemma IsCompletedGrid.naturalPairConstraints {g : SudokuGrid} (hg : IsCompletedGrid g) :
    NaturalPairConstraints (naturalCellValOfGrid g) (naturalOrderOfGrid g) := by
  intro ⟨u, v⟩ he
  have hmem := mem_peerPairs_iff.mp he
  have hne_val : g u.1 u.2 ≠ g v.1 v.2 := hg.ne_of_shareUnit (cellOrderLt_ne hmem.1) hmem.2
  have hlt_or : g u.1 u.2 < g v.1 v.2 ∨ g v.1 v.2 < g u.1 u.2 :=
    lt_or_gt_of_ne hne_val
  have hu := (g u.1 u.2).isLt
  have hv := (g v.1 v.2).isLt
  have hu0 : (0 : ℝ) ≤ (g u.1 u.2).val := Nat.cast_nonneg _
  have hv0 : (0 : ℝ) ≤ (g v.1 v.2).val := Nat.cast_nonneg _
  have hu8 : ((g u.1 u.2).val : ℝ) ≤ 8 := by exact_mod_cast (by omega : (g u.1 u.2).val ≤ 8)
  have hv8 : ((g v.1 v.2).val : ℝ) ≤ 8 := by exact_mod_cast (by omega : (g v.1 v.2).val ≤ 8)
  rcases hlt_or with hlt | hgt
  · have hy : naturalOrderOfGrid g (u, v) = 1 := by
      simp [naturalOrderOfGrid_apply, hlt]
    have hlt_real : ((g u.1 u.2).val : ℝ) + 1 ≤ ((g v.1 v.2).val : ℝ) := by
      exact_mod_cast (by omega : (g u.1 u.2).val + 1 ≤ (g v.1 v.2).val)
    simp only [naturalCellValOfGrid_apply, hy]
    constructor <;> linarith
  · have hnot : ¬ g u.1 u.2 < g v.1 v.2 := not_lt_of_gt hgt
    have hy : naturalOrderOfGrid g (u, v) = 0 := by
      simp [naturalOrderOfGrid_apply, hnot]
    have hgt_real : ((g v.1 v.2).val : ℝ) + 1 ≤ ((g u.1 u.2).val : ℝ) := by
      exact_mod_cast (by omega : (g v.1 v.2).val + 1 ≤ (g u.1 u.2).val)
    simp only [naturalCellValOfGrid_apply, hy]
    constructor <;> linarith

private lemma orderedPair_mem_peerPairs {u v : Cell} (hne : u ≠ v) (hunit : ShareUnit u v) :
    (if cellOrderLt u v then (u, v) else (v, u)) ∈ peerPairs := by
  split_ifs with hlt
  · exact mem_peerPairs_iff.mpr ⟨hlt, hunit⟩
  · rcases cellOrderLt_trichotomy u v with h1 | h1 | h1
    · exact absurd h1 hlt
    · exact absurd h1 hne
    · exact mem_peerPairs_iff.mpr ⟨h1, hunit.symm⟩

private lemma orderedPair_mem_rowPairs {u v : Cell} (hne : u ≠ v) (hrow : u.1 = v.1) :
    (if cellOrderLt u v then (u, v) else (v, u)) ∈ rowPairs := by
  split_ifs with hlt
  · exact mem_rowPairs_iff.mpr ⟨hlt, hrow⟩
  · rcases cellOrderLt_trichotomy u v with h1 | h1 | h1
    · exact absurd h1 hlt
    · exact absurd h1 hne
    · exact mem_rowPairs_iff.mpr ⟨h1, hrow.symm⟩

lemma isCompletedGrid_of_forall_peerPairs_ne {g : SudokuGrid}
    (h : ∀ e ∈ peerPairs, g e.1.1 e.1.2 ≠ g e.2.1 e.2.2) : IsCompletedGrid g := by
  have hne_unit : ∀ u v : Cell, u ≠ v → ShareUnit u v → g u.1 u.2 ≠ g v.1 v.2 := by
    intro u v hne hunit
    rcases cellOrderLt_trichotomy u v with hlt | heq | hgt
    · exact h (u, v) (mem_peerPairs_iff.mpr ⟨hlt, hunit⟩)
    · exact absurd heq hne
    · exact Ne.symm (h (v, u) (mem_peerPairs_iff.mpr ⟨hgt, hunit.symm⟩))
  rw [isCompletedGrid_iff, Matrix.isSudokuMatrixFinSq_iff]
  refine ⟨fun i j₁ j₂ heq ↦ ?_, fun j i₁ i₂ heq ↦ ?_, fun k l p₁ p₂ heq ↦ ?_⟩
  · by_contra hne
    exact hne_unit (i, j₁) (i, j₂) (fun h' ↦ hne (congrArg Prod.snd h')) (Or.inl rfl) heq
  · by_contra hne
    exact hne_unit (i₁, j) (i₂, j) (fun h' ↦ hne (congrArg Prod.fst h'))
      (Or.inr (Or.inl rfl)) heq
  · by_contra hne
    let u : Cell :=
      (Matrix.sudokuBlockEquiv 3 (k, p₁.1), Matrix.sudokuBlockEquiv 3 (l, p₁.2))
    let v : Cell :=
      (Matrix.sudokuBlockEquiv 3 (k, p₂.1), Matrix.sudokuBlockEquiv 3 (l, p₂.2))
    have hne_cell : u ≠ v := by
      intro h'
      apply hne
      have h1 := (Matrix.sudokuBlockEquiv 3).injective (congrArg Prod.fst h')
      have h2 := (Matrix.sudokuBlockEquiv 3).injective (congrArg Prod.snd h')
      exact Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h2).2
    have hunit : ShareUnit u v :=
      Or.inr (Or.inr (by simp only [u, v, blockOfCell_sudokuBlockEquiv]))
    exact hne_unit u v hne_cell hunit heq

/-- An integral solution `(z, y)` of the natural completion model corresponds to a valid Sudoku
completion `g` with `z = naturalCellValOfGrid g` and `y e = naturalOrderOfGrid g e` on `E`. -/
theorem naturalCompletionFeasible_iff_isCompletion (P : SudokuPuzzle) (g : SudokuGrid)
    (y : PairOrderVar) :
    NaturalCompletionFeasible P (naturalCellValOfGrid g) y ↔
      IsCompletion P g ∧ ∀ e ∈ peerPairs, y e = naturalOrderOfGrid g e := by
  constructor
  · rintro ⟨_, hy_bin, hpair, hclues⟩
    have hpair_step : ∀ e ∈ peerPairs,
        g e.1.1 e.1.2 ≠ g e.2.1 e.2.2 ∧ y e = naturalOrderOfGrid g e := by
      intro e he
      obtain ⟨h1, h2⟩ := hpair e he
      simp only [naturalCellValOfGrid_apply] at h1 h2
      rcases hy_bin e he with h0 | h1y
      · rw [h0] at h1
        have hgt_real : ((g e.2.1 e.2.2).val : ℝ) + 1 ≤ ((g e.1.1 e.1.2).val : ℝ) := by
          linarith
        have hgt : g e.2.1 e.2.2 < g e.1.1 e.1.2 := by
          change (g e.2.1 e.2.2).val < (g e.1.1 e.1.2).val
          exact_mod_cast (by linarith : ((g e.2.1 e.2.2).val : ℝ) < (g e.1.1 e.1.2).val)
        refine ⟨ne_of_gt hgt, ?_⟩
        rw [h0, (naturalOrderOfGrid_eq_zero_iff g e).mpr (not_lt_of_gt hgt)]
      · rw [h1y] at h2
        have hlt_real : ((g e.1.1 e.1.2).val : ℝ) + 1 ≤ ((g e.2.1 e.2.2).val : ℝ) := by
          linarith
        have hlt : g e.1.1 e.1.2 < g e.2.1 e.2.2 := by
          change (g e.1.1 e.1.2).val < (g e.2.1 e.2.2).val
          exact_mod_cast (by linarith : ((g e.1.1 e.1.2).val : ℝ) < (g e.2.1 e.2.2).val)
        refine ⟨ne_of_lt hlt, ?_⟩
        rw [h1y, (naturalOrderOfGrid_eq_one_iff g e).mpr hlt]
    refine ⟨⟨isCompletedGrid_of_forall_peerPairs_ne fun e he ↦ (hpair_step e he).1, ?_⟩,
      fun e he ↦ (hpair_step e he).2⟩
    intro i j d hp
    have hval := hclues i j d hp
    simp only [naturalCellValOfGrid_apply] at hval
    have hnat : (g i j).val = d.val := by
      exact_mod_cast (by linarith : ((g i j).val : ℝ) = (d.val : ℝ))
    exact Fin.ext hnat
  · rintro ⟨⟨hcomp, hclues⟩, hy_eq⟩
    refine ⟨⟨g, rfl⟩, fun e he ↦ ?_, ?_, fun i j d hp ↦ ?_⟩
    · rw [hy_eq e he]
      exact naturalOrderOfGrid_binary g e
    · exact (naturalPairConstraints_congr_order hy_eq).mpr hcomp.naturalPairConstraints
    · simp only [naturalCellValOfGrid_apply, hclues i j d hp]

/-- Dimensions of the natural completion formulation: `81` cell variables, `810` auxiliary
binary peer-pair variables, and `1620` pairwise disequality inequalities. -/
theorem naturalCompletionModel_dims :
    Fintype.card Cell = 81 ∧ peerPairs.card = 810 ∧ 2 * peerPairs.card = 1620 := by
  refine ⟨by decide, card_peerPairs, ?_⟩
  rw [card_peerPairs]

/-- Projection of natural completion feasibility onto `z` characterizes `IsCompletion`. -/
theorem exists_naturalOrder_naturalCompletionFeasible (P : SudokuPuzzle) (z : NaturalCellVar) :
    (∃ y : PairOrderVar, NaturalCompletionFeasible P z y) ↔
      ∃ g : SudokuGrid, IsCompletion P g ∧ z = naturalCellValOfGrid g := by
  constructor
  · rintro ⟨y, hfeas⟩
    obtain ⟨g, rfl⟩ := hfeas.1
    exact ⟨g, ((naturalCompletionFeasible_iff_isCompletion P g y).mp hfeas).1, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨naturalOrderOfGrid g, ?_⟩
    exact (naturalCompletionFeasible_iff_isCompletion P g (naturalOrderOfGrid g)).mpr
      ⟨hg, fun _ _ ↦ rfl⟩

/-- Explicit bijection between natural cell-value vectors admitting a feasible completion
ordering and valid Sudoku completions of `P`. -/
noncomputable def naturalCompletionFeasible_equiv_isCompletion (P : SudokuPuzzle) :
    {z : NaturalCellVar // ∃ y : PairOrderVar, NaturalCompletionFeasible P z y} ≃
      {g : SudokuGrid // IsCompletion P g} where
  toFun z :=
    let h := (exists_naturalOrder_naturalCompletionFeasible P z.1).mp z.2
    ⟨h.choose, h.choose_spec.1⟩
  invFun g :=
    ⟨naturalCellValOfGrid g.1,
      (exists_naturalOrder_naturalCompletionFeasible P (naturalCellValOfGrid g.1)).mpr
        ⟨g.1, g.2, rfl⟩⟩
  left_inv z := by
    apply Subtype.ext
    have h := (exists_naturalOrder_naturalCompletionFeasible P z.1).mp z.2
    exact h.choose_spec.2.symm
  right_inv g := by
    apply Subtype.ext
    let z := naturalCellValOfGrid g.1
    have hex : ∃ y : PairOrderVar, NaturalCompletionFeasible P z y :=
      (exists_naturalOrder_naturalCompletionFeasible P z).mpr ⟨g.1, g.2, rfl⟩
    have h := (exists_naturalOrder_naturalCompletionFeasible P z).mp hex
    exact naturalCellValOfGrid_injective h.choose_spec.2.symm

/-- Binary condition `d^-_{ij}, d^+_{ij} ∈ {0, 1}` on cell-witness disagreement variables. -/
def IsBinaryCellWitness (d : CellWitnessVar) : Prop :=
  ∀ i j : Fin 9, (d.1 i j = 0 ∨ d.1 i j = 1) ∧ (d.2 i j = 0 ∨ d.2 i j = 1)

lemma isBinaryCellWitness_def (d : CellWitnessVar) :
    IsBinaryCellWitness d =
      ∀ i j : Fin 9, (d.1 i j = 0 ∨ d.1 i j = 1) ∧ (d.2 i j = 0 ∨ d.2 i j = 1) := rfl

@[simp, grind =]
lemma isBinaryCellWitness_iff {d : CellWitnessVar} :
    IsBinaryCellWitness d ↔
      ∀ i j : Fin 9, (d.1 i j = 0 ∨ d.1 i j = 1) ∧ (d.2 i j = 0 ∨ d.2 i j = 1) := Iff.rfl

/-- Cell-witness reference exclusion inequalities requiring at least one cell to be strictly
smaller or strictly larger than the reference grid `zbar`. -/
def NaturalCellWitnessConstraints (zbar : SudokuGrid) (z : NaturalCellVar)
    (d : CellWitnessVar) : Prop :=
  (∀ i j : Fin 9,
    z i j ≤ naturalCellValOfGrid zbar i j - 1 +
      (10 - naturalCellValOfGrid zbar i j) * (1 - d.1 i j)) ∧
  (∀ i j : Fin 9,
    z i j ≥ naturalCellValOfGrid zbar i j + 1 -
      naturalCellValOfGrid zbar i j * (1 - d.2 i j)) ∧
  (∀ i j : Fin 9, d.1 i j + d.2 i j ≤ 1) ∧
  (∑ c : Cell, (d.1 c.1 c.2 + d.2 c.1 c.2) ≥ 1)

lemma naturalCellWitnessConstraints_def (zbar : SudokuGrid) (z : NaturalCellVar)
    (d : CellWitnessVar) :
    NaturalCellWitnessConstraints zbar z d =
      ((∀ i j : Fin 9,
          z i j ≤ naturalCellValOfGrid zbar i j - 1 +
            (10 - naturalCellValOfGrid zbar i j) * (1 - d.1 i j)) ∧
       (∀ i j : Fin 9,
          z i j ≥ naturalCellValOfGrid zbar i j + 1 -
            naturalCellValOfGrid zbar i j * (1 - d.2 i j)) ∧
       (∀ i j : Fin 9, d.1 i j + d.2 i j ≤ 1) ∧
       (∑ c : Cell, (d.1 c.1 c.2 + d.2 c.1 c.2) ≥ 1)) := rfl

@[simp, grind =]
lemma naturalCellWitnessConstraints_iff {zbar : SudokuGrid} {z : NaturalCellVar}
    {d : CellWitnessVar} :
    NaturalCellWitnessConstraints zbar z d ↔
      (∀ i j : Fin 9,
        z i j ≤ naturalCellValOfGrid zbar i j - 1 +
          (10 - naturalCellValOfGrid zbar i j) * (1 - d.1 i j)) ∧
      (∀ i j : Fin 9,
        z i j ≥ naturalCellValOfGrid zbar i j + 1 -
          naturalCellValOfGrid zbar i j * (1 - d.2 i j)) ∧
      (∀ i j : Fin 9, d.1 i j + d.2 i j ≤ 1) ∧
      (∑ c : Cell, (d.1 c.1 c.2 + d.2 c.1 c.2) ≥ 1) := Iff.rfl

/-- An inactive upper cell-witness inequality (`d^-_{ij} = 0`) reduces tightly to `9`. -/
lemma naturalCellWitness_inactive_less_eq_nine (zbar : SudokuGrid) (i j : Fin 9) :
    naturalCellValOfGrid zbar i j - 1 +
      (10 - naturalCellValOfGrid zbar i j) * (1 - (0 : ℝ)) = 9 := by
  ring

/-- An inactive lower cell-witness inequality (`d^+_{ij} = 0`) reduces tightly to `1`. -/
lemma naturalCellWitness_inactive_greater_eq_one (zbar : SudokuGrid) (i j : Fin 9) :
    naturalCellValOfGrid zbar i j + 1 -
      naturalCellValOfGrid zbar i j * (1 - (0 : ℝ)) = 1 := by
  ring

/-- An active upper cell-witness inequality (`d^-_{ij} = 1`) reduces to `\bar z_{ij} - 1`. -/
lemma naturalCellWitness_active_less (zbar : SudokuGrid) (i j : Fin 9) :
    naturalCellValOfGrid zbar i j - 1 +
      (10 - naturalCellValOfGrid zbar i j) * (1 - (1 : ℝ)) =
      naturalCellValOfGrid zbar i j - 1 := by
  ring

/-- An active lower cell-witness inequality (`d^+_{ij} = 1`) reduces to `\bar z_{ij} + 1`. -/
lemma naturalCellWitness_active_greater (zbar : SudokuGrid) (i j : Fin 9) :
    naturalCellValOfGrid zbar i j + 1 -
      naturalCellValOfGrid zbar i j * (1 - (1 : ℝ)) =
      naturalCellValOfGrid zbar i j + 1 := by
  ring

/-- For integral cell values `naturalCellValOfGrid g`, binary witness variables satisfying the
cell-witness exclusion constraints exist if and only if `g ≠ zbar`. -/
theorem prop_cellWitness_exclude (zbar g : SudokuGrid) :
    (∃ d : CellWitnessVar, IsBinaryCellWitness d ∧
      NaturalCellWitnessConstraints zbar (naturalCellValOfGrid g) d) ↔ g ≠ zbar := by
  classical
  constructor
  · rintro ⟨d, hbin, hless, hgreater, _, hsome⟩ heq
    subst heq
    have hzero : ∀ c : Cell, d.1 c.1 c.2 + d.2 c.1 c.2 = 0 := by
      intro ⟨i, j⟩
      rcases hbin i j with ⟨h1 | h1, h2 | h2⟩
      · simp [h1, h2]
      · have hg := hgreater i j
        rw [h2, naturalCellWitness_active_greater] at hg
        linarith
      · have hl := hless i j
        rw [h1, naturalCellWitness_active_less] at hl
        linarith
      · have hl := hless i j
        rw [h1, naturalCellWitness_active_less] at hl
        linarith
    have hsum0 : ∑ c : Cell, (d.1 c.1 c.2 + d.2 c.1 c.2) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ hzero c
    linarith
  · intro hne
    have hex : ∃ c : Cell, g c.1 c.2 ≠ zbar c.1 c.2 := by
      by_contra hnone
      push Not at hnone
      exact hne (Matrix.ext fun i j ↦ hnone (i, j))
    obtain ⟨c₀, hc₀⟩ := hex
    rcases lt_or_gt_of_ne hc₀ with hlt | hgt
    · refine ⟨(fun i j ↦ if (i, j) = c₀ then 1 else 0, fun _ _ ↦ 0), ?_, ?_, ?_, ?_, ?_⟩
      · intro i j
        dsimp only
        split_ifs <;> simp
      · intro i j
        dsimp only
        by_cases h : (i, j) = c₀
        · have h1 : (if (i, j) = c₀ then (1 : ℝ) else 0) = 1 := ite_eq_left_iff.mpr (by tauto)
          rw [h1, naturalCellWitness_active_less]
          have hrc : i = c₀.1 ∧ j = c₀.2 := Prod.ext_iff.mp h
          have hlt' : g i j < zbar i j := hrc.1 ▸ hrc.2 ▸ hlt
          have hle_real : ((g i j).val : ℝ) + 1 ≤ ((zbar i j).val : ℝ) := by
            exact_mod_cast (by omega : (g i j).val + 1 ≤ (zbar i j).val)
          simp only [naturalCellValOfGrid_apply]
          linarith
        · have h0 : (if (i, j) = c₀ then (1 : ℝ) else 0) = 0 := ite_eq_right_iff.mpr (by tauto)
          rw [h0, naturalCellWitness_inactive_less_eq_nine]
          exact (naturalCellValOfGrid_bounds g i j).2
      · intro i j
        dsimp only
        rw [naturalCellWitness_inactive_greater_eq_one]
        exact (naturalCellValOfGrid_bounds g i j).1
      · intro i j
        dsimp only
        split_ifs <;> norm_num
      · simp only [add_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ge_iff_le, le_refl]
    · refine ⟨(fun _ _ ↦ 0, fun i j ↦ if (i, j) = c₀ then 1 else 0), ?_, ?_, ?_, ?_, ?_⟩
      · intro i j
        dsimp only
        split_ifs <;> simp
      · intro i j
        dsimp only
        rw [naturalCellWitness_inactive_less_eq_nine]
        exact (naturalCellValOfGrid_bounds g i j).2
      · intro i j
        dsimp only
        by_cases h : (i, j) = c₀
        · have h1 : (if (i, j) = c₀ then (1 : ℝ) else 0) = 1 := ite_eq_left_iff.mpr (by tauto)
          rw [h1, naturalCellWitness_active_greater]
          have hrc : i = c₀.1 ∧ j = c₀.2 := Prod.ext_iff.mp h
          have hgt' : zbar i j < g i j := hrc.1 ▸ hrc.2 ▸ hgt
          have hle_real : ((zbar i j).val : ℝ) + 1 ≤ ((g i j).val : ℝ) := by
            exact_mod_cast (by omega : (zbar i j).val + 1 ≤ (g i j).val)
          simp only [naturalCellValOfGrid_apply]
          linarith
        · have h0 : (if (i, j) = c₀ then (1 : ℝ) else 0) = 0 := ite_eq_right_iff.mpr (by tauto)
          rw [h0, naturalCellWitness_inactive_greater_eq_one]
          exact (naturalCellValOfGrid_bounds g i j).1
      · intro i j
        dsimp only
        split_ifs <;> norm_num
      · simp only [zero_add, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ge_iff_le, le_refl]

/-- MILP feasibility of the natural formulation augmented with cell-witness reference exclusion. -/
def NaturalCellWitnessFeasible (P : SudokuPuzzle) (zbar : SudokuGrid)
    (z : NaturalCellVar) (y : PairOrderVar) (d : CellWitnessVar) : Prop :=
  NaturalCompletionFeasible P z y ∧
  IsBinaryCellWitness d ∧
  NaturalCellWitnessConstraints zbar z d

lemma naturalCellWitnessFeasible_def (P : SudokuPuzzle) (zbar : SudokuGrid)
    (z : NaturalCellVar) (y : PairOrderVar) (d : CellWitnessVar) :
    NaturalCellWitnessFeasible P zbar z y d =
      (NaturalCompletionFeasible P z y ∧
       IsBinaryCellWitness d ∧
       NaturalCellWitnessConstraints zbar z d) := rfl

@[simp, grind =]
lemma naturalCellWitnessFeasible_iff {P : SudokuPuzzle} {zbar : SudokuGrid}
    {z : NaturalCellVar} {y : PairOrderVar} {d : CellWitnessVar} :
    NaturalCellWitnessFeasible P zbar z y d ↔
      NaturalCompletionFeasible P z y ∧
      IsBinaryCellWitness d ∧
      NaturalCellWitnessConstraints zbar z d := Iff.rfl

/-- Assuming `zbar` completes `P`, infeasibility of the cell-witness exclusion MILP is
equivalent to uniqueness of the completion `zbar`. -/
theorem naturalCellWitnessFeasible_infeasible_iff_hasUniqueCompletion
    (P : SudokuPuzzle) (zbar : SudokuGrid) (hp : IsCompletion P zbar) :
    (¬ ∃ z y d, NaturalCellWitnessFeasible P zbar z y d) ↔ HasUniqueCompletion P zbar := by
  constructor
  · intro hinfeas
    refine ⟨hp, fun g hg ↦ ?_⟩
    by_contra hne
    obtain ⟨d, hd_bin, hd_con⟩ := (prop_cellWitness_exclude zbar g).mpr hne
    have hcomp : NaturalCompletionFeasible P (naturalCellValOfGrid g) (naturalOrderOfGrid g) :=
      (naturalCompletionFeasible_iff_isCompletion P g _).mpr ⟨hg, fun _ _ ↦ rfl⟩
    exact hinfeas ⟨naturalCellValOfGrid g, naturalOrderOfGrid g, d, hcomp, hd_bin, hd_con⟩
  · rintro ⟨_, huniq⟩ ⟨z, y, d, hcomp, hd_bin, hd_con⟩
    obtain ⟨g, hg, rfl⟩ :=
      (exists_naturalOrder_naturalCompletionFeasible P z).mp ⟨y, hcomp⟩
    have heq := huniq g hg
    exact ((prop_cellWitness_exclude zbar g).mp ⟨d, hd_bin, hd_con⟩) heq

/-! ### Exclusion through existing order variables -/

/-- Disagreement term for an ordered pair `e`: equals `y e` when `\bar y_e = 0` and `1 - y e`
when `\bar y_e = 1`. -/
def orderExclusionTerm (zbar : SudokuGrid) (y : PairOrderVar) (e : Cell × Cell) : ℝ :=
  if zbar e.1.1 e.1.2 < zbar e.2.1 e.2.2 then 1 - y e else y e

lemma orderExclusionTerm_def (zbar : SudokuGrid) (y : PairOrderVar) (e : Cell × Cell) :
    orderExclusionTerm zbar y e =
      if zbar e.1.1 e.1.2 < zbar e.2.1 e.2.2 then 1 - y e else y e := rfl

@[simp, grind =]
lemma orderExclusionTerm_apply (zbar : SudokuGrid) (y : PairOrderVar) (e : Cell × Cell) :
    orderExclusionTerm zbar y e =
      if zbar e.1.1 e.1.2 < zbar e.2.1 e.2.2 then 1 - y e else y e := rfl

lemma orderExclusionTerm_eq_of_naturalOrder (zbar : SudokuGrid) (y : PairOrderVar)
    (e : Cell × Cell) :
    orderExclusionTerm zbar y e =
      if naturalOrderOfGrid zbar e = 0 then y e else 1 - y e := by
  rw [orderExclusionTerm_apply]
  by_cases h : zbar e.1.1 e.1.2 < zbar e.2.1 e.2.2
  · have h1 : naturalOrderOfGrid zbar e = 1 := (naturalOrderOfGrid_eq_one_iff zbar e).mpr h
    rw [h1]
    simp [h]
  · have h0 : naturalOrderOfGrid zbar e = 0 := (naturalOrderOfGrid_eq_zero_iff zbar e).mpr h
    rw [h0]
    simp [h]

/-- Summation of `orderExclusionTerm` over any set `S` splits into the `\bar y_e = 0` sum
plus the `\bar y_e = 1` sum. -/
lemma sum_orderExclusionTerm_eq_split (zbar : SudokuGrid) (y : PairOrderVar)
    (S : Finset (Cell × Cell)) :
    ∑ e ∈ S, orderExclusionTerm zbar y e =
      (∑ e ∈ S.filter (fun e ↦ ¬ zbar e.1.1 e.1.2 < zbar e.2.1 e.2.2), y e) +
      (∑ e ∈ S.filter (fun e ↦ zbar e.1.1 e.1.2 < zbar e.2.1 e.2.2), (1 - y e)) := by
  let S0 := S.filter fun e ↦ ¬ zbar e.1.1 e.1.2 < zbar e.2.1 e.2.2
  let S1 := S.filter fun e ↦ zbar e.1.1 e.1.2 < zbar e.2.1 e.2.2
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro e h0 h1
    simp only [S0, S1, Finset.mem_filter] at h0 h1
    exact h0.2 h1.2
  have hunion : S0 ∪ S1 = S := by
    ext e
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
    tauto
  have hsum0 : ∑ e ∈ S0, orderExclusionTerm zbar y e = ∑ e ∈ S0, y e := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have h0 : ¬ zbar e.1.1 e.1.2 < zbar e.2.1 e.2.2 := (Finset.mem_filter.mp he).2
    simp [orderExclusionTerm_apply, h0]
  have hsum1 : ∑ e ∈ S1, orderExclusionTerm zbar y e = ∑ e ∈ S1, (1 - y e) := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have h1 : zbar e.1.1 e.1.2 < zbar e.2.1 e.2.2 := (Finset.mem_filter.mp he).2
    simp [orderExclusionTerm_apply, h1]
  conv_lhs => rw [← hunion, Finset.sum_union hdisj, hsum0, hsum1]

lemma orderExclusionTerm_nonneg_of_unit {zbar : SudokuGrid} {y : PairOrderVar} {e : Cell × Cell}
    (h0 : 0 ≤ y e) (h1 : y e ≤ 1) :
    0 ≤ orderExclusionTerm zbar y e ∧ orderExclusionTerm zbar y e ≤ 1 := by
  rw [orderExclusionTerm_apply]
  split_ifs <;> constructor <;> linarith

lemma orderExclusionTerm_of_binary {zbar : SudokuGrid} {y : PairOrderVar} {e : Cell × Cell}
    (hy : y e = 0 ∨ y e = 1) :
    orderExclusionTerm zbar y e = if y e = naturalOrderOfGrid zbar e then 0 else 1 := by
  rw [orderExclusionTerm_eq_of_naturalOrder]
  rcases naturalOrderOfGrid_binary zbar e with h | h <;> rcases hy with hy | hy
  · rw [h, hy]; norm_num
  · rw [h, hy]; norm_num
  · rw [h, hy]; norm_num
  · rw [h, hy]; norm_num

/-- Row-pair ordering exclusion inequality over `E_R = rowPairs`. -/
def RowOrderExclusion (zbar : SudokuGrid) (y : PairOrderVar) : Prop :=
  ∑ e ∈ rowPairs, orderExclusionTerm zbar y e ≥ 1

lemma rowOrderExclusion_def (zbar : SudokuGrid) (y : PairOrderVar) :
    RowOrderExclusion zbar y = (∑ e ∈ rowPairs, orderExclusionTerm zbar y e ≥ 1) := rfl

@[simp, grind =]
lemma rowOrderExclusion_iff {zbar : SudokuGrid} {y : PairOrderVar} :
    RowOrderExclusion zbar y ↔ ∑ e ∈ rowPairs, orderExclusionTerm zbar y e ≥ 1 := Iff.rfl

/-- Full peer-pair ordering exclusion inequality over `E = peerPairs`. -/
def AllOrderExclusion (zbar : SudokuGrid) (y : PairOrderVar) : Prop :=
  ∑ e ∈ peerPairs, orderExclusionTerm zbar y e ≥ 1

lemma allOrderExclusion_def (zbar : SudokuGrid) (y : PairOrderVar) :
    AllOrderExclusion zbar y = (∑ e ∈ peerPairs, orderExclusionTerm zbar y e ≥ 1) := rfl

@[simp, grind =]
lemma allOrderExclusion_iff {zbar : SudokuGrid} {y : PairOrderVar} :
    AllOrderExclusion zbar y ↔ ∑ e ∈ peerPairs, orderExclusionTerm zbar y e ≥ 1 := Iff.rfl

/-- In any completed grid `g`, the `0`-based value `(g i j).val` equals the number of strictly
smaller entries in row `i`. -/
theorem row_val_eq_card_lt {g : SudokuGrid} (hg : IsCompletedGrid g) (i j : Fin 9) :
    (g i j).val = (Finset.univ.filter fun t : Fin 9 ↦ g i t < g i j).card := by
  classical
  let s := Finset.univ.filter fun t : Fin 9 ↦ g i t < g i j
  have himg : s.image (g i) = Finset.univ.filter fun d : Fin 9 ↦ d < g i j := by
    ext d
    simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, hlt, rfl⟩
      exact hlt
    · intro hd
      obtain ⟨t, rfl⟩ := (hg.row_bijective i).2 d
      exact ⟨t, hd, rfl⟩
  have hcard1 : s.card = (Finset.univ.filter fun d : Fin 9 ↦ d < g i j).card := by
    rw [← himg, Finset.card_image_of_injective s (hg.row_injective i)]
  have hcard2 : (Finset.univ.filter fun d : Fin 9 ↦ d < g i j).card = (g i j).val := by
    have himg2 : (Finset.univ.filter fun d : Fin 9 ↦ d < g i j).image Fin.val =
        Finset.range (g i j).val := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨d, hd, rfl⟩
        exact hd
      · intro hk
        exact ⟨⟨k, lt_trans hk (g i j).isLt⟩, hk, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg2, Finset.card_range]
  exact (hcard1.trans hcard2).symm

/-- Two completed grids inducing the same ordering vector on `rowPairs` are equal. -/
theorem eq_of_eq_on_rowPairs {g zbar : SudokuGrid}
    (hg : IsCompletedGrid g) (hzbar : IsCompletedGrid zbar)
    (heq : ∀ e ∈ rowPairs, naturalOrderOfGrid g e = naturalOrderOfGrid zbar e) :
    g = zbar := by
  ext i j
  have hlt_iff : ∀ t : Fin 9, g i t < g i j ↔ zbar i t < zbar i j := by
    intro t
    rcases lt_trichotomy t j with htj | rfl | hjt
    · have hmem : ((i, t), (i, j)) ∈ rowPairs := by
        rw [mem_rowPairs_iff, cellOrderLt_def]
        dsimp only
        exact ⟨by omega, rfl⟩
      have hord := heq ((i, t), (i, j)) hmem
      rw [← naturalOrderOfGrid_eq_one_iff g ((i, t), (i, j)), hord,
        naturalOrderOfGrid_eq_one_iff zbar ((i, t), (i, j))]
    · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
    · have hmem : ((i, j), (i, t)) ∈ rowPairs := by
        rw [mem_rowPairs_iff, cellOrderLt_def]
        dsimp only
        exact ⟨by omega, rfl⟩
      have hord := heq ((i, j), (i, t)) hmem
      have hne1 : g i t ≠ g i j := fun h ↦ ne_of_gt hjt (hg.row_injective i h)
      have hne2 : zbar i t ≠ zbar i j := fun h ↦ ne_of_gt hjt (hzbar.row_injective i h)
      have hiff1 : g i t < g i j ↔ ¬ g i j < g i t := by
        rcases lt_or_gt_of_ne hne1 with h | h <;> simp [h, lt_asymm]
      have hiff2 : zbar i t < zbar i j ↔ ¬ zbar i j < zbar i t := by
        rcases lt_or_gt_of_ne hne2 with h | h <;> simp [h, lt_asymm]
      rw [hiff1, hiff2, ← naturalOrderOfGrid_eq_zero_iff g ((i, j), (i, t)), hord,
        naturalOrderOfGrid_eq_zero_iff zbar ((i, j), (i, t))]
  have hs : (Finset.univ.filter fun t : Fin 9 ↦ g i t < g i j) =
      (Finset.univ.filter fun t : Fin 9 ↦ zbar i t < zbar i j) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hlt_iff t
  rw [row_val_eq_card_lt hg i j, hs, ← row_val_eq_card_lt hzbar i j]

private lemma orderExclusion_sum_ge_one_iff {zbar : SudokuGrid} {y : PairOrderVar}
    {S : Finset (Cell × Cell)} (hy : ∀ e ∈ S, y e = 0 ∨ y e = 1) :
    (∑ e ∈ S, orderExclusionTerm zbar y e ≥ 1) ↔
      ∃ e ∈ S, y e ≠ naturalOrderOfGrid zbar e := by
  have hterm : ∀ e ∈ S,
      orderExclusionTerm zbar y e = if y e = naturalOrderOfGrid zbar e then 0 else 1 :=
    fun e he ↦ orderExclusionTerm_of_binary (hy e he)
  have hnonneg : ∀ e ∈ S, 0 ≤ orderExclusionTerm zbar y e := by
    intro e he
    rw [hterm e he]
    split_ifs <;> norm_num
  constructor
  · intro hsum
    by_contra hnone
    push Not at hnone
    have hzero : ∀ e ∈ S, orderExclusionTerm zbar y e = 0 := by
      intro e he
      rw [hterm e he, ite_eq_left_iff.mpr fun h ↦ absurd (hnone e he) h]
    have h0 : ∑ e ∈ S, orderExclusionTerm zbar y e = 0 := Finset.sum_eq_zero hzero
    linarith
  · rintro ⟨e₀, he₀, hne⟩
    have hval : orderExclusionTerm zbar y e₀ = 1 := by
      rw [hterm e₀ he₀, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    have hle := Finset.single_le_sum hnonneg he₀
    linarith

/-- Among integer feasible solutions `(naturalCellValOfGrid g, y)` of the natural completion
model, both `RowOrderExclusion` and `AllOrderExclusion` exclude exactly `g = zbar`. -/
theorem orderExclusion_iff_ne (P : SudokuPuzzle) (zbar g : SudokuGrid) (y : PairOrderVar)
    (hzbar : IsCompletedGrid zbar)
    (hfeas : NaturalCompletionFeasible P (naturalCellValOfGrid g) y) :
    (RowOrderExclusion zbar y ↔ g ≠ zbar) ∧ (AllOrderExclusion zbar y ↔ g ≠ zbar) := by
  obtain ⟨hg, hy⟩ := (naturalCompletionFeasible_iff_isCompletion P g y).mp hfeas
  have hrow_bin : ∀ e ∈ rowPairs, y e = 0 ∨ y e = 1 := fun e he ↦ by
    rw [hy e (rowPairs_subset_peerPairs he)]
    exact naturalOrderOfGrid_binary g e
  have hall_bin : ∀ e ∈ peerPairs, y e = 0 ∨ y e = 1 := fun e he ↦ by
    rw [hy e he]
    exact naturalOrderOfGrid_binary g e
  constructor
  · rw [rowOrderExclusion_iff, orderExclusion_sum_ge_one_iff hrow_bin]
    constructor
    · rintro ⟨e, he, hne⟩ heq
      subst heq
      exact hne (hy e (rowPairs_subset_peerPairs he))
    · intro hne
      by_contra hnone
      push Not at hnone
      apply hne
      refine eq_of_eq_on_rowPairs hg.1 hzbar fun e he ↦ ?_
      rw [← hy e (rowPairs_subset_peerPairs he)]
      exact hnone e he
  · rw [allOrderExclusion_iff, orderExclusion_sum_ge_one_iff hall_bin]
    constructor
    · rintro ⟨e, he, hne⟩ heq
      subst heq
      exact hne (hy e he)
    · intro hne
      by_contra hnone
      push Not at hnone
      apply hne
      refine eq_of_eq_on_rowPairs hg.1 hzbar fun e he ↦ ?_
      rw [← hy e (rowPairs_subset_peerPairs he)]
      exact hnone e (rowPairs_subset_peerPairs he)

/-- Both row-pair ordering exclusion and full peer-pair ordering exclusion exclude exactly
the reference completion `zbar` among integer feasible solutions, and infeasibility of either
certification model characterizes uniqueness of `zbar`. -/
theorem prop_order (P : SudokuPuzzle) (zbar : SudokuGrid) (hp : IsCompletion P zbar) :
    (∀ P' g y, NaturalCompletionFeasible P' (naturalCellValOfGrid g) y →
      (RowOrderExclusion zbar y ↔ g ≠ zbar) ∧ (AllOrderExclusion zbar y ↔ g ≠ zbar)) ∧
    ((¬ ∃ z y, NaturalCompletionFeasible P z y ∧ RowOrderExclusion zbar y) ↔
      HasUniqueCompletion P zbar) ∧
    ((¬ ∃ z y, NaturalCompletionFeasible P z y ∧ AllOrderExclusion zbar y) ↔
      HasUniqueCompletion P zbar) := by
  refine ⟨fun P' g y hfeas ↦ orderExclusion_iff_ne P' zbar g y hp.1 hfeas, ?_, ?_⟩
  · constructor
    · intro hinfeas
      refine ⟨hp, fun g hg ↦ ?_⟩
      by_contra hne
      have hfeas : NaturalCompletionFeasible P (naturalCellValOfGrid g) (naturalOrderOfGrid g) :=
        (naturalCompletionFeasible_iff_isCompletion P g _).mpr ⟨hg, fun _ _ ↦ rfl⟩
      have hexcl := ((orderExclusion_iff_ne P zbar g _ hp.1 hfeas).1).mpr hne
      exact hinfeas ⟨naturalCellValOfGrid g, naturalOrderOfGrid g, hfeas, hexcl⟩
    · rintro ⟨_, huniq⟩ ⟨z, y, hfeas, hexcl⟩
      obtain ⟨g, hg, rfl⟩ :=
        (exists_naturalOrder_naturalCompletionFeasible P z).mp ⟨y, hfeas⟩
      have heq := huniq g hg
      exact (((orderExclusion_iff_ne P zbar g y hp.1 hfeas).1).mp hexcl) heq
  · constructor
    · intro hinfeas
      refine ⟨hp, fun g hg ↦ ?_⟩
      by_contra hne
      have hfeas : NaturalCompletionFeasible P (naturalCellValOfGrid g) (naturalOrderOfGrid g) :=
        (naturalCompletionFeasible_iff_isCompletion P g _).mpr ⟨hg, fun _ _ ↦ rfl⟩
      have hexcl := ((orderExclusion_iff_ne P zbar g _ hp.1 hfeas).2).mpr hne
      exact hinfeas ⟨naturalCellValOfGrid g, naturalOrderOfGrid g, hfeas, hexcl⟩
    · rintro ⟨_, huniq⟩ ⟨z, y, hfeas, hexcl⟩
      obtain ⟨g, hg, rfl⟩ :=
        (exists_naturalOrder_naturalCompletionFeasible P z).mp ⟨y, hfeas⟩
      have heq := huniq g hg
      exact (((orderExclusion_iff_ne P zbar g y hp.1 hfeas).2).mp hexcl) heq

/-! ### Continuous LP relaxations and projection onto the clue-consistent box -/

/-- The clue-consistent box `B(P)` of cell vectors in `[1, 9]^{81}` matching every given clue of
`P`. -/
def ClueConsistentBox (P : SudokuPuzzle) (z : NaturalCellVar) : Prop :=
  (∀ i j : Fin 9, 1 ≤ z i j ∧ z i j ≤ 9) ∧
  (∀ i j : Fin 9, ∀ d : Digit, P i j = some d → z i j = (d.val : ℝ) + 1)

lemma clueConsistentBox_def (P : SudokuPuzzle) (z : NaturalCellVar) :
    ClueConsistentBox P z =
      ((∀ i j : Fin 9, 1 ≤ z i j ∧ z i j ≤ 9) ∧
       (∀ i j : Fin 9, ∀ d : Digit, P i j = some d → z i j = (d.val : ℝ) + 1)) := rfl

@[simp, grind =]
lemma clueConsistentBox_iff {P : SudokuPuzzle} {z : NaturalCellVar} :
    ClueConsistentBox P z ↔
      (∀ i j : Fin 9, 1 ≤ z i j ∧ z i j ≤ 9) ∧
      (∀ i j : Fin 9, ∀ d : Digit, P i j = some d → z i j = (d.val : ℝ) + 1) := Iff.rfl

/-- Continuous LP relaxation of the natural completion model. -/
def NaturalCompletionLPFeasible (P : SudokuPuzzle) (z : NaturalCellVar)
    (y : PairOrderVar) : Prop :=
  (∀ i j : Fin 9, 1 ≤ z i j ∧ z i j ≤ 9) ∧
  (∀ e ∈ peerPairs, 0 ≤ y e ∧ y e ≤ 1) ∧
  NaturalPairConstraints z y ∧
  (∀ i j : Fin 9, ∀ d : Digit, P i j = some d → z i j = (d.val : ℝ) + 1)

lemma naturalCompletionLPFeasible_def (P : SudokuPuzzle) (z : NaturalCellVar)
    (y : PairOrderVar) :
    NaturalCompletionLPFeasible P z y =
      ((∀ i j : Fin 9, 1 ≤ z i j ∧ z i j ≤ 9) ∧
       (∀ e ∈ peerPairs, 0 ≤ y e ∧ y e ≤ 1) ∧
       NaturalPairConstraints z y ∧
       (∀ i j : Fin 9, ∀ d : Digit, P i j = some d → z i j = (d.val : ℝ) + 1)) := rfl

@[simp, grind =]
lemma naturalCompletionLPFeasible_iff {P : SudokuPuzzle} {z : NaturalCellVar}
    {y : PairOrderVar} :
    NaturalCompletionLPFeasible P z y ↔
      (∀ i j : Fin 9, 1 ≤ z i j ∧ z i j ≤ 9) ∧
      (∀ e ∈ peerPairs, 0 ≤ y e ∧ y e ≤ 1) ∧
      NaturalPairConstraints z y ∧
      (∀ i j : Fin 9, ∀ d : Digit, P i j = some d → z i j = (d.val : ℝ) + 1) := Iff.rfl

lemma NaturalCompletionLPFeasible.clueConsistentBox {P : SudokuPuzzle} {z : NaturalCellVar}
    {y : PairOrderVar} (h : NaturalCompletionLPFeasible P z y) : ClueConsistentBox P z :=
  ⟨h.1, h.2.2.2⟩

lemma NaturalCompletionFeasible.lpFeasible {P : SudokuPuzzle} {z : NaturalCellVar}
    {y : PairOrderVar} (h : NaturalCompletionFeasible P z y) :
    NaturalCompletionLPFeasible P z y := by
  obtain ⟨⟨g, rfl⟩, hy_bin, hpair, hclues⟩ := h
  refine ⟨fun i j ↦ naturalCellValOfGrid_bounds g i j, fun e he ↦ ?_, hpair, hclues⟩
  rcases hy_bin e he with h | h <;> simp [h]

/-- Continuous LP relaxation of the cell-witness exclusion model. -/
def NaturalCellWitnessLPFeasible (P : SudokuPuzzle) (zbar : SudokuGrid)
    (z : NaturalCellVar) (y : PairOrderVar) (d : CellWitnessVar) : Prop :=
  NaturalCompletionLPFeasible P z y ∧
  (∀ i j : Fin 9, (0 ≤ d.1 i j ∧ d.1 i j ≤ 1) ∧ (0 ≤ d.2 i j ∧ d.2 i j ≤ 1)) ∧
  NaturalCellWitnessConstraints zbar z d

lemma naturalCellWitnessLPFeasible_def (P : SudokuPuzzle) (zbar : SudokuGrid)
    (z : NaturalCellVar) (y : PairOrderVar) (d : CellWitnessVar) :
    NaturalCellWitnessLPFeasible P zbar z y d =
      (NaturalCompletionLPFeasible P z y ∧
       (∀ i j : Fin 9, (0 ≤ d.1 i j ∧ d.1 i j ≤ 1) ∧ (0 ≤ d.2 i j ∧ d.2 i j ≤ 1)) ∧
       NaturalCellWitnessConstraints zbar z d) := rfl

@[simp, grind =]
lemma naturalCellWitnessLPFeasible_iff {P : SudokuPuzzle} {zbar : SudokuGrid}
    {z : NaturalCellVar} {y : PairOrderVar} {d : CellWitnessVar} :
    NaturalCellWitnessLPFeasible P zbar z y d ↔
      NaturalCompletionLPFeasible P z y ∧
      (∀ i j : Fin 9, (0 ≤ d.1 i j ∧ d.1 i j ≤ 1) ∧ (0 ≤ d.2 i j ∧ d.2 i j ≤ 1)) ∧
      NaturalCellWitnessConstraints zbar z d := Iff.rfl

lemma NaturalCellWitnessFeasible.lpFeasible {P : SudokuPuzzle} {zbar : SudokuGrid}
    {z : NaturalCellVar} {y : PairOrderVar} {d : CellWitnessVar}
    (h : NaturalCellWitnessFeasible P zbar z y d) :
    NaturalCellWitnessLPFeasible P zbar z y d := by
  refine ⟨h.1.lpFeasible, fun i j ↦ ?_, h.2.2⟩
  rcases h.2.1 i j with ⟨h1 | h1, h2 | h2⟩ <;> simp [h1, h2]

/-- Continuous LP relaxation of the row-pair ordering exclusion model. -/
def NaturalRowOrderLPFeasible (P : SudokuPuzzle) (zbar : SudokuGrid)
    (z : NaturalCellVar) (y : PairOrderVar) : Prop :=
  NaturalCompletionLPFeasible P z y ∧ RowOrderExclusion zbar y

lemma naturalRowOrderLPFeasible_def (P : SudokuPuzzle) (zbar : SudokuGrid)
    (z : NaturalCellVar) (y : PairOrderVar) :
    NaturalRowOrderLPFeasible P zbar z y =
      (NaturalCompletionLPFeasible P z y ∧ RowOrderExclusion zbar y) := rfl

@[simp, grind =]
lemma naturalRowOrderLPFeasible_iff {P : SudokuPuzzle} {zbar : SudokuGrid}
    {z : NaturalCellVar} {y : PairOrderVar} :
    NaturalRowOrderLPFeasible P zbar z y ↔
      NaturalCompletionLPFeasible P z y ∧ RowOrderExclusion zbar y := Iff.rfl

/-- Continuous LP relaxation of the full peer-pair ordering exclusion model. -/
def NaturalAllOrderLPFeasible (P : SudokuPuzzle) (zbar : SudokuGrid)
    (z : NaturalCellVar) (y : PairOrderVar) : Prop :=
  NaturalCompletionLPFeasible P z y ∧ AllOrderExclusion zbar y

lemma naturalAllOrderLPFeasible_def (P : SudokuPuzzle) (zbar : SudokuGrid)
    (z : NaturalCellVar) (y : PairOrderVar) :
    NaturalAllOrderLPFeasible P zbar z y =
      (NaturalCompletionLPFeasible P z y ∧ AllOrderExclusion zbar y) := rfl

@[simp, grind =]
lemma naturalAllOrderLPFeasible_iff {P : SudokuPuzzle} {zbar : SudokuGrid}
    {z : NaturalCellVar} {y : PairOrderVar} :
    NaturalAllOrderLPFeasible P zbar z y ↔
      NaturalCompletionLPFeasible P z y ∧ AllOrderExclusion zbar y := Iff.rfl

/-- Explicit pair-inequality slacks under `y = (8 - Δ) / 16` for `Δ ∈ [-8, 8]`. -/
theorem pair_slacks_nonneg {Δ : ℝ} (hlo : -8 ≤ Δ) (hhi : Δ ≤ 8) :
    let y := (8 - Δ) / 16
    (0 ≤ y ∧ y ≤ 1) ∧
    Δ - (1 - 9 * y) = 7 * (8 + Δ) / 16 ∧ 0 ≤ 7 * (8 + Δ) / 16 ∧
    -Δ - (1 - 9 * (1 - y)) = 7 * (8 - Δ) / 16 ∧ 0 ≤ 7 * (8 - Δ) / 16 := by
  dsimp only
  refine ⟨⟨by linarith, by linarith⟩, by ring, by linarith, by ring, by linarith⟩

/-- Orientation independence of ordering disagreement terms under
`y e = (8 - (z e.1 - z e.2)) / 16`: whether `(u, v)` or `(v, u)` is stored in `E`, the
disagreement term equals `(8 + z u - z v) / 16` whenever `zbar u < zbar v`. -/
theorem order_disagreement_orientation_indep (zbar : SudokuGrid) (z : NaturalCellVar)
    (u v : Cell) (hlt : zbar u.1 u.2 < zbar v.1 v.2) (hunit : ShareUnit u v) :
    let y : PairOrderVar := fun e ↦ (8 - (z e.1.1 e.1.2 - z e.2.1 e.2.2)) / 16
    let e := if cellOrderLt u v then (u, v) else (v, u)
    e ∈ peerPairs ∧
      orderExclusionTerm zbar y e = (8 + z u.1 u.2 - z v.1 v.2) / 16 := by
  dsimp only
  have hne : u ≠ v := fun heq ↦ lt_irrefl _ (heq ▸ hlt)
  refine ⟨orderedPair_mem_peerPairs hne hunit, ?_⟩
  split_ifs with hord
  · rw [orderExclusionTerm_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    dsimp only
    ring
  · have hnot : ¬ zbar v.1 v.2 < zbar u.1 u.2 := not_lt_of_gt hlt
    rw [orderExclusionTerm_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    dsimp only
    ring

/-- Generalized `{1, ..., q}` (`q ≥ 2`, `M = q`) pairwise relaxation interval nonemptiness:
for `Δ ∈ [-(q - 1), q - 1]`, the interval `[(1 - Δ) / q, (q - 1 - Δ) / q] ∩ [0, 1]` has
ordered endpoints, lower endpoint at most `1`, upper endpoint at least `0`, and is nonempty,
yielding a witness `y ∈ [0, 1]` satisfying both `M = q` pairwise inequalities. -/
theorem generalized_pair_interval_nonempty (q : ℕ) (hq : 2 ≤ q) (Δ : ℝ)
    (hlo : -((q : ℝ) - 1) ≤ Δ) (hhi : Δ ≤ (q : ℝ) - 1) :
    ((1 - Δ) / (q : ℝ) ≤ ((q : ℝ) - 1 - Δ) / (q : ℝ) ∧
      (1 - Δ) / (q : ℝ) ≤ 1 ∧
      0 ≤ ((q : ℝ) - 1 - Δ) / (q : ℝ)) ∧
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧
      (1 - Δ) / (q : ℝ) ≤ y ∧ y ≤ ((q : ℝ) - 1 - Δ) / (q : ℝ) ∧
      Δ ≥ 1 - (q : ℝ) * y ∧ -Δ ≥ 1 - (q : ℝ) * (1 - y) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hord : (1 - Δ) / (q : ℝ) ≤ ((q : ℝ) - 1 - Δ) / (q : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hqpos.le
  have hle1 : (1 - Δ) / (q : ℝ) ≤ 1 := (div_le_one hqpos).mpr (by linarith)
  have hge0 : 0 ≤ ((q : ℝ) - 1 - Δ) / (q : ℝ) := div_nonneg (by linarith) hqpos.le
  refine ⟨⟨hord, hle1, hge0⟩, max 0 ((1 - Δ) / (q : ℝ)), le_max_left _ _,
    max_le zero_le_one hle1, le_max_right _ _, max_le hge0 hord, ?_, ?_⟩
  · have hmy : (1 - Δ) / (q : ℝ) ≤ max 0 ((1 - Δ) / (q : ℝ)) := le_max_right _ _
    have hmul : 1 - Δ ≤ (q : ℝ) * max 0 ((1 - Δ) / (q : ℝ)) := by
      have hmul' := mul_le_mul_of_nonneg_left hmy hqpos.le
      have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
      rw [mul_div_cancel₀ _ hqne] at hmul'
      exact hmul'
    linarith
  · have hmy : max 0 ((1 - Δ) / (q : ℝ)) ≤ ((q : ℝ) - 1 - Δ) / (q : ℝ) := max_le hge0 hord
    have hmul : (q : ℝ) * max 0 ((1 - Δ) / (q : ℝ)) ≤ (q : ℝ) - 1 - Δ := by
      have hmul' := mul_le_mul_of_nonneg_left hmy hqpos.le
      have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
      rw [mul_div_cancel₀ _ hqne] at hmul'
      exact hmul'
    linarith

private lemma naturalCompletionLPFeasible_of_clueConsistentBox {P : SudokuPuzzle}
    {z : NaturalCellVar} (hz : ClueConsistentBox P z) :
    NaturalCompletionLPFeasible P z
      (fun e ↦ (8 - (z e.1.1 e.1.2 - z e.2.1 e.2.2)) / 16) := by
  let y : PairOrderVar := fun e ↦ (8 - (z e.1.1 e.1.2 - z e.2.1 e.2.2)) / 16
  refine ⟨hz.1, fun e _ ↦ ?_, fun e _ ↦ ?_, hz.2⟩
  · have hu := hz.1 e.1.1 e.1.2
    have hv := hz.1 e.2.1 e.2.2
    exact (pair_slacks_nonneg (Δ := z e.1.1 e.1.2 - z e.2.1 e.2.2)
      (by linarith) (by linarith)).1
  · have hu := hz.1 e.1.1 e.1.2
    have hv := hz.1 e.2.1 e.2.2
    have hs := pair_slacks_nonneg (Δ := z e.1.1 e.1.2 - z e.2.1 e.2.2)
      (by linarith) (by linarith)
    constructor <;> linarith

/-- Projection of the raw natural completion LP relaxation onto `z` equals `ClueConsistentBox P`.
-/
theorem naturalCompletionLPFeasible_iff_clueConsistentBox (P : SudokuPuzzle) (z : NaturalCellVar) :
    (∃ y : PairOrderVar, NaturalCompletionLPFeasible P z y) ↔ ClueConsistentBox P z :=
  ⟨fun ⟨_, hy⟩ ↦ hy.clueConsistentBox,
    fun hz ↦ ⟨_, naturalCompletionLPFeasible_of_clueConsistentBox hz⟩⟩

/-- Projection of the cell-witness exclusion LP relaxation onto `z` equals `ClueConsistentBox P`.
-/
theorem naturalCellWitnessLPFeasible_iff_clueConsistentBox (P : SudokuPuzzle) (zbar : SudokuGrid)
    (hzbar : IsCompletedGrid zbar) (z : NaturalCellVar) :
    (∃ y : PairOrderVar, ∃ d : CellWitnessVar,
      NaturalCellWitnessLPFeasible P zbar z y d) ↔ ClueConsistentBox P z := by
  classical
  constructor
  · rintro ⟨y, d, hcomp, _⟩
    exact hcomp.clueConsistentBox
  · intro hz
    obtain ⟨v, hv⟩ := hzbar.exists_cell_eq 4
    have hzv5 : naturalCellValOfGrid zbar v.1 v.2 = 5 := by
      simp [naturalCellValOfGrid_apply, hv]
      norm_num
    let d : CellWitnessVar :=
      (fun i j ↦ if (i, j) = v then (9 - z v.1 v.2) / 8 else 0,
       fun i j ↦ if (i, j) = v then (z v.1 v.2 - 1) / 8 else 0)
    refine ⟨_, d, naturalCompletionLPFeasible_of_clueConsistentBox hz, fun i j ↦ ?_,
      ?_, ?_, ?_, ?_⟩
    · have hbv := hz.1 v.1 v.2
      by_cases h : (i, j) = v <;> simp only [d, h, ↓reduceIte] <;>
        constructor <;> constructor <;> linarith
    · intro i j
      have hbi := hz.1 i j
      by_cases h : (i, j) = v
      · have hrc : i = v.1 ∧ j = v.2 := Prod.ext_iff.mp h
        have hv1 : naturalCellValOfGrid zbar i j = 5 := hrc.1 ▸ hrc.2 ▸ hzv5
        have hzv : z i j = z v.1 v.2 := hrc.1 ▸ hrc.2 ▸ rfl
        have hd1 : d.1 i j = (9 - z v.1 v.2) / 8 := by simp [d, h]
        rw [hv1, hd1, hzv]
        have hslack : (5 - 1 + (10 - 5) * (1 - (9 - z v.1 v.2) / 8)) - z v.1 v.2 =
            3 * (9 - z v.1 v.2) / 8 := by ring
        have hbv := hz.1 v.1 v.2
        linarith
      · have hd1 : d.1 i j = 0 := by simp [d, h]
        rw [hd1, naturalCellWitness_inactive_less_eq_nine]
        exact hbi.2
    · intro i j
      have hbi := hz.1 i j
      by_cases h : (i, j) = v
      · have hrc : i = v.1 ∧ j = v.2 := Prod.ext_iff.mp h
        have hv1 : naturalCellValOfGrid zbar i j = 5 := hrc.1 ▸ hrc.2 ▸ hzv5
        have hzv : z i j = z v.1 v.2 := hrc.1 ▸ hrc.2 ▸ rfl
        have hd2 : d.2 i j = (z v.1 v.2 - 1) / 8 := by simp [d, h]
        rw [hv1, hd2, hzv]
        have hslack : z v.1 v.2 - (5 + 1 - 5 * (1 - (z v.1 v.2 - 1) / 8)) =
            3 * (z v.1 v.2 - 1) / 8 := by ring
        have hbv := hz.1 v.1 v.2
        linarith
      · have hd2 : d.2 i j = 0 := by simp [d, h]
        rw [hd2, naturalCellWitness_inactive_greater_eq_one]
        exact hbi.1
    · intro i j
      by_cases h : (i, j) = v <;> simp only [d, h, ↓reduceIte] <;> linarith
    · have hsum : ∑ c : Cell, (d.1 c.1 c.2 + d.2 c.1 c.2) =
          (9 - z v.1 v.2) / 8 + (z v.1 v.2 - 1) / 8 := by
        rw [Finset.sum_eq_single v]
        · simp [d]
        · intro c _ hne
          simp [d, hne]
        · intro hmem
          exact absurd (Finset.mem_univ v) hmem
      rw [hsum]
      linarith

private lemma rowOrderExclusion_mid_of_clueConsistentBox {P : SudokuPuzzle} {zbar : SudokuGrid}
    (hzbar : IsCompletedGrid zbar) {z : NaturalCellVar} (hz : ClueConsistentBox P z) :
    RowOrderExclusion zbar (fun e ↦ (8 - (z e.1.1 e.1.2 - z e.2.1 e.2.2)) / 16) := by
  classical
  let y : PairOrderVar := fun e ↦ (8 - (z e.1.1 e.1.2 - z e.2.1 e.2.2)) / 16
  let σ := (Equiv.ofBijective (zbar 0) (hzbar.row_bijective 0)).symm
  have hσ_apply : ∀ d : Fin 9, zbar 0 (σ d) = d := fun d ↦
    (Equiv.ofBijective (zbar 0) (hzbar.row_bijective 0)).apply_symm_apply d
  let pairOf : Fin 8 → Cell × Cell := fun k ↦
    let u : Cell := (0, σ k.castSucc)
    let w : Cell := (0, σ k.succ)
    if cellOrderLt u w then (u, w) else (w, u)
  have hmem : ∀ k : Fin 8, pairOf k ∈ rowPairs := by
    intro k
    have hlt : zbar 0 (σ k.castSucc) < zbar 0 (σ k.succ) := by
      rw [hσ_apply, hσ_apply]
      exact Fin.castSucc_lt_succ
    have hne : ((0 : Fin 9), σ k.castSucc) ≠ ((0 : Fin 9), σ k.succ) := fun heq ↦ by
      have h' : σ k.castSucc = σ k.succ := congrArg Prod.snd heq
      rw [h'] at hlt
      exact lt_irrefl _ hlt
    exact orderedPair_mem_rowPairs hne rfl
  have hterm : ∀ k : Fin 8,
      orderExclusionTerm zbar y (pairOf k) =
        (8 + z 0 (σ k.castSucc) - z 0 (σ k.succ)) / 16 := by
    intro k
    have hlt : zbar 0 (σ k.castSucc) < zbar 0 (σ k.succ) := by
      rw [hσ_apply, hσ_apply]
      exact Fin.castSucc_lt_succ
    exact (order_disagreement_orientation_indep zbar z (0, σ k.castSucc) (0, σ k.succ)
      hlt (Or.inl rfl)).2
  have hinj : Function.Injective pairOf := by
    intro k₁ k₂ heq
    have hmin : ∀ k : Fin 8,
        min (zbar (pairOf k).1.1 (pairOf k).1.2).val
            (zbar (pairOf k).2.1 (pairOf k).2.2).val = k.val := by
      intro k
      dsimp only [pairOf]
      split_ifs <;> simp [hσ_apply]
    exact Fin.ext (by rw [← hmin k₁, ← hmin k₂, heq])
  have hnonneg : ∀ e ∈ rowPairs, 0 ≤ orderExclusionTerm zbar y e := by
    intro e _
    have hu := hz.1 e.1.1 e.1.2
    have hv := hz.1 e.2.1 e.2.2
    have h01 := (pair_slacks_nonneg (Δ := z e.1.1 e.1.2 - z e.2.1 e.2.2)
      (by linarith) (by linarith)).1
    exact (orderExclusionTerm_nonneg_of_unit h01.1 h01.2).1
  have hsub : Finset.univ.image pairOf ⊆ rowPairs := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
    exact hmem k
  have hle_sum : ∑ k : Fin 8, orderExclusionTerm zbar y (pairOf k) ≤
      ∑ e ∈ rowPairs, orderExclusionTerm zbar y e := by
    rw [← Finset.sum_image (f := fun e ↦ orderExclusionTerm zbar y e)
      (fun a _ b _ h ↦ hinj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦ hnonneg e he
  have htelescope :
      ∑ k : Fin 8, orderExclusionTerm zbar y (pairOf k) =
        (64 + z 0 (σ 0) - z 0 (σ 8)) / 16 := by
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Fin.sum_univ_eight]
    norm_num [Fin.castSucc, Fin.succ]
    ring
  have h0 : 1 ≤ z 0 (σ 0) := (hz.1 0 (σ 0)).1
  have h8 : z 0 (σ 8) ≤ 9 := (hz.1 0 (σ 8)).2
  rw [rowOrderExclusion_iff]
  linarith

/-- Projection of the row-order exclusion LP relaxation onto `z` equals `ClueConsistentBox P`. -/
theorem naturalRowOrderLPFeasible_iff_clueConsistentBox (P : SudokuPuzzle) (zbar : SudokuGrid)
    (hzbar : IsCompletedGrid zbar) (z : NaturalCellVar) :
    (∃ y : PairOrderVar, NaturalRowOrderLPFeasible P zbar z y) ↔ ClueConsistentBox P z := by
  constructor
  · rintro ⟨_, hcomp, _⟩
    exact hcomp.clueConsistentBox
  · intro hz
    exact ⟨_, naturalCompletionLPFeasible_of_clueConsistentBox hz,
      rowOrderExclusion_mid_of_clueConsistentBox hzbar hz⟩

/-- Projection of the full-order exclusion LP relaxation onto `z` equals `ClueConsistentBox P`. -/
theorem naturalAllOrderLPFeasible_iff_clueConsistentBox (P : SudokuPuzzle) (zbar : SudokuGrid)
    (hzbar : IsCompletedGrid zbar) (z : NaturalCellVar) :
    (∃ y : PairOrderVar, NaturalAllOrderLPFeasible P zbar z y) ↔ ClueConsistentBox P z := by
  constructor
  · rintro ⟨_, hcomp, _⟩
    exact hcomp.clueConsistentBox
  · intro hz
    let y : PairOrderVar := fun e ↦ (8 - (z e.1.1 e.1.2 - z e.2.1 e.2.2)) / 16
    have hcomp := naturalCompletionLPFeasible_of_clueConsistentBox hz
    have hrow := rowOrderExclusion_mid_of_clueConsistentBox hzbar hz
    have hnonneg : ∀ e ∈ peerPairs, 0 ≤ orderExclusionTerm zbar y e := fun e he ↦
      (orderExclusionTerm_nonneg_of_unit (hcomp.2.1 e he).1 (hcomp.2.1 e he).2).1
    have hle : ∑ e ∈ rowPairs, orderExclusionTerm zbar y e ≤
        ∑ e ∈ peerPairs, orderExclusionTerm zbar y e :=
      Finset.sum_le_sum_of_subset_of_nonneg rowPairs_subset_peerPairs fun e he _ ↦ hnonneg e he
    exact ⟨y, hcomp, le_trans hrow hle⟩

/-- The projections onto `z` of the raw natural completion LP and all three raw uniqueness
certification LPs (cell-witness, row-order, and full-order exclusion) are all exactly the
clue-consistent box `ClueConsistentBox P`. -/
theorem prop_box (P : SudokuPuzzle) (zbar : SudokuGrid) (hzbar : IsCompletedGrid zbar)
    (z : NaturalCellVar) :
    ((∃ y : PairOrderVar, NaturalCompletionLPFeasible P z y) ↔ ClueConsistentBox P z) ∧
    ((∃ y : PairOrderVar, ∃ d : CellWitnessVar,
      NaturalCellWitnessLPFeasible P zbar z y d) ↔ ClueConsistentBox P z) ∧
    ((∃ y : PairOrderVar, NaturalRowOrderLPFeasible P zbar z y) ↔ ClueConsistentBox P z) ∧
    ((∃ y : PairOrderVar, NaturalAllOrderLPFeasible P zbar z y) ↔ ClueConsistentBox P z) :=
  ⟨naturalCompletionLPFeasible_iff_clueConsistentBox P z,
   naturalCellWitnessLPFeasible_iff_clueConsistentBox P zbar hzbar z,
   naturalRowOrderLPFeasible_iff_clueConsistentBox P zbar hzbar z,
   naturalAllOrderLPFeasible_iff_clueConsistentBox P zbar hzbar z⟩

/-- Even when `zbar` is the unique completion of `P` (so all integer certification models are
infeasible), all four raw LP relaxations remain feasible at `naturalCellValOfGrid zbar`. -/
theorem prop_box_feasible_when_unique (P : SudokuPuzzle) (zbar : SudokuGrid)
    (huniq : HasUniqueCompletion P zbar) :
    ClueConsistentBox P (naturalCellValOfGrid zbar) ∧
    (∃ y : PairOrderVar, NaturalCompletionLPFeasible P (naturalCellValOfGrid zbar) y) ∧
    (∃ y : PairOrderVar, ∃ d : CellWitnessVar,
      NaturalCellWitnessLPFeasible P zbar (naturalCellValOfGrid zbar) y d) ∧
    (∃ y : PairOrderVar,
      NaturalRowOrderLPFeasible P zbar (naturalCellValOfGrid zbar) y) ∧
    (∃ y : PairOrderVar,
      NaturalAllOrderLPFeasible P zbar (naturalCellValOfGrid zbar) y) := by
  have hbox : ClueConsistentBox P (naturalCellValOfGrid zbar) :=
    ⟨fun i j ↦ naturalCellValOfGrid_bounds zbar i j, fun i j d hp ↦ by
      simp [naturalCellValOfGrid_apply, huniq.1.2 i j d hp]⟩
  have hprop := prop_box P zbar huniq.1.1 (naturalCellValOfGrid zbar)
  exact ⟨hbox, hprop.1.mpr hbox, hprop.2.1.mpr hbox, hprop.2.2.1.mpr hbox, hprop.2.2.2.mpr hbox⟩

/-! ### Unit sums and row-rank equalities -/

/-- Valid inequalities requiring every row, column, and `3 × 3` block to sum to `45`. -/
def UnitSums45 (z : NaturalCellVar) : Prop :=
  (∀ i : Fin 9, ∑ j : Fin 9, z i j = 45) ∧
  (∀ j : Fin 9, ∑ i : Fin 9, z i j = 45) ∧
  (∀ a b : Fin 3,
    ∑ p : Fin 3 × Fin 3,
      z (Matrix.sudokuBlockEquiv 3 (a, p.1)) (Matrix.sudokuBlockEquiv 3 (b, p.2)) = 45)

lemma unitSums45_def (z : NaturalCellVar) :
    UnitSums45 z =
      ((∀ i : Fin 9, ∑ j : Fin 9, z i j = 45) ∧
       (∀ j : Fin 9, ∑ i : Fin 9, z i j = 45) ∧
       (∀ a b : Fin 3,
         ∑ p : Fin 3 × Fin 3,
           z (Matrix.sudokuBlockEquiv 3 (a, p.1))
             (Matrix.sudokuBlockEquiv 3 (b, p.2)) = 45)) := rfl

@[simp, grind =]
lemma unitSums45_iff {z : NaturalCellVar} :
    UnitSums45 z ↔
      (∀ i : Fin 9, ∑ j : Fin 9, z i j = 45) ∧
      (∀ j : Fin 9, ∑ i : Fin 9, z i j = 45) ∧
      (∀ a b : Fin 3,
        ∑ p : Fin 3 × Fin 3,
          z (Matrix.sudokuBlockEquiv 3 (a, p.1)) (Matrix.sudokuBlockEquiv 3 (b, p.2)) = 45) :=
  Iff.rfl

private lemma sum_digit_val_add_one : (∑ d : Fin 9, ((d.val : ℝ) + 1)) = 45 := by
  have hnat : (∑ d : Fin 9, (d.val + 1)) = 45 := by decide
  exact_mod_cast hnat

/-- Every completed Sudoku grid satisfies the `27` unit-sum equalities `= 45`. -/
theorem IsCompletedGrid.unitSums45 {g : SudokuGrid} (hg : IsCompletedGrid g) :
    UnitSums45 (naturalCellValOfGrid g) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun a b ↦ ?_⟩
  · simp only [naturalCellValOfGrid_apply]
    exact (Fintype.sum_bijective (g i) (hg.row_bijective i)
      (fun j ↦ ((g i j).val : ℝ) + 1) (fun d ↦ ((d.val : ℝ) + 1)) fun _ ↦ rfl).trans
      sum_digit_val_add_one
  · simp only [naturalCellValOfGrid_apply]
    exact (Fintype.sum_bijective (fun i ↦ g i j) (hg.col_bijective j)
      (fun i ↦ ((g i j).val : ℝ) + 1) (fun d ↦ ((d.val : ℝ) + 1)) fun _ ↦ rfl).trans
      sum_digit_val_add_one
  · simp only [naturalCellValOfGrid_apply]
    exact (Fintype.sum_bijective _ (hg.block_bijective a b)
      (fun p ↦ ((g (Matrix.sudokuBlockEquiv 3 (a, p.1))
        (Matrix.sudokuBlockEquiv 3 (b, p.2))).val : ℝ) + 1)
      (fun d ↦ ((d.val : ℝ) + 1)) fun _ ↦ rfl).trans sum_digit_val_add_one

/-- Constant-`5` grid witnessing that the `27` unit sums and box bounds do not enforce the
all-different Sudoku constraints. -/
def constantFiveGrid : NaturalCellVar := fun _ _ ↦ 5

lemma constantFiveGrid_def :
    constantFiveGrid = (fun _ _ ↦ (5 : ℝ)) := rfl

@[simp, grind =]
lemma constantFiveGrid_apply (i j : Fin 9) :
    constantFiveGrid i j = 5 := rfl

/-- The constant-`5` grid satisfies `[1, 9]` box bounds, `UnitSums45`, and even raw LP
feasibility on an empty puzzle, yet equals `naturalCellValOfGrid g` for no completed grid `g`. -/
theorem constantFiveGrid_unitSums45_not_sudoku :
    (∀ i j : Fin 9, 1 ≤ constantFiveGrid i j ∧ constantFiveGrid i j ≤ 9) ∧
    UnitSums45 constantFiveGrid ∧
    (∃ y : PairOrderVar,
      NaturalCompletionLPFeasible (Matrix.of fun _ _ ↦ none) constantFiveGrid y) ∧
    (∀ g : SudokuGrid, IsCompletedGrid g → constantFiveGrid ≠ naturalCellValOfGrid g) := by
  have hbounds : ∀ i j : Fin 9, 1 ≤ constantFiveGrid i j ∧ constantFiveGrid i j ≤ 9 := by
    intro i j
    norm_num [constantFiveGrid_apply]
  have hbox : ClueConsistentBox (Matrix.of fun _ _ ↦ none) constantFiveGrid :=
    ⟨hbounds, fun _ _ _ h ↦ by simp at h⟩
  refine ⟨hbounds, ?_, (naturalCompletionLPFeasible_iff_clueConsistentBox _ _).mpr hbox, ?_⟩
  · refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun a b ↦ ?_⟩ <;> simp [constantFiveGrid_apply] <;> norm_num
  · intro g hg heq
    have h00 : constantFiveGrid 0 0 = naturalCellValOfGrid g 0 0 :=
      congrFun (congrFun heq 0) 0
    have h01 : constantFiveGrid 0 1 = naturalCellValOfGrid g 0 1 :=
      congrFun (congrFun heq 0) 1
    simp only [constantFiveGrid_apply, naturalCellValOfGrid_apply] at h00 h01
    have hval : (g 0 0).val = (g 0 1).val := by
      exact_mod_cast (by linarith : ((g 0 0).val : ℝ) = ((g 0 1).val : ℝ))
    have hinj := hg.row_injective 0 (Fin.ext hval)
    exact absurd hinj (by decide)

/-- Unit sums strictly strengthen the raw LP relaxation: the all-ones vector is raw-LP feasible on
an empty puzzle yet violates `UnitSums45`. -/
theorem unitSums45_eliminates_raw_lp_solution :
    (∃ y : PairOrderVar,
      NaturalCompletionLPFeasible (Matrix.of fun _ _ ↦ none) (fun _ _ ↦ 1) y) ∧
    ¬ UnitSums45 (fun _ _ ↦ 1) := by
  have hbox : ClueConsistentBox (Matrix.of fun _ _ ↦ none) (fun _ _ ↦ 1) :=
    ⟨fun _ _ ↦ by norm_num, fun _ _ _ h ↦ by simp at h⟩
  refine ⟨(naturalCompletionLPFeasible_iff_clueConsistentBox _ _).mpr hbox, fun hu ↦ ?_⟩
  have h0 := hu.1 0
  norm_num at h0

/-- Row-rank equalities coupling cell values `z_{ij}` directly to the row ordering variables
`y_{(i, t), (i, j)}` (`t < j`) and `y_{(i, j), (i, t)}` (`j < t`). -/
def RowRankConstraints (z : NaturalCellVar) (y : PairOrderVar) : Prop :=
  ∀ i j : Fin 9,
    z i j = 1 +
      (∑ t ∈ Finset.univ.filter (· < j), y ((i, t), (i, j))) +
      (∑ t ∈ Finset.univ.filter (j < ·), (1 - y ((i, j), (i, t))))

lemma rowRankConstraints_def (z : NaturalCellVar) (y : PairOrderVar) :
    RowRankConstraints z y =
      (∀ i j : Fin 9,
        z i j = 1 +
          (∑ t ∈ Finset.univ.filter (· < j), y ((i, t), (i, j))) +
          (∑ t ∈ Finset.univ.filter (j < ·), (1 - y ((i, j), (i, t))))) := rfl

@[simp, grind =]
lemma rowRankConstraints_iff {z : NaturalCellVar} {y : PairOrderVar} :
    RowRankConstraints z y ↔
      ∀ i j : Fin 9,
        z i j = 1 +
          (∑ t ∈ Finset.univ.filter (· < j), y ((i, t), (i, j))) +
          (∑ t ∈ Finset.univ.filter (j < ·), (1 - y ((i, j), (i, t)))) := Iff.rfl

/-- Every completed Sudoku grid and its canonical ordering vector satisfy `RowRankConstraints`. -/
theorem IsCompletedGrid.rowRankConstraints {g : SudokuGrid} (hg : IsCompletedGrid g) :
    RowRankConstraints (naturalCellValOfGrid g) (naturalOrderOfGrid g) := by
  classical
  intro i j
  let S := Finset.univ.filter fun t : Fin 9 ↦ g i t < g i j
  let Slt := S.filter (· < j)
  let Sgt := S.filter (j < ·)
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Slt, Sgt, Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2
  have hunion : Slt ∪ Sgt = S := by
    ext t
    simp only [Slt, Sgt, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy t j with hlt | rfl | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact absurd h (lt_irrefl _)
      · exact Or.inr ⟨h, hgt⟩
  have hcard_sum : ((S.card : ℝ)) = (Slt.card : ℝ) + (Sgt.card : ℝ) := by
    have hnat : S.card = Slt.card + Sgt.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    exact_mod_cast hnat
  have hsum1 :
      (∑ t ∈ Finset.univ.filter (· < j), naturalOrderOfGrid g ((i, t), (i, j))) =
        (Slt.card : ℝ) := by
    have hsplit :
        (∑ t ∈ Finset.univ.filter (· < j), naturalOrderOfGrid g ((i, t), (i, j))) =
          ∑ t ∈ Finset.univ.filter (· < j), if g i t < g i j then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [naturalOrderOfGrid_apply]
    rw [hsplit, Finset.sum_boole, Finset.filter_comm]
  have hsum2 :
      (∑ t ∈ Finset.univ.filter (j < ·), (1 - naturalOrderOfGrid g ((i, j), (i, t)))) =
        (Sgt.card : ℝ) := by
    have hsplit :
        (∑ t ∈ Finset.univ.filter (j < ·), (1 - naturalOrderOfGrid g ((i, j), (i, t)))) =
          ∑ t ∈ Finset.univ.filter (j < ·), if g i t < g i j then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hjt : j < t := (Finset.mem_filter.mp ht).2
      have hne : g i j ≠ g i t := fun heq ↦ ne_of_lt hjt (hg.row_injective i heq)
      simp only [naturalOrderOfGrid_apply]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hlt, lt_asymm hlt]
      · simp [hgt, lt_asymm hgt]
    rw [hsplit, Finset.sum_boole, Finset.filter_comm]
  have hval : ((g i j).val : ℝ) = (S.card : ℝ) := by
    exact_mod_cast row_val_eq_card_lt hg i j
  rw [naturalCellValOfGrid_apply, hval, hcard_sum, hsum1, hsum2]
  ring

/-- Summing the row-rank equalities across any row yields the row sum `45` unconditionally,
even for arbitrary fractional `(z, y)` in the LP relaxation. -/
theorem rowRankConstraints_row_sum_eq_45 {z : NaturalCellVar} {y : PairOrderVar}
    (hrank : RowRankConstraints z y) (i : Fin 9) :
    ∑ j : Fin 9, z i j = 45 := by
  classical
  have hrow : ∑ j : Fin 9, z i j =
      (∑ _ : Fin 9, (1 : ℝ)) +
      (∑ j : Fin 9, ∑ t ∈ Finset.univ.filter (· < j), y ((i, t), (i, j))) +
      (∑ j : Fin 9, ∑ t ∈ Finset.univ.filter (j < ·), (1 - y ((i, j), (i, t)))) := by
    rw [Finset.sum_congr rfl fun j _ ↦ hrank i j, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
  have hswap :
      (∑ j : Fin 9, ∑ t ∈ Finset.univ.filter (· < j), y ((i, t), (i, j))) =
        ∑ j : Fin 9, ∑ t ∈ Finset.univ.filter (j < ·), y ((i, j), (i, t)) := by
    calc
      (∑ j : Fin 9, ∑ t ∈ Finset.univ.filter (· < j), y ((i, t), (i, j)))
          = ∑ j : Fin 9, ∑ t : Fin 9, if t < j then y ((i, t), (i, j)) else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_filter]
      _ = ∑ t : Fin 9, ∑ j : Fin 9, if t < j then y ((i, t), (i, j)) else 0 :=
            Finset.sum_comm
      _ = ∑ j : Fin 9, ∑ t ∈ Finset.univ.filter (j < ·), y ((i, j), (i, t)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_filter]
  have hcombine :
      (∑ j : Fin 9, ∑ t ∈ Finset.univ.filter (j < ·), y ((i, j), (i, t))) +
      (∑ j : Fin 9, ∑ t ∈ Finset.univ.filter (j < ·), (1 - y ((i, j), (i, t)))) = 36 := by
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ j : Fin 9,
        (∑ t ∈ Finset.univ.filter (j < ·), y ((i, j), (i, t))) +
        (∑ t ∈ Finset.univ.filter (j < ·), (1 - y ((i, j), (i, t)))) =
          ∑ _ ∈ Finset.univ.filter (j < ·), (1 : ℝ) := by
      intro j
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl fun j _ ↦ hinner j]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hnat : (∑ j : Fin 9, (Finset.univ.filter (j < ·)).card) = 36 := by decide
    exact_mod_cast hnat
  have hones : (∑ _ : Fin 9, (1 : ℝ)) = 9 := by norm_num
  rw [hrow, hones, hswap, add_assoc, hcombine]
  norm_num

end Papers.arxiv_2610_37411
