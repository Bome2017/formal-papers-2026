/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Huang (with appendix by Kenny Lau),
   "A quadratic form generalization of rational dinv", arXiv:2604.13238 (v1),
   https://arxiv.org/abs/2604.13238.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13238.GapPoset

/-!
# Upper Boundary, Arrow Sets, Cross-Hook Slopes, and Combinatorial `dinv`

This module formalizes the boundary-reduction combinatorics for the quadratic and raw bilinear
forms on `gapDiagram a b`, documents and disproves the literal fourth-quadrant typo in the
printed upper-boundary definition (equation (2)), establishes the finite arrow decomposition
for $B'(\mathbf{1}_D, \mathbf{1}_E)$ and $Q(\mathbf{1}_D)$, and develops the mixed cross-hook
slopes $m_D^E(c) < M_D^E(c)$, combinatorial $\mathtt{dinv}$, $\mathtt{dinv}(D, E)$, and the
blue/red cell partition identities.

## Main declarations

- `Papers.arxiv_2604_13238.cellInGrid`, `Papers.arxiv_2604_13238.fourthQuadrantGrid`,
  `Papers.arxiv_2604_13238.bottomRowGrid`, `Papers.arxiv_2604_13238.upperBoundaryPrinted`,
  `Papers.arxiv_2604_13238.upperBoundary`, `Papers.arxiv_2604_13238.upperBoundaryCell`:
  grid embeddings of Young diagrams, the bottom row $B$, the literal printed upper boundary,
  and the repaired upper boundary $U_D$.
- `Papers.arxiv_2604_13238.erratum_eqU_pointwise_counterexample`,
  `Papers.arxiv_2604_13238.erratum_eqU_infinite_arrows_singleton`,
  `Papers.arxiv_2604_13238.erratum_eqU_deficit_disproof`: compiling Lean disproofs showing that
  the literal equation (2) definition violates equation (3), produces
  infinitely many arrows even on a singleton diagram, and falsifies Lemma 3.1 and Lemma 4.1.
- `Papers.arxiv_2604_13238.reduction_to_boundary`, `Papers.arxiv_2604_13238.arrowSet`,
  `Papers.arxiv_2604_13238.blueArrowSet`, `Papers.arxiv_2604_13238.redArrowSet`,
  `Papers.arxiv_2604_13238.gapRawBilin_indicator_eq`,
  `Papers.arxiv_2604_13238.gapQuadForm_indicator_eq`: boundary indicator identity, finite
  arrow sets $N(X, Y) = N_b(X, Y) \sqcup N_r(X, Y)$, and the raw bilinear and quadratic deficit
  formulas (Lemma 4.1, Lemma 3.1).
- `Papers.arxiv_2604_13238.smallCrossHookSlope`,
  `Papers.arxiv_2604_13238.largeCrossHookSlope`, `Papers.arxiv_2604_13238.asymCrossDinv`,
  `Papers.arxiv_2604_13238.dinv`, `Papers.arxiv_2604_13238.crossDinv`,
  `Papers.arxiv_2604_13238.blueCrossCells`, `Papers.arxiv_2604_13238.redCrossCells`:
  mixed cross hook slopes $m_D^E(c)$ and $M_D^E(c)$ (using `WithTop ℚ` to guard zero arms),
  coprime slope strictness, combinatorial `dinv`, symmetric cross-`dinv`, and the blue/red
  partition identities.

## Source correspondence

Source file: `quadratic-form-dinv.tex`

- Section 1 (lines 71–89): `armLength_eq_sSup`, `legLength_eq_sSup`, `dinv`,
  `smallCrossHookSlope`, `largeCrossHookSlope`, `crossDinv`, `crossDinv_nonneg`,
  `crossDinv_le_card_inf`, `crossDinv_self`, `crossDinv_comm`.
- Section 3.1 (Equation (2), Equation (3), Lemma 3.1, lines 172–207):
  `fourthQuadrantGrid`, `bottomRowGrid`, `upperBoundary`, `reduction_to_boundary`,
  `gapQuadForm_indicator_eq`.
- Section 3.2 (lines 209–252): `blueArrowSet`, `redArrowSet`, `redArrowSet_diag_iff`,
  `smallCrossHookSlope_lt_largeCrossHookSlope`, `dinv_eq_card_sub`.
- Section 4 (Lemma 4.1, lines 353–434): `arrowSet`, `gapRawBilin_indicator_eq`,
  `asymCrossDinv`, `blueCrossCells`, `redCrossCells`,
  `card_blueCrossCells_add_redCrossCells_swap`,
  `card_redCrossCells_add_blueCrossCells_swap`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2604_13238

/-! ### Grid subsets, upper boundary, and equation (2) disproofs -/

/-- Image of the cells of a `YoungDiagram` in $\mathbb{Z}^2$ via `(i, j) ↦ (j + 1, i + 1)`. -/
def cellInGrid (D : YoungDiagram) : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ gridToCell p ∈ D}

/-- Definitional unfolding of `Papers.arxiv_2604_13238.cellInGrid`. -/
theorem cellInGrid_def (D : YoungDiagram) :
    cellInGrid D = {p : ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ gridToCell p ∈ D} := rfl

/-- Membership characterization for `Papers.arxiv_2604_13238.cellInGrid`. -/
@[simp, grind =]
theorem mem_cellInGrid_iff (D : YoungDiagram) {p : ℤ × ℤ} :
    p ∈ cellInGrid D ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ gridToCell p ∈ D := Iff.rfl

/-- Decidability of membership in `Papers.arxiv_2604_13238.cellInGrid`. -/
instance decidableMemCellInGrid (D : YoungDiagram) (p : ℤ × ℤ) :
    Decidable (p ∈ cellInGrid D) :=
  decidable_of_iff (1 ≤ p.1 ∧ 1 ≤ p.2 ∧ gridToCell p ∈ D) (mem_cellInGrid_iff D).symm

/-- Membership of `cellToGrid c` in `cellInGrid D`. -/
theorem cellToGrid_mem_cellInGrid_iff (D : YoungDiagram) (c : ℕ × ℕ) :
    cellToGrid c ∈ cellInGrid D ↔ c ∈ D := by
  rw [mem_cellInGrid_iff, gridToCell_cellToGrid]
  exact ⟨fun h ↦ h.2.2, fun hc ↦ ⟨by simp, by simp, hc⟩⟩

/-- Every point of `cellInGrid D` is `cellToGrid c` for `c = gridToCell p ∈ D`. -/
theorem cellToGrid_gridToCell_of_mem_cellInGrid {D : YoungDiagram} {p : ℤ × ℤ}
    (hp : p ∈ cellInGrid D) :
    cellToGrid (gridToCell p) = p :=
  cellToGrid_gridToCell hp.1 hp.2.1

/-- `cellInGrid (gapDiagram a b)` coincides with `gridGapSet a b`. -/
theorem cellInGrid_gapDiagram (a b : ℕ) :
    cellInGrid (gapDiagram a b) = gridGapSet a b := by
  ext p
  rw [mem_cellInGrid_iff, mem_gridGapSet_iff, mem_gapDiagram_iff]
  constructor
  · rintro ⟨hp1, hp2, hpos⟩
    refine ⟨hp1, hp2, ?_⟩
    rwa [cellToGrid_gridToCell hp1 hp2] at hpos
  · rintro ⟨hp1, hp2, hpos⟩
    refine ⟨hp1, hp2, ?_⟩
    rwa [cellToGrid_gridToCell hp1 hp2]

/-- Points of `cellInGrid D` for `D ≤ gapDiagram a b` lie in `gridGapSet a b`. -/
theorem mem_gridGapSet_of_mem_cellInGrid {a b : ℕ} {D : YoungDiagram}
    (hD : D ≤ gapDiagram a b) {p : ℤ × ℤ} (hp : p ∈ cellInGrid D) :
    p ∈ gridGapSet a b := by
  rcases (mem_cellInGrid_iff D).mp hp with ⟨hp1, hp2, hmem⟩
  rw [mem_gridGapSet_iff]
  refine ⟨hp1, hp2, ?_⟩
  have hg := mem_gapDiagram_iff.mp (hD hmem)
  rwa [cellToGrid_gridToCell hp1 hp2] at hg

/-- Fourth-quadrant integer lattice $\mathbb{Z}_{\ge 1} \times \mathbb{Z}_{\le 0}$. -/
def fourthQuadrantGrid : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | 1 ≤ p.1 ∧ p.2 ≤ 0}

/-- Definitional unfolding of `Papers.arxiv_2604_13238.fourthQuadrantGrid`. -/
theorem fourthQuadrantGrid_def :
    fourthQuadrantGrid = {p : ℤ × ℤ | 1 ≤ p.1 ∧ p.2 ≤ 0} := rfl

/-- Membership characterization for `Papers.arxiv_2604_13238.fourthQuadrantGrid`. -/
@[simp, grind =]
theorem mem_fourthQuadrantGrid_iff {p : ℤ × ℤ} :
    p ∈ fourthQuadrantGrid ↔ 1 ≤ p.1 ∧ p.2 ≤ 0 := Iff.rfl

/-- Decidability of membership in `Papers.arxiv_2604_13238.fourthQuadrantGrid`. -/
instance decidableMemFourthQuadrantGrid (p : ℤ × ℤ) :
    Decidable (p ∈ fourthQuadrantGrid) :=
  decidable_of_iff (1 ≤ p.1 ∧ p.2 ≤ 0) mem_fourthQuadrantGrid_iff.symm

/-- Bottom row $B = \mathbb{Z}_{\ge 1} \times \{1\}$ of the first quadrant. -/
def bottomRowGrid : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | 1 ≤ p.1 ∧ p.2 = 1}

/-- Definitional unfolding of `Papers.arxiv_2604_13238.bottomRowGrid`. -/
theorem bottomRowGrid_def :
    bottomRowGrid = {p : ℤ × ℤ | 1 ≤ p.1 ∧ p.2 = 1} := rfl

/-- Membership characterization for `Papers.arxiv_2604_13238.bottomRowGrid`. -/
@[simp, grind =]
theorem mem_bottomRowGrid_iff {p : ℤ × ℤ} :
    p ∈ bottomRowGrid ↔ 1 ≤ p.1 ∧ p.2 = 1 := Iff.rfl

/-- Decidability of membership in `Papers.arxiv_2604_13238.bottomRowGrid`. -/
instance decidableMemBottomRowGrid (p : ℤ × ℤ) :
    Decidable (p ∈ bottomRowGrid) :=
  decidable_of_iff (1 ≤ p.1 ∧ p.2 = 1) mem_bottomRowGrid_iff.symm

/-- Unfiltered upper-boundary candidate `(x, y) ∉ D` with `(x, y - 1) ∈ D ∪ (ℤ_{≥ 1} × ℤ_{≤ 0})`
(without excluding the fourth quadrant). -/
def upperBoundaryPrinted (D : YoungDiagram) : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | p ∉ cellInGrid D ∧ p + (0, -1) ∈ cellInGrid D ∪ fourthQuadrantGrid}

/-- Definitional unfolding of `Papers.arxiv_2604_13238.upperBoundaryPrinted`. -/
theorem upperBoundaryPrinted_def (D : YoungDiagram) :
    upperBoundaryPrinted D =
      {p : ℤ × ℤ | p ∉ cellInGrid D ∧ p + (0, -1) ∈ cellInGrid D ∪ fourthQuadrantGrid} := rfl

/-- Membership characterization for `Papers.arxiv_2604_13238.upperBoundaryPrinted`. -/
@[simp, grind =]
theorem mem_upperBoundaryPrinted_iff (D : YoungDiagram) {p : ℤ × ℤ} :
    p ∈ upperBoundaryPrinted D ↔
      p ∉ cellInGrid D ∧ p + (0, -1) ∈ cellInGrid D ∪ fourthQuadrantGrid := Iff.rfl

/-- Decidability of membership in `Papers.arxiv_2604_13238.upperBoundaryPrinted`. -/
instance decidableMemUpperBoundaryPrinted (D : YoungDiagram) (p : ℤ × ℤ) :
    Decidable (p ∈ upperBoundaryPrinted D) :=
  decidable_of_iff
    (p ∉ cellInGrid D ∧ (p + (0, -1) ∈ cellInGrid D ∨ p + (0, -1) ∈ fourthQuadrantGrid))
    (mem_upperBoundaryPrinted_iff D).symm

/-- Repaired upper boundary $U_D$: cells just above $D \cup (\mathbb{Z}_{\ge 1} \times
\mathbb{Z}_{\le 0})$ lying in $\mathbb{Z}_{\ge 1}^2$. -/
def upperBoundary (D : YoungDiagram) : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ |
    p ∉ cellInGrid D ∪ fourthQuadrantGrid ∧
      p + (0, -1) ∈ cellInGrid D ∪ fourthQuadrantGrid}

/-- Definitional unfolding of `Papers.arxiv_2604_13238.upperBoundary`. -/
theorem upperBoundary_def (D : YoungDiagram) :
    upperBoundary D =
      {p : ℤ × ℤ |
        p ∉ cellInGrid D ∪ fourthQuadrantGrid ∧
          p + (0, -1) ∈ cellInGrid D ∪ fourthQuadrantGrid} := rfl

/-- Membership characterization for `Papers.arxiv_2604_13238.upperBoundary`. -/
@[simp, grind =]
theorem mem_upperBoundary_iff (D : YoungDiagram) {p : ℤ × ℤ} :
    p ∈ upperBoundary D ↔
      p ∉ cellInGrid D ∪ fourthQuadrantGrid ∧
        p + (0, -1) ∈ cellInGrid D ∪ fourthQuadrantGrid := Iff.rfl

/-- Decidability of membership in `Papers.arxiv_2604_13238.upperBoundary`. -/
instance decidableMemUpperBoundary (D : YoungDiagram) (p : ℤ × ℤ) :
    Decidable (p ∈ upperBoundary D) :=
  decidable_of_iff
    (¬(p ∈ cellInGrid D ∨ p ∈ fourthQuadrantGrid) ∧
      (p + (0, -1) ∈ cellInGrid D ∨ p + (0, -1) ∈ fourthQuadrantGrid))
    (mem_upperBoundary_iff D).symm

/-- Canonical upper-boundary point of `D` in `0`-indexed Young column `col` (`x = col + 1`). -/
def upperBoundaryCell (D : YoungDiagram) (col : ℕ) : ℤ × ℤ :=
  cellToGrid (D.colLen col, col)

/-- Definitional unfolding of `Papers.arxiv_2604_13238.upperBoundaryCell`. -/
theorem upperBoundaryCell_def (D : YoungDiagram) (col : ℕ) :
    upperBoundaryCell D col = cellToGrid (D.colLen col, col) := rfl

/-- Coordinates of `Papers.arxiv_2604_13238.upperBoundaryCell`. -/
@[simp, grind =]
theorem upperBoundaryCell_eq (D : YoungDiagram) (col : ℕ) :
    upperBoundaryCell D col = ((col : ℤ) + 1, (D.colLen col : ℤ) + 1) := by
  rw [upperBoundaryCell_def, cellToGrid_def]

/-- `upperBoundary D` is the intersection of `upperBoundaryPrinted D` with `{p | 1 ≤ p.2}`. -/
theorem upperBoundary_eq_upperBoundaryPrinted_inter_pos (D : YoungDiagram) :
    upperBoundary D = upperBoundaryPrinted D ∩ {p : ℤ × ℤ | 1 ≤ p.2} := by
  ext p
  simp only [mem_upperBoundary_iff, mem_upperBoundaryPrinted_iff, Set.mem_inter_iff,
    Set.mem_union, mem_cellInGrid_iff, mem_fourthQuadrantGrid_iff, Set.mem_ofPred_eq,
    Prod.fst_add, Prod.snd_add, add_zero]
  constructor
  · rintro ⟨hnot, hdown⟩
    have hx : 1 ≤ p.1 := by rcases hdown with h | h <;> exact h.1
    refine ⟨⟨fun hcell ↦ hnot (Or.inl hcell), hdown⟩, ?_⟩
    by_contra hle
    exact hnot (Or.inr ⟨hx, by omega⟩)
  · rintro ⟨⟨hnotcell, hdown⟩, hp2⟩
    refine ⟨?_, hdown⟩
    rintro (hcell | hq)
    · exact hnotcell hcell
    · have := hq.2; omega

/-- Every column `col : ℕ` places `upperBoundaryCell D col` in `upperBoundary D`. -/
theorem upperBoundaryCell_mem_upperBoundary (D : YoungDiagram) (col : ℕ) :
    upperBoundaryCell D col ∈ upperBoundary D := by
  rw [upperBoundaryCell_def, mem_upperBoundary_iff, Set.mem_union, Set.mem_union]
  refine ⟨?_, ?_⟩
  · rintro (hc | hq)
    · rw [cellToGrid_mem_cellInGrid_iff, YoungDiagram.mem_iff_lt_colLen] at hc
      exact (lt_irrefl (D.colLen col)) hc
    · simp only [mem_fourthQuadrantGrid_iff, cellToGrid_snd] at hq; omega
  · cases hlen : D.colLen col with
    | zero =>
      right
      simp [cellToGrid_def, fourthQuadrantGrid_def]
    | succ k =>
      left
      rw [mem_cellInGrid_iff]
      have hfst : (cellToGrid (k + 1, col) + (0, -1)).1 = (col : ℤ) + 1 := by
        simp [cellToGrid_def]
      have hsnd : (cellToGrid (k + 1, col) + (0, -1)).2 = (k : ℤ) + 1 := by
        simp [cellToGrid_def]
      refine ⟨by omega, by omega, ?_⟩
      have hgc : gridToCell (cellToGrid (k + 1, col) + (0, -1)) = (k, col) := by
        ext <;> simp [gridToCell_def, hfst, hsnd]
      rw [hgc, YoungDiagram.mem_iff_lt_colLen, hlen]
      omega

/-- Exact column-length characterization of `upperBoundary D`: a grid point lies in
`upperBoundary D` iff it equals `upperBoundaryCell D col` for some column `col : ℕ`. -/
theorem mem_upperBoundary_iff_exists_col (D : YoungDiagram) {p : ℤ × ℤ} :
    p ∈ upperBoundary D ↔ ∃ col : ℕ, p = upperBoundaryCell D col := by
  constructor
  · intro hp
    rw [mem_upperBoundary_iff, Set.mem_union, Set.mem_union] at hp
    rcases hp with ⟨hnot, hdown⟩
    have hx : 1 ≤ p.1 := by
      rcases hdown with h | h <;> simpa using h.1
    have hy : 1 ≤ p.2 := by
      by_contra hle
      exact hnot (Or.inr ⟨hx, by omega⟩)
    let col : ℕ := (p.1 - 1).toNat
    have hcol : (col : ℤ) + 1 = p.1 := by dsimp [col]; omega
    refine ⟨col, ?_⟩
    rw [upperBoundaryCell_eq, hcol]
    refine Prod.ext rfl ?_
    have hge : D.colLen col ≤ (p.2 - 1).toNat := by
      by_contra hlt
      push Not at hlt
      apply hnot
      left
      refine ⟨hx, hy, ?_⟩
      rw [gridToCell_def, YoungDiagram.mem_iff_lt_colLen]
      exact hlt
    have hle : (p.2 - 1).toNat ≤ D.colLen col := by
      rcases hdown with hcell | hq
      · simp only [mem_cellInGrid_iff, Prod.fst_add, add_zero, Prod.snd_add] at hcell
        have hgc : gridToCell (p + (0, -1)) = ((p.2 - 2).toNat, col) := by
          rw [gridToCell_def, Prod.fst_add, Prod.snd_add, add_zero]
          ext
          · omega
          · rfl
        have hmem : ((p.2 - 2).toNat, col) ∈ D := hgc ▸ hcell.2.2
        rw [YoungDiagram.mem_iff_lt_colLen] at hmem
        omega
      · simp only [mem_fourthQuadrantGrid_iff, Prod.snd_add] at hq
        have hp2_eq : p.2 = 1 := by omega
        simp [hp2_eq]
    have heq : (p.2 - 1).toNat = D.colLen col := le_antisymm hle hge
    omega
  · rintro ⟨col, rfl⟩
    exact upperBoundaryCell_mem_upperBoundary D col

/-- Functional uniqueness of the upper boundary in each column `c.2`: if `(row, c.2)` in grid
coordinates belongs to `upperBoundary D`, then `row = D.colLen c.2`. -/
theorem eq_colLen_of_cellToGrid_mem_upperBoundary {D : YoungDiagram} {row col : ℕ}
    (hp : cellToGrid (row, col) ∈ upperBoundary D) :
    row = D.colLen col := by
  rw [mem_upperBoundary_iff_exists_col] at hp
  rcases hp with ⟨col', hcol'⟩
  rw [cellToGrid_def, upperBoundaryCell_eq, Prod.mk.injEq] at hcol'
  have hcc : col = col' := by omega
  subst hcc
  omega

/-- The interior `cellInGrid D` and upper boundary `upperBoundary D` are disjoint. -/
theorem disjoint_cellInGrid_upperBoundary (D : YoungDiagram) :
    Disjoint (cellInGrid D) (upperBoundary D) := by
  rw [Set.disjoint_left]
  intro p hp hu
  exact ((mem_upperBoundary_iff D).mp hu).1 (Or.inl hp)

/-- Grid arrows `N(X, Y) = {(i, j) ∈ X × Y : i → j}`. -/
def arrowSet (a b : ℕ) (X Y : Set (ℤ × ℤ)) : Set ((ℤ × ℤ) × (ℤ × ℤ)) :=
  {p | p.1 ∈ X ∧ p.2 ∈ Y ∧ gridArrow a b p.1 p.2}

/-- Definitional unfolding of `Papers.arxiv_2604_13238.arrowSet`. -/
theorem arrowSet_def (a b : ℕ) (X Y : Set (ℤ × ℤ)) :
    arrowSet a b X Y = {p | p.1 ∈ X ∧ p.2 ∈ Y ∧ gridArrow a b p.1 p.2} := rfl

/-- Membership characterization for `Papers.arxiv_2604_13238.arrowSet`. -/
@[simp, grind =]
theorem mem_arrowSet_iff (a b : ℕ) (X Y : Set (ℤ × ℤ)) {p : (ℤ × ℤ) × (ℤ × ℤ)} :
    p ∈ arrowSet a b X Y ↔ p.1 ∈ X ∧ p.2 ∈ Y ∧ gridArrow a b p.1 p.2 := Iff.rfl

/-- Pointwise boundary-reduction counterexample: without excluding
$\mathbb{Z}_{\ge 1} \times \mathbb{Z}_{\le 0}$ from `upperBoundaryPrinted D`, the boundary
indicator identity fails at `j = (1, 0)`. -/
theorem erratum_eqU_pointwise_counterexample :
    let D : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)
    let j : ℤ × ℤ := (1, 0)
    (if j ∈ cellInGrid D then (1 : ℝ) else 0) -
        (if j + (0, -1) ∈ cellInGrid D then (1 : ℝ) else 0) ≠
      (if j ∈ bottomRowGrid then (1 : ℝ) else 0) -
        (if j ∈ upperBoundaryPrinted D then (1 : ℝ) else 0) := by
  intro D j
  have hj_notD : j ∉ cellInGrid D := by simp [j]
  have hjb_notD : j + (0, -1) ∉ cellInGrid D := by simp [j]
  have hj_notB : j ∉ bottomRowGrid := by simp [j]
  have hj_U : j ∈ upperBoundaryPrinted D := by
    refine ⟨hj_notD, Or.inr ⟨by simp [j], by simp [j]⟩⟩
  simp only [hj_notD, hjb_notD, hj_notB, hj_U, ↓reduceIte, sub_self, zero_sub]
  norm_num

/-- Infinite-arrow counterexample: for `(a, b) = (3, 5)` and the singleton diagram
`D = {(0, 0)}`, the fourth-quadrant-unfiltered set `upperBoundaryPrinted D` produces infinitely many
arrows `k ↦ ((1, 1), (2 + 5 * k, -3 * k))` in `arrowSet 3 5 (cellInGrid D)
(upperBoundaryPrinted D)`. -/
theorem erratum_eqU_infinite_arrows_singleton :
    let D : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)
    (arrowSet 3 5 (cellInGrid D) (upperBoundaryPrinted D)).Infinite := by
  intro D
  let f : ℕ → (ℤ × ℤ) × (ℤ × ℤ) := fun k ↦ ((1, 1), (2 + 5 * (k : ℤ), -3 * (k : ℤ)))
  have hc : ((1 : ℤ), (1 : ℤ)) ∈ cellInGrid D := by
    refine ⟨by decide, by decide, ?_⟩
    rw [YoungDiagram.mem_ofRowLens]
    exact ⟨by decide, by decide⟩
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ fun k ↦ ?_
  · intro k₁ k₂ h
    have hx := congrArg (fun q : (ℤ × ℤ) × (ℤ × ℤ) ↦ q.2.1) h
    dsimp [f] at hx
    omega
  · change ((1 : ℤ), (1 : ℤ)) ∈ cellInGrid D ∧
      (2 + 5 * (k : ℤ), -3 * (k : ℤ)) ∈ upperBoundaryPrinted D ∧
        gridArrow 3 5 (1, 1) (2 + 5 * (k : ℤ), -3 * (k : ℤ))
    refine ⟨hc, ⟨fun hm ↦ ?_, Or.inr ?_⟩, ?_⟩
    · have := hm.2.1; omega
    · rw [mem_fourthQuadrantGrid_iff, Prod.fst_add, Prod.snd_add]; exact ⟨by omega, by omega⟩
    · rw [gridArrow_def, gridGapValue_apply, gridGapValue_apply]; omega

/-- Deficit-formula counterexample against `upperBoundaryPrinted`: for `(a, b) = (3, 5)` and
`D = ofRowLens [1, 1]` (`{(0, 0), (1, 0)} ≤ gapDiagram 3 5`), `Q(1_D) = 1` whereas
`|D| - |N(D, U_printed)| = 2 - 0 = 2 ≠ 1` because `N(D, U_printed)` is infinite (so its
`Set.ncard` is `0`). -/
theorem erratum_eqU_deficit_disproof :
    let D : YoungDiagram := YoungDiagram.ofRowLens [1, 1] (by decide)
    D ≤ gapDiagram 3 5 ∧
      gapQuadForm 3 5 (gapIndicator 3 5 D) ≠
        (D.cells.card : ℝ) -
          ((arrowSet 3 5 (cellInGrid D) (upperBoundaryPrinted D)).ncard : ℝ) := by
  intro D
  have hsub : D ≤ gapDiagram 3 5 := by
    intro ⟨i, j⟩ hc
    rw [YoungDiagram.mem_ofRowLens] at hc
    rcases hc with ⟨hi, hj⟩
    simp only [List.length_cons, List.length_nil] at hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;>
      · have hj0 : j = 0 := by simp at hj; omega
        subst hj0
        rw [mem_gapDiagram_iff, gridGapValue_def, cellToGrid_def]
        decide
  refine ⟨hsub, ?_⟩
  let f : ℕ → (ℤ × ℤ) × (ℤ × ℤ) := fun k ↦ ((1, 1), (2 + 5 * (k : ℤ), -3 * (k : ℤ)))
  have hc : ((1 : ℤ), (1 : ℤ)) ∈ cellInGrid D := by
    refine ⟨by decide, by decide, ?_⟩
    rw [YoungDiagram.mem_ofRowLens]
    exact ⟨by decide, by decide⟩
  have hinf : (arrowSet 3 5 (cellInGrid D) (upperBoundaryPrinted D)).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := f) ?_ fun k ↦ ?_
    · intro k₁ k₂ h
      have hx := congrArg (fun q : (ℤ × ℤ) × (ℤ × ℤ) ↦ q.2.1) h
      dsimp [f] at hx
      omega
    · change ((1 : ℤ), (1 : ℤ)) ∈ cellInGrid D ∧
        (2 + 5 * (k : ℤ), -3 * (k : ℤ)) ∈ upperBoundaryPrinted D ∧
          gridArrow 3 5 (1, 1) (2 + 5 * (k : ℤ), -3 * (k : ℤ))
      refine ⟨hc, ⟨fun hm ↦ ?_, Or.inr ?_⟩, ?_⟩
      · have := hm.2.1; omega
      · rw [mem_fourthQuadrantGrid_iff, Prod.fst_add, Prod.snd_add]; exact ⟨by omega, by omega⟩
      · rw [gridArrow_def, gridGapValue_apply, gridGapValue_apply]; omega
  have hnc : (arrowSet 3 5 (cellInGrid D) (upperBoundaryPrinted D)).ncard = 0 := hinf.ncard
  have hcard : D.cells.card = 2 := by
    have hDcells : D.cells = {(0, 0), (1, 0)} := by
      ext ⟨i, j⟩
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens]
      simp only [List.length_cons, List.length_nil, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hi, hj⟩
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · left; exact ⟨rfl, by simp at hj; omega⟩
        · right; exact ⟨rfl, by simp at hj; omega⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨by decide, by decide⟩
        · exact ⟨by decide, by decide⟩
    rw [hDcells]; decide
  have hQ : gapQuadForm 3 5 (gapIndicator 3 5 D) = 1 := by
    have h0D : (0, 0) ∈ D := by rw [YoungDiagram.mem_ofRowLens]; exact ⟨by decide, by decide⟩
    have h1D : (1, 0) ∈ D := by rw [YoungDiagram.mem_ofRowLens]; exact ⟨by decide, by decide⟩
    let c₀ : ↥(gapDiagram 3 5) := ⟨(0, 0), hsub h0D⟩
    let c₁ : ↥(gapDiagram 3 5) := ⟨(1, 0), hsub h1D⟩
    have hother : ∀ c : ↥(gapDiagram 3 5), c ∈ ({c₀, c₁} : Finset _) ∨ c.1 ∉ D := by
      intro ⟨⟨i, j⟩, hcG⟩
      by_cases hcmem : (i, j) ∈ D
      · left
        rw [YoungDiagram.mem_ofRowLens] at hcmem
        rcases hcmem with ⟨hi, hj⟩
        simp only [List.length_cons, List.length_nil] at hi
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · have : j = 0 := by simp at hj; omega
          subst this; exact Finset.mem_insert_self _ _
        · have : j = 0 := by simp at hj; omega
          subst this; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact Or.inr hcmem
    rw [gapQuadForm_apply]
    have hsum_eq : ∀ f : ↥(gapDiagram 3 5) → ℝ, (∀ c, c.1 ∉ D → f c = 0) →
        ∑ c : ↥(gapDiagram 3 5), f c = f c₀ + f c₁ := by
      intro f hf
      have hsub_fin : ({c₀, c₁} : Finset ↥(gapDiagram 3 5)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub_fin (fun c _ hcnot ↦ by
        rcases hother c with hin | hnotD
        · exact absurd hin hcnot
        · exact hf c hnotD)]
      rw [Finset.sum_pair (by intro h; have := congrArg Subtype.val h; simp [c₀, c₁] at this)]
    rw [hsum_eq _ (fun i hi ↦ by
      rw [Finset.sum_eq_zero]
      intro j _
      simp [gapIndicator_apply, hi])]
    rw [hsum_eq _ (fun j hj ↦ by simp [gapIndicator_apply, hj]),
      hsum_eq _ (fun j hj ↦ by simp [gapIndicator_apply, hj])]
    simp only [gapIndicator_apply, h0D, h1D, ↓reduceIte, mul_one, c₀, c₁, kernelWeight_def,
      gridGapValue_def, cellToGrid_def]
    norm_num
  rw [hQ, hcard, hnc]
  norm_num

/-! ### Boundary reduction, finiteness of `N(D, U_E)`, and deficit formulas -/

/-- Boundary indicator identity: for any Young diagram `D` and `j : ℤ × ℤ`,
$\mathbf{1}_{j \in D} - \mathbf{1}_{j + b \in D} =
\mathbf{1}_{j \in B} - \mathbf{1}_{j \in U_D}$. -/
theorem reduction_to_boundary (D : YoungDiagram) (j : ℤ × ℤ) :
    (if j ∈ cellInGrid D then (1 : ℝ) else 0) -
        (if j + (0, -1) ∈ cellInGrid D then (1 : ℝ) else 0) =
      (if j ∈ bottomRowGrid then (1 : ℝ) else 0) -
        (if j ∈ upperBoundary D then (1 : ℝ) else 0) := by
  by_cases hj1 : 1 ≤ j.1
  · by_cases hj2 : 1 ≤ j.2
    · by_cases hjD : j ∈ cellInGrid D
      · have hjU : j ∉ upperBoundary D := fun hu ↦ ((mem_upperBoundary_iff D).mp hu).1 (Or.inl hjD)
        rcases eq_or_lt_of_le hj2 with hy1 | hy2
        · have hjB : j ∈ bottomRowGrid := ⟨hj1, hy1.symm⟩
          have hjb_not : j + (0, -1) ∉ cellInGrid D := by
            intro h; have := h.2.1; simp only [Prod.snd_add] at this; omega
          simp [hjD, hjb_not, hjB, hjU]
        · have hjB : j ∉ bottomRowGrid := fun hb ↦ by have := hb.2; omega
          have hjbD : j + (0, -1) ∈ cellInGrid D := by
            have hj2' : 1 ≤ (j + (0, -1)).2 := by simp only [Prod.snd_add]; omega
            refine ⟨by simp [hj1], hj2', ?_⟩
            have hc := (mem_cellInGrid_iff D).mp hjD
            rw [gridToCell_def] at hc ⊢
            exact D.up_left_mem (by simp only [Prod.snd_add]; omega)
              (by simp only [Prod.fst_add, add_zero, le_rfl]) hc.2.2
          simp [hjD, hjbD, hjB, hjU]
      · by_cases hy1 : j.2 = 1
        · have hjB : j ∈ bottomRowGrid := ⟨hj1, hy1⟩
          have hjb_not : j + (0, -1) ∉ cellInGrid D := by
            intro h; have := h.2.1; simp only [Prod.snd_add] at this; omega
          have hjU : j ∈ upperBoundary D := by
            refine ⟨?_, Or.inr ⟨by simp [hj1], by simp [hy1]⟩⟩
            rintro (hc | hq)
            · exact hjD hc
            · have := hq.2; omega
          simp [hjD, hjb_not, hjB, hjU]
        · have hjB : j ∉ bottomRowGrid := fun hb ↦ hy1 hb.2
          by_cases hjbD : j + (0, -1) ∈ cellInGrid D
          · have hjU : j ∈ upperBoundary D := by
              refine ⟨?_, Or.inl hjbD⟩
              rintro (hc | hq)
              · exact hjD hc
              · have := hq.2; omega
            simp [hjD, hjbD, hjB, hjU]
          · have hjU : j ∉ upperBoundary D := by
              intro hu
              rcases ((mem_upperBoundary_iff D).mp hu).2 with hc | hq
              · exact hjbD hc
              · have := hq.2; simp only [Prod.snd_add] at this; omega
            simp [hjD, hjbD, hjB, hjU]
    · have hj_notD : j ∉ cellInGrid D := fun hc ↦ hj2 hc.2.1
      have hjb_notD : j + (0, -1) ∉ cellInGrid D := fun hc ↦ by
        have := hc.2.1; simp only [Prod.snd_add] at this; omega
      have hjB : j ∉ bottomRowGrid := fun hb ↦ by have := hb.2; omega
      have hjU : j ∉ upperBoundary D := fun hu ↦
        ((mem_upperBoundary_iff D).mp hu).1 (Or.inr ⟨hj1, by omega⟩)
      simp [hj_notD, hjb_notD, hjB, hjU]
  · have hj_notD : j ∉ cellInGrid D := fun hc ↦ hj1 hc.1
    have hjb_notD : j + (0, -1) ∉ cellInGrid D := fun hc ↦ by
      have := hc.1; simp only [Prod.fst_add, add_zero] at this; omega
    have hjB : j ∉ bottomRowGrid := fun hb ↦ hj1 hb.1
    have hjU : j ∉ upperBoundary D := fun hu ↦ by
      rcases ((mem_upperBoundary_iff D).mp hu).2 with hc | hq
      · have := hc.1; simp only [Prod.fst_add, add_zero] at this; exact hj1 this
      · have := hq.1; simp only [Prod.fst_add, add_zero] at this; exact hj1 this
    simp [hj_notD, hjb_notD, hjB, hjU]

/-- For `0 < a` and any first-quadrant lattice point `i` (`1 ≤ i.1 ∧ 1 ≤ i.2`), the projection
`projRow a b 1 i` lies in `bottomRowGrid`. -/
theorem projRow_one_mem_bottomRowGrid {a b : ℕ} (ha : 0 < a) {i : ℤ × ℤ}
    (hi1 : 1 ≤ i.1) (hi2 : 1 ≤ i.2) :
    projRow a b 1 i ∈ bottomRowGrid := by
  refine ⟨?_, projRow_snd a b 1 i⟩
  by_contra hle
  have hx0 : (projRow a b 1 i).1 ≤ 0 := by omega
  have harr := gridArrow_projRow ha (b := b) 1 i
  rw [gridArrow_def, gridGapValue_def, gridGapValue_def, projRow_snd] at harr
  have hdiff : ((a : ℤ) * b - a * (projRow a b 1 i).1 - b * 1) -
      ((a : ℤ) * b - a * i.1 - b * i.2) =
      (a : ℤ) * (i.1 - (projRow a b 1 i).1) + b * (i.2 - 1) := by ring
  have hba : (a : ℤ) ≤ (a : ℤ) * (i.1 - (projRow a b 1 i).1) + b * (i.2 - 1) := by
    have h1 : (a : ℤ) ≤ (a : ℤ) * (i.1 - (projRow a b 1 i).1) := by
      have : 1 ≤ i.1 - (projRow a b 1 i).1 := by omega
      nlinarith
    have h2 : (0 : ℤ) ≤ (b : ℤ) * (i.2 - 1) := by positivity
    linarith
  linarith [harr.2]

/-- Canonical equivalence between `arrowSet a b (cellInGrid D) bottomRowGrid` and `↥D` via
sending `c : ↥D` to `(cellToGrid c, projRow a b 1 (cellToGrid c))`. -/
def arrowSetBottomRowEquiv {a b : ℕ} (ha : 0 < a) (D : YoungDiagram) :
    arrowSet a b (cellInGrid D) bottomRowGrid ≃ ↥D where
  toFun p := ⟨gridToCell p.1.1, p.2.1.2.2⟩
  invFun c :=
    ⟨(cellToGrid c.1, projRow a b 1 (cellToGrid c.1)),
      (cellToGrid_mem_cellInGrid_iff D c.1).mpr c.2,
      projRow_one_mem_bottomRowGrid ha (by rw [cellToGrid_fst]; omega)
        (by rw [cellToGrid_snd]; omega),
      gridArrow_projRow ha 1 (cellToGrid c.1)⟩
  left_inv p := by
    apply Subtype.ext
    dsimp only
    refine Prod.ext (cellToGrid_gridToCell_of_mem_cellInGrid p.2.1) ?_
    have hjB : p.1.2.2 = 1 := p.2.2.1.2
    have heq := (eq_projRow_iff ha (b := b) 1 p.1.1 p.1.2).mp ⟨hjB, p.2.2.2⟩
    rw [cellToGrid_gridToCell_of_mem_cellInGrid p.2.1]
    exact heq.symm
  right_inv c := Subtype.ext (gridToCell_cellToGrid c.1)

/-- Finiteness of `N(D, U_E)` when `0 < a`. -/
theorem finite_arrowSet_upperBoundary {a b : ℕ} (ha : 0 < a) (D E : YoungDiagram) :
    (arrowSet a b (cellInGrid D) (upperBoundary E)).Finite := by
  let S : Finset (ℤ × ℤ) :=
    E.cells.image (fun c ↦ cellToGrid c + (0, 1)) ∪
      D.cells.image (fun c ↦ projRow a b 1 (cellToGrid c))
  refine ((D.cells.image cellToGrid) ×ˢ S).finite_toSet.subset ?_
  rintro ⟨i, j⟩ ⟨hiD, hjU, hij⟩
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_image, Finset.mem_union,
    YoungDiagram.mem_cells, S]
  refine ⟨⟨gridToCell i, hiD.2.2, cellToGrid_gridToCell_of_mem_cellInGrid hiD⟩, ?_⟩
  rcases ((mem_upperBoundary_iff E).mp hjU).2 with hjE | hjQ
  · left
    refine ⟨gridToCell (j + (0, -1)), hjE.2.2, ?_⟩
    have heq := cellToGrid_gridToCell_of_mem_cellInGrid hjE
    ext <;> simp [heq]
  · right
    have hj1 : j.2 = 1 := by
      have hy_ge1 : 1 ≤ j.2 := by
        by_contra hlt
        have hj2_le : j.2 ≤ 0 := by omega
        exact ((mem_upperBoundary_iff E).mp hjU).1
          (Or.inr ⟨by simpa only [Prod.fst_add, add_zero] using hjQ.1, hj2_le⟩)
      have hy_le1 : j.2 ≤ 1 := by have := hjQ.2; simp only [Prod.snd_add] at this; omega
      omega
    refine ⟨gridToCell i, hiD.2.2, ?_⟩
    rw [cellToGrid_gridToCell_of_mem_cellInGrid hiD]
    exact ((eq_projRow_iff ha (b := b) 1 i j).mp ⟨hj1, hij⟩).symm

private lemma gapRawBilin_indicator_eq_sub {a b : ℕ} {D E : YoungDiagram}
    (hD : D ≤ gapDiagram a b) (hE : E ≤ gapDiagram a b) :
    gapRawBilin a b (gapIndicator a b D) (gapIndicator a b E) =
      (∑ i ∈ D.cells, ∑ j ∈ E.cells,
          if gridArrow a b (cellToGrid i) (cellToGrid j) then (1 : ℝ) else 0) -
        (∑ i ∈ D.cells, ∑ j ∈ E.cells,
          if gridArrow a b (cellToGrid i) (cellToGrid j + (0, 1)) then (1 : ℝ) else 0) := by
  classical
  rw [gapRawBilin_apply]
  have hrewrite :
      ∑ i : ↥(gapDiagram a b), ∑ j : ↥(gapDiagram a b),
          (kernelWeight a b
            (gridGapValue a b (cellToGrid j.1) - gridGapValue a b (cellToGrid i.1)) : ℝ) *
            gapIndicator a b D i * gapIndicator a b E j =
        ∑ i : ↥(gapDiagram a b), ∑ j : ↥(gapDiagram a b),
          (((if gridArrow a b (cellToGrid i.1) (cellToGrid j.1) then (1 : ℝ) else 0) -
            (if gridArrow a b (cellToGrid i.1) (cellToGrid j.1 + (0, 1)) then 1 else 0)) *
            (if i.1 ∈ D then (1 : ℝ) else 0) * (if j.1 ∈ E then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hk : (kernelWeight a b
        (gridGapValue a b (cellToGrid j.1) - gridGapValue a b (cellToGrid i.1)) : ℝ) =
        (if gridArrow a b (cellToGrid i.1) (cellToGrid j.1) then (1 : ℝ) else 0) -
          (if gridArrow a b (cellToGrid i.1) (cellToGrid j.1 + (0, 1)) then 1 else 0) := by
      exact_mod_cast kernelWeight_cell_eq_arrow_sub a b i j
    rw [hk, gapIndicator_apply, gapIndicator_apply]
  rw [hrewrite]
  have hsplit : ∀ f g : ↥(gapDiagram a b) → ↥(gapDiagram a b) → ℝ,
      ∑ i : ↥(gapDiagram a b), ∑ j : ↥(gapDiagram a b),
          (f i j - g i j) *
            (if i.1 ∈ D then (1 : ℝ) else 0) * (if j.1 ∈ E then (1 : ℝ) else 0) =
        (∑ i : ↥(gapDiagram a b), ∑ j : ↥(gapDiagram a b),
          if i.1 ∈ D ∧ j.1 ∈ E then f i j else 0) -
        (∑ i : ↥(gapDiagram a b), ∑ j : ↥(gapDiagram a b),
          if i.1 ∈ D ∧ j.1 ∈ E then g i j else 0) := by
    intro f g
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : i.1 ∈ D <;> by_cases hj : j.1 ∈ E <;> simp [hi, hj]
  rw [hsplit]
  have hrestrict_one : ∀ {S : YoungDiagram} (hS : S ≤ gapDiagram a b) (G : ℕ × ℕ → ℝ),
      (∑ i : ↥(gapDiagram a b), if i.1 ∈ S then G i.1 else 0) = ∑ i ∈ S.cells, G i := by
    intro S hS G
    change ∑ i ∈ (gapDiagram a b).cells.attach, (if i.1 ∈ S then G i.1 else 0) = _
    rw [Finset.sum_attach (gapDiagram a b).cells (fun i ↦ if i ∈ S then G i else 0),
      ← Finset.sum_filter]
    have hfilt : (gapDiagram a b).cells.filter (· ∈ S) = S.cells := by
      ext c
      simp only [Finset.mem_filter, YoungDiagram.mem_cells]
      exact ⟨fun h ↦ h.2, fun hc ↦ ⟨hS hc, hc⟩⟩
    rw [hfilt]
  have hrestrict : ∀ F : ℕ × ℕ → ℕ × ℕ → ℝ,
      ∑ i : ↥(gapDiagram a b), ∑ j : ↥(gapDiagram a b),
          (if i.1 ∈ D ∧ j.1 ∈ E then F i.1 j.1 else 0) =
        ∑ i ∈ D.cells, ∑ j ∈ E.cells, F i j := by
    intro F
    calc
      ∑ i : ↥(gapDiagram a b), ∑ j : ↥(gapDiagram a b),
          (if i.1 ∈ D ∧ j.1 ∈ E then F i.1 j.1 else 0)
          = ∑ i : ↥(gapDiagram a b),
              if i.1 ∈ D then ∑ j : ↥(gapDiagram a b), (if j.1 ∈ E then F i.1 j.1 else 0)
              else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i.1 ∈ D <;> simp [hi]
      _ = ∑ i ∈ D.cells, ∑ j : ↥(gapDiagram a b), (if j.1 ∈ E then F i j.1 else 0) :=
            hrestrict_one hD (fun i ↦ ∑ j : ↥(gapDiagram a b), if j.1 ∈ E then F i j.1 else 0)
      _ = ∑ i ∈ D.cells, ∑ j ∈ E.cells, F i j :=
            Finset.sum_congr rfl fun i _ ↦ hrestrict_one hE (fun j ↦ F i j)
  rw [hrestrict (fun i j ↦ if gridArrow a b (cellToGrid i) (cellToGrid j) then (1 : ℝ) else 0),
    hrestrict
      (fun i j ↦ if gridArrow a b (cellToGrid i) (cellToGrid j + (0, 1)) then (1 : ℝ) else 0)]

private lemma sum_gridArrow_cellInGrid_shift {a b : ℕ} {E : YoungDiagram}
    {S : Finset (ℤ × ℤ)} {d : ℤ × ℤ} (hsub : E.cells.image (fun c ↦ cellToGrid c + d) ⊆ S)
    (i : ℕ × ℕ) :
    ∑ j ∈ E.cells, (if gridArrow a b (cellToGrid i) (cellToGrid j + d) then (1 : ℝ) else 0) =
      ∑ p ∈ S,
        if gridArrow a b (cellToGrid i) p then
          (if p + (-d) ∈ cellInGrid E then (1 : ℝ) else 0) else 0 := by
  classical
  have hinj : ∀ c₁ ∈ E.cells, ∀ c₂ ∈ E.cells,
      cellToGrid c₁ + d = cellToGrid c₂ + d → c₁ = c₂ := by
    intro c₁ _ c₂ _ h
    exact cellToGrid_injective (add_right_cancel h)
  calc
    ∑ j ∈ E.cells, (if gridArrow a b (cellToGrid i) (cellToGrid j + d) then (1 : ℝ) else 0)
        = ∑ p ∈ E.cells.image (fun c ↦ cellToGrid c + d),
            if gridArrow a b (cellToGrid i) p then (1 : ℝ) else 0 := by
          symm; exact Finset.sum_image hinj
    _ = ∑ p ∈ E.cells.image (fun c ↦ cellToGrid c + d),
          if gridArrow a b (cellToGrid i) p then
            (if p + (-d) ∈ cellInGrid E then (1 : ℝ) else 0) else 0 := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rcases Finset.mem_image.mp hp with ⟨c, hc, rfl⟩
          rw [add_neg_cancel_right]
          simp [(cellToGrid_mem_cellInGrid_iff E c).mpr hc]
    _ = ∑ p ∈ S,
          if gridArrow a b (cellToGrid i) p then
            (if p + (-d) ∈ cellInGrid E then (1 : ℝ) else 0) else 0 := by
          refine Finset.sum_subset hsub fun p _ hpnot ↦ ?_
          have hnot : p + (-d) ∉ cellInGrid E := by
            intro hpE
            apply hpnot
            refine Finset.mem_image.mpr ⟨gridToCell (p + (-d)), hpE.2.2, ?_⟩
            rw [cellToGrid_gridToCell_of_mem_cellInGrid hpE]
            simp
          simp [hnot]

private lemma sum_gridArrow_upperBoundary_eq_ncard {a b : ℕ} (ha : 0 < a) (D E : YoungDiagram) :
    let S : Finset (ℤ × ℤ) :=
      E.cells.image cellToGrid ∪ E.cells.image (fun c ↦ cellToGrid c + (0, 1)) ∪
        D.cells.image (fun c ↦ projRow a b 1 (cellToGrid c))
    ∑ i ∈ D.cells, ∑ p ∈ S,
        (if gridArrow a b (cellToGrid i) p ∧ p ∈ upperBoundary E then (1 : ℝ) else 0) =
      ((arrowSet a b (cellInGrid D) (upperBoundary E)).ncard : ℝ) := by
  classical
  intro S
  have hfin := finite_arrowSet_upperBoundary (b := b) ha D E
  rw [← hfin.coe_toFinset]
  have hcongr : hfin.toFinset =
      ((D.cells ×ˢ S).filter (fun q : (ℕ × ℕ) × (ℤ × ℤ) ↦
          gridArrow a b (cellToGrid q.1) q.2 ∧ q.2 ∈ upperBoundary E)).image
        (fun q ↦ (cellToGrid q.1, q.2)) := by
    ext ⟨i, j⟩
    simp only [Set.Finite.mem_toFinset, mem_arrowSet_iff, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Prod.mk.injEq]
    constructor
    · rintro ⟨hiD, hjU, hij⟩
      refine ⟨(gridToCell i, j), ⟨⟨hiD.2.2, ?_⟩, ?_, hjU⟩,
        cellToGrid_gridToCell_of_mem_cellInGrid hiD, rfl⟩
      · rcases ((mem_upperBoundary_iff E).mp hjU).2 with hjE | hjQ
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          refine Finset.mem_image.mpr ⟨gridToCell (j + (0, -1)), hjE.2.2, ?_⟩
          rw [cellToGrid_gridToCell_of_mem_cellInGrid hjE]; ext <;> simp
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨gridToCell i, hiD.2.2, ?_⟩)
          have hj1 : j.2 = 1 := by
            have hy_ge1 : 1 ≤ j.2 := by
              by_contra hlt
              have hj2_le : j.2 ≤ 0 := by omega
              exact ((mem_upperBoundary_iff E).mp hjU).1
                (Or.inr ⟨by simpa only [Prod.fst_add, add_zero] using hjQ.1, hj2_le⟩)
            have := hjQ.2; simp only [Prod.snd_add] at this; omega
          rw [cellToGrid_gridToCell_of_mem_cellInGrid hiD]
          exact ((eq_projRow_iff ha (b := b) 1 i j).mp ⟨hj1, hij⟩).symm
      · simpa [cellToGrid_gridToCell_of_mem_cellInGrid hiD] using hij
    · rintro ⟨⟨c, p⟩, ⟨⟨hcD, _⟩, hcp, hpU⟩, rfl, rfl⟩
      exact ⟨(cellToGrid_mem_cellInGrid_iff D c).mpr hcD, hpU, hcp⟩
  have hcard :
      ((hfin.toFinset.card : ℝ)) =
        ∑ q ∈ (D.cells ×ˢ S).filter (fun q ↦
          gridArrow a b (cellToGrid q.1) q.2 ∧ q.2 ∈ upperBoundary E), (1 : ℝ) := by
    have hinj : Function.Injective (fun q : (ℕ × ℕ) × (ℤ × ℤ) ↦ (cellToGrid q.1, q.2)) := by
      intro q₁ q₂ h
      rw [Prod.mk.injEq] at h
      exact Prod.ext (cellToGrid_injective h.1) h.2
    rw [hcongr, Finset.card_image_of_injective _ hinj]
    simp
  have hcast : ((hfin.toFinset : Set ((ℤ × ℤ) × (ℤ × ℤ))).ncard : ℝ) =
      (hfin.toFinset.card : ℝ) := by
    rw [Set.ncard_coe_finset]
  rw [hcast, hcard, Finset.sum_filter, ← Finset.sum_product']

/-- Raw bilinear deficit identity: for `0 < a` and subdiagrams `D, E ≤ gapDiagram a b`,
$B'(\mathbf{1}_D, \mathbf{1}_E) = |D| - |N(D, U_E)|$. -/
theorem gapRawBilin_indicator_eq {a b : ℕ} (ha : 0 < a) {D E : YoungDiagram}
    (hD : D ≤ gapDiagram a b) (hE : E ≤ gapDiagram a b) :
    gapRawBilin a b (gapIndicator a b D) (gapIndicator a b E) =
      (D.cells.card : ℝ) -
        ((arrowSet a b (cellInGrid D) (upperBoundary E)).ncard : ℝ) := by
  classical
  rw [gapRawBilin_indicator_eq_sub hD hE]
  let S : Finset (ℤ × ℤ) :=
    E.cells.image cellToGrid ∪ E.cells.image (fun c ↦ cellToGrid c + (0, 1)) ∪
      D.cells.image (fun c ↦ projRow a b 1 (cellToGrid c))
  have h1 : ∀ i ∈ D.cells,
      ∑ j ∈ E.cells, (if gridArrow a b (cellToGrid i) (cellToGrid j) then (1 : ℝ) else 0) =
        ∑ p ∈ S,
          if gridArrow a b (cellToGrid i) p then
            (if p ∈ cellInGrid E then (1 : ℝ) else 0) else 0 := by
    intro i _
    have hE_sub : E.cells.image (fun c ↦ cellToGrid c + (0, 0)) ⊆ S := by
      have himg : (fun c ↦ cellToGrid c + (0, 0)) = cellToGrid := funext fun _ ↦ add_zero _
      rw [himg]
      exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
    have hneg0 : -((0 : ℤ), (0 : ℤ)) = (0, 0) := by simp
    have hadd0 : ∀ x : ℤ × ℤ, x + (0, 0) = x := fun _ ↦ add_zero _
    simpa only [hneg0, hadd0] using sum_gridArrow_cellInGrid_shift (a := a) (b := b) hE_sub i
  have h2 : ∀ i ∈ D.cells,
      ∑ j ∈ E.cells,
          (if gridArrow a b (cellToGrid i) (cellToGrid j + (0, 1)) then (1 : ℝ) else 0) =
        ∑ p ∈ S,
          if gridArrow a b (cellToGrid i) p then
            (if p + (0, -1) ∈ cellInGrid E then (1 : ℝ) else 0) else 0 := by
    intro i _
    have hEs_sub : E.cells.image (fun c ↦ cellToGrid c + (0, 1)) ⊆ S :=
      Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
    simpa [show (-((0 : ℤ), (1 : ℤ))) = (0, -1) by simp] using
      sum_gridArrow_cellInGrid_shift (a := a) (b := b) hEs_sub i
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.sum_sub_distrib]
  have hinner :
      ∑ i ∈ D.cells, ((∑ p ∈ S, if gridArrow a b (cellToGrid i) p then
          (if p ∈ cellInGrid E then (1 : ℝ) else 0) else 0) -
        (∑ p ∈ S, if gridArrow a b (cellToGrid i) p then
          (if p + (0, -1) ∈ cellInGrid E then (1 : ℝ) else 0) else 0)) =
        (∑ i ∈ D.cells, ∑ p ∈ S,
            if gridArrow a b (cellToGrid i) p ∧ p ∈ bottomRowGrid then (1 : ℝ) else 0) -
          (∑ i ∈ D.cells, ∑ p ∈ S,
            if gridArrow a b (cellToGrid i) p ∧ p ∈ upperBoundary E then (1 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hij : gridArrow a b (cellToGrid i) p
    · simp only [hij, ↓reduceIte, true_and, reduction_to_boundary E p]
    · simp only [hij, ↓reduceIte, false_and, sub_self]
  rw [hinner]
  have hbot :
      ∑ i ∈ D.cells, ∑ p ∈ S,
          (if gridArrow a b (cellToGrid i) p ∧ p ∈ bottomRowGrid then (1 : ℝ) else 0) =
        (D.cells.card : ℝ) := by
    have hrow : ∀ i ∈ D.cells,
        ∑ p ∈ S,
          (if gridArrow a b (cellToGrid i) p ∧ p ∈ bottomRowGrid then (1 : ℝ) else 0) = 1 := by
      intro i hiD
      have hprojS : projRow a b 1 (cellToGrid i) ∈ S :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hiD)
      rw [Finset.sum_eq_single (projRow a b 1 (cellToGrid i))]
      · have hB := projRow_one_mem_bottomRowGrid (b := b) ha (i := cellToGrid i)
          (by rw [cellToGrid_fst]; omega) (by rw [cellToGrid_snd]; omega)
        have hA := gridArrow_projRow (b := b) ha 1 (cellToGrid i)
        simp only [hA, hB, and_self, ↓reduceIte]
      · intro p _ hpne
        by_cases hcond : gridArrow a b (cellToGrid i) p ∧ p ∈ bottomRowGrid
        · exfalso
          exact hpne ((eq_projRow_iff ha (b := b) 1 (cellToGrid i) p).mp ⟨hcond.2.2, hcond.1⟩)
        · simp only [hcond, ↓reduceIte]
      · intro hnot
        exact absurd hprojS hnot
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hbot, sum_gridArrow_upperBoundary_eq_ncard ha D E]

/-- Quadratic deficit identity: for `0 < a` and subdiagram `D ≤ gapDiagram a b`,
$Q(\mathbf{1}_D) = |D| - |N(D, U_D)|$. -/
theorem gapQuadForm_indicator_eq {a b : ℕ} (ha : 0 < a) {D : YoungDiagram}
    (hD : D ≤ gapDiagram a b) :
    gapQuadForm a b (gapIndicator a b D) =
      (D.cells.card : ℝ) -
        ((arrowSet a b (cellInGrid D) (upperBoundary D)).ncard : ℝ) := by
  rw [← gapBilinForm_self, gapBilinForm_apply_eq_symmetrize, gapRawBilin_indicator_eq ha hD hD]
  ring

/-! ### Blue and red arrow sets -/

/-- Blue arrows $N_b(X, Y)$: arrows $(i, j) \in N(X, Y)$ where `j` is strictly north of `i`. -/
def blueArrowSet (a b : ℕ) (X Y : Set (ℤ × ℤ)) : Set ((ℤ × ℤ) × (ℤ × ℤ)) :=
  {p ∈ arrowSet a b X Y | p.1.2 < p.2.2}

/-- Definitional unfolding of `Papers.arxiv_2604_13238.blueArrowSet`. -/
theorem blueArrowSet_def (a b : ℕ) (X Y : Set (ℤ × ℤ)) :
    blueArrowSet a b X Y = {p ∈ arrowSet a b X Y | p.1.2 < p.2.2} := rfl

/-- Membership characterization for `Papers.arxiv_2604_13238.blueArrowSet`. -/
@[simp, grind =]
theorem mem_blueArrowSet_iff (a b : ℕ) (X Y : Set (ℤ × ℤ)) {p : (ℤ × ℤ) × (ℤ × ℤ)} :
    p ∈ blueArrowSet a b X Y ↔ p ∈ arrowSet a b X Y ∧ p.1.2 < p.2.2 := Iff.rfl

/-- Red arrows $N_r(X, Y)$: arrows $(i, j) \in N(X, Y)$ where `j` is non-strictly south of `i`
(strictly southeast or a self-loop). -/
def redArrowSet (a b : ℕ) (X Y : Set (ℤ × ℤ)) : Set ((ℤ × ℤ) × (ℤ × ℤ)) :=
  {p ∈ arrowSet a b X Y | p.2.2 ≤ p.1.2}

/-- Definitional unfolding of `Papers.arxiv_2604_13238.redArrowSet`. -/
theorem redArrowSet_def (a b : ℕ) (X Y : Set (ℤ × ℤ)) :
    redArrowSet a b X Y = {p ∈ arrowSet a b X Y | p.2.2 ≤ p.1.2} := rfl

/-- Membership characterization for `Papers.arxiv_2604_13238.redArrowSet`. -/
@[simp, grind =]
theorem mem_redArrowSet_iff (a b : ℕ) (X Y : Set (ℤ × ℤ)) {p : (ℤ × ℤ) × (ℤ × ℤ)} :
    p ∈ redArrowSet a b X Y ↔ p ∈ arrowSet a b X Y ∧ p.2.2 ≤ p.1.2 := Iff.rfl

/-- `blueArrowSet` and `redArrowSet` are disjoint. -/
theorem disjoint_blueArrowSet_redArrowSet (a b : ℕ) (X Y : Set (ℤ × ℤ)) :
    Disjoint (blueArrowSet a b X Y) (redArrowSet a b X Y) := by
  rw [Set.disjoint_left]
  intro p hb hr
  have h1 := (mem_blueArrowSet_iff a b X Y).mp hb |>.2
  have h2 := (mem_redArrowSet_iff a b X Y).mp hr |>.2
  omega

/-- `blueArrowSet` and `redArrowSet` partition `arrowSet`. -/
theorem blueArrowSet_union_redArrowSet (a b : ℕ) (X Y : Set (ℤ × ℤ)) :
    blueArrowSet a b X Y ∪ redArrowSet a b X Y = arrowSet a b X Y := by
  ext p
  simp only [Set.mem_union, mem_blueArrowSet_iff, mem_redArrowSet_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    rcases lt_or_ge p.1.2 p.2.2 with hlt | hle
    · exact Or.inl ⟨h, hlt⟩
    · exact Or.inr ⟨h, hle⟩

/-- Cardinality decomposition `|N(D, U_E)| = |N_b(D, U_E)| + |N_r(D, U_E)|`. -/
theorem ncard_arrowSet_upperBoundary_eq_add {a b : ℕ} (ha : 0 < a) (D E : YoungDiagram) :
    (arrowSet a b (cellInGrid D) (upperBoundary E)).ncard =
      (blueArrowSet a b (cellInGrid D) (upperBoundary E)).ncard +
        (redArrowSet a b (cellInGrid D) (upperBoundary E)).ncard := by
  have hfin := finite_arrowSet_upperBoundary (b := b) ha D E
  have hfin_b : (blueArrowSet a b (cellInGrid D) (upperBoundary E)).Finite :=
    hfin.subset fun _ h ↦ h.1
  have hfin_r : (redArrowSet a b (cellInGrid D) (upperBoundary E)).Finite :=
    hfin.subset fun _ h ↦ h.1
  rw [← blueArrowSet_union_redArrowSet a b (cellInGrid D) (upperBoundary E),
    Set.ncard_union_eq (disjoint_blueArrowSet_redArrowSet a b _ _) hfin_b hfin_r]

/-- When `D = E`, self-loops are impossible between `cellInGrid D` and `upperBoundary D`, so
every red arrow in `N_r(D, U_D)` is strictly south. -/
theorem redArrowSet_diag_iff {a b : ℕ} (ha : 0 < a) (hab : a < b) (D : YoungDiagram)
    {p : (ℤ × ℤ) × (ℤ × ℤ)} :
    p ∈ redArrowSet a b (cellInGrid D) (upperBoundary D) ↔
      p ∈ arrowSet a b (cellInGrid D) (upperBoundary D) ∧ p.2.2 < p.1.2 := by
  rw [mem_redArrowSet_iff]
  refine and_congr_right fun hp ↦ ⟨fun hle ↦ ?_, le_of_lt⟩
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hsame : p.1 = p.2 := gridArrow_eq_of_snd_eq ha hab hp.2.2 heq.symm
  exact (Set.disjoint_left.mp (disjoint_cellInGrid_upperBoundary D) hp.1) (hsame ▸ hp.2.1)

/-! ### Hook lengths, mixed cross hook slopes, and combinatorial `dinv` -/

/-- For `c ∈ D`, `(c.1, c.2 + D.armLength c) ∈ D`. -/
theorem add_armLength_mem {D : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ D) :
    (c.1, c.2 + D.armLength c) ∈ D := by
  rw [YoungDiagram.armLength_def]
  rw [YoungDiagram.mem_iff_lt_rowLen] at hc ⊢
  omega

/-- `(c.1, c.2 + D.armLength c + 1) ∉ D`. -/
theorem add_armLength_add_one_notMem (D : YoungDiagram) (c : ℕ × ℕ) :
    (c.1, c.2 + D.armLength c + 1) ∉ D := by
  rw [YoungDiagram.armLength_def, YoungDiagram.mem_iff_lt_rowLen]
  omega

/-- For `c ∈ D`, `(c.1 + D.legLength c, c.2) ∈ D`. -/
theorem add_legLength_mem {D : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ D) :
    (c.1 + D.legLength c, c.2) ∈ D := by
  rw [YoungDiagram.legLength_def]
  rw [YoungDiagram.mem_iff_lt_colLen] at hc ⊢
  omega

/-- `(c.1 + D.legLength c + 1, c.2) ∉ D`. -/
theorem add_legLength_add_one_notMem (D : YoungDiagram) (c : ℕ × ℕ) :
    (c.1 + D.legLength c + 1, c.2) ∉ D := by
  rw [YoungDiagram.legLength_def, YoungDiagram.mem_iff_lt_colLen]
  omega

/-- Supremum characterization `D.armLength c = sSup {k : ℕ | (c.1, c.2 + k) ∈ D}`. -/
theorem armLength_eq_sSup {D : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ D) :
    D.armLength c = sSup {k : ℕ | (c.1, c.2 + k) ∈ D} := by
  have hbdd : BddAbove {k : ℕ | (c.1, c.2 + k) ∈ D} := by
    refine ⟨D.rowLen c.1, fun k hk ↦ ?_⟩
    rw [Set.mem_ofPred_eq, YoungDiagram.mem_iff_lt_rowLen] at hk
    omega
  refine le_antisymm (le_csSup hbdd (add_armLength_mem hc)) (csSup_le ⟨0, by simpa using hc⟩ ?_)
  intro k hk
  rw [Set.mem_ofPred_eq, YoungDiagram.mem_iff_lt_rowLen] at hk
  rw [YoungDiagram.armLength_def]
  omega

/-- Supremum characterization `D.legLength c = sSup {k : ℕ | (c.1 + k, c.2) ∈ D}`. -/
theorem legLength_eq_sSup {D : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ D) :
    D.legLength c = sSup {k : ℕ | (c.1 + k, c.2) ∈ D} := by
  have hbdd : BddAbove {k : ℕ | (c.1 + k, c.2) ∈ D} := by
    refine ⟨D.colLen c.2, fun k hk ↦ ?_⟩
    rw [Set.mem_ofPred_eq, YoungDiagram.mem_iff_lt_colLen] at hk
    omega
  refine le_antisymm (le_csSup hbdd (add_legLength_mem hc)) (csSup_le ⟨0, by simpa using hc⟩ ?_)
  intro k hk
  rw [Set.mem_ofPred_eq, YoungDiagram.mem_iff_lt_colLen] at hk
  rw [YoungDiagram.legLength_def]
  omega

/-- For `D ≤ gapDiagram a b` and `c ∈ D`, `D.armLength c + 1 < b` strictly. -/
theorem armLength_add_one_lt_of_le {a b : ℕ} {D : YoungDiagram} (hD : D ≤ gapDiagram a b)
    {c : ℕ × ℕ} (hc : c ∈ D) : D.armLength c + 1 < b := by
  have hcG := mem_gapDiagram_iff.mp (hD (add_armLength_mem hc))
  rw [gridGapValue_def, cellToGrid_def] at hcG
  dsimp only at hcG
  have ha0 : 0 < (a : ℤ) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have : (0 : ℤ) ≤ (b : ℤ) * ((c.1 : ℤ) + 1) := by positivity
      simp only [Nat.cast_zero, zero_mul, zero_sub] at hcG
      linarith
    · omega
  have h1 : (a : ℤ) * (D.armLength c + 1 : ℤ) + (b : ℤ) ≤
      (a : ℤ) * ((c.2 + D.armLength c : ℕ) + 1 : ℤ) + b * (c.1 + 1 : ℤ) := by
    have ha' : (0 : ℤ) ≤ a := Int.natCast_nonneg a
    have hb' : (0 : ℤ) ≤ b := Int.natCast_nonneg b
    push_cast
    nlinarith [Int.natCast_nonneg c.1, Int.natCast_nonneg c.2]
  have h2 : (a : ℤ) * (D.armLength c + 1 : ℤ) < (a : ℤ) * b := by linarith
  nlinarith

/-- For `D ≤ gapDiagram a b` and `c ∈ D`, `D.legLength c + 1 < a` strictly. -/
theorem legLength_add_one_lt_of_le {a b : ℕ} {D : YoungDiagram} (hD : D ≤ gapDiagram a b)
    {c : ℕ × ℕ} (hc : c ∈ D) : D.legLength c + 1 < a := by
  have hcG := mem_gapDiagram_iff.mp (hD (add_legLength_mem hc))
  rw [gridGapValue_def, cellToGrid_def] at hcG
  dsimp only at hcG
  have hb0 : 0 < (b : ℤ) := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · have : (0 : ℤ) ≤ (a : ℤ) * ((c.2 : ℤ) + 1) := by positivity
      simp only [Nat.cast_zero, mul_zero, zero_sub] at hcG
      linarith
    · omega
  have h1 : (b : ℤ) * (D.legLength c + 1 : ℤ) + (a : ℤ) ≤
      (a : ℤ) * (c.2 + 1 : ℤ) + b * ((c.1 + D.legLength c : ℕ) + 1 : ℤ) := by
    have ha' : (0 : ℤ) ≤ a := Int.natCast_nonneg a
    have hb' : (0 : ℤ) ≤ b := Int.natCast_nonneg b
    push_cast
    nlinarith [Int.natCast_nonneg c.1, Int.natCast_nonneg c.2]
  have h2 : (b : ℤ) * (D.legLength c + 1 : ℤ) < (a : ℤ) * b := by linarith
  nlinarith

/-- Small mixed cross hook slope
$m_D^E(c) = \frac{\mathrm{leg}_E(c)}{\mathrm{arm}_D(c) + 1}$. -/
def smallCrossHookSlope (D E : YoungDiagram) (c : ℕ × ℕ) : ℚ :=
  (E.legLength c : ℚ) / ((D.armLength c : ℚ) + 1)

/-- Definitional unfolding of `Papers.arxiv_2604_13238.smallCrossHookSlope`. -/
theorem smallCrossHookSlope_def (D E : YoungDiagram) (c : ℕ × ℕ) :
    smallCrossHookSlope D E c = (E.legLength c : ℚ) / ((D.armLength c : ℚ) + 1) := rfl

/-- Large mixed cross hook slope
$M_D^E(c) = \frac{\mathrm{leg}_E(c) + 1}{\mathrm{arm}_D(c)}$ in `WithTop ℚ`
(taking value `⊤` when `D.armLength c = 0`). -/
def largeCrossHookSlope (D E : YoungDiagram) (c : ℕ × ℕ) : WithTop ℚ :=
  if D.armLength c = 0 then ⊤ else ↑(((E.legLength c : ℚ) + 1) / (D.armLength c : ℚ))

/-- Definitional unfolding of `Papers.arxiv_2604_13238.largeCrossHookSlope`. -/
theorem largeCrossHookSlope_def (D E : YoungDiagram) (c : ℕ × ℕ) :
    largeCrossHookSlope D E c =
      if D.armLength c = 0 then ⊤ else ↑(((E.legLength c : ℚ) + 1) / (D.armLength c : ℚ)) := rfl

/-- Unconditional strict ordering `m_D^E(c) < M_D^E(c)` in `WithTop ℚ`. -/
theorem smallCrossHookSlope_lt_largeCrossHookSlope (D E : YoungDiagram) (c : ℕ × ℕ) :
    (smallCrossHookSlope D E c : WithTop ℚ) < largeCrossHookSlope D E c := by
  rw [smallCrossHookSlope_def, largeCrossHookSlope_def]
  split_ifs with harm
  · exact WithTop.coe_lt_top _
  · rw [WithTop.coe_lt_coe]
    have harm_pos : (0 : ℚ) < D.armLength c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero harm)
    have hleg_nn : (0 : ℚ) ≤ E.legLength c := Nat.cast_nonneg _
    rw [div_lt_div_iff₀ (by positivity) harm_pos]
    nlinarith

/-- Cross-multiplication characterization of `smallCrossHookSlope D E c < a / b` for `0 < b`. -/
theorem smallCrossHookSlope_lt_div_iff {a b : ℕ} (hb : 0 < b) (D E : YoungDiagram) (c : ℕ × ℕ) :
    smallCrossHookSlope D E c < (a : ℚ) / (b : ℚ) ↔
      b * E.legLength c < a * (D.armLength c + 1) := by
  rw [smallCrossHookSlope_def, div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_cast
  rw [mul_comm (E.legLength c) b]

/-- Cross-multiplication characterization of `a / b ≤ smallCrossHookSlope D E c` for `0 < b`. -/
theorem div_le_smallCrossHookSlope_iff {a b : ℕ} (hb : 0 < b) (D E : YoungDiagram) (c : ℕ × ℕ) :
    (a : ℚ) / (b : ℚ) ≤ smallCrossHookSlope D E c ↔
      a * (D.armLength c + 1) ≤ b * E.legLength c := by
  rw [smallCrossHookSlope_def, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast
  rw [mul_comm (E.legLength c) b]

/-- Cross-multiplication characterization of `↑(a / b) < largeCrossHookSlope D E c` for
`0 < b`, valid unconditionally including `D.armLength c = 0`. -/
theorem div_lt_largeCrossHookSlope_iff {a b : ℕ} (hb : 0 < b) (D E : YoungDiagram) (c : ℕ × ℕ) :
    (((a : ℚ) / (b : ℚ)) : WithTop ℚ) < largeCrossHookSlope D E c ↔
      a * D.armLength c < b * (E.legLength c + 1) := by
  rw [largeCrossHookSlope_def]
  split_ifs with harm
  · simp [harm, hb]
  · rw [WithTop.coe_lt_coe]
    have harm_pos : (0 : ℚ) < D.armLength c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero harm)
    rw [div_lt_div_iff₀ (by positivity) harm_pos]
    norm_cast
    rw [mul_comm (E.legLength c + 1) b]

/-- Cross-multiplication characterization of `largeCrossHookSlope D E c ≤ ↑(a / b)` for
`0 < b`, valid unconditionally including `D.armLength c = 0`. -/
theorem largeCrossHookSlope_le_div_iff {a b : ℕ} (hb : 0 < b) (D E : YoungDiagram) (c : ℕ × ℕ) :
    largeCrossHookSlope D E c ≤ (((a : ℚ) / (b : ℚ)) : WithTop ℚ) ↔
      b * (E.legLength c + 1) ≤ a * D.armLength c := by
  rw [← not_lt, div_lt_largeCrossHookSlope_iff hb, not_lt]

/-- For coprime `(a, b)` and subdiagrams `D, E ≤ gapDiagram a b`, no cell `c ∈ D ⊓ E` satisfies
`smallCrossHookSlope D E c = a / b`. -/
theorem smallCrossHookSlope_ne_div {a b : ℕ} (hb : 0 < b) (hcop : a.Coprime b)
    {D E : YoungDiagram} (hD : D ≤ gapDiagram a b) {c : ℕ × ℕ} (hcD : c ∈ D) :
    smallCrossHookSlope D E c ≠ (a : ℚ) / (b : ℚ) := by
  intro heq
  have hdvd : b ∣ a * (D.armLength c + 1) := by
    rw [smallCrossHookSlope_def] at heq
    have hmul : E.legLength c * b = a * (D.armLength c + 1) := by
      have hq : (E.legLength c : ℚ) * (b : ℚ) = (a : ℚ) * ((D.armLength c : ℚ) + 1) := by
        rw [div_eq_div_iff (by positivity) (by positivity)] at heq
        exact heq
      exact_mod_cast hq
    exact ⟨E.legLength c, by linarith⟩
  have hble : b ∣ D.armLength c + 1 := hcop.symm.dvd_of_dvd_mul_left hdvd
  have hlt := armLength_add_one_lt_of_le hD hcD
  have hle : b ≤ D.armLength c + 1 := Nat.le_of_dvd (Nat.succ_pos _) hble
  omega

/-- For coprime `(a, b)` and subdiagrams `D, E ≤ gapDiagram a b`, no cell `c ∈ D ⊓ E` satisfies
`largeCrossHookSlope D E c = ↑(a / b)`. -/
theorem largeCrossHookSlope_ne_coe_div {a b : ℕ} (hb : 0 < b) (hcop : a.Coprime b)
    {D E : YoungDiagram} {c : ℕ × ℕ} (hE : E ≤ gapDiagram a b) (hcE : c ∈ E) :
    largeCrossHookSlope D E c ≠ (((a : ℚ) / (b : ℚ)) : WithTop ℚ) := by
  rw [largeCrossHookSlope_def]
  split_ifs with harm
  · exact WithTop.top_ne_coe
  · intro heq
    rw [WithTop.coe_eq_coe] at heq
    have harm_pos : (0 : ℚ) < D.armLength c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero harm)
    have hmul : (E.legLength c + 1) * b = a * D.armLength c := by
      have hq : ((E.legLength c : ℚ) + 1) * (b : ℚ) = (a : ℚ) * D.armLength c := by
        rw [div_eq_div_iff harm_pos.ne' (by positivity)] at heq
        exact heq
      exact_mod_cast hq
    have hdvd : a ∣ (E.legLength c + 1) * b := ⟨D.armLength c, hmul⟩
    have hdvd_leg : a ∣ E.legLength c + 1 := hcop.dvd_of_dvd_mul_right hdvd
    have hlt := legLength_add_one_lt_of_le hE hcE
    have hle : a ≤ E.legLength c + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd_leg
    omega

/-- Asymmetric cross-`dinv` count $\mathtt{dinv}_D^E$ (leg from `E`, arm from `D`). -/
def asymCrossDinv (a b : ℕ) (D E : YoungDiagram) : ℕ :=
  ((D ⊓ E).cells.filter fun c ↦
    smallCrossHookSlope D E c < (a : ℚ) / (b : ℚ) ∧
      (((a : ℚ) / (b : ℚ)) : WithTop ℚ) < largeCrossHookSlope D E c).card

/-- Definitional unfolding of `Papers.arxiv_2604_13238.asymCrossDinv`. -/
theorem asymCrossDinv_def (a b : ℕ) (D E : YoungDiagram) :
    asymCrossDinv a b D E =
      ((D ⊓ E).cells.filter fun c ↦
        smallCrossHookSlope D E c < (a : ℚ) / (b : ℚ) ∧
          (((a : ℚ) / (b : ℚ)) : WithTop ℚ) < largeCrossHookSlope D E c).card := rfl

/-- Classical Gorsky--Mazin $\mathtt{dinv}(D)$ statistic of a Young diagram `D`. -/
def dinv (a b : ℕ) (D : YoungDiagram) : ℕ :=
  asymCrossDinv a b D D

/-- Definitional unfolding of `Papers.arxiv_2604_13238.dinv`. -/
theorem dinv_def (a b : ℕ) (D : YoungDiagram) :
    dinv a b D = asymCrossDinv a b D D := rfl

/-- Direct cell-filter characterization of `Papers.arxiv_2604_13238.dinv`. -/
theorem dinv_eq_card_filter (a b : ℕ) (D : YoungDiagram) :
    dinv a b D =
      (D.cells.filter fun c ↦
        smallCrossHookSlope D D c < (a : ℚ) / (b : ℚ) ∧
          (((a : ℚ) / (b : ℚ)) : WithTop ℚ) < largeCrossHookSlope D D c).card := by
  rw [dinv_def, asymCrossDinv_def, show (D ⊓ D).cells = D.cells by simp]

/-- Symmetrized cross-`dinv` statistic $\mathtt{dinv}(D, E) = \frac{1}{2}(\mathtt{dinv}_D^E +
\mathtt{dinv}_E^D)$. -/
noncomputable def crossDinv (a b : ℕ) (D E : YoungDiagram) : ℝ :=
  ((asymCrossDinv a b D E : ℝ) + (asymCrossDinv a b E D : ℝ)) / 2

/-- Definitional unfolding of `Papers.arxiv_2604_13238.crossDinv`. -/
theorem crossDinv_def (a b : ℕ) (D E : YoungDiagram) :
    crossDinv a b D E = ((asymCrossDinv a b D E : ℝ) + (asymCrossDinv a b E D : ℝ)) / 2 := rfl

/-- Nonnegativity of `Papers.arxiv_2604_13238.crossDinv`. -/
theorem crossDinv_nonneg (a b : ℕ) (D E : YoungDiagram) :
    0 ≤ crossDinv a b D E := by
  rw [crossDinv_def]; positivity

/-- Upper bound `crossDinv a b D E ≤ |(D ⊓ E).cells|`. -/
theorem crossDinv_le_card_inf (a b : ℕ) (D E : YoungDiagram) :
    crossDinv a b D E ≤ ((D ⊓ E).cells.card : ℝ) := by
  rw [crossDinv_def]
  have h1 : (asymCrossDinv a b D E : ℝ) ≤ ((D ⊓ E).cells.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le _ _
  have h2 : (asymCrossDinv a b E D : ℝ) ≤ ((D ⊓ E).cells.card : ℝ) := by
    rw [asymCrossDinv_def, inf_comm E D]
    exact_mod_cast Finset.card_filter_le _ _
  linarith

/-- Diagonal identity `crossDinv a b D D = dinv a b D`. -/
@[simp, grind =]
theorem crossDinv_self (a b : ℕ) (D : YoungDiagram) :
    crossDinv a b D D = (dinv a b D : ℝ) := by
  rw [crossDinv_def, dinv_def]; ring

/-- Symmetry of `Papers.arxiv_2604_13238.crossDinv`. -/
theorem crossDinv_comm (a b : ℕ) (D E : YoungDiagram) :
    crossDinv a b D E = crossDinv a b E D := by
  rw [crossDinv_def, crossDinv_def, add_comm]

/-- Blue cross cells $D_b = \{c \in D \cap E : M_D^E(c) \le a / b\}$. -/
def blueCrossCells (a b : ℕ) (D E : YoungDiagram) : Finset (ℕ × ℕ) :=
  (D ⊓ E).cells.filter fun c ↦ largeCrossHookSlope D E c ≤ (((a : ℚ) / (b : ℚ)) : WithTop ℚ)

/-- Definitional unfolding of `Papers.arxiv_2604_13238.blueCrossCells`. -/
theorem blueCrossCells_def (a b : ℕ) (D E : YoungDiagram) :
    blueCrossCells a b D E =
      (D ⊓ E).cells.filter fun c ↦
        largeCrossHookSlope D E c ≤ (((a : ℚ) / (b : ℚ)) : WithTop ℚ) := rfl

/-- Membership characterization for `Papers.arxiv_2604_13238.blueCrossCells`. -/
@[simp, grind =]
theorem mem_blueCrossCells_iff (a b : ℕ) (D E : YoungDiagram) {c : ℕ × ℕ} :
    c ∈ blueCrossCells a b D E ↔
      c ∈ D ∧ c ∈ E ∧ largeCrossHookSlope D E c ≤ (((a : ℚ) / (b : ℚ)) : WithTop ℚ) := by
  rw [blueCrossCells_def, Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_inf]
  tauto

/-- Red cross cells $D_r = (D \setminus E) \sqcup \{c \in D \cap E : a / b \le m_E^D(c)\}$
(image of $N_r(D, U_E)$, with leg measured in $D$ and arm in $E$). -/
def redCrossCells (a b : ℕ) (D E : YoungDiagram) : Finset (ℕ × ℕ) :=
  (D.cells \ E.cells) ∪
    (D ⊓ E).cells.filter fun c ↦ (a : ℚ) / (b : ℚ) ≤ smallCrossHookSlope E D c

/-- Definitional unfolding of `Papers.arxiv_2604_13238.redCrossCells`. -/
theorem redCrossCells_def (a b : ℕ) (D E : YoungDiagram) :
    redCrossCells a b D E =
      (D.cells \ E.cells) ∪
        (D ⊓ E).cells.filter fun c ↦ (a : ℚ) / (b : ℚ) ≤ smallCrossHookSlope E D c := rfl

/-- Membership characterization for `Papers.arxiv_2604_13238.redCrossCells`. -/
@[simp, grind =]
theorem mem_redCrossCells_iff (a b : ℕ) (D E : YoungDiagram) {c : ℕ × ℕ} :
    c ∈ redCrossCells a b D E ↔
      c ∈ D ∧ (c ∉ E ∨ (a : ℚ) / (b : ℚ) ≤ smallCrossHookSlope E D c) := by
  simp only [redCrossCells_def, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
    YoungDiagram.mem_cells, YoungDiagram.mem_inf]
  tauto

/-- Single-diagram specialization `redCrossCells a b D D`. -/
theorem redCrossCells_self (a b : ℕ) (D : YoungDiagram) :
    redCrossCells a b D D =
      D.cells.filter fun c ↦ (a : ℚ) / (b : ℚ) ≤ smallCrossHookSlope D D c := by
  rw [redCrossCells_def, Finset.sdiff_self, Finset.empty_union, inf_idem]

/-- Single-diagram disjointness between `blueCrossCells a b D D` and `redCrossCells a b D D`. -/
theorem disjoint_blueCrossCells_redCrossCells_self (a b : ℕ) (D : YoungDiagram) :
    Disjoint (blueCrossCells a b D D) (redCrossCells a b D D) := by
  rw [Finset.disjoint_left]
  intro c hb hr
  rw [mem_blueCrossCells_iff] at hb
  rw [mem_redCrossCells_iff] at hr
  rcases hr.2 with hnot | hge
  · exact hnot hr.1
  · have hlt := smallCrossHookSlope_lt_largeCrossHookSlope D D c
    have hcoe : (((a : ℚ) / (b : ℚ)) : WithTop ℚ) ≤ (smallCrossHookSlope D D c : WithTop ℚ) :=
      WithTop.coe_le_coe.mpr hge
    exact not_lt.mpr (le_trans hb.2.2 hcoe) hlt

/-- Cross-diagram partition identity:
`|blueCrossCells a b D E| + |redCrossCells a b E D| + asymCrossDinv a b D E = |E.cells|`. -/
theorem card_blueCrossCells_add_redCrossCells_swap (a b : ℕ) (D E : YoungDiagram) :
    (blueCrossCells a b D E).card + (redCrossCells a b E D).card + asymCrossDinv a b D E =
      E.cells.card := by
  let mid : Finset (ℕ × ℕ) :=
    (D ⊓ E).cells.filter fun c ↦
      smallCrossHookSlope D E c < (a : ℚ) / (b : ℚ) ∧
        (((a : ℚ) / (b : ℚ)) : WithTop ℚ) < largeCrossHookSlope D E c
  let rightInf : Finset (ℕ × ℕ) :=
    (D ⊓ E).cells.filter fun c ↦ (a : ℚ) / (b : ℚ) ≤ smallCrossHookSlope D E c
  have hmid : mid.card = asymCrossDinv a b D E := rfl
  have hdisj1 : Disjoint (blueCrossCells a b D E) mid := by
    rw [Finset.disjoint_left]
    intro c hbM hmM
    have h1 := (mem_blueCrossCells_iff a b D E).mp hbM |>.2.2
    have h2 := (Finset.mem_filter.mp hmM).2.2
    exact not_le.mpr h2 h1
  have hdisj2 : Disjoint (blueCrossCells a b D E ∪ mid) rightInf := by
    rw [Finset.disjoint_left]
    intro c h12 hrM
    have hge : (((a : ℚ) / (b : ℚ)) : WithTop ℚ) ≤ (smallCrossHookSlope D E c : WithTop ℚ) :=
      WithTop.coe_le_coe.mpr (Finset.mem_filter.mp hrM).2
    rcases Finset.mem_union.mp h12 with hbM | hmM
    · have hle := (mem_blueCrossCells_iff a b D E).mp hbM |>.2.2
      exact not_lt.mpr (le_trans hle hge) (smallCrossHookSlope_lt_largeCrossHookSlope D E c)
    · have hlt := (Finset.mem_filter.mp hmM).2.1
      exact not_le.mpr hlt ((Finset.mem_filter.mp hrM).2)
  have hunionInf : blueCrossCells a b D E ∪ mid ∪ rightInf = (D ⊓ E).cells := by
    ext c
    simp only [Finset.mem_union, Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_inf,
      blueCrossCells_def, mid, rightInf]
    constructor
    · rintro ((⟨hc, _⟩ | ⟨hc, _⟩) | ⟨hc, _⟩) <;> exact hc
    · rintro ⟨hcD, hcE⟩
      rcases lt_or_ge (smallCrossHookSlope D E c) ((a : ℚ) / (b : ℚ)) with hlt | hge
      · rcases lt_or_ge (((a : ℚ) / (b : ℚ)) : WithTop ℚ) (largeCrossHookSlope D E c) with
          hltM | hleM
        · exact Or.inl (Or.inr ⟨⟨hcD, hcE⟩, hlt, hltM⟩)
        · exact Or.inl (Or.inl ⟨⟨hcD, hcE⟩, hleM⟩)
      · exact Or.inr ⟨⟨hcD, hcE⟩, hge⟩
  have hinf_card :
      (blueCrossCells a b D E).card + mid.card + rightInf.card = (D ⊓ E).cells.card := by
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunionInf]
  have hred_split : (redCrossCells a b E D).card = (E.cells \ D.cells).card + rightInf.card := by
    have hdisjED : Disjoint (E.cells \ D.cells) rightInf := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      have hcD : c ∉ D.cells := (Finset.mem_sdiff.mp h1).2
      have hmem := (Finset.mem_filter.mp h2).1
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_inf] at hmem
      exact hcD hmem.1
    have hred_eq : redCrossCells a b E D = (E.cells \ D.cells) ∪ rightInf := by
      rw [redCrossCells_def, inf_comm E D]
    rw [hred_eq, Finset.card_union_of_disjoint hdisjED]
  have hE_split : (E.cells \ D.cells).card + (D ⊓ E).cells.card = E.cells.card := by
    have hdisj : Disjoint (E.cells \ D.cells) (D ⊓ E).cells := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      have := (Finset.mem_sdiff.mp h1).2
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_inf] at h2
      exact this h2.1
    have hun : (E.cells \ D.cells) ∪ (D ⊓ E).cells = E.cells := by
      ext c
      simp only [Finset.mem_union, Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_inf]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  omega

/-- Symmetric counterpart of `card_blueCrossCells_add_redCrossCells_swap`:
`|redCrossCells a b D E| + |blueCrossCells a b E D| + asymCrossDinv a b E D = |D.cells|`. -/
theorem card_redCrossCells_add_blueCrossCells_swap (a b : ℕ) (D E : YoungDiagram) :
    (redCrossCells a b D E).card + (blueCrossCells a b E D).card + asymCrossDinv a b E D =
      D.cells.card := by
  have h := card_blueCrossCells_add_redCrossCells_swap a b E D
  omega

/-- Single-diagram specialization: `dinv a b D = |D| - |D_b| - |D_r|`. -/
theorem dinv_eq_card_sub (a b : ℕ) (D : YoungDiagram) :
    dinv a b D = D.cells.card - (blueCrossCells a b D D).card - (redCrossCells a b D D).card := by
  have h := card_blueCrossCells_add_redCrossCells_swap a b D D
  rw [← dinv_def] at h
  omega

end Papers.arxiv_2604_13238
