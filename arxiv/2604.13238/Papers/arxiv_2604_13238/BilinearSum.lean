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

public import Papers.arxiv_2604_13238.BoundaryDinv

/-!
# Main Arrow Bijections, `dinv` Recovery, Cross-`dinv` Bilinear Identity, and High-Rank `dinv`

This module proves the core bijective and bilinear theorems of the paper:
- `Papers.arxiv_2604_13238.blueArrowToCell`, `Papers.arxiv_2604_13238.blueCrossArrow`,
  `Papers.arxiv_2604_13238.blueCrossBijection`, `Papers.arxiv_2604_13238.redArrowToCell`,
  `Papers.arxiv_2604_13238.redCrossArrow`, and
  `Papers.arxiv_2604_13238.redCrossBijection`: canonical equivalences $\Phi_{D,E}$ identifying
  the blue and red arrow sets $N_b(D, U_E)$ and $N_r(D, U_E)$ with $D_b$ (`blueCrossCells a b D E`)
  and $D_r$ (`redCrossCells a b D E`).
- `Papers.arxiv_2604_13238.blueSelfBijection`, `Papers.arxiv_2604_13238.redSelfBijection`,
  `Papers.arxiv_2604_13238.min_cell_notMem_blueCrossCells_redCrossCells`, and
  `Papers.arxiv_2604_13238.lem_main_bijection`: single-diagram arrow bijections, together with
  strict positivity of $\mathtt{dinv}(D)$ for $D \neq \bot$.
- `Papers.arxiv_2604_13238.gapQuadForm_indicator_eq_dinv`,
  `Papers.arxiv_2604_13238.gapQuadForm_indicator_pos`, and
  `Papers.arxiv_2604_13238.thm_dinv_match`: quadratic indicator evaluation
  $Q(\mathbf{1}_D) = \mathtt{dinv}(D)$, proved directly from the deficit identity and single-diagram
  bijections.
- `Papers.arxiv_2604_13238.gapBilinForm_indicator_eq_crossDinv`: cross-`dinv` identity
  $B(\mathbf{1}_D, \mathbf{1}_E) = \mathtt{dinv}(D, E)$.
- `Papers.arxiv_2604_13238.nestedSubdiagramEquivNatCone` and
  `Papers.arxiv_2604_13238.gapQuadForm_sum_indicator`: Section 1 bijection for nested Dyck
  paths and the high-rank $\mathtt{dinv}$ identity $Q(\mathbf{n}_{\mathbf{D}}) =
  \sum_{i, j} \mathtt{dinv}(D_i, D_j)$.
- `Papers.arxiv_2604_13238.figure2_arrows_four_seven` and
  `Papers.arxiv_2604_13238.rmk_counterexample`: concrete verification of Figure 2 and Remark 1.4
  (including $B(\mathbf{1}_D, \mathbf{1}_E) = 0$ and
  $B'(\mathbf{1}_D, \mathbf{1}_E) = -1$ at $(3, 5)$).

## Source correspondence

Source file: `quadratic-form-dinv.tex`

- Section 1 (Theorem 1.1, Theorem 1.2, Remark 1.4, lines 79–96, 114–122):
  `thm_dinv_match`, `gapBilinForm_indicator_eq_crossDinv`, `rmk_counterexample`,
  `nestedSubdiagramEquivNatCone`, `gapQuadForm_sum_indicator`.
- Section 3.2 (Figure 2, Lemma 3.2, lines 210–337):
  `figure2_arrows_four_seven`, `blueSelfBijection`, `redSelfBijection`,
  `min_cell_notMem_blueCrossCells_redCrossCells`, `lem_main_bijection`,
  `gapQuadForm_indicator_eq_dinv`, `gapQuadForm_indicator_pos`.
- Section 4 (lines 370–435): `blueCrossBijection`, `redCrossBijection`,
  `gapBilinForm_indicator_eq_crossDinv`.
- Section 6 (line 476): `rmk_counterexample` (`gapRawBilin 3 5 ... = -1`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2604_13238

/-! ### Grid and hook helpers -/

/-- Any point `p ∈ upperBoundary E` lies in the first quadrant (`1 ≤ p.1 ∧ 1 ≤ p.2`). -/
theorem mem_upperBoundary_pos {E : YoungDiagram} {p : ℤ × ℤ} (hp : p ∈ upperBoundary E) :
    1 ≤ p.1 ∧ 1 ≤ p.2 := by
  have hp_iff := (mem_upperBoundary_iff E).mp hp
  have hx : 1 ≤ p.1 := by
    rcases hp_iff.2 with hc | hq
    · have h1 := ((mem_cellInGrid_iff E).mp hc).1
      simpa only [Prod.fst_add, add_zero] using h1
    · have h1 := (mem_fourthQuadrantGrid_iff.mp hq).1
      simpa only [Prod.fst_add, add_zero] using h1
  have hy : 1 ≤ p.2 := by
    by_contra hle
    exact hp_iff.1 (Set.mem_union_right _ (mem_fourthQuadrantGrid_iff.mpr ⟨hx, by omega⟩))
  exact ⟨hx, hy⟩

private lemma gridGapValue_cellToGrid_row_shift {a b : ℕ} (c : ℕ × ℕ) (k : ℕ) :
    gridGapValue a b (cellToGrid (c.1 + k, c.2)) =
      gridGapValue a b (cellToGrid c) - (b : ℤ) * k := by
  simp only [gridGapValue_def, cellToGrid_fst, cellToGrid_snd]
  push_cast
  ring

private lemma gridGapValue_cellToGrid_col_shift {a b : ℕ} (c : ℕ × ℕ) (k : ℕ) :
    gridGapValue a b (cellToGrid (c.1, c.2 + k)) =
      gridGapValue a b (cellToGrid c) - (a : ℤ) * k := by
  simp only [gridGapValue_def, cellToGrid_fst, cellToGrid_snd]
  push_cast
  ring

private lemma gridGapValue_le_iff_fst_le_of_snd_eq {a b : ℕ} (ha : 0 < a) {p q : ℤ × ℤ}
    (hsnd : p.2 = q.2) :
    gridGapValue a b p ≤ gridGapValue a b q ↔ q.1 ≤ p.1 := by
  simp only [gridGapValue_def, hsnd]
  have haZ : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  constructor
  · intro h
    by_contra hlt
    have h1 : p.1 + 1 ≤ q.1 := by omega
    nlinarith
  · intro h
    nlinarith

private lemma colLen_sub_one_eq_add_legLength {D : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ D) :
    D.colLen c.2 - 1 = c.1 + D.legLength c := by
  rw [YoungDiagram.legLength_def]
  rw [YoungDiagram.mem_iff_lt_colLen] at hc
  omega

private lemma rowLen_sub_one_eq_add_armLength {D : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ D) :
    D.rowLen c.1 - 1 = c.2 + D.armLength c := by
  rw [YoungDiagram.armLength_def]
  rw [YoungDiagram.mem_iff_lt_rowLen] at hc
  omega

/-! ### Blue cross bijection $\Phi_{D, E} : N_b(D, U_E) \xrightarrow{\sim} D_b$ -/

/-- Forward map taking a blue arrow `(i, j) ∈ N_b(D, U_E)` to the cell at the row of `i` and
column of `j`. -/
def blueArrowToCell (p : (ℤ × ℤ) × (ℤ × ℤ)) : ℕ × ℕ :=
  ((gridToCell p.1).1, (gridToCell p.2).2)

/-- Definitional unfolding of `Papers.arxiv_2604_13238.blueArrowToCell`. -/
theorem blueArrowToCell_def (p : (ℤ × ℤ) × (ℤ × ℤ)) :
    blueArrowToCell p = ((gridToCell p.1).1, (gridToCell p.2).2) := rfl

/-- Any blue arrow `(i, j) ∈ N_b(D, U_E)` maps into `blueCrossCells a b D E`. -/
theorem blueArrowToCell_mem {a b : ℕ} (ha : 0 < a) (hab : a < b) {D E : YoungDiagram}
    {p : (ℤ × ℤ) × (ℤ × ℤ)} (hp : p ∈ blueArrowSet a b (cellInGrid D) (upperBoundary E)) :
    blueArrowToCell p ∈ blueCrossCells a b D E := by
  rcases (mem_blueArrowSet_iff a b _ _).mp hp with ⟨⟨hiD, hjU, hij⟩, hlt_y⟩
  have hior := gridArrow_orientation ha hab hij
  have hlt_x : p.2.1 < p.1.1 := by
    rcases hior with h | ⟨_, h⟩ | ⟨h, _⟩
    · rw [h] at hlt_y; omega
    · omega
    · exact h
  have hi_pos := (mem_cellInGrid_iff D).mp hiD
  have hj_pos := mem_upperBoundary_pos hjU
  have hi_eq := cellToGrid_gridToCell hi_pos.1 hi_pos.2.1
  have hj_eq := cellToGrid_gridToCell hj_pos.1 hj_pos.2
  have hj_row : (gridToCell p.2).1 = E.colLen (gridToCell p.2).2 :=
    eq_colLen_of_cellToGrid_mem_upperBoundary (hj_eq.symm ▸ hjU)
  let c : ℕ × ℕ := blueArrowToCell p
  have hc1 : c.1 = (gridToCell p.1).1 := rfl
  have hc2 : c.2 = (gridToCell p.2).2 := rfl
  have hc_lt_row : c.1 < (gridToCell p.2).1 := by
    rw [hc1]; simp only [gridToCell_def]; omega
  have hc_lt_col : c.2 < (gridToCell p.1).2 := by
    rw [hc2]; simp only [gridToCell_def]; omega
  have hcD : c ∈ D := D.up_left_mem (le_of_eq hc1) hc_lt_col.le hi_pos.2.2
  have hcE : c ∈ E := by
    rw [YoungDiagram.mem_iff_lt_colLen, hc2, ← hj_row]
    exact hc_lt_row
  have hc_grid : cellToGrid c = (p.2.1, p.1.2) := by
    ext
    · rw [cellToGrid_fst, hc2, gridToCell_def]; dsimp only; omega
    · rw [cellToGrid_snd, hc1, gridToCell_def]; dsimp only; omega
  have hj_eq_leg : p.2 = cellToGrid (c.1 + (E.legLength c + 1), c.2) := by
    have hleg : (gridToCell p.2).1 = c.1 + (E.legLength c + 1) := by
      have hsub := colLen_sub_one_eq_add_legLength hcE
      have hpos := YoungDiagram.mem_iff_lt_colLen.mp hcE
      have hge1 : 1 ≤ E.colLen c.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hpos
      have hcol_eq : E.colLen (gridToCell p.2).2 = E.colLen c.2 := congrArg E.colLen hc2.symm
      rw [hj_row, hcol_eq, ← Nat.add_assoc, ← hsub]
      exact (Nat.sub_add_cancel hge1).symm
    have hcell : gridToCell p.2 = (c.1 + (E.legLength c + 1), c.2) :=
      Prod.ext hleg hc2.symm
    rw [← hj_eq, hcell]
  have harm_bound : p.1.1 ≤ (cellToGrid (c.1, c.2 + D.armLength c)).1 := by
    rw [cellToGrid_fst]
    have hle_row : (gridToCell p.1).2 ≤ c.2 + D.armLength c := by
      rw [← rowLen_sub_one_eq_add_armLength hcD]
      have hmem1 : (gridToCell p.1).2 < D.rowLen (gridToCell p.1).1 :=
        YoungDiagram.mem_iff_lt_rowLen.mp hi_pos.2.2
      rw [hc1]
      omega
    simp only [gridToCell_def] at hle_row ⊢
    omega
  have hsnd_arm : (cellToGrid (c.1, c.2 + D.armLength c)).2 = p.1.2 := by
    rw [cellToGrid_snd]
    have hgs := congrArg Prod.snd hc_grid
    rw [cellToGrid_snd] at hgs
    exact hgs
  have hg_arm_le_i : gridGapValue a b (cellToGrid (c.1, c.2 + D.armLength c)) ≤
      gridGapValue a b p.1 := by
    rw [gridGapValue_le_iff_fst_le_of_snd_eq ha hsnd_arm]
    exact harm_bound
  have hg_i_le_j : gridGapValue a b p.1 ≤ gridGapValue a b p.2 :=
    ((gridArrow_def a b p.1 p.2).mp hij).1 |> fun h ↦ by omega
  have hg_cmp := le_trans hg_arm_le_i hg_i_le_j
  rw [hj_eq_leg, gridGapValue_cellToGrid_row_shift c (E.legLength c + 1),
    gridGapValue_cellToGrid_col_shift c (D.armLength c)] at hg_cmp
  have hmul : b * (E.legLength c + 1) ≤ a * D.armLength c := by
    have hz : (b : ℤ) * (E.legLength c + 1 : ℕ) ≤ (a : ℤ) * D.armLength c := by linarith
    exact_mod_cast hz
  exact (mem_blueCrossCells_iff a b D E).mpr
    ⟨hcD, hcE, (largeCrossHookSlope_le_div_iff (lt_trans ha hab) D E c).mpr hmul⟩

/-- Inverse map reconstructs the blue arrow `(antiprojRow (row c) j, j)` from a blue cross cell
`c ∈ D_b`, where `j = upperBoundaryCell E c.2`. -/
def blueCrossArrow (a b : ℕ) (E : YoungDiagram) (c : ℕ × ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let j := upperBoundaryCell E c.2
  (antiprojRow a b (cellToGrid c).2 j, j)

/-- Definitional unfolding of `Papers.arxiv_2604_13238.blueCrossArrow`. -/
theorem blueCrossArrow_def (a b : ℕ) (E : YoungDiagram) (c : ℕ × ℕ) :
    blueCrossArrow a b E c =
      (antiprojRow a b (cellToGrid c).2 (upperBoundaryCell E c.2), upperBoundaryCell E c.2) :=
  rfl

/-- For `0 < a < b` and `c ∈ blueCrossCells a b D E`, `blueCrossArrow a b E c` lies in
`N_b(D, U_E)`. -/
theorem blueCrossArrow_mem {a b : ℕ} (ha : 0 < a) (hab : a < b) {D E : YoungDiagram}
    {c : ℕ × ℕ} (hc : c ∈ blueCrossCells a b D E) :
    blueCrossArrow a b E c ∈ blueArrowSet a b (cellInGrid D) (upperBoundary E) := by
  rcases (mem_blueCrossCells_iff a b D E).mp hc with ⟨hcD, hcE, hslope⟩
  have hmul := (largeCrossHookSlope_le_div_iff (lt_trans ha hab) D E c).mp hslope
  set j : ℤ × ℤ := upperBoundaryCell E c.2
  set i : ℤ × ℤ := antiprojRow a b (cellToGrid c).2 j
  have hj_eq : j = cellToGrid (c.1 + (E.legLength c + 1), c.2) := by
    have hcol : E.colLen c.2 = c.1 + (E.legLength c + 1) := by
      have := colLen_sub_one_eq_add_legLength hcE
      have hpos := YoungDiagram.mem_iff_lt_colLen.mp hcE
      omega
    rw [show j = upperBoundaryCell E c.2 from rfl, upperBoundaryCell_def, hcol]
  have hij : gridArrow a b i j := gridArrow_antiprojRow ha (cellToGrid c).2 j
  have hi2_eq : i.2 = (c.1 : ℤ) + 1 := by
    rw [show i = antiprojRow a b (cellToGrid c).2 j from rfl, antiprojRow_snd, cellToGrid_snd]
  have hj2_eq : j.2 = (c.1 : ℤ) + E.legLength c + 2 := by
    rw [hj_eq, cellToGrid_snd]; push_cast; ring
  have hlt_y : i.2 < j.2 := by omega
  have hlt_x : j.1 < i.1 := by
    rcases gridArrow_orientation ha hab hij with h | ⟨_, h⟩ | ⟨h, _⟩
    · rw [h] at hlt_y; omega
    · omega
    · exact h
  have hj1_eq : j.1 = (c.2 : ℤ) + 1 := by rw [hj_eq, cellToGrid_fst]
  have hi1_ge : 1 ≤ i.1 := by omega
  have hi2_ge : 1 ≤ i.2 := by omega
  have hg_arm_le_j : gridGapValue a b (cellToGrid (c.1, c.2 + D.armLength c)) ≤
      gridGapValue a b j := by
    rw [hj_eq, gridGapValue_cellToGrid_row_shift c (E.legLength c + 1),
      gridGapValue_cellToGrid_col_shift c (D.armLength c)]
    have hz : (b : ℤ) * (E.legLength c + 1 : ℕ) ≤ (a : ℤ) * D.armLength c := by exact_mod_cast hmul
    linarith
  have hg_arm_le_i : gridGapValue a b (cellToGrid (c.1, c.2 + D.armLength c)) ≤
      gridGapValue a b i :=
    (antiprojRow_greatest_val ha (cellToGrid c).2 j).2 _
      (by rw [cellToGrid_snd, cellToGrid_snd]) hg_arm_le_j
  have hi1_le_arm : i.1 ≤ (cellToGrid (c.1, c.2 + D.armLength c)).1 := by
    rw [← gridGapValue_le_iff_fst_le_of_snd_eq ha (by rw [cellToGrid_snd, hi2_eq])]
    exact hg_arm_le_i
  have hi_cell_row : (gridToCell i).1 = c.1 := by
    rw [gridToCell_def]; dsimp only; omega
  have hi_cell_col : (gridToCell i).2 ≤ c.2 + D.armLength c := by
    rw [cellToGrid_fst] at hi1_le_arm
    rw [gridToCell_def]; dsimp only; omega
  have hi_cell_mem : gridToCell i ∈ D :=
    D.up_left_mem hi_cell_row.le hi_cell_col (add_armLength_mem hcD)
  have hi_memD : i ∈ cellInGrid D := (mem_cellInGrid_iff D).mpr ⟨hi1_ge, hi2_ge, hi_cell_mem⟩
  exact (mem_blueArrowSet_iff a b _ _).mpr
    ⟨⟨hi_memD, upperBoundaryCell_mem_upperBoundary E c.2, hij⟩, hlt_y⟩

/-- Canonical bijection $\Phi_{D,E} : N_b(D, U_E) \xrightarrow{\sim} D_b$ for blue arrows. -/
noncomputable def blueCrossBijection {a b : ℕ} (ha : 0 < a) (hab : a < b) (D E : YoungDiagram) :
    blueArrowSet a b (cellInGrid D) (upperBoundary E) ≃
      {c : ℕ × ℕ // c ∈ blueCrossCells a b D E} where
  toFun p := ⟨blueArrowToCell p.1, blueArrowToCell_mem ha hab p.2⟩
  invFun c := ⟨blueCrossArrow a b E c.1, blueCrossArrow_mem ha hab c.2⟩
  left_inv p := by
    apply Subtype.ext
    rcases (mem_blueArrowSet_iff a b _ _).mp p.2 with ⟨⟨hiD, hjU, hij⟩, _⟩
    have hj_pos := mem_upperBoundary_pos hjU
    have hj_eq := cellToGrid_gridToCell hj_pos.1 hj_pos.2
    have hj_row : (gridToCell p.1.2).1 = E.colLen (gridToCell p.1.2).2 :=
      eq_colLen_of_cellToGrid_mem_upperBoundary (hj_eq.symm ▸ hjU)
    have hj_re : upperBoundaryCell E (blueArrowToCell p.1).2 = p.1.2 := by
      change cellToGrid (E.colLen (gridToCell p.1.2).2, (gridToCell p.1.2).2) = p.1.2
      rw [← hj_row, hj_eq]
    have hrow_eq : (cellToGrid (blueArrowToCell p.1)).2 = p.1.1.2 := by
      have hi_pos := (mem_cellInGrid_iff D).mp hiD
      rw [cellToGrid_snd, blueArrowToCell_def, gridToCell_def]; dsimp only; omega
    have hi_re : antiprojRow a b (cellToGrid (blueArrowToCell p.1)).2 p.1.2 = p.1.1 :=
      ((eq_antiprojRow_iff ha (cellToGrid (blueArrowToCell p.1)).2 p.1.2 p.1.1).mp
        ⟨hrow_eq.symm, hij⟩).symm
    change (antiprojRow a b (cellToGrid (blueArrowToCell p.1)).2
        (upperBoundaryCell E (blueArrowToCell p.1).2),
      upperBoundaryCell E (blueArrowToCell p.1).2) = p.1
    rw [hj_re, hi_re]
  right_inv c := by
    apply Subtype.ext
    rcases (mem_blueCrossCells_iff a b D E).mp c.2 with ⟨hcD, hcE, _⟩
    have hij := gridArrow_antiprojRow ha (b := b) (cellToGrid c.1).2 (upperBoundaryCell E c.1.2)
    have hcol : E.colLen c.1.2 = c.1.1 + E.legLength c.1 + 1 := by
      have hsub := colLen_sub_one_eq_add_legLength hcE
      have hpos := YoungDiagram.mem_iff_lt_colLen.mp hcE
      change E.colLen c.1.2 - 1 = c.1.1 + E.legLength c.1 at hsub
      change c.1.1 < E.colLen c.1.2 at hpos
      omega
    have hlt_y : (antiprojRow a b (cellToGrid c.1).2 (upperBoundaryCell E c.1.2)).2 <
        (upperBoundaryCell E c.1.2).2 := by
      rw [antiprojRow_snd, cellToGrid_snd, upperBoundaryCell_eq, hcol]
      omega
    have hlt_x : (upperBoundaryCell E c.1.2).1 <
        (antiprojRow a b (cellToGrid c.1).2 (upperBoundaryCell E c.1.2)).1 := by
      rcases gridArrow_orientation ha hab hij with heq | ⟨_, h⟩ | ⟨h, _⟩
      · rw [heq] at hlt_y; omega
      · omega
      · exact h
    have hx_ub : 1 ≤ (upperBoundaryCell E c.1.2).1 := by rw [upperBoundaryCell_eq]; omega
    have hx1 : 1 ≤ (antiprojRow a b (cellToGrid c.1).2 (upperBoundaryCell E c.1.2)).1 :=
      le_trans hx_ub hlt_x.le
    have hy1 : 1 ≤ (antiprojRow a b (cellToGrid c.1).2 (upperBoundaryCell E c.1.2)).2 := by
      rw [antiprojRow_snd, cellToGrid_snd]; omega
    dsimp only
    ext
    · rw [blueArrowToCell_def, blueCrossArrow_def, gridToCell_def, antiprojRow_snd, cellToGrid_snd]
      dsimp only; omega
    · rw [blueArrowToCell_def, blueCrossArrow_def, upperBoundaryCell_def, gridToCell_cellToGrid]

/-- Forward evaluation of `Papers.arxiv_2604_13238.blueCrossBijection`. -/
@[simp, grind =]
theorem blueCrossBijection_apply {a b : ℕ} (ha : 0 < a) (hab : a < b) (D E : YoungDiagram)
    (p : blueArrowSet a b (cellInGrid D) (upperBoundary E)) :
    ((blueCrossBijection ha hab D E p).1 : ℕ × ℕ) = blueArrowToCell p.1 :=
  rfl

/-- Inverse evaluation of `Papers.arxiv_2604_13238.blueCrossBijection`. -/
@[simp, grind =]
theorem blueCrossBijection_symm_apply {a b : ℕ} (ha : 0 < a) (hab : a < b) (D E : YoungDiagram)
    (c : {c : ℕ × ℕ // c ∈ blueCrossCells a b D E}) :
    (((blueCrossBijection ha hab D E).symm c).1 : (ℤ × ℤ) × (ℤ × ℤ)) =
      blueCrossArrow a b E c.1 :=
  rfl

/-- Cardinality of `blueArrowSet a b (cellInGrid D) (upperBoundary E)` equals
`|(blueCrossCells a b D E)|`. -/
theorem ncard_blueArrowSet_eq_card_blueCrossCells {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (D E : YoungDiagram) :
    (blueArrowSet a b (cellInGrid D) (upperBoundary E)).ncard =
      (blueCrossCells a b D E).card := by
  have hfin : (blueArrowSet a b (cellInGrid D) (upperBoundary E)).Finite :=
    (finite_arrowSet_upperBoundary (b := b) ha D E).subset fun _ h ↦ h.1
  have hnc : (blueArrowSet a b (cellInGrid D) (upperBoundary E)).ncard =
      Nat.card (blueArrowSet a b (cellInGrid D) (upperBoundary E)) :=
    (Nat.card_coe_set_eq _).symm
  rw [hnc, Nat.card_congr (blueCrossBijection ha hab D E), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-! ### Red cross bijection $\Phi_{D, E} : N_r(D, U_E) \xrightarrow{\sim} D_r$ -/

/-- Forward map taking a red arrow `(i, j) ∈ N_r(D, U_E)` to its parallel-shifted cross cell
in `D`. -/
def redArrowToCell (D : YoungDiagram) (p : (ℤ × ℤ) × (ℤ × ℤ)) : ℕ × ℕ :=
  let ic := gridToCell p.1
  let jc := gridToCell p.2
  (jc.1 + (D.colLen ic.2 - 1 - ic.1), ic.2)

/-- Definitional unfolding of `Papers.arxiv_2604_13238.redArrowToCell`. -/
theorem redArrowToCell_def (D : YoungDiagram) (p : (ℤ × ℤ) × (ℤ × ℤ)) :
    redArrowToCell D p =
      ((gridToCell p.2).1 + (D.colLen (gridToCell p.1).2 - 1 - (gridToCell p.1).1),
        (gridToCell p.1).2) :=
  rfl

/-- Any red arrow `(i, j) ∈ N_r(D, U_E)` (including self-loops) maps into
`redCrossCells a b D E`. -/
theorem redArrowToCell_mem {a b : ℕ} (ha : 0 < a) (hab : a < b) {D E : YoungDiagram}
    {p : (ℤ × ℤ) × (ℤ × ℤ)} (hp : p ∈ redArrowSet a b (cellInGrid D) (upperBoundary E)) :
    redArrowToCell D p ∈ redCrossCells a b D E := by
  rcases (mem_redArrowSet_iff a b _ _).mp hp with ⟨⟨hiD, hjU, hij⟩, hle_y⟩
  have hi_pos := (mem_cellInGrid_iff D).mp hiD
  have hj_pos := mem_upperBoundary_pos hjU
  have hi_eq := cellToGrid_gridToCell hi_pos.1 hi_pos.2.1
  have hj_eq := cellToGrid_gridToCell hj_pos.1 hj_pos.2
  have hj_row : (gridToCell p.2).1 = E.colLen (gridToCell p.2).2 :=
    eq_colLen_of_cellToGrid_mem_upperBoundary (hj_eq.symm ▸ hjU)
  set ic := gridToCell p.1
  set jc := gridToCell p.2
  have hicD : ic ∈ D := hi_pos.2.2
  have hic_colLen : ic.1 < D.colLen ic.2 := YoungDiagram.mem_iff_lt_colLen.mp hicD
  have hjc_le_ic : jc.1 ≤ ic.1 := by
    simp only [jc, ic, gridToCell_def]; omega
  have hle_x : p.1.1 ≤ p.2.1 := by
    rcases gridArrow_orientation ha hab hij with h | ⟨h, _⟩ | ⟨_, h⟩
    · rw [h]
    · exact h.le
    · omega
  have hic_le_jc : ic.2 ≤ jc.2 := by
    simp only [ic, jc, gridToCell_def]; omega
  set delta : ℕ := D.colLen ic.2 - 1 - ic.1
  let c : ℕ × ℕ := (jc.1 + delta, ic.2)
  have hc1_def : c.1 = jc.1 + delta := rfl
  have hc2_def : c.2 = ic.2 := rfl
  have hc_row_lt : c.1 < D.colLen c.2 := by rw [hc1_def, hc2_def]; omega
  have hcD : c ∈ D := YoungDiagram.mem_iff_lt_colLen.mpr hc_row_lt
  rw [mem_redCrossCells_iff]
  refine ⟨hcD, ?_⟩
  by_cases hcE : c ∈ E
  · right
    rw [div_le_smallCrossHookSlope_iff (lt_trans ha hab)]
    have hd_leg : D.legLength c = ic.1 - jc.1 := by
      rw [YoungDiagram.legLength_def, hc1_def, hc2_def]
      omega
    have hshift : gridArrow a b (p.1 + (0, (delta : ℤ))) (p.2 + (0, (delta : ℤ))) :=
      (gridArrow_add_shift a b p.1 p.2 (0, (delta : ℤ))).mpr hij
    have hp1_shift : p.1 + (0, (delta : ℤ)) = cellToGrid (c.1 + D.legLength c, c.2) := by
      rw [← hi_eq]
      ext
      · simp only [Prod.fst_add, add_zero, cellToGrid_fst, hc2_def]
      · simp only [Prod.snd_add, cellToGrid_snd, hc1_def, hd_leg]
        have hc1_eq : jc.1 + delta + (ic.1 - jc.1) = ic.1 + delta := by omega
        push_cast
        omega
    have hp2_shift : p.2 + (0, (delta : ℤ)) = cellToGrid (c.1, jc.2) := by
      rw [← hj_eq]
      ext
      · simp only [Prod.fst_add, add_zero, cellToGrid_fst]
      · simp only [Prod.snd_add, cellToGrid_snd, hc1_def]
        push_cast; ring
    have hnotE_c_jc : (c.1, jc.2) ∉ E := by
      rw [YoungDiagram.mem_iff_lt_colLen, hc1_def, ← hj_row]
      omega
    have harm_lt_jc : c.2 + (E.armLength c + 1) ≤ jc.2 := by
      by_contra hlt
      have hle' : jc.2 ≤ c.2 + E.armLength c := by omega
      exact hnotE_c_jc (E.up_left_mem le_rfl hle' (add_armLength_mem hcE))
    have hg_j_le_arm : gridGapValue a b (cellToGrid (c.1, jc.2)) ≤
        gridGapValue a b (cellToGrid (c.1, c.2 + (E.armLength c + 1))) := by
      rw [gridGapValue_le_iff_fst_le_of_snd_eq ha (by rw [cellToGrid_snd, cellToGrid_snd])]
      rw [cellToGrid_fst, cellToGrid_fst]
      dsimp only
      omega
    have hg_i_le_j : gridGapValue a b (p.1 + (0, (delta : ℤ))) ≤
        gridGapValue a b (p.2 + (0, (delta : ℤ))) := by
      have h0 := ((gridArrow_def a b _ _).mp hshift).1
      omega
    rw [hp1_shift, hp2_shift] at hg_i_le_j
    have hg_cmp := le_trans hg_i_le_j hg_j_le_arm
    rw [gridGapValue_cellToGrid_row_shift c (D.legLength c),
      gridGapValue_cellToGrid_col_shift c (E.armLength c + 1)] at hg_cmp
    have hz : (a : ℤ) * (E.armLength c + 1 : ℕ) ≤ (b : ℤ) * D.legLength c := by linarith
    exact_mod_cast hz
  · exact Or.inl hcE

/-- Inverse map reconstructs the red arrow `(i, j)` from a red cross cell `c ∈ D_r` by shifting
`(c.1 + D.legLength c, c.2) → projRow (row c) ...` down until its head lies in `U_E`. -/
def redCrossArrow (a b : ℕ) (D E : YoungDiagram) (c : ℕ × ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let i' := cellToGrid (c.1 + D.legLength c, c.2)
  let j' := projRow a b (cellToGrid c).2 i'
  let jc' := gridToCell j'
  let delta := c.1 - E.colLen jc'.2
  (cellToGrid (c.1 + D.legLength c - delta, c.2), upperBoundaryCell E jc'.2)

/-- Definitional unfolding of `Papers.arxiv_2604_13238.redCrossArrow`. -/
theorem redCrossArrow_def (a b : ℕ) (D E : YoungDiagram) (c : ℕ × ℕ) :
    redCrossArrow a b D E c =
      (let i' := cellToGrid (c.1 + D.legLength c, c.2)
       let jc' := gridToCell (projRow a b (cellToGrid c).2 i')
       (cellToGrid (c.1 + D.legLength c - (c.1 - E.colLen jc'.2), c.2),
         upperBoundaryCell E jc'.2)) :=
  rfl

private lemma redCrossArrow_j'_ge {a b : ℕ} (ha : 0 < a) (hab : a < b) (D : YoungDiagram)
    (c : ℕ × ℕ) :
    let i' := cellToGrid (c.1 + D.legLength c, c.2)
    let j' := projRow a b (cellToGrid c).2 i'
    (cellToGrid c).1 ≤ j'.1 ∧ 1 ≤ j'.2 ∧ j'.2 = (c.1 : ℤ) + 1 := by
  intro i' j'
  have hj'2 : j'.2 = (c.1 : ℤ) + 1 := by rw [projRow_snd, cellToGrid_snd]
  have hi'2 : i'.2 = (c.1 : ℤ) + D.legLength c + 1 := by
    dsimp only [i']; rw [cellToGrid_snd]; push_cast; ring
  have hij' := gridArrow_projRow ha (b := b) (cellToGrid c).2 i'
  have hle_x : i'.1 ≤ j'.1 := by
    rcases gridArrow_orientation ha hab hij' with heq | ⟨h, _⟩ | ⟨_, h⟩
    · rw [heq]
    · exact h.le
    · exfalso
      have hlt : i'.2 < j'.2 := h
      dsimp only [i', j'] at hlt hj'2 hi'2
      rw [hj'2, hi'2] at hlt
      omega
  have hic_fst : i'.1 = (cellToGrid c).1 := rfl
  exact ⟨hic_fst ▸ hle_x, by omega, hj'2⟩

private lemma redCrossArrow_notMem_E {a b : ℕ} (ha : 0 < a) (hab : a < b) {D E : YoungDiagram}
    {c : ℕ × ℕ} (hc : c ∈ redCrossCells a b D E) :
    let i' := cellToGrid (c.1 + D.legLength c, c.2)
    let j' := projRow a b (cellToGrid c).2 i'
    (c.1, (gridToCell j').2) ∉ E ∧ E.colLen (gridToCell j').2 ≤ c.1 := by
  intro i' j'
  have hj'_ge := redCrossArrow_j'_ge ha hab D c
  change (cellToGrid c).1 ≤ j'.1 ∧ 1 ≤ j'.2 ∧ j'.2 = (c.1 : ℤ) + 1 at hj'_ge
  rcases hj'_ge with ⟨hj'1_ge, hj'2_ge, hj'2_eq⟩
  have hc_le_col : c.2 ≤ (gridToCell j').2 := by
    rw [cellToGrid_fst] at hj'1_ge
    rw [gridToCell_def]; dsimp only; omega
  rcases (mem_redCrossCells_iff a b D E).mp hc with ⟨_, hcnot | hslope⟩
  · have hnot : (c.1, (gridToCell j').2) ∉ E := fun hmem ↦
      hcnot (E.up_left_mem le_rfl hc_le_col hmem)
    exact ⟨hnot, by rw [YoungDiagram.mem_iff_lt_colLen] at hnot; omega⟩
  · have hmul := (div_le_smallCrossHookSlope_iff (lt_trans ha hab) E D c).mp hslope
    have hg_le : gridGapValue a b i' ≤
        gridGapValue a b (cellToGrid (c.1, c.2 + (E.armLength c + 1))) := by
      dsimp only [i']
      rw [gridGapValue_cellToGrid_row_shift c (D.legLength c),
        gridGapValue_cellToGrid_col_shift c (E.armLength c + 1)]
      have hz : (a : ℤ) * (E.armLength c + 1 : ℕ) ≤ (b : ℤ) * D.legLength c := by
        exact_mod_cast hmul
      linarith
    have hg_j'_le : gridGapValue a b j' ≤
        gridGapValue a b (cellToGrid (c.1, c.2 + (E.armLength c + 1))) :=
      (projRow_least_val ha (cellToGrid c).2 i').2 _
        (by rw [cellToGrid_snd, cellToGrid_snd]) hg_le
    have hfst_le : (cellToGrid (c.1, c.2 + (E.armLength c + 1))).1 ≤ j'.1 :=
      (gridGapValue_le_iff_fst_le_of_snd_eq ha
        (by rw [hj'2_eq, cellToGrid_snd])).mp hg_j'_le
    rw [cellToGrid_fst] at hfst_le
    have harm_lt : c.2 + E.armLength c + 1 ≤ (gridToCell j').2 := by
      rw [gridToCell_def]; dsimp only at hfst_le ⊢; omega
    have hnot : (c.1, (gridToCell j').2) ∉ E := fun hmem ↦
      add_armLength_add_one_notMem E c (E.up_left_mem le_rfl harm_lt hmem)
    exact ⟨hnot, by rw [YoungDiagram.mem_iff_lt_colLen] at hnot; omega⟩

/-- For `0 < a < b` and `c ∈ redCrossCells a b D E`, `redCrossArrow a b D E c` lies in
`N_r(D, U_E)`. -/
theorem redCrossArrow_mem {a b : ℕ} (ha : 0 < a) (hab : a < b) {D E : YoungDiagram}
    {c : ℕ × ℕ} (hc : c ∈ redCrossCells a b D E) :
    redCrossArrow a b D E c ∈ redArrowSet a b (cellInGrid D) (upperBoundary E) := by
  rcases (mem_redCrossCells_iff a b D E).mp hc with ⟨hcD, _⟩
  set i' := cellToGrid (c.1 + D.legLength c, c.2)
  set j' := projRow a b (cellToGrid c).2 i'
  set jc' := gridToCell j'
  set delta := c.1 - E.colLen jc'.2
  have hj'_ge := redCrossArrow_j'_ge ha hab D c
  change (cellToGrid c).1 ≤ j'.1 ∧ 1 ≤ j'.2 ∧ j'.2 = (c.1 : ℤ) + 1 at hj'_ge
  rcases hj'_ge with ⟨hj'1_ge, hj'2_ge, hj'2_eq⟩
  have hj'1_ge1 : 1 ≤ j'.1 := le_trans (by rw [cellToGrid_fst]; omega) hj'1_ge
  have hj'_grid : cellToGrid jc' = j' := cellToGrid_gridToCell hj'1_ge1 hj'2_ge
  have hcol_le : E.colLen jc'.2 ≤ c.1 := (redCrossArrow_notMem_E ha hab hc).2
  have hdelta_le : delta ≤ c.1 := Nat.sub_le _ _
  have hi_memD_cell : (c.1 + D.legLength c - delta, c.2) ∈ D :=
    D.up_left_mem (Nat.sub_le _ _) le_rfl (add_legLength_mem hcD)
  have hi_memD : cellToGrid (c.1 + D.legLength c - delta, c.2) ∈ cellInGrid D :=
    (cellToGrid_mem_cellInGrid_iff D _).mpr hi_memD_cell
  have hj_memU : upperBoundaryCell E jc'.2 ∈ upperBoundary E :=
    upperBoundaryCell_mem_upperBoundary E jc'.2
  have hle_y : (upperBoundaryCell E jc'.2).2 ≤
      (cellToGrid (c.1 + D.legLength c - delta, c.2)).2 := by
    rw [upperBoundaryCell_eq, cellToGrid_snd]
    omega
  have hi_shift : cellToGrid (c.1 + D.legLength c - delta, c.2) + (0, (delta : ℤ)) = i' := by
    ext
    · simp only [Prod.fst_add, add_zero, cellToGrid_fst]; rfl
    · simp only [Prod.snd_add, cellToGrid_snd]
      change ((c.1 + D.legLength c - delta : ℕ) : ℤ) + 1 + (delta : ℤ) =
        ((c.1 + D.legLength c : ℕ) : ℤ) + 1
      have hle_tot : delta ≤ c.1 + D.legLength c := le_trans hdelta_le (Nat.le_add_right _ _)
      zify [hle_tot]
      ring
  have hj_shift : upperBoundaryCell E jc'.2 + (0, (delta : ℤ)) = j' := by
    rw [← hj'_grid]
    ext
    · simp only [upperBoundaryCell_eq, Prod.fst_add, add_zero, cellToGrid_fst]
    · simp only [upperBoundaryCell_eq, Prod.snd_add, cellToGrid_snd]
      have hjc'1 : jc'.1 = c.1 := by
        rw [show jc' = gridToCell j' from rfl, gridToCell_def, hj'2_eq]; dsimp only; omega
      rw [hjc'1]
      dsimp only [delta]
      zify [hcol_le]
      ring
  have hij : gridArrow a b (cellToGrid (c.1 + D.legLength c - delta, c.2))
      (upperBoundaryCell E jc'.2) := by
    rw [← gridArrow_add_shift a b _ _ (0, (delta : ℤ)), hi_shift, hj_shift]
    exact gridArrow_projRow ha (cellToGrid c).2 i'
  exact (mem_redArrowSet_iff a b _ _).mpr ⟨⟨hi_memD, hj_memU, hij⟩, hle_y⟩

/-- Canonical bijection $\Phi_{D,E} : N_r(D, U_E) \xrightarrow{\sim} D_r$ for red arrows (including
self-loops). -/
noncomputable def redCrossBijection {a b : ℕ} (ha : 0 < a) (hab : a < b) (D E : YoungDiagram) :
    redArrowSet a b (cellInGrid D) (upperBoundary E) ≃
      {c : ℕ × ℕ // c ∈ redCrossCells a b D E} where
  toFun p := ⟨redArrowToCell D p.1, redArrowToCell_mem ha hab p.2⟩
  invFun c := ⟨redCrossArrow a b D E c.1, redCrossArrow_mem ha hab c.2⟩
  left_inv p := by
    apply Subtype.ext
    rcases (mem_redArrowSet_iff a b _ _).mp p.2 with ⟨⟨hiD, hjU, hij⟩, hle_y⟩
    have hi_pos := (mem_cellInGrid_iff D).mp hiD
    have hj_pos := mem_upperBoundary_pos hjU
    have hi_eq := cellToGrid_gridToCell hi_pos.1 hi_pos.2.1
    have hj_eq := cellToGrid_gridToCell hj_pos.1 hj_pos.2
    have hj_row : (gridToCell p.1.2).1 = E.colLen (gridToCell p.1.2).2 :=
      eq_colLen_of_cellToGrid_mem_upperBoundary (hj_eq.symm ▸ hjU)
    set ic := gridToCell p.1.1
    set jc := gridToCell p.1.2
    set c := redArrowToCell D p.1
    set delta0 : ℕ := D.colLen ic.2 - 1 - ic.1
    have hc1_eq : c.1 = jc.1 + delta0 := rfl
    have hc2_eq : c.2 = ic.2 := rfl
    have hjc_le : jc.1 ≤ ic.1 := by simp only [jc, ic, gridToCell_def]; omega
    have hic_lt : ic.1 < D.colLen ic.2 := YoungDiagram.mem_iff_lt_colLen.mp hi_pos.2.2
    have hd_leg : D.legLength c = ic.1 - jc.1 := by
      rw [YoungDiagram.legLength_def, hc1_eq, hc2_eq]; omega
    have hi'_eq : cellToGrid (c.1 + D.legLength c, c.2) = p.1.1 + (0, (delta0 : ℤ)) := by
      rw [← hi_eq]
      ext
      · simp only [Prod.fst_add, add_zero, cellToGrid_fst, hc2_eq]
      · simp only [Prod.snd_add, cellToGrid_snd, hc1_eq, hd_leg]
        push_cast; omega
    have hj_shift_arrow : gridArrow a b (cellToGrid (c.1 + D.legLength c, c.2))
        (p.1.2 + (0, (delta0 : ℤ))) := by
      rw [hi'_eq, gridArrow_add_shift]; exact hij
    have hj_shift_row : (p.1.2 + (0, (delta0 : ℤ))).2 = (cellToGrid c).2 := by
      simp only [Prod.snd_add, cellToGrid_snd, hc1_eq]
      have : p.1.2.2 = (jc.1 : ℤ) + 1 := by simp only [jc, gridToCell_def]; omega
      push_cast; omega
    have hj'_eq : projRow a b (cellToGrid c).2 (cellToGrid (c.1 + D.legLength c, c.2)) =
        p.1.2 + (0, (delta0 : ℤ)) :=
      ((eq_projRow_iff ha (cellToGrid c).2 _ _).mp ⟨hj_shift_row, hj_shift_arrow⟩).symm
    have hjc'_eq : gridToCell (projRow a b (cellToGrid c).2
        (cellToGrid (c.1 + D.legLength c, c.2))) = (c.1, jc.2) := by
      rw [hj'_eq, ← hj_eq]
      ext
      · simp only [gridToCell_def, Prod.snd_add, cellToGrid_snd, hc1_eq]; omega
      · simp only [gridToCell_def, Prod.fst_add, add_zero, cellToGrid_fst]; omega
    have hdelta_eq : c.1 - E.colLen (gridToCell (projRow a b (cellToGrid c).2
        (cellToGrid (c.1 + D.legLength c, c.2)))).2 = delta0 := by
      rw [hjc'_eq, ← hj_row, hc1_eq]; omega
    change (cellToGrid (c.1 + D.legLength c - (c.1 - E.colLen _), c.2),
      upperBoundaryCell E (gridToCell _).2) = p.1
    rw [hdelta_eq, hjc'_eq]
    ext
    · rw [← hi_eq, cellToGrid_fst, cellToGrid_fst, hc2_eq]
    · rw [← hi_eq, cellToGrid_snd, cellToGrid_snd, hc1_eq, hd_leg]
      omega
    · rw [← hj_eq, upperBoundaryCell_eq, cellToGrid_fst]
    · rw [← hj_eq, upperBoundaryCell_eq, cellToGrid_snd, ← hj_row]
  right_inv c := by
    apply Subtype.ext
    rcases (mem_redCrossCells_iff a b D E).mp c.2 with ⟨hcD, _⟩
    set i' := cellToGrid (c.1.1 + D.legLength c.1, c.1.2)
    set j' := projRow a b (cellToGrid c.1).2 i'
    set jc' := gridToCell j'
    set delta := c.1.1 - E.colLen jc'.2
    have hcol_le : E.colLen jc'.2 ≤ c.1.1 := (redCrossArrow_notMem_E ha hab c.2).2
    have hc_leg := colLen_sub_one_eq_add_legLength hcD
    change redArrowToCell D
      (cellToGrid (c.1.1 + D.legLength c.1 - delta, c.1.2), upperBoundaryCell E jc'.2) = c.1
    simp only [redArrowToCell_def, gridToCell_cellToGrid]
    ext
    · have hj_row : (gridToCell (upperBoundaryCell E jc'.2)).1 = E.colLen jc'.2 := by
        rw [upperBoundaryCell_def, gridToCell_cellToGrid]
      rw [hj_row]
      have hle_tot : delta ≤ c.1.1 + D.legLength c.1 :=
        le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)
      omega
    · rfl

/-- Forward evaluation of `Papers.arxiv_2604_13238.redCrossBijection`. -/
@[simp, grind =]
theorem redCrossBijection_apply {a b : ℕ} (ha : 0 < a) (hab : a < b) (D E : YoungDiagram)
    (p : redArrowSet a b (cellInGrid D) (upperBoundary E)) :
    ((redCrossBijection ha hab D E p).1 : ℕ × ℕ) = redArrowToCell D p.1 :=
  rfl

/-- Inverse evaluation of `Papers.arxiv_2604_13238.redCrossBijection`. -/
@[simp, grind =]
theorem redCrossBijection_symm_apply {a b : ℕ} (ha : 0 < a) (hab : a < b) (D E : YoungDiagram)
    (c : {c : ℕ × ℕ // c ∈ redCrossCells a b D E}) :
    (((redCrossBijection ha hab D E).symm c).1 : (ℤ × ℤ) × (ℤ × ℤ)) =
      redCrossArrow a b D E c.1 :=
  rfl

/-- Cardinality of `redArrowSet a b (cellInGrid D) (upperBoundary E)` equals
`|(redCrossCells a b D E)|`. -/
theorem ncard_redArrowSet_eq_card_redCrossCells {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (D E : YoungDiagram) :
    (redArrowSet a b (cellInGrid D) (upperBoundary E)).ncard =
      (redCrossCells a b D E).card := by
  have hfin : (redArrowSet a b (cellInGrid D) (upperBoundary E)).Finite :=
    (finite_arrowSet_upperBoundary (b := b) ha D E).subset fun _ h ↦ h.1
  have hnc : (redArrowSet a b (cellInGrid D) (upperBoundary E)).ncard =
      Nat.card (redArrowSet a b (cellInGrid D) (upperBoundary E)) :=
    (Nat.card_coe_set_eq _).symm
  rw [hnc, Nat.card_congr (redCrossBijection ha hab D E), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-! ### Main single-diagram bijection and `dinv` recovery -/

/-- Blue bijection $\Phi_b : N_b(D, U_D) \xrightarrow{\sim} D_b$. -/
noncomputable def blueSelfBijection {a b : ℕ} (ha : 0 < a) (hab : a < b) (D : YoungDiagram) :
    blueArrowSet a b (cellInGrid D) (upperBoundary D) ≃
      {c : ℕ × ℕ // c ∈ blueCrossCells a b D D} :=
  blueCrossBijection ha hab D D

/-- Forward evaluation of `Papers.arxiv_2604_13238.blueSelfBijection`. -/
@[simp, grind =]
theorem blueSelfBijection_apply {a b : ℕ} (ha : 0 < a) (hab : a < b) (D : YoungDiagram)
    (p : blueArrowSet a b (cellInGrid D) (upperBoundary D)) :
    ((blueSelfBijection ha hab D p).1 : ℕ × ℕ) = blueArrowToCell p.1 :=
  rfl

/-- Inverse evaluation of `Papers.arxiv_2604_13238.blueSelfBijection`. -/
@[simp, grind =]
theorem blueSelfBijection_symm_apply {a b : ℕ} (ha : 0 < a) (hab : a < b) (D : YoungDiagram)
    (c : {c : ℕ × ℕ // c ∈ blueCrossCells a b D D}) :
    (((blueSelfBijection ha hab D).symm c).1 : (ℤ × ℤ) × (ℤ × ℤ)) =
      blueCrossArrow a b D c.1 :=
  rfl

/-- Red bijection $\Phi_r : N_r(D, U_D) \xrightarrow{\sim} D_r$ (noting $N_r(D, U_D)$ has only
strictly south arrows). -/
noncomputable def redSelfBijection {a b : ℕ} (ha : 0 < a) (hab : a < b) (D : YoungDiagram) :
    redArrowSet a b (cellInGrid D) (upperBoundary D) ≃
      {c : ℕ × ℕ // c ∈ redCrossCells a b D D} :=
  redCrossBijection ha hab D D

/-- Forward evaluation of `Papers.arxiv_2604_13238.redSelfBijection`. -/
@[simp, grind =]
theorem redSelfBijection_apply {a b : ℕ} (ha : 0 < a) (hab : a < b) (D : YoungDiagram)
    (p : redArrowSet a b (cellInGrid D) (upperBoundary D)) :
    ((redSelfBijection ha hab D p).1 : ℕ × ℕ) = redArrowToCell D p.1 :=
  rfl

/-- Inverse evaluation of `Papers.arxiv_2604_13238.redSelfBijection`. -/
@[simp, grind =]
theorem redSelfBijection_symm_apply {a b : ℕ} (ha : 0 < a) (hab : a < b) (D : YoungDiagram)
    (c : {c : ℕ × ℕ // c ∈ redCrossCells a b D D}) :
    (((redSelfBijection ha hab D).symm c).1 : (ℤ × ℤ) × (ℤ × ℤ)) =
      redCrossArrow a b D D c.1 :=
  rfl

/-- A cell with zero arm length cannot belong to `blueCrossCells a b D D`. -/
theorem notMem_blueCrossCells_of_armLength_eq_zero {a b : ℕ} {D : YoungDiagram} {c : ℕ × ℕ}
    (harm : D.armLength c = 0) :
    c ∉ blueCrossCells a b D D := by
  rw [mem_blueCrossCells_iff]
  intro h
  have hlarge : largeCrossHookSlope D D c = ⊤ := by
    simp only [largeCrossHookSlope_def, harm, ↓reduceIte]
  rw [hlarge, top_le_iff] at h
  exact WithTop.top_ne_coe h.2.2.symm

/-- A cell with zero leg length and positive `(a, b)` cannot belong to `redCrossCells a b D D`. -/
theorem notMem_redCrossCells_of_legLength_eq_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {D : YoungDiagram} {c : ℕ × ℕ} (hleg : D.legLength c = 0) :
    c ∉ redCrossCells a b D D := by
  rw [mem_redCrossCells_iff]
  rintro ⟨hcD, hnot | hge⟩
  · exact hnot hcD
  · rw [div_le_smallCrossHookSlope_iff hb, hleg, mul_zero] at hge
    have : 0 < a * (D.armLength c + 1) := Nat.mul_pos ha (Nat.succ_pos _)
    omega

/-- Any corner cell of `D` lies outside both `blueCrossCells a b D D` and
`redCrossCells a b D D`. -/
theorem isCorner_notMem_blueCrossCells_redCrossCells {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {D : YoungDiagram} {c : ℕ × ℕ} (hcD : c ∈ D) (hc : YoungDiagram.IsCorner D c) :
    c ∈ D ∧ c ∉ blueCrossCells a b D D ∧ c ∉ redCrossCells a b D D := by
  rw [YoungDiagram.isCorner_iff_hookLength_eq_one, YoungDiagram.hookLength_eq_one_iff,
    ← YoungDiagram.armLength_eq_zero_iff, ← YoungDiagram.legLength_eq_zero_iff] at hc
  exact ⟨hcD, notMem_blueCrossCells_of_armLength_eq_zero hc.2.1,
    notMem_redCrossCells_of_legLength_eq_zero ha hb hc.2.2⟩

/-- Minimal-cell property: any `gridGapValue`-minimal cell `d ∈ D` satisfies
`d ∈ D \ (D_b ⊔ D_r)`. -/
theorem min_cell_notMem_blueCrossCells_redCrossCells {a b : ℕ} (ha : 0 < a) (hab : a < b)
    {D : YoungDiagram} {d : ℕ × ℕ} (hdD : d ∈ D)
    (hmin : ∀ c ∈ D, gridGapValue a b (cellToGrid d) ≤ gridGapValue a b (cellToGrid c)) :
    d ∈ D ∧ d ∉ blueCrossCells a b D D ∧ d ∉ redCrossCells a b D D := by
  have hcorner : YoungDiagram.IsCorner D d := by
    rw [YoungDiagram.isCorner_def]
    refine ⟨hdD, fun hright ↦ ?_, fun hup ↦ ?_⟩
    · have hle := hmin (d.1, d.2 + 1) hright
      have hsub : gridGapValue a b (cellToGrid (d.1, d.2 + 1)) =
          gridGapValue a b (cellToGrid d) - a := by
        simpa using gridGapValue_cellToGrid_col_shift (a := a) (b := b) d 1
      omega
    · have hle := hmin (d.1 + 1, d.2) hup
      have hsub : gridGapValue a b (cellToGrid (d.1 + 1, d.2)) =
          gridGapValue a b (cellToGrid d) - b := by
        simpa using gridGapValue_cellToGrid_row_shift (a := a) (b := b) d 1
      omega
  exact isCorner_notMem_blueCrossCells_redCrossCells ha (lt_trans ha hab) hdD hcorner

/-- Existence of a `gridGapValue`-minimal cell in any nonempty `YoungDiagram`. -/
theorem exists_min_cellGapValue_of_ne_bot (a b : ℕ) {D : YoungDiagram} (hD : D ≠ ⊥) :
    ∃ d ∈ D, ∀ c ∈ D, gridGapValue a b (cellToGrid d) ≤ gridGapValue a b (cellToGrid c) := by
  have hne : D.cells.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact hD (YoungDiagram.ext hempty)
  obtain ⟨d, hd, hmin⟩ :=
    Finset.exists_min_image D.cells (fun c ↦ gridGapValue a b (cellToGrid c)) hne
  exact ⟨d, hd, fun c hc ↦ hmin c hc⟩

/-- Every `gapLe`-minimal cell of `D` (for `D ≤ gapDiagram a b`) is a corner of `D`, hence lies
outside `blueCrossCells a b D D ∪ redCrossCells a b D D`. -/
theorem gapLe_min_notMem_blueCrossCells_redCrossCells {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : a.Coprime b) {D : YoungDiagram} (hD : D ≤ gapDiagram a b) {d : ℕ × ℕ} (hdD : d ∈ D)
    (hmin : ∀ c ∈ D, ∀ hc : c ∈ gapDiagram a b,
      gapLe a b ⟨c, hc⟩ ⟨d, hD hdD⟩ → c = d) :
    d ∈ D ∧ d ∉ blueCrossCells a b D D ∧ d ∉ redCrossCells a b D D := by
  have hcorner : YoungDiagram.IsCorner D d := by
    rw [YoungDiagram.isCorner_def]
    refine ⟨hdD, fun hright ↦ ?_, fun hup ↦ ?_⟩
    · have heq := hmin (d.1, d.2 + 1) hright (hD hright)
        ((gapLe_iff_prod_le ha (lt_trans ha hab) hcop ⟨(d.1, d.2 + 1), hright |> hD⟩
          ⟨d, hD hdD⟩).mpr ⟨le_rfl, Nat.le_succ _⟩)
      have := congrArg Prod.snd heq
      dsimp only at this
      omega
    · have heq := hmin (d.1 + 1, d.2) hup (hD hup)
        ((gapLe_iff_prod_le ha (lt_trans ha hab) hcop ⟨(d.1 + 1, d.2), hup |> hD⟩
          ⟨d, hD hdD⟩).mpr ⟨Nat.le_succ _, le_rfl⟩)
      have := congrArg Prod.fst heq
      dsimp only at this
      omega
  exact isCorner_notMem_blueCrossCells_redCrossCells ha (lt_trans ha hab) hdD hcorner

/-- Main single-diagram bijection package: bijections `N_b(D, U_D) ≃ D_b`,
`N_r(D, U_D) ≃ D_r`, and for `D ≠ ⊥`, existence of a `gridGapValue`-minimal cell `d ∈ D` lying
outside `D_b ⊔ D_r`. -/
theorem lem_main_bijection {a b : ℕ} (ha : 0 < a) (hab : a < b) (D : YoungDiagram) :
    Nonempty (blueArrowSet a b (cellInGrid D) (upperBoundary D) ≃
        {c : ℕ × ℕ // c ∈ blueCrossCells a b D D}) ∧
      Nonempty (redArrowSet a b (cellInGrid D) (upperBoundary D) ≃
        {c : ℕ × ℕ // c ∈ redCrossCells a b D D}) ∧
      (D ≠ ⊥ → ∃ d ∈ D,
        (∀ c ∈ D, gridGapValue a b (cellToGrid d) ≤ gridGapValue a b (cellToGrid c)) ∧
          d ∉ blueCrossCells a b D D ∧ d ∉ redCrossCells a b D D) := by
  refine ⟨⟨blueSelfBijection ha hab D⟩, ⟨redSelfBijection ha hab D⟩, fun hne ↦ ?_⟩
  obtain ⟨d, hd, hmin⟩ := exists_min_cellGapValue_of_ne_bot a b hne
  have hm := min_cell_notMem_blueCrossCells_redCrossCells ha hab hd hmin
  exact ⟨d, hd, hmin, hm.2⟩

/-- For any nonempty `YoungDiagram` `D` and `0 < a < b`, `1 ≤ dinv a b D`. -/
theorem one_le_dinv_of_ne_bot {a b : ℕ} (ha : 0 < a) (hab : a < b) {D : YoungDiagram}
    (hD : D ≠ ⊥) : 1 ≤ dinv a b D := by
  obtain ⟨d, hd, _, hnb, hnr⟩ := (lem_main_bijection ha hab D).2.2 hD
  have hsub : blueCrossCells a b D D ∪ redCrossCells a b D D ⊆ D.cells.erase d := by
    intro c hc
    refine Finset.mem_erase.mpr ⟨fun hcd ↦ ?_, ?_⟩
    · subst hcd
      rcases Finset.mem_union.mp hc with hbc | hrc
      · exact hnb hbc
      · exact hnr hrc
    · rcases Finset.mem_union.mp hc with hbc | hrc
      · exact ((mem_blueCrossCells_iff a b D D).mp hbc).1
      · exact ((mem_redCrossCells_iff a b D D).mp hrc).1
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (disjoint_blueCrossCells_redCrossCells_self a b D),
    Finset.card_erase_of_mem hd] at hcard_le
  have hpos_card : 0 < D.cells.card := Finset.card_pos.mpr ⟨d, hd⟩
  have hdinv := dinv_eq_card_sub a b D
  omega

/-- For `0 < a < b` and `D ≤ gapDiagram a b`, $Q(\mathbf{1}_D) = \mathtt{dinv}(D)$. -/
theorem gapQuadForm_indicator_eq_dinv {a b : ℕ} (ha : 0 < a) (hab : a < b) {D : YoungDiagram}
    (hD : D ≤ gapDiagram a b) :
    gapQuadForm a b (gapIndicator a b D) = (dinv a b D : ℝ) := by
  rw [gapQuadForm_indicator_eq ha hD, ncard_arrowSet_upperBoundary_eq_add ha D D,
    ncard_blueArrowSet_eq_card_blueCrossCells ha hab D D,
    ncard_redArrowSet_eq_card_redCrossCells ha hab D D]
  have hdinv := dinv_eq_card_sub a b D
  have hle : (blueCrossCells a b D D).card + (redCrossCells a b D D).card ≤ D.cells.card := by
    have hcard := card_blueCrossCells_add_redCrossCells_swap a b D D
    omega
  norm_cast
  omega

/-- For `0 < a < b` and nonempty `D ≤ gapDiagram a b`, $0 < Q(\mathbf{1}_D)$. -/
theorem gapQuadForm_indicator_pos {a b : ℕ} (ha : 0 < a) (hab : a < b) {D : YoungDiagram}
    (hD : D ≤ gapDiagram a b) (hne : D ≠ ⊥) :
    0 < gapQuadForm a b (gapIndicator a b D) := by
  rw [gapQuadForm_indicator_eq_dinv ha hab hD]
  exact_mod_cast one_le_dinv_of_ne_bot ha hab hne

/-- Combined recovery statement: for `0 < a < b` and `D ≤ gapDiagram a b`,
$Q(\mathbf{1}_D) = \mathtt{dinv}(D)$ and if `D ≠ ⊥` then $0 < Q(\mathbf{1}_D)$. -/
theorem thm_dinv_match {a b : ℕ} (ha : 0 < a) (hab : a < b) {D : YoungDiagram}
    (hD : D ≤ gapDiagram a b) :
    gapQuadForm a b (gapIndicator a b D) = (dinv a b D : ℝ) ∧
      (D ≠ ⊥ → 0 < gapQuadForm a b (gapIndicator a b D)) :=
  ⟨gapQuadForm_indicator_eq_dinv ha hab hD, fun hne ↦ gapQuadForm_indicator_pos ha hab hD hne⟩

/-! ### Theorem 1.2 and nested high-rank `dinv` -/

private lemma crossDinv_alg (d e bDE rDE bED rED aDE aED : ℝ)
    (h1 : rDE + bED + aED = d) (h2 : bDE + rED + aDE = e) :
    (1 / 2 : ℝ) * ((d - (↑bDE + ↑rDE)) + (e - (↑bED + ↑rED))) = (aDE + aED) / 2 := by
  linarith

/-- For `0 < a < b` and subdiagrams `D, E ≤ gapDiagram a b`,
$B(\mathbf{1}_D, \mathbf{1}_E) = \mathtt{dinv}(D, E)$. -/
theorem gapBilinForm_indicator_eq_crossDinv {a b : ℕ} (ha : 0 < a) (hab : a < b)
    {D E : YoungDiagram} (hD : D ≤ gapDiagram a b) (hE : E ≤ gapDiagram a b) :
    gapBilinForm a b (gapIndicator a b D) (gapIndicator a b E) = crossDinv a b D E := by
  rw [gapBilinForm_apply_eq_symmetrize, gapRawBilin_indicator_eq ha hD hE,
    gapRawBilin_indicator_eq ha hE hD, ncard_arrowSet_upperBoundary_eq_add ha D E,
    ncard_arrowSet_upperBoundary_eq_add ha E D,
    ncard_blueArrowSet_eq_card_blueCrossCells ha hab D E,
    ncard_redArrowSet_eq_card_redCrossCells ha hab D E,
    ncard_blueArrowSet_eq_card_blueCrossCells ha hab E D,
    ncard_redArrowSet_eq_card_redCrossCells ha hab E D, crossDinv_def]
  have hpart1 : ((redCrossCells a b D E).card : ℝ) + ((blueCrossCells a b E D).card : ℝ) +
      (asymCrossDinv a b E D : ℝ) = (D.cells.card : ℝ) := by
    exact_mod_cast card_redCrossCells_add_blueCrossCells_swap a b D E
  have hpart2 : ((blueCrossCells a b D E).card : ℝ) + ((redCrossCells a b E D).card : ℝ) +
      (asymCrossDinv a b D E : ℝ) = (E.cells.card : ℝ) := by
    exact_mod_cast card_blueCrossCells_add_redCrossCells_swap a b D E
  push_cast
  exact crossDinv_alg _ _ _ _ _ _ _ _ hpart1 hpart2

private lemma bilinForm_sum_sum {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) {ι : Type*} [Fintype ι] (f : ι → V) :
    B (∑ i, f i) (∑ j, f j) = ∑ i, ∑ j, B (f i) (f j) := by
  rw [map_sum]
  simp only [LinearMap.sum_apply, map_sum]
  rw [Finset.sum_comm]

/-- High-rank $\mathtt{dinv}$ identity for nested systems of subdiagrams:
$Q(\sum_i \mathbf{1}_{D_i}) = \sum_{i, j} \mathtt{dinv}(D_i, D_j)$. -/
theorem gapQuadForm_sum_indicator {a b : ℕ} (ha : 0 < a) (hab : a < b) {ι : Type*} [Fintype ι]
    (D : ι → YoungDiagram) (hD : ∀ i, D i ≤ gapDiagram a b) :
    gapQuadForm a b (∑ i : ι, gapIndicator a b (D i)) =
      ∑ i : ι, ∑ j : ι, crossDinv a b (D i) (D j) := by
  rw [← gapBilinForm_self, bilinForm_sum_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact gapBilinForm_indicator_eq_crossDinv ha hab (hD i) (hD j)

private lemma card_fin_filter_Ico (n lo hi : ℕ) (hhi : hi ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ lo ≤ j.1 ∧ j.1 < hi).card = hi - lo := by
  have himg : Finset.univ.filter (fun j : Fin n ↦ lo ≤ j.1 ∧ j.1 < hi) =
      (Finset.Ico lo hi).attach.image
        (fun k ↦ ⟨k.1, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp k.2).2 hhi⟩) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_image]
    refine ⟨fun h ↦ ⟨⟨j.1, Finset.mem_Ico.mpr h.2⟩, Finset.mem_attach _ _, Fin.ext rfl⟩,
      fun ⟨k, _, hk⟩ ↦ ⟨Finset.mem_univ _, ?_⟩⟩
    have hval := congrArg Fin.val hk
    dsimp only at hval
    rw [← hval]
    exact Finset.mem_Ico.mp k.2
  rw [himg, Finset.card_image_of_injective _ (fun k₁ k₂ h ↦
    Subtype.ext (congrArg Fin.val h)), Finset.card_attach, Nat.card_Ico]

private lemma card_fin_sub_le (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ n - i.1 ≤ m).card = m := by
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ n - i.1 ≤ m) =
      Finset.univ.filter fun i : Fin n ↦ n - m ≤ i.1 ∧ i.1 < n := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hfilt, card_fin_filter_Ico n (n - m) n le_rfl]
  omega

/-- Bijection between nested `n`-tuples of subdiagrams `D 0 ≤ D 1 ≤ ... ≤ D (n - 1)` of
`gapDiagram a b` and vectors in `C_ℝ` taking integer values in `{0, 1, ..., n}`. -/
noncomputable def nestedSubdiagramEquivNatCone {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (n : ℕ) :
    {D : Fin n → {S : YoungDiagram // S ≤ gapDiagram a b} // Monotone D} ≃
      {f : ↥(gapDiagram a b) → ℕ //
        (fun c ↦ (f c : ℝ)) ∈ decreasingCone a b ∧ ∀ c, f c ≤ n} where
  toFun D :=
    ⟨fun c ↦ ∑ i : Fin n, if c.1 ∈ (D.1 i).1 then 1 else 0,
      ⟨by
        have hsum_eq : (fun c : ↥(gapDiagram a b) ↦
            ((∑ i : Fin n, if c.1 ∈ (D.1 i).1 then (1 : ℕ) else 0 : ℕ) : ℝ)) =
            ∑ i : Fin n, gapIndicator a b (D.1 i).1 := by
          ext c
          rw [Finset.sum_apply, Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [gapIndicator_apply]
          split_ifs <;> simp
        rw [hsum_eq]
        induction Finset.univ (α := Fin n) using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty]
          exact zero_mem_decreasingCone a b
        | @insert x s hx ih =>
          rw [Finset.sum_insert hx]
          exact add_mem_decreasingCone (gapIndicator_mem_decreasingCone ha hb hcop (D.1 x).1) ih,
      fun c ↦ by
        calc
          ∑ i : Fin n, (if c.1 ∈ (D.1 i).1 then 1 else 0) ≤ ∑ _i : Fin n, 1 :=
            Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
          _ = n := by simp⟩⟩
  invFun f :=
    ⟨fun i ↦
      ⟨{ cells := (gapDiagram a b).cells.filter fun c ↦ ∃ hc : c ∈ gapDiagram a b,
            n - i.1 ≤ f.1 ⟨c, hc⟩
         isLowerSet := by
          intro c₁ c₂ hle hc₁
          simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hc₁ ⊢
          have hc₂G : c₂ ∈ gapDiagram a b := (gapDiagram a b).isLowerSet hle hc₁.1
          refine ⟨hc₂G, hc₂G, ?_⟩
          rcases hc₁.2 with ⟨hc₁G, hge⟩
          have hsub : (⟨c₂, hc₂G⟩ : ↥(gapDiagram a b)) ≤ ⟨c₁, hc₁G⟩ := hle
          have hcone := ((mem_decreasingCone_iff_antitone ha hb hcop).mp f.2.1).2 hsub
          dsimp only at hcone
          have hfn : f.1 ⟨c₁, hc₁G⟩ ≤ f.1 ⟨c₂, hc₂G⟩ := by exact_mod_cast hcone
          exact le_trans hge hfn },
        fun c hc ↦ by
          change c ∈ (gapDiagram a b).cells.filter _ at hc
          exact (Finset.mem_filter.mp hc).1⟩,
      fun i j hij c hc ↦ by
        change c ∈ (gapDiagram a b).cells.filter _ at hc
        change c ∈ (gapDiagram a b).cells.filter _
        rw [Finset.mem_filter] at hc ⊢
        rcases hc with ⟨hcG, hcG', hge⟩
        refine ⟨hcG, hcG', le_trans (Nat.sub_le_sub_left (Fin.val_le_of_le hij) n) hge⟩⟩
  left_inv D := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    ext c
    change (c ∈ (gapDiagram a b).cells.filter _) ↔ c ∈ (D.1 i).1
    rw [Finset.mem_filter, YoungDiagram.mem_cells]
    dsimp only
    constructor
    · rintro ⟨hcG, _, hge⟩
      by_contra hnot
      have hanti_mem : ∀ j : Fin n, j ≤ i → c ∉ (D.1 j).1 := fun j hj hmem ↦
        hnot (D.2 hj hmem)
      have hle_sub :
          (Finset.univ.filter fun j : Fin n ↦ c ∈ (D.1 j).1) ⊆
            (Finset.univ.filter fun j : Fin n ↦ i.1 + 1 ≤ j.1 ∧ j.1 < n) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_, j.2⟩
        by_contra hle
        exact hanti_mem j (Fin.le_iff_val_le_val.mpr (by omega)) hj.2
      have hsum_card : (∑ j : Fin n, if c ∈ (D.1 j).1 then 1 else 0) =
          (Finset.univ.filter fun j : Fin n ↦ c ∈ (D.1 j).1).card := by
        rw [← Finset.card_filter]
      have hle_card := Finset.card_le_card hle_sub
      rw [card_fin_filter_Ico n (i.1 + 1) n le_rfl, ← hsum_card] at hle_card
      omega
    · intro hcD
      refine ⟨(D.1 i).2 hcD, (D.1 i).2 hcD, ?_⟩
      have hge_idx : ∀ j : Fin n, i ≤ j → c ∈ (D.1 j).1 := fun j hij ↦ D.2 hij hcD
      have hsub_in : (Finset.univ.filter fun j : Fin n ↦ i.1 ≤ j.1 ∧ j.1 < n) ⊆
          (Finset.univ.filter fun j : Fin n ↦ c ∈ (D.1 j).1) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, hge_idx j hj.2.1⟩
      have hle_sum := Finset.card_le_card hsub_in
      rw [card_fin_filter_Ico n i.1 n le_rfl] at hle_sum
      have hsum_card : (∑ j : Fin n, if c ∈ (D.1 j).1 then 1 else 0) =
          (Finset.univ.filter fun j : Fin n ↦ c ∈ (D.1 j).1).card := by
        rw [← Finset.card_filter]
      rw [hsum_card]
      exact hle_sum
  right_inv f := by
    apply Subtype.ext
    funext c
    dsimp only
    have hsum_card :
        (∑ i : Fin n, if c.1 ∈ (gapDiagram a b).cells.filter
            (fun d ↦ ∃ hd : d ∈ gapDiagram a b, n - i.1 ≤ f.1 ⟨d, hd⟩) then 1 else 0) =
          (Finset.univ.filter fun i : Fin n ↦ n - i.1 ≤ f.1 c).card := by
      have hfilt : (Finset.univ.filter fun i : Fin n ↦
            c.1 ∈ (gapDiagram a b).cells.filter
              (fun d ↦ ∃ hd : d ∈ gapDiagram a b, n - i.1 ≤ f.1 ⟨d, hd⟩)) =
          Finset.univ.filter fun i : Fin n ↦ n - i.1 ≤ f.1 c := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, YoungDiagram.mem_cells]
        exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨c.2, c.2, h⟩⟩
      rw [← hfilt, ← Finset.card_filter]
    change (∑ i : Fin n, if c.1 ∈ (gapDiagram a b).cells.filter
        (fun d ↦ ∃ hd : d ∈ gapDiagram a b, n - i.1 ≤ f.1 ⟨d, hd⟩) then 1 else 0) = f.1 c
    rw [hsum_card, card_fin_sub_le n (f.1 c) (f.2.2 c)]

/-- Forward coordinate evaluation of `Papers.arxiv_2604_13238.nestedSubdiagramEquivNatCone`. -/
@[simp, grind =]
theorem nestedSubdiagramEquivNatCone_apply {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (n : ℕ)
    (D : {D : Fin n → {S : YoungDiagram // S ≤ gapDiagram a b} // Monotone D})
    (c : ↥(gapDiagram a b)) :
    (nestedSubdiagramEquivNatCone ha hb hcop n D).1 c =
      ∑ i : Fin n, if c.1 ∈ (D.1 i).1 then 1 else 0 :=
  rfl

/-- Inverse membership characterization for `nestedSubdiagramEquivNatCone`. -/
@[simp, grind =]
theorem mem_nestedSubdiagramEquivNatCone_symm_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (n : ℕ)
    (f : {f : ↥(gapDiagram a b) → ℕ //
      (fun c ↦ (f c : ℝ)) ∈ decreasingCone a b ∧ ∀ c, f c ≤ n})
    (i : Fin n) (c : ↥(gapDiagram a b)) :
    c.1 ∈ (((nestedSubdiagramEquivNatCone ha hb hcop n).symm f).1 i).1 ↔ n - i.1 ≤ f.1 c := by
  change c.1 ∈ (gapDiagram a b).cells.filter
    (fun d ↦ ∃ hd : d ∈ gapDiagram a b, n - i.1 ≤ f.1 ⟨d, hd⟩) ↔ n - i.1 ≤ f.1 c
  rw [Finset.mem_filter, YoungDiagram.mem_cells]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨c.2, c.2, h⟩⟩

/-! ### Concrete benchmarks (Figure 2 and Remark 1.4) -/

private lemma rowLen_eq_of_lt_notMem {D : YoungDiagram} {i m : ℕ}
    (hm0 : m = 0 ∨ (i, m - 1) ∈ D) (hnot : (i, m) ∉ D) : D.rowLen i = m := by
  rw [YoungDiagram.mem_iff_lt_rowLen] at hnot
  rcases hm0 with rfl | hm
  · omega
  · rw [YoungDiagram.mem_iff_lt_rowLen] at hm; omega

private lemma colLen_eq_of_lt_notMem {D : YoungDiagram} {j m : ℕ}
    (hm0 : m = 0 ∨ (m - 1, j) ∈ D) (hnot : (m, j) ∉ D) : D.colLen j = m := by
  rw [YoungDiagram.mem_iff_lt_colLen] at hnot
  rcases hm0 with rfl | hm
  · omega
  · rw [YoungDiagram.mem_iff_lt_colLen] at hm; omega

/-- Concrete benchmark at `(a, b) = (4, 7)` and row-length `(4, 1, 1)` diagram `D`:
`D ≤ gapDiagram 4 7` and `Q(1_D) = dinv 4 7 D = 4`. -/
theorem figure2_arrows_four_seven :
    let D : YoungDiagram := YoungDiagram.ofRowLens [4, 1, 1] (by decide)
    D ≤ gapDiagram 4 7 ∧
      gapQuadForm 4 7 (gapIndicator 4 7 D) = 4 ∧ dinv 4 7 D = 4 := by
  intro D
  have hcells : D.cells = {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0)} := by
    ext ⟨i, j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens]
    simp only [List.length_cons, List.length_nil, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hi, hj⟩
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi_cases with rfl | rfl | rfl
      · have hj_lt : j < 4 := by simpa using hj
        omega
      · have hj_lt : j < 1 := by simpa using hj
        omega
      · have hj_lt : j < 1 := by simpa using hj
        omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        exact ⟨by decide, by decide⟩
  have hmem_iff : ∀ c, c ∈ D ↔
      c ∈ ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0)} : Finset (ℕ × ℕ)) := fun c ↦ by
    change c ∈ D.cells ↔ _; rw [hcells]
  have hsub : D ≤ gapDiagram 4 7 := by
    intro c hc
    rw [hmem_iff] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [mem_gapDiagram_iff, gridGapValue_def, cellToGrid_def]; decide)
  have hr0 : D.rowLen 0 = 4 :=
    rowLen_eq_of_lt_notMem (Or.inr (by rw [hmem_iff]; decide)) (by rw [hmem_iff]; decide)
  have hr1 : D.rowLen 1 = 1 :=
    rowLen_eq_of_lt_notMem (Or.inr (by rw [hmem_iff]; decide)) (by rw [hmem_iff]; decide)
  have hr2 : D.rowLen 2 = 1 :=
    rowLen_eq_of_lt_notMem (Or.inr (by rw [hmem_iff]; decide)) (by rw [hmem_iff]; decide)
  have hc0 : D.colLen 0 = 3 :=
    colLen_eq_of_lt_notMem (Or.inr (by rw [hmem_iff]; decide)) (by rw [hmem_iff]; decide)
  have hc1 : D.colLen 1 = 1 :=
    colLen_eq_of_lt_notMem (Or.inr (by rw [hmem_iff]; decide)) (by rw [hmem_iff]; decide)
  have hc2 : D.colLen 2 = 1 :=
    colLen_eq_of_lt_notMem (Or.inr (by rw [hmem_iff]; decide)) (by rw [hmem_iff]; decide)
  have hc3 : D.colLen 3 = 1 :=
    colLen_eq_of_lt_notMem (Or.inr (by rw [hmem_iff]; decide)) (by rw [hmem_iff]; decide)
  have hdinv : dinv 4 7 D = 4 := by
    have hblue : (blueCrossCells 4 7 D D).card = 1 := by
      have hb_eq : blueCrossCells 4 7 D D = {(0, 1)} := by
        ext c
        rw [mem_blueCrossCells_iff, Finset.mem_singleton,
          largeCrossHookSlope_le_div_iff (by decide)]
        constructor
        · rintro ⟨hcD, _, hle⟩
          have hc' : c ∈ D.cells := hcD
          rw [hcells] at hc'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
          rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [YoungDiagram.armLength_def, YoungDiagram.legLength_def,
              hr0, hr1, hr2, hc0, hc1, hc2, hc3] at hle
          · omega
          · rfl
          all_goals omega
        · rintro rfl
          refine ⟨by rw [hmem_iff]; decide, by rw [hmem_iff]; decide, ?_⟩
          simp only [YoungDiagram.armLength_def, YoungDiagram.legLength_def, hr0, hc1]
          decide
      rw [hb_eq, Finset.card_singleton]
    have hred : (redCrossCells 4 7 D D).card = 1 := by
      have hr_eq : redCrossCells 4 7 D D = {(1, 0)} := by
        ext c
        rw [mem_redCrossCells_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨hcD, hnot | hle⟩
          · exact absurd hcD hnot
          · rw [div_le_smallCrossHookSlope_iff (by decide)] at hle
            have hc' : c ∈ D.cells := hcD
            rw [hcells] at hc'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
            rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp only [YoungDiagram.armLength_def, YoungDiagram.legLength_def,
                hr0, hr1, hr2, hc0, hc1, hc2, hc3] at hle
            · omega
            · omega
            · omega
            · omega
            · rfl
            · omega
        · rintro rfl
          refine ⟨by rw [hmem_iff]; decide, Or.inr ?_⟩
          rw [div_le_smallCrossHookSlope_iff (by decide)]
          simp only [YoungDiagram.armLength_def, YoungDiagram.legLength_def, hr1, hc0]
          decide
      rw [hr_eq, Finset.card_singleton]
    have hcard6 : D.cells.card = 6 := by rw [hcells]; decide
    rw [dinv_eq_card_sub, hcard6, hblue, hred]
  refine ⟨hsub, ?_, hdinv⟩
  rw [gapQuadForm_indicator_eq_dinv (by decide) (by decide) hsub, hdinv]
  norm_num

private lemma gapDiagram_3_5_cells :
    (gapDiagram 3 5).cells = {(0, 0), (0, 1), (0, 2), (1, 0)} := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, mem_gapDiagram_iff, gridGapValue_def, cellToGrid_def,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro h
    have hmem : (i, j) ∈ gapDiagram 3 5 := by
      simpa only [mem_gapDiagram_iff, gridGapValue_def, cellToGrid_def] using h
    have hi_lt : i < 3 := gapDiagram_fst_lt hmem
    have hj_lt : j < 5 := gapDiagram_snd_lt hmem
    have h1 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have h2 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl ⟨rfl, rfl⟩) |
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)) |
        exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)) |
        (exfalso; revert h; decide)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

private lemma sum_gapDiagram_3_5 (f : ↥(gapDiagram 3 5) → ℝ) :
    ∑ c : ↥(gapDiagram 3 5), f c =
      f ⟨(0, 0), mem_gapDiagram_iff.mpr (by decide)⟩ +
        f ⟨(0, 1), mem_gapDiagram_iff.mpr (by decide)⟩ +
        f ⟨(0, 2), mem_gapDiagram_iff.mpr (by decide)⟩ +
        f ⟨(1, 0), mem_gapDiagram_iff.mpr (by decide)⟩ := by
  let p₀ : ↥(gapDiagram 3 5) := ⟨(0, 0), mem_gapDiagram_iff.mpr (by decide)⟩
  let p₁ : ↥(gapDiagram 3 5) := ⟨(0, 1), mem_gapDiagram_iff.mpr (by decide)⟩
  let p₂ : ↥(gapDiagram 3 5) := ⟨(0, 2), mem_gapDiagram_iff.mpr (by decide)⟩
  let p₃ : ↥(gapDiagram 3 5) := ⟨(1, 0), mem_gapDiagram_iff.mpr (by decide)⟩
  let S : Finset ↥(gapDiagram 3 5) := {p₀, p₁, p₂, p₃}
  have hS : S = Finset.univ := by
    ext ⟨c, hc⟩
    simp only [S, p₀, p₁, p₂, p₃, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
      iff_true, Subtype.ext_iff]
    have h' : c ∈ (gapDiagram 3 5).cells := hc
    rw [gapDiagram_3_5_cells] at h'
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h'
  have hn0 : p₀ ∉ ({p₁, p₂, p₃} : Finset _) := by simp [p₀, p₁, p₂, p₃, Subtype.ext_iff]
  have hn1 : p₁ ∉ ({p₂, p₃} : Finset _) := by simp [p₁, p₂, p₃, Subtype.ext_iff]
  have hn2 : p₂ ≠ p₃ := by simp [p₂, p₃, Subtype.ext_iff]
  rw [← hS, Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_pair hn2]
  ring

/-- Counterexample witness at `(a, b) = (3, 5)` with `D = gapDiagram 3 5` (gap values
`{1, 2, 4, 7}`) and `E = ofRowLens [1]` (gap value `{7}`): both indicators lie in
$C_{\mathbb{R}} \setminus \{0\}$, yet $B(\mathbf{1}_D, \mathbf{1}_E) = \mathtt{dinv}(D, E) = 0$
while the non-symmetrized raw form evaluates to $B'(\mathbf{1}_D, \mathbf{1}_E) = -1$. -/
theorem rmk_counterexample :
    let D : YoungDiagram := gapDiagram 3 5
    let E : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)
    gapIndicator 3 5 D ∈ decreasingCone 3 5 ∧
      gapIndicator 3 5 E ∈ decreasingCone 3 5 ∧
      gapIndicator 3 5 D ≠ 0 ∧
      gapIndicator 3 5 E ≠ 0 ∧
      E ≤ D ∧
      (∀ c ∈ D, cellGapValue 3 5 c ∈ ({1, 2, 4, 7} : Finset ℕ)) ∧
      (∀ c ∈ E, cellGapValue 3 5 c = 7) ∧
      gapBilinForm 3 5 (gapIndicator 3 5 D) (gapIndicator 3 5 E) = 0 ∧
      crossDinv 3 5 D E = 0 ∧
      gapRawBilin 3 5 (gapIndicator 3 5 D) (gapIndicator 3 5 E) = -1 := by
  intro D E
  have hE_sub : E ≤ D := by
    intro ⟨i, j⟩ hc
    rw [YoungDiagram.mem_ofRowLens] at hc
    rcases hc with ⟨hi, hj⟩
    have hi0 : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
    subst hi0
    have hj_lt : j < 1 := by simpa using hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact (gapMaxCell 3 5 (by decide) (by decide)).2
  have hconeD := gapIndicator_mem_decreasingCone (a := 3) (b := 5) (by decide) (by decide)
    (by decide) D
  have hconeE := gapIndicator_mem_decreasingCone (a := 3) (b := 5) (by decide) (by decide)
    (by decide) E
  have hneD : gapIndicator 3 5 D ≠ 0 := by
    intro h
    have h0 := congrFun h (gapMaxCell 3 5 (by decide) (by decide))
    have hm : (0, 0) ∈ D := (gapMaxCell 3 5 (by decide) (by decide)).2
    simp only [gapIndicator_apply, coe_gapMaxCell, Pi.zero_apply, hm, ↓reduceIte] at h0
    norm_num at h0
  have hneE : gapIndicator 3 5 E ≠ 0 := by
    intro h
    have h0 := congrFun h (gapMaxCell 3 5 (by decide) (by decide))
    have hm : (0, 0) ∈ E := by rw [YoungDiagram.mem_ofRowLens]; exact ⟨by decide, by decide⟩
    simp only [gapIndicator_apply, coe_gapMaxCell, Pi.zero_apply, hm, ↓reduceIte] at h0
    norm_num at h0
  have hvalsD : ∀ c ∈ D, cellGapValue 3 5 c ∈ ({1, 2, 4, 7} : Finset ℕ) := by
    intro c hc
    have h' : c ∈ (gapDiagram 3 5).cells := hc
    rw [gapDiagram_3_5_cells] at h'
    simp only [Finset.mem_insert, Finset.mem_singleton] at h'
    rcases h' with rfl | rfl | rfl | rfl <;>
      (simp only [Finset.mem_insert, Finset.mem_singleton, cellGapValue_def, gridGapValue_def,
        cellToGrid_def]; decide)
  have hvalsE : ∀ c ∈ E, cellGapValue 3 5 c = 7 := by
    intro ⟨i, j⟩ hc
    rw [YoungDiagram.mem_ofRowLens] at hc
    rcases hc with ⟨hi, hj⟩
    have hi0 : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
    subst hi0
    have hj_lt : j < 1 := by simpa using hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [cellGapValue_def, gridGapValue_def, cellToGrid_def]; decide
  have hraw : gapRawBilin 3 5 (gapIndicator 3 5 D) (gapIndicator 3 5 E) = -1 := by
    rw [gapRawBilin_apply]
    simp only [sum_gapDiagram_3_5]
    have h00D : (0, 0) ∈ D := by rw [mem_gapDiagram_iff, gridGapValue_def, cellToGrid_def]; decide
    have h01D : (0, 1) ∈ D := by rw [mem_gapDiagram_iff, gridGapValue_def, cellToGrid_def]; decide
    have h02D : (0, 2) ∈ D := by rw [mem_gapDiagram_iff, gridGapValue_def, cellToGrid_def]; decide
    have h10D : (1, 0) ∈ D := by rw [mem_gapDiagram_iff, gridGapValue_def, cellToGrid_def]; decide
    have h00E : (0, 0) ∈ E := by rw [YoungDiagram.mem_ofRowLens]; exact ⟨by decide, by decide⟩
    have h01E : (0, 1) ∉ E := by rw [YoungDiagram.mem_ofRowLens]; simp
    have h02E : (0, 2) ∉ E := by rw [YoungDiagram.mem_ofRowLens]; simp
    have h10E : (1, 0) ∉ E := by rw [YoungDiagram.mem_ofRowLens]; simp
    simp only [gapIndicator_apply, h00D, h01D, h02D, h10D, h00E, h01E, h02E, h10E, ↓reduceIte,
      mul_one, mul_zero, add_zero, kernelWeight_def, gridGapValue_def, cellToGrid_def]
    norm_num
  have hraw_swap : gapRawBilin 3 5 (gapIndicator 3 5 E) (gapIndicator 3 5 D) = 1 := by
    rw [gapRawBilin_apply]
    simp only [sum_gapDiagram_3_5]
    have h00D : (0, 0) ∈ D := by rw [mem_gapDiagram_iff, gridGapValue_def, cellToGrid_def]; decide
    have h01D : (0, 1) ∈ D := by rw [mem_gapDiagram_iff, gridGapValue_def, cellToGrid_def]; decide
    have h02D : (0, 2) ∈ D := by rw [mem_gapDiagram_iff, gridGapValue_def, cellToGrid_def]; decide
    have h10D : (1, 0) ∈ D := by rw [mem_gapDiagram_iff, gridGapValue_def, cellToGrid_def]; decide
    have h00E : (0, 0) ∈ E := by rw [YoungDiagram.mem_ofRowLens]; exact ⟨by decide, by decide⟩
    have h01E : (0, 1) ∉ E := by rw [YoungDiagram.mem_ofRowLens]; simp
    have h02E : (0, 2) ∉ E := by rw [YoungDiagram.mem_ofRowLens]; simp
    have h10E : (1, 0) ∉ E := by rw [YoungDiagram.mem_ofRowLens]; simp
    simp only [gapIndicator_apply, h00D, h01D, h02D, h10D, h00E, h01E, h02E, h10E, ↓reduceIte,
      mul_one, mul_zero, add_zero, kernelWeight_def, gridGapValue_def, cellToGrid_def]
    norm_num
  have hbilin : gapBilinForm 3 5 (gapIndicator 3 5 D) (gapIndicator 3 5 E) = 0 := by
    rw [gapBilinForm_apply_eq_symmetrize, hraw, hraw_swap]
    norm_num
  have hcross : crossDinv 3 5 D E = 0 := by
    rw [← gapBilinForm_indicator_eq_crossDinv (by decide) (by decide) le_rfl hE_sub]
    exact hbilin
  exact ⟨hconeD, hconeE, hneD, hneE, hE_sub, hvalsD, hvalsE, hbilin, hcross, hraw⟩

end Papers.arxiv_2604_13238
